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
private def s39782 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522845) (lf 1130511268676403222) (lf 57349)) (node (lf 8486322024707362447522) (lf 878301994572759086) (lf 91270471270436) (lf 8486322024707362447522)) (node (lf 44535120453701) (lf 1135043453861691408) (lf 44535120453701) (lf 44535120453701)) (node (lf 7315742795) (lf 8264961099116549947444) (lf 7315742795) (lf 7315742795))) (node (node (lf 747680011046158471) (lf 3227975) (lf 13154345028) (lf 747680011046158471)) (node (lf 61026049777679) (lf 1008911876090257472) (lf 1044949469739221062) (lf 61026049777679)) (node (lf 1744981) (lf 123155906297886) (lf 1744981) (lf 1744981)) (node (lf 62129722695761) (lf 9150593966940080570422) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1225023080250851336) (lf 3309943) (lf 747672309632122888) (lf 1225023080250851336)) (node (lf 9002857884217955877012) (lf 1144030864524427348) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6510321749) (lf 138549740404776) (lf 6510321749) (lf 6510321749)) (node (lf 69827109511255) (lf 139652204838996) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 1279072875734794252) (lf 13087522846) (lf 747675608167006222) (lf 1279072875734794252)) (node (lf 532541) (lf 1144008871808172048) (lf 532541) (lf 532541)) (node (lf 7852564549) (lf 9298113870836938735660) (lf 7852564549) (lf 7852564549)) (node (lf 114852565098911132447113276) (lf 1062934733338279944) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 1335431) (lf 3375401) (lf 1071946881670430756) (lf 1335431)) (node (lf 10920940896786378440740) (lf 1135014320159031342) (lf 91264163184678) (lf 10920940896786378440740)) (node (lf 5436416009) (lf 7379472335485979164702) (lf 5436416009) (lf 5436416009)) (node (lf 68726792429613) (lf 117659824472116) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 13490266249) (lf 3359067) (lf 1130533262801600592) (lf 13490266249)) (node (lf 8781505959233624260750) (lf 963880282359513160) (lf 129757942218856) (lf 8781505959233624260750)) (node (lf 7986667591) (lf 9150593953745941037086) (lf 7986667591) (lf 7986667591)) (node (lf 1085498367919587536) (lf 138551351017536) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 5704687637) (lf 3506559) (lf 114358336749576) (lf 5704687637)) (node (lf 11437512780695877238806) (lf 1135030262339436640) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 8523603999) (lf 6715398563727063498796) (lf 8523603999) (lf 8523603999)) (node (lf 140204444672215) (lf 8855401042256591503444) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 303139) (lf 1135014319085289502) (lf 135249460641806) (lf 303139)) (node (lf 12953575599) (lf 1008905279020367888) (lf 12953575599) (lf 12953575599)) (node (lf 7986815079) (lf 98967723868206) (lf 7986815079) (lf 7986815079)) (node (lf 1148555360443547838) (lf 1044920335097200652) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 2483200005) (lf 3277107) (lf 1130538757541249062) (lf 2483200005)) (node (lf 3154485291) (lf 1135006073083625524) (lf 107756837699640) (lf 3154485291)) (node (lf 16040730827) (lf 9371729702649489375262) (lf 16040730827) (lf 16040730827)) (node (lf 1135037413930598572) (lf 9150666023434607001652) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 24740152582149) (lf 3342691) (lf 16846258284) (lf 24740152582149)) (node (lf 1466419) (lf 15033172003) (lf 1466419) (lf 1466419)) (node (lf 8120967255) (lf 95668786282536) (lf 8120967255) (lf 8120967255)) (node (lf 66528305913909) (lf 9150666030031676768320) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 47832446984199) (lf 109964249595920) (lf 738667308461096972) (lf 47832446984199)) (node (lf 35737953558569) (lf 1144052854756982908) (lf 35737953558569) (lf 35737953558569)) (node (lf 843877) (lf 100067101294636) (lf 843877) (lf 843877)) (node (lf 9372063017957162926262) (lf 9298167937122211463254) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 88255274414894044026257412) (lf 1008913530189774888) (lf 1107966880113016852) (lf 88255274414894044026257412)) (node (lf 1581245) (lf 1008911876090232848) (lf 1581245) (lf 1581245)) (node (lf 1908841) (lf 7822320302841473335342) (lf 1908841) (lf 1908841)) (node (lf 3514795) (lf 137998239318030) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1543577607) (lf 3350935) (lf 135250333057080) (lf 1543577607)) (node (lf 11068532857727317475340) (lf 1116992774085738550) (lf 15838576696) (lf 11068532857727317475340)) (node (lf 62128917192721) (lf 9150404802561591132190) (lf 62128917192721) (lf 62128917192721)) (node (lf 132507192058031) (lf 9150485880549023481910) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 9961448974183116652550) (lf 3244399) (lf 8559928836122088685576) (lf 9961448974183116652550)) (node (lf 64325255864357) (lf 17046683715) (lf 64325255864357) (lf 64325255864357)) (node (lf 1827037) (lf 9150404808059149271080) (lf 1827037) (lf 1827037)) (node (lf 136905641205973) (lf 8265105225299742343240) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 100615985488019) (lf 138549404860432) (lf 1044912086343794700) (lf 100615985488019)) (node (lf 1548443) (lf 954855485616750608) (lf 1548443) (lf 1548443)) (node (lf 1990887) (lf 7822320301741961707564) (lf 1990887) (lf 1990887)) (node (lf 136905708437736) (lf 698134917183275016) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 30239724216359) (lf 13087637548) (lf 1044917583901933590) (lf 30239724216359)) (node (lf 125908377215173) (lf 16912449552) (lf 125908377215173) (lf 125908377215173)) (node (lf 136905372803301) (lf 8265105211006091182126) (lf 136905372803301) (lf 136905372803301)) (node (lf 3408145) (lf 137998641971220) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 286727) (lf 3473695) (lf 1062934734277804054) (lf 286727)) (node (lf 1384489) (lf 11677491246) (lf 11006312484) (lf 1384489)) (node (lf 5436416071) (lf 6420223629252828135454) (lf 5436416071) (lf 5436416071)) (node (lf 16040960235) (lf 7822284277342989189172) (lf 16040960235) (lf 16040960235))) (node (node (lf 22541129293829) (lf 3162443) (lf 127553751547974) (lf 22541129293829)) (node (lf 1360147563759845390) (lf 1135012670153392192) (lf 1071984262045827142) (lf 1360147563759845390)) (node (lf 64327135043605) (lf 139648580960286) (lf 64327135043605) (lf 64327135043605)) (node (lf 1657386792662138960) (lf 9372026953419035902006) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 3422724115) (lf 3219847) (lf 936823494652919816) (lf 3422724115)) (node (lf 31339772796951) (lf 1117010366271782998) (lf 31339772796951) (lf 31339772796951)) (node (lf 761941) (lf 9150539916047970631720) (lf 761941) (lf 761941)) (node (lf 69826975260727) (lf 138552827412566) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 157236471259158) (lf 963859941058854942) (lf 9529917454) (lf 157236471259158)) (node (lf 8389107765) (lf 11677319184) (lf 8389107765) (lf 8389107765)) (node (lf 15906709733) (lf 9150548925446248644652) (lf 15906709733) (lf 15906709733)) (node (lf 1139548161054572732) (lf 1130538755527983112) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 1597579) (lf 3195179) (lf 137999849816102) (lf 1597579)) (node (lf 11342766245) (lf 900818892459933748) (lf 882796791127900198) (lf 11342766245)) (node (lf 114912455598217) (lf 9150359766565317345310) (lf 114912455598217) (lf 114912455598217)) (node (lf 13429788193594314358828) (lf 138550545711156) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 2885787659) (lf 3318163) (lf 1062977065811017832) (lf 2885787659)) (node (lf 12953444521) (lf 1080973874818842696) (lf 130857722298476) (lf 12953444521)) (node (lf 65426780905495) (lf 9298239963929923944478) (lf 65426780905495) (lf 65426780905495)) (node (lf 7718199347) (lf 8855392024062220468288) (lf 7718199347) (lf 7718199347))) (node (node (lf 117110136283283) (lf 136350381572163) (lf 135249057988616) (lf 117110136283283)) (node (lf 105015642742935) (lf 1117024659922944112) (lf 105015642742935) (lf 105015642742935)) (node (lf 1827031) (lf 8264925065921484406828) (lf 1827031) (lf 1827031)) (node (lf 136905775308983) (lf 8855446078252865290324) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1351843) (lf 878297596123529256) (lf 747678905762365460) (lf 1351843)) (node (lf 12819292319) (lf 1144013269854748688) (lf 12819292319) (lf 12819292319)) (node (lf 7449927751) (lf 9371756733043346669614) (lf 7449927751) (lf 7449927751)) (node (lf 3187075) (lf 1071941932861472780) (lf 3187075) (lf 3187075)))) (node (node (node (lf 10000343173) (lf 3359031) (lf 138001863180344) (lf 10000343173)) (node (lf 90068884478223274941366282) (lf 864791194952532022) (lf 114354578571320) (lf 90068884478223274941366282)) (node (lf 16040730767) (lf 7822230222052832739358) (lf 16040730767) (lf 16040730767)) (node (lf 69826572574823) (lf 9372062981116543303732) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 94567463469188) (lf 3228009) (lf 16846274670) (lf 94567463469188)) (node (lf 12282405043) (lf 16107044899) (lf 12282405043) (lf 12282405043)) (node (lf 8120868937) (lf 9150368779262130241576) (lf 8120868937) (lf 8120868937)) (node (lf 112434676557187077582258228) (lf 117661166649416) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 10256777044238822162438) (lf 1597456) (lf 7231871351402665394188) (lf 10256777044238822162438)) (node (lf 66524816023605) (lf 810734797835190288) (lf 66524816023605) (lf 66524816023605)) (node (lf 942183) (lf 8855256905078282829868) (lf 942183) (lf 942183)) (node (lf 8121147509) (lf 9372062999808240975958) (lf 8121147509) (lf 8121147509))) (node (node (lf 99517145063557) (lf 1134999476013858856) (lf 134150351650836) (lf 99517145063557)) (node (lf 614467) (lf 954873077803057168) (lf 614467) (lf 614467)) (node (lf 62129453998121) (lf 116559910174766) (lf 62129453998121) (lf 62129453998121)) (node (lf 3490055) (lf 1062934733740933134) (lf 3490055) (lf 3490055)))) (node (node (node (lf 2617368583) (lf 3473729) (lf 2056248) (lf 2617368583)) (node (lf 11611234445) (lf 12885426211) (lf 936856480001867844) (lf 11611234445)) (node (lf 16175079633) (lf 8265006123018195828766) (lf 16175079633) (lf 16175079633)) (node (lf 17114718443) (lf 123157516910646) (lf 17114718443) (lf 17114718443))) (node (node (lf 11745222795) (lf 3408241) (lf 666607515399782408) (lf 11745222795)) (node (lf 93091568025198314593337380) (lf 963886881576763476) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1810587) (lf 109962437656616) (lf 1810587) (lf 1810587)) (node (lf 139104664461493) (lf 9371909869724328706120) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 7896026205551422750854) (lf 139651063988240) (lf 9003056020057410568204) (lf 7896026205551422750854)) (node (lf 1564827) (lf 1144006672784883728) (lf 1564827) (lf 1564827)) (node (lf 1925315) (lf 9298059827641410191404) (lf 1925315) (lf 1925315)) (node (lf 16712106216) (lf 1130485978969063432) (lf 16712106216) (lf 16712106216))) (node (node (lf 56628540203047) (lf 963864889196724268) (lf 10066903062) (lf 56628540203047)) (node (lf 1026937276696404162) (lf 1117009263874179088) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 128108474212521) (lf 8855446057362144362542) (lf 128108474212521) (lf 128108474212521)) (node (lf 3178773) (lf 1130533258775068692) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195173) (lf 16845553686) (lf 77978150488493595035746308)) (node (lf 31338833174537) (lf 954870335063883822) (lf 1044925280483328036) (lf 31338833174537)) (node (lf 57729259986953) (lf 7822176178857304195102) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040943787) (lf 9298023803242437673012) (lf 16040943787) (lf 16040943787))) (node (node (lf 79791760605864921497911300) (lf 3178833) (lf 130852286480454) (lf 79791760605864921497911300)) (node (lf 12819226791) (lf 13422362659) (lf 1108016358136594502) (lf 12819226791)) (node (lf 1098999269653364932) (lf 9150539910550412492830) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16175194349) (lf 8265042170506912530496) (lf 16175194349) (lf 16175194349))) (node (node (lf 14161207443) (lf 3441021) (lf 8560172030501967134728) (lf 14161207443)) (node (lf 30239992635415) (lf 1135024762163740739) (lf 30239992635415) (lf 30239992635415)) (node (lf 16980353237) (lf 9371909852132142661672) (lf 16980353237) (lf 16980353237)) (node (lf 113039213253971786519593046) (lf 138553498501216) (lf 113039213253971786519593046) (lf 113039213253971786519593046))) (node (node (lf 14966579351) (lf 1080953531370700830) (lf 1044913185855422478) (lf 14966579351)) (node (lf 12953559221) (lf 1116988373152940048) (lf 12953559221) (lf 12953559221)) (node (lf 16443613413) (lf 9298167914032467279916) (lf 16443613413) (lf 16443613413)) (node (lf 14093884496544902529118) (lf 698136016963354636) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 1089541) (lf 3375405) (lf 137999849930790) (lf 1089541)) (node (lf 15637749927) (lf 954862087988478004) (lf 1062940778772873254) (lf 15637749927)) (node (lf 114362699776136) (lf 7379481342685233922078) (lf 114362699776136) (lf 114362699776136)) (node (lf 139104396091621) (lf 9150539922645040398388) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 13624254603) (lf 3490145) (lf 1130538761970434152) (lf 13624254603)) (node (lf 16174653609) (lf 1144024269602144328) (lf 16174653609) (lf 16174653609)) (node (lf 1108007568553951382) (lf 9372080983420424912926) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16577880243) (lf 8265105220901695832128) (lf 16577880243) (lf 16577880243))) (node (node (lf 117110136283269) (lf 94560953065488) (lf 666609714423037964) (lf 117110136283269)) (node (lf 1107989974220161190) (lf 1135039060579942512) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1826975) (lf 7084360466799689891884) (lf 1826975) (lf 1826975)) (node (lf 140204310323415) (lf 9150666041026793046100) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1351717) (lf 900827139132686376) (lf 1044916484390191124) (lf 1351717)) (node (lf 17114325151) (lf 963870381587218448) (lf 17114325151) (lf 17114325151)) (node (lf 6912794663) (lf 8264961095818015064110) (lf 6912794663) (lf 6912794663)) (node (lf 3260675) (lf 1130484879860072462) (lf 3260675) (lf 3260675)))) (node (node (node (lf 11074117765) (lf 3211577) (lf 138002668585016) (lf 11074117765)) (node (lf 11745452171) (lf 954863187500105782) (lf 135247849635896) (lf 11745452171)) (node (lf 130855844003982) (lf 9150395795362336374814) (lf 130855844003982) (lf 130855844003982)) (node (lf 69826438291503) (lf 8265006136212335362102) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 94567463469188) (lf 3178861) (lf 16846340214) (lf 94567463469188)) (node (lf 16308953267) (lf 16644333688) (lf 16308953267) (lf 16308953267)) (node (lf 1549304248285167688) (lf 7822230227550390878248) (lf 1549304248285167688) (lf 1549304248285167688)) (node (lf 136905641320661) (lf 138551887888456) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 12282159251) (lf 116561319460880) (lf 882782497342423052) (lf 12282159251)) (node (lf 11511308769138242404392) (lf 954849988058529808) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 942147) (lf 7822284272944942678060) (lf 942147) (lf 942147)) (node (lf 8121147449) (lf 9372026976508780085344) (lf 8121147449) (lf 8121147449))) (node (node (lf 125905692565637) (lf 783720896249823267) (lf 91269531746326) (lf 125905692565637)) (node (lf 1728707) (lf 1117002666804314128) (lf 1728707) (lf 1728707)) (node (lf 108807751488355205487591464) (lf 136351119769646) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3293449) (lf 16845488142) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4765048839) (lf 3178821) (lf 1130531062973005892) (lf 4765048839)) (node (lf 15906218149) (lf 954868679756480547) (lf 13153910852) (lf 15906218149)) (node (lf 5839167571) (lf 7896107270340352737310) (lf 5839167571) (lf 5839167571)) (node (lf 140203773452463) (lf 139650191573046) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 11745353871) (lf 3195253) (lf 82472499068936) (lf 11745353871)) (node (lf 134702322573461) (lf 1080980471888609364) (lf 134702322573461) (lf 134702322573461)) (node (lf 1826971) (lf 8855337967672552390696) (lf 1826971) (lf 1826971)) (node (lf 9298276040563618513076) (lf 9372026963314640552008) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1220745) (lf 878296495940796446) (lf 666610814874189838) (lf 1220745)) (node (lf 2056371) (lf 864785690750451728) (lf 2056371) (lf 2056371)) (node (lf 8929278100447367282850) (lf 131952938975276) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 2089211) (lf 85221278416904) (lf 2089211) (lf 2089211))) (node (node (lf 88859811120685952352403462) (lf 1080958479508570156) (lf 127553416003606) (lf 88859811120685952352403462)) (node (lf 1026937276495052932) (lf 1135024762163740688) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 136904835670185) (lf 9298239972726016966702) (lf 136904835670185) (lf 136904835670185)) (node (lf 3227927) (lf 1130538756333289492) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 1335429) (lf 3162407) (lf 90170355925028) (lf 1335429)) (node (lf 57728185999397) (lf 1008913530592428078) (lf 114360215797796) (lf 57728185999397)) (node (lf 7047028805) (lf 9297915704756752678942) (lf 7047028805) (lf 7047028805)) (node (lf 68726792478765) (lf 8855337974269622157364) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 11342520455) (lf 3211609) (lf 1007686) (lf 11342520455)) (node (lf 16040583343) (lf 954873083104755784) (lf 127557308317776) (lf 16040583343)) (node (lf 1098999269653250196) (lf 8855401012569777553438) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 132507057856721) (lf 117660629778496) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 3556941843) (lf 3383707) (lf 1107960283043250184) (lf 3556941843)) (node (lf 11437233557518980268054) (lf 1117015860944044067) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 8523620447) (lf 9371954888128416448552) (lf 8523620447) (lf 8523620447)) (node (lf 140204444672243) (lf 139654083887216) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 1843359) (lf 1116979577060089886) (lf 1107963581578133518) (lf 1843359)) (node (lf 16980091061) (lf 864790088797028368) (lf 16980091061) (lf 16980091061)) (node (lf 16443547813) (lf 9372026947921477763116) (lf 16443547813) (lf 16443547813)) (node (lf 140204310388959) (lf 1130494775330652172) (lf 140204310388959) (lf 140204310388959)))) (node (node (node (lf 4630585349) (lf 3359023) (lf 1062940781927301158) (lf 4630585349)) (node (lf 128104447385737) (lf 963877534721294388) (lf 114360350015526) (lf 128104447385737)) (node (lf 1044949476249731208) (lf 8264925058224903012382) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1135039063399416036) (lf 8855446060660679245876) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 1155085) (lf 3195235) (lf 1130534364192292972) (lf 1155085)) (node (lf 131953073684648) (lf 14362001443) (lf 131953073684648) (lf 131953073684648)) (node (lf 6510272597) (lf 8264916056523206393896) (lf 6510272597) (lf 6510272597)) (node (lf 68727597867123) (lf 8855446067257749012544) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 47830836371475) (lf 100066497314832) (lf 81373255860236) (lf 47830836371475)) (node (lf 9076653868811560468630) (lf 1135043453861691459) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1585320401457348688) (lf 9150395803058917769260) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 9372063017957968363734) (lf 9372062998708729348180) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 88253503491431971867082756) (lf 954870334661230632) (lf 936830091722801172) (lf 88253503491431971867082756)) (node (lf 175926223011896) (lf 1135007169977434128) (lf 175926223011896) (lf 175926223011896)) (node (lf 16577847527) (lf 105564793733166) (lf 16577847527) (lf 16577847527)) (node (lf 3326211) (lf 85221681070094) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13221798021) (lf 3391803) (lf 138004547862584) (lf 13221798021)) (node (lf 59926403964941) (lf 1008906378532012067) (lf 13959299128) (lf 59926403964941)) (node (lf 1712209) (lf 100066161770526) (lf 1712209) (lf 1712209)) (node (lf 16175194347) (lf 109963377180726) (lf 16175194347) (lf 16175194347))) (node (node (lf 17043571204103) (lf 3309933) (lf 9002641686692668473352) (lf 17043571204103)) (node (lf 31339638579221) (lf 16912449603) (lf 31339638579221) (lf 31339638579221)) (node (lf 1007709) (lf 7822239234749645635624) (lf 1007709) (lf 1007709)) (node (lf 134706483601589) (lf 8855392028460266979400) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 14429708439) (lf 131952334995472) (lf 1098955282677432332) (lf 14429708439)) (node (lf 1414197357230571562) (lf 1144001175226662928) (lf 1414197357230571562) (lf 1414197357230571562)) (node (lf 1990885) (lf 9150449846254446313516) (lf 1990885) (lf 1990885)) (node (lf 8121032761) (lf 9298276037806919712880) (lf 8121032761) (lf 8121032761))) (node (node (lf 8412490009117514285188) (lf 900814494413422636) (lf 882787995034877974) (lf 8412490009117514285188)) (node (lf 11953868501719538221060) (lf 14362001424) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 132506789404841) (lf 8265096203806836424750) (lf 132506789404841) (lf 132506789404841)) (node (lf 3326221) (lf 1130494775867523092) (lf 3326221) (lf 3326221)))) (node (node (node (lf 11208302727) (lf 3293509) (lf 1130534361507938372) (lf 11208302727)) (node (lf 1433647) (lf 963875884313002048) (lf 129755526299716) (lf 1433647)) (node (lf 14295916691) (lf 9298059819944828796958) (lf 14295916691) (lf 14295916691)) (node (lf 1974385) (lf 9298113876334496874550) (lf 1974385) (lf 1974385))) (node (node (lf 44531361898505) (lf 3211639) (lf 8560027915313891016712) (lf 44531361898505)) (node (lf 846776247694688404) (lf 1135023662652096547) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 2056395) (lf 117659019165736) (lf 2056395) (lf 2056395)) (node (lf 9298276040562678857908) (lf 123159530176596) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1269899) (lf 864780749256523806) (lf 738668408912248846) (lf 1269899)) (node (lf 9224227824150015983770) (lf 1008900880973791248) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 7047258181) (lf 7896161321232462676012) (lf 7047258181) (lf 7047258181)) (node (lf 68727329366109) (lf 137997836664840) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 127005875314855) (lf 1144021519279570988) (lf 747687701855387684) (lf 127005875314855)) (node (lf 12027736542807803314182) (lf 1144037459110920208) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 9150634525732254580904) (lf 7084369478396991160372) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3391773) (lf 747682760361295894) (lf 3391773) (lf 3391773)))))) (node (node (node (node (node (lf 90117) (lf 3359007) (lf 137998776188950) (lf 90117)) (node (lf 8486285992611741450374) (lf 864786796906020910) (lf 882795691481956388) (lf 8486285992611741450374)) (node (lf 4899528773) (lf 1144050653250650128) (lf 4899528773) (lf 4899528773)) (node (lf 7315742763) (lf 8855256909476329340980) (lf 7315742763) (lf 7315742763))) (node (node (lf 1122313) (lf 3260743) (lf 16845930564) (lf 1122313)) (node (lf 1360112928808026126) (lf 1008913531800387648) (lf 1071971067906097222) (lf 1360112928808026126)) (node (lf 7852433477) (lf 131951999451166) (lf 7852433477) (lf 7852433477)) (node (lf 1657386792662171752) (lf 9298167919530025418806) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1225023080250834952) (lf 3424633) (lf 8560036922513145774088) (lf 1225023080250834952)) (node (lf 1098981675319459988) (lf 1008923975214694486) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 8389402717) (lf 139649252048936) (lf 8389402717) (lf 8389402717)) (node (lf 69827109511223) (lf 123159664394326) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1302559) (lf 954852741804097566) (lf 91268994875406) (lf 1302559)) (node (lf 8389140541) (lf 810743593928343568) (lf 8389140541) (lf 8389140541)) (node (lf 7852564517) (lf 9371900847131911159852) (lf 7852564517) (lf 7852564517)) (node (lf 139104664527069) (lf 1130533257969762312) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 1597575) (lf 3457321) (lf 11007123492) (lf 1597575)) (node (lf 10920940888539839889416) (lf 1144021519413788718) (lf 1044926379994841126) (lf 10920940888539839889416)) (node (lf 57729796874249) (lf 94568603549726) (lf 57729796874249) (lf 57729796874249)) (node (lf 13429734148749317144620) (lf 123157382692916) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 900812293645844612) (lf 3391835) (lf 1130534362313244752) (lf 900812293645844612)) (node (lf 11745468585) (lf 963880277192015939) (lf 130857453863016) (lf 11745468585)) (node (lf 5839052823) (lf 9298167906335885885470) (lf 5839052823) (lf 5839052823)) (node (lf 1990771) (lf 139650862661696) (lf 1990771) (lf 1990771))) (node (node (lf 10182981059645083369476) (lf 3539327) (lf 127552476479496) (lf 10182981059645083369476)) (node (lf 100617327796375) (lf 1135030259721961539) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101321431) (lf 95669054717996) (lf 15101321431) (lf 15101321431)) (node (lf 140204444672183) (lf 9150548947436481200212) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 319523) (lf 1144021518340046878) (lf 82473304375316) (lf 319523)) (node (lf 12953575583) (lf 1080962874132037648) (lf 12953575583) (lf 12953575583)) (node (lf 7047274567) (lf 8264952088618760306734) (lf 7047274567) (lf 7047274567)) (node (lf 1148555359906676926) (lf 1130531059214909452) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 4630683653) (lf 3309875) (lf 11141341222) (lf 4630683653)) (node (lf 7181017131) (lf 1135006070465912884) (lf 936856480001851448) (lf 7181017131)) (node (lf 14027415695) (lf 6715425577628246376478) (lf 14027415695) (lf 14027415695)) (node (lf 1135039063399366828) (lf 9298239976024551850036) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 3020038157) (lf 3539301) (lf 1130537662861443182) (lf 3020038157)) (node (lf 3691421747) (lf 15033720928) (lf 3691421747) (lf 3691421747)) (node (lf 8120885321) (lf 7822203205952626606120) (lf 8120885321) (lf 8120885321)) (node (lf 68727329300533) (lf 9298276011418640646208) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 10256632915856606773254) (lf 286736) (lf 9002749775282748817420) (lf 10256632915856606773254)) (node (lf 66524816023607) (lf 1144052856904466556) (lf 66524816023607) (lf 66524816023607)) (node (lf 876645) (lf 7822239236948668891180) (lf 876645) (lf 876645)) (node (lf 9372058511608756486326) (lf 9371954913417183887446) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 99517413531813) (lf 1080956280485314600) (lf 9932685332) (lf 99517413531813)) (node (lf 1597507) (lf 1116998268757737488) (lf 1597507) (lf 1597507)) (node (lf 62129454243881) (lf 7896107279136445759534) (lf 62129454243881) (lf 62129454243881)) (node (lf 3547567) (lf 936833944174329870) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2617319431) (lf 3375425) (lf 138005219033144) (lf 2617319431)) (node (lf 11068532865973856059404) (lf 1135007172595253302) (lf 15972810808) (lf 11068532865973856059404)) (node (lf 1513271052884049936) (lf 105563719991326) (lf 1513271052884049936) (lf 1513271052884049936)) (node (lf 17114734831) (lf 9298059833138968330294) (lf 17114734831) (lf 17114734831))) (node (node (lf 9961448981879698046982) (lf 3285391) (lf 78074452492296) (lf 9961448981879698046982)) (node (lf 64325255864341) (lf 17047249022) (lf 64325255864341) (lf 64325255864341)) (node (lf 1810643) (lf 9371765736944066543656) (lf 1810643) (lf 1810643)) (node (lf 136905641205941) (lf 8855401035659521736776) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 118209782145171) (lf 138546787147792) (lf 9395814412) (lf 118209782145171)) (node (lf 2056381) (lf 1080956277062172688) (lf 2056381) (lf 2056381)) (node (lf 1892547) (lf 7896107278036934131756) (lf 1892547) (lf 1892547)) (node (lf 16712122612) (lf 1130480481410842632) (lf 16712122612) (lf 16712122612))) (node (node (lf 25841275035655) (lf 954857684640038947) (lf 1062931982679851030) (lf 25841275035655)) (node (lf 117111478853765) (lf 17046683664) (lf 117111478853765) (lf 117111478853765)) (node (lf 132506789388489) (lf 8855401021365870575662) (lf 132506789388489) (lf 132506789388489)) (node (lf 3457297) (lf 1044920335634071572) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 548871) (lf 3490079) (lf 1130533258909286422) (lf 548871)) (node (lf 31338833174565) (lf 13087653934) (lf 882795691616272420) (lf 31338833174565)) (node (lf 44535120453641) (lf 6715371534432717832222) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906726091) (lf 8265006135112823734324) (lf 15906726091) (lf 15906726091))) (node (node (lf 40133315338245) (lf 3244363) (lf 138004279394374) (lf 40133315338245)) (node (lf 11745452199) (lf 1135012667535679552) (lf 1108013059601662022) (lf 11745452199)) (node (lf 134704470319301) (lf 7896161313535881281566) (lf 134704470319301) (lf 134704470319301)) (node (lf 1657386792527921232) (lf 9372080996614564446262) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 12013707411) (lf 3375485) (lf 1044909887320424456) (lf 12013707411)) (node (lf 31339772698647) (lf 1117010363385823299) (lf 31339772698647) (lf 31339772698647)) (node (lf 1024093) (lf 9371900844932887904296) (lf 1024093) (lf 1024093)) (node (lf 69826975162455) (lf 139652339056726) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 157236471259150) (lf 963877533244899358) (lf 882783596988366862) (lf 157236471259150)) (node (lf 499757) (lf 954858784151683088) (lf 499757) (lf 499757)) (node (lf 16443580645) (lf 9371909854331165917228) (lf 16443580645) (lf 16443580645)) (node (lf 1139548160517701820) (lf 10402988040) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 1335443) (lf 3244331) (lf 882796796832153638) (lf 1335443)) (node (lf 92919941079177) (lf 12080930868) (lf 107763280150566) (lf 92919941079177)) (node (lf 128106595131529) (lf 9297933719155262193694) (lf 128106595131529) (lf 128106595131529)) (node (lf 139104396091627) (lf 139650057355316) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 2885804043) (lf 3375457) (lf 1130533264412213352) (lf 2885804043)) (node (lf 16174669993) (lf 1117002669690388552) (lf 135255768875116) (lf 16174669993)) (node (lf 135804116164759) (lf 9372026940224896368670) (lf 135804116164759) (lf 135804116164759)) (node (lf 16577896691) (lf 9150539929242110165056) (lf 16577896691) (lf 16577896691))) (node (node (lf 12147925125) (lf 89620801110032) (lf 6124958620587021942796) (lf 12147925125)) (node (lf 135802505322663) (lf 1117024662070427760) (lf 135802505322663) (lf 135802505322663)) (node (lf 17114587351) (lf 8855220876281263800364) (lf 17114587351) (lf 17114587351)) (node (lf 140204310421719) (lf 9150593983432754987092) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1368227) (lf 810740302842593320) (lf 747678906701889556) (lf 1368227)) (node (lf 17114325175) (lf 900819985864507408) (lf 17114325175) (lf 17114325175)) (node (lf 7449927719) (lf 100067235512366) (lf 7449927719) (lf 7449927719)) (node (lf 3195139) (lf 1130537656284774412) (lf 3195139) (lf 3195139)))) (node (node (node (lf 11074084997) (lf 3424567) (lf 10402447416) (lf 11074084997)) (node (lf 11745468587) (lf 900819991971561526) (lf 127550328717368) (lf 11745468587)) (node (lf 16040681615) (lf 7896017198347805163550) (lf 16040681615) (lf 16040681615)) (node (lf 62129856897071) (lf 9372080995515052818484) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 9463480452) (lf 3260777) (lf 1130538762775740532) (lf 9463480452)) (node (lf 12148170899) (lf 16107462768) (lf 12148170899) (lf 12148170899)) (node (lf 8120967241) (lf 9371729708147047514152) (lf 8120967241) (lf 8120967241)) (node (lf 112434528969722038816768052) (lf 123158724870216) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 10256777044239291965446) (lf 116553869975568) (lf 7674593209172499939340) (lf 10256777044239291965446)) (node (lf 66524279119913) (lf 864777994168942608) (lf 66524279119913) (lf 66524279119913)) (node (lf 843843) (lf 9150404810258172526636) (lf 843843) (lf 843843)) (node (lf 66528440393785) (lf 9372081014206750490710) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 125906229469349) (lf 1135014319756378152) (lf 738672806958759958) (lf 125906229469349)) (node (lf 680003) (lf 963880277192015888) (lf 680003) (lf 680003)) (node (lf 108807751488355205487820872) (lf 117659421818926) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3178761) (lf 1071941932995690510) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4764852231) (lf 3506497) (lf 138001863196740) (lf 4764852231)) (node (lf 15906218155) (lf 12886237248) (lf 1044942872669372484) (lf 15906218155)) (node (lf 132506252353737) (lf 9150449838557864919070) (lf 132506252353737) (lf 132506252353737)) (node (lf 140203773485231) (lf 131953610063926) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 96217938911367) (lf 3457393) (lf 81372987424776) (lf 96217938911367)) (node (lf 93091568025198314593337364) (lf 1008922875703066708) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1827027) (lf 7822320299542938452008) (lf 1827027) (lf 1827027)) (node (lf 139104664330421) (lf 9298167929425630068808) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1237141) (lf 756694358199435294) (lf 127552744914956) (lf 1237141)) (node (lf 2056383) (lf 783720896249823248) (lf 2056383) (lf 2056383)) (node (lf 1925283) (lf 116559775957036) (lf 1925283) (lf 1925283)) (node (lf 1024123) (lf 738675560167014408) (lf 1024123) (lf 1024123))) (node (node (lf 56628003266567) (lf 1008900880973791267) (lf 9076734915458884042774) (lf 56628003266567)) (node (lf 954873085387358340) (lf 1135023662652096528) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 136905372803273) (lf 9150593962542034059310) (lf 136905372803273) (lf 136905372803273)) (node (lf 3195157) (lf 1071941933398343700) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1106053) (lf 3260709) (lf 747687708499165220) (lf 1106053)) (node (lf 57728185999399) (lf 1008901980485435427) (lf 1071946878650204196) (lf 57728185999399)) (node (lf 5436416069) (lf 8264898036627138740254) (lf 5436416069) (lf 5436416069)) (node (lf 9224444023324234301610) (lf 109963242962996) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9740205152082650513412) (lf 3211601) (lf 138004682096710) (lf 9740205152082650513412)) (node (lf 11745419407) (lf 13423108168) (lf 16375513158) (lf 11745419407)) (node (lf 990909030104334484) (lf 9298113863140357341214) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 132507192074449) (lf 8855337980866691924032) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 14161436819) (lf 3506557) (lf 107761266884616) (lf 14161436819)) (node (lf 65424633258023) (lf 1144031966183538774) (lf 65424633258023) (lf 65424633258023)) (node (lf 138553499295956) (lf 8855446054063609479208) (lf 138553499295956) (lf 138553499295956)) (node (lf 113039213253971786519461942) (lf 139653010145376) (lf 113039213253971786519461942) (lf 113039213253971786519461942))) (node (node (lf 12819095695) (lf 1080971123556745246) (lf 1062927584633339918) (lf 12819095695)) (node (lf 12953559213) (lf 1135002771930857488) (lf 12953559213) (lf 12953559213)) (node (lf 15906676933) (lf 9371954890327439704108) (lf 15906676933) (lf 15906676933)) (node (lf 1720444884832141422) (lf 1130484879725854732) (lf 1720444884832141422) (lf 1720444884832141422)))) (node (node (node (lf 872488965) (lf 3391789) (lf 1130517866820010022) (lf 872488965)) (node (lf 128104447402121) (lf 954870335466537012) (lf 1071947978161831974) (lf 128104447402121)) (node (lf 1044949476249731208) (lf 95668115193886) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 132507057823917) (lf 9298113875234985246772) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 11476787339) (lf 3514795) (lf 15570526312) (lf 11476787339)) (node (lf 16174817453) (lf 14228414548) (lf 16174817453) (lf 16174817453)) (node (lf 135254360342678) (lf 6715389554328785485864) (lf 135254360342678) (lf 135254360342678)) (node (lf 16309182643) (lf 8855401031261475225664) (lf 16309182643) (lf 16309182643))) (node (node (lf 954862087049461892) (lf 94568939094032) (lf 7231790286609372577804) (lf 954862087049461892)) (node (lf 1107989974220161174) (lf 1144046257687216240) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 17114587295) (lf 98967589650476) (lf 17114587295) (lf 17114587295)) (node (lf 140204310323383) (lf 9298239993616737894484) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 29140078370853) (lf 11275624488) (lf 9932570644) (lf 29140078370853)) (node (lf 1581121) (lf 1008906378532012048) (lf 1581121) (lf 1581121)) (node (lf 16040927463) (lf 8855256906177794457646) (lf 16040927463) (lf 16040927463)) (node (lf 3285391) (lf 1130485979371716622) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13221601413) (lf 3277113) (lf 127553751547960) (lf 13221601413)) (node (lf 15772016811) (lf 963870386754863158) (lf 573496) (lf 15772016811)) (node (lf 1071978771065159822) (lf 9297969747952281223198) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 110621361578709332567834670) (lf 8855301946572114755638) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 11543879812) (lf 3195245) (lf 6124949611188743929864) (lf 11543879812)) (node (lf 8929043885775664726162) (lf 16643981379) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1549304248956272712) (lf 8264952085320225423400) (lf 1549304248956272712) (lf 1549304248956272712)) (node (lf 136905641320629) (lf 139651399532616) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 14429642899) (lf 117660831105040) (lf 76970512023564) (lf 14429642899)) (node (lf 11511308769138242388008) (lf 1080950779503951888) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 106994141370981130044981282) (lf 7896071249239915102252) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8121131113) (lf 9298276029010826690656) (lf 8121131113) (lf 8121131113))) (node (node (lf 125906229436549) (lf 810742501865848876) (lf 82468070162454) (lf 125906229436549)) (node (lf 1613893) (lf 1135017065582231568) (lf 1613893) (lf 1613893)) (node (lf 108807751488355205353373736) (lf 138550143057966) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3326217) (lf 1130485979774369812) (lf 3326217) (lf 3326217)))) (node (node (node (lf 79187223900077411688054791) (lf 3195205) (lf 1062957274601717828) (lf 79187223900077411688054791)) (node (lf 12684992653) (lf 954868685058244672) (lf 8560226106682844512324) (lf 12684992653)) (node (lf 5839151123) (lf 8265042151815214858270) (lf 5839151123) (lf 5839151123)) (node (lf 16040911023) (lf 8265096208204882935862) (lf 16040911023) (lf 16040911023))) (node (node (lf 783713206178758790) (lf 3228021) (lf 6125057697579801018376) (lf 783713206178758790)) (node (lf 103915996881045) (lf 1117009266760155220) (lf 103915996881045) (lf 103915996881045)) (node (lf 1728715) (lf 9150485872852442087464) (lf 1728715) (lf 1728715)) (node (lf 9298276040563618382004) (lf 9298276015816687157320) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 10067542152) (lf 810737553727979550) (lf 675618014128947214) (lf 10067542152)) (node (lf 1400987) (lf 900814488306286608) (lf 1400987) (lf 1400987)) (node (lf 1876069) (lf 136350985551916) (lf 1876069) (lf 1876069)) (node (lf 2056435) (lf 137997836550152) (lf 2056435) (lf 2056435))) (node (node (lf 100617059377319) (lf 1116987276527599660) (lf 129752439291926) (lf 100617059377319)) (node (lf 56630687883271) (lf 1080987063388209168) (lf 56630687883271) (lf 56630687883271)) (node (lf 9150666052579048063176) (lf 9372026949020989390894) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3277079) (lf 10403086356) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 1597573) (lf 3260711) (lf 137999715713060) (lf 1597573)) (node (lf 57727112224777) (lf 1080971124630487086) (lf 127554355527716) (lf 57727112224777)) (node (lf 4899512329) (lf 9371702681051725103134) (lf 4899512329) (lf 4899512329)) (node (lf 68727060930661) (lf 9150485879449511854132) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 13490004103) (lf 3277145) (lf 2056262) (lf 13490004103)) (node (lf 16040452239) (lf 954873077803057219) (lf 129756331606096) (lf 16040452239)) (node (lf 1761367) (lf 9150548917749667250206) (lf 1761367) (lf 1761367)) (node (lf 16175177961) (lf 123158187999296) (lf 16175177961) (lf 16175177961))) (node (node (lf 5704425491) (lf 3408255) (lf 9127378952) (lf 5704425491)) (node (lf 11437512781245968695334) (lf 1117015860944044099) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 6510338079) (lf 9298275998224501112872) (lf 6510338079) (lf 6510338079)) (node (lf 136905775538391) (lf 138555109113976) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 1843393) (lf 1116999920575774750) (lf 114358739402766) (lf 1843393)) (node (lf 16980091053) (lf 900818886352863248) (lf 16980091053) (lf 16980091053)) (node (lf 15369543845) (lf 9298276000423524368428) (lf 15369543845) (lf 15369543845)) (node (lf 140204310388927) (lf 85221546852364) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 1409392645) (lf 3408175) (lf 1130533259983028262) (lf 1409392645)) (node (lf 15637749897) (lf 1008905283517022260) (lf 127554489745446) (lf 15637749897)) (node (lf 1486246156182241290) (lf 8855220868584682405918) (lf 1486246156182241290) (lf 1486246156182241290)) (node (lf 9298240007368016167084) (lf 9150593965840568942644) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1140957195) (lf 3228003) (lf 1099008061853302892) (lf 1140957195)) (node (lf 131954281660588) (lf 14362632278) (lf 131954281660588) (lf 131954281660588)) (node (lf 5839167561) (lf 9150359772062875484200) (lf 5839167561) (lf 5839167561)) (node (lf 68727329415221) (lf 9150593972437638709312) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 30238650327047) (lf 105564055535632) (lf 7674521151578461880332) (lf 30238650327047)) (node (lf 35737953558581) (lf 1135043458626453624) (lf 35737953558581) (lf 35737953558581)) (node (lf 15101321425) (lf 9297969755648862617644) (lf 15101321425) (lf 15101321425)) (node (lf 9372063017957968363702) (lf 9372081013107238862932) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 88255274414894044227608610) (lf 963862690173468712) (lf 1044916484390305812) (lf 88255274414894044227608610)) (node (lf 21475369020) (lf 1144014369366392848) (lf 21475369020) (lf 21475369020)) (node (lf 16040911015) (lf 7896071250339426730030) (lf 16040911015) (lf 16040911015)) (node (lf 3350935) (lf 137998239203342) (lf 3350935) (lf 3350935)))) (node (node (node (lf 7231862348606289805445) (lf 3473723) (lf 130852286480440) (lf 7231862348606289805445)) (node (lf 59926403915789) (lf 1008906383028650038) (lf 1071984262045827128) (lf 59926403915789)) (node (lf 62128917192777) (lf 7896026205547059920926) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507192090799) (lf 7822320307239519846454) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 25840603766799) (lf 3342701) (lf 76974940848136) (lf 25840603766799)) (node (lf 29140480991253) (lf 16913031292) (lf 29140480991253) (lf 29140480991253)) (node (lf 1007711) (lf 7896026211044618059816) (lf 1007711) (lf 1007711)) (node (lf 139104933028069) (lf 9150539933640156676168) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 12282159239) (lf 131954482479120) (lf 9395699724) (lf 12282159239)) (node (lf 1564861) (lf 819747494782369808) (lf 1564861) (lf 1564861)) (node (lf 1876163) (lf 9298023798844391161900) (lf 1876163) (lf 1876163)) (node (lf 13872496543863466164280) (lf 9372081028500401651824) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 8412526037914533249156) (lf 11543085091) (lf 9076680872263355498518) (lf 8412526037914533249156)) (node (lf 11953940559313576148996) (lf 15033171984) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 136904835915977) (lf 8855392014166615818286) (lf 136904835915977) (lf 136904835915977)) (node (lf 3244303) (lf 85222083723284) (lf 3244303) (lf 3244303)))) (node (node (node (lf 10134610055) (lf 3342661) (lf 1130537660042870852) (lf 10134610055)) (node (lf 25841409253391) (lf 963877535526600768) (lf 130855037943876) (lf 25841409253391)) (node (lf 16309215443) (lf 9371846796239801221150) (lf 16309215443) (lf 16309215443)) (node (lf 62129856946281) (lf 8265105215404137693238) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 44531361882121) (lf 3228023) (lf 90169080578056) (lf 44531361882121)) (node (lf 1098981675319574692) (lf 1135023665269669972) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1663131) (lf 123156577386536) (lf 1663131) (lf 1663131)) (node (lf 2023543) (lf 131955623329876) (lf 2023543) (lf 2023543))) (node (node (lf 156134677839884) (lf 900809546275553310) (lf 8560027918612425900046) (lf 156134677839884)) (node (lf 1548349) (lf 1080958476085461008) (lf 1548349) (lf 1548349)) (node (lf 7047258149) (lf 8265096202707324796972) (lf 7047258149) (lf 7047258149)) (node (lf 14020088513050675347516) (lf 936833943771676680) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 100617059360903) (lf 810743601377476654) (lf 7231871364596804927524) (lf 100617059360903)) (node (lf 98531217821732469624815622) (lf 1117024657037197328) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9150666052579047833768) (lf 7379517383576880857140) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3440925) (lf 1130494776001740822) (lf 3440925) (lf 3440925)))))) (node (node (node (node (node (lf 155653) (lf 3408159) (lf 1044920335768289302) (lf 155653)) (node (lf 8486322021408760414342) (lf 900815587817930787) (lf 1044925280483213348) (lf 8486322021408760414342)) (node (lf 57729259987013) (lf 1144052852273938448) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449960523) (lf 9297978767246163886132) (lf 7449960523) (lf 7449960523))) (node (node (lf 22541129293831) (lf 3293511) (lf 114359611818054) (lf 22541129293831)) (node (lf 1360147563759878182) (lf 1080969474624847936) (lf 1107999865461932102) (lf 1360147563759878182)) (node (lf 5704818709) (lf 136350046027806) (lf 5704818709) (lf 5704818709)) (node (lf 13577312605488510992464) (lf 9371954895824997842998) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1204243) (lf 3449251) (lf 91268592222216) (lf 1204243)) (node (lf 1499191) (lf 1008923977362178134) (lf 1499191) (lf 1499191)) (node (lf 794717) (lf 7896161319033439420456) (lf 794717) (lf 794717)) (node (lf 66528440148023) (lf 131955757547606) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 157232243326990) (lf 954849988058832926) (lf 78070023651342) (lf 157232243326990)) (node (lf 4094074925) (lf 819750793317302288) (lf 4094074925) (lf 4094074925)) (node (lf 6778560549) (lf 8265105209906579554348) (lf 6778560549) (lf 6778560549)) (node (lf 1139548161054703836) (lf 1130534357481406472) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 1204363) (lf 3506473) (lf 16845668388) (lf 1204363)) (node (lf 10920940896786378440712) (lf 819754099167117364) (lf 1098969576328593446) (lf 10920940896786378440712)) (node (lf 7047028745) (lf 7822194193255813709854) (lf 7047028745) (lf 7047028745)) (node (lf 13429788193594314407980) (lf 131953475846196) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 1138699) (lf 3490139) (lf 1130538760359821392) (lf 1138699)) (node (lf 12953444525) (lf 963880284506996808) (lf 134155988795496) (lf 12953444525)) (node (lf 7986667543) (lf 9371954882630858309662) (lf 7986667543) (lf 7986667543)) (node (lf 7986913395) (lf 7896161332227578953792) (lf 7986913395) (lf 7986913395))) (node (node (lf 12147925139) (lf 1335363) (lf 129751499767816) (lf 12147925139)) (node (lf 135801968418983) (lf 1135030264486920288) (lf 135801968418983) (lf 135801968418983)) (node (lf 1843423) (lf 7822203208151649861676) (lf 1843423) (lf 1843423)) (node (lf 136905775440087) (lf 9298122900026426048596) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 352291) (lf 774711505823563816) (lf 6125057704176870785044) (lf 352291)) (node (lf 17114341567) (lf 1116991671687872528) (lf 17114341567) (lf 17114341567)) (node (lf 7047274535) (lf 8855247898978539700270) (lf 7047274535) (lf 7047274535)) (node (lf 9408965512754617893054) (lf 1062934733606715404) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 4630814725) (lf 3391797) (lf 16845684774) (lf 4630814725)) (node (lf 3154468875) (lf 1144013272338382900) (lf 1044942872669356088) (lf 3154468875)) (node (lf 16040845521) (lf 7379508364282998194206) (lf 16040845521) (lf 16040845521)) (node (lf 1957999) (lf 9372026952319524274228) (lf 1957999) (lf 1957999))) (node (node (lf 3020005381) (lf 3178857) (lf 1108016360619688046) (lf 3020005381)) (node (lf 3691405331) (lf 15033172035) (lf 3691405331) (lf 3691405331)) (node (lf 6510256201) (lf 8264925063722461151272) (lf 6510256201) (lf 6510256201)) (node (lf 68727329169461) (lf 9372062987713613070400) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10256777031044682629126) (lf 1335312) (lf 90169349013516) (lf 10256777031044682629126)) (node (lf 66524279136297) (lf 756691601501437968) (lf 66524279136297) (lf 66524279136297)) (node (lf 942181) (lf 7896026213243641315372) (lf 942181) (lf 942181)) (node (lf 2039929) (lf 9150666042126304673878) (lf 2039929) (lf 2039929))) (node (node (lf 95119098552453) (lf 1080971124227833896) (lf 114359142055956) (lf 95119098552453)) (node (lf 565315) (lf 1135012667535654928) (lf 565315) (lf 565315)) (node (lf 66528037642313) (lf 9298059828740921819182) (lf 66528037642313) (lf 66528037642313)) (node (lf 3358983) (lf 1044920335231418382) (lf 3358983) (lf 3358983)))) (node (node (node (lf 4764803079) (lf 3408193) (lf 1269816) (lf 4764803079)) (node (lf 11068532865973856010252) (lf 1135007169977540662) (lf 16375513144) (lf 11068532865973856010252)) (node (lf 15101206729) (lf 7822284265248361283614) (lf 15101206729) (lf 15101206729)) (node (lf 140203907735727) (lf 116560447045686) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 96217938911371) (lf 3309935) (lf 6051198663690790535176) (lf 96217938911371)) (node (lf 64324987297813) (lf 963886879429279828) (lf 64324987297813) (lf 64324987297813)) (node (lf 1810635) (lf 105564391079976) (lf 1810635) (lf 1810635)) (node (lf 136905641074869) (lf 9150548940839411433544) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 100615985488007) (lf 138551552344080) (lf 8560226075896518934540) (lf 100615985488007)) (node (lf 1564851) (lf 1116985074618007568) (lf 1564851) (lf 1564851)) (node (lf 1892515) (lf 8265042159511796252716) (lf 1892515) (lf 1892515)) (node (lf 136905708437736) (lf 698136016694919176) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 30239321546759) (lf 954857689941966892) (lf 1071939182068809750) (lf 30239321546759)) (node (lf 125907571875973) (lf 1008922871206674448) (lf 125907571875973) (lf 125907571875973)) (node (lf 136904835899593) (lf 9150548926545760272430) (lf 136904835899593) (lf 136904835899593)) (node (lf 3490065) (lf 1130531059751780372) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 548875) (lf 3522847) (lf 1130534358420930582) (lf 548875)) (node (lf 22542605918217) (lf 954858784151683107) (lf 107763145932836) (lf 22542605918217)) (node (lf 7047028807) (lf 7379454321087469649950) (lf 7047028807) (lf 7047028807)) (node (lf 15906726059) (lf 8855301945472603127860) (lf 15906726059) (lf 15906726059))) (node (node (lf 40134926016521) (lf 3293515) (lf 129752774836294) (lf 40134926016521)) (node (lf 11745452175) (lf 1135014321366990912) (lf 15570108486) (lf 11745452175)) (node (lf 134705007206597) (lf 8265096195010743402526) (lf 134705007206597) (lf 134705007206597)) (node (lf 132507192107241) (lf 109964048269376) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 14161191059) (lf 3391869) (lf 9127264264) (lf 14161191059)) (node (lf 65424767508519) (lf 1117010368419266646) (lf 65424767508519) (lf 65424767508519)) (node (lf 15101305045) (lf 8265105207707556298792) (lf 15101305045) (lf 15101305045)) (node (lf 69826975031351) (lf 131956428636256) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1288081172555022350) (lf 1008895937332641822) (lf 107761669537806) (lf 1288081172555022350)) (node (lf 8389107757) (lf 1008901980485435408) (lf 8389107757) (lf 8389107757)) (node (lf 15638241477) (lf 8855446056262632734764) (lf 15638241477) (lf 15638241477)) (node (lf 9335178535360133824700) (lf 9127813128) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1597587) (lf 3309867) (lf 1130511269750145062) (lf 1597587)) (node (lf 128104447402149) (lf 12080144436) (lf 936839987327451174) (lf 128104447402149)) (node (lf 128107132035209) (lf 9371720695450234617886) (lf 128107132035209) (lf 128107132035209)) (node (lf 132507057873069) (lf 8265096207105371308084) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 5033287691) (lf 3408225) (lf 1071984265065775208) (lf 5033287691)) (node (lf 16174817455) (lf 1135017068199903304) (lf 135255903092846) (lf 16174817455)) (node (lf 135254830145746) (lf 9298275992726942973982) (lf 135254830145746) (lf 135254830145746)) (node (lf 16443662547) (lf 9298113881832055013440) (lf 16443662547) (lf 16443662547))) (node (node (lf 14295408773) (lf 92369915805712) (lf 78074720927756) (lf 14295408773)) (node (lf 135801968320663) (lf 1135039058432458864) (lf 135801968320663) (lf 135801968320663)) (node (lf 14967038111) (lf 9297942734051098345516) (lf 14967038111) (lf 14967038111)) (node (lf 140204310421687) (lf 9298167936022699835476) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1400995) (lf 864783498371137576) (lf 91269397528596) (lf 1400995)) (node (lf 12819226783) (lf 12214255632) (lf 12819226783) (lf 12819226783)) (node (lf 7986798663) (lf 7822239238048180518958) (lf 7986798663) (lf 7986798663)) (node (lf 3219847) (lf 10403020812) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13221568645) (lf 3473719) (lf 16844898360) (lf 13221568645)) (node (lf 11611234443) (lf 12215148598) (lf 130849266253880) (lf 11611234443)) (node (lf 130856783577290) (lf 8264952079822667284510) (lf 130856783577290) (lf 130856783577290)) (node (lf 69826572574767) (lf 105565330604086) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 94567463469188) (lf 3309929) (lf 16846323828) (lf 94567463469188)) (node (lf 16308936883) (lf 16107044931) (lf 16308936883) (lf 16308936883)) (node (lf 12691900407449786155080) (lf 7379508369780556333096) (lf 12691900407449786155080) (lf 12691900407449786155080)) (node (lf 112434676557187076642734132) (lf 131954818023496) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 84023517546408279781031942) (lf 116559171977232) (lf 8560036924712169029644) (lf 84023517546408279781031942)) (node (lf 66524816023593) (lf 900806791724777488) (lf 66524816023593) (lf 66524816023593)) (node (lf 942187) (lf 7379562415175108132908) (lf 942187) (lf 942187)) (node (lf 8121147497) (lf 9150666047623862812768) (lf 8121147497) (lf 8121147497))) (node (node (lf 99517413499013) (lf 1144006675268616232) (lf 90170020102166) (lf 99517413499013)) (node (lf 1614019) (lf 1008916274136809488) (lf 1614019) (lf 1614019)) (node (lf 108807456308923179341512744) (lf 123156980039726) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3211529) (lf 1130534357884059662) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2617434119) (lf 3522881) (lf 1130517868833275972) (lf 2617434119)) (node (lf 12684992677) (lf 12885450816) (lf 1071964470836248644) (lf 12684992677)) (node (lf 131956429430984) (lf 109961766567966) (lf 131956429430984) (lf 131956429430984)) (node (lf 16040943791) (lf 136351656640566) (lf 16040943791) (lf 16040943791))) (node (node (lf 10671480967) (lf 3482023) (lf 6124994647185017716744) (lf 10671480967)) (node (lf 99517816152213) (lf 1008922877850550356) (lf 99517816152213) (lf 99517816152213)) (node (lf 1827019) (lf 7896107275837910876200) (lf 1827019) (lf 1827019)) (node (lf 134705544077493) (lf 9371954905720602493000) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 10134659209) (lf 878294296917508126) (lf 129751768203276) (lf 10134659209)) (node (lf 1466539) (lf 810742494416699408) (lf 1466539) (lf 1466539)) (node (lf 1990851) (lf 117659287601196) (lf 1990851) (lf 1990851)) (node (lf 1040507) (lf 747682759421771784) (lf 1040507) (lf 1040507))) (node (node (lf 88859811084653856798556166) (lf 1008900885470511148) (lf 114359276273686) (lf 88859811084653856798556166)) (node (lf 1026930679425286276) (lf 1144030862041055248) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 136905372803241) (lf 9298167915131978907694) (lf 136905372803241) (lf 136905372803241)) (node (lf 3277077) (lf 1130534358286712852) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1138821) (lf 3309861) (lf 90170355810340) (lf 1138821)) (node (lf 57727112241161) (lf 1008901984982138926) (lf 1107975676206039076) (lf 57727112241161)) (node (lf 57729796874309) (lf 8855193846986918133790) (lf 57729796874309) (lf 57729796874309)) (node (lf 1941613) (lf 7896107282434980642868) (lf 1941613) (lf 1941613))) (node (node (lf 9740205152083120300038) (lf 3244369) (lf 138005219033158) (lf 9740205152083120300038)) (node (lf 16040452263) (lf 13422362691) (lf 16509747270) (lf 16040452263)) (node (lf 1098999269653364884) (lf 9371900839435329765406) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16175194345) (lf 9150485886046581620800) (lf 16175194345) (lf 16175194345))) (node (node (lf 7748434236364146507923) (lf 3539325) (lf 936823494653034504) (lf 7748434236364146507923)) (node (lf 65424633258007) (lf 1080987063388209187) (lf 65424633258007) (lf 65424633258007)) (node (lf 1826911) (lf 9150593959243499175976) (lf 1826911) (lf 1826911)) (node (lf 113038991888536552793096246) (lf 136355548954736) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 8191210140077751713934) (lf 1116979577059827742) (lf 1071934784022298638) (lf 8191210140077751713934)) (node (lf 16980123837) (lf 1144009971319816208) (lf 16980123837) (lf 16980123837)) (node (lf 15906676901) (lf 9150666019036560490540) (lf 15906676901) (lf 15906676901)) (node (lf 1720444884832141406) (lf 738675560435449868) (lf 1720444884832141406) (lf 1720444884832141406)))) (node (node (node (lf 1409359877) (lf 3457325) (lf 1044926383417786406) (lf 1409359877)) (node (lf 11342749833) (lf 963869287243235380) (lf 1098969576328708134) (lf 11342749833)) (node (lf 127556839309448) (lf 7822203200455068467230) (lf 127556839309448) (lf 127556839309448)) (node (lf 139104396091565) (lf 8265105214304626065460) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 13624270987) (lf 3539297) (lf 16846225512) (lf 13624270987)) (node (lf 16174817449) (lf 14227767363) (lf 16174817449) (lf 16174817449)) (node (lf 135254830145686) (lf 7084324435803647606824) (lf 135254830145686) (lf 135254830145686)) (node (lf 9224480056519836713138) (lf 9150548936441364922432) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1237015) (lf 98959536447504) (lf 7674512144379207122956) (lf 1237015)) (node (lf 1107986125593821334) (lf 1144046259834699888) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1843297) (lf 7822230229749414133804) (lf 1843297) (lf 1843297)) (node (lf 140204310192311) (lf 9372026969911710318676) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 29139809902597) (lf 13087604776) (lf 882786895523250196) (lf 29139809902597)) (node (lf 175926223011896) (lf 1080963973643681808) (lf 175926223011896) (lf 175926223011896)) (node (lf 16577798375) (lf 9297978763947629002798) (lf 16577798375) (lf 16577798375)) (node (lf 3293443) (lf 747682759824424974) (lf 3293443) (lf 3293443)))) (node (node (node (lf 11074183301) (lf 3309881) (lf 138004279394360) (lf 11074183301)) (node (lf 8633859947400709554314) (lf 963870381587324982) (lf 1044949469739221048) (lf 8633859947400709554314)) (node (lf 130856783577230) (lf 9371756724247253647390) (lf 130856783577230) (lf 130856783577230)) (node (lf 13503521126143666995246) (lf 9150449851752004452406) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 1171471) (lf 3244397) (lf 630578719320277000) (lf 1171471)) (node (lf 1482805) (lf 16644595832) (lf 1482805) (lf 1482805)) (node (lf 1549304248956256328) (lf 7379517376979811090472) (lf 1549304248956256328) (lf 1549304248956256328)) (node (lf 139104664576213) (lf 7896161336625625464904) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10671546503) (lf 123156241842192) (lf 936825693676175372) (lf 10671546503)) (node (lf 499755) (lf 1116979577059786768) (lf 499755) (lf 499755)) (node (lf 1892581) (lf 8265006130714777223212) (lf 1892581) (lf 1892581)) (node (lf 66528306077753) (lf 9372063005305799114848) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 6641602578041397330052) (lf 819749701120606252) (lf 1107967979624529942) (lf 6641602578041397330052)) (node (lf 55531042021381) (lf 1144024264971190288) (lf 55531042021381) (lf 55531042021381)) (node (lf 136905372803303) (lf 139649654702126) (lf 136905372803303) (lf 136905372803303)) (node (lf 3178765) (lf 738675560972320788) (lf 3178765) (lf 3178765)))) (node (node (node (lf 9597689991) (lf 3227973) (lf 1130533261996294212) (lf 9597689991)) (node (lf 15906218125) (lf 954868679756505152) (lf 114362363281476) (lf 15906218125)) (node (lf 14430150867) (lf 8855337962174994251806) (lf 14430150867) (lf 14430150867)) (node (lf 17114718383) (lf 8855392018564662329398) (lf 17114718383) (lf 17114718383))) (node (node (lf 9346855575561) (lf 3277173) (lf 738665109437841416) (lf 9346855575561)) (node (lf 134702859460757) (lf 1117009263874179139) (lf 134702859460757) (lf 134702859460757)) (node (lf 2056403) (lf 9298059825442386935848) (lf 2056403) (lf 2056403)) (node (lf 9150688575524852891828) (lf 9372081006510169096264) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 1302683) (lf 878300893987373086) (lf 82472901722126) (lf 1302683)) (node (lf 2056363) (lf 11543085072) (lf 2056363) (lf 2056363)) (node (lf 7315726437) (lf 138550008840236) (lf 7315726437) (lf 7315726437)) (node (lf 2056427) (lf 882790748243132424) (lf 2056427) (lf 2056427))) (node (node (lf 127005338443943) (lf 1135001675037114412) (lf 130851950936086) (lf 127005338443943)) (node (lf 12027736550504451858498) (lf 1117015860944044048) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 9150666052579048063144) (lf 9372062977818008420398) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3293463) (lf 16845537300) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 1138823) (lf 3309863) (lf 1044925283906158628) (lf 1138823)) (node (lf 57728185999369) (lf 1116999921649516590) (lf 134151425392676) (lf 57728185999369)) (node (lf 57729259970569) (lf 6420241643651337650206) (lf 57729259970569) (lf 57729259970569)) (node (lf 62129722662957) (lf 9371846808334429126708) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 11342520453) (lf 3293529) (lf 1130531063778312272) (lf 11342520453)) (node (lf 96218744414351) (lf 954873085252239432) (lf 130855843250256) (lf 96218744414351)) (node (lf 7986667603) (lf 9371909846634584522782) (lf 7986667603) (lf 7986667603)) (node (lf 16175177937) (lf 131954281152576) (lf 16175177937) (lf 16175177937))) (node (node (lf 3556941829) (lf 3441023) (lf 8560226073697495678984) (lf 3556941829)) (node (lf 11437512781245968695318) (lf 1117015865977405536) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 8523604055) (lf 9372062974519473537064) (lf 8523604055) (lf 8523604055)) (node (lf 136905775538359) (lf 139654620758136) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 15033958558) (lf 1134996726899245086) (lf 127552879132686) (lf 15033958558)) (node (lf 1135012671898681516) (lf 12080021520) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 1892455) (lf 9372062976718496792620) (lf 1892455) (lf 1892455)) (node (lf 1148555360443678942) (lf 1130511268005314572) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 2483134469) (lf 3457327) (lf 1130534359494672422) (lf 2483134469)) (node (lf 1044928033423917192) (lf 1008913530995081268) (lf 134151559610406) (lf 1044928033423917192)) (node (lf 1925323) (lf 9150368773764572102686) (lf 1925323) (lf 1925323)) (node (lf 1080994218402152620) (lf 9298167918430513791028) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 3020005387) (lf 3260771) (lf 1130537662727225452) (lf 3020005387)) (node (lf 131954281660584) (lf 14362001475) (lf 131954281660584) (lf 131954281660584)) (node (lf 8120885333) (lf 9371720700947792756776) (lf 8120885333) (lf 8120885333)) (node (lf 68727597867093) (lf 9298167925027583557696) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 47830836371463) (lf 109955994902544) (lf 82472767504396) (lf 47830836371463)) (node (lf 31339772813353) (lf 1144050655733727352) (lf 31339772813353) (lf 31339772813353)) (node (lf 15101305041) (lf 9371756731943835041836) (lf 15101305041) (lf 15101305041)) (node (lf 9372063017957968232630) (lf 8855446079352376918102) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 88255274378863047984037892) (lf 963877533915988008) (lf 1071938082557181972) (lf 88255274378863047984037892)) (node (lf 21475369016) (lf 12885426192) (lf 21475369016) (lf 21475369016)) (node (lf 16577781927) (lf 8265006131814288850990) (lf 16577781927) (lf 16577781927)) (node (lf 3449251) (lf 1130511268139532302) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1105927) (lf 3506491) (lf 138004682096696) (lf 1105927)) (node (lf 11068316684945203691532) (lf 1008913531129298998) (lf 1099005860212703288) (lf 11068316684945203691532)) (node (lf 53331750363153) (lf 8264961087021922041886) (lf 53331750363153) (lf 53331750363153)) (node (lf 140203907735783) (lf 7896107283534492270646) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 25840603750411) (lf 3162479) (lf 6051171642093026263048) (lf 25840603750411)) (node (lf 64324987412501) (lf 17046683683) (lf 64324987412501) (lf 64324987412501)) (node (lf 1007691) (lf 8264961092519480180776) (lf 1007691) (lf 1007691)) (node (lf 139104933028053) (lf 9298113886230101524552) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 14429642887) (lf 136350381572112) (lf 107761535320076) (lf 14429642887)) (node (lf 1548467) (lf 900812289282998288) (lf 1548467) (lf 1548467)) (node (lf 1876131) (lf 9371810775139363586092) (lf 1876131) (lf 1876131)) (node (lf 136905775554793) (lf 9372081032898448162936) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 8412526040113556504708) (lf 11544059948) (lf 107762206408726) (lf 8412526040113556504708)) (node (lf 97926681115941660810297348) (lf 16107044880) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 136904835915945) (lf 9298113871936450363438) (lf 136904835915945) (lf 136904835915945)) (node (lf 3293455) (lf 137998641856532) (lf 3293455) (lf 3293455)))) (node (node (node (lf 11208351879) (lf 3162439) (lf 1130538759554515012) (lf 11208351879)) (node (lf 61026049810471) (lf 1008911876090232867) (lf 134153572876356) (lf 61026049810471)) (node (lf 14430134419) (lf 116558836432926) (lf 14430134419) (lf 14430134419)) (node (lf 62129856946257) (lf 9298122883533751631926) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1224988445433233416) (lf 3252619) (lf 747672308692598792) (lf 1224988445433233416)) (node (lf 1098981675319574676) (lf 1135023662652096579) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 9224371956932425629850) (lf 131952670539816) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 69827109511283) (lf 136353669906516) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 156136825651220) (lf 10940039198) (lf 90169483231246) (lf 156136825651220)) (node (lf 4362575925) (lf 1116987273641295888) (lf 4362575925) (lf 4362575925)) (node (lf 7852630117) (lf 8855392013067104190508) (lf 7852630117) (lf 7852630117)) (node (lf 14020088513050675216444) (lf 1044920334828765192) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 127005875364007) (lf 878300895061114926) (lf 747687702794911780) (lf 127005875364007)) (node (lf 12027736550504384708614) (lf 1135039055815114768) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 9150666052578913616040) (lf 100067638165556) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3473693) (lf 85222217941014) (lf 3473693) (lf 3473693)))))) (node (node (node (node (node (lf 155655) (lf 3440927) (lf 1130531059885998102) (lf 155655)) (node (lf 8486322024707295297670) (lf 11678277678) (lf 1098968476816965668) (lf 8486322024707295297670)) (node (lf 40136939708425) (lf 6346436652957855711262) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449960491) (lf 105565196386356) (lf 7449960491) (lf 7449960491))) (node (node (lf 40133315338247) (lf 3342663) (lf 138002668585030) (lf 40133315338247)) (node (lf 1360147563759878158) (lf 1116998271643877440) (lf 13959299142) (lf 1360147563759878158)) (node (lf 7852433429) (lf 138549069316126) (lf 7852433429) (lf 7852433429)) (node (lf 1657386792662171728) (lf 9150666024534118629430) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 1543675923) (lf 3187075) (lf 882780298319167496) (lf 1543675923)) (node (lf 31339772796967) (lf 1080981571400237142) (lf 31339772796967) (lf 31339772796967)) (node (lf 8389369941) (lf 8855392010868080934952) (lf 8389369941) (lf 8389369941)) (node (lf 69826975260759) (lf 136353804124246) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 1288081172555022350) (lf 954870333990141982) (lf 1044913185855307790) (lf 1288081172555022350)) (node (lf 499765) (lf 900815587817930768) (lf 499765) (lf 499765)) (node (lf 107598678076773038304034852) (lf 8855401020266358947884) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 1139548161054703804) (lf 1130537656016338952) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 1335435) (lf 3162411) (lf 91269867438118) (lf 1335435)) (node (lf 10920940896786378424328) (lf 864790095440904244) (lf 11140530214) (lf 10920940896786378424328)) (node (lf 128107132035269) (lf 8264916051025648255006) (lf 128107132035269) (lf 128107132035269)) (node (lf 13429788191944845590572) (lf 136351522422836) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 1006739467) (lf 3539291) (lf 16846028880) (lf 1006739467)) (node (lf 16174669997) (lf 1080973872671359048) (lf 135255500439656) (lf 16174669997)) (node (lf 65426781003799) (lf 9150666011339979096094) (lf 65426781003799) (lf 65426781003799)) (node (lf 7986896947) (lf 8265096213702441074752) (lf 7986896947) (lf 7986896947))) (node (node (lf 14295408787) (lf 116559171977283) (lf 134149546344456) (lf 14295408787)) (node (lf 135801968418967) (lf 1144037463741677664) (lf 135801968418967) (lf 135801968418967)) (node (lf 17114603743) (lf 7895990184446622285868) (lf 17114603743) (lf 17114603743)) (node (lf 136905775440055) (lf 9371909876321398472788) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 417827) (lf 783718705078321192) (lf 738671706507608084) (lf 417827)) (node (lf 12819292335) (lf 1135006070465789968) (lf 12819292335) (lf 12819292335)) (node (lf 7986864231) (lf 9297969756748374245422) (lf 7986864231) (lf 7986864231)) (node (lf 3162371) (lf 1130533258238197772) (lf 3162371) (lf 3162371)))) (node (node (node (lf 9463472261) (lf 3424565) (lf 107762541953080) (lf 9463472261)) (node (lf 7181033515) (lf 1144021519816441908) (lf 13153894456) (lf 7181033515)) (node (lf 14966988943) (lf 98966650126366) (lf 14966988943) (lf 14966988943)) (node (lf 69826572574827) (lf 9298276004821570879540) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 9887652990688889487364) (lf 3211625) (lf 1130538762373087342) (lf 9887652990688889487364)) (node (lf 92487031301390908245950482) (lf 15033983072) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 8120967253) (lf 8855220874082240544808) (lf 8120967253) (lf 8120967253)) (node (lf 112434676557187077582389332) (lf 116561655005256) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 10256777044239291965458) (lf 548880) (lf 747674507715854348) (lf 10256777044239291965458)) (node (lf 35737953542185) (lf 783713199668314128) (lf 35737953542185) (lf 35737953542185)) (node (lf 827427) (lf 8264961094718503436332) (lf 827427) (lf 827427)) (node (lf 66528440393833) (lf 9372026971011221946454) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 125905692598437) (lf 1116985077504344104) (lf 127553281785876) (lf 125905692598437)) (node (lf 581699) (lf 13422362640) (lf 581699) (lf 581699)) (node (lf 66528037642281) (lf 9371846805035894243374) (lf 66528037642281) (lf 66528037642281)) (node (lf 3383707) (lf 1130531059349127182) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1543626759) (lf 3440961) (lf 1007672) (lf 1543626759)) (node (lf 11611234469) (lf 1144014371850010678) (lf 16509747256) (lf 11611234469)) (node (lf 16174948553) (lf 7896071241543333707806) (lf 16174948553) (lf 16174948553)) (node (lf 16175194287) (lf 117659958689846) (lf 16175194287) (lf 16175194287))) (node (node (lf 10671480971) (lf 3375473) (lf 6124985639985762959368) (lf 10671480971)) (node (lf 93089501971846011145191444) (lf 963886874261880899) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 2056413) (lf 8265006128515753967656) (lf 2056413) (lf 2056413)) (node (lf 139104664461525) (lf 9298122893429356281928) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 118209782210711) (lf 139648916504592) (lf 114358605185036) (lf 118209782210711)) (node (lf 1564843) (lf 1134999473395925008) (lf 1564843) (lf 1564843)) (node (lf 1990891) (lf 9150485875051465343020) (lf 1990891) (lf 1990891)) (node (lf 16712122600) (lf 1130484879457419272) (lf 16712122600) (lf 16712122600))) (node (node (lf 30239724199943) (lf 954870334929666092) (lf 1107967979624644630) (lf 30239724199943)) (node (lf 125908377182341) (lf 1080980466318344208) (lf 125908377182341) (lf 125908377182341)) (node (lf 136904835899561) (lf 9298122879135705120814) (lf 136904835899561) (lf 136904835899561)) (node (lf 3522833) (lf 1062934734143586324) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 548883) (lf 3178789) (lf 1130537656955863062) (lf 548883)) (node (lf 57727112241189) (lf 954858789453594670) (lf 936838887815823396) (lf 57727112241189)) (node (lf 4899528713) (lf 92369580261406) (lf 4899528713) (lf 4899528713)) (node (lf 16040943819) (lf 9150449850652492824628) (lf 16040943819) (lf 16040943819))) (node (node (lf 9740205138888510980100) (lf 3342667) (lf 138004547862598) (lf 9740205138888510980100)) (node (lf 16040452267) (lf 1144019869408149568) (lf 15838576710) (lf 16040452267)) (node (lf 134704470204565) (lf 8855392005370522796062) (lf 134704470204565) (lf 134704470204565)) (node (lf 132507192107217) (lf 7822320312737077985344) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 12013723795) (lf 3416479) (lf 882780298453483528) (lf 12013723795)) (node (lf 65424767508503) (lf 1135024764781297750) (lf 65424767508503) (lf 65424767508503)) (node (lf 16980386013) (lf 9150548923247225389096) (lf 16980386013) (lf 16980386013)) (node (lf 65427854778423) (lf 136354475212896) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 10671546511) (lf 1008913529518686238) (lf 936826793187917838) (lf 10671546511)) (node (lf 1024061) (lf 1080959575597105168) (lf 1024061) (lf 1024061)) (node (lf 15638241445) (lf 9150593961442522431532) (lf 15638241445) (lf 15638241445)) (node (lf 2089087) (lf 16845438984) (lf 2089087) (lf 2089087)))) (node (node (node (lf 7158066364012550996100) (lf 3326251) (lf 91269867552806) (lf 7158066364012550996100)) (node (lf 11342766217) (lf 13087703092) (lf 1044926379994955814) (lf 11342766217)) (node (lf 127557309112516) (lf 6715398556030482104350) (lf 127557309112516) (lf 127557309112516)) (node (lf 139104127639725) (lf 8855392017465150701620) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 9597722763) (lf 3473761) (lf 1130537662458789992) (lf 9597722763)) (node (lf 12953428137) (lf 1135017065582231619) (lf 135256305746036) (lf 12953428137)) (node (lf 122060220809366) (lf 9372062969021915398174) (lf 122060220809366) (lf 122060220809366)) (node (lf 16443662515) (lf 9371900858127027437632) (lf 16443662515) (lf 16443662515))) (node (node (lf 14295670933) (lf 107213658325008) (lf 6051198665889813790732) (lf 14295670933)) (node (lf 855784546461073558) (lf 1135039055815114819) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 2089183) (lf 9371729710346070769708) (lf 2089183) (lf 2089183)) (node (lf 135805995245751) (lf 9371954912317672259668) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1466531) (lf 900812295390167080) (lf 81368558534676) (lf 1466531)) (node (lf 17114325167) (lf 954863182198259728) (lf 17114325167) (lf 17114325167)) (node (lf 7986798631) (lf 7896026214343152943150) (lf 7986798631) (lf 7986798631)) (node (lf 3227907) (lf 16845471756) (lf 3227907) (lf 3227907)))) (node (node (node (lf 10000375941) (lf 3178809) (lf 114359611818040) (lf 10000375941)) (node (lf 15772000427) (lf 12214362166) (lf 134148203790392) (lf 15772000427)) (node (lf 122059750981774) (lf 8855247890182446678046) (lf 122059750981774) (lf 122059750981774)) (node (lf 69826438324271) (lf 7822284278442500816950) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 11543879818) (lf 3342697) (lf 16510050422) (lf 11543879818)) (node (lf 12282388627) (lf 16107724912) (lf 12282388627) (lf 12282388627)) (node (lf 1549304248956272724) (lf 98967321215016) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 139104933028083) (lf 136352864600136) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10671546515) (lf 116553870237712) (lf 91268860657676) (lf 10671546515)) (node (lf 11511308765289750364200) (lf 10603446288) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 876611) (lf 105564659515436) (lf 876611) (lf 876611)) (node (lf 66528440295481) (lf 9298240000213807661152) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 125906229502117) (lf 1144021519011135528) (lf 747680006213517334) (lf 125906229502117)) (node (lf 1663171) (lf 1080973869248479248) (lf 1663171) (lf 1663171)) (node (lf 108807751456828358694338600) (lf 131953073193006) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3260681) (lf 10403037198) (lf 3260681) (lf 3260681)))) (node (node (node (lf 4764917767) (lf 3547567) (lf 1044942876092203076) (lf 4764917767)) (node (lf 11611185293) (lf 13087801408) (lf 1107993268392083524) (lf 11611185293)) (node (lf 1728595) (lf 7822320294045380313118) (lf 1728595) (lf 1728595)) (node (lf 17114718439) (lf 138550679928886) (lf 17114718439) (lf 17114718439))) (node (node (lf 11745222791) (lf 3178869) (lf 675614715594063880) (lf 11745222791)) (node (lf 134702322573477) (lf 1080980466318344259) (lf 134702322573477) (lf 134702322573477)) (node (lf 2056415) (lf 8265042157312772997160) (lf 2056415) (lf 2056415)) (node (lf 9298276040563618513108) (lf 9150666034429723279432) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1237129) (lf 774708756708950046) (lf 134149814779916) (lf 1237129)) (node (lf 1466523) (lf 819749693805658128) (lf 1466523) (lf 1466523)) (node (lf 1990819) (lf 123156845821996) (lf 1990819) (lf 1990819)) (node (lf 2072827) (lf 1130494775062216712) (lf 2072827) (lf 2072827))) (node (node (lf 88859811120682653817520134) (lf 1008900880973979692) (lf 9076843001849941131286) (lf 88859811120682653817520134)) (node (lf 8412670170696942895236) (lf 1117010363385823248) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 132506789159081) (lf 9371954891426951331886) (lf 132506789159081) (lf 132506789159081)) (node (lf 3293461) (lf 1130537656821645332) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1204357) (lf 3326245) (lf 882795697320525860) (lf 1204357)) (node (lf 31338833158153) (lf 1008901980485607470) (lf 11006427172) (lf 31338833158153)) (node (lf 44535120437257) (lf 9150341752166807830558) (lf 44535120437257) (lf 44535120437257)) (node (lf 68727060930667) (lf 8265042163909842763828) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 9740205152083120300036) (lf 3178841) (lf 1269830) (lf 9740205152083120300036)) (node (lf 12819226767) (lf 13423370312) (lf 9003056057440805912656) (lf 12819226767)) (node (lf 1098995421161226388) (lf 8265105202209998159902) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16175194321) (lf 116561118134336) (lf 16175194321) (lf 16175194321))) (node (node (lf 1220629) (lf 3359103) (lf 1044909887320539144) (lf 1220629)) (node (lf 65424633159703) (lf 1080987063388209219) (lf 65424633159703) (lf 65424633159703)) (node (lf 6510338135) (lf 9298167911833444024360) (lf 6510338135) (lf 6510338135)) (node (lf 113039213253971785714155574) (lf 138554572243056) (lf 113039213253971785714155574) (lf 113039213253971785714155574))) (node (node (lf 1581215) (lf 1116982328389730334) (lf 1098956382189174798) (lf 1581215)) (node (lf 12685058221) (lf 819754091852234768) (lf 12685058221) (lf 12685058221)) (node (lf 16443547845) (lf 9298239971626505338924) (lf 16443547845) (lf 16443547845)) (node (lf 1720444884832075870) (lf 747682759690207244) (lf 1720444884832075870) (lf 1720444884832075870)))) (node (node (node (lf 2483101701) (lf 3506477) (lf 1130531060959739942) (lf 2483101701)) (node (lf 15637749925) (lf 963869282075697204) (lf 11140644902) (lf 15637749925)) (node (lf 127557309112456) (lf 7895990176750040891422) (lf 127557309112456) (lf 127557309112456)) (node (lf 139104127590573) (lf 9298122882434240004148) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 7453250302387237781643) (lf 3162467) (lf 1071986464089030764) (lf 7453250302387237781643)) (node (lf 105564794618024) (lf 14228676692) (lf 105564794618024) (lf 105564794618024)) (node (lf 1108007568553951382) (lf 94569274638376) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2007157) (lf 9371909865326282195008) (lf 2007157) (lf 2007157))) (node (node (lf 30238650327059) (lf 98966985670672) (lf 8559955859918876213260) (lf 30238650327059)) (node (lf 1107989974220062870) (lf 1135043456478969976) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 6510338129) (lf 8264952087519248678956) (lf 6510338129) (lf 6510338129)) (node (lf 135805189939383) (lf 9298276022413756923988) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 55528894308389) (lf 954855490918711336) (lf 107762072190996) (lf 55528894308389)) (node (lf 175926223011896) (lf 1116992771199516688) (lf 175926223011896) (lf 175926223011896)) (node (lf 15638257831) (lf 9371765740242601426990) (lf 15638257831) (lf 15638257831)) (node (lf 3318163) (lf 1130494775464869902) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13221666949) (lf 3359035) (lf 129752774836280) (lf 13221666949)) (node (lf 1417261) (lf 963877534855512118) (lf 1098992666072973368) (lf 1417261)) (node (lf 130856783528078) (lf 7379517371482252951582) (lf 130856783528078) (lf 130856783528078)) (node (lf 140203907735787) (lf 9371810780636921724982) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 17043571204107) (lf 3260781) (lf 7674476113383164837896) (lf 17043571204107)) (node (lf 31339638579237) (lf 16912769148) (lf 31339638579237) (lf 31339638579237)) (node (lf 778333) (lf 100066832859176) (lf 778333) (lf 778333)) (node (lf 139104664576181) (lf 8265096218100487585864) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 12282224791) (lf 123158389325840) (lf 1044912086343680012) (lf 12282224791)) (node (lf 417835) (lf 1134993975837704208) (lf 417835) (lf 417835)) (node (lf 1925349) (lf 8855301941074556616748) (lf 1925349) (lf 1925349)) (node (lf 8121131065) (lf 9372081019704308629600) (lf 8121131065) (lf 8121131065))) (node (node (lf 8412526040113757855906) (lf 864785697394393132) (lf 10066788374) (lf 8412526040113757855906)) (node (lf 11953940565910847266882) (lf 14227767312) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 132506789404873) (lf 7896161322331974303790) (lf 132506789404873) (lf 132506789404873)) (node (lf 3244301) (lf 747682760227078164) (lf 3244301) (lf 3244301)))) (node (node (node (lf 10134560903) (lf 3260741) (lf 1071964473856475204) (lf 10134560903)) (node (lf 8707709974640019669132) (lf 954870336271843392) (lf 127556503011396) (lf 8707709974640019669132)) (node (lf 16309199059) (lf 9150485867354883948574) (lf 16309199059) (lf 16309199059)) (node (lf 9372026984762366017710) (lf 9150539923744552026166) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 44531361898509) (lf 3309941) (lf 7231862342004387381256) (lf 44531361898509)) (node (lf 134702322458773) (lf 1117009268907638868) (lf 134702322458773) (lf 134702322458773)) (node (lf 1728667) (lf 116559507521576) (lf 1728667) (lf 1728667)) (node (lf 9298262528114529304756) (lf 117661971955796) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1269907) (lf 819744752982736926) (lf 738668407972724750) (lf 1269907)) (node (lf 2056347) (lf 954857684640038928) (lf 2056347) (lf 2056347)) (node (lf 7852597349) (lf 139649520484396) (lf 7852597349) (lf 7852597349)) (node (lf 2072701) (lf 1130511267736879112) (lf 2072701) (lf 2072701))) (node (node (lf 100616656707719) (lf 1144008874291871788) (lf 134150485868566) (lf 100616656707719)) (node (lf 12027664485213765386246) (lf 1135030259721961488) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 8855486620552901755048) (lf 9372080992216517935150) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3375389) (lf 738675561106538518) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1204359) (lf 3326247) (lf 1062939682415673380) (lf 1204359)) (node (lf 10920724715757726105608) (lf 1135002774548742190) (lf 882796790993584166) (lf 10920724715757726105608)) (node (lf 7047094345) (lf 7084324430306089467934) (lf 7047094345) (lf 7047094345)) (node (lf 68727060930605) (lf 116560312827956) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 13490004101) (lf 3342681) (lf 1062963871671484496) (lf 13490004101)) (node (lf 131403384938639) (lf 963880277192015907) (lf 134154378182736) (lf 131403384938639)) (node (lf 5839151127) (lf 8855446048566051340318) (lf 5839151127) (lf 5839151127)) (node (lf 16175145169) (lf 136352327729216) (lf 16175145169) (lf 16175145169))) (node (node (lf 5704425477) (lf 3473791) (lf 9076734907762302648328) (lf 5704425477)) (node (lf 11437512781245968597014) (lf 1135030259721961507) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 6376054815) (lf 6641611587432091074604) (lf 6376054815) (lf 6376054815)) (node (lf 140204444672231) (lf 139654889193596) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 1335331) (lf 1134993975838007326) (lf 129751902421006) (lf 1335331)) (node (lf 12953575607) (lf 954862082686615568) (lf 12953575607) (lf 12953575607)) (node (lf 7449944167) (lf 9372080991117006307372) (lf 7449944167) (lf 7449944167)) (node (lf 1148555360443678910) (lf 936833944040112140) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 4630618117) (lf 3506479) (lf 1130537658029604902) (lf 4630618117)) (node (lf 1400875) (lf 1116991674574110772) (lf 135251071254566) (lf 1400875)) (node (lf 1663115) (lf 9297942726354516951070) (lf 1663115) (lf 1663115)) (node (lf 1135039063399415980) (lf 9371954894725486215220) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 1140957189) (lf 3309923) (lf 1108015261108060268) (lf 1140957189)) (node (lf 131954281644200) (lf 14362894422) (lf 131954281644200) (lf 131954281644200)) (node (lf 6510272585) (lf 6715398561528040243240) (lf 6510272585) (lf 6510272585)) (node (lf 68727597867061) (lf 9371954901322555981888) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 47832447049751) (lf 109962102112272) (lf 6125057699778824273932) (lf 47832447049751)) (node (lf 66524279136309) (lf 1144050657881211000) (lf 66524279136309) (lf 66524279136309)) (node (lf 123709958095056) (lf 7084369473998944649260) (lf 123709958095056) (lf 123709958095056)) (node (lf 9150697582724241866934) (lf 9150593984532266614870) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 88255274414891845003001860) (lf 1008898686447255592) (lf 1098959680724058132) (lf 88255274414891845003001860)) (node (lf 1581247) (lf 954868679756480528) (lf 1581247) (lf 1581247)) (node (lf 1108016365787996326) (lf 109962840309806) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3482023) (lf 85221681184782) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1006706695) (lf 3522875) (lf 138005084799032) (lf 1006706695)) (node (lf 11068532865973856059428) (lf 1080963977066709046) (lf 15570108472) (lf 11068532865973856059428)) (node (lf 62127843385361) (lf 8855256897381701435422) (lf 62127843385361) (lf 62127843385361)) (node (lf 16175194343) (lf 8855337975369133785142) (lf 16175194343) (lf 16175194343))) (node (node (lf 25840603750407) (lf 3211631) (lf 639585917635510280) (lf 25840603750407)) (node (lf 31339638464533) (lf 17046986878) (lf 31339638464533) (lf 31339638464533)) (node (lf 12765696389844770111562) (lf 8855256902879259574312) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 139104933028021) (lf 9371900862525073948744) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 14429905047) (lf 138546786885648) (lf 936825693676290060) (lf 14429905047)) (node (lf 1548459) (lf 11274616848) (lf 1548459) (lf 1548459)) (node (lf 1925351) (lf 109962706092076) (lf 1925351) (lf 1925351)) (node (lf 136905708437736) (lf 129752774959212) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 1368103) (lf 11543273516) (lf 936831191234428950) (lf 1368103)) (node (lf 11953940565910645915652) (lf 16643981328) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 128108608430249) (lf 9371900848231422787630) (lf 128108608430249) (lf 128108608430249)) (node (lf 3375377) (lf 1130511268542185492) (lf 3375377) (lf 3375377)))) (node (node (node (lf 11208417415) (lf 3211591) (lf 13154607172) (lf 11208417415)) (node (lf 61026049810447) (lf 1008911880586788928) (lf 135253084520516) (lf 61026049810447)) (node (lf 8929188018558074372242) (lf 117658348077086) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 62129856913489) (lf 8855446061760190873654) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1225023080250851340) (lf 3277175) (lf 7231871349203642138632) (lf 1225023080250851340)) (node (lf 1098977826827436180) (lf 1135023667417153620) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1810525) (lf 136350717116456) (lf 1810525) (lf 1810525)) (node (lf 69827109511271) (lf 138552693194836) (lf 69827109511271) (lf 69827109511271))) (node (node (lf 156136825651212) (lf 10603749406) (lf 747675607227482126) (lf 156136825651212)) (node (lf 4362575917) (lf 1135001672419213328) (lf 4362575917) (lf 4362575917)) (node (lf 7315693637) (lf 9150539918246993887276) (lf 7315693637) (lf 7315693637)) (node (lf 14020088513050138345532) (lf 1130531058946473992) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 6715398561535624495238) (lf 819750800632234030) (lf 8560036937906308562980) (lf 6715398561535624495238)) (node (lf 1646665) (lf 1144046255204073488) (lf 1646665) (lf 1646665)) (node (lf 7449976939) (lf 7822239241346715402292) (lf 7449976939) (lf 7449976939)) (node (lf 3490077) (lf 137998776074262) (lf 3490077) (lf 3490077)))))))
set_option maxRecDepth 524288 in
private def p39782 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x762684c5a126b123769b3885091371ecc44d84d08fd7001c00087eb069d205e2c2800b0002121416f83dd26820d3a3d2c3c1057d194e3b887a48957238c4294297860a03ec042808700c2018c032805f00ba0024000829723be45cc8e782930356081c0ff85550abe16742de85b70452479c8f091cb23a615ec3a785cf118e1eb440881bd04ae096c9bb91e2852f0c1407d8085010e018c032805f00ba0a5c8c7922d052606ac10381ff0b7616dc114816b25064a04907924926e246e214bc817060a018c032805f00ba194c914902f230240c41e6818f052e03cc221844702d6005401291ab02d212ac34f84270b1a4d849bc44ab8936018c032922100be46042238443206240bc0428083245e1d6446e84fd095611d491885970b3648d43b2823d090e3422918c3cd07e123760318065244248bc3ac805f2302112491983cd010a020c46e936507d60fc491884670b2e166c33d9235047a121c68348dd810e018c0328481091a4d6c1719234852f018c032865300be46041468297031e40c4817830500ba110c22388dd02d2043c088837909fa0f048fec53d03392376031806500be194c8c08817245203a42238443053648cc1e69031205e0214043805d02d6054c8d5922126f647f416f88dd245e1a7c213858d26c24dba9bdc3cd03520164017537987de11d427e4653902e0c14042808700ca017c02e8009000206ac329820703fe15542af859d0b7a16dc9369199232208a48bc91850af61d3c2e788c70f5a20440de825704b6464c9bbc69d0c7949b60d5805d040e16dc2dd85bd03fe063c079844702d600540128169095a11d49bb926d24d646d4920822926e2482a9bbc5630aaa0fc2329c06500be09e414982950ca646529b9c085010e019402f805900ae45e49b891708ca706ac1828085010e019402f805d02d645c48c29375040a15542af85bd0b6e46648c887510ca6464c34e863d04e24dca9bac085010e019402f8231045246449b9d17926e30b7c46e47eb82461fac428536f89fa11d41f448dd801200042cf87590af623729b6c58d07d14dae2c983e8a6cb164c1f8535b800e00049b547eb92121faa7e6c391033923de3db88f69f973f347e584fca6b315ec16f88dd8b9e06fc45bd367118d1ea62cd805907d9194e2d3800b001215d433d85ff0b9e23143d488b711ba154c3848652a3cb22a443c4817a6b20c148f280fb010a021c031806500ba48b492481ab040e16ec2db9283102e4a028f2d359060a0214043806100c6019402e935b239e06ac10385bd0b7616dc8f391e523c24d948e9535b810a021c031806500ba05ac9ad818f01e60094013844902d2126c91b936980ba001c000820703fe16f42db822926d2492c8dd928b242212143a882df26d7048c99484d0a6d30024000857926464a4490991bd249a1d3c16f848509a206fc44c936792122042991c81724a21d3499153658e9e4c8a9adc085010e018c032805f00ba46048b891850356081c24285bb0b6e46549ad9190a6c71aac39f410b82160de29acc30500c2018c032805f26c64d6240bc75926451eee3dd8816a6c705ac9b1806300ca48da9b1c085010e019402f805d03560a54149919522e24614242935b232216dc1188204a6c314f423640b782f202da9afc48526b50a46148828b06f14d6e00580010af2167c3ac935aa6bb15e49adc5cf26420f729acd1730526473a9abc8e311354cc61718e3090074cc4401535585de166435786f6a6a7142c2828d90a68f4d1c40147c790061f1c9a8c8ab0a714d3e3b882070b7616f43d2534d8b7a08129a5c1ab040d4d263588570a68f24644555345824e04b40175333a66614e29a1c7710a5e19d43d1534190e6242442847d791fa1f5a991c59f26454cfe2bc857f0d151fb647187ec91ab23f446a533d8d561bba994d3290fd54cee287839926731dbc3c55337921221ca99ac7f9115920ce4878832a667243445653319232242a997c87911522052996c4d1265721cc994c90911314c9e42389050ff54c960cb8ea28f3f1dc43cf5323801600042bc83db0b9e4c864398909118d4b2e2a992cb11a14c7e35f83890ef923ae4758686a63b211c4828910a63716d42f945fd8aaa1cea2fdc5fb0aaa17f298cd2c112254c5e2dc873a922f1a24475c9171232239a3dfc7bf11d54be61c592f8a62b4b344855313921a4c261c39308a6230ce4987c36d05414c360d681af06f14bae3b592eaa6171f1c424831ca6131dac28586bf0ef94c1e3df87e301fd4c1643287f9921e1fe23f2d2f1076d1f063e087e4904f1ea44138248a6072194422c90f10894c061e783d109f94bfe4a0893f005d4bf608b86b709294bee30f8262a5f3142c30f877ea5ef0b2497ac24b072e0de2979c50b02f94bc64868864a5df070c15e52ed85860c72975c50b0ef94ba62cb83eea5cf241c40c52e5a58e0ef2971c92310db0edc3e1c7c310d94b863d488b70aa54b7e3cb92dd923e20f6476883c9073246441c52db88ea125296cc6870efe23a4486c90f12194b5e1dd92d583164b4e43192d19232200a967c921101722cc40552cd9232245a965c907116d4b261dd92c7922e246443152c587020eec06192c390d605fc960c7c10ffd4afe06192bd82fe4aee07f92b98ff2243c3f052b79ae6030c5ef52b58a0a0e040be52b38a360622958c43d0899) (ReplayFast.packedGroup 6 0x1cfa9e2c885277a07b29e1c3c70b5a12841fd53c1852a46aa9d6d3ad01254efe48387cb012509ce139826906f14ef6454881ca777159c33b53b984ea03329dbc5750b9d4ed62e793b387f2484c46253b18ace1bba9d7c3c50b02120c1ee53ad8fa6218444383f887ef0f1c1fb44b5878e220c1fb44b3896613ac25a53ab88ea12c29d4c6ab0b2e15c29d3c48507b94ba61e692e8a74b013c9bc53a3878e0fec0a2939b11051f469c68065119a024c19bc8a90fa10cd619a8365066d46fe0d091bea7431bbc16686428fb723f43ed539f8ade1584149807d04054e760d18107061607bc0a4881b2737238c3f94303839204c417fc30306ba0bfa9ccc76d0a321e549cbd2cf03114e5629484ac91f3056429684b08e23154c38888b9121223e29c9c52f0cc61e729a1c3af268534c69c98e11071a34c29c9c38306fa0dfc69d539189ce13841d587a08df31c8c14b46f3835201440ea46438df21564379463f8c86155c31f483591da20d29c7c6bf0d823ab205ac455089a02d4079538d8b46173a9c5c59b03b94a5e35586f0a4af0e9c1975255a4ae4a5c92a53898aaa4e1e2ab8676a4ab495c92a52978eae4a5a96fc2870eda4b7a467c861119d495e3ac875324ad4e1605780f2a70702bc06647418d561bd239ec73d0ac21d02914c3592452242a9c0c1ab040f16f410343f1879a14341f8537f9246217e1ac886f10bd212e482884aa6fb1cec39c832d095d4de605780caa6ef05e4065537588ee1ad2478c90911e14dce0d6824d005d49b6032926ca6e30c340f7536f804215c29b4c5b107f30f1c1fc535f878e01c41fd535d902623d647188f4a6b30b241bc5341835616ec2b853238a4a113a96cc07501654a469488ba70d7a2e7a948c6bf0d822faa408c811251324243e65283a5ce2312936c3c707f20244926c87d120e1f2a924c76b25b148d62d985f4a467004440789070f4d48b61ac88632453246442b490383424cbc0e047bd8f7a240a90ac3c507b50fd61e383f4a427241c43e520f861a33520dec1a103791dee3b5877a8d5b1dcc35651c1878a15e420a83da8d5b1ab427e51bf85be15ec02081bea37b15e420c85cea373068c036830b03da20661a78819120e213a059c24b016603ca8dac6eb0f1146660ac852d0329034e29983b10f45033e067801501a5465e3b8852b0e6a1e828cac3a50ee21c643d051938dce1b542b851918706140c8c7c517231714e48c2c3bb116222cc435478b8ee20e9429387a10b720e54287878b0c123f828bcc52722e145ce3b785110dba1e328b8c771074a1e8a849c48702f9421621e87750a5e19a43d183670c253f863b787890f161aac2c885709f7f015c1f547ad8f9a1eae00887ad0f55214e3b887190f4213ac35a48178a721e5c3f7d2cd11551fae1d786528f6f163c11685f68f6715ec0de40098012018403291e8852f0eac3cf40878f6e1fba004c0fb010a021c031806500be01740048001052e463c916818f052606ac91080f32356009421f92810f664a0c2dd820704060cb41149249250a483c2d0874f0af6173c46387ad102206fc16f816b23711ece02e91ab2502421c8428645089a14a40b4816b06520c8c8dc924906f24dc41e091bf241d0a5e0318065052e48da246c48b091a13f2223c53503390d463e38186852f019402f805d0356111c14b9195052a16ec8d58207040646441969185233216843a78350852f019402f84470fd60cb48c29199052e1d143a7874b2322465c34f85b7046247f214bc44700ca017c3f5832d2332169c8c28323065206ac14b805d102e46ac1a89191040615543d9481780be01948c2832306523f047df81ab03e6205c14847eb888e214c22381ab00ba1fac10381ff0b3a0d423f5c06500be111c14b918500be01940b59171035601743f5919126ea34262db82048fd71704032805f1f823efc0d58085010e01740b5917126ea1fac9b8820519c20a448bc85610b7a1d9408782ef05a5214e0d5806500be01740b59171230a1d449ba934d23311ece032805f1f823efc042808702d645c49af87eb26e2462c1bc917926e6099c0ec435180ca017c02e91ab23220a5c0428087001200041149179230a15ec2e788c711961eb43d9881110a606f41a8825704b60ecc15d869d2325205e1e0806500be3f047df8085010e05ac8b887eb23221a7c15f92f704da45e440b82df2466462a3f5c085010e019402f935f26e2462c8bc93730b3645ca223c297010a021c032805d031e4884914829301e611242218447002a00940bc816b02d20cb4194832323561fac9489289212649343a78d088fd701748d591b5212a41347f0908b0ea21faa8dac05d23560de468491c10e9a1d4492551ab835616dc11882028fd706ac9af937120d6406c2cd82292462076c24082d50fd53426004800106f20f048d59235237e46d49489289242646f4684924ca36b470494691b524a546fe114826d056d46d62d387670012000499192170af6173c46387ad102206fc16a82e105be46fc8da85970d5a122c37a51c1a4a2470490a928aa46b1a7c11882bca42b06ac9af937124de48542cd822922e548ce2138ccca453021404380650526112424d81ab02d6057c9b4926ca44302cc14e80f2a3fb162c2fa51e7801600049ae51e38dca1d928e5c2c9066146ae8fe84fca3030e0c1dd517384da)) (q (ReplayFast.packedGroup 6 0x672a1fc2332881500e2da875d280550e63ed87aea85b121476345d3845e01e48da45d18ba615042e8541b80f250fa974c48f25d1315e6068c57068a31daa07c58d07d94ffe2998194a037406480d84fc8287050c988d39b002131861d393109887310c1a2833d18a1310e630834b18854fe69ff9214a78f4c849e353cf90c60ee29e3c5790b994f169b493bda77a4f229d4c7690d561d9a9d1c59307d94df601d87aaa69f13ac279844ea63f10fc01752fb860a1d0a97cc887257f207c0f651b5852a45e62dd8202921f138448750938fda004242bc8570ca924663ac9282921f1394227490980e24f1a483c505212504469808110920b16f49be48ff80de4e8a3e8c4110fa123f61c592be87b70f141ed48ed8b4a50b2471c5a92789238603188e0918706ac9a748c1871a4bea45fc40d283522f62d9940e8a8f01b42a348bb8b124f3a459c3cd275122c603893f88f6706843d948a98ede46d23c5c78b22f11e063b58780837706840dd41c1834207020dcc1a1037106fe0d081be87af0f141eb43d9878a0f621efc3c507bd229e19d92ec83e3068c0f843fb878e0fea0f6c1a303d91e4e3b687928f2b1db43ca47918eda1e42452c76b25f1228e3b5931e8efb1dac3be43fd878e0ff23bfc76b0efd1e5e3b6879690df1064a1c480d90de2032400c86f10011f9e43787e690bb22cc42e47b191661ec2430c8b311611f1643087c48f7321843dc47d990c21f623e9c8610fa5210645488408f6b22a43da489d91522272442c8a911091fd645487f48fbb22a43ee482391da208a3f1c8ed0fc5211e482884690b7243c42d482d921e20b2444c919111101ce48c807290932464424482b91c620aa450c8e311fd216647e8858905323f4414489591fa22523e4c9090f91210e48388428f4f241c3d345879186161a2a9c8c10aa5223e45f8552911b22f42a9488b9176154a26fc8a709bd222645084de90bb229426f485b9146137a21dc88f08752166445843a9087222421d4841911a10ea1acc85d06b120be42d8358905b21641ac42c790860b1a415c841058d09264168248905320ac12447c9905209223e2c82f049101ce3e280728f631f2403940118f6200423d7c7af00211e9e3d380108f6b1ed400847b98f7200429eac06b27a94f2603893c8a7a3103c9e8538b83524e2a9bac77326e94e4e3b89392a6d301c49b4519982ea46628dfc219237d3efe1e68fbea6d70f349b55365879a4d929b6c3cd26d91ede2db87b6a44301f4910411582ee045235ac7730d6909560d682548f3b1dc43ce47a18ee21e823d1c7710f45080e0d58202840306ac10041dd835207720edc1a903b5075e0d481d683b306a40ec41ff835607fa1f5c3cd07d5184e3ba86128f131dbc3c447878ede1e1a3c2c76f0f090b4e0d782d288ff0f4423f41d5835207520cac17503291e363b7878ca5d70e3c97543ed879a0fb21f4c3cd07d14d3603f934c8fd714bc3f553df80fa4f7a8cbc3ab232d034e3b880d28f530f343d4544b805e158c101544988ea12b2a17c14f005d4a0e20c942e83df16940d1928303dd511e1788378a88b01e40d5822f0526080aa21c4e508a5510603c80a2a87f08bc051543da75e4cac26a543b8cf6172a9d3c419274d50e602193a6a86f182431c54358b264fa297bc3a725ed1ffe3ff83591166217240fc861103d4fb610993ec87b700fc1ed54338c124ac2a18c5b90c1215c2a17c043237a4c849d3542d84261d3c04b9283a506173a9a6c1ab065a4d32a15c7ab10fd50a627984b6a74f0f142bc93a6a84f060c0ce5425a60a0ed29f8c3c727e1044635684fd022211fa1eec3c507b9508e0d181eea7db068c2d293eca8430e641bc53c583464f5414093c4a83f03d4048420780fe06ac1968206a83b168c1fc541b8aee1d4c9c65419806a024aa0bc0e9005d4ece2d193b2a82b182c27e48cf8fa6233c2e647eb8cea1faaa09c81f0aa6218446048b98caa154c46f890911714e76036939ca81f08eca0748178a32205aa08c39f0665503e34a85f691a724244694455879a163402683ec88a31144276845491c308441868819012d215e47e88e08fe7246442b83588f9f1fcc47187cea81b041ca05c4850086048aa04c28f06f1501e1cb8300a80b149429f54038d561ce29fad3f527a950062c486090d1a18f29ffc54107f14ff63e98861110e0fda43ec03510f94fee1cc82f8a7f30c2c9e44d098e520cd224cc1ab1a11125e24b84e309314f9e03893e6a7ef1ca425943ef879a0fba9fac0e10fb622029f9c5b50be921ce27984ed095916be439890900e216ba9f8c4a307f54fbe18787148a8f151c2a093ed861607ba9f5c4f309594fa61e6805307d94f9e9e193bd012f068c04b53e590e61214484889909a94f8e2ff8622a7c3041c0a453df852646aa9eec5630aca00ba9ded3bd11094f6e0318092a7b3018404953d78a5213f225ac7f311c612d29dfc06310fb4da49df887ca7ab16a41fc53d38e3215c29e8c06527854f3e118869b0be90cae192832b06f123de48488b90aa508160d5820490f323dc43c53718b1a17e238bc717011d16be43f9368812f16bc9b840958c1218f2000c0950002025a9d8d3b10c714f363fc8804a513094c1bc4717a51221ca389c7170a921c4a9e5c039275d4f260d185b103dd4f1e1e381a30b6207bc1fd83050936) (q (ReplayFast.packedGroup 6 0x18249a055c3879a10d2ae0c6090f4556fe03295bd842e024aaddc21101254f760bb817927b952b6a5693d0ab73157c32055b789424932adac90324293dd67ba8059009a3daa7bacf750096405a9e1c17702f207640d4855b005d22a628883991151226e250889b278556ce26284c717a156c604f809d16b956be1e884aeab5b164c2c88490ab570ee44258866ab531dd4307c60f09f904c609886e5092d569e28c876d0a0a216a0eec2f703b95696318862b0ae1568e36b86e90ae15686282868eab3f1414acec68f266b4cd429c47e78fce22d2132c4f309da12c2130c26506aa0982acdd2cd25a255bc0c5864501aa115aa14c5292852115aaccc475273314a49ca84af0df604d49cc468f8716030c0bf40958d1e0252acbc417082a448aacad2752226108c93b53a1a7420be20eec59903b9564e390852b0f4156463909392ab1f1c843f5558d83e60cd2ac1c6652b05562e37d8330aae31cd4ab8558991d21a22ac3c3ab0e7d56162939583875e1e8aac0c3b72aff4b1c3ca557d90720a0aabdc5bd0401045623e8114aaf30e5499c557789c612c2abac07d03fd55ce326956eaae3057c199556f8a421e5aab6c84705d155ae21f80b6aad316540ec5517822e545a9ddc5612775559e2979170aacb16540eb55638e461e82ab0c76d0ed63bd2aafc35705d155763268792aab7075c2cc85950f19556628c94faaaaf0904131531d8d8a4c72aaac6df0f11554e30a878c83f707ec92b55518f6a223a316c6330c5a15c2a90c51d2a41553e35b92eaa4b7171c92d554d922a541292dc30503c20d14911952924b5552e1c486c50ef955260d8861504ed5496287839b0a4e0eac99c87a10f4618bca9254f98a3e1c04a7c9504aa5b0e6ca965547868e0edaaa2d1790669550e0e182f8aa8319343cb553f85920bf2a9ed2f10ef954ee37d8135066954e629094faaa6f4bc43bf5535873654ce2878788aa6304bc24a531d87124c743be418d8a3e04fc382818d063a54be4258806aa5b143ca87552b8b2e0fb2a94c5bb0401549e47b887eaa031c0c3ca95010eb554962dc8fe0aa4711e408a55218e021e52a8fc5c70d15547630a877eaa37070c17d551988ea12baa8bc6b705f954560f0831aaa271c0c2e3875a91d71934475551182ba12ca426c289107a2132a87c635267123ae4758796905f0b0c0f0882f107a0a12a86c795259e062aa85c7c50aa54c7698e82eaaa1302e40c055078a0e1af43be55058d7a4baaa81d3150ef954063de891ca9ff217449054fd8e1a1e52a7dc7030f2953e698a8794a9ef16640eb54f5892a124402b93a2a39f04d437d8332a203163c0eb50ef8fc62022876d1cf21de01c403790eca1df473c880806d21dd473e030806300ca473a926c063081e16c4049924d07f54cb62428043265a0f72a79c58f29e3012c0ec54efa98a0b8446e54eb808a531499793ae821b043401754858b6207b2a10c6f50dde0b24a10429f80fa0a7aa11c57b006e1f343e5936725ce1ecc0df9485070a0904a1154cda99a024aa11c5a500c65214a759422a9db20ec14354eb85860a1ca74c83d105d539e29387a08d271a4c2fb5451891251428bcc07d22f153962d287592379538e01a841b2935538602881d8a9bf218c1dd54dd8b5e4852a65c59b2995536e40881bea9b3004c0ed54d78d5e0b4aa6ac0550b320bdc0ed54d380a60faaa68c59b00b248c2a67c2930571507e019805f283d53360048000a99701641f748cf8066167c07d867f119e0242990d3212429522ea4581bea90f0144a4354c98b0a526aa63c58d084e4fa2974c05725d153161708583037d530e16f8ccca983101c1fc54bf8b0a4852a5dc5a9297552f634f84270bed52ee01980fb24d952e609782fca96f0b2419948dd91ba0d3aa45d48b024552d6a2987caa967014ca0754b184ae031aa57c05f27aa52b6926808ea9571e9c3ea80c6a953010c16f81bea94f01b41859422a94b16640ed48b7808a10140df88b72719528e16483a70665528609792daa93f054c08a549d8b1e07629ebc47527ad1eee022858529360b7c43d87bb037d526e24283dca933128c20483faa92f166c0ed54958d3e17daa49c04d0852028aa48c59b03b14c4608393110291523e13781d8a91b4fc4251889b9136220aa15c107014e00ec1e3942b27e1503602183c5020e424ca06548b8fda204aa44c04d0856028aa43c0af04de0332a42c5a5042a07b25fac063042a50625f7cbef17ea4d2e25c8be8853f0a7c2dd934aa2f30a7c8bc53c7a78e47029fcc3a906654fc603793f0912300fc4484893906a20ba448c4631126224499b921327f1520e16482f8a90316f4101547f85a24dd2a3ec2530ae151ee27584f308a551e627884fb089d51de2479230a76b168c2bc93b4a8eb14c40ca5473a642172aa38c6e5092151be2d985890d1a17d247fc5b1078e01a40d1810700861eac06b88fea34b12148d2546d8d2a48d2a35c4a327c10f66021848507b151a62c585b50eba17d2a33c3ab06f151769e184a128b951962878784a8c7243ca0254618ff24ad2a2fc5750d02172aa2ec88326ae134a9f6c06d27d9516e44487f6a7cb4f9443754598a1a124aa2bc5d128ab2314a29d21326d14cae99583d6a38300fc8e054518b020f72a27c53107520652a1cd43901c1513618593c4816302c40655441856a) (ReplayFast.packedGroup 6 0xe482b87572b76024c26890390412128c5e5481f83521eec839809702ee13c427484f702f2207c7c0908d11fe42ec24884831f86026c0b6802f201256bcae84fc3812e207c7c088ff21761d4c3dd9073211a168c2bc81a907fe05dc1b0836f02f23f9c021949b250621c4104921327e2402403b802f0ab60bf40ed48ff812e207c7c0908d0b461eec839857907fe415c3ac88ff1fce4a0c9968209042612842519039217e2f2e9a6900891ff0284a6a481f8f76020c2e08435012d1eee7e18091213e025c2148f81084e42a447f8091213e025c2148f810066423403284272152168c1ff93ac8f6f1d6482b40978f76207c04b8fc900ea1eda484c58305ca522a04bc81f0f76025c80480770f6f3e04207908c812f2f2c484881f012e41cc04594231f023e9401d87b6921324248468135207213c41b4836f09ee12bc82b832f09460c2c5d84bcb8f762f2c7c0908d078e242481c81a3012e41cc02e94231f4a029c0b890571fce128c18593109f87508c7d24bcb921204d43dd80d501060202484c81f012e41cc3dd8091213e01e48468f81082242a42c685b7046252f240fc7bb179642341e3807f201201f47e489091f02207c04b907300ba05d4a118fa5006603d4a0f80a7169a24f45ae87cd03ee1eac09b8baa979724247c0881f012e41cc3dd903917963f2403d9423211a40247d280332bb12f2e81c89091f02207c04b9073211a16c4a118fa5006603d49364909903e05d43dd805d09e213dc03a807900ee3f2481c908d201212bc2d884a327e231c45e5888701b64afa40fc09720e61eec02e881f1f0201d403c80771f9240e48469009284605c40d185b11f4a50ac7f3481f91fe207c85448ff843a415a40fc209012e41cc048909f0b1a52f42db95e4812f207c3dd84f109ee025c7c0807500f201dc7e49039211a402425785b109464fc45e5887f11fe1ede0b88fe6812f415c04b90390122427c484821d042e42a480f869f0f6d24263dd8097207200e440f805d01261f2c90987bb00fe402484684f109ee128c9f884af0b4633b411890a8812f00e440f87bb00ba415c10895bb0f9a1f2c19b933725ce484c466908d2796025ca7290bb217e42a42da86ab0eba24224ecc58f0d3e08dc2fb481f880642323ddc81f2152276483984191f863e9440f90a913b241cc3dd90b71f924be47c080f5178d4be63dd89d920e613a427b8049092650b47f350b78122427c0bc8175089203cc85b8293211a167c81c840500e24be410a820f1f02012c80f47bb93b241cc40f90a902f205d43dd80f3211a0a4c2d18405207201c497c8209042a028c7c047bb93b241cc40f90a91f921eec202908c8f7727648398fc31f4a05dc0bc92ff01ea3e040518209046a05c482b901f0f763f9a4eccfc31f4a207c854837302ee0d840bc83cd26f609dca64802f211a103497f80c313b14be60bc817525f153260bc817726f6407c40f90a9009a3e0410d8fc31f4a05d484685a3082201945e380f51f924be6079827905260fe497c9038a9830acc0ce4fc3a11a207c85485a3284641cc2bc81790196033c018804700a2095c7c0901f00ca086c0de8fc3101d508e0299376a78701944388fc3a426530240fcfc3103e3e0411d88ce903f024484f8fc3298e41cc0ba803928463d7c81c80632786423420385b126d230349368887103e07b413c80db270a3f229e1c20d203e014413793c2a8473f0c1048091213e531c8398039046e407c82b8585284620548f294e31fce013c9bb54238b0a05e40de94a904ae3f9c02780c89f8742347d2817902ea3d7c81c80710b623f0c9b4887f110e4cdc40f87d3284607b413c80f31f92507c7c0823b014656c406d8c0ca8470824af18f81014652240b88031009641cc7f394c9203d3f0e2078f810476522420190729ebf13ec27893df2782115a467c0470145024627d84f108b2113c048901f08b2108c03a8f8100fa40e4106908d08b2108c03a8f810122407c01b807b2bb24022211c4fb09e205e40ba95ed01e502460488fa504de01440bc80d081231164af58fc9012257c42119039045257d2211cfc31f02578caf340919f863e0401980fb2bd63d7c80f95f32152108c10d857b2bf240e403188cf28460242afcd5eb1f9257de0bc817500fa0a4c07955f580fa3e7e8da8f9eabe757ac7e495f327be40e2af9d01f2be23f0c7c0820d2bcd57c67e184211f01579e7e18f8100c600cc07d95e7012157be10680909f8757ac7e4845909f613c47e195ed85361132af5c45909f613c4af4c0d5089d579e3e5921326d24232af2d0392bc7084482b55e18a42062a7e1c17902ea01d40794f9f89f613c42264f918a160e3c3bf4f7ba5a60ee27b2c83510d13d867b28f6101ea03dc7bd4f619ec203e47cf4f659eca3e4407d8fc2abbf05d40ce54bb87660672205c40b2975424e8498122a68318241b4836f0b1251bc9a0871d066557762c485f6abb71c8425655d9894649326d7c5b12739316e62d80db1b5d575e2ad855d005d57562c9804d08520fb2ae9c4f109d213dc0b8816f09263f6c2578ffd208e412c24295d189462ba2ae7c17702f20f34026802eab9b2b1c2b855cb8d9e1ad2a86c5212a1957261b0836f22024f0c02a82fc9f2b00dc0198f9483bb01540ee55c792a612e44a840958b260252a66c03329990fee03283faab8b)))) (q (q (ReplayFast.packedGroup 6 0x55147e55039831643bc080503588d2114c272853ea05f029c01d9092a0571fbc3ca50278a660ec43d0502189c213ac80fc6e52a6140760ab83a9065d406e36f8786a033198c06950178706541a80ac50b02fd404e337871f0f3940262c78276a00b05fc7fec801122a1dfa7fcc7210ec53fde234853e9fd701f49c04fe78a0a14e27f1c6690ae13f6e3e3818a9faf1c7c9e94fd5876214cc06987a10cba4f4a7e5c3b127fd3f2612083b506b23f1618382829f73012c11a80968f9b00e42bc85a301261f443e687cb266e484c1ee84bd07f53ea601b857b0fa13e962bc93cb0ea651ca7d0c05728ed3e7e2ba943a9f3716f4102436f86c20dbc2b885f50da60bf27b5c5912761024604882710b2a0d841b78f6b05fa075a0f7c30b03dd3e5e36e87889f2b01ec0b44f6d8b0a01147b648e380e2238a7bec0450b0a06f27b8c02326dd3db690a932f0379312621393a28e2f1614a544275a6661dfa02fc0910e2e017c13a863f903e3b5213ac05f0412025c02a8c490b1209c434d827509f7157c31e42758b1209c40eb869b0bea1b7c31f405f80be08247cd8f7d0b121a6c2db85f51eda1d747b8809704e2004cae4405f9efa08247cd9091116e09d427d95f709d213c427b8fcb07fe3db47cb8f9500bd3e6e2db91b5052a008c03f93410401017e02f8fa9218a03d4a564f97916e0ffcafb84fb09e213a427b809700aa3d7c00993c11f9642448628feb20ee416c02f84851f853df6afb84fb09e2191422b4f71a042085c82d4f6d903e3e2a7b5c055012d3d7e02c80969893207c104836106de3b5417e827122011c5e38b809084eb09d40674717903e1c5c519cc4914663d7a624cf7118923df238bc81f1cb6082404b827100aa0144009803100b246d47b6869d299e3e2c7b58f970e2e3e84837841b01ea52bc844471780be109410e8fdb1f36411c43780f50e2d3db672d820900263e7a72dce5b1efa3db41098f709f2f416c10e90ac9ed73f1410e8fb89dab3e5c7b58f6d04163dc272dce5b1da93e5e7cb82170422404a7cbd027041a40527afd05304364052519c21d14653b568298215204d396e10e82112069312610c821d1ed528ce7be8217203922de34d85b72bb9207e0b78171116e28cc1048c491f2e10ac40f80791ebd207e27884f7095e08241b4836f065e3b5472d830b0416207c251809b1f49207e27d84f109d213dc40f901a9f4b05dc0bc8a5314ae00ba72dc4f709d2124c0bb81791fae40bc72d902a9f2f0824519858909f613c405180751eeb22f422b4ed584123fe4105881f1fed312676a943f1892409a76acfdb1ffa05dc27884e909ee05e42158493208e12bc8258e5b890a128c5748ae5013600ba624cffd00da068c7ed84f109ee028c03a8fb9095e412c25185b118925754a1a904f1f361024a154c499fb613a427b8493208e12142018ed494670824026869b189228cc7fe8fdb208e409c0368485013e57742fd904b0b6a1d14201889b20c1312634d85890b6e027c2fb4a3389ee13a40268493008e0d841b7804b05f2020c27d84f106d20cbc5198ff71faa404c7ba84850616027c72d8403203528ce27b84e9092605d40d0820b1ff23f5c8158f9705be12146ff8b9f189204ec05d940c916f22dc0258a3317963e06829901d041640d25e5cbcb0432084c8094bcba02a083c8134a33808e012c026803114662f2c7fe8fdb0ba6416c2cf804d208e00c49d3841910e2484c9f8904a9797012c04182191fee3f547ba85790eb2106499684a3203128ce1b0836f05f240147f19053203a3e8408382df20de16147f184e909ee124ca058485010e2e7c40a80c3038122de104817706c213a41b784f702f222dc7f19053103e0be480e820b05be40d40d580792b9e00bc8378493090a28ca47fc42f014522de104817702f2207c45b8219041e409c0d580792b9e574c01748b789f605dc27884e909ee05e47fb8fd5202a084c80981ab00f2573c0178493202e56bc24295d12035207e02580968f771a6c2c4863c8f6f05dc0bc95d6845b05dc0bc85690ad600ba04bc2712ad10246048909f012e08b480f881f1f0210b485487b70432415a3dbc0970122427c40f8f81211a10b485487bb20e608b480f858507fe22dc99b88c70f6e4e3245bc0970122427c40f8f81211a10b485487bb20e608b480f8585008a0ffc0bb83dd293612047f3804902660b5482b8759116d207e84687bb20e608b480f8045012e0ffc40f95bf20ad207e04b80830f7610d48469073045a407c2c2804507fe0d8427487cd0f964cdc90993cb07ba4f4485d8481217e162c355875d201108b6846822d00963e0403280551fce01447d280310f7641cc04b83ff09d213dc2428435092608dc67b881f011e03d47e493df2bc9207e048909f045a025c02587bb086a1a7c11b858f20e601547f384851f02019401883ff0f9a1f2c99b921328a24f4485d90bf17964fca116c7bb20e6025c1ff8091213e207c854842d1f02423401c806511fe42dca6a8209045a024ca5a9038a16f025c1ff881f2152024484f908d085a3e0403288ff1fce1eec8398485179613dc27484930b1e0d8482b8fc3217e1aac804d3390ddd3f0e3a8889a97971d143ae889b255523fe40f90a9012e024484f908d085a3e041ff87bb20e642ec9e5887124264f4485f887b0fa621dc9ab848300ca) (q (ReplayFast.packedGroup 6 0x5a267428eed1a320d040f09687811a087ab42d18110ca2434431839705aa0bc415896850bd6553c3b286fb1cd2590467d5685a3020e0cb149189031e55d48eb92272d0a09f4b2e568590ca243443192cd0f2e498c3c984d70d2a0c5c3be925f0e8e3a02b41c7232c1159feaf58383077621943fc967f2c1e58349ff83832bd60eec432890d2cfe1fe4aa782ff0362583c4198d6f0c3e090412f5681907a0a22b0bd6171bd14bbe08b92eeacff57acb3dc3832cf6045cb3ed62525e559ee1c183bb10ca2434aa792eeacf305c417f53e585124f948c05677872e0de417c81cd26e559d637185e10ed159ce0e786e305fd59c629787a2aafb55f46b75307a60e2022b37c5ed056d59b6a1d8c26acd750ec6945669a876351ab33c14f2a45584e0769612accb04fc28f9663876a59869698188ac83212441c81e106825902b2fcc132c92343246dc6030f8a236c311565d90ca218c3b590932cb70b043f9541786ae09f418d40ef81de505ab2cc17705964bd2b2bc2f92cab1adc08b96538a160e3cb23817caca30a0c1ab8320a993112421740eba9923f5a072c0eb01c9593e0e6812b05fd593691c91ed06164962a39c0db0a3e062ca398804ac970bc474d564981b652bab23d31925d5591641a87fc85e30bc4b21d5eb1e25573e1c195ceac53590cb148d14ac870d341a08e80ac8354541ab8282ac7f20ecb1ec7f925e558ee0738254ac731adc3be4633872e18cc0e78276ab9f573c1dd55e585920e0caf256378776424c4325635a1262012b19c07f040555f68c082412afa218ab18c50b258958be37782fcac5b20e43fb562b8e461d9ab14c34319b9589eb11819cac4b4c141dd562382ae416ab10d2d30775587e43283bcac370bfc8628496aa7b184c2b842f18706388c789947d2a7a0bc429783bb0f4621941b2835b21255866050813502e50bc6b0a961b05761dc43cd87990b720e0c1dd8865121a577c1cb930d057a0bc41bc936f049e1aacb0c42f1857a070c2dc8383077621943fc82cd0e7e028417893ff05fd0bc617881732c3b05640ce561bac2a1e643cd87710e5a0aec16485b92bbe0e0c1cb930d06f2093c15e936f2bf6586635b877d09fe141c98085710dda3be2b0bc0db193d5856813819cabcb0eec4328397212554f6789953d2bc9584e073802eac23081c461807d1f95583ea1d8d8caa7b51f4711953d1e250a7e14f88c300fe0652b06d4311a51582e1649092aa7b54f42ad855d0aae5322a9ec2bb2a7a17c415e553d8ed21b4c3b3879b0f32577ca9e56098a5e1e82977d2ef05fd54f62dc83970ee24c341c186b70cd215c4980918109fe54f2b03cf4d2862363aaeccd471b0a5764613547da6863c4a1b9c36d06be0dcca3e560586da0d7c17d40e581ca00bab01c2cd0d69580616695ff85f60bf402a81d890a70b343698852abfb1dfcafdd4ad122957e61d794e5049603c482d82a3269a0a82a64c6e3299157d6978904aabe710f430955f194ba0d044e055ed8a6605ac0ca55eb8cc65792af3c283062206127fec38d0a163ff4a1d55e581a60672a6ec73329b9578e3e0886aabbb13cc22655d9827e0622a3ed30d28fa0de2aebc0512939574e03e8204aba34c141de55cf90ca1fe4a1d8d6eab9308fc13b55bf859a0de2addc3cd085d55c606d818aaad337ac06d8ca0aabf15642aa873eaa97508c180554586f24c341278570aa630f3c226551b8a5e1e72a8bc0b9020553f603c81fea9e71f8c4118103044e02e40d88276a9cb14cc1d886528ce319c42b854dd8e5a15c2a67c6450d1153263b487630bca3f5aa5fc7230fd552f697581170d6e125aa57c51f031552b63e183baa9530ea41bc549b849e184aa47c051291d5266164901ca92304fca45c51f0311521608b8496a8ef04bc24b54738ff250eaa28c71d0cb5513e6c9943b8a161a3aa1ac2c902ae0ccaa18c8a50a164c64347542b8ae24fcc0fe8330a8470db413b540d85da09da9ffc11725e54fe613b824b05794fd60d88260a7e71c743938570a7cb20e443146598cb2197c2b853d385924fe29e3c6b70dca1e042838f2ea78314a4229466188ce1a8232dc65b0cc215c29dcc45f29b922462008890902f1db440b50358a4a40d23e6c4050f993e962128fa4a76b018cadd53b1881e56fa9d6c06b27e9105620a93c6a74f10649f2538d880a4ed27cfc59f1f3d4e2e1d59570a6f7084ca72536f872e546a5fac42517e94d062c694bca66701bca4c53118086526a97fc05327710b1e0d382c69057069c4154249834a09223e2c1a50f89209e0d288269053069441447c9834a1f2242cc3c910b110ee1e4843a90830f2442048438792210a97cc5210f29406e1cc901aa02b0e3c80a50138a5e404a95fc045297d22de11888b6a4db01c4a4252158a0e552a877c41b279522ee2db88baa0b714c482d4fa18b2e3e82862c059292142fe11c94f288ab10ac22a50bb80b24e2a85bc3a522e250c43d050ada5a24b342908795031242a637d81350961427eaaf825ca1270e3c28587f9121a05f4a8b92eaa1230e6409786eb05f942360f99256a1131474a7e50778a4e0eac3d0507386fe0ed2837c5090d1d418629092d1259a06241878794a0b70eb407881948ccb1994069505782ce513a827c2c9072e4bdc97782f886274b343c983130fe5412e1a083bca08f14cc1d8865302ae) (ReplayFast.packedGroup 6 0x13a4aa98090ac530e041dd8863259a39a4844967b1e05544eb5a80970dbe58a40e1951305fd58a6b5a8097057a579631a901a812f025ca89c12f022e0e04ae085091df151f643286298ff205f2312c16b20b5025eb5a876f012e5794b5a8399012e0b2417c81c305fa1ba436b876f2d45150e9e69688843f18a42a18624812f087c151821f2d6a1dbc03496292bbe0ef443387bd054e06741d692f5012e0bfc35b8f0d1cd23c3ca898cfa812f0e640e6809705de1e1a10fd6b500d251f410f56958e065572a3ec39903860be41608e6928fa37341de886307022124966876d1e1e1fcc3819417a82e1e4a10fc21f2d6a01a47349629077a21943fc8863259a5a646f5870307025a52b4cd629077a21943fc886310924b341cc83812d965b3417c82ff05821baca8a87032d323caab66d62904de456ab65cd150e065a56b4a817eac8330e40f08c12843f5ad403482bd2c5202e431a96bf1cd237341de81b110d2208cb2080f519f6078410f564190c633ecb208f0ead931b94b0d56c78dca5b1609782fead8741bc79656c18b721d0ab5fc39728460be2b5ec08302e55aeea7e9226ad7350043b455ed8666055c0ce55cd8bd610daae0d62502f9041639193910f1101a678996b50732041436f80692d5e406c3c484e109d25734af595c1024a04ac0ce80d3076257b4304930d2c26156c31e55c185fe0bf42ca83652b8218f2ae6d6b5020a1b7c1cc878909d2406c03496af0c6e18bc0ce80d3204e0ec42dc8719261a5732b5bc6e303960bfa7eac0d30cae3f52b5ac0691e215ace08b812f02fa142479655d99b0a147caec56a984a657caaeed5dd095d5a9e37d8652ad3b10f43348612ac5b4624aba92268c234b4406d829dabce136c0c5410580d25abc08286112d423c4c1648399033a0e9c0ba8157203a0de414e8fca8c23041416480692d5e5a74848962d2d520b241cc8611033958ee40296488c230eac0ba815701a60de47e586112c7558b603496af020a5a74789819d07020eac1cc82c902ea055c80e80d3204e14cc98683791f96077c2de86450c2208fc8bc964303864dbc27f82f92b46045c50c817d2c5a0a12b52c51f25ad3cfe6f58ca12c923cfab2fd65f19895a7608282c900d25abc7ab8ded07564e2c1c08f412bbe5a9c1dd839710c60de49688839047e5a92b21d3011fc1584637d831aa8fb0d0c7874ac183920bfa162c38127ea1fe4560883307325a746b786eb01860b129fac117025e05f40bd8509018635ea082d47d2c86041415d50679a8e41bc7394f299b1a41bc7944ac18a225a72162c78d05fe18549fa429fac220a7ca7241b99bb207847394105ac8601a4b578f13033a0af40e18209072e01a40ba80d3204e14cc1d8829f0df64c3478888a9020a3c3c1a18e68820b0e041da886310ca1fe46e68e691df22b045638ac50a1205fc91381e710924824833825705aa02ec05f81b9101e1e9c08282c50fe60c7413d8107231246cc0959612ad630d9c13b56af8ee21dbc7ab56ad8cc659c2b55c1f320395aa66c98f2f0a124b12b53cf571bda36449c582411e820eec43192d110725a96b248ca302ae40747e581df01aa0a0ab51c19d02ea055c80e83a906f20ccc2de824f1ee2080ab50d3431ead5a7e09582f8ad3b3be48378d6ead37345c0f08decad3314240bf56418e065902b4bccc501b6304ab4ac4d70f295a4e37d8762ad2359fc613568ba8623d42b3fd431193d59eea79819cab9f17c43b4406980d2573ab33d4311cfd5976b458d46ac1b4e5c97c51cfa5f2473c0c455f1a03a0672a8ec12f0596599a776c25d03620bfa46dc86507751996332819c8fbb1c843d040e582de3f2c0ce406991b6589c46d82a31dda236c034819c81c733748308c1280d30e0c1dd8865072e424c1c1951d03060eec432890d2a9e593c43488230ff2092c1cb825704f206bc165850b2cba40543bf8603017202ec30a8277049206c43ee80e32be203c403440e3830609e40728069068239a2034d18901ea038c034821eaa3b0eb41dd8863259a33748448d0d01e24662a79c15920b53bb646d960d2cf63d4416a82f11dda117c12583970a16589c74282a31a321724046838320960d04432886929e62434a8e567b833a236cafcc6752bf1583615388daabcb577c97b557dac1a37a246dc8db0576236cb3d52ef921a553c3fc92ef25e5236eb3f88db2bca0e0cb4883bb10ca1fe4b3583830776218c968968910ca1fe4b3683830776218c96682c9075240740ab81df06661bec3ca8515032a0354abe5691a30221943fc944eabcb579446d568f8eea093c1bc568d872e073c37182faabcf4b4441c95e70fe55a2e6c79539184d5a26290957091b7236cae7431386260a12af1d5e302015a16485891520c221b2770c5eb0ec9236e0ce8ee111b550be0aa942e91b719e41c188da9dc3460443287f907064ffc8c08865121a3b8406a83972cfe0ac4789954f05fa0bfc1b281b1233239a48c08869104621943fc8863259a422468690150682078407a821e9dc319e41c18ee111b70eec285839704ae2194b2e87f9121a4054975877f015215f446d4ee18706460443287f927fe4604434882310ca243443192cd072e59fcb4282b12a9e593c17e82ff06ca06c4b44968b1cd2422468681e11dc15a2e8cc815902e65a1e03a80a29dc33b8468683412d0d))) (q (ReplayFast.packedGroup 6 0x55a458c8b1b1e9a32848c1838f0a5e1e8c5098645089204d409f813b026e0c24144964d246e20ec22f83f70ff220b443f92f3202a09149be41f998e637a46f78deb18721c0c29083450b8e07e4933925f059a39ee2da873a98e75be491383451e9a3284b6e8f5496070e3c97988012a99285e03a80a3002a03ca509c1851012201c41e884b0512594432296a690a707dc67d43218b8a1a22176d6f31b6103aeb779589056607dc11696fd05da214cac98e7b2b26214c50b8a132b26214c19080eb01b604fc5818b05071e14bc7f187a32ce619149ff40ebab26214c4c6898f192e14bc7f187a10aae59cc075812f18e612ec64653ff8512045cb1f53298c8a559a190c32101b646b60c28809100e20f442582892ca2191437d879e8643214c4c6898f0a5e3f8c3d086fb064139ee50a8a191b62378461c813f0a3e0e3cb7d8188942f564c42981e11427297452d8c5d1cf659241c796fa8623405495c80fc85db0bb424d82d52a7a4ca45098a171b6237bc61c838f06224744913830f20c248fc3fb93ff23590c461c781e529320c5c1858311026e543416287f71216405497592f3090e40baa4cc52123ae0624186880b12424be2994c3972de65be48e89045244e410c187923f235a05c4b739604a35b410c8228745072e0b548d69499020e09bc133914f06f200ec177923d090e048c99484ceaa7b0bb409a816f02ba05acb39953d2df237bc61c852103122014405890d1242553cb4992f8aa7b0e5c8229043220a5814986826f04ce09c48a7837901ea03ec16682ef230648e43b180f30892110c39280292a790bb6b7f96f72de65be48e8922720860c3c91f97012c0a500c1768172ae03410c822839702e252641338379059a0bbc3a185b50ed15bfe0b796fe9f6b3edc7da8378adff0e5cb7b96f9220a4114b02904304de099c8a7837901ea0b2c7ca9182adfb562411681f72dde0acc4e089bf071e5bc442995932cbe5bee40287f925e6045cb398fe38a5e404c7f187a2adf30784b7956f79b6237846f78c392deb147c844813f272d5bce73f8c5d2dba3a12b78ccc51a26304cb6e8d18a8070e5cb78837904ce0becb0294030426084489156f19f1e08448224b27964e2c1428e81f8addf065cac456ed8ab217d2b73c2672dc70bb41bc4321871e59ccb46811705824bcc19088490fed42de35590b6adc305bc19956af822e05ca98fc5312c2606542298155263d58169139105042e4802ac4d6df1d355266913920105fe08643ae923aa09f07fcaba807f28e9245eb4693f283f31e54849891a83ef0abc0ce891704625b7c15782b11d7236f454181c3072e05d48278ebf0c9a526416481f703f20be4b4781250cee43248595499adbe3afc1168e51293256243b38ebaab1336f4b578eb8a09f05d415882af0ee20a7c82782c903ee04948595499840e3faca3a524985921c8c1984917855e245c0ce4e918c8a1e8a48bd4992dbe0abc1588eb91b7a070c11696051d7649243268917010608f42e085f12b11245e15782b124925b7c75c8dbd0c9a581475d8e51038608b448b823b0ece4bbc37d891b0f25245e11e910d220a17042f8830d1d221e4c22f8916adab1704b6a564b8be208f2924c2af2dbe3afc1588eb9038608b416a80d30c8a592c748838f0a164bbc22f92490fc223a430a86890b8208f40418171020602e4b5f5605adbe0abc6de8e5105623ae411696052d5f5a54977891aad0316e49dd873aa5df0e3c9775605855e0ac4b6f8a7f15063afc81380d32c0a5a040e18083047a1704b6f8ebf01a6191475c822d05aa592cac4ce91071e4bbc22f9588ac0b16e40e1839706da093cb0282f90d5615c42c5817104795a0615787452dbe3afc06990270b721dc40ba839706f20b3439f82af2dbe0ac475c822d05aa4664b2580d51d220e3c977845f0fc20402b3bc6fb0f21213606d96890c9a1f76b408808831b036c0c68f530fba202441e82890c8a59c23eec0db2c92062c7a085150fb906361a2818d1e8214ac3d087a30df619144269514845b5b7c75e96e7073e0b24b708ca32dc60a941598ded1e9e5b747ab822d0e461be4199833100fe46d2116c22d1ea542ce1cb83792cee04ac9b9422dadc2328cb6f8ebd054a37b41598f4f2dba3d5cb5780db2dce0e7c16496e3072e465c7a09649101220f411681df05120a0c322823f0f460dbe2788378845b345c7a785c705922c94590839706620cbc399816b02a2056c17c9677039e0734859822d06dd5bae03d80b2adcf5b8465196e32dbe3af415282b31bda3d3cb6e8f57074a328c6f680db2d363a0c68b962d068a3d4cb7396e9aa5255ec3cf56e7994637b406d8b251642460c29787a10f461124334923901d6117c77556e580f20812b5dd6bb22195b8eb6f82af1d795b86b6f81971d795b7e1d98068adbb1934b4492cf2add5b6e3919026adb3121c3be56d78906491ab6ac6150d155b4e28e9540ada30eb497a56cfa69e12bab66d57b03fe01fc25956cbad12328a14fc53307620a7ab5ac86523015a6eb4d8e82ad470db4180569987061df2b20c7350ca558a641a8808aaa708a41505513984e5a2469452f790c60ef2162c849259a4be4b20831a812f1a3c6b7406980d25ad41c083bb10ca1fe41624091984e41bc6464069aa260a8ca8996b5012e1b7c1cc876f00d258a416492f705f6) (q (ReplayFast.packedGroup 6 0xcca308c0eb2c6a55f41c8898d032e5a44b96838b0482597477682c90c22579c741567f81b63a42af3d5e72cfd5b0e08b812f160635eaabed57d1bd958d6b8c9634acdf17ac3b4563587223734b3781972c693bb6061838b01d61fdc41893f51dd958d64c680eb2c6a0e2c120965d05820b24b61569584820e2c3b687f3105a1fdc402943b2d955976061838b01d60bec17e81b12e3e4fd2b1ac0eb2c6a0b24b2e566f9b9a0e444c680eb032e59bc16082c92d2a0e2c12096c3ad863d5ca278ca52e621fdab61c38b0eda1fcc3fb943b1e215a569a98d932e5e544ab37c2fb05fa04ac3b485ed293926364c69588ab1750ecb614fc5a5e24baa794d66f0d4132862968167032928563b68fc4931b065cb92972d142a3284794898d131e5c02794c3a504821bac06d8e910fee2862748d2d11072062c14385151d213286b968a1504821bac36f80eb2e663284164839f1e5232940488c9f0fee19349668839050a1e4c0ef958a9e53036c120838b01863ca47a88f2f0a1241bc47e87f70ffa20e441a82870cfa098a794d689100a1fe4b6e8f2899435cd46508ca50122327c62e87f7259a5a52b9ac24107165cc43fb906f1e525b747975733856a09041c580c314321fdc3fe92d110721f8c41a825d1902036cb44828301fa083468c5731a5a21844b448e84943341bc77c4a15ae5a1bac36f8a1514323764b989701ae02559ab98d06f0fee4b349688deb187237bc2908189026a4be437d87031b6250461649410ae5f20143fc8096ae5b03ac6b7572b8b7a1ceab94d2c112414e2e164938aae4f1adcb2355e7871a1dac06d8241018650ec3fb87fd2bce20d44608e7e8f5b1eb404957258d6e5c94b238f10ae4b1adc07597239b224d4c97589132582025ab23d64728755c86485954eacbb364ca8992cf2cb93f167e29688ae3f591412e4fc5900a2024416883d1f8958d60758d911b2658d4a89571dacce351a9bec80126f95a46b488ca2ae37030c18845438a8650eab8cc3a52d59573623395ccae2f0784b0251038186364287ec0c31b2543ce87e90f30432440ab8ac0c3184d5c4e2708492ae2313d42738492ae1f030cb86c7fd106a0982b85ce832cd23a142a18c5cacdb036c651966d184e0e3cb84c7fd0186090441a825cae0f4da492948538b66214ab82c5bd0ec15c063349700ade75bcc0ce5703a572040ab7ed38500264de2b7cc4870eb5232646a88c8ade705ac87041fb8a624c020adc15b03f55bbe3b7902701a614cc2dc964281d7562415782a501d53d567aa83451d09284e2dd867681d7065c67d96fd074a03ac15996f314265be463988a90ede39a4b8181ab158e5bbab81c2c9072e0cc49ff872d02d605bc17c82fd1cb6099ca1056ef8a5e1e8c3d0866929b9284e07596fd2de60e941598a13131a263c61c8c9f26525bbc639925b1941284e18296e901d65bcc5098c731b9a3c340f08f0f068a171c91157018cde568ab79c3970dd218dc3c34a1381d60e5c36f95932de61e240d784e12dde286458280db03c204fc50956ffad1e19dab7ecc810566373478996fbadba3c32b7cd6f3035e0b2452e96eeadef16dc2fa56f3872e1b7c80d827105f55bbe1cb86df203618dc317827105f60b343b485710b6a1d8ab76c52105920cc49ff960d8df604d4b0656e78b6a5bb439d4f9b82e612cc03c8f9aad5f1914ab756a7922a1df2b2fc1172c9b0e3c97940eb81d65622b1fc47b0e361b4cb0155dd8c5a5536af98570905320a43d740eb877e03aaa9ec521272f4e5cab7540381e20a82075d6df1d360a9407553ff85920cba802c38f0a1640129eed64720294df648a8780a1c3584ca3a50df89c2139422b50dd81b63202859c6ef05f53d3627c84569a1b48d42fa88538b6a194a1b7c1352d5d0c26294844c845b14a4aee41f78b12162caa540eb845a07dcac482b301d606ac42982c906de5bbc7a683330b7a080c011807d00f20c2248bd0dd21be0864870430985920e5c18489170bea073c2c582fa922f0c241648397122e1d74b4782fb04de28ce8598fce86130b241cb8a332d1e245c686830906f2585cab482670b8e448c92f82172435245e1648916946728cc137830921673e2c07a8fac9e9b562411681f701d6214c1b782c900fe46ac101816f1e99413e83490b5043240927a6c39702d60be40e6826727ba0de4686d069216a08747c74b278b7a01f4101436f8592077c1598397198a344c593969718265b7468c8771232e597c404883d05120a0c322823f06de45c2593c2b31a26077c1cb8b271a32409c069934d22f23f2a593c2c90c9a424c48d883b2a820a2428e80d520ae3432429c1f701d6562415982012a5255eca7e81ff2aea16dc03f8853164e1e7c6f4cde928525bda6f4c3092de6585c06d8ca52852193464b870d25592c9e3cf96f090a703ac0fb904e8613438c8ce821d231103aeac482b303ee08b4075830910a60b241978331072e056c0a8815f02de05ac17e82f90d56073c0e68267164e1dc46398e5b06f12c9e39c856327ba42cca01906890a70b2419887292d1a492437d832f072e05bc0b582fd05f21d740d48e5b2d1e2c9c9f9430981d60b2419781352dde07dc11683972d2e304cb1a818483f3078491340eb90a603acb779589056608b4734839703f20c246e64c738bea48d42da879e861307843b59227068a) (ReplayFast.packedGroup 6 0x16dc6f44d1980d206a42cc94a5002a006c00b801301e6535c68c4f5583c2361406d8fb49b0b313419e92269acb28cc1bc4d1983fe01a468c877106f213c43d086ab1fc61bc268cd6f105da37340f090dd1f692c7e285838f26fa4052426cded2d363d5c651884d1e9d1b3605181728d93009c00c80ca8ce30f441e684908cd758d443145458d9a1514364425f86fe097a308c66b0ce1134e2f6876880d301a4ac4428f85fa015417d40ff931a1e1a075c0cf2e62456a034c61126861844154806881230724b4f406981d61844034876f07320e84048828f05922c7c07f898d0dd2134a50cc5210311134eb98863d1f5a4a22147c2c929c204ac0b580c924ae0ccc0bc8251065503fe034809109a618441cc82c921220e843b787872af21b5c37484e109ca13a4a10828f051a115a071c3990dd614443c6409189a6065c6c280eb019e5cc40488d191eaa456a048c0eb2e62033c03488a91aca024430a915b14321fdc3fe883504c2085c071409181d6033cb988d650c220e84034957909c21394274915b01d65cc403488a9143202443fb806907321dbc986878700d21ba436b86111f72115c06a80ff20cf11642264fb98ce6263c8308a5c81231f7c3f087f9012241848334f9b82e223026c7c047283536160758b1f09a6033cb988d6500d20e644548a190ffa1f8c6c287871f36436a6c2c0690dd203acb988611020603f422c80d508a219b431e957909fe36143f1810301fa116406a890e9acb351c65c8d8f068a456a269cd6501d601a41cc86df0f125cc406784ff2036185445487450eee0b54b9684d322b23ee40d880370b060bfc095936522a2106c9d7848310ee23d43664fb984c220dc960868e89a75cb4075806907321b7c3c4973109a60b2c0d784ff09ca138480d86150c22361441a82610362085c17f89c1025603bcb5c84569f3705c47dc82fe9acb03ac03483990dbe1e24b98972d09fe1394270901b1aca36163fe868e9acb1f8c08180fd08b20354b5c8452963f0ab430848c1ae72012c17c449980fe0a82044d4311b0901a624c8069032e126403484991946126430896a101d612646c8838b0c220aa40448391164a2c841d382c92dda473c14987f72d660be4b229739009623040288a3289331264308962301112c5e109910491cf05d43b8940901a5126624c819c91830b241d3928903fa0a2cadf85708933184415482ad01120e44075969109324d0c07596070c220e9c16485c92d86473cba244998c220e9c16480eb09a6126435b8611074e0b2407585c9239e242c97544d3abfe0bec2c787688933492414a86f88113562424c8611055a0aa40cb808909a63c4244cc58f0b160bfa269c6112686239a044c61101d61d1444c8b1f164636447418d171946562c0428089011a1fdc9a192d11eae578429084d2913318449a180eb2d223594b33838d01d6226487e944f1a323d443fb87fd1002187c4248835122a230413093c706ae085c10696110ec52266075943111312c5637d84b2913314843a28b15162e344cb078085011202343fb92d12bc2134e0c480d7026e04fc3d5889909a535960758c271a8e364c65c808d26a6359224cd5890c224d0c24c81970c220aa415680eb11ce3a0c68b8f5319463d5c7a783450b8e1484886950124be05c435b90bf05fd239e07582d52e3a5a44b0385c90e061484a9c950d1236248496680d90ff224344058189026e5d144f789eb071e4bcc80a9505205d12663089343032e184415480eb09323644741910319463d5cac585210fee1ff496887e32bc2062408180d5026a04fc22c96cf1e81126630882ad01d612642e4d68b1b2512660758611055a5c740cb969105520e841c885212e8e1724ba292d1259a41840c492f9221a1bec18b8767244e01e424c45c98a4203acb8e8cb91b1a35942e4845f2072035447392d1259a4184aec818925f2443409a831702e23e6c91348e7871e184407587f71042239c48593f50d12553c17e82ff0c8a0db40d882a103be088aba3c0eb2e3a5a443a283ff26a65d1cba2c7f728754d4e1ff874501d64d4cba29747a5a24b3483095e125f20364a2e9252ae8b03ac3fb8096ad9f14a4b6757058baa5c12ba1d2e30f2d5d06128956aae7f10f49eb573d8a56194ab9dd52f06315ce617c964503b15cdeb948796ae430b2437186d328554a263ba92888ce719b43398570ab170e2c075958b2d665b220b2d2cd2add05860b28161005d5b0e1648c272d86473cb9082fcad570b24b5543158a424be418a8188ab7f1dccadf404f809e014417f57359972591c68b573387325552b98c0c31add5cbe22c8308ae4b1fe4347571f8d5617f437756f386fe0eeab6fc1df065d58e6b1c82fe80d301a475e56cb95862b1c017565da58e4222a70d64529c20be2b2dc90b0ef9473e29092d1259a473aab1c3ab2ac5591617c859905f9064637d84b68223064408854a9859252a2af3c64522e1263617d85952bfd18460758dcd0c220e644c688a90f0e1854af38d6eac6b4b3497c55e78716030c1208a192aa35914131431390720c4a560c12b15811846b6f861083d307a40f39550a82f4b3442494170fe555f60618a838482097253fc6fb0f2518464c680eb0c223af46de8d550ed60e34a1d80c304821fdc3fe883504ba06c417f812b024a596c17d835b14fe2a0cb794eed8e46))))) (q (q (q (ReplayFast.packedGroup 6 0x5a24789418d99f606341bd806904e6427c0ce8433073a345c7418ebd076a218c96695f91eae4224a798f409a2f39a40c68273213e06740348433073a345c034839d04da06741bd920926064bcc17292eb122a1f0c1da8e9aa607200448a8de925d54a26ad588a6a453163424b4d1780d257e468b51ad8b161bda139c2731e2145666de8deb076a440e97893088ff7180c4144273831a01a484f839d08660dec13687fb04e639441da88650ff2243487ed2f3241242de17292ea994b1b843b44273831a0dec84f835b00d20e743fd826d06c60d841ae82730866456c90490b703c2329285bd62d01ea5aea652cdbd194a0ed4172963d10c91fee03484331c02368c0f087faa13f0f040c64fc5848259fc3fb4fad870e1424090817c8ef70e243bd954905d139fe28581212639064623a81909bdf01a471146f3803a004c06542c586963a020c6ccfb1e2201a4379843301d601a43798433033a063416288e71bde49946f48e0091cf0eb447380d3204e0a6c3588fcb029e0b4a6f7c19d00d2499468b8de981e2416c8c4816f02d644348d980f505ca456c13792089a2f382c71f8383076a218c96694f3211238d2379c18d00d20a9468b8e3d1d063644881833d0366456c37992089a5316d43a14d17831a0a9415682c51a2e065c50a93431a513616061970d287534a61c480692d22172493286bf2c0e1d8c3b486fb22024be4904891b0a160b943144a1580d2285268bcd1700d2380473f8d472cd2187c0d9970e9a2f01a419e8a159a6e50c471c418d9cd237340f0818d00d210cc50a9226998b0b948d44a15886608040ff85b70aaa004c0ed92092d76213610d925e8ff701a47058383076a2194b1696bb0ff203d480a41f980b2525a0c6c06903f238f46f68e8305860cf41c383bf031a0acc6c891031b0a06cc12096e904ba3d5c418876d0fe506361df81971bda063442641f980d207e43fd8e011a8e36c4b3483891f711fee0fc82c5077e0ae4b5683bf057228540cb8cc485cf1fec42382e6998b0ae42a192650d7e345c0f0962d198a489a68bc6bf00d234a46f581b30ed2440490441f983f239a265cce7f2aba3a1258fc80513831fe448692f305c64baa0fcc2c5163e065c4e08cb90d7e0b0c1df82b31a2e5ba40fc8deb1872564c3b18de10df6346609f851f063a54bc0c44d179b9a0784b5d9227010655ec10095751bd207fa662d5692e0a080265cc19700d2368c0f08c4d01b658b258fc2c524ca2706034833d068a065c6d18c4d1c76078406d82b3077e37bcac98e35027e46b2162c6b7058a5cd465c82c50d6e01a44e08e011a8e3a0cb3483890366030c3fe87fb163e20d4423861f213e39fc1568432938301a416294f719721adc6628433138238f46c88ebd058606cc1c283b526060ba24e0c06908661adc4e083890586345c6aa95f525d5270603489c0998b1adc1568cc5067a34647d68d909a331adc1568d189f5b06cc9044d19998a0e2419e82c32e46345e0d98fad287533160348e3d1c7234dc061861f163d32e61628cb91a320ada65cc06919a632e46628d1719ba0b0c120838d28761dac3ff4d19858a0efc15c96ad058a0efc15c8a15032e34627dcc1b32e1136166c891032d3606cc8a386f323f1346616280691b0a34642a182c31f7236446f696951ead3ee616186b703f20e24694966b03663eb6ab687fa8a8701a471e8da3189a34dc2a18e3e942b065cb568a151b0b5c2c6d84a1580d20cf46d18c4d1a6e38fc1c580db04822852162c6b700d20b140ce8d851f5a334c6738d1719ba0e2419d882e9f5b01a421983ad049605d4834837929ae043c82d4f558b161bc26c2ccfb00d20b1468c86b700d210cc6c2969b244d3616034843313820e2465281f9105e394268cd57b040216dc2b085550ece1bc2652c82f1b79270670589bf870620be7e283b4886710cc70083471ca110ce19e83411c150b16152819705890bb699382ea858b0efc15986b700d20b1411f82ed19a6331468b8c132d2e5bc41c48e910a16596a176c23f05661adc17696e9086606346f64433847e1adc03489bf0866380462e83890a16036c748965a8867099c127824d035a08fc0f0882f25b203cc29787a10f461aac337844911663dc42c590f308660234765482f8ed627041c49329105d27060f08069189a036c8c149bf8ed61adc0348da3137e36c2176c069109a1dac17689c103c234646268ca5193e0e24326882e9a331dac06d8def05060e2416194e893831dac6d189bf87120b0c91492ea858b0efc1598d191f5a09dc2c882c5137e2704b78852f216e1e82162c5910c2a01a402f82c50ee24c341bc86af29ae1bc40168fe2858b01a442682ed1eaa07fc16281e11b0a036c6f7833d205245fc1bc80f3004a535a6f7c0691c7e5b7471c42c58d6e368c6f78c391f720cf416192eb06f2489c48594d7021e526418b82c49eab0bb4034801f29ae0de47dc8f5503c201d4aba96049f73368c19e90689f5b1adc03480b91f5a334c7dc8d169f5b34647d680b921fa45640c6c0691c7a3a0cb4d8ca3058606328accfad2dd202e435b806922b25c5c7dc8e00a2b33eb43b88069008e4ddc1bc94d7004a032a87ec6b700d2368c6f68fb98712142c80a88012d4d3ed637085709f5b02e435b93dd10993d561768069003e535c7aa94fd2af608046f4d52900fe) (q (ReplayFast.packedGroup 6 0x50c98489150f86460474d4143870e37ac58d8b191d7646049f2886310ca20e43fc8b1f050e405497991d7048a02fc08c806d028555b607582af19f5557631796eeaa931b0479655398a5e15c4a6e866f0ca554be0ef86450511540639a93aaa9771acc23e82d2a6fb0cec1da45438a8633ea64fcc9f1c164df47004c9fa9764df464f54bb9d760cfc728544385a20cc2a10c4e128855026436879699730cecb0f4c398ada00b416945438a860a8c075454399f6150c789489386fa50222a1cdcd0a8630e4075806911265a249688863284232e4b4492d110c60e1c78794091d355086b4488050ff201a4b7d86352af21444a768e229127224c6404cb99c1631a61c083ba9873224c0758cb91e2601a46348da31bd637b461c9309263214844858dd925a24b340c4952125f204d46f086fb073931a66f794bb1e220abc6348ebb26065a2265ccf130a87224c6e68cb90bda320406d85432a1932e6b7d8c808f03185435b8780912733ec0cb889319723c4c0348e9b1c4637343b6837d0776218c7348f0f05860ceca10414ba6ce06f20a3c14b000e051a65ccf13032e224c0348e23070e3a6c1dd886310ca4b343fc8fad1e1e3be4a9085311e06059ca8c4b1f869227047a948939b9a3c4c44980eb163e0e6c7cb80692a012c8e3fc8fac963f224c58f80eb056201a41c083bb10c62194966890d164638f471c92eb0c9a1adcb49879296470e041dd8865121a21143fc88631f5a4b341c0876d0e8a32e4161833b2112505c3f986fb034a091426787670ec6227c11d82310d6e443491392eb05d6018c5918d9099733a0c65c9513a5d61bec84f53199f5a4c6490a550ba60a3eb258fc0eb032e2c7c1cd80691f2e3a6ca80ce2306fa0eec43287f929db3eb477c544f82ae51d2436c38f10d93d3e06a944e90db246c49189c110d93afe22494749d731ca43b34b1f832e01a458f8f571c7e3afc1c4918110ca1fe448689c125e64bac08b82e502ae53b258fc19700d2055c58f8ded1b4636f41c383bb10ca1fe448689c12a012c7e0ab819701d60ac41d48069163e38f47058e39230219344319475259a20e406a96d3051238d40ef8d08963f065c07582b12a163ae41d483871e9e3af458f94de9e9f19340ab83a91382246c3c986fb28ea0cd407691ab0ecd3ae67a78eb913825ad2a85c157032e03ac15883a9060a1d14a85864d24c651d4076844924a6496422f93c5244e46ac114822f24be48247d4910caa173d3c75c8387230221943fc890d2a034bcc975811705ca53b6904823502e53e5e2888f9685db048417654e9808e032aa4cc5550ced525e16783329e83242c3fb838725e6328616e92ea963f20e49668f4f1e821934650816701aa2c7ca27c1df05113d067a796d31e8150863819416a8130d241dc537d86760d0c71d4c9f86923a02139d2d1259a5784ab780d526f903ae64f82731d3601a47118e69067603aa9fad65d07754f769be8790a78f1b743b14273993e09cc0ce537d8c8a0a82139d62304e54dde069829b26a7055c7e553278c2a1adc3c650dd8d561cea64fc273055233ea53fc6152af109ce6b7932704e6067216cc6db0f090a161d5964084e70a149938dcd00d25c64711824105b22014139428580d2388c6e69327050a0e9429787a30c8a43749a942859e26090499382d91076201448d838b2d12327c326828503be29fc34784d72a8129fe3b687f70fe60b041618c5d073e29fc1985327a64e35ba794c4590c2a3ca2993d3271b994dd636e8768a64f4c9c6f753658dba1e129a9c24105b253b2993c89304820b6443296f29127065c74d42d981861fe499384d90d1d097616f82d91126097216bc38505ad4ca628886f4a64f0e2c3fc8833105a05ec985c2db04b9411e0f98c609eab0eacb4149c1871e27027a8c2cf21193cfe48692eb0d6e1da216bc7f70ffa1fcc41a835705ae09726c9c2370ed1364608c811d0f7136163229676942b4c2c48549ef8e46411a04bccfb032e025a4f5c58f03b5172616886d126e9025e7889327012e06341cf82a526860634b48827901d6172479f82171b0a364c7aa92d12bc1172628589eb28761fdc40092cd122a28542e4964725f2228c35b86fb0ec6581a4f5c0d701b20e3c3b580691b1a34dc4f789eb1b263d549948d91239e191c97982c10232047441487f29b0b50ec6c287f70c3e4b44af08f509e7f3cfc9688f54a6533d540b285c8a64f0ab404b531d8096076a7aac38f00d21fdc485943b25e64bac1718d369e7f3cfcaf0971b1b253cfeb8a8310812f065c04b4b1f866a342437d8f410a3a1e4204bcf11031a025c6f7931d163e3cfc7868def073e01a429787a10e5a3c3c35f85c724ca3d5492f4f3f873e5a0a58fd19707120e7c1a59683163e3cfa98ec0971b9a3c3464096dd1e254c4e3948fb982be12ca6c8c50b07121dac3fb8801259a473c48a956f05821dfc3be86490c8e1fcc30d86bb2a15345e33e877e812f01a415980971c7a37b46c883870366345c418883725a24b0434784d7032e328cb36818a812f0acc0c6839f032e025a2a1c6fb0ecd025eb568543071e37347dc838f0a16025c6c9517b8d361d9a7e2c21722f53ee67dc943a8a8701a46d18d370a8631347e2943aa6074c4c402509f8d6e1d8a04bc0970fee1ff496888352a26345e0d9957c873b14a49d542739902) (ReplayFast.packedGroup 6 0xcaa136d19d0eb2462211fc35922ee15c20dcc45f24ea106c890418d81ea459a0a7c46d08a100960128f94821f10cc66e8cd30676339a075c327021d032e8b680f5233d02ce2c78c72804b009400f80f2812f207c07582092aba053c059826d04e2025c15e818d0339025e075820900d20e9404b95790f0e138428885990e821e82059d17f033a053c1d2960922fe053c1d2955d01d6082404b82a5103e01a406580b3037216e4b3841b9829e08241d296e925e60e4c3b8823f22e21914399834b0a220b1447386692c2e55a445985c72446497436081b8858b0cf4162434b872655e4317863e847f138429593630f1102ce0a7955d054a03ac10483a501965ba440f8393012e4bcc3bb917f00d21dc41ac852f22e219142dc86690c7e13a439980b30f0e18dc13583790a864d22059c51129da1fdcb7e80d501d601a435b878304ee08fc059801f002604cc1a58c43067a3a446d8434b81d60824b74806914ba1cb41a54733841238e47008e3b24b6368a396d4ed02421fdc7488dd88697313462e94171919032e0a7881f01d60824aae8393012e01a439691870196155c304957926521e1a065c14f2aba45fc15283a501d608241c98097103e4bcc39980cb230e1e643b8863f09d24c341a58787158e1eca1a5c14f074a03ac104955d0726025c3b88733103e45fc15292f301963f148c387990c7e144427f806911661e0c1a580eb00d2245c041816f065e0db413b80b901fa1f7c3f087f902fe53b41aa8c4d1d22368a31fd5790c7e185402f930c9167053c3b888e72c2e55a42e392052446414c106930d2c86442c459851102e2491452e84851bb2036c6465187aace053a7e2c7330e5a0e4c1d283592dfa14bc8b886691f8a09dc31b87b322ef3dc401480f29f8b0db4b75832e8c7f590c31f9578819703ac104806904060074009807900fa032c8bb8917069755a41a58c4d01b6368a48bc917043a3f128bbd1772c2e55a42e3915701ea442a8bbd177230e086c48b517f81d60824aae814f032e0af40c6d377031929768d491b1041e469a473d17f22ee083c8c3481f829e207cb0a814f01d6082440f82bd2aba1c8c0ce818d81d60824034818d0736239a40fd55d0726053c1d280eb041201a43b8809729ae3d4440f827104ce076cabc8787002e13a4367898f85a60de240fc14f074a5824aae8393029e0e940758209012e3d44152819729ae5ba403487710df61c6440f8ed5261a263c52e8fe2931f053cac98069131e3f8a40fc14f0e3255741c980eb0412025c7a88069032e535cabe881f14bb28f419e8a5caafb053c38c86fb2aba0e4c1d280eb0412025c7a8959300d2263c40f4f518c6e1b6c3c3481f87260e943b8957d1fc606b4986881f04ed263e4c78a3d14ba3d44582557d8d9253a40148fe2a9af3d540a752f3874a0e54639858b0b121e1a7a8c2c31a31043e0878def8d620b4a6f4c51109210b5e0a88f5084bb1b94a5c418185ae09740c0414f9e2637bcabe819d2afa577caae958b04960eb4979876f07360de4ac4962300d2416c6f4814f29ae4992ac4d57d2b1203aa979d2f3031a588cac5d2f32afa0af2ac4c3471d3555f6aae82a5032e3c3464096dd1b9955b606d90389b1b1adc1764d139a2606cc6c6555daaba37ba716c6bd1c59557697982bf1ade4bcc04b80eb036601a41ca956501865572ab2d4f72aca1e1aaaec0cf2289505e16182eca7cb0e547cb52f3841203aa175c37d05d54a2606a8c9e8d0716942d58682a467218cb7951598a5242b2881c37d06fe34da85bc76d282d3d3e1be83ba9bd71c6c23d84ac994309041c2882c993f14a422b4c398d8a499258dc3a703e61484846960d066129f61cd86cf0f11150e5928c3906230e6c1bc40eb8a864d0c67d956d01d60672178c9c11009050e85b92f281d70c441ad85430a661e8c32280eb07360decab6878f00d20ac40a18e0b1c7a38e417883bb1c2e2194434845f121a1efc34492eb0b82171435b87691c75050e18880eb04da0e6c1bd956d02863a6c1dd88650ff2243453e90fd1e21050e07583110736050a540c33b251129f619d89c11d0524462ca863885db0e1c1764311aada0c440ce484783625722176c2ed1f590d66013802101e50c460348e230a860c440758359070e5894a7685110ef51ece317863729b91dee1d8877102ea4c34aae933886af0d5c16096df05050d66ab68e9a86431c849d54311aada0c440ce431d8e46194a188c0691c463c44190876b070e150cab680eb04ae01a481386fb0622327c8ac8359202a4bcc05c80bb017e046465082c3063a0eec431886510921fcc422890d0636069411f82470ef64c2436186bb163607a218ec2c3070e29f45408ebb0d7e4c2448589111092211c3de831b063a0ba43ad806d24661eca650ce81220637aa1acc3870ff220044328915076e4c2475d43118ed60e1c0348311047e32843fc92c110ca37ac161835899431dac1c392f31d360eec43188650fe624346504deba3023942188d0270e320a7c1d8877102ea4c341bc8c3905a6043c7e580d51fc6071c2f3823d01060c443b480b90b2209da190c54301d60ac4ab6878f00d2050c71e8e0b1c720e3c17883bb1c2e21a422f87bf06412c7e0ab83348643034cb6d8645064238ea58ccf4f0669050e1828543030655b406996db02ae3f2c06a8f110c8a))) (q (ReplayFast.packedGroup 6 0x35a4046845f1dd63714236970e9dd759e4ba0970c9b8b1d742f285892dfa2fcc2f093511ad2025c22f86fb032e314c28287ee9ad35bf45e986fb0336065c7758c7908c214143f78ef50e461c847318ee7027e52444028809100e1fe441e884b2b4235a41528dc501b60784b2847ef8a3614e43f792f8a53f096c6994bf38bc24a7c5f99745098a5c6aba2c5e50bc24a7c76651e5ae1a120c893921d042e49925f9d29f26a216342f0858f0bca1d748f28bf2ae3b104c766570dae1a444a5f9d71d092e045cb63819b17e6140c9058e19071205f43fc88ad2e4614e428c851724833bc43908ee2a4175d1420d840f2482085c9055745a2265d06201911aae3b3b6437d819b17e612fc79087212e39479694f85e123ca5c6e0cd8bf2a3cb4a7c9a885e70bc2163c2f2875d2cf25d04b8d8e2f054a2f9c6be91e50366030c8a257418bca020c2f081972e363b646ed8be7191e1174b9ac0db0a3640e2b98c5232a315cb6275853eae472f7422e8eccae3b3b645f3845d0a0640ac79a4bf3812e2fcab8dc58d0eba05c424b51e5ad36233a40ac815090647941ef5717ae0a48dc1059252ae2b05c4893502b8a3240aa481c04509060b84481570da41a085c923529f8b1a17842c785e50ae61d74b86861f033611b4219970b243249d494f970f008a120c481c90307bd5c3e90c929f05c24962b86c5e10bca5c340cd846cae1b17942c485e1033610cc94d970b88c2116c5e3543d890650f29a8c5e70b1a16242f085e50eba4d42997d32f07bd4d460cd970b2dfa33a467e8cfb19ee590422d84bf19f2065c39084752dd2303c9a88d02ae1733a42628cfaa6a312442709350ae134d742a25705a42e100c90656fd872a1e1ab7dc50d25b5552e1cb81c32a955056ad686390eea5052b78d64d2ddf4f340c456c3859252e2a9bc3830c3e54dcb7946878d0e1efc45756a9875e1e7ab1ec5db085d566e1be834911654dfe3b6824126fe55027d4c38702f91f3603287cc8437086c7d453b1806e4ec27e4c3812c793d461cd8f5081d303a4ba0466d8cda5aa241fc83f1f9151c6290959a84eb140c13a413187025b0a086c6e50ce204c4a38810d092d4fae29493eaaddb0e343be56eb871605fab64c12f2d915ba628c851b183558f61c5963c954b12fc2628f24953b5b4c55284b915395b7e0e682f8ada712fc2628ae8a89706aca2556c3a84a05fa7e2cfc52bc1527e092949e993b146428d851719395aee277844ead6b165c91856b38a32146c5ac56a78a32424cb50c8ad0a715a7e29484aea98314d4a604e2d89d638b2b4dc01d002603229cbcc911e92146c9cb5351a15a4d42911d2230a715a5e6ee84b91bcd55360d7954cad2b31e47738ef52dea398aaa6c36d059a5532b49d34d09595a46b488ceb097233b2b48c4c5097e341264dcc9b07d557762b8824f2bb95a2e28c96689ccb5564732568389e6139424a567f9da611745f1567187321e32815d02b0a7159b61c0946187765184432566b8a321e52b34c3812315513e1d4944eaccf0e2cb2dc5192315585603e9614ac8713bc27c844cac83140c680563d871e356a094c017059604a4b9c54a982ea52a2b17c63501c558b628288fc809f013c9c1549f88fa527a3e7c7cf0289585e2658d5eac2b55d4a4094b6ac23057c9ff560f88ba3b1c2638ecea70f4e1c674560d8f520fa47df859705fd58262c5858f05f5581e2c683eeabff119c21b55fb8a0614047564eb58e061c3475a55f5a5a65bca9b1c68f1859326e02c93629923324426084c71915324664884b919353d267a484c1098e3c9a7a4cf4909723ce2910c4e12441578e1c083b8abb3081c25655c9835206ac11e55b9818627721a8c51b06a156ae0e4805aab170fb400c8570ab13524453c557d85920eac19754f18b2a53c2a4fc2cb293d55a62aa95b8aabb140c5f042f7a18a124c17b8490aa93005400980f2aa8b0e5caa254ed8db21252a33c4cb098a3bf2961d2c307754fae9f5844ca68f0d941ad8300a4474d1c0c45205a9a20bfa8ffc0c3169d43e60259686a1eb1dc41649466a1e743e488590f5041e086c879510ba1f2087410990f2a1eb43d410a91f8a1f343e4885820b042e43ca885d223041a442a87cd20523fe084487c54d7831e05ca9b2c12b26c94e1e22e8b5ea6cb0494b095363872e014c02b954a9f6b0e040bf4ea59f6a3ad42638ea4a693049409580eea653056425753158a06321a97bc37f070627d2979c5032d314b8e22e8ed0a4bb4bc41de525bab662fa42658bc8a48b2f7c2638bd6a16706a40d790b2a443139422651b180f601d40b9519f8d6e45fa8c3ccad098e324a8bfc3832bf65a62859c56f0aba42ca74ad01707061f92747ce8f1d56131474a4e8f8996131c74751778f860ef2829c18b1f8b4b4497b4fb5898212e47554f9598fa3a462638c849c5b13cc22b4dd985fa1aac6d8d6452c5d339e1bf838316fd31ce22e8ece94ff578c1de4a5d8ada158c39f49179f5a4f34a4848e7803e004c09946d18da23ed2459d2e32a41207e2b6855b0de91f7e288852f210a1e1499c919306b619bc3d147b38a224d923ccc07f095d1cce2748a7f00bd1cb628891930f1118fe91a85b3270d0bb636082ec8a874b4442487f3030a09ec18c4433812e2f6a1a5d3150efd0cae1618ca0864f0c9caa48e3c864f1afc71642c5a442) (q (ReplayFast.packedGroup 6 0x1142da8745296a01ec443936880f701943ec807b2312179c92c80f9154a456c6fd9209046e20526fdc0372bdd335613790c4954b03e4019941f014e08241069209296243122f3d4c72682456c104941e80f701ec3ec83cd031e179c104820d24124d040d490c500b23d7c92c825704de076c930915b05aa15f407d80330d96031c35180a50ae219b407945e780ca179a551c16b236521e625184d08bcf05aca0c91b28383491c3ae926515464434877887b0fa600e40e0887924b2179c8eb80610126023c10480f901f646248ad93df244e0834904881584de575a2f3d2470eba4994551910d21de21c490981c124a6205411885e690f3491c3ae926515464434877887b0fa600e40e080450b6a1a7c43c85f7041208c49ed922690f3491c3ae926515464434877887726ae07048d787450be2494c268910d21de21c49098878954707043ae91af248e49943a28aa2837710b40dd4aa38476160455192530946475c9a692272e0e0f5c43f4aa389a2160499543d7a66e0f5a54fc5b126bd21e625191d7102b4d342f3d369244d070692380450b6a0ffc20d8413221a49640ddc23b292901162c683dd1e7606d40e083dd154a179c2c685e10b1e15cc3ae85b50e8a5c1415e82bf04f2095c0dd8403008a3df440a9292837749c493e82e10376203c40992e7095649b41a788792455240e93a8403250d21e618296e48a9b1b2c2a494a6836b07041ee81b50b1a16242c785730eba1d142a688791206449c87d910d008a120c17097092989240e2c6924107b915362a69125083649e22a6c54d10f3103c313c41b24e1153630f90fb224e444c2418f7d008a4cba0e0c3dd0b1a163c90586270a9a06d42f3858d0b1e17942b9875d10f2187c481927d241a3d2c105922b27be363c2e9934d231a457493d91dd00ce00f40e09271101e128c2d4921307f9240e2a681b510f2187c31383dd0eba100c2b98e3912064a4a43cc3dd0b1a162493c8403251d189e1ee858d1e7515362a68627154a3a82313c75d0bca163c2c683dd0a9a189c8f291af0d8e0d1c1a0820b10f20124a1f8dc490f30f7444c8e050e5212ec71b46278eba163c2c683dd0c4e15cc3a288790eba17941ee854d0b1a163cb828a9f009250fcb8b8dc50806082c9234a9f8b1e1634b828899092e38cc1a38e7d248d21e6b86841b21f644348938045068e15149ae81c08d8f4834241921c8c4f2a942f385e104ae0afa2a6caa50bce17847a882be87bb2a942f28e8d0bce179467487450eba15cc2f2858f0b12163454f85e710f20d1c932924724c248248d7804503660f7443a887711aa23d4363854d0c4d21e62b987451c26406c43c8cf5068233545514879a4ca491c90491af008a151443c83dc99ab1bec394872320360bfc7738ef5022e5b1c28e83811dba1e54284862912352a8e731901b1bf52a7e0da8aa50bce16342c4858f0bca15cc3ae8eeb1d1a2a7c5518ccd1d160d046fd4aa3953e17942c785890b1a179c55281b51d1a2a8c66a833b248e4984904861f1ed92a8e54f81b50b6a1d742f2858f0b1216342f38aa51d1a15cc1a3924724ca498490483c50d76185c0d092bf10e2484c9708e151546489a70ad5d32af64624929829527aa498a551c5b124a52a7e2f287231da61bec3ae85730bca163c2c4858d0bce06d45528eeb1d1a1ca43918e150706493c6768a9f15460d1caa3924724ca498490488630d76185c96692bf0f2621c432492e0a49f17945528e8d0df630e270ace1d18723852775cd691d193a2e92392612412187c02295b49ad30bfc08b8d13870659f261cc51d2afe46020dacaa50bce16342c485e10b1e17943ae86fb1a2635a40da82ff022e3a2c7758cf11d260d0472f87290e463b8c61c8ef09dd71d742c7858d036a3bacb3c9241a226103c9384eeb9dd61d742c781b505fe106c24197149dd706d42f385e10b1e100c20d8eeb2d8e341a775c75d0bca163c2f381b505fe16342c79717223601e47754e8b8eba163474591afadae4992745c5e11df6163cb6381b4987314743ca891b0ef31fe4b2641b58bc238943ae85e50b1e17842c4858d0bce2a946898d691d1633c47498347036a30e476c41b5868e499424083471e9646bc3bc971d241206d49d7887726ae493c37d8745248240ac266524f892e045c9278517266a4ad2927c745287946be1a392609d1717845528e8b1d393d2e92382e124193a2e2c68e8b068e3cee923840324a53bae02480a29d17179c2f08cfc9c7316342c797049a27406c3d98f510f0a143c74e8ecd19fa344c1a38e249a2738e47458d13098a38ba71cd2072406120c77d4d139a2638e2745c1b31a2613146be4bf3aa160ed2552caa517e61d742c496fd1ad3178478b4bf18a1a1242552cbf1154a1d742f285e10b124d445f98d692dfa066c5fb845b1dd52fc6552875d0bca163c2c4935117e635a4b7e8bf103362fda5f8c4c5097e2fac5f896c70e522e9c19e8bb8954b066c5524e7d8806493c8d784831d15371691b840324552a963ae85e50b1e17842c4935117e635a422f96fd012e371439187211e7612fc5528e7d2d8e0cf471b4f3b8bc217947754e8b85ca38ca6e2c5e50b1e17842c48bf30eba4d446b4845f012e371477596fd098a12fc79d8f4b2d8e1ca4725833d1d153bae23692589b8b1d742f2858f0b1a16245f985e126a2) (ReplayFast.packedGroup 6 0x128479144a987fe12a43d48e388d2716cc34944a98066012c25489eb03f2206c70a908a903700cc25481f9009627ac2018e1520e112a6471807509de13e422788e300ea13bc011877509f21dcc0d484a91036422c2c788ef0ae1206e4718077200601e481880751f820b5401984f909de0dac1b889031c6e0654109830b065e2d6c60580db237232fc22b85c50cce337a254c40d11c601d403b807900ba23ec81b9007095209e482a85b1061607c440d939b02e251ac7f244a9a00e40dc7e3836b09de06543ba877106e213d473e86970cee16e419c90b1096e4154254830d18b62ec273ec4ef1e9923ee471807507fe13e4277858f1ee923be2d9845691c700cc025887d87fe028a3ebc8ef11e64b843eb800d018d215e42b88fa909f17fc33d862287eb36442a9422989420fd2019c229006519063b987710b7a1ce2247c75320f510463e583372426233454f85d109361d1439e440580c621f47f241dd84e21902027c7730ee21ce439d849b060a013a019c033046e42d2027d3bd153d00ce83482350066013c7b78f771ef24dec20280712765013e0198209009e0774032938d0822168c427848f0ba1213e20880652765077601981dd20d51f4683a85778d3a2442247d3b70cf2244483a41dda0d2013c104841d0af200e4818884f119a0cdc775404f8eb241a2019d0690eb241a484d8e7d091e238c2088209009e077401987d10aea15dc85e8f4b27691f4601987d0891f238c24794d083bb0774551876f0aea15dc7d590bd04de55a20eec20920d2426c73e88e3009e1044a2a884e809f10445518f6d00663e6413790bb03ba40fc45f88c524264f4482085b9207a4f540278fb69edb3df43e882710aee077481f48e38822019410488e31fb21d6401a94191efa3d2e19b8911119a19e42e848e38412104455180591eda00d47a5826f27ce4e0c7f88fb10b72238c7f64f7da07615d43e84f6d88224efa7a5c033006a3e4a73ed09b046a41a47b7823515460824206875927ce3e242dc8f851cfa515a775c42527693b9e208806327653a2e2ce86791222416433d905d0b72418c3a693b3276d24463ba876f122139f63ba876f0cf219ec4888f829cc7231490993f0880f420c2038f8e9c7338e47bb840f20d538e6201841b1ef138de206904c9c671d343ac90629c2b103420c906a9c0b05bc8034dfba09a01c48144aa5a06601c48434aa38eea1dcc0d483cd0b3615c2481c5a30b4a40c2478c5790aee41ea115c079009608ac05148518b2e5bea38acbdd0c3e2f822d6c4a10b5a1c52427c5a50b9d20563ae92968a870df416183b50a86218a1aac3bb06aa0a1a409c64d102d189e23080db0c4d204628d918a8d470e3430f82748c4f146c2818fda87bb17ec1ee85b50bed15361cc850f2aa9152643285478ff224342a2c90725d513461a183b486a70e943d041c18382189c88d402590225312001c003004a0d4c11d924086a7000c20d84030476446a183c2e1060d009601289030476000a183c30b069e213c18392e70a8d0c1e428884f11e24b9c2a641ed861628920dfc057007b01340b94025800608ec01287450eba01140008003041217b411881bf09a20f341ff85b526da0fb43d484810062015c40a94ef298a023cb418583060a203c40992e711ea1b2c2a486a3007a562a0dfc40f246d00f603181ed04f211b429296fb0e8619a4069954908ad00963ae84d10e8a011400080030bda08c4a63820907fe16d47c68f8f1f16436c882911b13b220541708583007a20640df8305060e0c2c407881321e24b9c25588f524da0d4c13c936d07da120402b85452d060e0c8c0886326c21fcc9eb827b21c6063c012481990324f22268d127081e4a4a001c00309a201342da93411207240c2078421250d240e89084092235205687d840f242d1f66b028211041643ea268c4d1037b06f4943841324e1134602285b507fe5252047c2df05c24722001c0450b6a0ffc2fb808f00061a7c26885e7a226104c89044d18842106c93a41c18806103c889408f808a16d4001808f037606f62048902811f000c02285b524e2104c0dd8902800701141ff83ec800301142da81c10002000c047910d24a610240dd9258811f16d421081bc8007000411d910d081e494a000c001221a000c0b791d680f70c1497393c880070704000910d24a601143ae92650856179c1e685b50e8a01ec2fb808f00f2000a047c745291a16c42d4922724c606acb729451290101ee1198003a44e16c4a464001838216d403d91d700c200048ad80330006023ca6680fb041206f69a09258800701ec8eb9253094601849fe400180f6475c92984a300c207040de87d923120fdc4408883110e1f6c9cd87d3011e00040018005041203840a484d104f20c14abd92268fb306f40e094c724b201ec8eb925309461d7493280450e8a1f642f38879112e227c90987d3153e4ccc00092270b5208248bc92628fb306f40e0807b23ae494c25180610be213449ef922689a32a7c44387d31bf6335490441bd8382531c92c805300f6475c92984a30eba4994022874501f246249ef80af244e4bfc54f926110fe220c2be936726ae13442f385f119aa4e0c9048257006e08340de45e78902121c1f78057236501ee929875d24ca01ec2438aa280f7179c913807b28a623ba2f3c231269901ee0e0875d24ca)))) (q (q (ReplayFast.packedGroup 6 0x1dcc3b8849b09463f4c9a68fd900e20fe49e28885060a23343a1937b0b6a3f92002c4a90066001400385a303b2535401f8745021a46f494188c524264fc47e982291fe24d349b48fd88453168c114410d83b216643b9803329aa001c2d1800509521dd427784f503523f7c824810d095e400403784a327e251344de8883205a15c49cd85bd27c20c3c83e410d83b2166401994d5035212a408680051fbe05bc21a8f7700ca50643e5921311d24f4483e41d9800e168c002810d095200cc3b984e70ede1dc427a81a9092223c41eb848f20f6173c46288cb242612ac9f8900103b2121c7ef816d086a3ddc48193d107f60b5483e849b209223a41a7855525f5076683d84f509ce1244254803306c60dc4675843502da3f7c0ec904887af001c00287cd0b4612a41eb8483090a417c7c38fef0eb205b48de8e63201d0f5e00388f109ea139c24885a3000a0434254803319d610d4266816d07ae417c48c8fee87af22fc1eb88c6899b168c27784f5095e34142518fff0eb2479c9c64007800a0434254803309de139c27a9071000e1244857848319d610d4266816d095e401c2518d04899b4154857836306e23f940ecc2fd05c63342003c10d20e20014254803329aa00fcb888fe5090a33ac2668434800b04342548033000a001c8388f7f00ca07642a094d51fca12140b9889b20aa42c4108934d206d15060ec810d000e41c40028f7f007212a401990af090643bc438887710f6484c9ab87d327a221e48589007269a40dc9da905483b304340038745007e42bc3ab9054800f00143b984ef0ee213d400387450ea61d3401f8f8721960854482903e807f166434940078b4600142548033000e3ddc10a902d136215dc83c90751f3e231490993d127e241f49a69000800f001c2d1810d000a10d47b98577042a238c814803f20be3e9433c867b11de417201fc4a900665354b88942d1fb9001e2d1810d000a10d42548033043a084c3ac8f771ede001ca6a9711285a3d9a003cf77086a139c27a84911f0e120ca468edb1ed24d343b24005821a12a4019804b000a1664a6a869303b21d1426685410af2001c7ee82131fb215dc2e9826f1fd23fb47c98f9f007e4c822a0c0330952043400294d50b321a4c26685a30e8a41243e88213205a174c83c8f9f118a484c9f89001269a08a483e4007895200cc086804b000a53542cc8693294a0b54266886f10e2484c43b87ed2816001ca0e44cd8e8a41c47f2848502de401c251948d0a824cb20a6c4a126b63f0a002c10d0952001483890af1c0a41543ab858109464cb40b88fe4800b001425485a3099a4fc4807803320be084c3ac903f269a15dc2e990bd029a430a266c4a9110a233482f82130eb240fc2bb85d3217a3e7c8614005800a13342d684a90b464fc444288cd09ea13bc09a84af0ea61dcc1b5877106e20cbc3a185b90b96084c82e8f9f0aee41622e5d02d090652322d6c00502de16a67fd82131ffd133600288f10952133424188ed20f91336002810d09de13d4256875309ce12443b284cd1e46084c2509040800b1d4c47885a309ea139c24884a9000a16a49f888831142172c241907d0d4a16b418790488b9712a4a4645a989de13d4273849111e200142568753021a12a43b285770ba6172c40d8885119a3e7c2d444cd89de13d42569063099a41222e5c10d0eca13bc27a84ad0ea6139c24885770ba6206c0a685a9a18e41e4266c4a10b510536478804b095200cc1b183711f3e19ec9ea85ff118e234c0a6816d05fa075412b8622829b0dac1b883331f660a4ca7e40058b4612a401985bd269a00149f885d3288a40349ea8fb2800b00cc2de96e5060a13d4277934d095e1bec3a985a308b212a43b7877110fe220c442933727364d5c46685cb099a01bc4ec87d109064ebc002814c93b31d4c2d1867b291a120c2e99078899b00cc9a689d90cf6174c806414d89463c9c2668f25029a140c3f749d98aee402a4d8c69711dd23a690987750ee626c42b885bd26d240b22e6c8e90b99240e67a8ceb0d8a333247dc3310422483a476d02d209201c447648ef8eea1dc414a8a1291d33e3c10a904491c7416410e8f828b53120c791410d8b1e00cc2bb869f021a17d42da86930b52206e27a84e7092213bc25690bd20ea206c95545a98b1e1a4c471857700661a7c91a85f50b6a16a42ce96f7078e17fc474907b205a41f42be81a327a21a94a9348e98b1e1a7c01985f50b3a43349e190ee8d2700cc3b9876f29aa5c4437745a9895200cc83c90b9218e00e42bf93d110fe4cdc9d79311218653547f6410d8d3e1a4c471858f0b82116425480330eea1dcc1b184e70ede0dc40d485db0ae23dc4014801b13d6043456785a915b61a2484988e88b5316a403283f910fe4cdc477875d21064f2c86648ef89de13d42568465005a006c0148abf2d9612e455b469391c6163c254803309f213bc0d4869311de15dc34f89d90bf60f742b1845719d2035423688fb01e21dc423688fb0b5201941fc887f078e13bc27a819b095a2ec476989031cbe31d474983411f89240e323876f0ee24304481969497631dd43b9836b06e250aa481c61b15223b2474688f70e0e30e247dc19b057923be019858f0d26238c03284a90d3e17ec1ee846d0e8a431c29a945c91c73e3c2c7803309f213bc216869321f2115a40dc4830e92) (q (ReplayFast.packedGroup 6 0x12249754405879a0f442868405081759542494405879a0f445f8440189061214b2943fb879a41fc841853b26010f6e1e68421081e49a21ebc6ab040e0cb49a187428457155427d422980c200dcade41dd814e03d49d6414d88ea5c4ca8c410d8dd65b0a03dc38d0c3e140c3bf4065892654ac24a403f880216bc95f40338856163445e40078c12526431c4005800a0fec003803f20a2001455184a9006642742da85b700c900ce003803f20a2001455184a90066428c2dd85b900cb421c5528fc3214900ce01f80070066019400290c504ae12a47af90a10aea0432032c03f000e001455190510ea21d6485285b52139001e00287a920d2001421383db00f6001c0328229006600140fc81dd29aa00fc551859b00b212a40a69230832b1c94256414d85aa0d8c3b7877106e21204372814d1a2a347468d96412d4d053610e82131ece3de47b7814d0b7a3e2203dc00700ca00cc00281f900b212a4277836b09ce0dc427a842921f208ac05194cb203e01dc6799519065e16a40ca8ee51cc204fc62b4007806600140fc8059095213bc27384f5000e10a405194cb203e01dca8c8ee52136128c80840078066001455184a900f63de48458427000d01ee00294d100ca00cc00281f903ba535455182d5095212041eb84271fca3dfc0a690b10b7a40dc108840480cb00cc0028aa3095201ec7b9806520aa16d42db8427000e418c6fd94cb0902226a03dc033000a2a8c2ce8059095210a405194cb209a01dc240948d1ffd019682680051ee612a4032807b20c6226c1fdc48129a101ee032803303ba53540028fdd154612a43b885bd20522fd410a8e8b00f508a6019800503f20774a6a8aa30952534424086e50f5210a4213846b12220fec205905920aa3dcc8268065113608a4831440b890214d416a840b08223d9c7bc8f83029a13547c4889d0b7223347cf8f848823087467f440b9fca3dfc845803500ca3f0c26a90b1113e16f43e993b5206d0fee01984a9000a0774a6a87a908d62444213842915460f6c3b88fdd20b241547b9904d1c6616e42de905d205219ec5fa821500f50fe683483db8eb242d20eec00503ba5342114c5b90b7a41748148ee71f3d0776019800503f20d8c1b894b8807f0014551803f08b216e4b21403f845207742e08005006607e427784f523c60f6c01f8e33095a343a01fc459007e590a027c38f0fca3e4201fc1dd007e001455180330b763d7c02743db807e00140198f5f211e12849554229a9a200120eec1dd007e001401983d7085608a20eec1dd213508a67af90aa83bb00fc22c8005154600cc3d48cd51ebe3e0c7d3905903ba42e420588e3042242ac2db903a83bb16cc21b407b8f9601ec208403f88b20014551803f006600140fc94d103ba1b943b441dd800a0fe4551822903ba16e41ed8f1487f300cc00290c5054e11643d48aa306d60dc421b83f90b7a5b84a7e43f988b200143d4843729a200cc0fc836306e20fe412e84ef06d61dc41b884f502de0cbc257873c87f30014551859b079a1dcc0d486590b7d0f6e71990b487af1ea400242298d0242d20eec4592c85076633e93e2821b3e7c464884e800f41341b583710b6a16dc84a88fb2061001684d8007000a429a028c4f909de1dc42314007800a1dd427c84ef0ee20fec00385b30d2a118a027d03b04264162003c3fb021a00140278007122242ac2bf84a911de40dc1eb948707b63e8a003c04f000a12a4003842f1d99001e1fd804f11de00144888007006613e42778681207608547c181d9089d013e0ee83fb000e001401984f909de013c028822907f2521c7cc821503b23d8a1fccfb704263eea114c4f909de57a2028c4f909de3e8c028826f2706113a0eec67907f6043400284a9006613e427781dd009e08a485590370afe0f6e2d783da845313bc27c8033000a0fec027810d0452470499b88c7021a15e42d18005095200cc7e881d90b9908a603580f71121043600287750ede0434838858f07f208a483a43f9821a41c4002906d0eea13e4277877107f219e433e90790b66118e33b829b089d0fe61fc83fb800a590a1fcc10d20e2163c3ba8773035216cc2b88695159d0f5e27c96ba821b001483684a90066168c1eb8fbd021a22044428895119a077483a868128be0fe47ce948f0b32123a1fcc0f708c507763ba876f0b2a07721ebc5c1000e001401981d91eee085481691792c850766025807511fd0436035941c809f45e4227403f8b66590a003d083000e045c00284a900661dd43b981a92e2204342cc803f090a33ac4dc804e821b001c08b9711000a12a4019810d0b8210bc2428cea821b001c08b9711006633dc24481d9215d001e01984e709ea001ca6a8491021908a631c868d2c850436019810d19ed076682f8033136a1dd43b9836b06e206a42c785710b6e16d4198903f21960c3466b410d806600144da84a919d21dd43b984ef09ea06a4217858f0ae2176c2da8cff095a12f467c40079fba0014254803306c61dbc1b881a92e22001c2cc858f2c8a3fbc2178902800f1dd43b984ef09ea001c2568ff109421d444de8ced1a1e013eb1e8570800f013c25180071fa616c49a68fd8809f5c443ba877309de13d408684af269a3f640278a9f1fca2214466937a809f1dd43b985b50ae2013c4dc875d09063fba086c9bd19da15c42da842e800f) (ReplayFast.packedGroup 6 0x2a5c1e684fa88c710142a086450ad2158c208867709aa118c202819c88c710142a08411029a118c55888fb11fd118e1e68463086113561e7853101e2113a231c4050a8210441e8816f2d3e416c1ed892f08c625a428289650af21352497c4050a82104459a8b310af2141426a4463880a150423088ff080a1504208846316852446983818a91ff141440b44d589aa205a27dc4fb086115de2bb895a89f7158c2ad83cd09f610ba408c33b06fa599212ac255131d16762828810882310ac567859d11e215e420895c68b3b24bc2ce88f1032e15e448887fd101212e447f8986922324bc478859d032e15e448884b9130d244600d88f10af200b42ce84610f7e244436f81330fc624bc0cb8411005a008c7aa934302d205cc041810101b62804508891713f924be2088abe92230e543b496fd0f12170430a84e12bce1a12231c4630af2141420588ad115e1fe43df891115d2254c7d684611472246636f901b2daa1da2488c4b9115a1fe445592d1130e254447fd5a12c92279c1528a108b3b23c42bc8505082216745748a770702145c8c2840a8b3b23c42bc8411153a23c42bc85050822167425c8a7b137a23fc3fc8865115a412c2058a572db6118a47fc3cd1f5a4ad451c8487090a1b7c93e48118702204247dc8fb12b6117455448fb88c2116c4a048e9ae165c8a44fc6b7117910ae478842b09c2560c01183cf005223a2215c42b0d3a227c99c48f187b62b6a477c39b267123b61a183bc91d3198c22b901901e5238e1d8959291bb083c8ce442b879e14bc21548d3a5a255c2465c9cf135225b449796dd138923261d49434917f0f4443b48bd873618d43c348a18736543a44fc35b2d5922764329072913706249e68fac912b0b244404891872254fa440c6df07320bf243ec2c907563bb243cc2c3067e1c1468c48778a5a4ca2437c3cd07a21444249484f85920e7c197481b83860bfa3f2c4610a71102e20585388fa30d041da440b953a0f3422c840b09a9118e28a85190a36145c23147cd87564922349c6e528ed1016202819b14dd10162f383cd080a1a4c2f785eb0ab615b43e6850f0a1a1bbc1ed8b3b13962bfc1a691ae8f9b10142f3846b280910162928023079e00a42f38465089e10149a1819901e510162f384650a4a14fc28783cf089e035420285690ac619dc078819b07b626845a18a8d0a420e0496b47cb8a1e149c29f4693879a179c338c465085d179e0a68a968b9b1bdc3b445779326036c50d43fb9346036c511430b858639fa0e0c523095d05360e083ff0046006c05185770b9a08240e083cd07f6179c938841902de05c494691e9238608e411984852e0a37140a682df0e2e0c2c26588dc8bcf08241e68403081a49dc0b78171046647748db8daf1b8917361e68f3a8aef12fc261849b07f615dc58e857907b62c920a6c3cd15da053458245cb8a1e16be291853e8b5b096c4f045a9881e109420d926a8b47100c20691108af31b741e683d11bd115deb698b0509762bb2208c52f082107061e681c08aeb106488b453b8a36488a205c5eb085d1016292953087b710141ed83fb87f614ec2058403212d14ee1fd84032135102e1e783cd07a206f429e853b09f90fee1e683fb08b206f21edc3cd081615d42bb84050af2104c1ed841f047649aa2bcc3db079a49a420c823b250115de20283db079a1024201840d047649ca1edc3db079a179a2bac4050aea006c011887c8aeb102c20283cd0bce102c20283db88360f6a254c2c9072e550a205c54108162adc22c84050a1612a445684cb0a7214542d18ad489530f3425444f9834a069c416440b880a13142a04405881610042028ab688230f44aed4405880a10442a0446387a215e2208c4630a161044241c4830a7214542d1441188160f3445684110ae9102e23183fb0a8213e4294840b09722afa27cc46307f615042bb850b079a168c27c88ac8b470f4429c85170a322afcaed8ae28b3b0f342c0c5f1014210d2205c3cd0a2a118c28584e1081614e4456857589522ada205c46307f60f341e8857526322bb420586708af3262caed89a2890714e428a848315a915de23183fb0aee15e4270850b0eee0f342898ad5090612a4456448387a214e4260851b09062afa2bccad50af2045c581964d156e200448a92eb0d6e19c22bcc3cd07a2131c2498ab687f715e429e83fa8af30f3493a4577963a142c3bb855b0ada0f344ab857500d24c6445186f115da244c24b92c12cbd118e2318a968a8300b4011801b00525b2a27dc0a10be9118e23184fb10ca15022bac95700d228f22a0cac70336460453744fb879a13e63fc890d095259349758487156d118e2318459079a10c428a84f902de56ba27cc5190a2e145422c83cf162611343318b0708c2254a231c459079a10bc23185eb0999135627c84d5160d13e625c8af109ab1184ae344cd959e11844a4446388c62b542608abe895712e42638b0c891f2ba42608af688c7118c24783d1156e2b8c263852b2bb62b52247c3cd0952201422c83cf07a214a4b4f844f026a03540c3852907a2120e994898088c711641e6878f0906123c23184a98ff22434a5e964c891f11641e6842f079e15b41e8895108c22bc42f5939506125a7c244c15f262d120e241838f0a8d120e22c846392360f3c1e893951b0a0c22215c663089910463fc890d2c9a))) (q (ReplayFast.packedGroup 6 0x3e3c00290250436426a0b6c25b066e41a4002902500ba3e3c1b1837102da0c3486682fb0ec60b8470d840f21350c3600d816d21a201747c79069000a409410b80370eea1dcc2c5830d0ae216dc84d95b720890c360b690d100ba3e3c834825b066e001481281ab208a0c344708a4b05be106c7fa92e9210505b600d825b20d2001481287750ee60d8c1b885b502da01143ae80030ae2433417d82e114510cde834874507f205b43a890d084b7426c00d825b03561dd43b9836b216a16dc2b88231066d0dae12d8005204a01747c7877309de0dac3b8837109ea0f3c199821b0e8a24121e7c005204a01747c7825b065a38cc10d425b860a41a4002902500ba3e3c10b904521364f2412d881c866f41a4002902500ba3e3c10b836306e2162c2c69609219a101c1708ccc84b70cdc9d8416d8ee61dc473d405d82da017411d90b5081a426a02ec3db208a096c83483cf00ba01dc84d90110b6222c440e888509460ff21e7c25b20d20014812836306e20f3c05143db84b641a4002902506c60dc4117941b079f01247fa82f905be333a12dd069000a40941ba836306e20f3c827820b1fea0be482282df1b1e22dc7d790c104ee4a7a0b6d069000a40940b6904f04160f6c822416da0d20014812836306e205b4822822f283601247fa82f9298505b612d906903be05b485a823b0d3e0fec1ee90d082db05b483443d18aaa1ce212dd069000a0f44202904f216a096c86885a10815096e00d90a70eea1dcc0b690450356363c2e985bd0ae23ebc12d90c90b26167c33f8415210505b600290250af616943ac85cf118e23149b392e7237e4fb47fa816d2021102e00290250af61d642e788c726ce46fc0b88ff4880b006c1e89069000a40943ba877306c6139c3b7837109ea08ec1ed9045041626bc1fd90d10b6a15c42c596090b1a4334248890287f70dac1b886fb0662483a1edcd8f116e096a1e8d0a707a2104c84143d1a14e115420f90b4879f00148129069209e085c1058f8f208a0124a1f425ba1820014812837506c63ebc13b825b1abd0f361c0850525850f0e8c092d32d110a06230918a84db0e94b9e41fb86da0d7c17c41b58bf616d40da85f683e306cc13040d19d363c4c7118f032b363c3a047c6ab2885006e202808f00360672047c3db15b6023c0ba876f0a2207ea047c08f0332150428280d1117e10ac231840b116a1f0c63440d187a214cc99481990a821044231408f803629ba035c5270f3900b61d587a2803725240cb80d1054a10142a0801b082213542bc808f0ad2158c2ad856d047e01ac50d84610a0a0f6c510853927ca22ac45690df14224b343fc97331f5a00b2035c4050a8215e42668579080a150400d841100d6264c26a857703164b444558fe680d710142a084d508c201ac4d18505102501ae202854101b6062c96888ab08c23f9a00dc4050a82006c2bc80d11656118428284ab167e0a944098a1c805b27f452380238a32550200dc5ad00361bec3a28579080a150404785690ac6156c011856d005a17d41018197047e0d5428288cb04da135404783c3079a11842e38539254649dc946919d2476497c45785ab00d60fec0d18281068a1efc0f886fd0c8e4cfca09402d855e0342014c4611025006e068802d0046006c01483cf0b5a0abca2545ad854a03421e7c08f01a20a942d687450ad2158c2ad83cf0ada065c11f9567193e1ce2136c5630ad215b42ad823f0af215dc13645ad8e8a15e406885630ab60abc15285f50b5a26a450d85c7254d16b62b1855b01a20a9404785690ada065c11f91a1255a0a0491f45798566034620285410a0a25240cb84050a82034422c85ad095615e22d6c4050a82146406884590a7222b43fc868f13c115e64fc89a30a365672298c21d043243ea27dc5eb0ecd12ae04795668857146428b8b1286ab0e943cf40d18bce0f34217835508560f3421890bf243215a42ad863d003600a494d80d10b5a459a215c355004610acadd85ef217e486415691ab2472496410589b488570f342184355880a150404785690ac6156c1e7856d089a114429884cd055a08fa047c08f080a1502047c94908561464255808f0c8a0f3c3338a0b0f2e247c4908923107a202c3e19689130214c422780d509f60d5453744fb8c8a10ac28c808f0f2e246c3fc95a105662782215c42b011d12ae34b808e891f14643c8448388b2191440b442b88562b8a1a5c34b2add11162228483254e1d2c92f44838e8e1d549334445a4ca4abc3a792a4829b565caca408f8c8a15a42b1814d08b2023c2418677088a23c43b784050a8206740ba94f3260213fc5378381102e463c5894483880a023c0a684490a8210440ce83b1289e409c8cc8a5c88c712ac247408f91e2023c20285410a0a053422c84050a82120c55b88ad10de22a43fc81171f5228ba047c19708c605342228675074a1e84202846d08b2252420285410a0a104427d88ad0ff2023cad082af13c113ee29c84c70a36266a047c3a5080a150420884810ac6156c016802300360f341e88029289617d4ae1808302de05c4b4f8a5d27fe076c40f86c7235e023c4fe973512e9118e20285410a0a053422c86450ad2158c33b8445032e13ec4d189690a3614e445588ad0ff25684152846289f710142a0845911fd135628c851b1345118e1e789f928e225c20a6c463029a) (q (ReplayFast.packedGroup 6 0xbfc51a49b58ade159439c8b41167a27dc59e81ab035e06a41a48331136a29124fbc50b035a06a451489f72c3e1fe448690151f22228c05c8615143a2912514c50b0e96259a511c381035e06a45118b4114ce2cf451488ed105e219435b86bf0ff22914b26811706020e5c4fb943b12cd288e51795e310c64b345119521157528be5178b37161229843868c38945f0d0c5318a530e0230e2514ca6706862cf2511cb0921122982510c5272b0528761cb82769437146cb314a11835606bc0d493ff136b0d6c4da49e182ea27824ecc5650ade54644ec84b294175934500c1172df527f628c879686271db4120864d062527ee230919093f3030c0bd49e78a0645fa4f0c77107624c324ecc52b0e75273e80c89f6939719acaf149c5871a187c22d8274937b131c51849a9935228aa4dcc1af035226d617c812f216526c60d781a9135f595c17d49a98d7e2b424cdc99b166e29043608afa9337266c51886bd147d268e19e920893371afc3628af283db06ac0d492192296455489d913505be07b21d1c3a3133524e60d581a92b9224e24cdc3952619264e2b5855d035a06a4364863904ed263e19d83bc8ef31de4432425b8336096c56b8a2b14d6262e1c483bb10ca06a44c3c90d0ff20e244e090fc9303198c81a497b8a4a3fda4b4c50d0a7d24e687989aa84b728ac287819904b61a14292853f08d224e41be8bf3156524e62b5855d1f2e1ecc1cd863c8d0b066c535425b945606ac0d4825b0d0a0d6c7cb8983033625e419d834712ee25ac4b88989097625ec34cc0a12c951a160cd897906760d1c4bb896b035e06ac198832f02de06ac0d4823d131e1d74a9a425b9456096c0cd89690a4e1cb4ac987a30c8a1a144cd833b1272294cb24934313fd1a163e584590e5a066c40288090ff21efc4c587b326ea185434c868492d3066c12d8a2b12d254d436e8a6b0676261c0d581af149a2b7c1978975826a28624b4c981033606ac0d68993134614844ba89d714920e1c06189690fee4b449668a192bc25a2418780d527ba280a4bac37d0676275406189690ff221944ba49698032262c0bd811712d1268e547833b14cd268619e83471491264e00c89810336143c0d581af065e0cc409a816b02de25a44c782bf13261d743c286992809264e0d581a9221627344d289b70a425bbc837498f8a1e15ac2ae81ab035208f42f6875d0c7a1e124c0c19b035600640d7893b12ce0cec2908939065e04d40b5818912d2261a12dca2b005600641ad8f970266143ca02819b06b63e5c01589810a1e4ce42b5855d0032008423484650c7a261c4c787f910ca264c0b4817304b6266c19d8a53127259244ff499bab1229224c9c3a71e9e29e449d96491405263e4c5872d074e3eb4580894d2d12283a4c3c80525a21fe44318f4f130d26061ad8f970356066c4b889811317261c19d8fad14a1261e7d68a72930306ac4b8819b0ff221944ba833b14d525d66348a4892e3057c68446858b821a14735833b150925b636e92da92d3143c3d986dd092e1da424a8c492e592596834930c864314ac190495b8aca06ac2b781af065e0cd41d5873892af25cc06d89fa92a7030c4d249518c5625443d184e109da4ce41af861292a30d6c1b393391293139430942978a820a5a3e7c7310f9d250619d9416925f1baca5047158e2a2dd248fc1010fcf1f9c29c49058b46443a481c13f067e1c1497648fb8d261ea4b6348f1825e5bea470c76b0a0e216a465d6212ae1231e1c092c8918b5b3c22881350c8a54f245fc58b267922de1ed87a091631cc43958336910b4b94a90486f8a3655c240fc0c32aa2568240ec3832bf91f7e39086cf00a21f3a3ebc38128fa578a3e7c52b0f391e7e28786b188ca5012211c7f9121a593497e877c85330e643c441bb8a4e143c3d083db0f4501463378669066d00ce2da86b1066d006e11d85b30ad60a642ae81bb035a00840d78423003601441bc401b8b6615740dd823b0042108c2b58299246a15bc0d785d300660d8c3cf839300360af433a829b269e243c0b8816f09265b3c92b87430ec60e6c37b47a5812e25523cfc23b0f49108e21194788f2314bc8ca429985320af41d286768f17027c04d802e8eab1e2427084e90f424c34277474fa69e4e5207fc3990dbe03fa3a5d5d10d1d1d1e1cd8a7d1ea24ce4317833687b716e499c860907b51cb6391907681fb03f495c817e8da35934817901486e30dc43b78363000a0be437b44538a5e10f433484528d8f1cfc87a87388d2f165c3c6401b80365512339c01b2bb9196e00d954c8cb3006c9b2462d80364d22308c01b0e59179e00d87de8b9f006c3684161803605822d6c01b285d16ae00d95388b4b006cb90459f803619ca2bdc01b0c2115e600d931e8aef006c32c457180363f8a2b6c01b21c115a600d970081df006c07745638036584a1b9c01b06e5156e00d8fd48a83006ca6e44ef80363f5a26ac01b2b89133600d862c8957006ca1544638036196a215c01b27e5105600d93448823006cad2440b8036568a203c01b2a49101600d937287f7006c8c943f980361e2a1edc01b1fc10cde00d8570805f006c017406180c2041c3e78336879f14ac390879c876f1f5c365436b809a0faa19bc03727b10c36b7a8ce084b70a8c051421b9dea387498c8ede82db48b41db405d82da42d412d833700ba) (ReplayFast.packedGroup 6 0x21ac41f44ab874e12aa0a1c387028507be10981ee8b4b0e9c2d249a1a6d6326a339c5770ce5266e1be8a808b570eac2d5477b87361dea1b9c37506e5262629588b10f41260e2958977872a0e9445b497388ba1184678495b88ea5a7a45bc8b722e124e61d29592905311e424947e1835a06bc3b883a506f10c463b783108d930ebc1bc4683a5ca55ca175c33b05860baa02fc3810a3616741dd80f725a900fe282968a8043017c3b7803f0736008498695df055e24e2010c3bf0fc200fc1cd81ad03521a0c1d6802112b620a436482770c2a2b2c56f8a070a3223aa4adc03f073606b40d486350d9209da4a6c37d05011f8601f839b0ede1f841d282af261a24e639989b28fc300fc1cd89e10d0500fe00c8027019200fa39cc5192b3d0e8ead089f086b3142409083490fad07b67f9902305be419201fc76f0ad6157401f81ed072a0e8c1df930d09d255e431e869d055a0d647b0468380be06720f6c02113ba29ac015c5052589008602f8019004200ac01396ca807f00fc041805f2b7207b40818ac308ba028454941edab72017c3f087f91586277428296ea807f56e44d981710d0605bc3b7803f072a0efc399930c807f06ac01081af03520afc15b92570e72451c8a0820f22ae1a7ca4481ed22a600fc8a847399342289c1a08a248d0706bc0d493fa867306ac0d795f080bf017c342425b8a1e25ea02fc05f0d9254b412d82ab03320d64adc89372259096e4d9825b0a1e06ac00c80210352489c904820d221a1ac4051425b80be096c19c868312990ce602f81ab035e0ce41ad83310e720cba19cc68304b6143c3b793390d361a7419c85af261a256c1d5816f12711a0e1cc86828e73096c2b2856f02be5ab439c494d92e6298419d8a3e927306ac0d490f32b9224e44e389cd2b3626ea341c50f26721a74a02433989e21a7429f405f833225341cd86c9035a06a402f89b305460d6413b861503560e041dd897d140e24dc565886310ca21a4465918325a21fe43df84d70a3e1a0c0c2817d273a462202fc94d073606b40d486c904ee18541d981990ede06bc104805f057a0de41d78338929b0ecc15d819926860ce656f825b07020eec43192cd129a1bec56892cd035606b4a908983067209cc1d38a4c867306ac0d7898912ee057c1d3833893071c0c4a6d2f912f9249e5268adf12fa5bd455d425b8a9a096a1d1c1750ede0e8a417ca0312762a144bc96dd151d20a62308aca8ff70bc459046f183560e4c1df904520864c3217cc1af03520e5c17c413385e204cc3788a3b137a28fa378c13305e21bc44d48b208de3266c37884c706920e044178afa826715742b786f7070206ac4d5813315f629047d687f910ca12e458783b9067625c4531413382660794518427b82b212ca0f2c3810a920eea099c02b003204cc98c81ab035e07944db827b13820cec4028a5112e240745728983097e4accb0c8a9884f74c640f289b7070220a41da9319124e1dac1c081ab033e06bc43188650ff2243495a901525e63e4408e81190d861aec16e827b203a253452895a1017627943f98603054607a450741e5868e20a40f295d1256907961a39319124e1dac1c081ab033e06bc0d4811d023226c490382dd077a218c43287f9121a40547c8827b203a253452895a101761fcc30181e484f74b44493819f1306146c50d818b0fe601b413d80a704b21fea4d8c34705ca49749794829835606a48fc8cc5244907960f081e5105126ae1788b21147626a698c8aea932f1adc500474baaee14fa378cb37147e4c6457942f192de1d2c17886f115ad25ce1a4834314491bc6285855d0ade1bc41c083bb22fe21944cd87f9141525be12d874b835224a456b43f5ab725c0c0bf42f187ea2b5c178874b0aca15bc9c995872d5924de503897d01b625123a5c96f0e96142ca9b89dc8e9725bc49b850b13e21d2c4ac496f926e142c1c081ad035220bc098804f0172185413b8397135124de49b8b09165225bc4f989b1147e270419d880514c206644ad8997026a522a4b7d43112b924de1a1834d069226ac49b825712af0ecc15d4937935606ac49b89e913a627548c0957d0332218c09a896f25a2522a49bc381136228d449b819912ae5a944b949ab93ea27dc15189ab13630e5c4d849f7835627a44e989d5134a55f4b55813512de147cb308c6893eb142c4dc92c512b126e62859536936b06bc0d4940687eb0bc456b83f50766096c4d88397133b4d0c15d43f585e228840108027033203cc4c042f185e20fd412d81a9125318a435b8d688c53142c8bf43f58352096cb638381035606bc5878b4115f614742848199133a0fd4314892906b60e5c19789f5026a062440287f90d1e2582494c25b070206bc0d482f9022e05f4442d6350fed18a65a08b0f2dea298a1fac51d035606bc0d486fb0e1a298c19a8331026a0d6c0c482f9100a045c31442f18aca15bc39c8a23136a2214584851d05e2147459b850b12520e040cf8199132e0ee4b31804f105e1f5c0988863026a04f42be92d1259a28440c592f92ade28fc053870b0e0e17fc1fa42f1966e06ac0d78335066204d41ad83a91372265c51f82f1031122164da856f0aca1ce40d581af110a0d2419a8331026a0d6c1d489b912e628d4a9092cf143122164da89f7110a2c3a4fbc9b5070206a42858885105e1f5c35b86bf022e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x165c3a094e68c070e0c28183b90ea21d5ca81966a8bcf146428d8c948b9f14e428c851b195e131c64a45ad84b24b0a2d5c4a50942474a2d2c05513d5167e12582a08b230d94987457b8a0a0e0cb2d457988b2596a2bbc4612b3d15c68e984a123a915be2c8860b0299000e00188b68adb000c4bb456b8006260a2b4c003131115960018772852f000c14b456380061e2a028c00300a1157600188b087b7000c1ed455b80061d1a2a0c0030fbd06ee00181ba89df000c33944cd80061962255c0030c59118e00186108897000c2f3442b8006173a0b0c00302c1107600185ac882b000c2d5441180061692205c0030b3d101e001857a87f7000c2bc43f9800615da1fac0030ae10f56001856c8783000c2b440ef800603ba1d1c0030ac50cde001855a862f000c2a042f9800613ba178c003099908fe00184aa841f000c23141e9800610aa0dec003082906be0018410835b000c20541ab8006101a0d4c00307f5067e00183f8829b000c19b402f800600ba020c48700822422099c37d2cb503961b484f10f450336aca814d2532107489040c18a162072013c7d9244e4824106910c80435084b99401b841648ea00cd25f244e083c90440038006006c1568a6b037a000c00d894500420a9c1c1866701ca0eec43181ab003206b401380cd12fa2b7c13983a7149a4b34968866701ca0e0c3b5867904f215740d58019033e578450c92f92ade0c5406c80d7062e04dc2d387090fe6181c32a88df0f92249449389f30f5623dc559923101820f548a440e5835606b41d694028043008456b401b8042006c56b40c98a36567a00dc0e5000606ac0d681af037a04cc0f4801b1276259c49583bf054a09cc499890b00f5006e09980e50a6a067407281af037a07a411f84610042140c001856b0aba06ac00c81a9004e0a9400d863b0192254c3ec8083071e0fd20f4c13301ca06f40d78003035606b44ac8a85166626441df82a504e61fdc1d14133835e25540998197150904ce07281bd035e118411f819700060eb40ba80e5037a06bc28181ab151e26b428c8539115a0bc498681e902664112178c2bf03520e5c4c38a2a847f000c15182a913ae2a3c28c8a06837b4d0c00141af8352262c4948a2a81cb1e9401080e48267082c8344003847e0be4001401ba0ca2592001c003035e08fc010801b1492299c53189ff14be4604178886314b64b34011401b804208fc00181330f4a006c0de8961143e2d0459683398c9a118447f41bd8a060e0c500917f07761adc43192cd15be1464b3595592cb61e5c37d867d0ec62ca200dc23f00062a3c00d8a851276280c28180288267008411f800305e2066441740038042000c072c2f10d09006e0d787fb00422a2450f8a63055e1bc40f089c8800708fc3d2801b0ff60ce44f08021072e08fc15e81af01a6409c2998a6b0266000c390815913b1000e2b281ab0ade06a439f86990aca15bc39f8003154e24fc55689fb1541000eaef8771035606a44e98003047a03942258449091a06f219cc19d003708fc3fd8021035606a41df83c1055e1f843d289e109e21e8c19c8ed51796006c7c04339925a272419c89a6835f180c0d743399386189c4b541af835e0ce2301c23f05f31fec01088dc835f066430187fb004206ac0d7893707560cbc19882f10e6a066c0b5893b1512280c543897914f20be4b249303144d24de11f87fb00420bc441788dd8782264a301c23f00421cb40cd819912de20ba11fc60320321fec15882b3126e26b4501893b0c0615ac2b2855d0ade06a411f897901b625740f08a490756067429287a322fa1a5446e495d8356460a49bc6030ff60acc01082f12bd5180e56f87fb0c060acc535460380422b5c01082f12302219448687f910c64b341c187fb0eda19e412b964d25d63e4408b86b70afa26d451586bb05ba1fcc301862311a2067c56189252cd627342d392e088d71434235853e8ff71fec2b7855d0ad6159411f895d077e0f0449b8fcf1fa24c324aec7fb004215bc2ae856b0aca08fc00c8027033a032417889791276275c50180db018644b23fdc7fb032e29aa4aac19712751fee01083b325ee0adc15d87fb12aa257480c896692bb00843fd850525ee0ecc15b82bb12aa4b144e749558776218c96685190f2e191456b83bb10c64b34b358865121a140c979881d2cb61d2430a84590d4217b42f7895d08ba2aaa3fdc02105e21fec4aa963113d927de96692d10a4227dc0c44965877e0f044b24a0788c21a8a4d2d5032a41254e4d289530c3e45b2500c503103927dea9d92f88323148c0c84021804225124fac3ad062127ce15689e92cf527c68628055092d065623a8529032927a6286897a93cb591c63c48cfaa5255ec3ce432986520c8c1bc458380ce029ca1c4229885a233a012c229042e0092170c583006e4ec4170821729b523ce46a88f29213041c48449dd8e3a0b4419949d5808a32924e9c76300061da24e6c5192811271e06a81352d9d26f609087d6936714ac4d949bb8dca59bc47d47738df21c8c32b865d0b9e1d8a0f7c06d03dd0dc63b98370936f05d4b6843d78b7a0f5a2d1c40f0b4526ce0af95009363001482745af8a1a16ba4d5c50d0d6100ce0d7803292db14444b649a9873e472a086c399021920562c5881486e70d9c1b941e9800a40920c0c38b0301068e0d181e8907f) (q (ReplayFast.packedGroup 6 0x112e4aa85050a360f241e584df101a0384006844b07020e1c1c787df1516290c09a889114ca524458884750a5612ba225c9550a0a146c32c88ad0a721e2c4a3427f87920f2c4aa85050a361d1a007c52b08ea14443b7878526721b9c1ad83610ad2183c3d1400d801a255428d850507960f2400784df0cb22034456853908b21f7c4e3818a8323165c1f4400f878e4262006c00d12aa249455a400d801e0034569400f8306003a070c00b15c1003e9f281910339003655e84c112a9002e4aa8505001e003400583cb07921db428c95a70f22246c40288ad0a72262c225882f11ba153cab785512bc2286497c81350df623fc585955914aa05241cf810d06661fc451b82c10fb60e1c42f878b04fe038247fc3cb07922554ad3891b0a9e4be437d8805143204d4ab785190a0a22b429c95e101aa1914496454f8a9e262a46ec98b0a9e112c4aa85190a0a0f2c1e495a7115a14e422c876d10ba244c402891b2ade578450c92f90c8a035409a86fb04ca15444938b0b0e931d24975482f8896262c4aa85190a0a0f2c1e495a7115a14e422c8805123623740cb88ff0a8b55bcaf08a1925f219144c8444b8a8a112c1e583c912aa569c48d85190df61e52225c44b0f2220043b186df132d15161e483cb12aa141428c876d10ba244c2a28f910896569c456853908b2246c57e84b912562c422a2c44b12aa146428283cb0792569c45685390eda2174489891b0a8a1adc975899915fa13143ca8797155e1bec33e84fb105d266630a844b0f22200480d8997945a3eb455a45458c2a262cb7e844b12aa14141e583c90eda146442e89130f2220044cb882f2cde274c54d8545155d265e4aa85190a0a0f2c1e495a7115a14e448d89638cfa1e5a417c3c90796255428285190eda2174489879110022bbc5978545871e1512225c9550a32112c4c593e5105e265c4b1899e932f065c4c5496392aa141428c83cb0792569c45685390eda1e2c4b1444b93164f944aa850507960f2428c95a712360dec1c3838f0f2a290c37d90210dca5b0c532844b28922c424c9c5d5035d264606a81350df609924c5ca6d12aa0f2c1e495a71313219463449858cd215a24c1d71915dd25f628881a90f091e464aa850507960f243b6851909bd13ae1d2852f0f220fd44ea87a085b31c8cab184eb05a24e4437c865d0cae06bc16c814c85a30b44ae54979ac7e406c36f81af12ef1c943b1479d8ede5ccc80d83990dbe138c27086310c561d5417c83650d6a1e7432e81ae92df1c9438d814c92d711d48ac496787f20fea3a0c3cb07921d024b2c6df0ec525861c09664867f0d7caf942ed85860cfc17649518cae25424aec6370f1925660ac832092ab064456249538e921df24a2c2c3067e285249fc51d2e850b5e04e82d7013200ba49dc4a524dd1d7e36e87b32daa1d7a49bc7210965215eb79885710c524ce4748538925b1164132c265278124ae3cb87950c8a1bec9f548ff91fe2612493cb1109822ce2492c4b9157923fe263899891bb237458584c715cd237626084b915e915461e583c929fe15421e7c65d079d22de1d8919890af27dc0f982be8adb14bc2b6431f83c20c7a417c76d07960f24285885b10ba246c48995130f2906460cd819114d91d06b26850b28b5153e0cb897e83231d040c88a948a9724343fc964d132e4baa0c8c191105d145629193aa8323149428a8acd08d206444b48ab4832313240c8854b0a9d154648487de8a9f1d0454a8abd12f6143425d8ab48a9706442a7854b04b62b622a7c19115a65644570454b8322066424d86790a160e0c3b583cb0a96153c1e4894712fe0f0c29088c710b655bc42b855083230664566819112fd1dce293866308d2488429f462d87d24dac2cb87848a2b060c0c8444b8eda0f2c1e4851d29fe42221e2c36906c206ea0c8c8b707960f2456c8191089614541e28ae10eda1dca1e2c44b03221d041e283cb079218b4840877390ba21ac63445158e820f141e3852115c218b4938444b83220e0428788dd0a2a136c290851f15c22af423a91971152112c3b995ad149e251c516833b0a864b1409a89df275618bc2ae48dd87960f241dd8863111223fc3b688dd15c2185422541918702135c2848ab50776218c96892cd031204d447f88dd0c2a112c57081911213129497c48ff8e822a5422f894691bb1d0454a83bb10d21efc34585c515a61b744e948c5875e06ea45bc97f0a160e0c3b583cb079246048bf886310ca1adc44487f90a3e05f455e81172df6121c55a48b1a6120d2492e482f833225fa3fdc3431d291f86271969e8e831e7c3a047df87960f2426f880d03111f6646280d50316543440586fb12425abc23293ea83232b8455e81910f291de61c183b88ee74d0c504474195b21dcc26b87410ef226ac55a4779870645fc1dd84870ef11f2635e917e8aa315442a5891b100a219497c818927de0ee23d5d2d10f4b218c634478b87960f2426f880d1002062c07b817e8ee71d041c1876b07960f242858747a95a137a3a0c19b14d91cfe06a88c48e6b0eac0dd47098a5a5462378c39126b104161cc86df02091a66164964503d252da0b6c76d04820dfc0b64685a4be448c108923a8ce74b8c788465987920f2c42d463b871e09d2193c3271c763cac3628f528c5b143c9b5861105b20fa2308c50f26d64ce43c2835b0732) (ReplayFast.packedGroup 6 0x3c2a4dbc2c9136e513c0ab83a92c2a4072004c0091e0523ce419837d04824c2c650400997b200244e38eb310be14141c088f2938f00245ec8e9908c21414b458f0a933f3c2c63f96dd1b9500265ec885f1e0a3a640048bd90f5b14149628d6c80133a645ec813b139200222cec1c32d7d0026004859d18fd00261cd85051e0e2ae41c094610776219443488670ff21efc3de8fb5017602fc26584c7133e3b2477b89c70a2238841a4811913ae002453f80d5289e3f2c4e78e66801300243d649d78b8e547c993875a939f04d44cd49c9827614bc40683b10339271e288812f2a3a038c3758637092e12541f184770746014471649c382921c669cd8010880f1c6420349b58542094c31e49af8c6e18bc0a649a788c214143e3499f8df61d34a6794e48cd719ac47648ff8b7a1d0a463c8c725f1235666d8d0f0e06344244bc57d13592246080868b2a3e00242e287ac8fe30e1c0bf47e98a360e04465413b9e120226044819b027516862cb93a087bb1d8c4e983dd0ed104ee044813b26863a641c18bd90a16066440e917f07763c2c63f8ab90afa218c4328521118e4b443fc92f90f2e062c0c490152c9a1a942d385ff01b2035c05f89a6827702245ec813b1d321dcc2d0478f9f4210e2267cfa102e504ee09d84cf01122f642d0cf0b1b960f0c0cc8c7e899f04ec0448bd91d6e3acc6dd96dd0332319a09dc0891d322f64267819911aa0e0c1dd886310ca3c1c6e58ab9133e31fc96887f9121a142c458839701b606147da817d202e1df408380bb017e3bdc35b81232d861fa4733813b0f4d133e1c1872d0776219448687f910c64b445ec81990e8a14d446a8e6718fe372c55c90152c9a4bac7c880db030a02ec05f8117020e1adc30a813b0fe21e9c71088972632133a044c5a1076602222d0cf03033a3a642d08bd9112223fc74c8bd90706140c3c748ff9d3216845ec88ff11230a9c44848ff97b223fc46ac9591e0a235480248ffabf21682388c15713de1c8cac645a19e0602242d0819d17b2224412b90190a060e0c47f8710935b160c9f145a181122f642d0889187060eec44888648b43067404485a112aa267e71088b11e0d1686044895501122f6428183830b421e3e42f8711acb63c2a2d0cbd90f1e1d141c1885f1b964604431886510d2279c500946115723c1471088490ff227043df857d0c2e047416e81190d76405405d85a106365b6c733431b83460c6a2d0c7110c96168434449558706460443289e71402518435b8615022e1fc2044c9551d320ab45ec899f1e7a0a94044488f9082223a4d3c10713471ed4447499f97b20a9442f81970a064d0c64e8539115a22463fc889093330ebcb564997ae4e59ba4c8c45d2b3d1a661cb81750592055c1d4944f2d1e133434c435583c20a24b2886450df60d524bfd183231225fc108842d21c5262e9e695a0843b087458b497fa312460c109919c92ab25544bf8e988e9321bc06d950d100a24343a449839e163c1c3818e6692ff2f640cb82b31e06372c63f886f279a22424acc0c31ad91f1e28d87c710dd25567828bd91d32065c7818dcb0c4e31fa4a7c4611e05235630f8d6c911717b43b0480f8d9623d4446458391aa222a23fc7a7101d0fbe23f83ee8017002c2c146d180161b423d6c00b0f59251e0058d908347002c0d147af80161eba008c00b00211ee600587b88f4f002c3d3488b8016222a447c00b111d23de00588f68aa7002c2a9488d80162232496c00b25c11ed600587b48e23002c3884927849a058223cc47907c6125a492c3ab2d5911e624b849507c211dc23c83f90746114247fc00b0a06372c7858ab9230214648bf8a0110c615f496687970f2a194432781d90d4a4b2a479d65b1e8d237645688b5138245da45cc2c32a292246a1d8d6c8d8f56fc363485f88c23c12423d3e311e61b2a1e6c00b071a140c29c8817115622b4966890d25f25bb43bf86a50b4e15f430c88b880bf017c1e6482f8366268a3a3c4690e8d136e1cd81ba87eb14bc1fa42e989b61fcc42382e8901b3d441fa447f802e11fa3f8c7f9202a02e4aa582bc87eb1e8438c83f48fbf0e5c0e182c9135d1f6e96495408f2314148c5478ba026156a3a3d3930cc61c6480982f109de1784350474180ce037606e85518ff2154232cc86312160ee43ab92f28c1f11643e5455180160e3c285964d02fe041c01d94aa88971fcc16091ce862b1db496892cd062a1fca1e5c39107930b24849800c83ab0754a7b89f0878f0b2458d427f86b6473a006c80512364be450c86fb026a5042005c00d12aa002c2608abc801b003407089550016131c55a400b80162b4a070c47510ed002e0058ae1001a238c4aa8abd09722ad41e38ad904fe00340708f972db622a41bd8a4f14da4df451643c7878e1dac00689550a0a0f2c1e48abd0a2e22243a084bf1156242c08b8a950a724bac35b849707c20cdc5668461128d0f1e4ac800c84ff218c4aa850507960f1c1e4827f0a2e4264444427f801a238c55e40e1832e00364bf80e112aa146c28283cb0792112c006876b071e137c42e86591002244c45692eb0a72241c13f8a7513062554230894e8a9f1634028444b88961dac006c00d15b1112e00683c907962554282851b10ba244c2a7844b0d6e4bac56c454f92aa146c28283c90796137c400800d022e1d047d4812f1485))) (q (ReplayFast.packedGroup 6 0x5cda13dc39b09c611ec3c48637267101be12589f480ab14d40ce80e10a6a067403780551142138c43b406f8a6a067428285b100aa4064037827b038a246c45685190a7201c622c892a80df16c403783fd1d2d01be02a807108ce40642d8806f0a6e0fdc1fec4c71e364c6471343f79e02387c77f886d125501be1ff818309364a1c0ac887723da12cc116847b00de0c1498b40718b623a3c02a90190b6201c210dc9f307ee0ff2038c5052c1e01c4b45821a8b7f18d43d945b18b62065402a8475088e23e438d89d509dd16c629a819d00aa16c4153852911423d4445e84e30d9e13bc1fc87250baa16fc25b807f0562059c0ff45b180aa1bd42d88e9702b219ec2628e8c8deb01540ac867b142916c602a85b102b219ec0ac89ed0a3214141fb83fd0a7222ac966966b0df623e43b3847b0bc213ba2d8d5911e0205642d8867b88ce5a7cb6795cd08fa027c1d145b1898a086a25ad2c90f2907160e28bec87fb14d48c0867287ef1464282853510d6218429c867308ba0e3c2a48ec6869f4a6433d929a85c351fc4d7405580aa0a7e29a80e1033909ee3fc890d141e282c5f58fad174d071e98c8c00838b2ea498c8c04828f23a40a384c517da2f9c4098b8a828f2e1c5ea8813179d01c622e8e8f0996131471881331e71015629a807100aa06740af969f08fa11ec9fb849b030653cc1d483d5057a027c18283ff041207140b98057086a17a437a81c704f601be0a3806f096909ee8fb90f1239a0b848eb41c7869e494a02ac0710a6a01540e3819d00c35a7c23d84b307fe060c13d972b262e1cec71685b513f6039c04f806084f75a7c23d84f301a622dc1d88ebf13f6027c2a740558a6a0674a7981c700e214d44f6969f09c6156c02a84b30e4214a46f5827a80ab060cb4f84b307fe126c1168e2d1fd627ec0738031013e018440a8001084e05cc02a8027053e0d3ca26923d240253ac915434fa526485ca75927080c343b4018852909361d34a68805721e60a7c03083f71106221c9cd87d3028a024c08390ea80c3470c90b806122350a7e8f491d1249a43c213dd3890dee573c15e41c78a6a58720a5c39b0db62572038c505093614d4474846d145a0674747818329e605648f682bd041201c41829197028e49643fa88551202052ca338a2e82971d443898133069d01c629a846d11d20674a798a2d1d1e0af40ac807102961bec515966c829714d413d819c80e3082412b849b01a6409c45b829f0cd248e42ae92870b6201c42b981c707fa48644fd887f0062052a185c33b061528b629a819d02b224dc474850504f61bec5168a2fa0563b4a515c505145628b6262902b1e0128ae8158e1d02423b7a514c37d2315289e21b84310b1a48c2364c77104961b22505ca0b25225a622a7c3090862153c21b4a258a363f6a3a6c22d095e11b423e874c8c1f119c3074a2388c23c522f7c5ef014210da362ca231c1e3b0c3628eaa94474e3c70886bd1c11287e2308e9c943b195c3094a1b898e2eba50acbd7142313145e34a0f977e2f1490a8b9894172e9490a8be894132d442638b5494070db4a06421d843a1a124ffc0052dc5276633b800713b127ee1d189f788fa5a7a4f9c45d1da5063629a846d11d206324f7c5db0bca05324f6c7250965278623d84b093bf1c6c4d7418da24206348cd4483ad3e38b4241934e93b3093c13b49d79e02273e2638f1c939338b4b4f49c7924208924cfc15f29451eb60ae87ac9307118471246378c6e1bd24a7c2cf0621251e79a84c51de1224663284c718d5217e2808c7c84db54a4abd826c8fd31b1435e8c508f5b054c017474d8ac610d2307c0b502ba08b2112c4671255000e00182b30011000e0048bd90ebe000c15285350449000e9a180090ebe14d41d2860f17b204ec0db85050e9a1444001474d9922146c29c88ab25a221bc6f284c71bad183e00482a517b214143078535036e1d323afc1970011183e09d8f510c1e00220a4c1070292047438c4225844a06dc282874d9e0a3c2c4098dca8c1f0e941fa45c788c2117477142259e863cf46f096dd192d06de4a7885f1e79000e1ca852f0005002609d800904b606dc782422187363e5a0dbc0090c1e4d0c74c8bd90e9a3c1c1c08f0b077621a441188650ff2218c96692d11572066463f95e114324be4ab780d501b2035c09a86fb13061bf437f86450c8e528c8238c611c4233e40ef83490b8e089411080f5036e05ec4a385528e9b2f6409d80091d32183c287854d26861ac41c08f0b1c423b240cc845f077631fc431886510d2148496687f90f7e1e547d686fb0ebe3bda307cf0517b23a6409d80090a1e2ae46e583810e9a3c1c15d83bb0736218c432886926724b443fc87e30f7e18540cc8c7f133e036c4658735030a135c73381371f6a02ec05f860f11211d365ec80090332267c09d80090a1e1e2c15d400980123c0a2bcd6292d1111e67a882f880133a645ec87ad00123a644e3813b17b20a9c28285791e0e1fa428c968b08b2117476483812cda0eec08b886310ca21a426392cd0ff2208c77b966b0f2e05fc28884790df61d443a6864501f61b5437384ef0bae16fc15881df044a33e24e3ce9900122f644e48505138e4d0c9628d8a938f2f644e387e893932f644e382a70fd331fc3f48dca8af318d47a888bd07021b3c1fc84ef0baa15e435049c7a032) (q (ReplayFast.packedGroup 6 0x4e24a6c46cd8a5212cc25789c9064a16f427b96fe879f0f3c4974405880a286440b8ca70c9a30f235ec5051b921f1c63e46af8a0a23e460746858b6a12ca142c52b050917f621b84310b1a48d22d2c4611e2e288c35e8efa890b15642fe444f8eb2113a23ec197142d113e66487c7182d101665787c71be9100623d873a816f093405b4379a7464ba43c64049809a0124249432980ee5462111c529089e10fca74421d88fa10141bc41538a561e64461401b80aa0a9400d410b82a61da2047c78713be1d8a00dc08f00aa0acc1c985350a52042c2368deb0e9a006a0a9c42f043a10da085c08f00aa14a415982af07260efc989810b02a603ac2ed84e90ab5054e3ee8400821714a47a8876f12921d9c3b483db12de1b7c274824f065203ac00b801f02a6042c36642118ece21fc3b440f58d5e0bbc37b408f811e11d402a82af0566006c4e793950fba51a4022896f087a093c39496cd032a170449c83930002240407a842d084e009c248849709d2084207ac05512722684282852907260c2422780d52a924de44ec80f50362247c24284610906088c0f08e6a890b208441292d10f820404230848310de320a108c3bf13fe1692105c68504221f9c10590e7090a43fa3f3d0f7090a4392108c217042246948fd46858d0a1f9c1069107090a43a23f3c7e723511a1634291a68fbb1c9402285f688031d8c9ca858b09e617dc1eec5b3061103d6108923901f6453a047c055055e273c00d83dd0bb6023c2f285291bd605342e082b312720e4c480840101e9023eb6696330e520e7ca08808e8803015449c82b3055e273c48089a100360f742f285291bd6176c0a6843d0a0a020c21692b1089e191406a891f08c24c4c77d87dd1e2e133c49540f5934210f41278505004e001c13894d108b257cc4ae85390c8a112445688af12fe1fe43df8689136e03d488984011e2d0f7600d805505660abc29a83dd0b161d742fb93950b6613cc23683088fcf121490f4685890a480a10ec04d2d69006e02a82af0ece1ca4b668769139e0acc49c801b13aa1b944808215263a006200dc055055e1d9c39496cd12720acc4e789dd1202006413882670e4a4ea43b48599029a57cc10a94d129921f9a00cc0190036084c10c9200842b1a1410e910d042a489a4eec055055e1d9c39496cd139e0acc49c853508da23a492c92391202084c94c40eb9bd603ac3a6c5db0ab626bc27187870eba4e52075cf510ece1da4394872512de1b7cb47874d01d65a7a003c3090862001c91894d100a609da00dc01b243525267a8876727521c944b789af0ab6093c4a449cf832e01523eeccab1d1237cc43781e10fb926de34490151e2d1f9e04f809b010614144d087e72d3e5b3c23e84590ac6101429c88af0fc6545cab547e78a52054c3d68405087e55ac22780b908b21f9c08149a18a32146c6444901853e24024aec505079e37222a3c547100925562828a2510ed24be29d8c349203141443b88f98f8e3302085c1770215221e157805491074e0425945cda752173243fc59912dd19dead4867690ef306c60488131829215666387c71829023e39487630ece162c37b8561011e58cc4ee48158d5a46b21bcc4f529760de23e7c5031ba51d3623d94bb2d1e0532241c4611b9d0ca64b78def2d1d058e0b1840506510f3e2f3853911564b444378c951026323a14fc46119f9064e2308d06831f0f3c4a8814c80c319bc3e74055853e14d40ce806120320154241818f03251bd6760867b898e3aa2030c535033a120c0c7805500c23a3a241c74d0905133e1c786f48907133c2418054899f14d40ce818f099e19ea3fac56329ad133e0ac82bd0b02028426795ce8cf719ec746474d8a6a59ea389ceaf098e3b1237ac547123519ee2628e968327064c74746378a2224ba319c42f009a10da2d8c52b2b05120eb3a963f09061c9427744838ec61d9c37185d509dd0ff637180450ed1063e14f848307fa14d40ce80550b62063a29bc3e90b2e2682241c3fd0a6a067402a8061031f0ff40c7925a87fb015429a819d07fa0564b1f89ed2cea13ba1fec535033a53cc29a805507fa06740ac949f031e1414319846d0a6e120c5f14633831e14d402a83fd033a0564a4f8505028e5b3c29bc0e70ac614da1fec8e30339063e29a819d01c214d40c7819c8437320c61980291911063e63483fd0436063c02a886310ca4b343fc92b5022e18cc31b867b08b21bd428c892a8deb01540c989f28cf70e04282965b139d18de77e8e651e0118ce1cb82c90752059c08a96df07a90ff680c818e8437063c471805507024614af283810a0a0ff446d95e50a0a0e5c3fc890d1f6a4ad405c81170c6e116410d85eb2b9a10bca68804d24621b8cb5186328c6f14e428c84870cf50ff678085190a723bfc22c83fc831f53cc31b818f0a6a015403083810a0a23a4b2d8f1d09963b4a0c7c381077618dc43287f9256a045c43487e30a6a22dc06a8055031e1bd403088e88deb5af4080463787020eec02a88650ff24ad408b86370dbe527c0ac964f11020d941ea463791c618da33dd2f31e3d18de43192cd00aa056431b8b152cd518de4aa8f1e8b6340640c9c46729e6056415888772d9e08b42598b2708f6064cb08931680c30e5c0ac887700c213d41649057136e02444fd4537831e13340b943fd92564b1c8c043f78c8a) (ReplayFast.packedGroup 6 0x1c0c335468784960e9c4a746858b52241233bc1070da1197e3908135096501ae390806a8cbb04d428a4659975a1184735463f89062e2214bc5550cba0a5a301cbdf1dfa41bc6b945c188c22d3a2ddc5190fee1fe440092cd115a2454ab78d170a71166e6ba868f17c1112637c87cd089221f2188c3990dbe406c16486310c5626340f4888a851f0e5c0ba83a9059254fc14782fb2d1e5a3417981e90b3509461cb87710dbe406c7a8862f0ea90936128847c82c30b241d48175062209341cb968f02c116e635b92f28b5b0db41af82fc8b37249c9e945998b32379a0b0c6df2d1a0a3c0f48161296d16666eb93e51bc90cce75a87011ca90cc63b38333066217b42ea96328ad348cc1c19685062a16b47c845498706180c32c8865259a24344a9966a8a831504acf454597ba1a3c6b84543818a002a2a0c45909ab1fe410344b78a2256b4007448f88de22220cac195085512262c985972df911f61d3935888db1ffc347432b8eda0caa227c85f27ca4c52224c5bb2c6510fe367814c880b138cabc4401a59a4b44294947114324be427990a886f3015c1bc427b88ea09ea1e7ca2317bd0e7e3ee85fa85e70bcc4ff4393872e280a192c52f101900de1cf86f0804b00dc0124003800e000a168c71d05a10c063ae88be858b0cec2a1429f86fe20fa138c38f0a9109be1c5881e84db0354a3d90ac84cf0e6c31a878c8453197c39293ea80fb114403e85b90e9d08760038b74840f246c402854483b714a496892cd0316062406a813508a24d3c3229677096d074623a852908ce17ac9ca8deb085e0f844b783f92561051e36d854081eb0c0430a942281d706b43c3405597ba2f8c3268b88800f0154152800680eb05ac4ad401babb25a7a003c0550566006c02a819700ea001c5f19599169d01d602a89390036001c44383a516be256c0b78074800f221c003826d00aa0e4cb66839f02be5b343668b270965001e0e880070036221c02a8505053e496c1628215003205bc04f969f096608a49c49681109e076a003c05500360744282888707262d7c0038733028e0efc0754007843a006c443805503a2065c5af850507260efc003816f096627b4b4f86fb09ee08a407a8645085a01f406a8be32a1a09ba003c5291bd6006c4438055032e2d7c2828393042a009c2e085e513de09c4133843d0c2619141038459000d09be2478b51099e2d5a103d6b3040e14e445588af28e21efc3448bfe843b006c13781d180aa0e9429587a303a2465c49c888700360e4c92d829f00ea026c0b78171013e1edcb4f821d039e226400c4323a6265b32162c529110e18fc114969f095a057cb73422980aa065c00d84f31c5a0c2406a845904510a7e5b284c716c109be282814684db14ac8cb88ce81d714a40754211809a48c207ac769003208442cc80f52d1d09a622d881284532894103421b8eea5cfa103cb53168e204c5ac416597fa2d5cab98c0480fb51e403e41639f5a2d22059c07902de220a03ec52908a2243c9a786768037006c152805480eb465c13682150166009a02dc4010965006e0b280d500fa020c294805b00ea01540cb80b508b204043f188af2ace006c0b7895b0a0a173a03ec0550566006c157807d02ca4f7c0cb80d500b6559c2948207004e163c2fa85b50d0a544409a80b50a0a11641a8821a80fb01540cb816501aa016cab382b3055e0e4c1039549042a26c4aba807d2bee0b140b184b284471a142fa4207853e25520b2c05500b6559c29482b3055e006c64f84f302ca17ec2288459085a5a7c25682070b6a17d42ac858f0e76415c01386ae82cb016c64f84f302ca05bcb4f416580aa065c159805b0a6a327c21f84f32ace006c0b2845908da5a7c21a81350f5a0f8c1e7416580b6114208ac5312245016e02d8449003601541c982af032e55240b2847d00ea4b649c2811528da51bc8044115856614a4217811527124eec918847512b61224256411585660abc0e8859b0229059602a82b300360abc02d84490bfa17ec474819722f205920e8c3a51309063606c80d70f69059691c929924b2084c282844e80b701540cb82b3055e191400d818d271251b402d826f0de646d402a82b3055e00640b2405b83a2006c02a82af056606340cb805b0c8a0e4c0b28005271251b49dd83bf0446174c1348d64844708540b7804b03b6584498b84b282cb0a7c28296e910ee14e43e388ab02ca332a0e8c01b00aa0abc159818d271251b49dd819700b619141c982770c2a135402a82b3055e006414f85052dd221543438538831b14a402a805b05660abc1d291970f4209b4334855d03a209bc3798115031a009c1148222822b465c08a41d180aa0e9415982af00360e4c0e880b30b1209da0e8d56b064607440e785990b361eb400d80550566065c8cb82af04da063410a8171092e0c941f2c4592d9d0c9628286bd235e310c28d87c70a7222b43fc8fad1b410c8e02a82b3232e0abc08ac26d022909a6b66832506461d3202dc05505660abc00d824f04ce10140cb805b271251b400c890080b701541598367049e0abc202826704d209341b6805a822b00640c6405b8ad2015415982af0036016c0c68027003205c42fd81150ac506360cb829f0d5d016e0b5816f0f5a016c1f2818c880b5b348cb8a12879f14142e783cf1156131c96884048e9b5b34a1494b7236a)))) (q (q (ReplayFast.packedGroup 6 0xec40b0d0190575034e1c083bb10d6218443192cd0a321e5c32285050a72012e22c822c8047012c5c4828f0046012c06980030a2e0e040b08ba30fb60c945d44161851e008c02580d3000616fc25c8b9e81a7579436f816104a20e04001851701a61f6c5f140d380062ed45ff9089124612e43e18be70fa204bc40d8b628097008c14780030a2e169c001804b1c4a16fc25c8e1e8097000caf2816104a23c641c085052cb60eecb2e865880470a3c352804b17122e7436f8399070259b41dd811710c60bfc17e92cd059a008c5f180d3204e406c38f86090b2a0532025c6a5051e012c6d084610f5a14141c0965b0f211eb636f87e68f2314149628d2e8097012c3d683b30a0a169c96285170f211f9e06996b92035012e36f83990766169cb368517022e002417f82fd293e05641b2804a8d4b1a941478b9d17ba0e041d983110f3a25e445487e700111edead087f9115a145c28284830a711a9614786a50e3b14149628d328d97090413746a587661414b3692c5022e1a9400484bf1ae21b7cb378d5e8d4b220416583650dbe0bfc0ac804b82e6012c1ea428f851e1a9438e80030d962e7238ec28f0d4a1c745b68ba700f64bc4b79471d851e1a9438e8da72862347a38ec461076634c41dd8863259a008c38e8503232254dc3c8c00911c634f238ec3b31a620eec43287f92b4234ea352c6790d4a1ffc352800317c21b2e28b85a68d4b19e44ab45a788c20ede1c087908763367cad08c04851f0ec41478da71b4a169c1db8d1f00061d1430cc503097218622d3c3b1051e369c28192c517050ede80c8da8851f0edc2d38b8f172614143db828f1729169e1db8699000e000c2d387b71b9d169e1cb85a71be237cc6d987ed2112133c6ed45a78b4e374a1dbc3b7171e37c4695850325890ede5c49019076e169e6ea85190a0645fc50091810af61adc2be886308ba4b343cb966b0bfe1bec2d386a50caa3b8446f8a0511ed0ede0158d2c87630ec400183b70d95172638e85c88d9738943a2901904ae38a428184b90c3238aa1dbc3b1076e1b2c5fe87ff8ffe070c49447ff87660af23f6c6e504ba5b0c3b48763059a34a2365c3b707621edc3658be30a0a0a3e001917f187212fc35b86fb0e1a0a3c7708baa8c330e0c28b83bb22fe280430c88628d97000c60283810d964b24b3546cb8df61c344648bb88c431b9412e96c30ec61da416685d50e850ede1d883970006001c12b83b70f6e18821dbc39704ae0edc310c4731e2d18669668618876f0e5c12b83b708e7460443287f90a06145c1c184b922fe28042be886b10c61dacb3690931f6a0b0405f80bb0fe6091c31188d111ae210c3f6885d08e6048a30cc57d18721e5c3838846876f0e5c78f8505076e04bc37288fb20420974b6196831dc20b3437d96c120ce40aa1dbc4b907020eec43192cd2cd6422437d88c91cf10ec63a283b1076e2e9c5d18b6d0c3240645d44619ade6218c9668a010c421864281917f126a14643cb966b0ca21a9444688f504e21b2a1dbc3b1076e2ff438a8a008fcf0eec43184b9259a1f765f69089175d0ede1db87b7acea0cda1dbc50519ce1d141dd886310ca4b343fc87b716fe24c45c0917f140259b47da85190f2e59ac2be803b090e194432786a5076d1ede67383bb10ca1fe443192cd0a0a1d143db917f140215f430c8be3128614643cb966b0ca21a94483880e8f6f339c1dd88650ff214142cd43b187620ecc69883bb10ca1fe4ad08d3287630ec480c8381077621943fc95a11b2e140c2a243b187620e041dd88650ff21edc7ad943b1b311ede1dd88650ff2218c966966b0df656846cb8503213e45fa1d8c3b10f6d1f0625c8f008f6f0e041dd88650ff256846bb43b1876204ec1c083bb10c6219496687f9211259ac37d88c91cde50ec6a043b18a3214b40ac83810776218c43292cd0ff259ac37d93ab0a0a462c22e82251d8e41bc6af4251876209423d6c4610a3200a447587db0a0218541bd837f22e634d23ccc5ff13591e2e0a894968e830b0c0f09491027e5cea39dd18110c62194968818b0e82062236ac3a7239d1b3606a8356802f005c009816885f3114c17c939289e344742069114859f309c39d8c4c81cb13a427886cd01c9099e28886d504cd049e16781272a450a5e28489bc8353254414b81a88eab0b24b0485f52dee16d44d4432b8656246a3a6c6dd092d187630e89a28e7706cc60944d98ff25bac0bd84d911e51c66afa818884bf0904b798f6504bd1b361ed87a08d834b444ba908c862f06cc66e41a992a225f40d48631062e06ba35ac3810d99093e127969c863b0eac18e408f92ee023a175c12105d512de092812b005d0a76968829c85d71b041754479a0361b7c31784790ec50c6623a84b683470e3c3b582c302321aec17186c3105a0c6412381a288c7200ca48443f8736003c3178462864b3d441cd9013064a1e2c1b286b5210a10fc3c346b589c618bc4d7878308f21ad237cc34312c10c5e18b947e834f06940d387f28de71afc1c489a4839b073401741bb873206ea247c5210eda123c8564423871e108a357d5210d5d1bc618b90768da306cc8a241f183e20d1c419889c8d9b3eb41a39424853f202c14f416d86760b0c0b646bda0ae059c58c41458e320512329c3170ca51abe50c95e125f2041c06f870313851a2623284308cd7) (q (ReplayFast.packedGroup 6 0x50c461646cb800e1b2c5a78c231f2a22a44068c868d971b2c5a7833919051b2e0038c89169e308c64194310d96321c30a83c12df91e466548b57005232c239dc07b18311a4e65384c7191d19ee2638ef68c13182426384c51d9d182677e84cb1d8d170628c8c888a8f0e3c2a3459996ee131c5be44cd9852131c61243c9899a3fe21b7c5c10a71096661580c316ad0946485891325a24b040c4836f2c9906de23087c681d70e6484280ea820b26e439d40d39b42022606980230fce02240db82b304b2094408281b70722000c1e487772dea18245c243cd8592097212cc251020a06dc28c85030722000c33d8539115622b496690892c1630ba128c105036e31046f9851b0a06000c5ca84610a7222ac3c892d1292236da082c1b70a0a3754619800304a2041424185192dea40ac29c86fb11564b4450c8135282236d49f28dac84a312e400141b7836e094433c82590a3616643108b8b1a4a377c50683cd2c8e117435b966f1b811886b6388030d25166669181b704a2096428d8599099e1e5426286fb09f61d8cb938b868b3306dc12882590a362e54acf964708ba1adcb378dc684b330743f68b472b3e591c22e86b72cde30c2128c1b70b32146c3bb82511a4618fc1c7851b0a0614e435188ab115a1e443fc890d1b6640547c88259062916660db8c1d188230ec28c8a07168d06de1c88c33036e14142cc8d2d1bee2e4c34787f725a2286409a87b71bba256c31047b79bee2e4c24085050d1e1fe428d959f08b2081cb4b45998e8a1b7c9f289792cde11e42cc84bf1b8111e625c84c51b8506de6198b890a36120cacf8d2281131f9c0698023074a022415982af08f21edc22480031b56145c09f81b72de11ede28180030a2e19ec29c88ad0ff259340dbc117036d11e63f380d3011211e41d289392d2e04bc0dbd67307e902263f380d300460222082cb9327ca2e2a044c3a5127204140448517036e5ab415c87b7101e1c8c3e682310ecd203e6908b85286236ca3dbc517027e5bc408b96b707e906de60e8b472b3e5ab433d410592721edc28d9719101e06dc40b8105172634b42bb8df0820b4f940828dac902f141409f863f0a75203e3db851b127212e40dbc53517b2349c0db959e8f6f24e461f8c1d186e2d1c3ce87b68fff12e400447cf84e25bca3d6c4b91b91034e6e880d30f5a1f9c3ff8d230f9e2e24406c12f2c8e1adcb62849710070ad486247ff80461eb4619851b0a061ffc24088031a5627445b5838f08c214e445588ad25a21fe429d86770315200e6e78a0717111ffe3ff84c71a491ffe2638ddb140e2e2a3f6c5192e32310233bc0670cee05f2359c51b25a24184959818b02621f5c09b86b28f5b1eb42bd8dca8fcf008c22347ad9ba618dc3d647378e6e12ca3e7c4c71b911eb66e484c71ba11e4645683912c151c26af283108d6700ec005467b968e118461d4251972a34bc6f98a071bed008e1288023032e36e2304c7cf0a2e120c29c88ab259a37548448daa8a6707ac14442d38d660b4a025c4c1009509460cb82510046381a137c5190aed09460cb8709004609bc33d8609001213041288e9f2a3a04bc1cb853304ba1b94b39964f059a5a0c1d1805108ad0946304800909823a7c30480090a2e0944afd84b9177e3aa4756846125de5a82384c197057619ee80c826e8c1305643848007032e406447188b701aa141438e867b0f2218240cb8bbc8f23131c6a8471d978635641db8ec08c13118447e44cd8dc601421dbc4612c5909be011826f032e2ef42668ea30a0a00a476084c100060eda266c4cd178611cc0ac8bc3098e256c5df44cd9d4613342f7c00309823a7a266c4cd001217bc37d88c9066517be28c8795123613043fc95a11ab11336a4f8159056e17bc1d4944f07aa133404e94d68bdf182422c85ef1c9a256c7558d512ab25ca4ad045ef890217bc74746098a321414acf902b1ab21c0c69f426f832e008c1378ea30c12001c0048699177a14140148e530e1a287c8154609977a0ede28c85050052355c12095a12b3e0edc3fb84591ca64b34844892b001109be0118ea3004609bc003860900111a9625c8bbe8c130fdc1cb812f2a3a1b9412e96732c9e23ec1b282cd08ce259a1fbc4b91d2d09be0118bbd1a9e1464ad083f70482567c794826e876f0b24a2788c9203a035437d81df0f2a4b74141404b897238c2011c04b1712012c01183b7000615ee2608dd0876f00ac691404b876e012c5ce43b78046012c71380d30e39012e1db804b00460ecc5ef84c1098e002431b8bd6876f15ec02580230c12000c26080030a2e0f3c1db4609800658bc2cac4c109723bf22bdc04b004616542bd8505258a180e2638d6a8af715ec2cac381077621943fc88a90c0515ee1d9863708e7130400441619afe13146b3404b8046012c0b0800305fb13045ef416197c2141450081610a922f8c80c871482c30e0c1dd88650ff2141495b8fb481a71304001404b8046012c00180d30a06145c1c1828104ae0e5c23940d389823c6a025c3810046034c281804b0276145c2608281258a18646ce90191b29012e069850307020eec43287f910c64b341d981590096038417e87c902c250ec6c142fd82c23ce48378d9c809714643cb857b0c8a012a069c381077621943fc80d302761304147d5a11b35034e1c083bb10ca1fe41d9815901a6) (ReplayFast.packedGroup 6 0x2061d9814e80ff00ac2664005804214d47e680050ede020403f812b033a0e8439986d905160bcc048811511761e1a03fc17302aa0204002853500423f340ce80f10e6601fc0ae81250db2009c10a81d30bea16d42af93950f761012092c76f040a16dc148811505de08ac3c340f18ede0b243aa87330e290206002876f0a6a00847e69343010204bc0b5824d03f6049425583e50a0a5ba42e788ab115a4b343fc80f103ea567c0ee41259e92049468284c71a1d049625c96f519b10206002934302aa05cc01096e90102049431b81350a6a06740fd85050a7611641b88489218a0bfc36b840b08a203540c3880510161fe449080f1098e064c0fa41fb9822131c60b4125826a14d40108fcd002e0afcb9c83a111520b2c11e8645272d02060b985351f9a0434a41815f218a06743aa828e800b14d40108fcd268600140408125025e04ac0b586d9052604ec0b4cf49192212e426096f51ced0496040853502aa00140108fcd02e601fc09284752c361bb40b48027042a0bdca3484e1289105a623a96932dee138417b8114824b001429a934302aa02040b980211f9a01fc09a850507ae14a41468027042a163c2fd92350bea10c42da845910e6173c22b88ad01aa1fe41a88b4f230e50ec266407f802e5ce436c82cb00fe05a2040c14f074214d40108fcd2686055400281fb024a04bc095816b05ea03bc14980810e7612da0fdd34300425ba40b98135083a04a4b0d860f047a0a3418682a10e7e07ea186c0d501de0c341b883e3270d08f600b81692e720db411e441dadd205cc09a850507ae0dc429c88ab115a4b443fc890d01e2168c2638a191a150dc622c84310bf60dc21ebd0c50b420bfa1b8c459019a10e44b98b5c861b141429c8351115a24342d1428d852a0a3217ac13b1e923244260830c852712ccb8f972b0ab2580208ac293022a4432149c293109a4822149c2170a62486a146c529052638b4b4940058a6a00847e682c9029e00140b5824d2946495c27a969f0c8100161d38535059254fca41817329c200140af828d1bb236c48e5939f0522433c51990650ea22fba146c0050c1e0bd401b828d0e7d0bd627b84e905ed0a3e21a9690849b0b240ad81c9096d08f68d8849883bb32f4aac8cb281e303c465d41c982f209320aac2ad029f14d4010819c82230a3c6004021a6860082078d5a116c90086b11802081230bd4a234021819e008482d94f30c4a03a40b7841d15820724ad580910da61b9411e85f12c190246010905b019e03a420e8ac10c4a05bcad594f301e2065c29a86e90d3a0f8c155814e8043065c048905b0c4a05bc01087690ec616b40ee82be8043065c010905b02de1894a7980f10a6a0244b6485130a0a1b8c36983710816044421e814d02aa176c2ea814e82ab002428b876707ae08540aa845083bb0eb4a6b8173269a1a54150415588b212bc29c4091819e065c82d94f30c4a03a40b7841d01220bfc4f886e88123065ca7980090a2e1cf482d81550c4a03c406783ad04f21ba4307874903f60a8410285b708a2116404884bf03b91d260cb94f30dd2183c078873f9c5a437c17b41dd83ba14c495384a125191c561488214895f22b43fc88ab259a12bcad08cbd211232ca11ec71504791a76a7981970c1e1ba2048c5050d3a14e2010c0910dbe0084560905b083a1cee06780e88e633a8c8448e4c8043024436f8399032e03c415f856f0cce0082048c0910556065ca7986e9025e1bacb0d469d916a1f0c45687f911564b3425795a10d391ba600485351d4a130425c850517de4b146bf469d996a32cc4768cba8cb735442638d588adf1a743c341f596d255645ad409187321dbc1d688a929e61cc406780f120b603a420e8ac101221ba436b836d08160a840fa865b0ade1e0c0884731832e0afa342d36316b1116e230845b17a516ee281838f0b7516a622d85388b47305439d8c0688fb1c0467142fb859211f400282fa8aeb1a142d485a30ae91cae8f684a3250d0776886918924a607748ad471591fe1d9a0eec1dd24c51b6610a949d004d1a4e1c5850502f9177e2ef85e90299183e37686d9081504460ba8110895f2d6c8448b6880b7016c257456b8ab215543a143c180f61a4a0a9c0030782054c3f380d300462f64227c5052e32327463f9571100a5c946b643c18046034c0a98c7f1e0a14140db8bd8853b146cab888050ff256842a280291aed054e0a980d3089e1f9c01180072e320f04282829d0c4215acacc8be28ad7146cab888050ff2166cad08d770e9235ca14ed71907821414003829d2c7e59d42b58bd70a520fe43078a108ad7146cab888050ff2166cad085471ad50f064548979053b14144eb92450a3655c43e3880b138e583a10ec4cb1ac1054e22787e701a6054c28280070a3615ac5ee8055043a2f8c120881325be116439f415381a6001c28d89392716054c28283c1090215ac38a821d12862f845d68f9104820e2c485891325a20a7496086cb8cee06222b5c51b2ae206dc40287f90a890f062828007248a06dc3658efa82a74e2c29583a5000e15ac8b884e305721e84398872b00a20f0433480eb03961eec17f817102a608f2365c51b2ae2201426387f92b4236522ddc5bb02f9113e3f380d300461b2c49c8007089e2d3c64480290a32320c4bc8621190e31f426784c5044a31b23dbccab16b2))) (q (ReplayFast.packedGroup 6 0x406c067861512ca274c3b48001169e030c347916f0ffa20d413081b105fe05ac0b8913d004a436a040c0211f2a00ce040800d073203c436f897906221e740ee87870ad618ac3b485ed00662632078c1930252017c1c58081055a03c40f281f503f639dc16483a7239e537a0fdc2ad00be03c40f28005078e286a0fac0810252064c156805f01e207d40f2c05f17d9064e0948081001a09e40f286df12f20c443ce966f0972131472e81931dd10796094808103ca131c0fa805f000a0f1c5db41f5871609e40b441e580be0ab42638f1d01e316c40784129810204a41568e968253003404082ad025225e409241dd87321b7c3c484e30f0e1d84b0189928253020426382ad1d3d02060408128834b0e643b7824d1129064e1bf8169a9be141402f86b3034a0c52094c1291df6146c2bb8bd682534d0c0068129097205a40c98bdc83a727bc3b241938a0a1a3c3fb973309c6138478c90ad1e0905a60069343025212e428d857717b21b7c80d973309ca1d8c3b48be30df65004944950c825305a409486f482d3146c2bb8161898e2f7a095c3af0dbe5ccc80d84e12d721e8a094c2a900090036094800d0042308a006c00d025204ac0b4819303a62ddc5c08599099e151c13884b925f24accaf18bd9061e05845b741d3855a2dc20c9c00d025204ac0b48b7717022dec2a384b9098a28642dd8bd916e604d408b949f03ba05ca0b4c12b025205a40f28d6a830f0e3c3fc890d2db205f20b4c129001a05565bb859916e212e449c8bd8825704a40068b7e825304a4006802116ae04ac094800d004231f415687cf169504ae0948021190e04a4006802116a200840068129097204ac5a98b5917b25acc26780710d4504ae63e8f950972563c63f412982aa146c006850504f2061c094812b1d5a2be4b79886310ca59b496887f92566062cb7581070a8504ae28d82791d425bcc43188652cda4b443fc811f02364acc0c596eb12be002a094d34305aa0e2c0b4812b114a26e448589131d5e29c496892c1025104ae7548f35246615a40958e74830f00349a18be10a3605a45f68be7079622943518baf12161164b7a92cd12562f620b4c51b097213145ec949f17ba229430f86a3121a401422c80b9040e0944074856317a9053e25c8f04824b0fdc74c404985520122071d491027501fe49c819c801b01fc006816901c60aa409240e3801a01fc28d80e32b3e11844cc814f1e66131c7ac414f8b4a591a071c07f00be00340b480e305523a92071c5050d1e1fdc03f805f001a05a415484010e25003603f8505001a4d0c02f80e3027612e46a88d831b025bd41e58d4281c7038c16a814f1b2e367c230853b0fde04d458a414f8a360e3c6b884610a7222ac45692d10ff22434b2692eb090e278c6c18129943219dcaf040e380be146c1568d5b1aa2357425c84c5099e04ec1128d4c801b4d0c03f80e3055a141434787f90fee4b4428d959f08c204a409d949109723cd40068e74825301fc07182ad0a36567c23084590a0a1a3c3fb963f293e04a40ed8f5a8253146cacf846108b21a3c3fc8ffd0c2a081c336894713de077421b40e38a0a1a3c3fb87f90a36567c02f8129075e5ab423080e31d5104a622c805f029e04a409d414fa5a2524425c8e4f1d5e04ae16486d48253081c751407f8042308c03f814f055a00840c38ca908c2567c094812a830f053c15680212862320a0b0c729133d04a664980e38972563c09d407f80423e52002c005009201fc09780e30dd653c417f407f800a14d403f925b025207d45f7412980fe001492d84c103ea2f62048ca190016578203fc00500921dbc1cc818700fe146c04882ad0252527c0c981612b3e117423081dd1ddd064e00280490ede0e640c3807f01220ab4094949f098e0584265851b2b3e11840ee8ed882c307740b041298a3604a40c9851b2b42567c3fb846125a23d14a488e868327074c6c441298982131c6bc85771e41024603f8091293e001409481dd1d1d04a602f807e824b017c32d409180be3a9203fc0050106008464884cd293e01fc06195a111221ff415687e30206117423081dd18e901260248005025204eca4f80911802132c0ee8bd281230014048812f009204a409d961b0d6e00840928b4f0a36527c28296ed1216244c430853903ba14a44b588e92b0659fa094c04905f904960488049010200145b88b7d0722132c09481dd16e50246024800524b607d429a8091027501260b4812f000a14d402481250a36053c1c881292c361adcb2381dd0ce6567a092c04902d204bc0028021088e0e44094961b0d6e049426581dd13c90496b238cac809305a409780050326053c1c881250252586c35b85050c1e07ec09d847503ba14a4067832901d200bc02484e508ae03546af845d144907ee2608d9b1a96118c975419382d202040028021183e30a41c884cb025207746104169800a05a40c98f370972131409d81f51de5064e26084c7099604ec0fa8edc82d300140c9814f024a07ec28d8021140e05a4a4f81dd0c1105a609d84b9098205a4102d7191e6107ee0e9813b02c207d6a4f81dc82c30584263821c83bb1cec2b141d3897213046bf4125872204940024193810200844489187099a56844008915055a0f020c3c2c9049a23020aec18d049104ae28c8cb0824b0b247cd40f18a6a0024048c4c117dd) (q (ReplayFast.packedGroup 6 0x567a165c02b097208f4227847884df131416584b9178e0b3449c826f0a360bbc28d82f38a823eb2137cc7b04de31d2177c577128d0b362e380c918e10b2e70c8b9b188a0a4e28d857685232434aa789d2851f2c8c456428d90260242145c51b11350a1e0fa890a850b1294a86428382be256a13fc4b909823cc213cc4b9191d09c633d8f0684c3314c0d98c1884bb181432a884111c906860028d35098e34e2021c043034211fc38b423d8056111a0a8c15f0459049e0a88126838f131c0e342258cc65084a3d82f90bc256b4350421d9ae613046b64215ac2e35ca062c5a9012322ac9688a19115a1fe4282838b0d265bac062810725a21db40d38090840b130478a41fb800a34ca0fad2d1259a242450c41e7805606960028c468057065c01540e198e62f7a019c5350ce62f82015c02b20322674015c197006600ac0708008805700cc00281a5005635dc5ba845d1a66357c0f381971a9d079e07f81e51a8100ae1c581e703ea568401587f7032e20e4966876d0e62055c1d49623289e36e406a824106ae1fca0fac19703ce00cc0028b9d177a03fc5d681570752049c1ea812d02e612fc04f8bc683cf14145f192c5264907960ab944f024e039c07681bd0fe906960cb81a51aee14140028d33070e596c6a741a5832e145cacf8505177a599c5f14193978a03fc5dc41459e3215dc6bb403f88c200fa094c4c1097e2f4205ed1eb09464a12019c033025202f40f28193032e22dc6a880d5076e05120c9c033025202f40c981e50ebe069428b85770982081475241938066064c28b88e30ebd064e09480bd034a00cc09480bd03ca15dc0cb8145a0323aa205ec193025200cc0fd81f5042a22dc06a849b0046060c2828b7712962fa45c583492de60904098966d10c6031405e811910720a1c141864529ca0a1437d8baf1336079c0a241fb8066238c0fac19300460df409480330ebe145c0fa8b770a0a0a0480c8d7c83eb00ac5eb41a5832e35420c9d343006504a60198193032e22dc06a8129098e238c80c871c81e33eb45ce4033834a1414078819703f607d428c82151aa25684acf80330fed08560158d6a83eb07d475741fb81e2065c28281a516ee2fb45df96f30a32218c019966881e303c40d281971d2d07960cb8bbe81e314140d283b30702002428b81e5004603c40fa802b01fe350c1dd81570752218cb36966928ea4b3408b845d01ce59ac0b98d610df61e2c2b140f183ca008c1c081a517162ddc5f696f3048203c43b688630fe6055c1d4944f10721b320f2c1a5000a07940fd802b1a6a03fcb118d4283f714140fad2c51b0507960d2800517da2e7c07f9623175d06962808129264a14640d28fad0fee1fe496688ad097214e422c892b0ebd06960c994f30045064e0cb87fe825304a401181212cd904a61d984b9025104ae7d68ba920de34f2094d4f3001103fe84492c7131d03c65f68baf06561f72040c3730c2500de22e8b4e800b141416a80050046111c09480ff05aa020400281530a2e126c01180f1006e12e40c98b511926281cb8c8c8e81e30e4416a8005011204a412080ff0102054c28b802301e204ac310825d0f220b043b5838d0f6e4dfc2368b5282570b540028153097212fc078812901fe0204011808916a232546378c930052265c6474129825603fe282812905aa00140a984bf0972069416a8005011202040a9851701fe0e2c0f2802125d6229435b876903ea5b1c11b96c883eb2f24b378be683cb2fac0f28bd283271b940fa96c882530014040812903261f3422482312c55064e16a80050252064c3f341e58dca573cb6441cb84fe582a0c9c2c9034a0b54040800502a6126c1c8825d0972064c1e58d808253069416a80050102054c28b849b039607944dd9719097e12e40948d611b020e04b3780210b7107960e582d5000a008c29a819d05aa0204002815301120ecc15c84b903ca1b940facd932d8d07960aa81b71af9072e16a8005004614d40ce82d5000a02040a981e50c42072a0f2c2d5000a054c04481e52dea2dbcb6e8d4883cb2e040db8d9883bb3becaa08f008397126c0ee8192834b0b5400287e701e30b54040800502a6126c01bd73309d2138480d86df0ede1d8c3b48045280245c434d822b0c7a159c30680370e85020604082d5000a008c0788c8481030b5400281530112130404080ff17bd05a61e7853882570b540028023184503fe4c5964881e30b5400284c102a500962608c848043242c48992d125820082006c86310ca1fe4006402183120036968876b0316069c33b40058a6a008400680052d920674b6381cb025e1b942d6830307220e8412e82cd05960092040c4c11ae501262828932800b0014010853500920672002c00d004214d400293e50339001600686eb025e001418190912d8a16b41b282cd0596072c012c40b01de554a006c021004a308c00680810256003404081a50dbe009407889790326274cb3781dd1ac503c60068081034a009413c80f101fe04a41c0819303ba05a46a241dd89725bd46a141939b0612e46c541299aa212e46a940ff834a406c11582a912ca03fc166874281e314140068081004a1b7c28d901b2e6613943b4940101e25cbc29c40f1ae66138427188ab115e42b43df8d991702118448c4081804a180c6b94033a59a01c2012c00d01021b7c01080330a0a) (ReplayFast.packedGroup 6 0xdc282801b000a274c35b96ed097e04ec49c851b121626440ea931312d62ea45b4882f1775024628d89c513222f72038c07101e200dc28d899117c2024401b851b132208f400d8005072a1444aad80cf099604465d28b65256e1b42048c071047a0ad404840c58ff2166a048c0370a362644002801b047a4f945d38b6703aa20bc5dc84bf262604ea038c0370a3626440388be1003608f4288856d006e132c28d89910a0a2fec60182690a3626442828bfb018a300a038c0370a36264400d823d27ca01c401b85050a362ff422d8539115a1fe445592cd00560ec40b2809081e30ad411e4071874a274c37083f4806f044411e82b503ce00ac282803700e2228c48992c12b422d3a038c0710056321a01bc07100563214015823d0036044401b800503aa03c4b3785eb09f61adc9758913258256845a28019022a16f404d82ad040503c612c8cad183209842f5914509f60064b4d82ad290101c6088823d056a08f400d802b23fe033c0d28511072a0014aad91450366303a01bc02b18da132c11e811100e20ad401b407182225c6411e4037805600dc5aa8c7700e232ba01bc0050036075411e802b27ca1414088812b055a00dc5a69561181a30c406181b3048206049044037800a00ac11e801b0256044415693e50a0a0e144e986b7006e244c41b96ed04b209845418c3e806f00ac28292c110c203c401b8538825731546228071169104460158c83005604445a79431190d044611e801b00564f94288811116a6329cad087f70ada4b3465595590982317c1418c988223006c288823d0ada00ac2e08577169d03c626b85190d0901c622e87388037006c0388d6a81c34b44af0815d0fe503261038d7680e3131c00d81fb1ae6006c03884b9019235dc6b68fad08021fda064c01b047a032415684b9076600ac49c8155089e349a064c0c900e2006c08880f10a3614042cc80e11f59044600d80c9034103c62638d94819301c428d8501003608f41d981fb019224e40aa8fad0ff212e445687e51b0d032600d807103f6146c06480f10a02146c7d6828b0fee1fe425c813525a24b34456818b0f2a27f429c80d50df6191422c846104ca361a078c501000a366409580e188c24cd2064c161170101c600d802b1845006e064801b047a00ac63e807101c25c6428d95a12b3e1fdc22c8595259a3c044958ef681c3006c038802b01c231f2064c01b047a00ac03880c9055a31f4ad087f725a221bc6e440c9805608f400d80710192038628d85771df5032664785770a2e179c49c8c8a80e32f5c00dc0e1019201c400d80f1029e044490a891325825682088c01b00e20324070823d0056058c26381110fee5c642008f5c82c7131c656414f8a0208f40158005029e058c263868f0fee5c642008e4882c71fa4b23414f800a131c72340f180360014064818e81c3006c0b140c981c201c4b3780050d6e1404064838d0efa244c96095a10a020e34b3786b70efa244c96080f081930384038823d2cde006c00285eb0b9a165c2b984fb0df6140401580c9097204ec49c814f190e0ab4067874507fe160419180c30516453c8b581ef22b5053e6298e4b110a1a3a064cb57174e3eb425c87f717b24b3449c92f9180901c600d80710a3603240e2814f2632131c2bb8f58829f00142bb814e838b006c00280c9031f071c2638ba48193006c11e818f047a006c03880c9038a146c280868f263215dc3fb8f5b0972100409d41c58a361404002868f0aee1fdc25c813b1272100472240c9803608f40c78005047a006c03880c9038a05867d684b90fee10045ec40c9974e2e8c03d890b09722f6449c8401175101c600d802b000a01c450480c92632461a064cc532862313a038c01b047a00ac002807104de03240b0818f9272058e25c813a82c3140498c8791187d0326002802b047a006c038826f268600ac98c8ca90b8215da038cb5726322d2200dc23d00e2038428081610036131c25c80c90d1e1fdc96882712e32100443782ad1be9032628d80c9019e59bc2f580c30242567c89c845902e21e3a00dc4c702c2038403884b917b22f7c11e8395000a13ecb3785eb055a24e43558725035e55e427184e100360ad4ab2801927322da20b0c0e100e20584263802b190a12e411e80cf0056030c27d966f0bd60ab48ad86ab22d6058c39281af2af2138c270801b056a453c1098c0e82c708f4015844f186d05860158b4e819300ac00281a5173a131c00284b91c4e08f4015800509f659bc15686fb0d561b6c069844f031e036ca868e2a80e30324038802b02c2058c263851b1446567a0b1c4c7194d05860648293005601c4748414f898e3902064c16100e30384280823d02c601c4149814f01920a3c49c829d09050a3e280868f0fee12e4968886f1bc5053e14993430a3614040648459029e151426a814480e3038411e81630a0200ac147868f0fee4b3425c8c99127232ac28c80712b3d0a3e11e802b0aee145c2e0893918fd09be62785770a32145c62a89391895058e11e80050056058c5ce84b917b2146c280828f0a72116413782b9014217c421b426f847a0e5400282a92aca4c4c32c882f16bd058e5a9850102c61fe445684b917b224e4b59836e81c309bc01595b3098a131c63b851b01c2567a137c23d000a00ac13784c5055a2f1c165893918da146c70982f32cfe))))) (q (q (q (ReplayFast.packedGroup 6 0x4443b5815302ea2f746e7918110c6219446e89e72cda21243fc89c100921b0c35d82dd023a04643f880e5105a02ec735824702d105d60a9801b000612e477d415382221dac282801b2bf20df40018517016a05940a98b892302462c4f38a012cda218c43288e90d861aec17182dd0c2e047408c884901ca20b432c824502d30c6c25281a282a7006c001851702ca050625c8bd68223006c05a83251e2e006c001851706fa02d4192850502a500960a180250036000c0b484b9016a0e1c28295f90a2e3a745de84611d2e36e4534853904ea22ac456861b0c2e21243fc890d13823ea43f8877d023a046416e80bb0d760444726831b03461c3c0a089a28223006c012800701ca04420b4c025003602d41928ea082cb140c23088dd0a71054e1408be0824b044c09240b582ca006c01281531d3e0df408980090a0a02d428888a1230a012a0b2c143004a044c0048165203209fa0b2c025022600240a985050cf2012c45687f91f5a3bf20a9c4c101a5050e01284468227001c00d40b5816a009400d800700121304089815300be57e464240b5822602d4012801b000e0024260825702a6050c6e84153804a006c00382fd0011050e28b83890a061dac8c0828110c62194435881d22fe46443fc86c30d7659b40bf81a7023a046416e80bb01f603dc41682470c462344421892d0f4e22241f981eb093e1ec2089c02501d717bc00d40b580363c6c012800708e500960128085854a006a025c517098205a2012c113010a009400d8003000e15b4288804b074a14bc3d095670cde02d41ca80eb04d61b1a089c11300490216012808502270c9400d4085832e0214069c0030035021628b8505004a02142b6851102ea034c1b788ad0ff23eb463e40d38a0a06dc0b24085804a5c642b6851104fd00960cb801b03de0094003813b02a6034c25c807b0a06145c157811308c214e431d88ad115e185c30d87f9121a27044c38823202a5934975814303f202fc05d811702321adc35d9247092e0f7c6618a0d10e224b43d385c3010a089a089c1d52e3213ac08941d5800e15ec09d4153897213045c884eb171500960a9852f03de140c00d80070276145cb8c83a5004a3d541fa82af09d60d4c02281d504f2118429c8f3f11590756b8c862701b621bc40488070a8e20f442581d4804b5c6401286270409054e0f7801b000e04ec0a984b903ce13ac5a841538036001c09d815309822f7c7aa84eb03b62e5c5cf85472921054e25c82fd1eaa0abc275815283df374c00d81fb000e04ec0f78505036e321a0fdc01b16ae07ec5d3820703b63002103c01b000e130409d41fb8a5e001c09d81fb2ac60abc2758bb9122e054a0fdc0070276130460041efae32130425c8f5909d63cca0f3c4c116a9076e1d2852f07ea0ff41a941d59a0e39d409f8354838f16dc19a41c58d9a513a0d2c2c3030d06860f48766831f4aec3f84187848211b20a9cb8b175e054c5b0418188c2320a0aac38705aa06c40fc948502a905d66e884bd1b9105965ef84bd17ad058e390876682c30cf445c415585ce3ea20a9c33d0e8103160628ec50e0a395a0a7c61504bd05161be87da82573aa425c8eb2822b5bd4726411381a64c646ed40e58a5e0392088ce8d097e3a6207ec2c92c8903c6288849506f21242072c723063a19a4337842b28fe074a064c50b030d031624d8332816b0d84072409b82ee1a1a037c17500dd02460698da2806f095c01b408f85aa054a044c11305a501ee16a808880e3141c3e4402b8736023a00dc01b005600dc03d8505000a2dd46ba8d331846146c0388d730982228c09d890b1226243496888612ae214e469184590b620322038c071006e00ac611851b00f635d411e8b75003659bc35b92eb12164b44ab882ad1a4501c601b802b1846146c03d8d750a0a01c46af82150a720a44456401b806e00ac00d807b1846146c282800516ea35c46ba8d3308c214e445687f9121a3ea497581170d6e125c85d898680f700dc11e801b00564f94288856d184635dcacc821c80e32dd422e8d5e806f006c11e80370a360244038807b0aee56843fb92d110de026c260813b12b604d40c4409b9e2a0ab46e8407b80e200dc048801b047a2f7c260813b00f65664b8c8be280f7006c0388005006e02445ef84c1027611d49ca86fb12b604d406289b3173a2f745f08bad128a01ea038c23d0036033c01b838b0a0a0244038802b000a14442b680c508ce55e415682b50d361a440ea845101aa10dc041809b016a14a407880c301f903c6002811101c713045ec40c58a3603142bb959f1446051426095991e0903165f1959917b213041e785050a3614e478e828d1e29024600d8071006e08f49f28505012259bc27d86b70df60314b2396ed12164b4496692f917c6159449c80e31759031611e80912e3208f4038809109f61bec00d93e5006e0314ad087f7259a4be478f40c5847a01c404884fb0df600dc282801b27ca301497c80c51235024611e801b09d600dc00d823d27ca146c04895a12b3e1fdc22c814503ea076c09d4091806e006c11e93e501222f8cacc813b17ba0a1c03d40918a362f842bb95a11eb61fdcacc809080e301c401b851b047a2f1cacf88e92b421fdc968886f055a36fa048c1f5027501c601b80710996146c4c88bde80e301c401b823d01220ad411e80710eee) (q (ReplayFast.packedGroup 6 0xc00240259ef6592200dc37d000f147c4654005862e351a001c003003600141538037004a034c1c093f5006e0094025803f00360014001824b000e00a41d680331cd5012e0128381006e034c9fa801b000a000c125800700520eb40198bac804b012c282801b000a000c125800700520eb401980d30a2e0a940128a1f0a7222ac96687308097006c0028003054a2ef201bc037070214140698517004a038c1408f18806f006c0028085000500ce1cb86992952055c464864127fd00a600d800500060a9422340238ede026c024401b8046006c1538002804701bc0148503004600dc0698033009638342a48618809700cc0398023007e381a014c06f004600cc039805f01a6145c282804b0046260c29c88ab259a00a4844807a80e7008c5ce405f9c8600fc708402981a6006c00180292c4601ca014c39b00060e9c966824b00464be4a90805f04e61bec0148e0e809700cc28c80230006012c5cf8e2f011215dc1528d3481132e7c704803f1c5d01ee6fc8b97007e380a039c023188d012e25c80d28067009471580238036000c152801b0006012c03982a70a0a034c001803301fe017c01f8e6b2c46008a019c50501a6145c0018025143e14e445592cd03ea00cc39840738036000c152804b01a6000c29a8bbd2c4e01ea025c01b0096000c04780e300e6021615280e480e7034c28b801b000600940b282a71e31012e025806f810a000a025c073009601bc001801b01a603fc153807b007e39aa03dc0ff175901be075804b00e61414001801b01a6001c153807b0a221b7406e806f0112039a06ec11518c501ee06984b91c9e050c095870d08c240aa039c5050006012c00d839b00e60a9c03d80dd0a2245cc36e814b0c5e07a4a3f81d311d204ca06ec00300360a9c06984b91df6034c25c85190b4e2f5a03dc01b04420492039c0d30982006c025800301d60a9c2828519079e59a2025c0d3009612e426080730a0a000c00d8153054e01ec037808901ba144436e80e78c4a125206ec517004a0444757894d1e6901ce02580032c4601ea025c0e500be038a019d6230046318a014c1fd0dba0b848b94023830204ca001c0d3028a00cc01480030096008c6dc80ff1b5612fc0f28dbe8067034c00187ac805300946ea8003828a00cc03980370036000c073850300520374019807301ce140c014804b0046006c00184b9004a3a7474b84bf1d1a07943988e4d123a1c34425816105623392073c01b000600dc03985190eda012c01180e706fa1f6c7a7959b10c6219443587c3259a1fe43cb8795097e194432787070a0a28a425284a1093a59b43f895a7034e047408c80bb01ee03ec42088590f5e223c46c88cd10ea1ec410f83d904fa078c41685d105ba0b6c2c340e78036000c03983391d3a04942608ea10b7e3a7a019c5050036000c03985190096008c01980e7177a03fc46e8539097e11644e6886d0c8a1e545d683a902ae049c1fd812d02e616ac1a395b081cf006c0a08002806701cc00d80030a0a130428c804b0046044c0b48175025216fc0c9944f02ae049c0d180ed01ce14e40de80330ac605ca094c01b000601cc02580230a0a13040b4817501fe14646008bb70c6a099c1cd8511289e049c3c683a30dce13bc0d18539025211642eb863283470df48c24175978a16fc5e141698a0a006c001934b028605a425c8bea82d318d47a888bd0d9e0fe427785d50d421164099414380361a94001411380e6006c00184c10a32012c0118bbd17c22f7c1be87db01fe2ed4a2780ed01ce12e45f386dd024e06f4a6b83a3009a125a039c04b0046050c1c485030eee1dac0128113027600dc28b814501ca038c1dd8a290502218c43287c3103a279c3fc86bb0d862b74b369015023a046416e80bb01f603dc3f982470c4623443d3892d108607ac1f984df093e01ca0a9c0251e39050e0258023004a141400d80030a2e050c260815301c6253478f8f1d0b7e3c620a9c0250f8105160cb804a8287012c0cb80e5804a3a8a06ec4c10ed6460461c861910ca1c1c385849d139a569c3278055921a1fe41c7901525d63e4427c8054811f009478f4055817615f4447404b8096530400d404b8096320c01280550096322419c8c3280f700946444055969e012e28d805500f6023c02580dd10de202c49084b901ca5bd4a908005072e009473581dd079a3c52072c0251e3103765ee804b80aa01ec4d3807b011e146c06e80e32dea55044908861000a03941cb955d175a0f3402540e5821a2eb206ec141011d02d6253843b1111015628d811300aa02d431f80e50eee140c09d8539115607d406e40e58226372c6e984c11ba203949f287ac81cb017c6dc40dd804a375205ac113004a21bc06d88051016243449080b50eee140c313813b0f8e3c647128ac92a1a55bc1c480370e0e1c2c327877d0efe1b0c2c181d8816b21bc405892101b6146c01280b52dba543478b8f050e0212e400d8f150442077205ac025134e3c6202acb890a3602d4071811317b2009401b8bdd00aa250caa0953d12360a1409e80dc816b2e2405a811317b22f845ef80e5177a4f940a04111804a12e45f640e58a3600945f18b9d028a2f72071c02517c502d608980e280930e5c0e4824d0592520c0ad81cc804b4d0c0128023028500960a19019028600941be801b0006145c05a95f90a0a) (ReplayFast.packedGroup 6 0x1b7c0a0428787025702140d0b710c503d61cb917f103a1adc07a427f84fe108420f8409222d09fe2788425081e4a0213ec5ab24a109be1d586528297128425191ee81270d6cb58406b8e0a11f2012c763036a1da200dd2a925461a0494e400d851e2f74049801b1c4a3a740358f05001a009473581990502320a012c09317ba01ac782800d1d3a09f4049801b1c4a052c1a08cfd0a9a3c5c28583812922147c09f88052de21fe448681170d1e40546b880b90386206c3c096be801b3a7478a826f1e3200941488093003638940cc83ab190606ec28f800d1e2d00961378f190126006c712838106860d347358cfd03320eac64181bb1e2e142c9628007004909be1c0826ba5925482012c0251ae101ae5ee80931d3a01ac78a826b1e3209f400d8e25070219ac2908e6b1196057c1648dcf2946423437d8cfd069a5602135cf150126006c7128e9d271639ac13f83431df6142474a8f170a1e0e643e582750332231499c84590dae320c6e780db11fa09e46b8406b81262f7400d8e252c7e09ac0358f1884d7024c00d8e25029609bc735834119fa153478b850b258a35c40cc8c83078600961518dce80370b5400d826b0125006e712809317ba0a3478282930332320c0128f1502960d1c67e801b1df63eb43fb92d12c92373c14382a30515006e14c801b1b9d0a661438221051500961468f05012606646418bdd06fa0d24acd80251e324d0c6e74293851a3c141d98e6b0676052c78a829184fe12f477d428d812609f41468f1506920ecc1be83b510c621943fc8fad1df609fc4d9896b1e310a360a5833b04de39aa145cd710702024c06180cf029606641a38c8319fa024c287872d1e32052c0fd88050ff23eb40bd8efb05c60b7c9ba86dd046e450a0fdc1f3074e28640fd95e0850f3c5c28592c5029635c41a382a319f90a061c080930e5a3c642a68f170397072c1dd426f81261cb478c819919060a04712854d051e3c5c1378e9c8503057c04985230e524eac77d89710332320c3968f191f5a1fdc96895e104d6024c0cc8c83068e33f40f98dcf01b62f720a5c093051a38941458f170a1e0a3c74e8281050a3bec7d682870ff239ac432815f20e6052a140c281052239aa140c0931e0a0a3c0cc8c83051a389414089171df50a461478e9d051a38941be809305163c5c0cc8c831e0a2f740128dcf0a1e1cb478c82911df63eb43fb87f925a2219450c9073026a052e0a58d708523024c3968f191f2e08843d9835d1ae2185483980c303e2218c3608cfc8517024c0cd828a851b0a34147c19b01250a36049854d1e2e0a2e74e80d38a16578c4df88650d6e2434069428781260c2c7d689411e2e1fe435b88652a6a41cc6b842819d3a0a041468bdc85030a2c712828119060a1c4088f048517024c1c086e511e23c1414593ce851b024c19d83411c4a33f4097854d0dca3c5c40d850b258a35c2145d2d10126524413e42878126143423a901f1c4a0a1478b876b01d63c64ac783211b9e04d41624285ae6205ac4b642818332024a13fce9d1cd63c5413f8e2511623c5c0498199190619ac43c8f19001e3c1213fce6b1d3a3c541a18093033222a46418f17137e1be435b88f1001109f60cc8c8281a7034c3b4414b8ab6052c2af8727038e068213cc061135d09d6287829880d70f240354273ac7e01ac39087670ec6162c02842718a3e1b2a137c1cb230109ae0cd8e9c83970b2443181cb10c907ee06a81352b1a0cbc1ae83db0b21039e23280e6832707ec19e819284d3025c156824684cf0acc0254087810e0b1a130c04b04ca098404242658066084a130c34900f5097e164963684b3142c37941f7872e07da122c759048909362ff8896801f11d4287876f0a460f14007831909fa182c2ae94488007000c19340d180060342123c0030865043e001810e848b000c9d3423d80062962113c0031765087e0018b8c843b000c6f6421b80063c4210ac0031781084e0018bda840f000c7004205800639a20fec0031ca107ee0018e8083f3000c74141ef80063b5a0f5c00317c9079e0018ef883cb000c64641e3800639ca0eec0031d4d076e0018f2c83b3000c75841d5800631720e9c003189907360018ebc8393000c75d41bd800634da0dbc0031741068e0018e34832b000c7054193800638ea0c0c0031c7905d60018e3e82d3000c5bc4165800635ba0b0c0031aa9054e0018d7a828b000c6694143800633ba0a0c00317ed04ce0018dbc825b000c651412b80063c4a094c0031ead04960018bf8822b000c765411380062f32088c0031c2d03b61c589f880e701cc96d40eb8a42152c48d880525f2062437d865c81cf14843ec40af815e53a2072c589286d038e287853e81bf17c42f285eb07ea0e9406382bc81a7000484f9698818f031c06940dd8a1e156a069c3af29cd031e20395848153000c5e08bb306762e8204dc0031eae3a1471f830b1e5d025e0018dcc8127000c786404f8a160e0c3b595e3026226fc027886310ca1aec36186171072069c3fc964d0232047416e87f30152031c3ea87a7104e24b406f864b0a65023e0018c8081131b74a7a87b2810b000c787407b8006388a006ce950a160e04af1800d2cc501ce10d819480df000c16740698006440a02fd49b0299012e0018e9a807f000c04b4037800633ea019c00300d100a61ff8092800b))) (q (ReplayFast.packedGroup 6 0x52408a413d80c20e040ac81450a3e001c49e810517a502a6030815901520452030c11507020eec43192d1178e04f4030415982b236fa0a2c145001a1dcc08a41678776218c3b581a70a1622c443287f925a209c4b524159a68605120a4c54b1da105160708ed2809f270402740e1978e0514070850b258a357a0a2c1451da103860a28ed1070605240708159001a148446582a71b7d05260a4814517a603845ee8115263227a45e44149822a05240cc8b4c8293052472c814517a603845ee866b1d9e034c158834116b905265cd8397028a2f4c1c1825e828b0384766825b022903863b6811502922f1c1c083bb1522059c636886310ca1484b6e92d1259a051448687970f2a4b5c0c492c500c23ed40be86490c8e036406b8ed1017e041c0708f910f721a9c30d8552831f1d8c40a876682d3148496892cd14321e54a9081350df614540044049acb201220b3c7f9131105666368149833204520a2c115259a4b441d984d70a1614247688ec7027a3b4c0a287951d9e1bec38087030012396429184750a2a42b40b38c6c827b135c08a813d033231b209ed571268636fa030c8650ff2143c3bb8fb5027a0e6c0a48ed3118a1dec636832500c1052643287f91f6a04f4a96800d017602fc347838102fa2a4443192cd0766051476795210012019c0158c6c80cf1db496692d10702578450c92f92ade5b743358067020e1bf432381490f6a0b1c070414583320e042a68145044258947098fad1d8d05161c083b30a1e05143d986dd29ea11d400483bb10c607d46364145870204f41dd930502d1050e271972c8243148c3a541118eee19e4088825b0009044608886310c5607a48bd411182b204447a881ad11421394a4d814d0baa0682088c1930222048436d81a0824305640c986a108b215bca32878509c2139427f8213024a0dec22b80d5257904460ac819303a2143c0f087b30aae0fa4272861304a60db408882b7022a067480e822f0ae904463d9855703c20fa40ac81d109ca184c129836706da143c109812509fe157c0c986a108b2033c38482d904d20ad40eb87670e52065c088814311ce05ac101832e822304440a28121031e036c0f2414582ea05140d181d3011a1474ab64111822204840f74143a26e44c48979133043210640a141e182b2064c33041d182b20cfc99c416982d205fa0c9c1ad02b2178434f85d50bda05340e882b703260dcc287861309da14fa0e8c5e10baa06b40a681592af25bf415683bf09ca1d74198836d0c2506b636782d109c61e120c9c2b7074e094c30984e50f0a4ce43ae835d2bd9056634a876927521b6c1fc413d83a2357a030cecf1da236fc08a850f07020ecc1dd88cb000e219426b8521001221149628ed31abe01841cd81ab087e4ce43c48e591d8e18bc0d682eb1c2502a60cc8ed1070246044318bc718da4b4406d8007030a197c09d406f93720046285851f07061dacb5283bb1a2620748bf886310ca185c96881a70ff2062480a813d0272029c01d80110aa21ed43d7800704922164416885b0d520b74415406987da21441f5401d87025a647c886b70c2a206c9b781172a120e4a001c0031c4e1b1477e8fad0ff221947a740038336000a002c21b0426003405480050566007200fc04b06fa01ea00ec0a9001a084c10d8033000a00dc025807b0d6a079c28888a0800b00dc00282b70cca00cc03d8069021e04940b28205009604ac1da81f10d6a218c432861503ce4b343fc87b30fe2021426b94fa800b00cc3b78395055a09a4ab28733032e0efc00281ff0402007400f85610abe0952002c125019e001489f81e10409001603780db000a07848a3912b042e08641a2954921a645340c985eb2d0d0016002820680d301a41c38194815302a4a20800c8153084c006821b02b200cc14581e70a1202a4102828100f50a2e0cb9019005600cc06885ed26e90a063fc8cb8844f0df406184d8843f00ac0ce40f5806603d210ac55907a107e60068d010c3e32da0f5c02b001107460618bc6836f030c6a741af87d24dac34b41738a1a4f5a00dc01b069e19f433f92a082531db43b581288057066401541698a123b1a015c02b02b3065c025402b84ca065c015826102b214b41c083b910ca1fe4a8c816882db0ee443287f902d302a428481e68283135c96240a9870205f403d812103cd00ae0cc80a9007e4c4c0ac895b00550496061816481eb06540ee9319039900f67df803d07d500ae0cc80a902b227b4a798197024a17b42f0802b01ea1adc3b1871b028100aea798197024a17b40b4802b056d05a6a7981970bda17840ac89ed0d9e050627782b6824b02a40cc815913da065c9d48769024a06bc36d814d07f257cc1af87e1267104963b486b701eb0494019850901ea06548bf8180824b077431481da81eb14247d687f910ca012c4c7917f03f102a60cc88e329e603d498980a903a2044e2f58467021502a60cc811329e6238c0cb82150702087c09281590a5a089c0a081eb275623ec37d81b70152263c1618280828353cc471819901ea087c0928197042a05044bc81b702da250444f8168828306642848197042a05048cf89d281eb065c10a8381043e04940ac852d17ba19343ed84d70776218c43292cd10721fe43c9817f02fa1bec05c811727561af40b981eb044e048418981b702d20af411a881b01ea) (q (ReplayFast.packedGroup 6 0x1fc5f08bd91372147c09f8b75020a5bc45c481172ce6031a0abc0d1169e0ecc1098e950ef209cc5eb404f81522ef4027815706b22f5a0abc213009e03445a780a9177a22c45f0889310c605a45f1800f17b226ac0ff404f81522ef45ef80d1169e084c0278be30e5a01fc5d6881117b1013e068804f17c22ef45ef8111169e055c14b89cb17ae1bec9e3415781a22d3c2908bbd17ba0df43ed8b89068e0cec5af8bad0546215c5ba404f97be03445a7815717c602a45de804f17ba21b497c86fb01a61d9c1a385ed16bd013e5de804f13722dd2027cbbd01a22d3c1c48257009e236a0abc0d1169e084c396807f175a2f64408815682eb40645a78091042605d43e58be082eb40645a78213012228845c49719177a05d45ef807f02c61dac3a38b75030e03544c04187853e52ba0bac21306863a545eb89610b5e2f620b6d1e9094a4a520abc19b177904961d98213175a055c0928be3001e2f5c1768b9d03760ebc15d415791da21941098be10ff6054e2a58bd6824b096c10940d18332084a048c4692e32509a003c091032e001a048c1970122099401580d0810b50ec0424091832e049412381110122099a092c265003e084c12381110252588c092821b02ae0ea428590150fee1fe441c8865230204cc0b081c5030d03d628e84b4813719e40a9800504ca06740ec809b02ea0654103918110c64b3401590890011026e10981530cf200143bb80f50cf2054c002877704ca06740ec809b2632078c07f81ea82a706740a9816d039207aa0b6c265003e054c130816c82a70994109811102a614240ef8195258a02440de415383b6077428592c50122054a0efc265003e3eb43fc88650776084c08880f483b35c64af541d1840a00320e6c5e9047616340c04061a48601848844181830207d403092708303446c0f49112821304246a7412d8a123a5a04ac593012a26d2091c5232d260702084c0671ae501ae03588d4812f025c93a82012225025e0a380612241024604882650436001c01580090702055c1dd8865025601ec61c89c10b550246048809704260a9c01f4091811e086c0038213078604aa043d6f30482021c43240078096001c109826504c202441de8865012e0214113807a81234ddc0ce4087871e1dac3fc890d105a593480a92eb2a0a00ec08481230d72021a003c1d1000e073403f81d90e4609940ca819d0e224d4ca728157163e04cc06a864503be0a2441d89c104d1001e1c081d10e4601fc10982650012024410e81811e9e001c431812d10724d4ca728b1f01aa54ba048c07f00120994a5f8723033a4d4ca728157163e035432281df0a160e041dd917f10c6219441c87f90512593404882e304d107460e8821284bb06cc01f40bb84ba07d488d81e52519021602580bb0109017e178805e84db148c968826d2bc102f605e84a50942477a13ec667142d09d68af81f122c9097689181f12235079e2438757266107260e484bd03b900b63788657005902c605893228353446c250912880d701ac670870d1a3905960a181c0817702ec458826500f502ee0338213007e086c33c8005076602ec095826500f6084c3a280d11126218c968802b011e5a241538096817706a48cb8009097a079a033c16518d2219448680671aee0ecc1c080bb06860d246a08d3303320eac9c58c23037600246ba950702cd02ee05d8c2316ea05940338d77070209746ba850f2686348c0038d6d001e1ac410c8d6a84bb2dd40b2838118d2219448687f92612541c4df901502ce34cc6b586b711e2256205dc19902c9019e634886300ce4b34a908d6d02ca0ecc01581691845019e6348d6b16ea0594284838113b6218c43292cd0ff254847da817d1ada02fc05d852300ce06646114067a59a548429088cb25f255bc033848f0dfe0972139c16910c509c674f81b91c0d09a62b884a304f906ce01b80a98336084a01bc26905660ad40cd803302ca00dc03d81b3070a5c640958125032e02a40474269833609a212fc20504bd01261d3804884bf052c345425588a610520bcc381000d05de0bc81770ac5094e026806880cb01341f5850d00c90876b13821c84934a540f4927e80c3106c030422f88320182046c08d00c1022e045806084331324030420588be0182101c41700c10806210806083ff130c03041f7897601820fac40f00c107c6206806083df102403041e9880601820f2c42500c1078620f8060829717140304149829605220ebc58f03ed039634680e483a709d413241bb837609920a2c1452ce106e62a682648043142c01041ad871e19da0cfc37d09b1063e285842282e7142c2b4400b8d06002c7e241638012067c09d41478826018203fc939035a01fcac983690ee21c8443981731ff2051c0b18e071d424c6474b41639ff2051cac8800d0d6e01fcac983690ee21c844398173126e1cb40d6852b02de058c0c780df0b1613fc29e806107d245fc0dc8ba717d625045dc407f805601fa0e8c111007d06b6139826483470024abc813a83271c6c4f0415988ca243c3584149a3c2129494540cd819a10e403041458a1e099209ec43704fe0182070c57500c303840308e8c822b0e2c061868f2aae135c469883081c3066c08a40a98af22a0a030c0e11da604540cc80a91d9e01841c083bb10ca0ecc636813d001205140a480711d8d05260308ed0828b) (ReplayFast.packedGroup 6 0x784060406d80da07bc0a3926a80db031c9394069833a07a4117928c8087026404e8069005e0514021406982de27da021c0a1003a02cc11d809d02e201a404c820902de08d44fb802f014a06740f4822f249647848dd922f2422041c0368042833b49c40f89276828b0a8c39d40c783d24a02060c1f1045e49a202dc0c111320304063815300ea016c0d881cb0b6a437400896e7028a06720d8c05b0182054c08f8131036212cc256816f08f61bbc17f81d1046e17ea0e8c11f095a11ec439854e836304c42da80110bea067605081b10861016e060815300ea047c0ce805b01c2050c27284ad060215742d68a1c80b7067406080c702a6016c0e585b5060217e411b82fe8397047c0e5405b833a047c2eb805b02de10c40d881cb828612b20d8c301240903060b5816480eb03040d881cb020a075403a81d100f6495474f40c18182002a0e8c1c7006613cc1ee40758396047c03a80e303b5030608f80e303aa06c40e5861503b601d40e8925501823c6a03ac07503b1076e2c480e50c72182c18441d9ad3e05bc09e41c7823e0044256407588f613cc0ea80750362072c08f8309286607640b7804f0142071c04741d9886e177c2fe407580ea04aa0eac1b10396047c0a980e31ed5073607f810518c506c607f811f01c606c4643807f023e038c0d88f1f0362047c071810503b2218c6348ea0836307540e68615071e142c7c8834b0362242a0ecd2cd2ade06c632281b083ab01fc082861501823a8a0e6c10501fe318c30a80c08397072c0b78164837711d40dd41cb8392072c0a9936a8397047c21b868d24420382030c061028e080488341c9832e025a0e3c5890445048e00884b2800b048c00241c5a67600120e0d465000906f6129800482cb0594002402d805a0012032c065000906eea2c8004816302c400241b184da00120d5d463000906963cf800482d305a4002415982b200120b1c1630009050e0a1800480d301a4002419d8b9600120cdc96900090666142800481cf039c002400f801e001206fc0df0009038e071800481d703ac00240dd81ba00120cbc6890009065626d8004830f1cd40024175918a00120b9c54b00090586308800482bf11ac002415793d200120a9c5af0009053e4d58004826725ec00241318f960012095d6fb000904a681a8004824b06ac002412187e2001208fc5230009046e292800482231434002410f8a4e0012082c19b000903fe0cc800481ef11a400240e18a7e0012054c53d0009026e287800481233a7c10c8e96811f19c4002408588ca001203dc1d10015012e21a80e0807f1ac40024037a3ae128c92940338bf607342f9401f8bee001e022858b0ec50016109803f006e012c00f8261007e19e40ce8007000a0ef443287f90109007e0259427012204ac03d801f013600fc33c8005070600cc08783b510ca24343fc8111011e04ec07f8c39127e1c2c383823d28763e4412692ea811f00ac047409b800e0672048c03f0136159401f9019003e00fc088807f027619e400283830066043c1da886325a2026c0489491011d024601f811100fe04ec0ea80910a3e062c06a8224803f00fc04d84d30dca007c2f687670d6e27540888679055606740038337000a04a428582b122fe00fc33c80050a1606540fe8133034a058203dc03300f5013e2c98210807b1dd41ba837706c6104417d401d82be02a40cd82830e6e031c23480f7009e041408d82bb057a00f407081710952190c00e80a68237066c234853d0a520aec1cd9533267226bc35589e0820b057c05480c708d203dc027819b0a7a0a0c082862d0236033c07482bf05ae038208dc1050152031c07b805d0a7a057c39b852900920e6c13d933909621cbc4d7410582be02a4063846901ee013c141819b020a033c07482bf05ae00f4070410580ba012406380a9050611a407b815f009e190c05380bb02e2007207bc0a9018e11a40af873712e21ca475c87630b1608c42fb40d3824202a2068c0f70015031e05481430152057c0e040a98426097410f404f8bf60734027401d81521d4c0f89253003a470a054d25f03ce471a053d29303e24a92043d29303d249f2027c011038e17ca00ec487266100462fd81cd2635002e00580a91779002e0688b4f002214841c0804f173a084c0058be1073206e45ef866b175a00741a68b5f021a0f1c5eb8b890a121f6cb12817d17ba045ca96948326762dd40d8814e803b00440688b4f009e2e740058be103722f7c3358bad0a420e041d989430426560445983b920a61bec5ec886325a24b340b48bd70a121f5c098811f014e267c3578b88801703445a780110a420e044a182130a16021c5ef80c7175a5bd4b428bd925d61adc06980eb17ba2f5c00e87d70262598c08f811b001500760278b9d01a22d3c00880c7175a05cc5ba83812d0a142c1a0906116be1fdc00e40d381a6134c1a08b5e818f00441c080d1169e013c0e58b9c810f00440688b4f009e2e743358157175a0d345af83c70fbe2e240438b7480232f8c0638011124a2f72008c21317c6031c3968bdf009e2e741d581bb17c20c140688b4f13722dd43ef8b5f069a04140088bd8818f2f8c0278b9d01a22d3c1098bad018e2f7c1a1896117b204145f081d326761b5c13c8124820b0e041dc886504263a540a940c782ea2f740278b9d01a22d3c4a182130372)))) (q (q (ReplayFast.packedGroup 6 0x353c63180430016000c00696dd1b72039c01f806109ce5bd40248e4c8087004c29b804182de060201dcea101fe318c74f809900c2039c0758090807318546dc8d4f001609040db838b04c620dc9608115012d00de9b6805e805b05bc0094029810a054a00cc14f0027004c00c8068802700dc07b80190052010c0308039005a08cc00c80370052010c030803901ee00443ae8087005a08e410480128073006412484a102d900de00c80290006010c030807b0e5500660148065005200dc104949300f21ea422a8018806f00a4aea80a9011e068c026940f0f520fb42cb80a72836004e00981f703fe128c01b9237060e485a014c045017600a40c08013094601844ad81bf2c0d00a607b8013002a060402b80592386485c01c8105001205b40088029036900e6009812309660e7c014c75d041201049494015a81e0602009c01323da021400a91f103e247a200ac01323da0054216845523ba07a48f44015802647b404290f103ea47a2009c01523ba00ec001801523ba004c22c813d23e2053c027806b23e5004e00981e123e1005600a80138006004c0064015802a47c48eb824502e2468a00ad0f10072080c1e98459002a44f400580f922ea521c9d291cd2346161406694e327be21ec8e887d300c60834014403b88b2046c07084550b1a04848788053227a005607d800a802719e405e91f30cfa47d403d814f007647742c6923102b20054009829b016500ee33c807b017a47cc33e91f507a615fc00580bf0ba647a40ac817123a202bc8d193b9007644f205fc459039102f622c811b01c2139404d80e5028902c6356859709fa12341f740a58d6e04aa049c09301e501ce08880728147046c0cd409daa92289a04bc0ff18c501de001800c80d71a040064033981e231c681402d885a16d401985f6800b0044063951a8007000c00281570225000e07f800508ce01ac098802d190e00b4002846700d604c478d8077005a01ac087800508ce057c09889990006002c0bc84bd1bb901de001802d000a01ac087815f08ce04c40828ec3097a3ab2016c06b005a01dc002810f02be000c08284bd1d2d00b60018097070602041c18003012e147c002806b021e057c4cc800b1dfa3744a3995711ae6201496887f910c659347d681171c4e0e5c1588cff0fa239b407e802c812f0014035810f02be03fc63e81cd00e23212035c0ff020a01ac631809700d600140828003013a0694750409d9d460266285838f0ed6147c380825929f25484a86891b12421fe427c880b035a062204bc06b00ef041474f406b800a06941c08003001601dc04b80f50cf201aa04bc3811e3a000c03b8f1f010301c40b3407781fe000c005867919120e0428e826b132a32b403b850b230230e412b881d22fe218c38587070afa4b343cc879680ef32b4b188c2880d70e041dd8863259a4b4428f96a5291604e4253806b1e36548478f406b87020eec432890d0ff21f0c431876b0a1645fca1d90151f22069c26f857d017e063430088d90c45000e0018061820a0022023c111025e53b2002c0f7000a011c0b2806d008e001407f85ed035609f404e4047827a025c0ab936c800b041403080a5027a0134002804700060fb42cb82b101324ada002c047000a01ac11d827503de07848b0406b80d6457c0fa90d680d708040f790d480c3011c036823b012d011e035809702de01840018009008e051c060404780d601b4001804680d70184001800900d604f402683ed014601dc0ce808081330674222408183c20522030c06100d604f4032c17102860192035c06b26e10186001800900da025c0b780bd008f16d40ce85f8800b001402380af0161001604b94b30279000e04c808100c20644001936d000a03fc1f589992a921114b56879b02510016040809900c20fa40c8936d0006001400e84850889000e0ab809901021ea4002836b26da06447df94d326d60704069811f256e04ccb569347000504ce86c81e522d1047e9b594d30f52024cb5640d38102007404c83e9000a12149b5936d01ee00ac35080d30c8a04d4642953d1e39026604780f70102025a030c0f702a50016040815701ee023c00284d30bda06440664005811e020407b8157000a033402fc1910ed1001609984e301020074002810501ee08a404784e500ea00ac0ab811f0bc24db402f86950e36064cb1f812902d61d8c35b806113d64404153954880c303dc03081b10416026474b41b199ca333c66b894119ed0206233808f086206c42f1846702a603fc91881ab010202720d8c08f2bfd067610a89252abd0596026836b281e32941f6414582361132079c2bf0b3e0af2040c6672a91017e34a85ed0102017c15b4045808a446c0f79120808b08040fa9286806715540228032818f16cc01940c582360382060c0c10942128c8ed40c192764762059c0ff01e5029634a809da44204ca04cc347068237fa035c5b503661a7c0a19395001201ac04c80bd250a07d40b7911e813301ac2da814703de08049378455223101ae0d985b50d3e050c9ca80090b66546c2ec85d50b6e01ac25092870402446a035c00902de0cd4134806b018a0d341a08e6c810305341078080811f010c0b881bd02de010c2148164803f03dc00f85fa8087010c047816f00865a7c271811f085a0382021c16f2d3e138c259804300d204cc1cf406d80da) (q (ReplayFast.packedGroup 6 0x60068085002605bc0b58015000200dc0c04001810a060408d800b00060214036800d07660024009805d01521ea40168007298e503c01880170b92000405886dd09161d74220843d088650540d4814d019602342db85dd0126017a000c30500261d8c0128001065a082403981f5220a43ac87d912705ca2062039d21729de4a4a036cf8b03ea425a00ac085002605bc00a816b262601b401b87a911f625b4039812b03da0e0435b8e2b1bfa38a4623968525d501b60428180802b0214009807f1eaa005c00a802c80d7002c78e96dd1ba1018e6438a191e3d010604d803f00c601040094065800602140328153011e0272034c6e727d2046ca248003002201a2016c02d01750196042807c80c7026c0d7405f800607e202cc08502a1015e042822c80ab02143a7404f885e01b2023c477008d0036082800c8097000c15f404989ba0152012c003004900f60db800a8077004c0b790db03ea458a01cc013026a002c01793431aee03fc64481410e3100be00182ba805719d4228401f826a1bec252839d00110036010800d001f046c071400d80563934007806101fe318c28f800300160034672845900420214046956d207236e406a83a7005e00e400f85b30b6e03ca01cc06926ea00da017c00f00c207fc74f402b80563a8c007806101fe5bd4631402b801e018407f8c630a3e00346728459001600ac1d78db9010a0234ab6402b8042000c0ca82be801f00840158ea3001e01fc8cb8e971d3e39341768e070732074c0e286d702ea09e401c402b810a0034672802100060074726802b03720664703808f1d2e0094161833d1b1900ae0158c630a4200ba006c021010a00340158c63000a3a8c290803a800b000c007807f000a023c0b0804a80770214006802b18c60074726845900160084534876d007606e40cc8e071d2e04b41c382c31f5a1fdc3fe92d10fe61f8c0c5818901b2035c09a813713da03746a781b70486040c04587af10b22224237969e80770214006802b18c600be00e8e4d1d3e1c0c97c892110160624014c1350025003603080ff18c6147c0308003010a1164010809b00523a8c0068e9f0372381c0178e4d122e3a5c04482210f664f1c23b822b0e8500be010809b005e23bc7a880dd0c5e17740d0402f801600840dc8e07070e116404d8003036e244406a80db1b720e9c0f981fb100a1fe47d6817b1d2e045c3a680950f65003600580210136000c00695212dba5bd44908db91c9a202c0fd40298016008400193431b72036c48881b7024a0c947268005004203fc63180291d2e245c25e82708053008407f8c632922201c42588a91c0e240c9ba8e9e80430124042800b1d42142c1c78057007a008424b86b725d6244c960817f0172044424984f3105201640248003001a50c46a780cd0142158c04f806b016d0086014806100ae00f42408003001a002c75094311a9e00ec74f838f0a1603fc631851f005e393443c805f1c0e00840328ce4805f00a4030803d0222018c07f8c630a3e01241f183e1005e3a8c0878ea10016049c027806b08a6095413784770cea063cb1d8db880d7000c07782bc80c702140244029809200a401e405980ae012401e805902a6109c0dd405980b2393402b803d0902000c006800b1d4250c46a7803b1d3e0e3c285806100c603fc63188790a3e381c0108065838658e2031c0591c9a339404b805f80763a7c1a28705007a0444001800d00163a84a188d4f005e3a8c43c813f292234647038805100e0b041cb818f109613dc18f86c91b71016602b803d007600bc751810f000603fc1d589b318c6214c030851f009e47f491485f480af00f401d8e9f1d42045c09796530d7e381a027c0ff18c60124001800d00163a84a188d4f00763a7c3ef80a11c0e09449844049807a000c01d8e9f005e3a8c087804900225124026c1ff00c101260ff8061011e02ea01ec03b0122002c750850b071e00ec74f8e972a0a244c960817f01724c647038b03022e000c00694311a9e00bc751810f007a075c0248e4d07561f7c6864049807a03fc6318ea100763a7c74b950512164b4498c8e0729220184042805a807b03fc6318003001a002c75094311a9e3a5c98c8e07072e00ec74f950512164b445818117007a54fc726949100c2023c021c085086d00f60058ea10a160e3c01d8e9f1d2e541448992c102fe02e498c8e071606045c001800d2862353c7b5859d000600ec7b5800b1d42142c1c78e9f1d2e541448992c102fe02e400694311a9e4c647038397005e3a8c3b88ce527f2073c9aa933d057a0ebc97a96a902ee0a5472d403b812e002c750850b071e00bc7518f551c9a01fc0309491100a24343be86b70a3e04fcb78811700060034a188d4f0ed21d8c00380df00021c7c2fb89c11036381a017c00b1d420e3c285876b0006003453480ff18c650c4b6e8d4f1b7200ec02180eb00c25bd472682a3074e00f4703804d0fee242c7a0817d0efa045c35b82e300920554017404d8a424b44966844b2bc228643ca956f0156181c3e280b4805f049c2e4824b071e142c3fb890b02fe1dfc05c861504ee03a4336835d02b608fc1f3802e80930444290838f0a161dac24b84930d6e11bcb2992eb0232047448592d1259a222422595e12ade02b4302815c807b00f4024404380163a8407f8e972632381c001800d2862) (ReplayFast.packedGroup 5 0xfc001800f0f5600440028162802300a4a4540038002004c00181ff0275000e009800f0006092c3f58675075e004406a82a305424d344e440118036004403d8c6910d21f8c02e80830175000e00987ab000600a40c280151ba600040388dc88007006c0014013801e060c04280130276023c0a980750086065c513824f0b1a15743f5954900a9004e00787ab010a52bc06a802b00021eac01b83810102374a007c7a525a2003c50c95e1026a03540ac8012801f000400c801f03063c04013800f097a04ea007c00f00c9009e00082191e01006600d801f0f4a4b440a78019026a522c09d800388ea023c00180ba803f0004013802f07661e949688169115238ac00f8e7105060184a4581350031007e00d800107020ee443387bd10d21efc432884500ee1e941cd83b30df20b0c030847502a602140a5800b01e2185435b80690eb60ba400f9662805f00041d9834306921e940b48e71021a38aa013c39b0081008e00d808f00b6010a00dc7450001003e01f808502b20a6c910400181fe00040078e6d001a006c1d98c6910c6219496894910012100478e80051e3605cc0648efc800b026c01f8004801f0004642800d001e0c1400080770766008c78d83830776218c03780092716100478e4023801e000403b800d0732061c78e806b0766008c0398108801f0c14000800d00ee0ecc007801b1c4e0df41dd886310ca4b4496687f91f5a3bf40138f1b024a3c7450c801f25f1009e1d9806f02e6002200dc0011909003e0008c85000200341d981091c4e5bcc43292b7033e37449a180731e390006000801b004e013c00683b300ee000400d8027002603140a180a3001e037c017872b0012023c0cb402f89fe0ecc1c0969f0776002443287f9005e5a940688fb4805f0e041dd88651912321c63e851d01ea1c1c385881d0c2e11c402488e0804f004c06280270bca06fc0904027814606fcb5a8768803700040a180a3001a01dc0b7816b008a021ca688079003601fc01785f100da4e5401386fb006500be051810a8037028ca688135001e0ecc004804b0ed24ea400d85972d6a1bdc20580532d7e00ba025c0c501465344022800f076617c406f85e500c6048492c9121238a4864029804b042e0b7cb5f8cce80f30314007859300f24882043c00102de0722031c4ff07020eec43192d1259a522c0318c89103a14744b140038006071a03dc00300f5002e12f800a80fb03b400540118006004203cc003286d01ce001885680930124005406d82365a4a02fd2c500150176080800a806f59240054031a862002a016c0d70015009606c800a802f030c005401581b6002a003c1030015))) (q (ReplayFast.packedGroup 3 0x243ca84d710ce1ef443287f91092003403b8645070205f4007808500ae016409a8c590046229c623400f8002000c08b801d029631641a196f90eb6029463e400d98d2000c43192cd0f263222005c7011911001e000800702a60132003c001000603fc10c8c7c8007000c0068105019e001c01e803a800f00e400d80010eda01ec1c087a518d24b4496681a710ca21a403b81092bc22864ab792f90ff21f8c3df801700fa00b401281070c8e192437e8007001600d430e400d800606940078105010a054c010801b00ee0424018800c801f053c09d81051f920084000808100ce003677f850900bd000e00680030136) (q (ReplayFast.packedGroup 2 0x460828001001202140ff400f8002026c01f81fe801b000c6434005801600148cb800100060e04006834309a221946438e9502e631f2006c00318b1002e0008105001e003400580090e061bec0018fb918b1003e0018c8880170004001800b001b000c0828c63000632246348001020a000c43192cd2a42) (ReplayFast.packedGroup 1 0x1fe000c0828c630002000c08280050022001c0058009001e00344588c470a1645fc03882870d6e31f408b8047092e5a0c1f080510289)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39782 : (runProg 6 (evenMask 217) (s39782,get4 s39782 0) p39782).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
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
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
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
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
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
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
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
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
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
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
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
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3947 := (m.poolC true [41] [16, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4393 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4665 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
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
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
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
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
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
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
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
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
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
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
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
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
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
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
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
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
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
  have Z6027 := (m.poolC false [3, 63] [60] 0 0 (by decide))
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
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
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
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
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
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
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
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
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
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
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
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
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
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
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
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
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
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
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
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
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
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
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
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h24 h31 h38 h44 h64 h72 h76 h80 h88 h92 h99 h102 h103 h108 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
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
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s39782 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3458,Z6256,(R u1 Z3 1)⟩,⟨Z984,Z4376,(R (R Z7500 u64 64) u128 128),Z984⟩,⟨Z1819,(R Z4901 u72 72),Z1819,Z1819⟩,⟨(R u49 Z2687 49),Z5593,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R Z139 u99 99),Z3645,(R (R Z6567 u64 64) u128 128),(R Z139 u99 99)⟩,⟨Z1167,Z4535,(R Z7770 u99 99),Z1167⟩,⟨Z2136,(R (R Z5280 u38 38) u102 102),Z2136,Z2136⟩,⟨Z2852,Z5699,Z2852,Z2852⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3856,(R Z6809 u99 99),(R (R Z378 u16 16) u24 24)⟩,⟨Z1358,Z4670,Z1358,Z1358⟩,⟨(R u45 Z2330 45),(R (R Z5388 u38 38) u102 102),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3005,(R (R Z5801 u38 38) u102 102),Z3005,Z3005⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),(R (R Z4220 u38 38) u102 102),(R Z7098 u99 99),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u29 (R u14 Z1503 14) 29),(R Z4812 u72 72),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u49 Z2530 49),Z5492,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3183,Z6010,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3508,Z6386,(R u65 Z26 65)⟩,⟨(R Z1011 u24 24),Z4416,(R (R Z7579 u92 92) u99 99),(R Z1011 u24 24)⟩,⟨(R u44 Z1836 44),Z5212,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2752,(R (R Z5619 u38 38) u102 102),Z2752,Z2752⟩⟩,⟨⟨(R u76 Z187 76),Z3733,Z6612,(R u76 Z187 76)⟩,⟨Z1200,Z4566,(R (R Z7836 u64 64) u128 128),Z1200⟩,⟨(R u44 Z2197 44),Z5304,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R Z2887 u128 128),(R (R Z5723 u38 38) u102 102),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R u14 Z478 14),Z3885,(R (R Z6862 u64 64) u128 128),(R u14 Z478 14)⟩,⟨(R Z1386 u31 31),Z4702,(R Z1386 u31 31),(R Z1386 u31 31)⟩,⟨(R u45 Z2398 45),Z5419,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3031,Z5839,Z3031,Z3031⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4248,(R (R Z7172 u64 64) u128 128),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1581 93),(R Z4833 u72 72),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2577 49),(R (R Z5512 u38 38) u102 102),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨(R Z3260 u128 128),Z6078,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3559,Z6444,(R u1 Z43 1)⟩,⟨(R u29 Z1044 29),Z4462,(R (R Z7688 u92 92) u99 99),(R u29 Z1044 29)⟩,⟨(R u103 Z2006 103),Z5234,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨(R Z2785 u102 102),Z5647,(R Z2785 u102 102),(R Z2785 u102 102)⟩⟩,⟨⟨Z259,Z3774,(R (R Z6688 u64 64) u128 128),Z259⟩,⟨Z1254,(R (R Z4601 u38 38) u102 102),Z1254,Z1254⟩,⟨(R u44 Z2248 44),(R (R Z5331 u38 38) u102 102),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z2962,Z5747,Z2962,Z2962⟩⟩,⟨⟨Z532,(R Z4012 u72 72),(R Z6948 u92 92),Z532⟩,⟨Z1418,Z4730,Z1418,Z1418⟩,⟨(R u49 Z2490 49),(R (R Z5445 u38 38) u102 102),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3050,Z5855,Z3050,Z3050⟩⟩,⟨⟨Z908,Z4296,(R Z7263 u99 99),Z908⟩,⟨(R u88 (R u80 Z1646 80) 88),(R Z4854 u72 72),(R u88 (R u80 Z1646 80) 88),(R u88 (R u80 Z1646 80) 88)⟩,⟨Z2628,Z5544,Z2628,Z2628⟩,⟨Z3337,(R Z6136 u99 99),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3613,(R Z6526 u92 92),(R u1 Z90 1)⟩,⟨(R Z1118 u24 24),Z4502,(R (R (R Z7726 u64 64) u92 92) u128 128),(R Z1118 u24 24)⟩,⟨Z2050,Z5255,Z2050,Z2050⟩,⟨Z2820,Z5669,Z2820,Z2820⟩⟩,⟨⟨(R Z323 u39 39),Z3821,Z6742,(R Z323 u39 39)⟩,⟨Z1322,(R (R Z4619 u38 38) u102 102),Z1322,Z1322⟩,⟨(R u109 Z2313 109),Z5360,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2986,Z5774,Z2986,Z2986⟩⟩,⟨⟨Z550,(R Z4042 u72 72),(R Z7003 u99 99),Z550⟩,⟨(R u93 Z1487 93),(R Z4792 u72 72),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2512 113),Z5466,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R (R Z3100 u92 92) u128 128),Z5954,(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨Z941,(R (R Z4336 u38 38) u102 102),(R Z7364 u99 99),Z941⟩,⟨Z1752,(R (R (R Z4874 u38 38) u72 72) u102 102),Z1752,Z1752⟩,⟨Z2665,Z5572,Z2665,Z2665⟩,⟨Z3393,(R Z6200 u99 99),Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3464,Z6274,(R u1 Z10 1)⟩,⟨Z989,(R (R Z4387 u38 38) u102 102),(R (R (R Z7521 u64 64) u92 92) u128 128),Z989⟩,⟨(R u44 Z1823 44),Z5194,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u113 Z2708 113),Z5601,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z153,Z3661,(R Z6578 u99 99),Z153⟩,⟨(R (R Z1173 u24 24) u31 31),Z4546,(R Z7783 u99 99),(R (R Z1173 u24 24) u31 31)⟩,⟨Z2156,(R (R Z5284 u38 38) u102 102),Z2156,Z2156⟩,⟨(R (R Z2865 u24 24) u64 64),Z5704,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R u1 Z414 1),Z3868,(R Z6831 u92 92),(R u1 Z414 1)⟩,⟨Z1363,Z4682,Z1363,Z1363⟩,⟨(R u45 (R u14 Z2336 14) 45),Z5400,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3012,(R (R Z5805 u38 38) u102 102),Z3012,Z3012⟩⟩,⟨⟨(R (R (R Z747 u13 13) u16 16) u31 31),Z4230,(R (R (R Z7127 u64 64) u92 92) u128 128),(R (R (R Z747 u13 13) u16 16) u31 31)⟩,⟨(R u29 Z1507 29),(R (R (R Z4817 u38 38) u72 72) u102 102),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2549 113),Z5496,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨(R Z3207 u128 128),Z6024,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3519,(R Z6408 u92 92),(R u65 Z30 65)⟩,⟨(R u88 Z1016 88),Z4430,(R Z7588 u99 99),(R u88 Z1016 88)⟩,⟨Z1857,Z5219,Z1857,Z1857⟩,⟨(R Z2760 u38 38),(R (R Z5623 u38 38) u102 102),(R Z2760 u38 38),(R Z2760 u38 38)⟩⟩,⟨⟨(R u1 Z200 1),Z3756,Z6654,(R u1 Z200 1)⟩,⟨(R u88 Z1232 88),Z4576,(R (R Z7845 u64 64) u128 128),(R u88 Z1232 88)⟩,⟨Z2209,Z5308,Z2209,Z2209⟩,⟨(R u49 Z2913 49),Z5734,(R u49 Z2913 49),(R u49 Z2913 49)⟩⟩,⟨⟨Z495,Z3963,(R (R Z6883 u64 64) u128 128),Z495⟩,⟨Z1403,Z4710,Z1403,Z1403⟩,⟨(R u109 (R u103 Z2419 103) 109),Z5426,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3035,Z5843,Z3035,Z3035⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4260,(R Z7216 u92 92),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1591 93),(R Z4837 u72 72),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2587 49),Z5520,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3318,Z6086,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3572,(R Z6496 u92 92),(R u65 Z63 65)⟩,⟨Z1065,Z4470,(R (R Z7697 u92 92) u99 99),Z1065⟩,⟨(R u103 Z2013 103),Z5240,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2792,Z5651,Z2792,Z2792⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z3795,(R (R Z6700 u64 64) u128 128),(R (R Z294 u72 72) u78 78)⟩,⟨(R u93 Z1281 93),(R (R Z4605 u38 38) u102 102),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u44 Z2256 44),Z5337,(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨Z2969,(R (R Z5755 u38 38) u102 102),Z2969,Z2969⟩⟩,⟨⟨(R Z536 u12 12),(R (R (R Z4016 u38 38) u72 72) u102 102),Z6961,(R Z536 u12 12)⟩,⟨Z1426,(R Z4771 u72 72),Z1426,Z1426⟩,⟨(R u49 Z2496 49),Z5450,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R u44 Z3055 44),Z5861,(R u44 Z3055 44),(R u44 Z3055 44)⟩⟩,⟨⟨Z923,Z4306,(R (R Z7291 u64 64) u128 128),Z923⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z4861 u72 72),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2647,(R (R Z5552 u38 38) u102 102),Z2647,Z2647⟩,⟨Z3347,Z6150,Z3347,Z3347⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3617,(R (R (R Z6532 u64 64) u92 92) u128 128),(R u1 Z100 1)⟩,⟨(R u88 Z1124 88),(R (R Z4517 u38 38) u102 102),(R Z7733 u99 99),(R u88 Z1124 88)⟩,⟨(R u103 Z2064 103),Z5263,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R u103 Z2827 103),(R (R Z5675 u38 38) u102 102),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u103 Z342 103),Z3827,(R Z6753 u92 92),(R u103 Z342 103)⟩,⟨Z1329,Z4652,Z1329,Z1329⟩,⟨(R u109 Z2317 109),(R (R Z5373 u38 38) u102 102),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z2990,Z5778,Z2990,Z2990⟩⟩,⟨⟨Z564,(R Z4048 u72 72),Z7024,Z564⟩,⟨(R u93 Z1491 93),(R Z4798 u72 72),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2516 113),Z5471,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R (R (R Z3104 u92 92) u108 108) u128 128),Z5968,(R (R (R Z3104 u92 92) u108 108) u128 128),(R (R (R Z3104 u92 92) u108 108) u128 128)⟩⟩,⟨⟨Z954,Z4346,(R (R (R Z7369 u64 64) u99 99) u128 128),Z954⟩,⟨(R Z1759 u102 102),(R Z4886 u72 72),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2670,Z5577,Z2670,Z2670⟩,⟨Z3412,Z6216,Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3489,(R (R Z6292 u64 64) u128 128),(R u1 Z18 1)⟩,⟨Z997,Z4396,(R Z7533 u99 99),Z997⟩,⟨Z1828,Z5201,Z1828,Z1828⟩,⟨(R u113 Z2720 113),Z5606,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z164,Z3689,(R Z6586 u99 99),Z164⟩,⟨(R u88 Z1179 88),(R (R Z4553 u38 38) u102 102),(R Z7792 u99 99),(R u88 Z1179 88)⟩,⟨(R Z2183 u108 108),Z5295,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u88 Z2870 88),Z5712,(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨(R u65 Z447 65),Z3876,Z6842,(R u65 Z447 65)⟩,⟨Z1374,Z4687,Z1374,Z1374⟩,⟨(R u109 Z2361 109),Z5407,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3020,(R (R Z5809 u38 38) u102 102),Z3020,Z3020⟩⟩,⟨⟨(R u80 Z757 80),Z4238,(R Z7139 u99 99),(R u80 Z757 80)⟩,⟨(R u93 Z1527 93),(R Z4823 u72 72),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2553 113),Z5501,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨(R Z3232 u64 64),Z6030,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨Z35,Z3527,(R Z6416 u99 99),Z35⟩,⟨(R u88 Z1022 88),Z4442,(R Z7600 u99 99),(R u88 Z1022 88)⟩,⟨(R (R Z1866 u99 99) u108 108),Z5225,(R (R Z1866 u99 99) u108 108),(R (R Z1866 u99 99) u108 108)⟩,⟨Z2771,Z5635,Z2771,Z2771⟩⟩,⟨⟨(R u65 Z227 65),Z3762,Z6668,(R u65 Z227 65)⟩,⟨(R u88 Z1240 88),Z4588,(R u88 Z1240 88),(R u88 Z1240 88)⟩,⟨(R Z2238 u108 108),Z5312,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u113 Z2934 113),Z5738,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z505,(R Z3989 u72 72),(R Z6906 u92 92),Z505⟩,⟨(R Z1408 u92 92),Z4716,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z5432,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3042,Z5847,Z3042,Z3042⟩⟩,⟨⟨Z883,Z4276,(R Z7242 u92 92),Z883⟩,⟨(R u93 Z1595 93),(R Z4843 u72 72),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2591 49),Z5527,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3323,Z6104,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3582,(R Z6504 u92 92),(R u65 Z67 65)⟩,⟨(R u93 Z1082 93),Z4486,(R (R Z7703 u92 92) u99 99),(R u93 Z1082 93)⟩,⟨(R u103 (R Z2026 u99 99) 103),Z5244,(R u103 (R Z2026 u99 99) 103),(R u103 (R Z2026 u99 99) 103)⟩,⟨Z2805,Z5658,Z2805,Z2805⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z3810,(R (R Z6712 u64 64) u128 128),(R (R Z298 u78 78) u102 102)⟩,⟨(R u93 Z1293 93),(R (R Z4610 u38 38) u102 102),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u44 (R Z2266 u12 12) 44),Z5345,(R u44 (R Z2266 u12 12) 44),(R u44 (R Z2266 u12 12) 44)⟩,⟨Z2975,(R (R Z5759 u38 38) u102 102),Z2975,Z2975⟩⟩,⟨⟨(R u76 Z541 76),(R Z4024 u72 72),(R Z6982 u92 92),(R u76 Z541 76)⟩,⟨(R Z1438 u12 12),(R Z4777 u72 72),(R Z1438 u12 12),(R Z1438 u12 12)⟩,⟨(R u49 Z2502 49),Z5457,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨(R u44 Z3062 44),Z5865,(R u44 Z3062 44),(R u44 Z3062 44)⟩⟩,⟨⟨Z928,Z4313,(R (R Z7331 u64 64) u128 128),Z928⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z4865 u72 72),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2653,(R (R Z5556 u38 38) u102 102),Z2653,Z2653⟩,⟨Z3357,(R (R Z6168 u64 64) u128 128),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3632,Z6548,(R u1 Z104 1)⟩,⟨(R u88 Z1134 88),Z4525,(R (R (R Z7740 u64 64) u99 99) u128 128),(R u88 Z1134 88)⟩,⟨(R u45 Z2084 45),Z5271,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2831,(R (R Z5679 u38 38) u102 102),Z2831,Z2831⟩⟩,⟨⟨(R u103 Z346 103),Z3843,(R (R Z6778 u64 64) u128 128),(R u103 Z346 103)⟩,⟨Z1343,Z4660,Z1343,Z1343⟩,⟨(R u109 Z2321 109),Z5378,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z2994,Z5785,Z2994,Z2994⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z4196,(R Z7044 u99 99),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u93 Z1495 93),(R Z4802 u72 72),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2521 113),(R (R Z5477 u38 38) u102 102),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z5986 u92 92),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z962,Z4354,(R (R Z7387 u64 64) u128 128),Z962⟩,⟨(R Z1763 u102 102),(R Z4892 u72 72),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2674,Z5582,Z2674,Z2674⟩,⟨Z3425,Z6228,Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3498,(R Z6366 u99 99),(R u65 Z22 65)⟩,⟨Z1004,Z4404,(R (R Z7545 u64 64) u128 128),Z1004⟩,⟨(R u44 Z1832 44),Z5206,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2743,Z5613,Z2743,Z2743⟩⟩,⟨⟨(R u76 Z175 76),Z3726,(R (R (R Z6599 u64 64) u99 99) u128 128),(R u76 Z175 76)⟩,⟨(R u88 Z1183 88),Z4562,(R (R Z7807 u64 64) u128 128),(R u88 Z1183 88)⟩,⟨(R Z2188 u108 108),Z5299,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z2878,(R (R Z5719 u38 38) u102 102),Z2878,Z2878⟩⟩,⟨⟨(R u14 Z465 14),Z3881,(R Z6854 u99 99),(R u14 Z465 14)⟩,⟨(R Z1381 u31 31),Z4697,(R Z1381 u31 31),(R Z1381 u31 31)⟩,⟨(R u45 Z2385 45),Z5411,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3026,(R (R Z5813 u38 38) u102 102),Z3026,Z3026⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z4243,(R Z7143 u99 99),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u93 Z1533 93),(R Z4827 u72 72),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2557 113),Z5505,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3254,Z6052,Z3254,Z3254⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3536,Z6430,(R u1 Z39 1)⟩,⟨Z1031,Z4448,(R (R Z7611 u64 64) u128 128),Z1031⟩,⟨(R Z1870 u108 108),Z5230,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R Z2781 u102 102),Z5643,(R Z2781 u102 102),(R Z2781 u102 102)⟩⟩,⟨⟨Z247,Z3767,Z6676,Z247⟩,⟨(R u88 (R Z1250 u72 72) 88),(R (R Z4597 u38 38) u102 102),(R u88 (R Z1250 u72 72) 88),(R u88 (R Z1250 u72 72) 88)⟩,⟨(R u44 Z2243 44),Z5322,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z2947,Z5743,Z2947,Z2947⟩⟩,⟨⟨Z525,(R Z4002 u72 72),(R (R Z6916 u64 64) u128 128),Z525⟩,⟨Z1412,Z4723,Z1412,Z1412⟩,⟨(R (R Z2459 u16 16) u64 64),Z5440,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3046,Z5851,Z3046,Z3046⟩⟩,⟨⟨Z904,Z4288,(R Z7257 u99 99),Z904⟩,⟨(R (R (R Z1629 u16 16) u31 31) u64 64),(R Z4847 u72 72),(R (R (R Z1629 u16 16) u31 31) u64 64),(R (R (R Z1629 u16 16) u31 31) u64 64)⟩,⟨(R u113 Z2612 113),(R (R Z5533 u38 38) u102 102),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3327,(R Z6126 u92 92),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3591,(R Z6516 u92 92),(R u65 Z71 65)⟩,⟨Z1105,Z4493,(R (R (R Z7711 u64 64) u92 92) u128 128),Z1105⟩,⟨Z2030,(R (R Z5249 u38 38) u102 102),Z2030,Z2030⟩,⟨(R u103 Z2816 103),(R (R Z5663 u38 38) u102 102),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z305,Z3816,Z6728,Z305⟩,⟨Z1310,(R (R Z4615 u38 38) u102 102),Z1310,Z1310⟩,⟨(R u45 Z2300 45),Z5356,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2982,Z5770,Z2982,Z2982⟩⟩,⟨⟨(R u76 Z545 76),(R Z4034 u72 72),(R Z6989 u92 92),(R u76 Z545 76)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u31 31),(R Z4783 u72 72),(R (R u29 (R Z1483 u13 13) 29) u31 31),(R (R u29 (R Z1483 u13 13) 29) u31 31)⟩,⟨(R u113 Z2508 113),Z5461,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R u44 Z3072 44),Z5869,(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩,⟨⟨Z932,Z4330,(R Z7353 u99 99),Z932⟩,⟨(R Z1734 u38 38),(R (R (R Z4870 u38 38) u72 72) u102 102),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2661,Z5567,Z2661,Z2661⟩,⟨Z3380,Z6184,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3639,Z6556,(R u65 Z117 65)⟩,⟨Z1148,Z4530,(R (R Z7762 u64 64) u128 128),Z1148⟩,⟨(R u109 Z2116 109),Z5275,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2840,Z5691,Z2840,Z2840⟩⟩,⟨⟨Z360,Z3852,Z6800,Z360⟩,⟨(R Z1354 u92 92),Z4665,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u109 Z2325 109),(R (R Z5384 u38 38) u102 102),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z2998,(R (R Z5797 u38 38) u102 102),Z2998,Z2998⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4210,(R Z7086 u99 99),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1499 93),(R Z4808 u72 72),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2525 49),Z5488,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3175,(R Z5996 u99 99),Z3175,Z3175⟩⟩,⟨⟨Z971,Z4368,(R Z7490 u92 92),Z971⟩,⟨(R Z1788 u39 39),(R Z4897 u72 72),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2678,Z5587,Z2678,Z2678⟩,⟨Z3452,Z6242,Z3452,Z3452⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3460,(R Z6260 u99 99),(R u1 Z4 1)⟩,⟨Z985,Z4378,(R Z7512 u92 92),Z985⟩,⟨(R u44 Z1820 44),(R Z4902 u72 72),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u49 Z2688 49),Z5594,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z141,Z3647,(R (R Z6568 u64 64) u128 128),Z141⟩,⟨(R (R Z1169 u24 24) u31 31),Z4536,(R Z7772 u99 99),(R (R Z1169 u24 24) u31 31)⟩,⟨(R u44 Z2150 44),(R (R Z5281 u38 38) u102 102),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R (R Z2862 u24 24) u64 64),Z5700,(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3860,Z6812,(R (R Z379 u16 16) u24 24)⟩,⟨(R Z1359 u92 92),Z4674,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u45 Z2332 45),(R (R Z5389 u38 38) u102 102),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3006,(R (R Z5802 u38 38) u102 102),Z3006,Z3006⟩⟩,⟨⟨Z724,Z4226,(R (R Z7106 u64 64) u128 128),Z724⟩,⟨(R u29 Z1504 29),(R Z4813 u72 72),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2531 49),Z5493,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3201,Z6012,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3512,(R (R Z6398 u64 64) u128 128),(R u65 Z27 65)⟩,⟨(R Z1012 u24 24),Z4420,(R Z7582 u92 92),(R Z1012 u24 24)⟩,⟨Z1837,(R (R Z5213 u38 38) u102 102),Z1837,Z1837⟩,⟨(R Z2757 u38 38),(R (R Z5620 u38 38) u102 102),(R Z2757 u38 38),(R Z2757 u38 38)⟩⟩,⟨⟨(R Z190 u72 72),Z3735,Z6616,(R Z190 u72 72)⟩,⟨(R u88 Z1228 88),Z4567,(R (R Z7839 u64 64) u128 128),(R u88 Z1228 88)⟩,⟨(R u44 Z2198 44),Z5305,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z2893,(R (R Z5724 u38 38) u102 102),Z2893,Z2893⟩⟩,⟨⟨(R Z483 u12 12),Z3886,(R (R Z6873 u64 64) u128 128),(R Z483 u12 12)⟩,⟨Z1400,Z4703,Z1400,Z1400⟩,⟨(R u109 Z2409 109),(R (R Z5422 u38 38) u102 102),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3032,Z5840,Z3032,Z3032⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4252,(R (R Z7187 u64 64) u128 128),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1582 93),(R Z4834 u72 72),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2578 49),Z5516,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨(R Z3261 u128 128),Z6080,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3560,(R (R Z6446 u64 64) u128 128),(R u1 Z44 1)⟩,⟨(R u29 Z1051 29),Z4463,(R Z7689 u92 92),(R u29 Z1051 29)⟩,⟨(R u103 Z2007 103),Z5235,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R Z2786 u102 102),Z5648,(R Z2786 u102 102),(R Z2786 u102 102)⟩⟩,⟨⟨(R u14 Z261 14),Z3783,Z6692,(R u14 Z261 14)⟩,⟨(R u29 Z1255 29),(R (R Z4602 u38 38) u102 102),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u44 Z2250 44),Z5333,(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨Z2964,Z5750,Z2964,Z2964⟩⟩,⟨⟨(R Z533 u12 12),(R (R (R Z4013 u38 38) u72 72) u102 102),Z6956,(R Z533 u12 12)⟩,⟨Z1420,Z4732,Z1420,Z1420⟩,⟨(R u49 Z2491 49),Z5447,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3051,Z5856,Z3051,Z3051⟩⟩,⟨⟨Z920,Z4298,(R (R (R Z7264 u64 64) u99 99) u128 128),Z920⟩,⟨Z1659,(R Z4856 u72 72),Z1659,Z1659⟩,⟨Z2635,Z5545,Z2635,Z2635⟩,⟨Z3339,Z6138,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3614,(R Z6528 u92 92),(R u1 Z91 1)⟩,⟨(R Z1119 u24 24),Z4506,(R (R (R Z7729 u64 64) u92 92) u128 128),(R Z1119 u24 24)⟩,⟨(R (R Z2053 u38 38) u39 39),(R (R Z5259 u38 38) u102 102),(R (R Z2053 u38 38) u39 39),(R (R Z2053 u38 38) u39 39)⟩,⟨(R u103 Z2821 103),Z5670,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R Z326 u39 39),Z3823,(R (R Z6747 u64 64) u128 128),(R Z326 u39 39)⟩,⟨Z1323,(R (R Z4620 u38 38) u102 102),Z1323,Z1323⟩,⟨(R u109 Z2314 109),Z5362,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2987,Z5775,Z2987,Z2987⟩⟩,⟨⟨Z554,(R Z4043 u72 72),(R (R (R Z7008 u64 64) u99 99) u128 128),Z554⟩,⟨(R u93 Z1488 93),(R Z4795 u72 72),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2513 113),Z5467,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R (R (R Z3101 u92 92) u108 108) u128 128),Z5956,(R (R (R Z3101 u92 92) u108 108) u128 128),(R (R (R Z3101 u92 92) u108 108) u128 128)⟩⟩,⟨⟨Z942,Z4341,(R Z7365 u99 99),Z942⟩,⟨Z1753,(R (R (R Z4875 u38 38) u72 72) u102 102),Z1753,Z1753⟩,⟨Z2666,Z5573,Z2666,Z2666⟩,⟨Z3395,Z6210,Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3465,Z6276,(R u1 Z11 1)⟩,⟨Z991,(R (R Z4388 u38 38) u102 102),(R Z7522 u99 99),Z991⟩,⟨Z1825,Z5196,Z1825,Z1825⟩,⟨(R u113 Z2713 113),Z5603,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z154,Z3665,(R Z6580 u99 99),Z154⟩,⟨(R u88 Z1175 88),Z4547,(R Z7785 u99 99),(R u88 Z1175 88)⟩,⟨Z2170,Z5292,Z2170,Z2170⟩,⟨(R (R Z2866 u24 24) u64 64),Z5707,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R u65 Z440 65),Z3873,(R Z6833 u92 92),(R u65 Z440 65)⟩,⟨Z1368,Z4683,Z1368,Z1368⟩,⟨(R u45 (R u14 Z2339 14) 45),Z5402,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3016,(R (R Z5806 u38 38) u102 102),Z3016,Z3016⟩⟩,⟨⟨(R (R (R Z748 u13 13) u16 16) u31 31),Z4232,(R Z7128 u99 99),(R (R (R Z748 u13 13) u16 16) u31 31)⟩,⟨(R u29 (R u14 Z1508 14) 29),(R Z4819 u72 72),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u113 Z2550 113),Z5498,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨(R Z3208 u128 128),(R (R Z6026 u64 64) u128 128),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3521,Z6410,(R u65 Z31 65)⟩,⟨Z1018,(R (R Z4434 u38 38) u102 102),(R (R Z7596 u64 64) u128 128),Z1018⟩,⟨Z1860,Z5220,Z1860,Z1860⟩,⟨Z2762,(R (R Z5624 u38 38) u102 102),Z2762,Z2762⟩⟩,⟨⟨(R u1 Z206 1),Z3758,Z6656,(R u1 Z206 1)⟩,⟨(R u88 Z1234 88),Z4578,(R (R Z7848 u64 64) u128 128),(R u88 Z1234 88)⟩,⟨Z2231,Z5309,Z2231,Z2231⟩,⟨(R u113 Z2921 113),Z5735,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u76 Z499 76),(R Z3982 u72 72),Z6888,(R u76 Z499 76)⟩,⟨Z1404,Z4712,Z1404,Z1404⟩,⟨(R u109 Z2420 109),Z5427,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3037,Z5844,Z3037,Z3037⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4262,(R Z7218 u99 99),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1592 93),(R Z4839 u72 72),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2588 49),(R (R Z5523 u38 38) u102 102),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3319,Z6092,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3575,(R (R Z6498 u92 92) u99 99),(R u65 Z64 65)⟩,⟨(R u93 Z1070 93),Z4474,(R (R Z7699 u92 92) u99 99),(R u93 Z1070 93)⟩,⟨(R u103 Z2019 103),Z5241,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2794,Z5652,Z2794,Z2794⟩⟩,⟨⟨(R (R (R Z295 u72 72) u78 78) u102 102),Z3797,Z6704,(R (R (R Z295 u72 72) u78 78) u102 102)⟩,⟨(R u93 Z1286 93),(R (R Z4606 u38 38) u102 102),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u44 Z2259 44),Z5339,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z2970,(R (R Z5756 u38 38) u102 102),Z2970,Z2970⟩⟩,⟨⟨(R Z537 u12 12),(R Z4021 u72 72),Z6963,(R Z537 u12 12)⟩,⟨Z1428,(R Z4773 u72 72),Z1428,Z1428⟩,⟨(R u49 Z2497 49),Z5451,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3056,Z5862,Z3056,Z3056⟩⟩,⟨⟨Z924,Z4308,(R Z7311 u99 99),Z924⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z4862 u72 72),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2649,(R (R Z5553 u38 38) u102 102),Z2649,Z2649⟩,⟨Z3351,Z6154,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3618,(R Z6536 u99 99),(R u1 Z101 1)⟩,⟨(R u88 Z1125 88),(R (R Z4518 u38 38) u102 102),(R Z7735 u99 99),(R u88 Z1125 88)⟩,⟨Z2073,Z5265,Z2073,Z2073⟩,⟨Z2828,(R (R Z5676 u38 38) u102 102),Z2828,Z2828⟩⟩,⟨⟨Z343,Z3829,(R (R Z6763 u64 64) u128 128),Z343⟩,⟨Z1330,Z4654,Z1330,Z1330⟩,⟨(R u109 Z2318 109),Z5375,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z2991,Z5781,Z2991,Z2991⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z4190,(R (R Z7026 u64 64) u128 128),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u93 Z1492 93),(R Z4799 u72 72),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2517 113),(R (R Z5474 u38 38) u102 102),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z5974,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z955,Z4349,Z7375,Z955⟩,⟨(R Z1760 u102 102),(R Z4887 u72 72),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2671,Z5578,Z2671,Z2671⟩,⟨Z3413,Z6218,Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3493,Z6350,(R u65 Z19 65)⟩,⟨Z998,Z4401,(R Z7535 u99 99),Z998⟩,⟨(R u44 Z1829 44),Z5203,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨Z2731,(R (R Z5608 u38 38) u102 102),Z2731,Z2731⟩⟩,⟨⟨(R Z165 u12 12),Z3690,(R Z6588 u99 99),(R Z165 u12 12)⟩,⟨(R u88 Z1180 88),(R (R Z4554 u38 38) u102 102),(R (R (R Z7795 u64 64) u99 99) u128 128),(R u88 Z1180 88)⟩,⟨(R Z2184 u108 108),Z5296,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2872,Z5713,Z2872,Z2872⟩⟩,⟨⟨(R u65 Z452 65),Z3878,(R (R Z6847 u64 64) u128 128),(R u65 Z452 65)⟩,⟨Z1375,Z4692,Z1375,Z1375⟩,⟨(R (R Z2381 u78 78) u102 102),Z5408,(R (R Z2381 u78 78) u102 102),(R (R Z2381 u78 78) u102 102)⟩,⟨Z3022,(R (R Z5810 u38 38) u102 102),Z3022,Z3022⟩⟩,⟨⟨(R u80 Z758 80),Z4240,(R Z7140 u99 99),(R u80 Z758 80)⟩,⟨(R u93 Z1528 93),(R Z4824 u72 72),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2554 113),Z5502,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨(R (R Z3233 u31 31) u64 64),Z6036,(R (R Z3233 u31 31) u64 64),(R (R Z3233 u31 31) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3528,Z6420,(R u1 Z36 1)⟩,⟨Z1025,Z4444,(R Z7601 u99 99),Z1025⟩,⟨(R Z1867 u99 99),(R (R Z5226 u38 38) u102 102),(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨Z2773,Z5636,Z2773,Z2773⟩⟩,⟨⟨(R u65 Z232 65),Z3763,(R (R Z6670 u64 64) u128 128),(R u65 Z232 65)⟩,⟨(R u88 Z1242 88),(R (R Z4594 u38 38) u102 102),(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨(R (R Z2239 u99 99) u108 108),Z5315,(R (R Z2239 u99 99) u108 108),(R (R Z2239 u99 99) u108 108)⟩,⟨(R u113 Z2939 113),Z5739,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z510 u78 78),(R Z3990 u72 72),Z6907,(R Z510 u78 78)⟩,⟨(R Z1409 u92 92),Z4718,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 Z2424 109),(R (R Z5434 u38 38) u102 102),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3043,Z5848,Z3043,Z3043⟩⟩,⟨⟨Z894,(R (R Z4278 u38 38) u102 102),(R (R (R Z7247 u64 64) u92 92) u128 128),Z894⟩,⟨Z1606,(R Z4844 u72 72),Z1606,Z1606⟩,⟨(R u113 Z2602 113),Z5528,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3324,Z6108,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3585,(R Z6510 u92 92),(R u65 Z68 65)⟩,⟨(R u93 Z1083 93),Z4490,(R (R (R (R Z7704 u64 64) u92 92) u99 99) u128 128),(R u93 Z1083 93)⟩,⟨(R u103 Z2027 103),Z5245,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2809,Z5659,Z2809,Z2809⟩⟩,⟨⟨(R (R (R Z299 u72 72) u78 78) u102 102),Z3811,Z6718,(R (R (R Z299 u72 72) u78 78) u102 102)⟩,⟨Z1304,(R (R Z4611 u38 38) u102 102),Z1304,Z1304⟩,⟨(R u44 (R Z2267 u12 12) 44),Z5347,(R u44 (R Z2267 u12 12) 44),(R u44 (R Z2267 u12 12) 44)⟩,⟨Z2976,(R (R Z5760 u38 38) u102 102),Z2976,Z2976⟩⟩,⟨⟨(R u76 Z542 76),(R Z4028 u72 72),(R (R Z6983 u92 92) u99 99),(R u76 Z542 76)⟩,⟨(R Z1439 u12 12),(R Z4780 u72 72),(R Z1439 u12 12),(R Z1439 u12 12)⟩,⟨(R u49 Z2505 49),Z5458,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R u44 Z3066 44),Z5866,(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨Z929,Z4318,(R (R Z7344 u92 92) u99 99),Z929⟩,⟨Z1712,(R Z4866 u72 72),Z1712,Z1712⟩,⟨Z2654,(R (R Z5557 u38 38) u102 102),Z2654,Z2654⟩,⟨Z3359,Z6172,Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z113,Z3633,Z6550,Z113⟩,⟨(R u88 Z1135 88),Z4526,Z7742,(R u88 Z1135 88)⟩,⟨(R u45 Z2096 45),Z5272,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R u103 Z2832 103),Z5688,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R Z347 u72 72),Z3845,Z6793,(R Z347 u72 72)⟩,⟨Z1350,Z4662,Z1350,Z1350⟩,⟨(R u109 Z2322 109),Z5379,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z2995,Z5786,Z2995,Z2995⟩⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),Z4202,(R Z7059 u99 99),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨(R u93 Z1496 93),(R Z4803 u72 72),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2522,(R (R Z5478 u38 38) u102 102),Z2522,Z2522⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z5988 u92 92),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z967,Z4358,(R (R Z7391 u64 64) u128 128),Z967⟩,⟨Z1785,(R Z4894 u72 72),Z1785,Z1785⟩,⟨Z2675,Z5583,Z2675,Z2675⟩,⟨Z3427,(R (R Z6230 u64 64) u128 128),Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3503,(R Z6368 u99 99),(R u65 Z23 65)⟩,⟨Z1005,Z4408,(R (R Z7556 u64 64) u128 128),Z1005⟩,⟨(R u44 Z1833 44),Z5207,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2745,Z5614,Z2745,Z2745⟩⟩,⟨⟨(R u76 Z176 76),Z3729,(R (R (R Z6600 u64 64) u99 99) u128 128),(R u76 Z176 76)⟩,⟨(R u88 Z1184 88),Z4563,(R (R Z7811 u64 64) u128 128),(R u88 Z1184 88)⟩,⟨Z2189,Z5300,Z2189,Z2189⟩,⟨(R u88 Z2879 88),(R (R Z5720 u38 38) u102 102),(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨(R u14 Z466 14),Z3882,(R (R (R Z6855 u64 64) u99 99) u128 128),(R u14 Z466 14)⟩,⟨(R Z1382 u31 31),Z4699,(R Z1382 u31 31),(R Z1382 u31 31)⟩,⟨(R u45 Z2386 45),Z5415,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3028,(R (R Z5814 u38 38) u102 102),Z3028,Z3028⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z4244,(R (R Z7151 u64 64) u128 128),(R u80 (R u76 Z822 76) 80)⟩,⟨(R u93 Z1535 93),(R Z4828 u72 72),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2558 113),Z5506,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3255,(R Z6058 u92 92),Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3538,Z6432,(R u1 Z40 1)⟩,⟨(R u88 Z1034 88),Z4450,(R (R Z7622 u64 64) u128 128),(R u88 Z1034 88)⟩,⟨(R (R Z1894 u38 38) u39 39),Z5231,(R (R Z1894 u38 38) u39 39),(R (R Z1894 u38 38) u39 39)⟩,⟨Z2782,Z5644,Z2782,Z2782⟩⟩,⟨⟨(R u14 Z249 14),Z3769,Z6678,(R u14 Z249 14)⟩,⟨(R u88 (R Z1251 u72 72) 88),(R (R Z4598 u38 38) u102 102),(R u88 (R Z1251 u72 72) 88),(R u88 (R Z1251 u72 72) 88)⟩,⟨(R u44 Z2244 44),Z5324,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z2953,Z5744,Z2953,Z2953⟩⟩,⟨⟨Z529,(R Z4006 u72 72),Z6924,Z529⟩,⟨Z1414,Z4724,Z1414,Z1414⟩,⟨(R u80 Z2470 80),Z5441,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3047,Z5852,Z3047,Z3047⟩⟩,⟨⟨Z905,Z4290,(R Z7259 u99 99),Z905⟩,⟨(R (R (R (R Z1630 u16 16) u24 24) u31 31) u64 64),(R Z4848 u72 72),(R (R (R (R Z1630 u16 16) u24 24) u31 31) u64 64),(R (R (R (R Z1630 u16 16) u24 24) u31 31) u64 64)⟩,⟨(R u113 Z2614 113),Z5536,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3328,(R Z6128 u92 92),Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z87,Z3594,(R Z6518 u92 92),Z87⟩,⟨Z1114,Z4494,(R Z7719 u92 92),Z1114⟩,⟨Z2047,Z5252,Z2047,Z2047⟩,⟨Z2817,Z5665,Z2817,Z2817⟩⟩,⟨⟨Z308,Z3817,(R (R Z6730 u64 64) u128 128),Z308⟩,⟨Z1315,(R (R Z4616 u38 38) u102 102),Z1315,Z1315⟩,⟨(R u45 Z2304 45),Z5357,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z2983,Z5771,Z2983,Z2983⟩⟩,⟨⟨(R u76 Z546 76),(R Z4036 u72 72),(R (R (R Z6991 u64 64) u92 92) u128 128),(R u76 Z546 76)⟩,⟨(R u93 Z1484 93),(R Z4787 u72 72),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2509 113),Z5462,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R Z3074 u64 64),Z5871,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z933,(R (R Z4333 u38 38) u102 102),Z7360,Z933⟩,⟨(R Z1735 u38 38),(R (R (R Z4871 u38 38) u72 72) u102 102),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2662,Z5568,Z2662,Z2662⟩,⟨Z3385,(R Z6190 u92 92),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3641,Z6560,(R u65 Z125 65)⟩,⟨Z1160,Z4532,(R (R Z7765 u64 64) u128 128),Z1160⟩,⟨(R u109 Z2121 109),Z5276,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2841,Z5693,Z2841,Z2841⟩⟩,⟨⟨Z366,Z3853,(R (R Z6805 u64 64) u128 128),Z366⟩,⟨(R Z1355 u92 92),Z4666,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u109 Z2326 109),(R (R Z5385 u38 38) u102 102),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z2999,(R (R Z5798 u38 38) u102 102),Z2999,Z2999⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z4214,Z7089,(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨Z1500,(R Z4809 u72 72),Z1500,Z1500⟩,⟨(R u49 Z2526 49),Z5489,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R Z3180 u64 64),Z5998,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z979,Z4370,Z7491,Z979⟩,⟨Z1789,(R Z4898 u72 72),Z1789,Z1789⟩,⟨Z2679,Z5588,Z2679,Z2679⟩,⟨Z3454,Z6244,Z3454,Z3454⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3462,Z6270,(R u1 Z5 1)⟩,⟨Z986,Z4381,(R Z7516 u92 92),Z986⟩,⟨Z1821,(R Z4903 u72 72),Z1821,Z1821⟩,⟨(R u49 Z2693 49),Z5596,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z147,Z3649,(R Z6570 u99 99),Z147⟩,⟨(R (R Z1170 u24 24) u31 31),Z4538,(R Z7774 u99 99),(R (R Z1170 u24 24) u31 31)⟩,⟨(R u44 Z2151 44),(R (R Z5282 u38 38) u102 102),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R Z2863 u24 24),Z5701,(R Z2863 u24 24),(R Z2863 u24 24)⟩⟩,⟨⟨Z406,Z3861,(R (R Z6817 u64 64) u128 128),Z406⟩,⟨Z1360,Z4676,Z1360,Z1360⟩,⟨(R u45 (R u14 Z2333 14) 45),Z5397,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3009,(R (R Z5803 u38 38) u102 102),Z3009,Z3009⟩⟩,⟨⟨(R (R (R Z745 u13 13) u16 16) u31 31),Z4227,(R (R Z7119 u92 92) u99 99),(R (R (R Z745 u13 13) u16 16) u31 31)⟩,⟨(R u29 Z1505 29),(R Z4814 u72 72),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2532 49),Z5494,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨(R Z3205 u128 128),Z6016,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3514,(R (R Z6400 u64 64) u128 128),(R u65 Z28 65)⟩,⟨(R Z1014 u24 24),Z4422,(R Z7585 u92 92),(R Z1014 u24 24)⟩,⟨(R u44 Z1838 44),Z5215,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R Z2758 u38 38),(R (R Z5621 u38 38) u102 102),(R Z2758 u38 38),(R Z2758 u38 38)⟩⟩,⟨⟨Z194,Z3739,Z6624,Z194⟩,⟨(R u88 Z1229 88),Z4568,(R (R Z7841 u64 64) u128 128),(R u88 Z1229 88)⟩,⟨(R u44 Z2199 44),Z5306,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R u49 Z2895 49),Z5732,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u76 Z488 76),(R (R Z3939 u38 38) u102 102),(R (R Z6877 u64 64) u128 128),(R u76 Z488 76)⟩,⟨Z1401,Z4704,Z1401,Z1401⟩,⟨(R u109 (R u103 Z2410 103) 109),Z5424,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3033,Z5841,Z3033,Z3033⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4254,Z7202,(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1583 93),(R Z4835 u72 72),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2579 49),Z5517,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3263,Z6082,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3564,(R (R Z6448 u64 64) u128 128),(R u1 Z45 1)⟩,⟨(R u29 Z1056 29),Z4466,(R Z7691 u92 92),(R u29 Z1056 29)⟩,⟨(R u103 Z2011 103),Z5237,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨Z2787,Z5649,Z2787,Z2787⟩⟩,⟨⟨(R u14 Z264 14),Z3793,Z6694,(R u14 Z264 14)⟩,⟨(R u29 Z1266 29),(R (R Z4603 u38 38) u102 102),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u44 Z2253 44),Z5335,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z2965,Z5751,Z2965,Z2965⟩⟩,⟨⟨(R Z534 u12 12),(R (R (R Z4014 u38 38) u72 72) u102 102),(R (R Z6958 u64 64) u128 128),(R Z534 u12 12)⟩,⟨Z1422,(R Z4768 u72 72),Z1422,Z1422⟩,⟨(R u49 Z2492 49),Z5448,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3052,Z5857,Z3052,Z3052⟩⟩,⟨⟨Z921,Z4300,(R (R Z7271 u64 64) u128 128),Z921⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z4857 u72 72),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2645,Z5549,Z2645,Z2645⟩,⟨Z3340,Z6146,Z3340,Z3340⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3615,(R (R (R Z6530 u64 64) u92 92) u128 128),(R u1 Z92 1)⟩,⟨(R Z1121 u24 24),Z4507,(R (R (R Z7731 u64 64) u92 92) u128 128),(R Z1121 u24 24)⟩,⟨(R u103 Z2061 103),Z5261,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2822,(R (R Z5673 u38 38) u102 102),Z2822,Z2822⟩⟩,⟨⟨Z340,Z3824,Z6750,Z340⟩,⟨Z1327,Z4650,Z1327,Z1327⟩,⟨(R u109 Z2315 109),(R (R Z5364 u38 38) u102 102),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2988,Z5776,Z2988,Z2988⟩⟩,⟨⟨Z555,(R Z4044 u72 72),Z7010,Z555⟩,⟨(R u93 Z1489 93),(R Z4796 u72 72),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2514 113),Z5468,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R (R Z3102 u92 92) u108 108),Z5958,(R (R Z3102 u92 92) u108 108),(R (R Z3102 u92 92) u108 108)⟩⟩,⟨⟨Z944,Z4342,(R Z7366 u99 99),Z944⟩,⟨Z1754,(R Z4884 u72 72),Z1754,Z1754⟩,⟨Z2668,Z5574,Z2668,Z2668⟩,⟨Z3397,Z6212,Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3467,Z6280,(R u1 Z14 1)⟩,⟨Z992,Z4393,(R (R Z7530 u64 64) u128 128),Z992⟩,⟨(R u44 Z1826 44),Z5198,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u113 Z2714 113),Z5604,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z160,Z3668,(R Z6582 u99 99),Z160⟩,⟨(R u88 Z1177 88),Z4548,(R (R (R Z7786 u64 64) u99 99) u128 128),(R u88 Z1177 88)⟩,⟨Z2179,Z5293,Z2179,Z2179⟩,⟨Z2867,(R (R Z5708 u38 38) u102 102),Z2867,Z2867⟩⟩,⟨⟨(R u65 Z441 65),Z3874,(R (R (R Z6838 u64 64) u92 92) u128 128),(R u65 Z441 65)⟩,⟨Z1369,Z4684,Z1369,Z1369⟩,⟨(R u109 Z2356 109),Z5403,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3018,(R (R Z5807 u38 38) u102 102),Z3018,Z3018⟩⟩,⟨⟨(R (R Z750 u13 13) u31 31),Z4234,(R (R Z7136 u64 64) u128 128),(R (R Z750 u13 13) u31 31)⟩,⟨(R u29 Z1509 29),(R Z4821 u72 72),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2551 113),Z5499,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3209,(R (R Z6027 u64 64) u128 128),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3524,Z6412,(R u65 Z32 65)⟩,⟨Z1019,(R (R Z4435 u38 38) u102 102),(R Z7597 u99 99),Z1019⟩,⟨Z1863,Z5221,Z1863,Z1863⟩,⟨Z2764,Z5633,Z2764,Z2764⟩⟩,⟨⟨(R u1 Z207 1),Z3759,Z6658,(R u1 Z207 1)⟩,⟨(R u88 Z1236 88),Z4582,(R (R Z7851 u64 64) u128 128),(R u88 Z1236 88)⟩,⟨(R (R Z2236 u99 99) u108 108),Z5310,(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,⟨(R u113 Z2927 113),Z5736,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u76 Z500 76),(R Z3986 u72 72),(R (R Z6900 u64 64) u128 128),(R u76 Z500 76)⟩,⟨Z1406,Z4714,Z1406,Z1406⟩,⟨(R u109 Z2421 109),Z5429,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3038,Z5845,Z3038,Z3038⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4270,(R (R Z7226 u64 64) u128 128),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1593 93),(R (R (R Z4840 u38 38) u72 72) u102 102),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2589 49),Z5525,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3320,(R (R Z6098 u64 64) u128 128),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3577,(R (R Z6500 u92 92) u99 99),(R u65 Z65 65)⟩,⟨(R u93 Z1076 93),(R (R Z4478 u38 38) u102 102),(R (R Z7701 u92 92) u99 99),(R u93 Z1076 93)⟩,⟨(R u103 (R Z2024 u99 99) 103),Z5242,(R u103 (R Z2024 u99 99) 103),(R u103 (R Z2024 u99 99) 103)⟩,⟨Z2796,(R (R Z5654 u38 38) u102 102),Z2796,Z2796⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z3799,(R (R Z6708 u64 64) u128 128),(R (R Z296 u72 72) u102 102)⟩,⟨(R u93 Z1287 93),(R (R Z4607 u38 38) u102 102),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u44 Z2263 44),Z5342,(R u44 Z2263 44),(R u44 Z2263 44)⟩,⟨Z2972,(R (R Z5757 u38 38) u102 102),Z2972,Z2972⟩⟩,⟨⟨Z538,(R Z4022 u72 72),Z6965,Z538⟩,⟨Z1431,(R Z4774 u72 72),Z1431,Z1431⟩,⟨(R u49 Z2499 49),Z5454,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨(R u44 Z3060 44),Z5863,(R u44 Z3060 44),(R u44 Z3060 44)⟩⟩,⟨⟨Z926,Z4310,(R (R Z7319 u64 64) u128 128),Z926⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z4863 u72 72),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2651,(R (R Z5554 u38 38) u102 102),Z2651,Z2651⟩,⟨Z3352,Z6156,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3619,Z6540,(R u1 Z102 1)⟩,⟨(R u88 Z1132 88),(R (R Z4519 u38 38) u102 102),(R Z7737 u99 99),(R u88 Z1132 88)⟩,⟨(R (R Z2082 u72 72) u102 102),(R (R Z5268 u38 38) u102 102),(R (R Z2082 u72 72) u102 102),(R (R Z2082 u72 72) u102 102)⟩,⟨(R u103 Z2829 103),(R (R Z5677 u38 38) u102 102),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u103 Z344 103),Z3830,Z6766,(R u103 Z344 103)⟩,⟨Z1341,Z4656,Z1341,Z1341⟩,⟨(R u109 Z2319 109),Z5376,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z2992,Z5782,Z2992,Z2992⟩⟩,⟨⟨(R u76 Z593 76),Z4192,(R (R Z7030 u64 64) u128 128),(R u76 Z593 76)⟩,⟨(R u93 Z1493 93),(R Z4800 u72 72),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2518 113),(R (R Z5475 u38 38) u102 102),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z5978,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z959,Z4350,(R (R Z7376 u64 64) u128 128),Z959⟩,⟨(R Z1761 u102 102),(R Z4888 u72 72),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2672,Z5579,Z2672,Z2672⟩,⟨Z3417,Z6220,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3495,(R Z6358 u92 92),(R u65 Z20 65)⟩,⟨Z999,Z4402,(R Z7537 u99 99),Z999⟩,⟨Z1830,Z5204,Z1830,Z1830⟩,⟨Z2734,Z5611,Z2734,Z2734⟩⟩,⟨⟨(R Z166 u12 12),Z3691,(R Z6596 u99 99),(R Z166 u12 12)⟩,⟨(R u88 Z1181 88),(R (R Z4555 u38 38) u102 102),(R (R (R Z7796 u64 64) u99 99) u128 128),(R u88 Z1181 88)⟩,⟨(R Z2185 u108 108),Z5297,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u88 Z2873 88),Z5714,(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨Z455,Z3879,(R Z6848 u99 99),Z455⟩,⟨Z1376,Z4693,Z1376,Z1376⟩,⟨Z2382,Z5409,Z2382,Z2382⟩,⟨Z3023,(R (R Z5811 u38 38) u102 102),Z3023,Z3023⟩⟩,⟨⟨Z776,Z4241,(R Z7141 u99 99),Z776⟩,⟨(R u93 Z1530 93),(R Z4825 u72 72),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2555 113),Z5503,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨(R (R Z3234 u31 31) u64 64),Z6046,(R (R Z3234 u31 31) u64 64),(R (R Z3234 u31 31) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3531,Z6426,(R u1 Z37 1)⟩,⟨(R u88 Z1027 88),Z4446,(R Z7602 u99 99),(R u88 Z1027 88)⟩,⟨(R (R Z1868 u99 99) u108 108),Z5228,(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,⟨Z2775,Z5638,Z2775,Z2775⟩⟩,⟨⟨(R u65 Z233 65),Z3764,(R (R Z6672 u64 64) u128 128),(R u65 Z233 65)⟩,⟨(R u88 Z1245 88),(R (R Z4595 u38 38) u102 102),(R u88 Z1245 88),(R u88 Z1245 88)⟩,⟨(R (R Z2240 u99 99) u108 108),Z5316,(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,⟨Z2942,Z5740,Z2942,Z2942⟩⟩,⟨⟨Z512,(R Z3997 u72 72),Z6909,Z512⟩,⟨(R Z1410 u92 92),Z4720,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨Z2435,Z5436,Z2435,Z2435⟩,⟨Z3044,Z5849,Z3044,Z3044⟩⟩,⟨⟨Z897,(R (R Z4280 u38 38) u102 102),(R Z7248 u99 99),Z897⟩,⟨(R (R (R Z1627 u16 16) u24 24) u31 31),(R Z4845 u72 72),(R (R (R Z1627 u16 16) u24 24) u31 31),(R (R (R Z1627 u16 16) u24 24) u31 31)⟩,⟨(R u113 Z2603 113),Z5530,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3325,Z6118,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3586,(R Z6512 u92 92),(R u65 Z69 65)⟩,⟨Z1091,Z4491,(R Z7706 u92 92),Z1091⟩,⟨(R u103 (R Z2028 u99 99) 103),Z5246,(R u103 (R Z2028 u99 99) 103),(R u103 (R Z2028 u99 99) 103)⟩,⟨(R Z2810 u39 39),Z5660,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z300,Z3813,(R Z6722 u99 99),Z300⟩,⟨Z1307,(R (R Z4612 u38 38) u102 102),Z1307,Z1307⟩,⟨(R u44 (R Z2268 u12 12) 44),Z5353,(R u44 (R Z2268 u12 12) 44),(R u44 (R Z2268 u12 12) 44)⟩,⟨Z2978,Z5768,Z2978,Z2978⟩⟩,⟨⟨(R u76 Z543 76),(R Z4030 u72 72),(R Z6984 u92 92),(R u76 Z543 76)⟩,⟨(R u29 Z1470 29),(R Z4781 u72 72),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u113 Z2506 113),Z5459,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3067,Z5867,Z3067,Z3067⟩⟩,⟨⟨Z930,Z4322,(R Z7351 u92 92),Z930⟩,⟨Z1732,(R Z4867 u72 72),Z1732,Z1732⟩,⟨Z2659,(R (R Z5558 u38 38) u102 102),Z2659,Z2659⟩,⟨Z3372,Z6178,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3635,Z6552,(R u65 Z115 65)⟩,⟨(R u88 Z1137 88),Z4527,(R (R Z7747 u64 64) u128 128),(R u88 Z1137 88)⟩,⟨(R u109 Z2110 109),Z5273,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u103 Z2833 103),Z5689,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z354,Z3847,(R Z6795 u92 92),Z354⟩,⟨Z1352,Z4663,Z1352,Z1352⟩,⟨(R u109 Z2323 109),Z5380,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z2996,Z5788,Z2996,Z2996⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4204,(R (R Z7067 u64 64) u128 128),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1497 93),(R (R (R Z4804 u38 38) u72 72) u102 102),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2523 49),(R (R Z5479 u38 38) u102 102),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z5990,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z969,Z4362,(R (R Z7394 u64 64) u128 128),Z969⟩,⟨(R Z1786 u39 39),(R Z4895 u72 72),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨Z2676,Z5585,Z2676,Z2676⟩,⟨Z3428,(R (R Z6232 u64 64) u128 128),Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3505,Z6378,(R u65 Z24 65)⟩,⟨Z1009,Z4412,(R (R Z7565 u64 64) u128 128),Z1009⟩,⟨Z1834,Z5208,Z1834,Z1834⟩,⟨Z2747,Z5616,Z2747,Z2747⟩⟩,⟨⟨(R u76 Z181 76),Z3730,Z6608,(R u76 Z181 76)⟩,⟨Z1186,Z4564,(R (R Z7814 u64 64) u128 128),Z1186⟩,⟨(R u44 Z2192 44),Z5302,(R u44 Z2192 44),(R u44 Z2192 44)⟩,⟨(R u88 Z2882 88),(R (R Z5721 u38 38) u102 102),(R u88 Z2882 88),(R u88 Z2882 88)⟩⟩,⟨⟨(R u14 Z476 14),Z3883,Z6857,(R u14 Z476 14)⟩,⟨(R Z1383 u31 31),Z4700,(R Z1383 u31 31),(R Z1383 u31 31)⟩,⟨(R u45 Z2394 45),Z5416,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3029,(R (R Z5815 u38 38) u102 102),Z3029,Z3029⟩⟩,⟨⟨(R u80 (R (R Z827 u72 72) u78 78) 80),Z4246,(R (R Z7162 u64 64) u128 128),(R u80 (R (R Z827 u72 72) u78 78) 80)⟩,⟨(R Z1552 u78 78),(R (R (R Z4829 u38 38) u72 72) u102 102),(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨Z2575,Z5507,Z2575,Z2575⟩,⟨(R Z3258 u128 128),Z6064,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3540,Z6436,(R u1 Z41 1)⟩,⟨(R Z1039 u92 92),Z4452,(R (R Z7631 u64 64) u128 128),(R Z1039 u92 92)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5232,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R Z2783 u102 102),Z5645,(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨(R u14 Z255 14),Z3771,Z6680,(R u14 Z255 14)⟩,⟨(R u88 (R Z1252 u72 72) 88),(R (R Z4599 u38 38) u102 102),(R u88 (R Z1252 u72 72) 88),(R u88 (R Z1252 u72 72) 88)⟩,⟨(R u44 Z2245 44),Z5326,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z2958,Z5745,Z2958,Z2958⟩⟩,⟨⟨Z530,(R Z4009 u72 72),(R (R Z6931 u64 64) u128 128),Z530⟩,⟨Z1415,Z4726,Z1415,Z1415⟩,⟨(R u80 Z2476 80),Z5442,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3048,Z5853,Z3048,Z3048⟩⟩,⟨⟨Z906,Z4292,(R Z7261 u99 99),Z906⟩,⟨(R (R (R (R Z1631 u16 16) u24 24) u31 31) u64 64),(R (R (R Z4850 u38 38) u72 72) u102 102),(R (R (R (R Z1631 u16 16) u24 24) u31 31) u64 64),(R (R (R (R Z1631 u16 16) u24 24) u31 31) u64 64)⟩,⟨(R u113 Z2616 113),Z5537,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3333,Z6132,Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z88,Z3595,(R Z6520 u92 92),Z88⟩,⟨(R Z1116 u24 24),Z4496,(R Z7720 u92 92),(R Z1116 u24 24)⟩,⟨Z2048,Z5253,Z2048,Z2048⟩,⟨Z2818,Z5666,Z2818,Z2818⟩⟩,⟨⟨Z314,Z3818,Z6734,Z314⟩,⟨Z1317,(R (R Z4617 u38 38) u102 102),Z1317,Z1317⟩,⟨(R u45 Z2309 45),Z5358,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z2984,Z5772,Z2984,Z2984⟩⟩,⟨⟨(R u76 Z547 76),(R Z4038 u72 72),(R (R Z7000 u64 64) u128 128),(R u76 Z547 76)⟩,⟨(R u93 Z1485 93),(R Z4789 u72 72),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2510 113),Z5463,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3080,Z5872,Z3080,Z3080⟩⟩,⟨⟨Z934,(R (R Z4334 u38 38) u102 102),(R (R Z7361 u64 64) u128 128),Z934⟩,⟨Z1736,(R (R (R Z4872 u38 38) u72 72) u102 102),Z1736,Z1736⟩,⟨Z2663,Z5570,Z2663,Z2663⟩,⟨Z3388,(R Z6192 u92 92),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3642,Z6564,(R u65 Z126 65)⟩,⟨Z1161,Z4533,(R (R Z7767 u64 64) u128 128),Z1161⟩,⟨(R u109 Z2122 109),(R (R Z5278 u38 38) u102 102),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2843,Z5696,Z2843,Z2843⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3854,(R Z6807 u92 92),(R (R Z374 u16 16) u24 24)⟩,⟨(R Z1356 u92 92),Z4667,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u109 Z2328 109),(R (R Z5386 u38 38) u102 102),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3000,(R (R Z5799 u38 38) u102 102),Z3000,Z3000⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R Z4218 u38 38) u102 102),(R (R Z7094 u64 64) u128 128),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u29 Z1501 29),(R Z4810 u72 72),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2527 49),Z5490,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨(R Z3181 u64 64),Z6006,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z980,Z4372,(R Z7492 u99 99),Z980⟩,⟨(R Z1791 u39 39),(R Z4899 u72 72),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2680,(R (R Z5589 u38 38) u102 102),Z2680,Z2680⟩,⟨Z3455,(R Z6250 u92 92),Z3455,Z3455⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3463,Z6272,(R u1 Z9 1)⟩,⟨Z988,(R (R Z4386 u38 38) u102 102),(R Z7519 u92 92),Z988⟩,⟨Z1822,Z5193,Z1822,Z1822⟩,⟨(R u49 Z2694 49),(R (R Z5599 u38 38) u102 102),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z148,Z3651,(R Z6572 u99 99),Z148⟩,⟨(R (R Z1172 u24 24) u31 31),Z4542,(R (R (R Z7775 u64 64) u99 99) u128 128),(R (R Z1172 u24 24) u31 31)⟩,⟨(R u44 Z2152 44),(R (R Z5283 u38 38) u102 102),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R (R Z2864 u24 24) u64 64),Z5702,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R u1 Z408 1),Z3866,(R Z6829 u92 92),(R u1 Z408 1)⟩,⟨Z1362,Z4680,Z1362,Z1362⟩,⟨(R u45 Z2335 45),Z5399,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3011,(R (R Z5804 u38 38) u102 102),Z3011,Z3011⟩⟩,⟨⟨(R (R Z746 u13 13) u16 16),Z4228,(R Z7122 u92 92),(R (R Z746 u13 13) u16 16)⟩,⟨(R u29 (R u14 Z1506 14) 29),(R Z4816 u72 72),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨Z2548,Z5495,Z2548,Z2548⟩,⟨(R Z3206 u128 128),Z6020,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3517,(R Z6406 u92 92),(R u65 Z29 65)⟩,⟨(R Z1015 u24 24),Z4426,(R (R (R Z7587 u64 64) u92 92) u128 128),(R Z1015 u24 24)⟩,⟨Z1856,Z5217,Z1856,Z1856⟩,⟨(R Z2759 u38 38),(R (R Z5622 u38 38) u102 102),(R Z2759 u38 38),(R Z2759 u38 38)⟩⟩,⟨⟨(R u1 Z195 1),Z3741,(R (R Z6628 u64 64) u128 128),(R u1 Z195 1)⟩,⟨(R u88 Z1231 88),Z4574,(R (R Z7842 u64 64) u128 128),(R u88 Z1231 88)⟩,⟨Z2205,Z5307,Z2205,Z2205⟩,⟨(R u49 Z2908 49),Z5733,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R u76 Z489 76),Z3947,(R (R Z6882 u64 64) u128 128),(R u76 Z489 76)⟩,⟨Z1402,Z4708,Z1402,Z1402⟩,⟨(R u109 Z2411 109),Z5425,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3034,Z5842,Z3034,Z3034⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4258,(R Z7204 u92 92),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1590 93),(R Z4836 u72 72),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2586 49),Z5519,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3317,Z6084,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3566,(R Z6494 u92 92),(R u65 Z62 65)⟩,⟨(R u29 Z1057 29),Z4468,(R (R (R Z7696 u64 64) u92 92) u128 128),(R u29 Z1057 29)⟩,⟨(R u103 Z2012 103),(R (R Z5238 u38 38) u102 102),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨Z2789,Z5650,Z2789,Z2789⟩⟩,⟨⟨(R Z270 u38 38),Z3794,Z6696,(R Z270 u38 38)⟩,⟨Z1278,(R (R Z4604 u38 38) u102 102),Z1278,Z1278⟩,⟨(R u44 Z2254 44),Z5336,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z2967,(R (R Z5754 u38 38) u102 102),Z2967,Z2967⟩⟩,⟨⟨(R Z535 u12 12),(R (R (R Z4015 u38 38) u72 72) u102 102),(R Z6960 u92 92),(R Z535 u12 12)⟩,⟨Z1424,(R Z4770 u72 72),Z1424,Z1424⟩,⟨(R u49 Z2494 49),Z5449,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3054,Z5859,Z3054,Z3054⟩⟩,⟨⟨Z922,Z4302,(R (R Z7282 u64 64) u128 128),Z922⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z4859 u38 38) u72 72) u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2646,Z5550,Z2646,Z2646⟩,⟨Z3341,Z6148,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3616,(R (R (R Z6531 u64 64) u92 92) u128 128),(R u1 Z99 1)⟩,⟨(R u88 Z1122 88),Z4510,(R (R (R Z7732 u64 64) u92 92) u128 128),(R u88 Z1122 88)⟩,⟨(R u103 Z2062 103),Z5262,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u103 Z2823 103),(R (R Z5674 u38 38) u102 102),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u103 Z341 103),Z3826,Z6751,(R u103 Z341 103)⟩,⟨Z1328,Z4651,Z1328,Z1328⟩,⟨(R u109 Z2316 109),Z5368,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z2989,Z5777,Z2989,Z2989⟩⟩,⟨⟨Z557,(R Z4046 u72 72),(R (R Z7015 u64 64) u128 128),Z557⟩,⟨(R u93 Z1490 93),(R Z4797 u72 72),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2515 113),Z5470,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R (R (R Z3103 u92 92) u108 108) u128 128),Z5964,(R (R (R Z3103 u92 92) u108 108) u128 128),(R (R (R Z3103 u92 92) u108 108) u128 128)⟩⟩,⟨⟨Z953,Z4344,(R Z7368 u99 99),Z953⟩,⟨Z1758,(R Z4885 u72 72),Z1758,Z1758⟩,⟨Z2669,Z5575,Z2669,Z2669⟩,⟨Z3399,Z6214,Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3488,Z6284,(R u1 Z16 1)⟩,⟨Z993,Z4394,(R Z7531 u99 99),Z993⟩,⟨(R u44 Z1827 44),(R (R Z5199 u38 38) u102 102),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u113 Z2719 113),Z5605,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z163 u12 12),Z3670,(R Z6584 u99 99),(R Z163 u12 12)⟩,⟨(R u88 Z1178 88),Z4550,(R (R (R Z7790 u64 64) u99 99) u128 128),(R u88 Z1178 88)⟩,⟨Z2182,Z5294,Z2182,Z2182⟩,⟨Z2869,Z5710,Z2869,Z2869⟩⟩,⟨⟨(R u65 Z446 65),Z3875,(R Z6839 u99 99),(R u65 Z446 65)⟩,⟨Z1370,Z4686,Z1370,Z1370⟩,⟨(R u109 Z2358 109),Z5405,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3019,(R (R Z5808 u38 38) u102 102),Z3019,Z3019⟩⟩,⟨⟨(R u80 Z755 80),Z4236,(R Z7137 u99 99),(R u80 Z755 80)⟩,⟨(R u29 (R u14 Z1510 14) 29),(R Z4822 u72 72),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u113 Z2552 113),Z5500,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3211,(R (R Z6028 u64 64) u128 128),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3525,(R Z6414 u99 99),(R u65 Z34 65)⟩,⟨(R u88 Z1021 88),(R (R Z4436 u38 38) u102 102),(R Z7599 u99 99),(R u88 Z1021 88)⟩,⟨(R (R Z1865 u99 99) u108 108),Z5223,(R (R Z1865 u99 99) u108 108),(R (R Z1865 u99 99) u108 108)⟩,⟨Z2769,Z5634,Z2769,Z2769⟩⟩,⟨⟨(R u65 Z221 65),Z3761,Z6664,(R u65 Z221 65)⟩,⟨(R u88 Z1238 88),Z4583,(R (R Z7852 u64 64) u128 128),(R u88 Z1238 88)⟩,⟨(R (R Z2237 u99 99) u108 108),Z5311,(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,⟨(R u113 Z2928 113),Z5737,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u76 Z501 76),(R Z3988 u72 72),Z6903,(R u76 Z501 76)⟩,⟨(R Z1407 u92 92),Z4715,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z5430,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3041,Z5846,Z3041,Z3041⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4274,(R (R Z7239 u92 92) u99 99),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1594 93),(R Z4842 u72 72),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2590 49),Z5526,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3321,(R (R Z6100 u64 64) u128 128),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3581,(R Z6502 u92 92),(R u65 Z66 65)⟩,⟨(R u93 Z1077 93),(R (R Z4479 u38 38) u102 102),(R (R Z7702 u92 92) u99 99),(R u93 Z1077 93)⟩,⟨(R u103 (R Z2025 u99 99) 103),Z5243,(R u103 (R Z2025 u99 99) 103),(R u103 (R Z2025 u99 99) 103)⟩,⟨Z2802,Z5656,Z2802,Z2802⟩⟩,⟨⟨(R (R (R Z297 u72 72) u78 78) u102 102),Z3800,(R (R Z6710 u64 64) u128 128),(R (R (R Z297 u72 72) u78 78) u102 102)⟩,⟨(R u93 Z1292 93),(R (R Z4608 u38 38) u102 102),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u44 (R Z2265 u12 12) 44),(R (R Z5343 u38 38) u102 102),(R u44 (R Z2265 u12 12) 44),(R u44 (R Z2265 u12 12) 44)⟩,⟨Z2973,(R (R Z5758 u38 38) u102 102),Z2973,Z2973⟩⟩,⟨⟨(R u76 Z539 76),(R Z4023 u72 72),(R (R Z6970 u64 64) u128 128),(R u76 Z539 76)⟩,⟨(R Z1437 u12 12),(R (R (R Z4775 u38 38) u72 72) u102 102),(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨(R u49 Z2500 49),(R (R Z5455 u38 38) u102 102),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3061,Z5864,Z3061,Z3061⟩⟩,⟨⟨Z927,Z4312,(R Z7323 u99 99),Z927⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z4864 u72 72),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2652,(R (R Z5555 u38 38) u102 102),Z2652,Z2652⟩,⟨Z3355,(R (R Z6166 u64 64) u128 128),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3620,Z6546,(R u1 Z103 1)⟩,⟨(R u88 Z1133 88),(R (R Z4520 u38 38) u102 102),(R Z7739 u99 99),(R u88 Z1133 88)⟩,⟨Z2083,Z5270,Z2083,Z2083⟩,⟨(R u103 Z2830 103),(R (R Z5678 u38 38) u102 102),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u103 Z345 103),Z3842,(R Z6770 u99 99),(R u103 Z345 103)⟩,⟨Z1342,Z4659,Z1342,Z1342⟩,⟨(R u109 Z2320 109),Z5377,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z2993,Z5783,Z2993,Z2993⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z4194,(R (R Z7035 u64 64) u128 128),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u93 Z1494 93),(R Z4801 u72 72),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2519 113),(R (R Z5476 u38 38) u102 102),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z5980,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z960,Z4351,Z7386,Z960⟩,⟨Z1762,(R Z4891 u72 72),Z1762,Z1762⟩,⟨Z2673,Z5580,Z2673,Z2673⟩,⟨Z3418,Z6224,Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3496,Z6362,(R u65 Z21 65)⟩,⟨Z1003,Z4403,(R (R (R Z7538 u64 64) u99 99) u128 128),Z1003⟩,⟨Z1831,Z5205,Z1831,Z1831⟩,⟨Z2736,Z5612,Z2736,Z2736⟩⟩,⟨⟨(R Z167 u12 12),Z3725,(R (R (R Z6598 u64 64) u99 99) u128 128),(R Z167 u12 12)⟩,⟨(R u88 Z1182 88),(R (R Z4556 u38 38) u102 102),Z7805,(R u88 Z1182 88)⟩,⟨(R Z2186 u108 108),Z5298,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u88 Z2876 88),(R (R Z5718 u38 38) u102 102),(R u88 Z2876 88),(R u88 Z2876 88)⟩⟩,⟨⟨Z459,Z3880,(R Z6850 u99 99),Z459⟩,⟨Z1380,Z4695,Z1380,Z1380⟩,⟨(R u45 Z2383 45),Z5410,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3024,(R (R Z5812 u38 38) u102 102),Z3024,Z3024⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z4242,(R Z7142 u99 99),(R u80 (R u76 Z809 76) 80)⟩,⟨(R u93 Z1531 93),(R Z4826 u72 72),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2556 113),Z5504,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨(R (R Z3235 u31 31) u64 64),Z6050,(R (R Z3235 u31 31) u64 64),(R (R Z3235 u31 31) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3533,Z6428,(R u1 Z38 1)⟩,⟨(R u88 Z1028 88),Z4447,(R (R (R Z7604 u64 64) u99 99) u128 128),(R u88 Z1028 88)⟩,⟨(R (R Z1869 u99 99) u108 108),Z5229,(R (R Z1869 u99 99) u108 108),(R (R Z1869 u99 99) u108 108)⟩,⟨Z2778,Z5641,Z2778,Z2778⟩⟩,⟨⟨Z244,Z3765,Z6674,Z244⟩,⟨(R u88 (R Z1248 u72 72) 88),(R (R Z4596 u38 38) u102 102),(R u88 (R Z1248 u72 72) 88),(R u88 (R Z1248 u72 72) 88)⟩,⟨(R Z2241 u99 99),(R (R Z5318 u38 38) u102 102),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z2946,Z5742,Z2946,Z2946⟩⟩,⟨⟨Z524,(R Z3998 u72 72),Z6911,Z524⟩,⟨(R Z1411 u92 92),Z4722,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u44 Z2440 44),Z5438,(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3045,Z5850,Z3045,Z3045⟩⟩,⟨⟨Z898,Z4286,(R (R Z7256 u64 64) u128 128),Z898⟩,⟨(R (R (R Z1628 u24 24) u31 31) u64 64),(R Z4846 u72 72),(R (R (R Z1628 u24 24) u31 31) u64 64),(R (R (R Z1628 u24 24) u31 31) u64 64)⟩,⟨(R u113 Z2605 113),Z5531,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3326,Z6120,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3589,(R Z6514 u92 92),(R u65 Z70 65)⟩,⟨Z1095,Z4492,(R Z7709 u92 92),Z1095⟩,⟨(R u103 (R Z2029 u99 99) 103),Z5248,(R u103 (R Z2029 u99 99) 103),(R u103 (R Z2029 u99 99) 103)⟩,⟨Z2815,Z5662,Z2815,Z2815⟩⟩,⟨⟨Z302,Z3814,Z6723,Z302⟩,⟨Z1309,(R (R Z4614 u38 38) u102 102),Z1309,Z1309⟩,⟨(R u45 Z2297 45),(R (R Z5354 u38 38) u102 102),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2979,Z5769,Z2979,Z2979⟩⟩,⟨⟨(R u76 Z544 76),(R Z4032 u72 72),(R Z6986 u92 92),(R u76 Z544 76)⟩,⟨(R u29 Z1477 29),(R Z4782 u72 72),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2507 113),Z5460,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R u44 Z3068 44),Z5868,(R u44 Z3068 44),(R u44 Z3068 44)⟩⟩,⟨⟨Z931,Z4326,(R (R (R Z7352 u64 64) u92 92) u128 128),Z931⟩,⟨(R Z1733 u38 38),(R (R (R Z4869 u38 38) u72 72) u102 102),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨Z2660,Z5566,Z2660,Z2660⟩,⟨Z3375,Z6182,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3637,Z6554,(R u65 Z116 65)⟩,⟨Z1146,Z4528,(R (R Z7758 u64 64) u128 128),Z1146⟩,⟨(R u109 Z2115 109),Z5274,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2835,Z5690,Z2835,Z2835⟩⟩,⟨⟨Z357,Z3848,Z6796,Z357⟩,⟨Z1353,Z4664,Z1353,Z1353⟩,⟨(R u109 Z2324 109),(R (R Z5383 u38 38) u102 102),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z2997,(R (R Z5796 u38 38) u102 102),Z2997,Z2997⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4206,(R Z7084 u92 92),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1498 93),(R Z4806 u72 72),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2524 49),(R (R Z5480 u38 38) u102 102),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3158,Z5992,Z3158,Z3158⟩⟩,⟨⟨Z970,Z4366,(R (R Z7396 u64 64) u128 128),Z970⟩,⟨(R Z1787 u39 39),(R Z4896 u72 72),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2677,Z5586,Z2677,Z2677⟩,⟨Z3451,Z6238,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3506,Z6382,(R u65 Z25 65)⟩,⟨(R Z1010 u24 24),Z4414,(R Z7578 u92 92),(R Z1010 u24 24)⟩,⟨(R u44 Z1835 44),Z5211,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2749,(R (R Z5618 u38 38) u102 102),Z2749,Z2749⟩⟩,⟨⟨(R u76 Z182 76),Z3732,Z6610,(R u76 Z182 76)⟩,⟨Z1193,Z4565,(R (R Z7816 u64 64) u128 128),Z1193⟩,⟨(R u44 Z2193 44),Z5303,(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨(R u88 Z2885 88),(R (R Z5722 u38 38) u102 102),(R u88 Z2885 88),(R u88 Z2885 88)⟩⟩,⟨⟨(R u14 Z477 14),Z3884,Z6861,(R u14 Z477 14)⟩,⟨(R Z1385 u31 31),Z4701,(R Z1385 u31 31),(R Z1385 u31 31)⟩,⟨(R u45 Z2395 45),Z5418,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3030,(R (R Z5816 u38 38) u102 102),Z3030,Z3030⟩⟩,⟨⟨Z830,Z4247,(R (R Z7166 u64 64) u128 128),Z830⟩,⟨(R u93 Z1580 93),(R Z4831 u72 72),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2576 49),Z5508,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨(R Z3259 u128 128),Z6070,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3542,Z6440,(R u1 Z42 1)⟩,⟨Z1042,Z4458,(R (R Z7632 u64 64) u128 128),Z1042⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5233,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R Z2784 u102 102),Z5646,(R Z2784 u102 102),(R Z2784 u102 102)⟩⟩,⟨⟨(R u14 Z258 14),Z3773,Z6682,(R u14 Z258 14)⟩,⟨(R u88 (R Z1253 u72 72) 88),(R (R Z4600 u38 38) u102 102),(R u88 (R Z1253 u72 72) 88),(R u88 (R Z1253 u72 72) 88)⟩,⟨(R u44 Z2247 44),Z5328,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z2959,Z5746,Z2959,Z2959⟩⟩,⟨⟨Z531,(R Z4010 u72 72),Z6946,Z531⟩,⟨Z1417,Z4728,Z1417,Z1417⟩,⟨(R (R Z2482 u108 108) u128 128),Z5443,(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,⟨Z3049,Z5854,Z3049,Z3049⟩⟩,⟨⟨Z907,Z4294,(R Z7262 u99 99),Z907⟩,⟨(R u88 (R u80 Z1640 80) 88),(R Z4852 u72 72),(R u88 (R u80 Z1640 80) 88),(R u88 (R u80 Z1640 80) 88)⟩,⟨(R Z2626 u99 99),(R (R Z5542 u38 38) u102 102),(R Z2626 u99 99),(R Z2626 u99 99)⟩,⟨Z3335,(R Z6134 u99 99),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3596,(R Z6524 u92 92),(R u1 Z89 1)⟩,⟨(R Z1117 u24 24),Z4498,(R (R (R Z7722 u64 64) u92 92) u128 128),(R Z1117 u24 24)⟩,⟨Z2049,Z5254,Z2049,Z2049⟩,⟨(R u103 Z2819 103),Z5668,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z317,Z3820,(R Z6737 u92 92),Z317⟩,⟨Z1321,(R (R Z4618 u38 38) u102 102),Z1321,Z1321⟩,⟨(R u45 (R Z2312 u13 13) 45),Z5359,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨Z2985,Z5773,Z2985,Z2985⟩⟩,⟨⟨(R u76 Z548 76),(R Z4041 u72 72),(R Z7001 u99 99),(R u76 Z548 76)⟩,⟨(R u93 Z1486 93),(R (R (R Z4790 u38 38) u72 72) u102 102),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2511 113),(R (R Z5464 u38 38) u102 102),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R (R Z3099 u108 108) u128 128),Z5935,(R (R Z3099 u108 108) u128 128),(R (R Z3099 u108 108) u128 128)⟩⟩,⟨⟨Z936,(R (R Z4335 u38 38) u102 102),(R Z7362 u99 99),Z936⟩,⟨(R Z1737 u38 38),(R (R (R Z4873 u38 38) u72 72) u102 102),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2664,Z5571,Z2664,Z2664⟩,⟨Z3392,Z6196,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3644,(R (R Z6566 u64 64) u128 128),(R u65 Z128 65)⟩,⟨Z1164,Z4534,(R (R Z7768 u64 64) u128 128),Z1164⟩,⟨Z2133,(R (R Z5279 u38 38) u102 102),Z2133,Z2133⟩,⟨Z2846,Z5698,Z2846,Z2846⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3855,Z6808,(R (R Z377 u16 16) u24 24)⟩,⟨(R Z1357 u92 92),Z4668,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨Z2329,(R (R Z5387 u38 38) u102 102),Z2329,Z2329⟩,⟨Z3004,(R (R Z5800 u38 38) u102 102),Z3004,Z3004⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R Z4219 u38 38) u102 102),(R Z7096 u92 92),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u29 Z1502 29),(R Z4811 u72 72),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2528 49),Z5491,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨(R Z3182 u64 64),Z6008,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z983,Z4374,Z7495,Z983⟩,⟨Z1818,(R Z4900 u72 72),Z1818,Z1818⟩,⟨(R u49 Z2682 49),Z5591,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3456,(R Z6252 u92 92),Z3456,Z3456⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39782 ok39782)
