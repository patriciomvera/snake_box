import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s36486 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277145) (lf 1071939182068629526) (lf 57349)) (node (lf 10551960965571011592206) (lf 95667175669776) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1663171) (lf 137997836484616) (lf 1663171) (lf 1663171)) (node (lf 1925283) (lf 1071986464089030764) (lf 1925283) (lf 1925283))) (node (node (lf 79791760533807327459983364) (lf 9664225296) (lf 129755526299716) (lf 79791760533807327459983364)) (node (lf 11745452171) (lf 117657945423896) (lf 11745452171) (lf 11745452171)) (node (lf 7449747527) (lf 1071941932995690510) (lf 7449747527) (lf 7449747527)) (node (lf 16040943791) (lf 8560036922513145774088) (lf 16040943791) (lf 16040943791))) (node (node (lf 26939175837705) (lf 13087522846) (lf 8781623046772594769956) (lf 26939175837705)) (node (lf 31339638464533) (lf 864777994974527518) (lf 31339638464533) (lf 31339638464533)) (node (lf 65426915254295) (lf 16846258284) (lf 65426915254295) (lf 65426915254295)) (node (lf 1153056760913527000) (lf 114358605185036) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 5838725143) (lf 1335368) (lf 1062968266563715120) (lf 5838725143)) (node (lf 1548443) (lf 123156980039726) (lf 1548443) (lf 1548443)) (node (lf 1728667) (lf 138005084799024) (lf 1728667) (lf 1728667)) (node (lf 3522847) (lf 1044913185855242254) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1335443) (lf 3195235) (lf 8707836062781040951318) (lf 1335443)) (node (lf 1400995) (lf 1008885487811264528) (lf 1400995) (lf 1400995)) (node (lf 1630279) (lf 1130537656016338952) (lf 1630279) (lf 1630279)) (node (lf 15906676933) (lf 7305550239107557474312) (lf 15906676933) (lf 15906676933))) (node (node (lf 1155085) (lf 954846689523949592) (lf 130855843250256) (lf 1155085)) (node (lf 130303739125925) (lf 783712102170083356) (lf 130303739125925) (lf 130303739125925)) (node (lf 53331750395921) (lf 972862741596012564) (lf 53331750395921) (lf 53331750395921)) (node (lf 140753462198480) (lf 7231952413996934955016) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 114358941237384) (lf 963877534184423468) (lf 7231952430489609371686) (lf 114358941237384)) (node (lf 134702591025301) (lf 123155906297886) (lf 134702591025301) (lf 134702591025301)) (node (lf 9076798002144061472918) (lf 1130512369127571492) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2105569) (lf 1044912086343614476) (lf 2105569) (lf 2105569))) (node (node (lf 31337759301653) (lf 1008922875703066708) (lf 7969930289725995352120) (lf 31337759301653)) (node (lf 4362575901) (lf 116560312827956) (lf 4362575901) (lf 4362575901)) (node (lf 15101304989) (lf 1130517868833275972) (lf 15101304989) (lf 15101304989)) (node (lf 3359031) (lf 107762072190996) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13221568645) (lf 3162487) (lf 101166210285606) (lf 13221568645)) (node (lf 126455045701766) (lf 7084261376612771282968) (lf 126455045701766) (lf 126455045701766)) (node (lf 44535120453641) (lf 828747552983023628) (lf 44535120453641) (lf 44535120453641)) (node (lf 15638257863) (lf 7674521149379438624776) (lf 15638257863) (lf 15638257863))) (node (node (lf 95118293049477) (lf 85766739353628) (lf 135256305746036) (lf 95118293049477)) (node (lf 61026049810471) (lf 954848888547278876) (lf 61026049810471) (lf 61026049810471)) (node (lf 48933972369477) (lf 891797948437413910) (lf 48933972369477) (lf 48933972369477)) (node (lf 16443662549) (lf 8781541966586139164680) (lf 16443662549) (lf 16443662549))) (node (node (lf 46732801155093) (lf 107214463926324) (lf 8707908129171172032550) (lf 46732801155093)) (node (lf 11437512781245633052694) (lf 105564659515436) (lf 11437512781245633052694) (lf 11437512781245633052694)) (node (lf 123709622509781) (lf 891803996086911014) (lf 123709622509781) (lf 123709622509781)) (node (lf 3482023) (lf 8707836057283482812428) (lf 3482023) (lf 3482023))) (node (node (lf 119307280507017) (lf 6346364587667236257808) (lf 9445705851019532632132) (lf 119307280507017)) (node (lf 532543) (lf 8265105220901695832128) (lf 532543) (lf 532543)) (node (lf 12986944728738600517712) (lf 1130531063107223622) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3178821) (lf 7969822183543728963604) (lf 3178821) (lf 3178821)))) (node (node (node (lf 9597689991) (lf 734172510832263184) (lf 15972810800) (lf 9597689991)) (node (lf 7046897701) (lf 810731500642664472) (lf 7046897701) (lf 7046897701)) (node (lf 630859) (lf 10403037198) (lf 630859) (lf 630859)) (node (lf 15906726059) (lf 140746616209416) (lf 15906726059) (lf 15906726059))) (node (node (lf 96217938927759) (lf 783715955963707422) (lf 1098968476816900132) (lf 96217938927759)) (node (lf 35737416622097) (lf 94568603549726) (lf 35737416622097) (lf 35737416622097)) (node (lf 121510599237781) (lf 1269808) (lf 121510599237781) (lf 121510599237781)) (node (lf 17249001705) (lf 9003056017858387312648) (lf 17249001705) (lf 17249001705))) (node (node (lf 99516339626117) (lf 954870336271843392) (lf 1044942872669356080) (lf 99516339626117)) (node (lf 12953526425) (lf 98967723868206) (lf 12953526425) (lf 12953526425)) (node (lf 778315) (lf 138001057775664) (lf 778315) (lf 778315)) (node (lf 3326229) (lf 127552879132686) (lf 3326229) (lf 3326229))) (node (node (lf 1269907) (lf 7084261372214724771856) (lf 8707908152260916215888) (lf 1269907)) (node (lf 11806492703664705601584) (lf 123159530176596) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 1153045214564909264) (lf 1130537660848177232) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3490125) (lf 738672805482364950) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1106053) (lf 3473755) (lf 7674674279463350894614) (lf 1106053)) (node (lf 105014031999119) (lf 7822230214356251344912) (lf 105014031999119) (lf 105014031999119)) (node (lf 55531042086981) (lf 1130511267736879112) (lf 55531042086981) (lf 55531042086981)) (node (lf 7852597349) (lf 76974940848136) (lf 7852597349) (lf 7852597349))) (node (node (lf 684626317392527492) (lf 774708756306296856) (lf 140750642741316) (lf 684626317392527492)) (node (lf 59926672416811) (lf 6641539521041959993372) (lf 59926672416811) (lf 59926672416811)) (node (lf 12322920488879407054918) (lf 10403086356) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 17248936173) (lf 9445480638052814864392) (lf 17248936173) (lf 17248936173))) (node (node (lf 10035389073414974177288) (lf 810742495423397932) (lf 9003056033251550101540) (lf 10035389073414974177288)) (node (lf 93089501971846011145191444) (lf 105563719991326) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 103366625961301253300994070) (lf 16846323828) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1153056760108089528) (lf 135249326424076) (lf 1153056760108089528) (lf 1153056760108089528))) (node (node (lf 118208171548823) (lf 116553870311491) (lf 1153040260453302320) (lf 118208171548823)) (node (lf 1564827) (lf 8265006135112823734324) (lf 1564827) (lf 1564827)) (node (lf 1810525) (lf 891813891691561016) (lf 1810525) (lf 1810525)) (node (lf 3457325) (lf 7969885230639977381902) (lf 3457325) (lf 3457325)))) (node (node (node (lf 872488965) (lf 3211625) (lf 91270471270436) (lf 872488965)) (node (lf 3557072901) (lf 117657408552976) (lf 3557072901) (lf 3557072901)) (node (lf 98531217821732469624815622) (lf 1153059502443986952) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15369543845) (lf 81372987424776) (lf 15369543845) (lf 15369543845))) (node (node (lf 24740957921293) (lf 10200834072) (lf 129756868477016) (lf 24740957921293)) (node (lf 1062952877763674276) (lf 810733699934355484) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1728595) (lf 1130534358286712852) (lf 1728595) (lf 1728595)) (node (lf 7986913395) (lf 8560117987306438590472) (lf 7986913395) (lf 7986913395))) (node (node (lf 10134659219) (lf 13087637548) (lf 9002839861568947552294) (lf 10134659219)) (node (lf 9002857885867424759956) (lf 7084360466799689891884) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 48934106603593) (lf 1062939682415673380) (lf 48934106603593) (lf 48934106603593)) (node (lf 3162371) (lf 8560117989505461846028) (lf 3162371) (lf 3162371))) (node (node (lf 31337759285257) (lf 14228414548) (lf 7969885260326791331908) (lf 31337759285257)) (node (lf 499765) (lf 105558217130048) (lf 499765) (lf 499765)) (node (lf 794719) (lf 1130531062973005892) (lf 794719) (lf 794719)) (node (lf 3391803) (lf 127553281785876) (lf 3391803) (lf 3391803)))) (node (node (node (lf 11074183301) (lf 3187075) (lf 127554489745446) (lf 11074183301)) (node (lf 2617548809) (lf 8264852997332330070040) (lf 2617548809) (lf 2617548809)) (node (lf 48933703852101) (lf 936833944040112140) (lf 48933703852101) (lf 48933703852101)) (node (lf 16040911015) (lf 90169080578056) (lf 16040911015) (lf 16040911015))) (node (node (lf 774704907479523466) (lf 107212853313564) (lf 6789149506826970382372) (lf 774704907479523466)) (node (lf 131403384938639) (lf 8265096193911231774748) (lf 131403384938639) (lf 131403384938639)) (node (lf 64327135158293) (lf 1130522263792844822) (lf 64327135158293) (lf 64327135158293)) (node (lf 16443416757) (lf 7969930263337716285448) (lf 16443416757) (lf 16443416757))) (node (node (lf 86321931657363) (lf 1008913530995081268) (lf 882806686598234160) (lf 86321931657363)) (node (lf 466997) (lf 11543314476) (lf 466997) (lf 466997)) (node (lf 123709622509721) (lf 1130522264866586662) (lf 123709622509721) (lf 123709622509721)) (node (lf 3211529) (lf 82472901722126) (lf 3211529) (lf 3211529))) (node (node (lf 119309428007049) (lf 684626313029550096) (lf 8560226107782356140102) (lf 119309428007049)) (node (lf 516127) (lf 622664) (lf 516127) (lf 516127)) (node (lf 12987084341976316444752) (lf 1130534361642156102) (lf 12987084341976316444752) (lf 12987084341976316444752)) (node (lf 3293509) (lf 8560226080294565445652) (lf 3293509) (lf 3293509)))) (node (node (node (lf 10134610055) (lf 810737552788455440) (lf 107764488110136) (lf 10134610055)) (node (lf 7046832137) (lf 7822284261949826400280) (lf 7046832137) (lf 7046832137)) (node (lf 59928551710789) (lf 85221681004558) (lf 59928551710789) (lf 59928551710789)) (node (lf 1941613) (lf 7305649318299359805448) (lf 1941613) (lf 1941613))) (node (node (lf 711647915559436422) (lf 878307491057238046) (lf 8707691955289546227748) (lf 711647915559436422)) (node (lf 4362477585) (lf 783713201681711134) (lf 4362477585) (lf 4362477585)) (node (lf 134704470204565) (lf 13153894427) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577798329) (lf 78074720927756) (lf 16577798329) (lf 16577798329))) (node (node (lf 6641530511650192507012) (lf 1008911876090257472) (lf 936857579513495600) (lf 6641530511650192507012)) (node (lf 499755) (lf 8265006131814288850990) (lf 499755) (lf 499755)) (node (lf 12765570287955020955674) (lf 138001997414448) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3522841) (lf 140747018862606) (lf 3522841) (lf 3522841))) (node (node (lf 10478164998020038606868) (lf 8264852992934283558928) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1153027620231151800) (lf 698136016694919176) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 106994141370981130044981282) (lf 1044953871208480856) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3457359) (lf 9076536757075279380502) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1597573) (lf 3375457) (lf 8560172038198548529174) (lf 1597573)) (node (lf 999903581552459918) (lf 864770298393133072) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 97926681079912863791333380) (lf 1130517864806744072) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315693605) (lf 7305541231908302716936) (lf 7315693605) (lf 7315693605))) (node (node (lf 83572548509828) (lf 864780748853870616) (lf 129755660517446) (lf 83572548509828)) (node (lf 59926672416781) (lf 7895918118056491204636) (lf 59926672416781) (lf 59926672416781)) (node (lf 5436448841) (lf 1130494775867523092) (lf 5436448841) (lf 5436448841)) (node (lf 17248936145) (lf 936823494652854280) (lf 17248936145) (lf 17248936145))) (node (node (lf 10035389090457605734408) (lf 878307491996762156) (lf 882796790993518630) (lf 10035389090457605734408)) (node (lf 101716973740197) (lf 10603790366) (lf 101716973740197) (lf 101716973740197)) (node (lf 122610110881943) (lf 17181925504) (lf 122610110881943) (lf 122610110881943)) (node (lf 8658002029) (lf 8560027917512914272268) (lf 8658002029) (lf 8658002029))) (node (node (lf 711652314142883974) (lf 123156241842252) (lf 1153056753127964720) (lf 711652314142883974)) (node (lf 2056371) (lf 963869282075738164) (lf 2056371) (lf 2056371)) (node (lf 6510321693) (lf 1130522266074546232) (lf 6510321693) (lf 6510321693)) (node (lf 3408175) (lf 8781623034677966864398) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1409392645) (lf 3309933) (lf 114360215797796) (lf 1409392645)) (node (lf 1026919682631049378) (lf 7084252369413516525592) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 126457193447558) (lf 10403020812) (lf 126457193447558) (lf 126457193447558)) (node (lf 7047274567) (lf 7969660047360073564168) (lf 7047274567) (lf 7047274567))) (node (node (lf 42334217805837) (lf 734173611149213724) (lf 129757942218856) (lf 42334217805837)) (node (lf 1062952877763625100) (lf 864776895462899740) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 7718232147) (lf 16845553686) (lf 7718232147) (lf 7718232147)) (node (lf 16577880243) (lf 8560172030501967134728) (lf 16577880243) (lf 16577880243))) (node (node (lf 14161207443) (lf 1008901980485607470) (lf 9445615762534310641702) (lf 14161207443)) (node (lf 3825623063) (lf 7896017206044386557996) (lf 3825623063) (lf 3825623063)) (node (lf 48934106505241) (lf 1107975678689460260) (lf 48934106505241) (lf 48934106505241)) (node (lf 3260675) (lf 7674728317161321299980) (lf 3260675) (lf 3260675))) (node (node (lf 10330428896601853558792) (lf 14362001443) (lf 7969930296323065118788) (lf 10330428896601853558792)) (node (lf 12953559221) (lf 12885491776) (lf 12953559221) (lf 12953559221)) (node (lf 778271) (lf 1130534361507938372) (lf 778271) (lf 778271)) (node (lf 3350935) (lf 140747421515796) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1006706695) (lf 3416479) (lf 140748629475366) (lf 1006706695)) (node (lf 7046832167) (lf 7895981166252251250712) (lf 7046832167) (lf 7046832167)) (node (lf 48933166948361) (lf 1130531059214909452) (lf 48933166948361) (lf 48933166948361)) (node (lf 1908841) (lf 107761266884616) (lf 1908841) (lf 1908841))) (node (node (lf 25840603766799) (lf 963877533110681628) (lf 8707610890496253411364) (lf 25840603766799)) (node (lf 1071961176664260750) (lf 6420241643651337650206) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 64327135043605) (lf 1130534358420930582) (lf 64327135043605) (lf 64327135043605)) (node (lf 1684411689229664342) (lf 9076734907762302648328) (lf 1684411689229664342) (lf 1684411689229664342))) (node (node (lf 117108525670547) (lf 105564055601216) (lf 1044936275599491120) (lf 117108525670547)) (node (lf 466969) (lf 11543347244) (lf 466969) (lf 466969)) (node (lf 14564368537) (lf 1130533259983028262) (lf 14564368537) (lf 14564368537)) (node (lf 3375377) (lf 90169483231246) (lf 3375377) (lf 3375377))) (node (node (lf 7969822186296669536392) (lf 6641530507245635469328) (lf 8707836089169320017990) (lf 7969822186296669536392)) (node (lf 12819226783) (lf 14362001480) (lf 12819226783) (lf 12819226783)) (node (lf 123709890961617) (lf 1153059506604736582) (lf 123709890961617) (lf 123709890961617)) (node (lf 3260743) (lf 107762206408726) (lf 3260743) (lf 3260743)))) (node (node (node (lf 13355901063) (lf 89619861930000) (lf 127555697705016) (lf 13355901063)) (node (lf 10920940896786848202760) (lf 83567984574488) (lf 10920940896786848202760) (lf 10920940896786848202760)) (node (lf 59928820162573) (lf 882790748645785614) (lf 59928820162573) (lf 59928820162573)) (node (lf 13429720636300764741676) (lf 9002749773083725561864) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 783713206178758790) (lf 86866519416862) (lf 8560172045895129923620) (lf 783713206178758790)) (node (lf 16308936883) (lf 95668115193886) (lf 16308936883) (lf 16308936883)) (node (lf 9002984002601856041108) (lf 16845946950) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 17248985273) (lf 81373255860236) (lf 17248985273) (lf 17248985273))) (node (node (lf 7822230220957683957892) (lf 13087801408) (lf 1098987168514752560) (lf 7822230220957683957892)) (node (lf 516123) (lf 11677532206) (lf 516123) (lf 516123)) (node (lf 2056413) (lf 138003205521456) (lf 2056413) (lf 2056413)) (node (lf 3473693) (lf 747675606690611214) (lf 3473693) (lf 3473693))) (node (node (lf 121506572181645) (lf 7084324422609508073488) (lf 121506572181645) (lf 121506572181645)) (node (lf 140750441906360) (lf 1130485978969063432) (lf 140750441906360) (lf 140750441906360)) (node (lf 1876163) (lf 1130537661385048152) (lf 1876163) (lf 1876163)) (node (lf 3473749) (lf 7674593214670058078230) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 1597575) (lf 3490145) (lf 8560181045397803286550) (lf 1597575)) (node (lf 352291) (lf 79169938063376) (lf 352291) (lf 352291)) (node (lf 116561454579844) (lf 1130531058946473992) (lf 116561454579844) (lf 116561454579844)) (node (lf 15906709733) (lf 6051171642093026263048) (lf 15906709733) (lf 15906709733))) (node (node (lf 13624254603) (lf 107212584845336) (lf 140750776959046) (lf 13624254603)) (node (lf 90673421184014633310388236) (lf 774704902646890524) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 5436416017) (lf 891797948303196180) (lf 5436416017) (lf 5436416017)) (node (lf 17248886993) (lf 1071931485487235080) (lf 17248886993) (lf 17248886993))) (node (node (lf 114908697043081) (lf 107213927055404) (lf 1044926379994775590) (lf 114908697043081)) (node (lf 103916265447573) (lf 10603823134) (lf 103916265447573) (lf 103916265447573)) (node (lf 9076798002144061571270) (lf 828752501791981604) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1711438234393477180) (lf 7305658327697637818380) (lf 1711438234393477180) (lf 1711438234393477180))) (node (node (lf 963857191877664902) (lf 622659) (lf 8560172056890246201400) (lf 963857191877664902)) (node (lf 9224227824150015983770) (lf 1008905279020564532) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 761933) (lf 1130537659237564472) (lf 761933) (lf 761933)) (node (lf 3424565) (lf 90169885884436) (lf 3424565) (lf 3424565)))) (node (node (node (lf 4630814725) (lf 3482023) (lf 134151425392676) (lf 4630814725)) (node (lf 385063) (lf 8264843990133075312664) (lf 385063) (lf 385063)) (node (lf 57729259987013) (lf 747682759690207244) (lf 57729259987013) (lf 57729259987013)) (node (lf 7986798663) (lf 6124994647185017716744) (lf 7986798663) (lf 7986798663))) (node (node (lf 95118293049483) (lf 864780749122306076) (lf 134156257230956) (lf 95118293049483)) (node (lf 61026184060971) (lf 105563585773596) (lf 61026184060971) (lf 61026184060971)) (node (lf 16309215443) (lf 85222217875478) (lf 16309215443) (lf 16309215443)) (node (lf 7852679221) (lf 7674737322161552801800) (lf 7852679221) (lf 7852679221))) (node (node (lf 29139004465171) (lf 864790088998453300) (lf 8560262118987189125158) (lf 29139004465171)) (node (lf 7986274327) (lf 864785691555921964) (lf 7986274327) (lf 7986274327)) (node (lf 53332287234073) (lf 828753601303609382) (lf 53332287234073) (lf 53332287234073)) (node (lf 3326211) (lf 7969885229540465754124) (lf 3326211) (lf 3326211))) (node (node (lf 84122774184073) (lf 15033720928) (lf 9445669822222513602628) (lf 84122774184073)) (node (lf 12685058205) (lf 12885524544) (lf 12685058205) (lf 12685058205)) (node (lf 123160269340830) (lf 1130517868967493702) (lf 123160269340830) (lf 123160269340830)) (node (lf 3473729) (lf 1153002877057630228) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1543626759) (lf 3539325) (lf 13959299120) (lf 1543626759)) (node (lf 3825606693) (lf 783709903146827800) (lf 3825606693) (lf 3825606693)) (node (lf 57729796874249) (lf 1130534357749841932) (lf 57729796874249) (lf 57729796874249)) (node (lf 1925227) (lf 127552476479496) (lf 1925227) (lf 1925227))) (node (node (lf 87420906365067) (lf 13087506460) (lf 828752495148138532) (lf 87420906365067)) (node (lf 35737416622125) (lf 774706002426953758) (lf 35737416622125) (lf 35737416622125)) (node (lf 102762974726246480931749908) (lf 16845668388) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 17249001717) (lf 9002983960264349253640) (lf 17249001717) (lf 17249001717))) (node (node (lf 117108525703317) (lf 105558217089088) (lf 1153022668266995760) (lf 117108525703317)) (node (lf 4362543129) (lf 117659287601196) (lf 4362543129) (lf 4362543129)) (node (lf 761939) (lf 1130537658029604902) (lf 761939) (lf 761939)) (node (lf 3490065) (lf 107761669537806) (lf 3490065) (lf 3490065))) (node (node (lf 237595) (lf 85771570872336) (lf 8560262142076933308496) (lf 237595)) (node (lf 70922862534705) (lf 14362001484) (lf 70922862534705) (lf 70922862534705)) (node (lf 9445746397716005191888) (lf 1062963871671484496) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3375437) (lf 127553416003606) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1677860873) (lf 954842291477438480) (lf 108864805060676) (lf 1677860873)) (node (lf 7181033515) (lf 10201169944) (lf 7181033515) (lf 7181033515)) (node (lf 100344827885064449117683724) (lf 1130517865209397262) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1957999) (lf 7231871349203642138632) (lf 1957999) (lf 1957999))) (node (node (lf 44531361898509) (lf 1008895937332641822) (lf 9076689887159191650340) (lf 44531361898509)) (node (lf 31339638579221) (lf 7896017198347805163550) (lf 31339638579221) (lf 31339638579221)) (node (lf 65426915254355) (lf 16846094424) (lf 65426915254355) (lf 65426915254355)) (node (lf 17248887001) (lf 9395634188) (lf 17248887001) (lf 17248887001))) (node (node (lf 2080579607) (lf 116559171977288) (lf 1044949469739221040) (lf 2080579607)) (node (lf 11584834534455200006170) (lf 8265096203806836424750) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 2056415) (lf 138004547862576) (lf 2056415) (lf 2056415)) (node (lf 3408159) (lf 9002758783581515202574) (lf 3408159) (lf 3408159))) (node (node (lf 990895282651873420) (lf 94567664025616) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 614467) (lf 1130493675550572552) (lf 614467) (lf 614467)) (node (lf 1892547) (lf 1130534363923857512) (lf 1892547) (lf 1892547)) (node (lf 3408215) (lf 828744798566744086) (lf 3408215) (lf 3408215)))))) (node (node (node (node (node (lf 286725) (lf 3359067) (lf 1107967979624464406) (lf 286725)) (node (lf 10551960982613777399830) (lf 7084360451406527102992) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1728707) (lf 828747552714588168) (lf 1728707) (lf 1728707)) (node (lf 1990819) (lf 1130534364192292972) (lf 1990819) (lf 1990819))) (node (node (lf 84122371432583) (lf 13087408144) (lf 130855037943876) (lf 84122371432583)) (node (lf 15772016811) (lf 123155503644696) (lf 15772016811) (lf 15772016811)) (node (lf 5436399631) (lf 1130534357884059662) (lf 5436399631) (lf 5436399631)) (node (lf 16040911023) (lf 8707610875103090622472) (lf 16040911023) (lf 16040911023))) (node (node (lf 44531361882121) (lf 783720904101576748) (lf 9076770951952484466724) (lf 44531361882121)) (node (lf 64325255864357) (lf 7822284265248361283614) (lf 64325255864357) (lf 64325255864357)) (node (lf 65426781003799) (lf 15973179502) (lf 65426781003799) (lf 65426781003799)) (node (lf 1153056760913526968) (lf 118756651761676) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 87421443301523) (lf 589891) (lf 1071975465952673840) (lf 87421443301523)) (node (lf 2056381) (lf 864790089333997620) (lf 2056381) (lf 2056381)) (node (lf 2056395) (lf 135250333057072) (lf 2056395) (lf 2056395)) (node (lf 3457321) (lf 7305793436785970806798) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1597587) (lf 3309923) (lf 9002983967960930648086) (lf 1597587)) (node (lf 1466531) (lf 9664299024) (lf 1466531) (lf 1466531)) (node (lf 5839069255) (lf 1107970729612066824) (lf 5839069255) (lf 5839069255)) (node (lf 15906676901) (lf 7969633025762309292040) (lf 15906676901) (lf 15906676901))) (node (node (lf 42332338626571) (lf 963859940656201752) (lf 135253889826896) (lf 42332338626571)) (node (lf 130304812884133) (lf 95667980976156) (lf 130304812884133) (lf 130304812884133)) (node (lf 53331750363153) (lf 1130522263658627092) (lf 53331750363153) (lf 53331750363153)) (node (lf 140753462165712) (lf 7305739390291907379208) (lf 140753462165712) (lf 140753462165712))) (node (node (lf 114358941221000) (lf 1008900880973979692) (lf 7969822193439333613606) (lf 114358941221000)) (node (lf 134702322458773) (lf 7084333445201925619756) (lf 134702322458773) (lf 134702322458773)) (node (lf 9076798001593970114710) (lf 972867689868099620) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2105537) (lf 1062926485121531916) (lf 2105537) (lf 2105537))) (node (node (lf 48929945346069) (lf 1008922871206674499) (lf 8560226100085774745656) (lf 48929945346069)) (node (lf 532541) (lf 8265105214304626065460) (lf 532541) (lf 532541)) (node (lf 14832803997) (lf 972885282054144068) (lf 14832803997) (lf 14832803997)) (node (lf 3408183) (lf 108861583835156) (lf 3408183) (lf 3408183)))) (node (node (node (lf 10000375941) (lf 3211639) (lf 108862791794726) (lf 10000375941)) (node (lf 1035923583015338118) (lf 711652308840333336) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 57730333745223) (lf 882790748511567884) (lf 57730333745223) (lf 57730333745223)) (node (lf 15638257831) (lf 7969669054559328321544) (lf 15638257831) (lf 15638257831))) (node (node (lf 6346382602072256233604) (lf 107212853280796) (lf 140753863966836) (lf 6346382602072256233604)) (node (lf 61026049810447) (lf 963856087936237596) (lf 61026049810447) (lf 61026049810447)) (node (lf 48933972369429) (lf 1130512368188047382) (lf 48933972369429) (lf 48933972369429)) (node (lf 16443662517) (lf 9002902895471056437256) (lf 16443662517) (lf 16443662517))) (node (node (lf 46731190509573) (lf 954862087988478004) (lf 9003056034351061729318) (lf 46731190509573)) (node (lf 11437512784544570589206) (lf 94563100852268) (lf 11437512784544570589206) (lf 11437512784544570589206)) (node (lf 14564384981) (lf 1130512369261789222) (lf 14564384981) (lf 14564384981)) (node (lf 3514795) (lf 8707908114877520871436) (lf 3514795) (lf 3514795))) (node (node (lf 119309428007063) (lf 6420151563962208682000) (lf 8707908145663846449220) (lf 119309428007063)) (node (lf 4362592303) (lf 117660629778496) (lf 4362592303) (lf 4362592303)) (node (lf 12987084341976450695256) (lf 1062958374113345606) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 3195205) (lf 8560117993903508357140) (lf 3195205) (lf 3195205)))) (node (node (node (lf 10134560903) (lf 734173610343907344) (lf 16375513136) (lf 10134560903)) (node (lf 7046733833) (lf 810731500911099928) (lf 7046733833) (lf 7046733833)) (node (lf 876619) (lf 16845488142) (lf 876619) (lf 876619)) (node (lf 16040943819) (lf 6125057697579801018376) (lf 16040943819) (lf 16040943819))) (node (node (lf 96217938911371) (lf 810734798842003486) (lf 1107975676205858852) (lf 96217938911371)) (node (lf 4362477613) (lf 6641611579735509680158) (lf 4362477613) (lf 4362477613)) (node (lf 134704738771141) (lf 2056240) (lf 134704738771141) (lf 134704738771141)) (node (lf 17249001689) (lf 9076842994153359736840) (lf 17249001689) (lf 17249001689))) (node (node (lf 117108525670533) (lf 963875884313002048) (lf 1062957271447273520) (lf 117108525670533)) (node (lf 105565532881048) (lf 864786790799114286) (lf 105565532881048) (lf 105565532881048)) (node (lf 680011) (lf 107762541953072) (lf 680011) (lf 680011)) (node (lf 3375385) (lf 129751902421006) (lf 3375385) (lf 3375385))) (node (node (lf 1269899) (lf 711647910793822224) (lf 9076843033735778336848) (lf 1269899)) (node (lf 11806492703664705568816) (lf 123159664394326) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 1153045214430691536) (lf 1107999867945271376) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 3539277) (lf 7305649325995941199894) (lf 3539277) (lf 3539277))))) (node (node (node (node (lf 1138821) (lf 3490139) (lf 7969822184643240591382) (lf 1138821)) (node (lf 855771350710796430) (lf 8264952072126085890064) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 46734412128261) (lf 891797947497889800) (lf 46734412128261) (lf 46734412128261)) (node (lf 7047258181) (lf 6124949611188743929864) (lf 7047258181) (lf 7047258181))) (node (node (lf 79174032212100) (lf 878296495538143256) (lf 114362497499206) (lf 79174032212100)) (node (lf 59926403964941) (lf 7084261378811794538524) (lf 59926403964941) (lf 59926403964941)) (node (lf 12322848423588385046542) (lf 16845537300) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 16040960209) (lf 828737101985349640) (lf 16040960209) (lf 16040960209))) (node (node (lf 82209907429028706310520840) (lf 878300894926897196) (lf 9445777891021384646692) (lf 82209907429028706310520840)) (node (lf 93091568025198314593337380) (lf 86866519457822) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 119311441748167) (lf 16510050422) (lf 119311441748167) (lf 119311441748167)) (node (lf 1153055660596461752) (lf 140746884644876) (lf 1153055660596461752) (lf 1153055660596461752))) (node (node (lf 118207768879239) (lf 116561319460940) (lf 1099005860212703280) (lf 118207768879239)) (node (lf 2056383) (lf 105565196386356) (lf 2056383) (lf 2056383)) (node (lf 6510321749) (lf 1130512370469748792) (lf 6510321749) (lf 6510321749)) (node (lf 3506477) (lf 8560181040999756775438) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1409359877) (lf 3309929) (lf 11006246948) (lf 1409359877)) (node (lf 99517413499013) (lf 123154966773776) (lf 99517413499013) (lf 99517413499013)) (node (lf 127008023044231) (lf 698136016963354636) (lf 127008023044231) (lf 127008023044231)) (node (lf 9003074085041038983332) (lf 666607514862911496) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 42333143965709) (lf 10939990040) (lf 130856380121176) (lf 42333143965709)) (node (lf 1062944631225090188) (lf 8264952078723155656732) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 5839167571) (lf 1098963531162615828) (lf 5839167571) (lf 5839167571)) (node (lf 16577896691) (lf 7305793433487435923464) (lf 16577896691) (lf 16577896691))) (node (node (lf 12013707411) (lf 864786796906020910) (lf 9445561719338782097446) (lf 12013707411)) (node (lf 9002839869819446395028) (lf 810742495758942252) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 48934106603545) (lf 1130533259848810532) (lf 48934106603545) (lf 48934106603545)) (node (lf 3187075) (lf 8707691942095406694412) (lf 3187075) (lf 3187075))) (node (node (lf 48929945329673) (lf 14227767363) (lf 8560181070686570725444) (lf 48929945329673)) (node (lf 4094009373) (lf 954868679756546112) (lf 4094009373) (lf 4094009373)) (node (lf 6510338079) (lf 1062957274601717828) (lf 6510338079) (lf 6510338079)) (node (lf 3440955) (lf 129752305074196) (lf 3440955) (lf 3440955)))) (node (node (node (lf 13221666949) (lf 3219847) (lf 130853024677926) (lf 13221666949)) (node (lf 7046750245) (lf 86871619387416) (lf 7046750245) (lf 7046750245)) (node (lf 57729796874309) (lf 1130517865075179532) (lf 57729796874309) (lf 57729796874309)) (node (lf 16577781959) (lf 91268592222216) (lf 16577781959) (lf 16577781959))) (node (node (lf 774704907278172292) (lf 954852741669879836) (lf 7305658340891777351716) (lf 774704907278172292)) (node (lf 855780147877691534) (lf 116558702215196) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 64327403610181) (lf 1044920335768289302) (lf 64327403610181) (lf 64327403610181)) (node (lf 1103514964915290292) (lf 8560226073697495678984) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 99516071190675) (lf 12080930868) (lf 891813885987192880) (lf 99516071190675)) (node (lf 3825639449) (lf 954857684640301100) (lf 3825639449) (lf 3825639449)) (node (lf 14564384921) (lf 1044926383417786406) (lf 14564384921) (lf 14564384921)) (node (lf 3326217) (lf 6124994650483552600078) (lf 3326217) (lf 3326217))) (node (node (lf 828746454143238280) (lf 684626313297985552) (lf 8707800060372300988486) (lf 828746454143238280)) (node (lf 4228243487) (lf 963886874261880904) (lf 4228243487) (lf 4228243487)) (node (lf 123710025179345) (lf 1130537660177088582) (lf 123710025179345) (lf 123710025179345)) (node (lf 3342661) (lf 90170020102166) (lf 3342661) (lf 3342661)))) (node (node (node (lf 11208351879) (lf 810727102260609040) (lf 108863999754296) (lf 11208351879)) (node (lf 7046897673) (lf 7896071238244798824472) (lf 7046897673) (lf 7046897673)) (node (lf 59928551710733) (lf 137998239137806) (lf 59928551710733) (lf 59928551710733)) (node (lf 7315742797) (lf 7969732104954111623176) (lf 7315742797) (lf 7315742797))) (node (node (lf 783705509597364358) (lf 89620801454110) (lf 9445561718239270469668) (lf 783705509597364358)) (node (lf 11215908654132681342992) (lf 7822203200455068467230) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 9003002018649834406084) (lf 13154607172) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16577667257) (lf 7231763265011608305676) (lf 16577667257) (lf 16577667257))) (node (node (lf 7822122132367603810436) (lf 12885426211) (lf 972886377069330480) (lf 7822122132367603810436)) (node (lf 499739) (lf 105564793733166) (lf 499739) (lf 499739)) (node (lf 1827037) (lf 114359611818032) (lf 1827037) (lf 1827037)) (node (lf 3375389) (lf 6125057700878335901710) (lf 3375389) (lf 3375389))) (node (node (lf 10478164998020038606860) (lf 86871082516496) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1153027620231151800) (lf 1130481580922486792) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1892581) (lf 1130531064315183192) (lf 1892581) (lf 1892581)) (node (lf 3375445) (lf 747680004737122326) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1138823) (lf 3408225) (lf 8707745990788493377558) (lf 1138823)) (node (lf 8191210140077751713934) (lf 7822284257551779889168) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 97926681115941660810297348) (lf 972862740790706184) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852564549) (lf 7969624018563054534664) (lf 7852564549) (lf 7852564549))) (node (node (lf 1006739467) (lf 878307490654584856) (lf 130855172161606) (lf 1006739467)) (node (lf 59926403915789) (lf 86871887822876) (lf 59926403915789) (lf 59926403915789)) (node (lf 6510223437) (lf 137998641790996) (lf 6510223437) (lf 6510223437)) (node (lf 17248919785) (lf 972852292208689160) (lf 17248919785) (lf 17248919785))) (node (node (lf 79724190736521) (lf 107213927022636) (lf 891803990382477350) (lf 79724190736521)) (node (lf 101716973740181) (lf 954849988058906654) (lf 101716973740181) (lf 101716973740181)) (node (lf 135804250415303) (lf 747687708499165220) (lf 135804250415303) (lf 135804250415303)) (node (lf 1711438234930479196) (lf 8707601870102859120652) (lf 1711438234930479196) (lf 1711438234930479196))) (node (node (lf 7895918115861830975622) (lf 123151745384515) (lf 7305793459875714990136) (lf 7895918115861830975622)) (node (lf 1400987) (lf 12080185396) (lf 1400987) (lf 1400987)) (node (lf 6241820749) (lf 1130531062167699512) (lf 6241820749) (lf 6241820749)) (node (lf 3326257) (lf 82473304375316) (lf 3326257) (lf 3326257)))) (node (node (node (lf 4630618117) (lf 3342701) (lf 118758262374436) (lf 4630618117)) (node (lf 1026915284114751620) (lf 702645109585575960) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1035945575395639430) (lf 16845471756) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7047274535) (lf 8559955857719852957704) (lf 7047274535) (lf 7047274535))) (node (node (lf 81000834017446539126980612) (lf 774708756574732316) (lf 130857453863016) (lf 81000834017446539126980612)) (node (lf 1433647) (lf 7822284264148849655836) (lf 1433647) (lf 1433647)) (node (lf 14430150867) (lf 738675561106538518) (lf 14430150867) (lf 14430150867)) (node (lf 16309182643) (lf 8707745983091911983112) (lf 16309182643) (lf 16309182643))) (node (node (lf 7748434236364146507923) (lf 11678277678) (lf 8560181054193896308774) (lf 7748434236364146507923)) (node (lf 3825524759) (lf 8264952087519248678956) (lf 3825524759) (lf 3825524759)) (node (lf 53332287332425) (lf 1153011674963247140) (lf 53332287332425) (lf 53332287332425)) (node (lf 3285391) (lf 7969876222341210996748) (lf 3285391) (lf 3285391))) (node (node (lf 10330573028832560988180) (lf 14362632278) (lf 8560226106682844512324) (lf 10330573028832560988180)) (node (lf 12953559213) (lf 954868679756578880) (lf 12953559213) (lf 12953559213)) (node (lf 15101321431) (lf 1130537660042870852) (lf 15101321431) (lf 15101321431)) (node (lf 3375425) (lf 9445471637450629873684) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1543577607) (lf 3441021) (lf 12348489776) (lf 1543577607)) (node (lf 3825524745) (lf 8264916047727113371672) (lf 3825524745) (lf 3825524745)) (node (lf 57729259970569) (lf 1062934733606715404) (lf 57729259970569) (lf 57729259970569)) (node (lf 1621353597059760200) (lf 108860778528776) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 2080514063) (lf 1008895937198424092) (lf 8781397866791225835556) (lf 2080514063)) (node (lf 1071961176664227982) (lf 6641602572536254922782) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 102762974726248130400632900) (lf 1130537656955863062) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16577880279) (lf 9445669789237164769288) (lf 16577880279) (lf 16577880279))) (node (node (lf 117110136283283) (lf 105557948653632) (lf 1062950674377408560) (lf 117110136283283)) (node (lf 4362543157) (lf 8265096202707324796972) (lf 4362543157) (lf 4362543157)) (node (lf 15101272217) (lf 1071947981182058534) (lf 15101272217) (lf 15101272217)) (node (lf 3408145) (lf 91268994875406) (lf 3408145) (lf 3408145))) (node (node (lf 972878684850667656) (lf 7084252365015470014480) (lf 9445705852119044259910) (lf 972878684850667656)) (node (lf 105565935485086) (lf 15033172040) (lf 105565935485086) (lf 105565935485086)) (node (lf 141302345474265) (lf 1130522267685158992) (lf 141302345474265) (lf 141302345474265)) (node (lf 3293511) (lf 108861718052886) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13356032135) (lf 79169669586960) (lf 129754720993336) (lf 13356032135)) (node (lf 1400875) (lf 954846689523990552) (lf 1400875) (lf 1400875)) (node (lf 59928551661581) (lf 1130511268139532302) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906726061) (lf 9445471630853560107016) (lf 15906726061) (lf 15906726061))) (node (node (lf 1187857) (lf 954852741804097566) (lf 9445615761434799013924) (lf 1187857)) (node (lf 16308920467) (lf 7084360459103108497438) (lf 16308920467) (lf 16308920467)) (node (lf 9003002017000365523092) (lf 13959913552) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16443580633) (lf 82472767504396) (lf 16443580633) (lf 16443580633))) (node (node (lf 7822230220957885309060) (lf 5100863523) (lf 1107994367903711280) (lf 7822230220957885309060)) (node (lf 417835) (lf 963865983540887598) (lf 417835) (lf 417835)) (node (lf 1810587) (lf 127553751547952) (lf 1810587) (lf 1810587)) (node (lf 3490077) (lf 6789149494732342476814) (lf 3490077) (lf 3490077))) (node (node (lf 846763051944411276) (lf 774698305577123856) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1597507) (lf 10402988040) (lf 1597507) (lf 1597507)) (node (lf 1876131) (lf 1062977065811017832) (lf 1876131) (lf 1876131)) (node (lf 3490133) (lf 7969741119849947774998) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 1204363) (lf 3514795) (lf 7969930271034297679894) (lf 1204363)) (node (lf 417827) (lf 954842291477479440) (lf 417827) (lf 417827)) (node (lf 125357547602052) (lf 1130533257969762312) (lf 125357547602052) (lf 125357547602052)) (node (lf 15638241477) (lf 6124958618387998687240) (lf 15638241477) (lf 15638241477))) (node (node (lf 11476787339) (lf 89620398833688) (lf 118761215164496) (lf 11476787339)) (node (lf 90673421238059478307651596) (lf 774704902915325980) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 6510223377) (lf 1130512368053829652) (lf 6510223377) (lf 6510223377)) (node (lf 1153052362330144976) (lf 1098953083654111240) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 79724123619464) (lf 954857689941966892) (lf 1098969576328527910) (lf 79724123619464)) (node (lf 134702859493557) (lf 116558836432926) (lf 134702859493557) (lf 134702859493557)) (node (lf 8191327264458147414166) (lf 1130504672546062372) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1711431637323710524) (lf 8560036924712169029644) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 963857191810515078) (lf 1597516) (lf 9445615772429915291704) (lf 963857191810515078)) (node (lf 1548349) (lf 12080218164) (lf 1548349) (lf 1548349)) (node (lf 6241755165) (lf 891820488761327684) (lf 6241755165) (lf 6241755165)) (node (lf 3473717) (lf 91269397528596) (lf 3473717) (lf 3473717)))) (node (node (node (lf 9463472261) (lf 3178869) (lf 135250937036836) (lf 9463472261)) (node (lf 127005338427527) (lf 85772107743256) (lf 127005338427527) (lf 127005338427527)) (node (lf 40136939708425) (lf 1130494775330652172) (lf 40136939708425) (lf 40136939708425)) (node (lf 6912794663) (lf 675614714117668872) (lf 6912794663) (lf 6912794663))) (node (node (lf 86321394720901) (lf 864776894858919964) (lf 135255768875116) (lf 86321394720901)) (node (lf 26941189316623) (lf 85767007830044) (lf 26941189316623) (lf 26941189316623)) (node (lf 14430134419) (lf 137998776008726) (lf 14430134419) (lf 14430134419)) (node (lf 7852564533) (lf 7969885227341442498568) (lf 7852564533) (lf 7852564533))) (node (node (lf 46731190509587) (lf 98966985834548) (lf 8707836071577133973542) (lf 46731190509587)) (node (lf 11437260579666500304918) (lf 7822284272944942678060) (lf 11437260579666500304918) (lf 11437260579666500304918)) (node (lf 12691760790363645214744) (lf 1130504672680280102) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3350935) (lf 8560226075896518934540) (lf 3350935) (lf 3350935))) (node (node (lf 101715094462613) (lf 15033172035) (lf 8560262135479863541828) (lf 101715094462613)) (node (lf 12684992669) (lf 7896161332227578953792) (lf 12684992669) (lf 12684992669)) (node (lf 1843297) (lf 972886381565771846) (lf 1843297) (lf 1843297)) (node (lf 3506497) (lf 7231952420594004721684) (lf 3506497) (lf 3506497)))) (node (node (node (lf 2617368583) (lf 3383707) (lf 14496235568) (lf 2617368583)) (node (lf 3288637449) (lf 8264925054926368129048) (lf 3288637449) (lf 3288637449)) (node (lf 57730333745161) (lf 1098963530625744908) (lf 57730333745161) (lf 57730333745161)) (node (lf 7449976939) (lf 129751499767816) (lf 7449976939) (lf 7449976939))) (node (node (lf 96216999387275) (lf 774708756708950046) (lf 891802890870849572) (lf 96216999387275)) (node (lf 26941189365777) (lf 7822194193255813709854) (lf 26941189365777) (lf 26941189365777)) (node (lf 119311307530437) (lf 11141341222) (lf 119311307530437) (lf 119311307530437)) (node (lf 16577896681) (lf 9076770936559321677832) (lf 16577896681) (lf 16577896681))) (node (node (lf 99516071190661) (lf 107215269232704) (lf 891820483057057840) (lf 99516071190661)) (node (lf 106115288703129) (lf 123156845821996) (lf 106115288703129) (lf 106115288703129)) (node (lf 761931) (lf 1130538757541249062) (lf 761931) (lf 761931)) (node (lf 3522833) (lf 108861181181966) (lf 3522833) (lf 3522833))) (node (node (lf 253979) (lf 6346391609265000529936) (lf 8707836094666878156880) (lf 253979)) (node (lf 11806208975238779568176) (lf 15033172044) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1013431976714764496) (lf 1130533262801600592) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3391821) (lf 129752439291926) (lf 3391821) (lf 3391821)))) (node (node (node (lf 40133852274697) (lf 963859940119330832) (lf 114362363281476) (lf 40133852274697)) (node (lf 11745468587) (lf 8265096191712208519192) (lf 11745468587) (lf 11745468587)) (node (lf 100344827939109294114947084) (lf 1044920335231418382) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7449960495) (lf 7305658325498614562824) (lf 7449960495) (lf 7449960495))) (node (node (lf 26939175854089) (lf 1008893184392585246) (lf 9445624768634053771300) (lf 26939175854089)) (node (lf 29140480991253) (lf 8264952079822667284510) (lf 29140480991253) (lf 29140480991253)) (node (lf 65427317923927) (lf 15570526312) (lf 65427317923927) (lf 65427317923927)) (node (lf 17248886969) (lf 101164465455116) (lf 17248886969) (lf 17248886969))) (node (node (lf 47830836387863) (lf 116553870278723) (lf 1107999865461932080) (lf 47830836387863)) (node (lf 1564861) (lf 116559910174766) (lf 1564861) (lf 1564861)) (node (lf 1826971) (lf 130852286480432) (lf 1826971) (lf 1826971)) (node (lf 3440927) (lf 828740400520232974) (lf 3440927) (lf 3440927))) (node (node (lf 8117414155484147122316) (lf 7084333429808762830864) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 680003) (lf 747682759421771784) (lf 680003) (lf 680003)) (node (lf 1892515) (lf 1130537662458789992) (lf 1892515) (lf 1892515)) (node (lf 3424599) (lf 891795194289455126) (lf 3424599) (lf 3424599)))))) (node (node (node (node (node (lf 155655) (lf 3391835) (lf 1153003976569258006) (lf 155655)) (node (lf 10551960982613777399822) (lf 810727102596153360) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1613893) (lf 1130504670667014152) (lf 1613893) (lf 1613893)) (node (lf 8929278100447367282850) (lf 5239505895649074839560) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 84122371432581) (lf 734172511369134104) (lf 134153572876356) (lf 84122371432581)) (node (lf 15771984011) (lf 6346391615862070296604) (lf 15771984011) (lf 15771984011)) (node (lf 7449747471) (lf 1107970730014720014) (lf 7449747471) (lf 7449747471)) (node (lf 131407344877742) (lf 8781397851398063046664) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 44533509398541) (lf 878297596391964716) (lf 9445705833427346587684) (lf 44533509398541)) (node (lf 64325255864341) (lf 7896071241543333707806) (lf 64325255864341) (lf 64325255864341)) (node (lf 65426780905495) (lf 16846274670) (lf 65426780905495) (lf 65426780905495)) (node (lf 1153056760913395896) (lf 127552744914956) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 118207768879251) (lf 1597512) (lf 1098997064119550000) (lf 118207768879251)) (node (lf 1564851) (lf 864790089602433076) (lf 1564851) (lf 1564851)) (node (lf 1663131) (lf 882806692436803640) (lf 1663131) (lf 1663131)) (node (lf 3375405) (lf 7969876223440722624526) (lf 3375405) (lf 3375405)))) (node (node (node (lf 7158066364012550996100) (lf 3342691) (lf 9445705825730765193238) (lf 7158066364012550996100)) (node (lf 1351717) (lf 8265096187314162008080) (lf 1351717) (lf 1351717)) (node (lf 6912925767) (lf 1130538755527983112) (lf 6912925767) (lf 6912925767)) (node (lf 16443547845) (lf 8559928836122088685576) (lf 16443547845) (lf 16443547845))) (node (node (lf 24740957888523) (lf 963853888912908312) (lf 140751448047696) (lf 24740957888523)) (node (lf 130303739076749) (lf 7084360458003596869660) (lf 130303739076749) (lf 130303739076749)) (node (lf 15101206673) (lf 1044920335634071572) (lf 15101206673) (lf 15101206673)) (node (lf 140753327947984) (lf 7674674271766769500168) (lf 140753327947984) (lf 140753327947984))) (node (node (lf 1204243) (lf 11544059948) (lf 8560118003799113007142) (lf 1204243)) (node (lf 6936804533563976614036) (lf 8264925065921484406828) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1777753) (lf 1044925283906158628) (lf 1777753) (lf 1777753)) (node (lf 17248821441) (lf 7305739392490930634764) (lf 17248821441) (lf 17248821441))) (node (node (lf 31337759301641) (lf 1008922877850550356) (lf 9445669815625443835960) (lf 31337759301641)) (node (lf 4094074925) (lf 117659824472116) (lf 4094074925) (lf 4094074925)) (node (lf 1826911) (lf 1130522266879852612) (lf 1826911) (lf 1826911)) (node (lf 3424567) (lf 114359142055956) (lf 3424567) (lf 3424567)))) (node (node (node (lf 11074117765) (lf 3252619) (lf 114360350015526) (lf 11074117765)) (node (lf 3288653861) (lf 711652309108768792) (lf 3288653861) (lf 3288653861)) (node (lf 48933166964745) (lf 891797947766325260) (lf 48933166964745) (lf 48933166964745)) (node (lf 16577847527) (lf 8559964864919107715080) (lf 16577847527) (lf 16577847527))) (node (node (lf 702640716170477700) (lf 89620667269148) (lf 140753998184566) (lf 702640716170477700)) (node (lf 61026049777679) (lf 1008892084881031196) (lf 61026049777679) (lf 61026049777679)) (node (lf 64327135158341) (lf 936833944711200790) (lf 64327135158341) (lf 64327135158341)) (node (lf 16443547861) (lf 9076689871766028861448) (lf 16443547861) (lf 16443547861))) (node (node (lf 46732801187861) (lf 1008905283517022260) (lf 9445777892120896274470) (lf 46732801187861)) (node (lf 1515577) (lf 954857684640268332) (lf 1515577) (lf 1515577)) (node (lf 119311441764505) (lf 936839992360697894) (lf 119311441764505) (lf 119311441764505)) (node (lf 3547567) (lf 9003056020057410568204) (lf 3547567) (lf 3547567))) (node (node (lf 101715094446217) (lf 6641512492847125954576) (lf 9076843027138708570180) (lf 101715094446217)) (node (lf 4362592287) (lf 123158187999296) (lf 4362592287) (lf 4362592287)) (node (lf 12987084341976450695248) (lf 1130533262130511942) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3227973) (lf 7674737328758622568468) (lf 3227973) (lf 3227973)))) (node (node (node (lf 11208302727) (lf 774698305241579536) (lf 16509747248) (lf 11208302727)) (node (lf 3825606665) (lf 8264952076524132401176) (lf 3825606665) (lf 3825606665)) (node (lf 15772246155) (lf 747682759824424974) (lf 15772246155) (lf 15772246155)) (node (lf 16040943787) (lf 738665108900970504) (lf 16040943787) (lf 16040943787))) (node (node (lf 96217938911367) (lf 864780749256523806) (lf 1153011673150652452) (lf 96217938911367)) (node (lf 3288702993) (lf 7084333437505344225310) (lf 3288702993) (lf 3288702993)) (node (lf 119311307415701) (lf 12349300792) (lf 119311307415701) (lf 119311307415701)) (node (lf 17249001657) (lf 9445777875628221857800) (lf 17249001657) (lf 17249001657))) (node (node (lf 117110136348821) (lf 963877535526600768) (lf 1098986069003108400) (lf 117110136348821)) (node (lf 516157) (lf 864786791067549742) (lf 516157) (lf 516157)) (node (lf 679963) (lf 138001863180336) (lf 679963) (lf 679963)) (node (lf 3408153) (lf 130851414065166) (lf 3408153) (lf 3408153))) (node (node (lf 1286173) (lf 711647911062257680) (lf 8707908156658962727000) (lf 1286173)) (node (lf 141300197728441) (lf 698134917183275016) (lf 141300197728441) (lf 141300197728441)) (node (lf 876647) (lf 1130538760359821392) (lf 876647) (lf 876647)) (node (lf 3359055) (lf 7969732112650693017622) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1204357) (lf 3539291) (lf 7305793441184017317910) (lf 1204357)) (node (lf 999886538786652302) (lf 98965710602256) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 97926681115943860034904130) (lf 1130512367248523272) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7852630117) (lf 6789032397843495747592) (lf 7852630117) (lf 7852630117))) (node (node (lf 83572078723204) (lf 783715955561054232) (lf 118760544075846) (lf 83572078723204)) (node (lf 26941055082509) (lf 711654507863588892) (lf 26941055082509) (lf 26941055082509)) (node (lf 12322920488879407054862) (lf 1130493676355878932) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 17248936169) (lf 882780298319101960) (lf 17248936169) (lf 17248936169))) (node (node (lf 10035389090457605750796) (lf 864785697394393132) (lf 9445831934216913190948) (lf 10035389090457605750796)) (node (lf 93091568025198314593337364) (lf 954849988058873886) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 119311441748119) (lf 16846340214) (lf 119311441748119) (lf 119311441748119)) (node (lf 2056435) (lf 738667307924226060) (lf 2056435) (lf 2056435))) (node (node (lf 118208171532435) (lf 117653516156963) (lf 1153049056546455600) (lf 118208171532435)) (node (lf 1466539) (lf 98961147363380) (lf 1466539) (lf 1466539)) (node (lf 6510321741) (lf 936849887965347896) (lf 6510321741) (lf 6510321741)) (node (lf 3522861) (lf 7969930266636251168782) (lf 3522861) (lf 3522861)))) (node (node (node (lf 2483101701) (lf 3178861) (lf 101166076067876) (lf 2483101701)) (node (lf 125906229502117) (lf 6346382606463792283672) (lf 125906229502117) (lf 125906229502117)) (node (lf 126458200121538) (lf 1130481581190922252) (lf 126458200121538) (lf 126458200121538)) (node (lf 7449944167) (lf 7305577260705321746440) (lf 7449944167) (lf 7449944167))) (node (node (lf 42334217707533) (lf 10201096216) (lf 135254426697816) (lf 42334217707533)) (node (lf 1062952877763674252) (lf 98966515908636) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 7718215763) (lf 1130537656821645332) (lf 7718215763) (lf 7718215763)) (node (lf 16443662515) (lf 7674728314962298044424) (lf 16443662515) (lf 16443662515))) (node (node (lf 14161191059) (lf 95668450951214) (lf 7969876236634862157862) (lf 14161191059)) (node (lf 9002857884217955877012) (lf 810742496027377708) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 53332287348809) (lf 1071946881670430756) (lf 53332287348809) (lf 53332287348809)) (node (lf 3195139) (lf 9445561705045130936332) (lf 3195139) (lf 3195139))) (node (node (lf 48932092846101) (lf 14228676692) (lf 8707755023276515573828) (lf 48932092846101)) (node (lf 499757) (lf 963875879145504832) (lf 499757) (lf 499757)) (node (lf 778327) (lf 1130533261996294212) (lf 778327) (lf 778327)) (node (lf 3506491) (lf 134150351650836) (lf 3506491) (lf 3506491)))) (node (node (node (lf 13221798021) (lf 3375485) (lf 134151559610406) (lf 13221798021)) (node (lf 3825606695) (lf 774702703892070424) (lf 3825606695) (lf 3825606695)) (node (lf 44535120437257) (lf 972862741059141644) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577781927) (lf 9127198728) (lf 16577781927) (lf 16577781927))) (node (node (lf 774704907479523460) (lf 954848888547205148) (lf 7969741127546529169444) (lf 774704907479523460)) (node (lf 1071961176664260774) (lf 117658213859356) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 48933972254741) (lf 1130531059885998102) (lf 48933972254741) (lf 48933972254741)) (node (lf 2023543) (lf 8707800026287440527368) (lf 2023543) (lf 2023543))) (node (node (lf 117108257235091) (lf 12080144436) (lf 936849882931986480) (lf 117108257235091)) (node (lf 532537) (lf 963864884029259820) (lf 532537) (lf 532537)) (node (lf 15101272277) (lf 1130531060959739942) (lf 15101272277) (lf 15101272277)) (node (lf 3244301) (lf 675618012652552206) (lf 3244301) (lf 3244301))) (node (node (lf 972861642219094152) (lf 7822104113566684741648) (lf 9445669823322025230406) (lf 972861642219094152)) (node (lf 12953575599) (lf 14227767368) (lf 12953575599) (lf 12953575599)) (node (lf 141302345490649) (lf 1107994370387132486) (lf 141302345490649) (lf 141302345490649)) (node (lf 3162439) (lf 10066722838) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13355835527) (lf 864780748316999696) (lf 114361557975096) (lf 13355835527)) (node (lf 10920724719606016802824) (lf 8265006119719660945432) (lf 10920724719606016802824) (lf 10920724719606016802824)) (node (lf 59928820162629) (lf 828747553117241358) (lf 59928820162629) (lf 59928820162629)) (node (lf 7315693645) (lf 8560027915313891016712) (lf 7315693645) (lf 7315693645))) (node (node (lf 783713206245908618) (lf 86866250981406) (lf 7305793448880598712356) (lf 783713206245908618)) (node (lf 434227) (lf 7895990176750040891422) (lf 434227) (lf 434227)) (node (lf 8117540287063797563540) (lf 16845930564) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 17248985321) (lf 7305550241306580729868) (lf 17248985321) (lf 17248985321))) (node (node (lf 7822230220957885309074) (lf 12886237248) (lf 1044943972181000240) (lf 7822230220957885309074)) (node (lf 516147) (lf 95662612480046) (lf 516147) (lf 516147)) (node (lf 1810643) (lf 138002668585008) (lf 1810643) (lf 1810643)) (node (lf 3391773) (lf 738668407435853838) (lf 3391773) (lf 3391773))) (node (node (lf 85837127663780156267462668) (lf 6420241635954756255760) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 140750441922748) (lf 1130484879457419272) (lf 140750441922748) (lf 140750441922748)) (node (lf 1925349) (lf 1062968266563715099) (lf 1925349) (lf 1925349)) (node (lf 3391829) (lf 6789149499130388987926) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1204359) (lf 3440993) (lf 9445615753738217619478) (lf 1204359)) (node (lf 303139) (lf 8265006115321614434320) (lf 303139) (lf 303139)) (node (lf 97926681115943859833552900) (lf 1130522262853320712) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7852564517) (lf 8559919828922833928200) (lf 7852564517) (lf 7852564517))) (node (node (lf 5033271307) (lf 89620398800920) (lf 134153707094086) (lf 5033271307)) (node (lf 90671650296583557193433100) (lf 6420241642551826022428) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 5436448785) (lf 1130504671472320532) (lf 5436448785) (lf 5436448785)) (node (lf 15906709713) (lf 1044909887320358920) (lf 15906709713) (lf 15906709713))) (node (node (lf 114908697059469) (lf 94563100622883) (lf 936839987327270950) (lf 114908697059469)) (node (lf 99517816152213) (lf 963857187447865374) (lf 99517816152213) (lf 99517816152213)) (node (lf 119311441649815) (lf 90170355744804) (lf 119311441649815) (lf 119311441649815)) (node (lf 1711438234930479164) (lf 747674507178983436) (lf 1711438234930479164) (lf 1711438234930479164))) (node (node (lf 963857191877664914) (lf 123158389325900) (lf 7674728341350577111096) (lf 963857191877664914)) (node (lf 2056363) (lf 954862082686812212) (lf 2056363) (lf 2056363)) (node (lf 761941) (lf 1071957876786708536) (lf 761941) (lf 761941)) (node (lf 3375413) (lf 7674521155976508391444) (lf 3375413) (lf 3375413)))) (node (node (node (lf 2483200005) (lf 3162479) (lf 127554355527716) (lf 2483200005)) (node (lf 1026919682161262724) (lf 702645109854011416) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 44535120453701) (lf 738675560435449868) (lf 44535120453701) (lf 44535120453701)) (node (lf 7986864231) (lf 8707529810309797806088) (lf 7986864231) (lf 7986864231))) (node (node (lf 86321394720907) (lf 783715955829489692) (lf 135255500439656) (lf 86321394720907)) (node (lf 26941189349415) (lf 7896071240443822080028) (lf 26941189349415) (lf 26941189349415)) (node (lf 16309199059) (lf 747682760361295894) (lf 16309199059) (lf 16309199059)) (node (lf 9224480056519836713138) (lf 9076680864566774104072) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1220629) (lf 11677491246) (lf 9445624769733565399078) (lf 1220629)) (node (lf 7986421799) (lf 98967589650476) (lf 7986421799) (lf 7986421799)) (node (lf 53332287332377) (lf 91269867372582) (lf 53332287332377) (lf 53332287332377)) (node (lf 3293443) (lf 8560172032700990390284) (lf 3293443) (lf 3293443))) (node (node (lf 10330573028832560988168) (lf 14362001475) (lf 8707800059272789360708) (lf 10330573028832560988168)) (node (lf 12953559197) (lf 963875879145537600) (lf 12953559197) (lf 12953559197)) (node (lf 15101321375) (lf 1130538759554515012) (lf 15101321375) (lf 15101321375)) (node (lf 3408193) (lf 828743699055116308) (lf 3408193) (lf 3408193)))) (node (node (node (lf 2617319431) (lf 3473789) (lf 13153894448) (lf 2617319431)) (node (lf 7046897703) (lf 94568200896536) (lf 7046897703) (lf 7046897703)) (node (lf 57730333810761) (lf 1130533258238197772) (lf 57730333810761) (lf 57730333810761)) (node (lf 1908967) (lf 114358336749576) (lf 1908967) (lf 1908967))) (node (node (lf 3154255887) (lf 10940022812) (lf 9002758795676143108132) (lf 3154255887)) (node (lf 8781505959233624260750) (lf 7084324430306089467934) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 102762089264516544363790356) (lf 1130538756467507222) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16577781975) (lf 8560262102494514708488) (lf 16577781975) (lf 16577781975))) (node (node (lf 86321931657349) (lf 107215269199936) (lf 1098979471933243440) (lf 86321931657349)) (node (lf 35737953542169) (lf 116559775957036) (lf 35737953542169) (lf 35737953542169)) (node (lf 1008925627905638552) (lf 1130534359494672422) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3440913) (lf 9529851918) (lf 3440913) (lf 3440913))) (node (node (lf 972878684850651272) (lf 702640711539064848) (lf 8707908146763358076998) (lf 972878684850651272)) (node (lf 1581121) (lf 963886874261880908) (lf 1581121) (lf 1581121)) (node (lf 141302345474257) (lf 1044949473161969744) (lf 141302345474257) (lf 141302345474257)) (node (lf 3408201) (lf 114359276273686) (lf 3408201) (lf 3408201)))) (node (node (node (lf 1122313) (lf 79169938022416) (lf 135252279214136) (lf 1122313)) (node (lf 3154485291) (lf 10201137176) (lf 3154485291) (lf 3154485291)) (node (lf 100344827939109294114947140) (lf 1130512367651176462) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15906676909) (lf 747672308155727880) (lf 15906676909) (lf 15906676909))) (node (node (lf 9346855575561) (lf 954849988058832926) (lf 7969885242734605287460) (lf 9346855575561)) (node (lf 1089970077883973778) (lf 810734799177547806) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 9003002018649834291348) (lf 16846028880) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16443580601) (lf 90169349013516) (lf 16443580601) (lf 16443580601))) (node (node (lf 1237015) (lf 10939367496) (lf 1153030364848504880) (lf 1237015)) (node (lf 417819) (lf 1008901980485681198) (lf 417819) (lf 417819)) (node (lf 1827027) (lf 138004279394352) (lf 1827027) (lf 1827027)) (node (lf 3522845) (lf 7969741115451901263886) (lf 3522845) (lf 3522845))) (node (node (lf 990878240020267148) (lf 774698305845559312) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 565315) (lf 16845438984) (lf 565315) (lf 565315)) (node (lf 1925351) (lf 1130533264412213352) (lf 1925351) (lf 1925351)) (node (lf 3539285) (lf 8560036930209727168534) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 1335435) (lf 3539297) (lf 8560226081394077073430) (lf 1335435)) (node (lf 1351843) (lf 9664266256) (lf 1351843) (lf 1351843)) (node (lf 1026937276495052932) (lf 1071941932593037320) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15638241445) (lf 639585917098639368) (lf 15638241445) (lf 15638241445))) (node (node (lf 13624270987) (lf 107212584878104) (lf 127557308317776) (lf 13624270987)) (node (lf 90673421238057828838834188) (lf 94568469331996) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 53331750395977) (lf 936833944576983060) (lf 53331750395977) (lf 53331750395977)) (node (lf 140753462198504) (lf 1107960283043069960) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 936828446616682632) (lf 954857684640227372) (lf 1107976775717486630) (lf 936828446616682632)) (node (lf 101716973625493) (lf 8265105202209998159902) (lf 101716973625493) (lf 101716973625493)) (node (lf 9076798002144061571222) (lf 882795697320525860) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2105473) (lf 828739301008605196) (lf 2105473) (lf 2105473))) (node (node (lf 1253401) (lf 963886874261880899) (lf 7674737348549831868472) (lf 1253401)) (node (lf 4362575925) (lf 7896161325630509187124) (lf 4362575925) (lf 4362575925)) (node (lf 761885) (lf 1130512371275055172) (lf 761885) (lf 761885)) (node (lf 3506485) (lf 9932505108) (lf 3506485) (lf 3506485)))) (node (node (node (lf 10000343173) (lf 3309941) (lf 140748495257636) (lf 10000343173)) (node (lf 95668720124038) (lf 6420178589958019465240) (lf 95668720124038) (lf 95668720124038)) (node (lf 48933703852103) (lf 85221546786828) (lf 48933703852103) (lf 48933703852103)) (node (lf 16040927463) (lf 7231799291609604079624) (lf 16040927463) (lf 16040927463))) (node (node (lf 95117487743109) (lf 878307490923020316) (lf 140753327095916) (lf 95117487743109)) (node (lf 61026184060967) (lf 954848888547246108) (lf 61026184060967) (lf 61026184060967)) (node (lf 8929188018558074372242) (lf 828744798566572054) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7852433461) (lf 8560181037701221892104) (lf 7852433461) (lf 7852433461))) (node (node (lf 29139004497941) (lf 98966985867316) (lf 8781623047872106397734) (lf 29139004497941)) (node (lf 11437512784544570687526) (lf 7896071249239915102252) (lf 11437512784544570687526) (lf 11437512784544570687526)) (node (lf 12691792317210438467608) (lf 882796796832153638) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3416479) (lf 9445669791436188024844) (lf 3416479) (lf 3416479))) (node (node (lf 119307280507029) (lf 15033983072) (lf 8707836088069808390212) (lf 119307280507029)) (node (lf 864795044384964764) (lf 8265096213702441074752) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 70925010280529) (lf 1130522267014070342) (lf 70925010280529) (lf 70925010280529)) (node (lf 3522881) (lf 7305739396888977145876) (lf 3522881) (lf 3522881)))) (node (node (node (lf 4764917767) (lf 1597475) (lf 15570108464) (lf 4764917767)) (node (lf 7046832165) (lf 95667712540696) (lf 7046832165) (lf 7046832165)) (node (lf 99135164195684672269221896) (lf 698140415144149006) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16040960235) (lf 134149546344456) (lf 16040960235) (lf 16040960235))) (node (node (lf 87420906365063) (lf 774706001822973982) (lf 972867685371478052) (lf 87420906365063)) (node (lf 4362477615) (lf 7895981169550786134046) (lf 4362477615) (lf 4362477615)) (node (lf 119311307530389) (lf 16845684774) (lf 119311307530389) (lf 119311307530389)) (node (lf 16577896665) (lf 9445705818034183798792) (lf 16577896665) (lf 16577896665))) (node (node (lf 117108257235077) (lf 954868685058244672) (lf 936856480001851440) (lf 117108257235077)) (node (lf 12953526453) (lf 810743595539005486) (lf 12953526453) (lf 12953526453)) (node (lf 761883) (lf 1153012772662198299) (lf 761883) (lf 761883)) (node (lf 3195157) (lf 114358739402766) (lf 3195157) (lf 3195157))) (node (node (lf 1286299) (lf 6420178585559972954128) (lf 9076770976141740277840) (lf 1286299)) (node (lf 96718788228421268288241712) (lf 8265105231896812109908) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1153045214564942040) (lf 1071971070926241872) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3440973) (lf 135249997512726) (lf 3440973) (lf 3440973)))) (node (node (node (lf 4899086345) (lf 1008913528579162128) (lf 118760409858116) (lf 4899086345)) (node (lf 11611234443) (lf 116558433779736) (lf 11611234443) (lf 11611234443)) (node (lf 100344827939107644646129676) (lf 1130531059349127182) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7449927727) (lf 7674593206973476683784) (lf 7449927727) (lf 7449927727))) (node (node (lf 44531361898505) (lf 10940039198) (lf 8560262117887677497380) (lf 44531361898505)) (node (lf 64324987412517) (lf 98966650126366) (lf 64324987412517) (lf 64324987412517)) (node (lf 65426915254343) (lf 16846225512) (lf 65426915254343) (lf 65426915254343)) (node (lf 17248755897) (lf 107761535320076) (lf 17248755897) (lf 17248755897))) (node (node (lf 1677910023) (lf 116561319460936) (lf 1153035862406725680) (lf 1677910023)) (node (lf 1548467) (lf 8265105211006091182126) (lf 1548467) (lf 1548467)) (node (lf 1728715) (lf 138004682096688) (lf 1728715) (lf 1728715)) (node (lf 3473695) (lf 882783596853985294) (lf 3473695) (lf 3473695))) (node (node (lf 1302559) (lf 783705504831881232) (lf 1302559) (lf 1302559)) (node (lf 1614019) (lf 1130494775062216712) (lf 1614019) (lf 1614019)) (node (lf 1990891) (lf 1130538761970434152) (lf 1990891) (lf 1990891)) (node (lf 3473751) (lf 936831191234248726) (lf 3473751) (lf 3473751)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3440987) (lf 7305739397988488773654) (lf 77978150488493595035746308)) (node (lf 86441664369572064459407374) (lf 810727102864588816) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 46734412161093) (lf 882790748243132424) (lf 46734412161093) (lf 46734412161093)) (node (lf 7315726437) (lf 5460866824533992112136) (lf 7315726437) (lf 7315726437))) (node (node (lf 684626317392527492) (lf 734173610880778264) (lf 135253084520516) (lf 684626317392527492)) (node (lf 1417261) (lf 6420178592157042720796) (lf 1417261) (lf 1417261)) (node (lf 7449665551) (lf 1130538755930636302) (lf 7449665551) (lf 7449665551)) (node (lf 16040960233) (lf 9002758780282980319240) (lf 16040960233) (lf 16040960233))) (node (node (lf 44533509398537) (lf 810742501865848876) (lf 8707908128071660404772) (lf 44533509398537)) (node (lf 64324987297813) (lf 8265006123018195828766) (lf 64324987297813) (lf 64324987297813)) (node (lf 103367511432038939215151174) (lf 16375513115) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1108019664322756792) (lf 129751768203276) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 87421443301511) (lf 116559171977292) (lf 1108004263508508720) (lf 87421443301511)) (node (lf 1564843) (lf 7822284277342989189172) (lf 1564843) (lf 1564843)) (node (lf 9224371956932425629850) (lf 1130511270958104632) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3391789) (lf 8560172033800502018062) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1089541) (lf 3178857) (lf 9076843001849941131286) (lf 1089541)) (node (lf 3557138469) (lf 116557896908816) (lf 3557138469) (lf 3557138469)) (node (lf 5839052807) (lf 1153006725885853704) (lf 5839052807) (lf 5839052807)) (node (lf 16443547813) (lf 8781289765007005958152) (lf 16443547813) (lf 16443547813))) (node (node (lf 42333143932939) (lf 1008895936929988632) (lf 127557845188696) (lf 42333143932939)) (node (lf 846771849111306380) (lf 810733699665920028) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 15034097808) (lf 1130531059751780372) (lf 15034097808) (lf 15034097808)) (node (lf 1990771) (lf 7969822176946659196936) (lf 1990771) (lf 1990771))) (node (node (lf 1543675923) (lf 11543273516) (lf 8707691956389057855526) (lf 1543675923)) (node (lf 9002857885867424759972) (lf 95669054717996) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 53332287348821) (lf 1130531060825522212) (lf 53332287348821) (lf 53332287348821)) (node (lf 17248821441) (lf 7674674273965792755724) (lf 17248821441) (lf 17248821441))) (node (node (lf 48929945346057) (lf 14227767331) (lf 7674737355146901635140) (lf 48929945346057)) (node (lf 4094074909) (lf 123157382692916) (lf 4094074909) (lf 4094074909)) (node (lf 6510338135) (lf 1044942876092203076) (lf 6510338135) (lf 6510338135)) (node (lf 3359035) (lf 118757188632596) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13221601413) (lf 3449251) (lf 118758396592166) (lf 13221601413)) (node (lf 3825524773) (lf 7895918115857467949080) (lf 3825524773) (lf 3825524773)) (node (lf 57729259986953) (lf 1130512367516958732) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040911047) (lf 9445408580458776805384) (lf 16040911047) (lf 16040911047))) (node (node (lf 774698310208405636) (lf 85767007789084) (lf 747687701318516772) (lf 774698310208405636)) (node (lf 91276186993368266130636814) (lf 10469605404) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 46734814781461) (lf 1130517865746268182) (lf 46734814781461) (lf 46734814781461)) (node (lf 16443547829) (lf 9445624753240890982408) (lf 16443547829) (lf 16443547829))) (node (node (lf 83418980840614172431630340) (lf 1008905279020490804) (lf 9445831935316424818726) (lf 83418980840614172431630340)) (node (lf 4362543157) (lf 963864884029227052) (lf 4362543157) (lf 4362543157)) (node (lf 15101272279) (lf 1130517866820010022) (lf 15101272279) (lf 15101272279)) (node (lf 3178761) (lf 9445777877827245113356) (lf 3178761) (lf 3178761))) (node (node (lf 119307280490633) (lf 7084234350616960499728) (lf 7969930297422576746566) (lf 119307280490633)) (node (lf 516143) (lf 116553870311496) (lf 516143) (lf 516143)) (node (lf 12987084341976450662480) (lf 1071965573368102982) (lf 12987084341976450662480) (lf 12987084341976450662480)) (node (lf 3260741) (lf 8560181044298291658772) (lf 3260741) (lf 3260741)))) (node (node (node (lf 13355786375) (lf 783715955024183312) (lf 17180917808) (lf 13355786375)) (node (lf 7046897713) (lf 98966247473176) (lf 7046897713) (lf 7046897713)) (node (lf 128656485138570) (lf 1130494775464869902) (lf 128656485138570) (lf 128656485138570)) (node (lf 9224444023324234301610) (lf 6789140484234552836104) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 6420178585566483398790) (lf 864777994370547742) (lf 8560118002699601379364) (lf 6420178585566483398790)) (node (lf 35737416605713) (lf 783713201413275678) (lf 35737416605713) (lf 35737416605713)) (node (lf 121510330671253) (lf 16845832248) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577798361) (lf 9003074032256896827400) (lf 16577798361) (lf 16577798361))) (node (node (lf 117110136283269) (lf 1008911880586788928) (lf 1153029265336860720) (lf 117110136283269)) (node (lf 499763) (lf 7822284274044454305838) (lf 499763) (lf 499763)) (node (lf 614427) (lf 108862053597232) (lf 614427) (lf 614427)) (node (lf 3424537) (lf 135249460641806) (lf 3424537) (lf 3424537))) (node (node (lf 10478164980977407000588) (lf 7822131135164449013776) (lf 9076843038133824847960) (lf 10478164980977407000588)) (node (lf 106115624304824) (lf 1130480481410842632) (lf 106115624304824) (lf 106115624304824)) (node (lf 942183) (lf 1153059507275825232) (lf 942183) (lf 942183)) (node (lf 3408207) (lf 8560027923010472411158) (lf 3408207) (lf 3408207))))) (node (node (node (node (lf 1335429) (lf 3318163) (lf 7674728322658879438870) (lf 1335429)) (node (lf 999903581552459926) (lf 864770298124697616) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 97926090784102505085681668) (lf 936833943771676680) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7315693637) (lf 7231754255613330292744) (lf 7315693637) (lf 7315693637))) (node (node (lf 83572548509830) (lf 810737553325326360) (lf 127556637229126) (lf 83572548509830)) (node (lf 59926672416805) (lf 711654508132024348) (lf 59926672416805) (lf 59926672416805)) (node (lf 1712209) (lf 747682760227078164) (lf 1712209) (lf 1712209)) (node (lf 16040927441) (lf 891787497708060680) (lf 16040927441) (lf 16040927441))) (node (node (lf 10035389090457605750792) (lf 864785690951942188) (lf 828753594659766310) (lf 10035389090457605750792)) (node (lf 93091568025198314593222676) (lf 963857187447832606) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 122610110881991) (lf 17181139072) (lf 122610110881991) (lf 122610110881991)) (node (lf 2056427) (lf 7969732107153134878732) (lf 2056427) (lf 2056427))) (node (node (lf 118208171532423) (lf 117660831105100) (lf 1153055653616320560) (lf 118208171532423)) (node (lf 1466523) (lf 954862082686779444) (lf 1466523) (lf 1466523)) (node (lf 794717) (lf 1130517868027969592) (lf 794717) (lf 794717)) (node (lf 3359023) (lf 8560262105793049591822) (lf 3359023) (lf 3359023)))) (node (node (node (lf 4630585349) (lf 3244397) (lf 108862657576996) (lf 4630585349)) (node (lf 810742502000967812) (lf 6420169582758764707864) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 117661100425350) (lf 698139315498287116) (lf 117661100425350) (lf 117661100425350)) (node (lf 7986815079) (lf 7674512142180183867400) (lf 7986815079) (lf 7986815079))) (node (node (lf 42333143932933) (lf 13087473688) (lf 140751984918616) (lf 42333143932933)) (node (lf 8707709974640019669132) (lf 864776895194464284) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5704933395) (lf 10403102742) (lf 5704933395) (lf 5704933395)) (node (lf 16577880275) (lf 7969876220142187741192) (lf 16577880275) (lf 16577880275))) (node (node (lf 12013723795) (lf 95668450983982) (lf 8560172046994641551398) (lf 12013723795)) (node (lf 9002857885867424645268) (lf 7822230229749414133804) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 53332287348761) (lf 1130537657895387172) (lf 53332287348761) (lf 53332287348761)) (node (lf 3219847) (lf 7305793435686459179020) (lf 3219847) (lf 3219847))) (node (node (lf 48932092846089) (lf 1008923977362178134) (lf 9445624786226239815748) (lf 48932092846089)) (node (lf 499741) (lf 1008911876090298432) (lf 499741) (lf 499741)) (node (lf 6376054815) (lf 1071964473856475204) (lf 6376054815) (lf 6376054815)) (node (lf 3522875) (lf 135249863294996) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1105927) (lf 3391869) (lf 135251071254566) (lf 1105927)) (node (lf 3288653833) (lf 7822194189957278826520) (lf 3288653833) (lf 3288653833)) (node (lf 57730333745221) (lf 1044920335097200652) (lf 57730333745221) (lf 57730333745221)) (node (lf 15503777959) (lf 101164197019656) (lf 15503777959) (lf 15503777959))) (node (node (lf 1171471) (lf 954870333855924252) (lf 8560036937906308562980) (lf 1171471)) (node (lf 1071952929991475342) (lf 123155772080156) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 64327403610133) (lf 1071941933532561430) (lf 64327403610133) (lf 64327403610133)) (node (lf 7986798679) (lf 9002947931467330224136) (lf 7986798679) (lf 7986798679))) (node (node (lf 99516339626131) (lf 13087703092) (lf 972878680487821360) (lf 99516339626131)) (node (lf 4362543129) (lf 1008900880974053420) (lf 4362543129) (lf 4362543129)) (node (lf 123709622493337) (lf 1062940781927301158) (lf 123709622493337) (lf 123709622493337)) (node (lf 3293453) (lf 8781325797102559870990) (lf 3293453) (lf 3293453))) (node (node (lf 972878684850667668) (lf 83572547584016) (lf 8560262136579375169606) (lf 972878684850667668)) (node (lf 12953575583) (lf 1008923970718318664) (lf 12953575583) (lf 12953575583)) (node (lf 141302345490641) (lf 1130538759688732742) (lf 141302345490641) (lf 141302345490641)) (node (lf 3211591) (lf 101165136543766) (lf 3211591) (lf 3211591)))) (node (node (node (lf 11208417415) (lf 864770297789153296) (lf 118759604551736) (lf 11208417415)) (node (lf 10920940896786177097736) (lf 105563317338136) (lf 10920940896786177097736) (lf 10920940896786177097736)) (node (lf 44535388872717) (lf 1130504671069667342) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315497005) (lf 8707601867903835865096) (lf 7315497005) (lf 7315497005))) (node (node (lf 783713206245908614) (lf 89620801486878) (lf 7969876235535350530084) (lf 783713206245908614)) (node (lf 12148170899) (lf 8264925058224903012382) (lf 12148170899) (lf 12148170899)) (node (lf 9003002018649834406036) (lf 13288824902) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 17248985305) (lf 7969633027961332547596) (lf 17248985305) (lf 17248985305))) (node (node (lf 7822230218758660702340) (lf 12885450816) (lf 1062958370958917680) (lf 7822230218758660702340)) (node (lf 516139) (lf 954858784151896110) (lf 516139) (lf 516139)) (node (lf 1810635) (lf 118757658394672) (lf 1810635) (lf 1810635)) (node (lf 3440925) (lf 7969732108252646506510) (lf 3440925) (lf 3440925))) (node (node (lf 103914386137229) (lf 6641602564839673528336) (lf 103914386137229) (lf 103914386137229)) (node (lf 140750441922744) (lf 698140414741495816) (lf 140750441922744) (lf 140750441922744)) (node (lf 1990885) (lf 1130533263338471512) (lf 1990885) (lf 1990885)) (node (lf 3424597) (lf 7305658333195195957270) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1335431) (lf 3473761) (lf 7674737329858134196246) (lf 1335431)) (node (lf 319523) (lf 105562780467216) (lf 319523) (lf 319523)) (node (lf 125358554259650) (lf 1044920334828765192) (lf 125358554259650) (lf 125358554259650)) (node (lf 6778560549) (lf 78074452492296) (lf 6778560549) (lf 6778560549))) (node (node (lf 9597722763) (lf 83567716098072) (lf 135253218738246) (lf 9597722763)) (node (lf 90673421238059478307651620) (lf 7084324429206577840156) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 6510223433) (lf 1130511268542185492) (lf 6510223433) (lf 6510223433)) (node (lf 17248919761) (lf 1062924286098276360) (lf 17248919761) (lf 17248919761))) (node (node (lf 114908697059465) (lf 94568939356204) (lf 972868784883105830) (lf 114908697059465)) (node (lf 103916265447589) (lf 1008893184392658974) (lf 103916265447589) (lf 103916265447589)) (node (lf 135804116066455) (lf 137999715532836) (lf 135804116066455) (lf 135804116066455)) (node (lf 1711438234930348092) (lf 6789149493632830849036) (lf 1711438234930348092) (lf 1711438234930348092))) (node (node (lf 963853893275631750) (lf 1335372) (lf 7969876246530466807864) (lf 963853893275631750)) (node (lf 2056347) (lf 963869282075770932) (lf 2056347) (lf 2056347)) (node (lf 6241820701) (lf 1130534360702631992) (lf 6241820701) (lf 6241820701)) (node (lf 3391797) (lf 7969669061156398088212) (lf 3391797) (lf 3391797)))) (node (node (node (lf 4630683653) (lf 3285391) (lf 129753378816036) (lf 4630683653)) (node (lf 1368103) (lf 7895909108658213191704) (lf 1368103) (lf 1368103)) (node (lf 48933166964805) (lf 1130493675819008012) (lf 48933166964805) (lf 48933166964805)) (node (lf 7449927751) (lf 82472499068936) (lf 7449927751) (lf 7449927751))) (node (node (lf 95117487743115) (lf 810737553593761820) (lf 140753058660456) (lf 95117487743115)) (node (lf 26941189349391) (lf 8265006121918684200988) (lf 26941189349391) (lf 26941189349391)) (node (lf 14295916691) (lf 1130494776001740822) (lf 14295916691) (lf 14295916691)) (node (lf 2007157) (lf 9445615746041636225032) (lf 2007157) (lf 2007157))) (node (node (lf 15944596496403) (lf 864790095440904244) (lf 7969930279830390702118) (lf 15944596496403)) (node (lf 7986421783) (lf 864785691287486508) (lf 7986421783) (lf 7986421783)) (node (lf 48933972287513) (lf 137999849750566) (lf 48933972287513) (lf 48933972287513)) (node (lf 3318163) (lf 7674737324360576057356) (lf 3318163) (lf 3318163))) (node (node (lf 10330573028832560971784) (lf 14362894422) (lf 9076734940747651481668) (lf 10330573028832560971784)) (node (lf 12685058221) (lf 1008911876090331200) (lf 12685058221) (lf 12685058221)) (node (lf 14967038111) (lf 936857584546742342) (lf 14967038111) (lf 14967038111)) (node (lf 3440961) (lf 972858889278455828) (lf 3440961) (lf 3440961)))) (node (node (node (lf 4764803079) (lf 3506557) (lf 13288128560) (lf 4764803079)) (node (lf 7046750217) (lf 7084333434206809341976) (lf 7046750217) (lf 7046750217)) (node (lf 48933703852041) (lf 1071941932861472780) (lf 48933703852041) (lf 48933703852041)) (node (lf 1908965) (lf 118756383326216) (lf 1908965) (lf 1908965))) (node (node (lf 3154370575) (lf 10469531676) (lf 9445480653445977653284) (lf 3154370575)) (node (lf 3288719405) (lf 774706002158518302) (lf 3288719405) (lf 3288719405)) (node (lf 102762974726248130400632852) (lf 11007123492) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 135805928259798) (lf 8707836055084459556872) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 99516339658901) (lf 105564055633984) (lf 1107986671322202160) (lf 99516339658901)) (node (lf 3825639449) (lf 8265105209906579554348) (lf 3825639449) (lf 3825639449)) (node (lf 778333) (lf 1098969578946330662) (lf 778333) (lf 778333)) (node (lf 3457297) (lf 101164599672846) (lf 3457297) (lf 3457297))) (node (node (lf 1269787) (lf 7822122127965194256400) (lf 9076843028238220197958) (lf 1269787)) (node (lf 35738222010417) (lf 14227767372) (lf 35738222010417) (lf 35738222010417)) (node (lf 141302345441489) (lf 1130531063778312272) (lf 141302345441489) (lf 141302345441489)) (node (lf 3457353) (lf 118757322850326) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1677795335) (lf 954852740864573456) (lf 140749837434936) (lf 1677795335)) (node (lf 3154468875) (lf 963853888912982040) (lf 3154468875) (lf 3154468875)) (node (lf 100344237589254090412032012) (lf 936833944174329870) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 130307833233580) (lf 6789149491433807593480) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 26939175854093) (lf 963859941058854942) (lf 8560181053094384680996) (lf 26939175854093)) (node (lf 1482805) (lf 810734799445983262) (lf 1482805) (lf 1482805)) (node (lf 1761367) (lf 14496784472) (lf 1761367) (lf 1761367)) (node (lf 16443449529) (lf 91268860657676) (lf 16443449529) (lf 16443449529))) (node (node (lf 1677910035) (lf 13086851144) (lf 972891874627551280) (lf 1677910035)) (node (lf 352283) (lf 11677564974) (lf 352283) (lf 352283)) (node (lf 1827019) (lf 129752774836272) (lf 1827019) (lf 1827019)) (node (lf 3359007) (lf 8560036925811680657422) (lf 3359007) (lf 3359007))) (node (node (lf 990895282651873428) (lf 7822194185559232315408) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 581699) (lf 738675560167014408) (lf 581699) (lf 581699)) (node (lf 1990887) (lf 1071984265065775208) (lf 1990887) (lf 1990887)) (node (lf 3359063) (lf 8781397859094644441110) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1597579) (lf 3162467) (lf 8560262110191096102934) (lf 1597579)) (node (lf 1368227) (lf 954842291477512208) (lf 1368227) (lf 1368227)) (node (lf 1026937276495052932) (lf 1130534357481406472) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16443613413) (lf 7231763262812585050120) (lf 16443613413) (lf 16443613413))) (node (node (lf 7453250302387237781643) (lf 954852741401444376) (lf 129756331606096) (lf 7453250302387237781643)) (node (lf 90673421238059478307602444) (lf 7084333436405832597532) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 44535388905489) (lf 1130517865612050452) (lf 44535388905489) (lf 44535388905489)) (node (lf 130857723298000) (lf 1152996279987863560) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 114358941237388) (lf 954870334929666092) (lf 1153012772662280230) (lf 114358941237388)) (node (lf 134702591025317) (lf 117658348077086) (lf 134702591025317) (lf 134702591025317)) (node (lf 9076770979996205891734) (lf 891802896575283236) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8657838145) (lf 972854491231944716) (lf 8657838145) (lf 8657838145))) (node (node (lf 13745439023113) (lf 963886881576763476) (lf 8560181064089500958776) (lf 13745439023113)) (node (lf 4362575917) (lf 8265096207105371308084) (lf 4362575917) (lf 4362575917)) (node (lf 15101305045) (lf 936856485035114564) (lf 15101305045) (lf 15101305045)) (node (lf 3522869) (lf 101165002326036) (lf 3522869) (lf 3522869)))) (node (node (node (lf 11074084997) (lf 3342709) (lf 11140464678) (lf 11074084997)) (node (lf 126455515504802) (lf 6641539518842936737816) (lf 126455515504802) (lf 126455515504802)) (node (lf 57729796874311) (lf 137998104920076) (lf 57729796874311) (lf 57729796874311)) (node (lf 16577798375) (lf 7305586267904576503816) (lf 16577798375) (lf 16577798375))) (node (node (lf 95118293082253) (lf 89620667236380) (lf 135255903092846) (lf 95118293082253)) (node (lf 61026184060943) (lf 10469572636) (lf 61026184060943) (lf 61026184060943)) (node (lf 1744981) (lf 1130511268676403222) (lf 1744981) (lf 1744981)) (node (lf 13724904574675183108148) (lf 8707754990291166740488) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 46731190542357) (lf 98961147322420) (lf 9445705834526858215462) (lf 46731190542357)) (node (lf 11437512784544570687510) (lf 8265006130714777223212) (lf 11437512784544570687510) (lf 11437512784544570687510)) (node (lf 12691792317210304249880) (lf 1130511269750145062) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3449251) (lf 8560262104693537964044) (lf 3449251) (lf 3449251))) (node (node (lf 101715094462601) (lf 5756068777307456864272) (lf 8781623064364780814404) (lf 101715094462601)) (node (lf 1564735) (lf 116561118134336) (lf 1564735) (lf 1564735)) (node (lf 106390194929471084095537232) (lf 1044943975603830854) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 3547567) (lf 7674674278363839266836) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4765048839) (lf 734170311808974864) (lf 15838576688) (lf 4765048839)) (node (lf 3825508361) (lf 7084360455804573614104) (lf 3825508361) (lf 3825508361)) (node (lf 99135754527527676485877768) (lf 1130485979371716622) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15906726091) (lf 135249057988616) (lf 15906726091) (lf 15906726091))) (node (node (lf 96216999387271) (lf 878296495940796446) (lf 1044925280483147812) (lf 96216999387271)) (node (lf 3288719377) (lf 8264916051025648255006) (lf 3288719377) (lf 3288719377)) (node (lf 117112149942421) (lf 393243) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577896633) (lf 8707908112678497615880) (lf 16577896633) (lf 16577896633))) (node (node (lf 117110136316053) (lf 954868679756505152) (lf 972885277557686320) (lf 117110136316053)) (node (lf 12416622745) (lf 8264952088618760306734) (lf 12416622745) (lf 12416622745)) (node (lf 778323) (lf 101165472088112) (lf 778323) (lf 778323)) (node (lf 3277077) (lf 118756785979406) (lf 3277077) (lf 3277077))) (node (node (lf 1302683) (lf 6641539514444890226704) (lf 9445705857616602398800) (lf 1302683)) (node (lf 11806492703664705601592) (lf 117661971955796) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1153045214564942032) (lf 1130534362313244752) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3457357) (lf 140747555733526) (lf 3457357) (lf 3457357)))) (node (node (node (lf 4899151881) (lf 10939924496) (lf 127556503011396) (lf 4899151881)) (node (lf 15772000427) (lf 8265105198911463276568) (lf 15772000427) (lf 15772000427)) (node (lf 100344827939109294114897932) (lf 1130533258372415502) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1648378493627318318) (lf 7969741112153366380552) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 44533509398543) (lf 10603749406) (lf 8707836070477622345764) (lf 44533509398543)) (node (lf 64324987412501) (lf 864777994706092062) (lf 64324987412501) (lf 64324987412501)) (node (lf 48934106488855) (lf 15838961772) (lf 48934106488855) (lf 48934106488855)) (node (lf 15638143161) (lf 108861046964236) (lf 15638143161) (lf 15638143161))) (node (node (lf 5838675991) (lf 589859) (lf 1044953867785797680) (lf 5838675991)) (node (lf 1548459) (lf 117659421818926) (lf 1548459) (lf 1548459)) (node (lf 2056403) (lf 134150821412912) (lf 2056403) (lf 2056403)) (node (lf 3490079) (lf 972855590743572494) (lf 3490079) (lf 3490079))) (node (node (lf 10551816850382935736334) (lf 8264925050528321617936) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1630403) (lf 85221278351368) (lf 1630403) (lf 1630403)) (node (lf 1925315) (lf 1153059508886437992) (lf 1925315) (lf 1925315)) (node (lf 3211609) (lf 972859988790083606) (lf 3211609) (lf 3211609)))))))
set_option maxRecDepth 524288 in
private def p36486 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1cc92752c3825a161a273c4e72585104e1fa8412a63f01bc121531d89fe10a298dc0990b0d4c660369250a623071498844dd89ba161a98bc64108630ffc0338430a62b184c26886bea5ff0a44307847325fd4c4e0e39311807a0232987c61b09ca4bca3d3c85b0f4e0de2986c1270346133401b8146a6170edc1965309838e00f404444f583720232278c4f10ada13d2983c3b3054d10761fe841ca60b168c0fa53038afa15dc28c5301871a0b2a97dc3fd25f54bfe32d8670a5fb17e42fd8024a5f7011c20d484b80ae4bba410c84b104217a239bc7370f9121064248840a5f30fd40178412907b06ec41e52f387fa4bca3e6c76d0ef11f0e3e687c2a5ef07bc0b852f5805e1482979c04b08394bc63218054a5df0fdc31c84fd08514bb692387ce8fa71f4c415c82b0ca5191632286d70a2317f4342450d8a2214342c3482b901e20aa290c3f50c26132c209451f8a3e15d429052eb80e6495a974c4b30a394b9e2668412a5cb1894271929a81df0ff407752e38c72141421452e183824b7e031808ca5bb00ec08992b8a5b700340048190a5b300240c9442d87fe10b2197c06d08610cae197837d06554b5e2cf85b30bb54b560c485b70a394b4e0ac85a309dd210e2f486d11042212c421419983323e7c0d5906e833306a40d78fa6832b066400a8194a5a34b44969903504be41c2969c26304d640b2968ce591c9e098472450c3a18640f41838fb0a59f38a472e83071c914b3610e8045045d4b2e1e285ab0ab54b260948168a58f166405692830cde0a6c962c8550f1320e43c4478d8f7e1e32961c4df0b0d08461c0837b0b6a0842960c7210bc14afe3ed88510fcd4af6094816ea5771c8c04852b9812e031a95ac1512569090e10f864d04854ade1e692528bc703ac13e8097055d107e1fe859f083d17862f1856b0bc11ebe1bc87bf0f5d1e9642387a4a56b168c8f741f983ba07e2959c5b50bb54ac604b80c4a55f12d435a52ad812e03a2955c22104fa0092954c3cd07cd4a9e00b8604a54b087c3248604826304c428684bc8f9b212c3a447478f9a21243a352a384f60b2a950cd99060232b294fc4d3253b214c3f7c8470fdd4a6e1fe804108391abe302870d0d5e161a427c3c307b91cf6427873d1026170a94cc3a107bd1c4e2c7871288230fd4208529790921f3294ad295252e41241229034a52f09741289028a52b40ac82e824b207d4a4e0318088a5230fd4305844b08214a3e947810501ee3d72947cee901fe3c02946c12902d54a2e230858d08ed03360c485b704250326064800b01994a26250810c8ab7156c2e1528783b60f240bc8202a50b076c1e580d7040920061e18800a5070eb43378718a5030e8c2c785a724ff17142adc3e108ff206440d87ba841f077c107447988f2156c23f527d8b1614cc2df43f18e7e1dea0b9c1d90b86133c0f4416d82da00340b943ef843a00fc313831f046902461f8837b07dd023e0488009011d49ee02584188e5f12ec01180150a3a146c32584308e5b001c397872ca4f3198c233443380e210ca93bc8150ecf211c3b3443387fe145c3258432a4eb186c20b4055843e0902027c0570202415c0808055009e495c81f52738d921c1a938c04b02dd20061d183e08e671ccc400853a907b04a40cb442f87fe10ba3ffc3fd043a0134012400584f60a9a000c00500021ffa3aec84b0eb920d642488348e6f1cdc41e4c81990632042c3526f8c52013420d526d901e1f223ffc1470ffe14ea217c515085d49ae32092648ec31334539473b8e761d8204fc1e3013d20de41b8800a4d30274074526787fe10ba932c3ff0861497e323864f0599495e1ff925e8e8b1e042e2874510391dde92b8776a4c7122c930c7410ef9497e3278430a4bb1934120525b843e090a8fbc5a123ed49661dd81f6a4af216c408525582c60544012415d829a0574012525384f60b420fbc5a303ed49461ff8432a49f0ffc3278432a49b087c3278242a4970ed41f648458f8a1d36422874ca487077492147e590b61f92924c1470f8e1d7e41b875e905f211441747ff8ffe1d723cfc7450f3d491e42587c28fef216c3fb47e98eda204a3a0c7410fd11e1e4288786a48b480c40947fb8fee216c426473f8e7e1fea921c3b503f149061d99226a47f14ec91ec7c30fff212c3ff523b8f32211c3b752398312074a91bc1df03c603a291ac799108e214a919c27b059948c63b98856a45f02843349226a45b01e4726522b86b647ea914c22104460e62913c27b05594896030808b001603a2905c3c12415488e90983dea4431d043ab810ca43f1ed43b6c8510ed91d6690983dc8e871d0c3ac521d876e0a9a90dc0e504211e5e4288796a43310042018586a42f09ec1db8398a42b07642ce81e8a427480c3da52118772483e0ab91eea41b07e40fa83b902dd482e176833e903f167438b40ef8c4a1072076c0ed002603ba3dec7450f791cae395881f0bd11e3e42d878ea41304a4012520783be0842902c4b309dd480e428884ea4031ecc8ffc85b0eed1dfe40d877ea3fb028415651fb87620f9a8fcc3b7055147de1dd81f88ee71d0c3b951f583b202a40f591f3821a1db44288752a3e316a42e241f783ba05640fb51ef83ba07da8f6c1d90b220e840f445c983b616ac1e282028b8f17242ab85c6a3d70d3c1f1c3c107c547a633383930b0d) (ReplayFast.packedGroup 6 0x4fe2a1ac4b30a3550ce35b8328a86308e419e542f817e07caa16c723283d50ae1b0920ca85312942f054278b6615242ee542588c21232a11c15f0651508609a8328a83f0d84048541d8e460fb2a0dc8570fe616faa0cc11f02460a9c03093daa82f035c1035261a4c212329f4c3d127d15056325842ca8270284a08c6690559503e2d881810846498c103540d827a07a2a05d23506195026196838d0551501e3348474a80b1014937847701420aaaa01c72527fd50060b291eea7ff0d7404853fd8fde134a9fdc5b30a8e17729fcc3cd07d94fde2d09346a7eb1c949f542fd85fa0a729f1c5b327c54fce2d684ab273611d29f8d3dd08ed4fbe1d2859301624fb60a281eca7d715349f253e981c2486a9f3c54f27cb167c2ee53e38a8217729f0c643047d4f7e9e581b0a7bb1f7c3b853db807e02329ecc64b08614f5e3d88856a7ab189c11853d388ce161a9e8c66f250602c49e7c8550fbe11ea9e6c0bf03f14f2e3b68764a79313bc275804b25154f1e024822ea78b187411853c38b42490a9e0c231045e17ac004925aa77f16840fc53bd80e2499a944c0ad01a20b6c102928927771d5c3be53b98c3a4ede01f8232a76b010c0b881dd03e2161a904c069241104ae09582f4a76701b499a534f89a24d3a42dc06b10b54bde02192f702e248a494053b1876a0f9a9d7c7a70f0a0a6a015c02b08a24dca9d6c04504654e660249398a75716dc90353a9801208d2356c6ad05e94bde02192f6a74f002411953a580de01529d1c0490c4e0c8c11a4629808e1062287c6290a1d4e86094831d02dd143e026841c8a17143c285858689cb139493d539f8c364bea274c04b09d14e7623d939b8fbe20129ccc61d272f0c7411a539580e649aa9c9c07124d54e46320832e8e8f1d1c040538f80ca02329c6c1c125254e2e01f92e0a713135c9c3c7ef100d4e163138234a70715ac28e53818bd649929bfc3b7244d4df60c28132a6f7018c0df808ca6f3019497853778c3a08ca9bac5750bb54dce2668412a6e31b24278536f8c5208d29b6c38705591f4631482328e671ccc3e8536b80c606fc0435369807e08ba9b3c06701154d96020808aa2070d140e74fe98036065a42dc2c910b513867f484ff2205137627084dca6af182c9ab531d80ba4c729b1c5c321f31eac4094283850618127f1d0f91fc54d861e783eca6bf1b2427548458c1e024c019829101662114208453da5de13f429e535d8c0e1f4a9adc37f03f14d663038652a6af1f2494853559052194a9a9c3cd07d54d460a98132a52300cc948534f8c26104a9a6c17f02f22c3a9a5c0412693186c20d5347876a47ba9a2c3cf0415440e28291029fd33f9427e8fe88a7b1f4441b853ca6870bbc09951e9a3d2439c864825121b14b8e2688bc6a1f313fc28090f89ea34b8c7a853418b6a0832971d2c725c640c2274c4e901dd4b1e03392669a43019c4284d1f9a3e34842c350eda58e43dc22590eca5cf191c928529188de4a42355c70b0d561c22971c483205d4b1e21f843521e14a2e310841aa50302d4012521b8b6a481a906c7250121482e2d081f4a3eb15d427751e9a3d2437c12690cea3d3095413390c690b7192492d475f8ebe43d421a90ee8ebf112421e90ec800f1d7c00348518c8249420b9c59102e521260309264908f1c7c940483983ba4832412c3ab23e9208e1d692c690371c3c8f4481987ee4b8a407c493251507a60ec81e883ff076c0ff420583b608120f5c1d903d507b60ec81ec83cf07640f3440d87ea1032207c3f5081d10561fa8414901b0d1c905420783b6081a101c1db040508060ed820088530fdc214480b87a2486a3dfc44f25cd1e063df87808eeb1efc3ba47698f7e1da23adc7bf0eb51eb640d87ac8fe7206c40c47e190361fca3d8c81b0fc11ce63d887388f271ec43c9474b8f621d2a39ac80f0e691d3e407874e8fbf20e43ef47d790721f5a3c1c8390f051d5e41c87568f33211c3cc47ab90a21eaa398c8510e611f6e42887da9007216c40147a190b61e82394c8490e5117a641285e89013208c2f44569901a15a2403c8070ad1201640485689007200c2b447ad901615a23d5c8050ad10de63d683788f531eac1bc47318f520de2003c731000d1ca639480068e6b1cd400347398e72001a982c1dd26094ace2d092b2a5af150496b484b888a212a197c3ff065d4abe38692ae8263100c09840cd83be033293cc40124f14a162d89284a4f70ff493d442f80e210ba93ac3fd24e947de0ee91f68267078409946b58e1a1ad211fc21f047d119e200846683e707740f941f583ba07d20fdc1dd03f508d610e8234846308741184233843a08ca11ec21f047910661fe84188ccf1c3c33342f584460bd225ec403097908be10e822e841b077c106421383be084a105c1df0415207e1d7881e88370ff420d441787fa105a99fc06f24b94cf603792f0a49b01cc926526f87fa49ba99dc4b30a314ce60c18024a47b168c0b742b18c161f2497342ab85560dfc158453f826a073a290c521247a14fa973c03725cd4cde03393358c8e4992999c62125f54cc60978196a65f0194120c21f0c920902996c8130b814cae032925c905715b428c47c990561f22994c087001603aa993c21f0c9a08fa92ec21f24b94c9640987ed90a21fb2973c3f50c164b9a991d21f07b54c761fb931ca643)) (q (ReplayFast.packedGroup 6 0x366a04ac29113ea02549758d9a812b0a440ef8ad903ba2a6c0eb860f25fe20c4419874f24da1e4c04a84148d4f1a9c6d3860f25fe11cc21d8915906249b420846a78c6e0fdc148865b0c86347468c8d850c3a183c97f84730c0a20b448a86a70e553476321838f0b024cf492e8d1d0c3a353e30294fb0d6934762bd84210b02148c68e8cb31a6211cc2828b4c980f003c008838f0b0201346928c071a310bae1c9838911be0b342b9857b0b0a160440d88db001e00441c78d4f05d61014481825d04b2305c6018c078c86186c92e8605098f1bd435a42eb9a9e2f94148838107260ab446d838911be0b44681802703ae07740f181df180e183c97f8473106220cc54d8ad90e9e49b43c9841501d202562cb80cf056603cc05982eb012a0f141d085b1040a1de43b687ab098e07a26a7c3930712237c1688d031a9e045c34f926b19e612046774d4f83c6077c1c9838911be03a41684d2989a20c1c5974903920601340208bf69207301c01f8d1c91bf237c4818cd6990316ac1b449039206237c689825b04ba496c3218c16920730c446d838107260ab446f8c53008232044818d1c9903010412e824516a211cc6d38c391a7930f60788c809873190c92d48df83c607843ff88db007e0e041c982ad11be2f941278c3924b6190c1348c4e91bf0a4446f890388e62d4246fcc07049e34f492d864304d2369a46dc38107260ab46d588db07020e4c15681e10712078c61e8c5311be0b3410f89290049237e62981e103c6240c46f8e01057a353c10f80250bf2496a46fc90303c6077c07881e103c635dc10f802507fa237a629cd292a02314a694c28d052234a26bbcd77057e0aec6a94d778b0a15ec2b9858118ca0af46404c7183c6077c0784c3d87020e4c1568d7718e230f246dc38107260ab446d8d77187a370c638cd15052607840f18c7108e637646b14dc387020e4c1568dab83c2078ca8348db9b560e041c982ad03c2078c46d828f0522541c61a4905886a25da46dcdab07020e4c156890503c2078c6f988db18e230ac6e18d132a0f08cc10e85f1004954161e283de98e307840f1891712320092615cc2b08e211b46214c2b989211cc6cf48db872607841c481e303be0b2c48188df004a236c615891691bf077c48c88df1857035c63884731855344e689824504b62fea689cd13049e2fdaa7fd4ff04ba094468954ff9a4a09146a54df383c607846ecc3fd004a17cc20d4dc3822e48da6d5c38107260ab448281e103c6353c6d58025043a370a6d5c38107260ab44828d4f1b56370e1228d289b5717c4119490583c2078c10f80250be224146298dab046634a26d5c3fd1b560a3448c846f1bb2370c3478df29b870ffc6e183fd29fe36aa482c905051e2464a82950704ba313aa83c3fd051e2464a828c4308da1a3c624550587fa11cc2388d9f2a0709743478da6920b17c41fe89050522246423982331a3924161198c34920707840f1890512060092a80c28f186953fe21c8912a9fb05ec100473389fa1ccc97754fb863e08c2a7cc0b103d553de249858d016207ac9ee94e8a9eb1c7c2c792230e3153ce38786630b0d53c6110821f059553be2d1809d012e161c1c181f8a9db1644a06537182ce4dc2a75c18d031e0092a74c58d28f5539e1728079022153962d38bc2a9c716dc0c4820ca9c3122c3a087fca9bf16dc0c4820ea9bb1644a6654db8b2253343f485c2a9b3126c2d494d78b225334a6ac7e90b89534e3ad881ca9a30b9403e8110a99f15f42bb851c86d3081414fc7770b850a6614f8369053152be2a294aea99b0eac05481eaa99716ac58454c9a3663b2c21d91c8a98f10d42268ea2a98b131423e54c38142033c08f54c18b2a1af438d929d296552fe32f8466a97b151ca2d54bb8b66151c2ed54b3895614ac26b51078b324f3ca4150d1873e0b64a5942d39cde441c12b90d0859f0b4c1c382cea973056498254978772525aa5bc6250e014a0e2c6941b250552d616b94b384ea0a6aa58c4ab100552be0ac84eca95b168490854ab8e421772a54c3cd0599529e05081f2a94b09d416d8822a9471af418654a1897604caa4fc3cd076a0d8439283eaa93b0ec41ad83eaa93701ac11e5473a8e6214aa4cc7990615525e0ab81f2a86704d4a195495879a48aaa49c3ab27df4fbc35e877510b2520a3c2c5990e310a5e3d38785052d52461ae83ea86cf0d9c19d548f80de08f2a46c6230461522e39887a30675522611c82c6a90f1c7404842fb85f607b291ad23506154f8e2cf93e2a90b0c343ca879d0f4e1f842b284d6a90719bc2cc871aa9031664941547f86da0c32a3ec13509a951ee230847aa8f3154c2ee5477894a177aa3ac55f09ad51ce3f784d6a8e319d4a37c6730c0951b61a9884ea8d71534a2d53ff8e464ffaa34c3a90d7a1c5aa33c3bb017e07cc0a4815501064aaca20453f82ea14faa31c0bd28c551962a9945aa8c702dc0125461894a048aa2fc62108391eb63d6885687bb0f74a2ed2130e31516e3909428a8b3118423a54578e3a50a2a2ac15f09dd514e1d4940b0e2d51463d2877aa89f189420d544d8c9208faa25c06b05a1510e1dd9442a89312dc099544784924462a22c7750fe9510e2d093cca88302fc0f982ad054e0554a1e54178b62505aa1fc2a7287b188c11a543b875e16743348718a873055c19454378766) (q (ReplayFast.packedGroup 6 0x33bc67b8c8919d6342c02e8c2e8053302c0df81c90af6160455d8029191e3482014c40f15760ffc01488329577103c55d92371887044c0134abb98162aec0df86e90d0e310a207cc0b037e018403280671576103c3748c4398ae310c62d83391b99316e68184870672321262bcc5d18ae3302605cc0b18ca0184032806700c632d465c8c5d1982094462d4c65981607840ef8191195d25ce152897298b7332c2078c57890e333a605cc0b001200ec0134c5382d60cb2605cc5718a602340ba857b0b02018403280671066103c37485231ea2316c1228d451816319262dcd6b181631a2419d4ff1ae620cc69a4c5798a6188c11982a507260e04a0c808e98a7023c08c802700ca1a5455d4c4f8dfe0ca2626c9ef0162281a624c1190076022a014c1e103c600a2622c31d09dd31062ce83af0e3130f690083de986b1ed41ed4c1d8f121ee2605c4850906371a55dcce119f6094466d4903920634d41348d4a9207093c12b8d7290932dc45d882dd047234d2396c2651a71103e00b80190c7a31c2003c007028d0bae0138ce1186203dc0808c6100c22fca09dc2eb027610e42278dba85d7366c6d384431b4504ee09d8dbe83af0f644aa402d8c42010420d4027804e075c01f802d19c2097466b41d7805a338412882eb00aa336a09dc4371bd100b667d81d7005a09046798027005a087c0f081e3027600fc01283ff120504ee6708027005a2124207821f0ffe0e4c1c082a724ae1cb409d846f168610d42258dbe827704ec6cd49058be217fc33b440f850e25cc207890492e700fc6d5440f92e64bac207497388421cb414684811a592416624828d206121261c98389005a190c013925b05a22124481ccf319de120468148df828253023e1c13f1911161666b825919c9103e2c2857b0ae61604622828d1a3d00b6670840f005a53fc2c2857b0ae6160493587c28fff07840f183fd008200923e1cd41048a347a207c40f19e6120c630440f805a33842078c5b29fd1d1e50c89d5016227ca207c39307123102016ccf303c6078410e8027007e00940168c3103c6078410e803f004a1ffc675846f120900b61ff8cee8053087401f8024804f0e4c1c481e303be314c64c840f1b6e009c6ee8029059a03c42438c768053314c2078c0f193236dc0168ce111be240c014805703c2078c12d8265206236343ff9399267a49746cf8c9d198a378c21d87468e5b1cb4622402d83c2078c01687ff1869103e2078c991816009c2408c1c804f3384013890318a6326434380288e5b120462b440f99c2314c4818c990052103c12792f11a81103e6298ce112063264014802725e2120424186870b0a0e4c2bd83890ae616040f181df059a30f209dc4811b5d02961328d88805307840ee81e303be313c60b8dd51b7e00a446f844107ee015c65087c3051a349410e87ff1b4e2aec4b98977014a00940248ca502761d24040819d033e313209dd2470e5a04ec20747c3989e305c6ea8dbf11be328402b8441005207840ee81e304b6349410e87ff1b4e2aec5a18977004a01241158ca5171a04f40a280810f86103a650c1e103c611bc6d387ff0e9d3266481926b19f5323e374851c98e318641c785810cba181437a86e90d69316e343802698a7240c0eb8cfa989b4b6c6654c439aa635042438c6498830b346384c35805200bc6214c2f899a1cca615cceb087633ba603c25b04ca34625f2cbe5088a10ec6d14be59b3611446dd402d805a00a461a4a9ba52e13dc214490399c209a45f948df820e040462448db80964b22214c0570851211632e92a49067092c68a47479032067c3a3481b83c2077c28a81928f2708ac15346a79ade0ffc6b383fd1ac615ec2b985810dea1ba46bf84eb1b06146426584fd133d0bae0f081e325f90b262fa867683af1a54013c02719c102560558b42804f33fc46d838107260ab4013809505920bac2c08573008200f427681d705221e4c2398b4b1036328435393351931206e2668cf68f2716042b98041007a13b414889031b46540c6cf8c2b020a2d0c5a589f50a6e021452640b3812603dc05946a7886e2d0a175c09517e50b261c08393055a236c013809517e6075c0208ceb008200f401f829108e60b242398381071e4cd45a18c9908723294379832d05d50b2699a8b43059233bc21c8cfa8593010401f803d0de6077454d83810ae60e3c2c0832d09e62cb40a28b4a83af2f94020803f007a314c61a825d189e075c3478c2b0de630bc62185730b02313427684cd1695075e6178c3518860e042b9838f0b02316c19684f31a510256618802711b6025435381d704d231ec63882c9049e352a0ebc26903ae369c026874f84b634920ebc1010876075a353d33504d236fa175c57303ba160427986a7165a2a6c5a586bd028a32aa04ac09500ea344c14888db07020e4c15681e10ae616040f187ff0092187413282eb29f613cc1278d3d191e355c23984d116951a9e3478c2a85d7093c69c4095812a009a0ebc4731089025631e8054804f236c007801107020e4c15685850af60e242b9838f0b02206c46f82cd05d6096c134826503ae009c6968df7012a36520ebc38f0b0230d46278c41012b1874321925d1a9d009e2b9858511b615ec2c0881b07260e2446f82cd05d6096c1348265180e0b44013800f00220e0415681010d4e33ec04a84732722) (ReplayFast.packedGroup 6 0x53de0ab94f717b62f4c92c8be1082e101c82a5339830e4ce2a7dcb8105c20d3482954f980c2022a7b9c2391ee553de11686c706554886910877ca9eb04343a1c7430f1551260c19448a9df1264211848aa79b1e843c78239069a4f32a74c1d5039e018c04554e18a8a12cc96954c18b3a1c62a57c3cb0409520e9018718a8f707841779216a8df16741d7940f03d1493e072924ea8d308ac0ad832aa8cf5204a2ad3d71b113dee7bd949b221d512e06883cb1aed50e60768f54a8673d5ca4d9040a83308e4820540fa462207aa06d0d128031e243b853cda8620dcc163537384564ac29a7c6a9081d36de90380971b6d4c560a7816100494bf62d89286a5eb487c1f04d898b3219bc6c452a787860f145774315876e0e3418a82a6a54b20043d9928fa3fe4a12944c239069a443a53fc38d06fe0e4c1414a4994fe06045245257871a0dfc193524f81c600927c0c14b00493dde17886b4881f103c65a4ac58b3216745624f7185de00927b6c46d2149386685b82612079380616d8275075a166433780ad1a6a1e2c3d88d849bef1d0c3dd4df3859a378c1684de9a13a40c412590449bbb47bc6ee81f8850748a414183989bc701ac02a4ddd8086031a6ecc1f923de010c95c482385ce208a6ead28f1df2416407c8f549b9b040c77c4dc785e20e626e1c399245209fc3024d9f876e367a6dfc22d055536ee61e92869b6f083c903806901d536be90083da9b57393481f8da780ca08f26d1c0d30b6208126cfc2a906230c441cc4d9b82ca07ea6cac2e11001363606a8495021d31c62d18c709b1302b46c2c49528f534d63378d349b070f049114d7f8f7a0f7a6bdc6b709e135de2d782049ae70f141024d6f8eda2f926b5c0d102f207fa6b3c7b307b5208e1d19481104621641b787bd07c1358e3c490d09abf05d40e74d5784fe199a6a9c7811805353e1e083de90330ee440c4d4b830216bc1014d4582be13c2609c2e9182535062ce94cc9a7b0f041f04d39869e0f6a69ac0ad053534ce2f586d69a631ec43c54d2d82fe06d2694c3b923dd34961db822d04f60aa2691c0ad29cd347e34086830c0934761e4940e9a330f2c94441479886519a01ac035028d274622d89d08d4f11443534d1583ba53ba689c3a329e9342e1d594f691bf0ea446f4cfb896652ba67bc49329d133862d794fc99b70ee4a1c4cd7874e5032667c03726e532661d58c9897df0ebc5f74ccb80ce312240dc0711035331631394fa99831654a344cb988a24bd265ac037269d32ce1d6948299570eec9e648198b46500202ec05d103132961e7921a9017077c4054ca1876a07da3e8c04d0fa132761e794de9933166ca7c4c8f8b364c8ca7c4c858b6a153c2ee4c7b8b360f7c90f94f898ef49bc99982a698e347bc0fc809724a931b60b181fa98d30ebc2ce876d240607a4a19881e98cb165409f83af03d131761cf82e707b5316e2cb94cc97cb166c5f24c578d9213ba621c0bf292d30be0bc85c8984f169c2c885c298470e1c1bd82a898270d341f14c0f840a4eec0874007812600c40034c0b8b5e05ec1014c078a5e171a601c4610b2615a25fbc6c928a92fbe2ce81ea848701ac1214be5815607aa1a1c71d0d410d061a1836d06812f3e2d8926304012aee2d684ab29c214220a3c4cf060e051a4e8c60b0f924bd24e2c623054608ca30bc0390c2e104a4b9c063025206e40cb4849909225cc13482571ee125ce7c0824f1eed212670d8e1d04a23892419ce1b048a38623ffcf6d1ee2092470e438983c2078c1c44761986203d4630474f80c2310a39bcceb19ee10dc677472d80324a9a353c1ab0ec1196632c89c5027e274232cc145028226fa1c4c21d008a0092052ccff005302940148903071204ec0138073014a00a41c4813b004e240c035865904d231ec6df8487090637dc3458dd48cb302940148903071204ec013806b1ace31a424384831af61a2c6b54389871235cc1318d14871309a43a7402980522fca052c68700522fcc1c480a51af609946ca40a58052196409d8bf30712009c3968073014a01ac24386a6814b02946b346a798da099463443898dd20e221c7c35f03290e261c786590c3204ec0138009046a00a45f986430e5a0c7c9cc863d07260e2416686410ae6160437f835d09de517c5f28848871f196409d802700124ddc30c8235003208741c785810e6e0c7c35347378c32196409d8027001208d400c802917e608741c98389071e1604396806b047e0b4432e86050d861ad2396c7370e5a34d239bc24f04a6357a353c6b528dd04ee022813a8cb300a42c2865917fe2fdc99e802904b2300c37d8c2717de15ec2b985810dfe1ba428e8c131846140434a8c0f0bb216f45f14659805216142bd85810cb23454603933d19661bec37f86e90a3a348c69885011a4634cc2bd85730d2a40c42ec84570b7a2f3a32cc25f04b6357c353865907260e24993944b24b919662bd86a71af64cf465c82150c86087c30c838f0b02360c9ca86f50c6a359c2918d7f0d6a0fdc28286a90c2a1962353c643043e31c437f86a68cb3210c4db86590c0916166898d351a2a09245ff440f8e6e4c52152c1b9010d04ee31182a5046500a609d8cdb00ca00a4670802712e6161209dc02919ca093467040298af61604605819d038a07240df840f0052087c92e87ff0a3a4bc4927813b195e)))) (q (q (ReplayFast.packedGroup 6 0x1abab32c7f70a11598e24f8110acc30504a59553f8ef61e94a9f565f84ea0e943985361876a4d82a9fc2ed069654fab2ec3a90e3514462fb8510acb70d2c18656598016006c0b755bd85da56f2a8ed51d1b45584e1a38daea9e3007400b94f0a42b584c90a5635874e58d4b085657803a005c073565580360054075565381420a9ab28c6690555593e1d3813d2c0e335ab26c04302d148ee1d396112476528ab25d60b0f691ace35984bb05e9592638e9436ac8f0bb418556458d160aaab21c4ed09de1b1420d564180360034062563f8d7a16540a09452aa3f0e84a8f4ac982822b22b1ed61124623302b1dc3552b3a335ab1cd2312b0958deb0a8d7e891b118424a848cac6b0514aff5633879e58c61d983eca9330a2c3d347a9a9321ea2b17c1451de133860698ce0ac5b16bc5f1562b8b363612b14c6410c09589e1e487a123fe0cec0ff8237019e0b2a4cac9950edd58561d79614ac4b0a9cb11c6232c31588613d92272c3f0aa4b0ec0452c37187411a52af8d824abab0cc03f0469585e09e93deac2b1db49019215060a207aa51c1452945378e3218de2ac270c1c40f5611874e165c0a281e8ac1f1ed46a7560b875e16743b692032c15583601e81689a970f246a5560b97de48bc38c56098c7e1b5a9b7c04d26dd581e3b796058f320c22a28c01502d10cfe0c085af067e5144101560380c203aab00c349069a2e22affd23b061957f60068015010d57ee3628604aae716741d7957317dd57e615682a92bef01149c255f5803a003c06255f388060ff427555f1808a010c192450d8a1a416aaf4c0fd1c99552eaf4954b018d0a6e1cf829aabdf00240b5528da51a4b12af6c32900920c9aaf5c2d1059a01ac95655e98026002406355e788464232af2d2c5007e0c92a10c6c92841578e1a6835114d957861a88fceabbf101423e4b1d82fe05e458e53bba77607faaeec7670ef5567e32a959eabb701bc16755d98442087c16655c7a8a20ceaa78c0e929e14b1619295c704650a76962829cabaf574403782caabab0f246d14dc78e1a371aae9c043008a0caaae8c2d104820b2aae7ce591c96092c72455cd801203aaae5c39f07c157263bd89958ece06ca4c8c991132a0092adac6c90b4656d29d6d5c7275a0c92ae3c3250c4e0ca2ae2c7db0fda11dc2b184d2ab6b0594ada55c3815a19bc14c55c18ef61d9c0d8549d99b60e14a4e55bf84ea56baadec29b275e1e2c2b387b108f556eea00829aab7301a40c855b784ea0a52adac543240956ce90983e0ab630f3c90355af875a32cc9628d34a3f70f3c8fd540fa81e3502ad6d401052956ae1e7922aa233098488c55738eea55caad4c3cb1641569e73b8e6304c23a02ad2c3310f4d568e2bf857109d95556aaa8e4f2082095c83855a182ea06caaccc4952b31567e3268702ab3b487c1ef559981aa0432ac7c6691b09546e1e4951aa7974f2c0db54478b2e566286fd58f21be511c74a558fab1e095c13190c6ab37165c1d09599827e07a2acbc06100ca0b2aacac2e905be2da2ac9c23d221d564674f911f04924392ac7ce65049639d2aa0c3b704565502aa6c3b704565532ac6c011004605aa1f5c3cf07d5562e2db818f04255626009823cab0f15dc05c809eab0b0ebc5f24e79849a39e2abbd5770ef5483e90793ff1789560e1d79214ab0312e436986c31eed55fe828833520ed3b96772825d1ce555f62a5851eaaf710e475c5507875e541aabcc1791e9955de3b381b4aaeb0b7c11c8e74aae7216438d55719d363a7c3888e96aadf0314153556d841e01a4903556b876e058406081f2aad3021caae803d03e5418681f8f55058a4182ab3d565180a099c60c5565980235841358d74aac7018c0c855619ac234dc1298c00aabf1db45f7555d80760222a9bd5371d11556e03c95598472392a949d2db2525555eaab825f04a640a2aabce4b048e3922aaad55504aa094c72c5555a09209ac72553df875e4f7c90a532980c24ca2aa9c54b2a7155468958e8904be435aaa7c063032d553601d82a6aa9700340cb5549879e0f9a997c2d1265e0b2aaa3c06500a9551678f8e9301ea3dfaaa1c03d065554be29b81b6a42f0f4490b4d258cea3492a94c2e920a5483e17480f3241e54a4a97554181820a9aa9fc179067d366e2d18d9aaa7b16642388718aa77002411e5539a64e493411e806f0a3d54de739824b1dc954d624c810eaa671ef4a98c3c1069e0f7aa97c08f1c9954b606985b1181d54ae1778129064954a6541807b17a5549e1d18716aa4b08e41364db7870a36daa91c54b0312073a0afc6c902be0caaa90c0d32441547e97a8be4aa3b1f345f2551b8f9a368aa8cc0a103d554561c382aea9fb0e845f2520f86be483aa7dc04709d953de03080690399483ea7d94f729fa483ca8a55178cde02b424f840708f154561e08b5b1642368c3bc87db1b122f6aa89d1ff1b45483e0ab83b907a2525c907881929be15ac903820f019e4b740ba81d50a4a2f4c5ed8be117c6127c2308423157554461e28da2a9fb53dc17483a329fa1db41e0834d1869543e1e880ccaa171db417387b507c153dea7b950aaa1b088c7b854f785d253daa85c2e907462b3c1a6950b07824c8aa85cbe517b554269188beeaa0f480c3b6859d17de1c64a81c0a10cd24dfaa80c589242153fe387827f073153f65ad8d41159d) (ReplayFast.packedGroup 6 0x1904216549d81ae4982a39ccc10d7a51caa24c3a703d14ea611f823d0bd64ea21adc35b293935de1e48d7687d70ed41f5414d829a5122562c58f158932162cf8c84a9db0e9ca7656f7872602943348381055951061dd9440a62b0ee498a950d065956761d0959cad7b5bccb7b56a592b65a9448856bb9d5e112c76a4f91ad763dd47c882bd1efd5aeeb5e96bb222d5d2e1d68716ae930eac0f55747976214b45e154838746520aba2c54b24a1057e1af815eae87004c00480ca933f14b4299899eab3b56740f5537d82964df2890ce910492445273cce792242093c7504e7984ca39e2888ce8d2222094c8a457418b56169c58f573f8b5627aab9ed23129015cee1e28c0a98d31db45f780a1076e0ab41c68c68ae730b7440051fd98d22fbc1c691fca5330f1494c54af81a252bab9bd5851539495e2749256ae6b01c4928572bab4e1712b46c64f0c09439eb4690e71c2e0404774570994aa14e45a44f8d9f1a45daaa2d5451ddf5cac71181011ddd5a8eb8496a2a19f4cfc28c40ffa19e03fc70b81071eb90a161428666ad835b047c681071c455cce1d1927e9f1b5b047c6570fae1a5c3ab98c3a124fd5c3e757970f1da95c06b808ed504a239fab97c07104195cb62f59250ae5703dc07d8e12ae530b6c5a0572785c20b9c5935725976214cc5df572385c60ba44fc572188e63c02096c12d02d539f6122825b1cf95c4610e9710a6e70edc15493730559559e12b8d36aacb559cab2571fa4de13c2ae9d5d32561366e1dc8d9aae175bccb855351896e4d42b8ec07b03695c6e726905d04ae40fab8cc453236131ee1d58c7aad475a8c4e45567aace09941348d92ae2f57d41535715a62a47bab89c0a1074207aab86d70d237610ec8e7571184420aa2b87c4391d755c36223845323515b962c6858b17655ab6b5682e92dc95c2e8a78e9304be4372b84c5390a662732b83ca23093a2872b82d5d325714df625d937c952f5c1454b82e115295c1617382db153d5c0e937841724f618941955701849e09a489c56cfad9e1062b7fc61b08395bf655c8bb90156285a535ca6b14d214bc5dd4a6b8a6a149c53556fba48a1c5ab7cc9f914020b6450b4e0d8b2216342c58ac0820b383474581051d49323e1d582e3191d5b3e1dc8161008e07ca6e6d6cf1b995bde86e911704923a4a378c6f106595bd61dc950d06520c9c10e9314ade75bcc73f82451cd55bce12d824f21995bc61d19504addf05d414f56ed9caa42741319030950b02ac54256eb8836003c30255f1abe2032a9a8c2ef26a15ba62f986010ced5b9e31193b6a6fb0bbc9be42c98bd60b22191d26f06455b2618e96c881ff433c07d80ff1ca95b964ed82e32d590c8e276832309d55b8e2508ba8adc35b8417482df16c55b8650782dd13f9370e1db8dc29f03010c7c056df8196048ab6ed1c723b2111c7645409876e5022b6dc00f01955b663108416adaf00f47c0808cadab0d141ef50e781f603dc70440f9ada24a5207ad0e701f203d478056d383020a7a07ac0f51ca903e607c80fd1c115b4603395e9807e022aad3c7770405439e7ae8ee90206385a867cf552bd2416214fc5ab053e080a736c0ad01522a3a18bc03f29f10c4618b831084d739b413590cf0496098cad3426b9cda09ac12a95a6a19f399c12b90c89cdb39b4867824704be569a867d12504923aa2736d0e7219e094c73656bfad7e5b4412582631cfd5b46735825721995afe87e8ed5049244e2b5bd6b72d7d5b3eb678f0102023952b67c105020e38226e6d0591b9a3932b66c04705555b2e123902aad4b127494156a1ad4a5a82b64d26f063e13c2b63d1ff250d3dc69148f7107315b160338120a0970afc15d904aad871fcc2e256c181f603fc76456bf95aa2b9416d89e0ad435a8459182e513f55af615f82bb22795a9617496a4ad770b148c156b980d201840e855b3874656cca9349dd93ba0ba4b5c49dd93ba0b744f056b985be2b92b5bd6b715a20b844ed56b785b20b9c4ee56b5a3025ace78f829321b95ac62d583c52d5f17143bb8204ad5b2b5417289e0ad5730f41024c8187963202b54c4a309422db2a18c3c728615a9e2b6813286d316ac1e28368ad4b0b7417189ecad4714d450d45078b4e141a7f4c0131fd1441e33783ad220d5a8616f82d713e15a7e2d18caaad3b58443e68d4aad3700540048170abf71b04afd56999932487cae55697878a2c82b28c2ad009250f2a60c3af0eda480c5f794c101425942b4ac17b2b92302ab49c2ed2cbd187e96693c703e5186630c861f0e055a460ac81faaa7f0f24a9f4cfb8b4633eab43c5a303f12c76b2b96870c09039e07395b894932c74524568f818205540f9568d9df2393407a8f54ab9b002cae6568b801600240745689807e021a073c01b002a039ab43c72d003e039a19fc3c906920bb419f46b18d620bd2b42c3c9067d4fb61d3859727d95a0e11e8da700de072ab40c61f0d9559fe1d18347198259f6909884ea8471b24a11567b831601840e9562782f2589aaeec1b12bba07fa636c5a307760304636567981a2303a564c13d159150661a49418acef16dc9745675802a05baae0d5c1040559ce113902aac6b0bb4b1a5671873a0c32b37c049054d59b61d18718a817502cb2e566b8da612e428c4e959d263a542218e8eacd31b4c36a9470accf0ad419d46af8c96)) (q (ReplayFast.packedGroup 6 0x356e02d851317ee49bcaf480190e1e1c3410e81250c3a31be32a8604988b18f42428dc897ef144c1ca838317ee023c08c8cf1188a10e467687d1005a0ab2622c51300b60184032806317ee023c08c8cf1072a0064387870d070608746228ccd277218741568605005a18fc31e8cbf086e31bc37f8cc8988b33c4387870d043a31146a68c670c3a181431e84871aa93116387870d043a311463e861d0c0a18fc19c8c86988b33c4387870d043a33f430e86050c7a121c6824bf780b6018c03280190a261c3c386821d17ee350c6618c451b821874302863f0672373a622c05b00c6144c66180651a860ccc6c581c918892fde02d806300ca2fdc221843924560d14972833307060e446648d5b197d4b961c183911a9234fc6adc1c71ab548ae1c18391188a07240e38d871ab74b941944c458a2615c42bf95512ede143c1f78c4497ef016c030806300ca2fdc67e863f0c7a0d7c637cc6f19a2121c62f4c6f9ab6319c1998c6e9ab748ac69d83371ab548ae24383331b2d36466668d4d0666364a5fbc38b072a016c03080650596020c00c870f0e1a0874302861d045a35d491596a080b700fc28983950706023402d83fd0be208cc11a8bf718920ab46c895510d2a37ac6e084371b513646046838307225dfc3798cfd2bee0ff46764bf787060e446de95e92efe1bcc6e081259b5210d46eb405b807e022c04683950b060e0c1c8805b024a36445fb977b26dd36462c18395007e022c02d8125003602342898383072208746de931303923644a3193ad045d364601f808d0a26160c1ca808b00b604946de81c9013e036ca4d8d9119da10d46784d919ada363c1268d46824b312408b809e80b700fc046819d0116144c1ca838307160e442bf821d004a0494bc08bf71892045cbc182f72dae04cc0df95e52ba20ab4b41802d00b635c46c8824d1a91016ebc28d43188e31d46ce8c9b042e016c1fa84cd000d5e1621b8d3f1aca09346c34bf7807e023428985710afe36f49b78bf70a1d36f6bc297871b7a10d46e95787889210dc6dc57859b3a368421e8da4af070e541c1822f046a188c1565781a5c24c4c09945138a2649bc676577ba5ca5dfa5f8cd4d049e35d2357c2511801144e1ff870f0b060e5c2bc8571043a5dec229851310421abcbc0807100ce2fc45fe833918495e06bbd8453043a144c410844f08965e045fe870f07fe15e42b88583072e1abc6128c15085e0ce45f85781843a0ffc41083950b060e442bf803f2da20234119978125c24c4c0e48133004a518c04f81171a8e331c1998d8eaf0335c41288d48aeff4c4c0e483288a275dec2278453270201c4039806717e22ff460a83390a263092bbec3ff072a160c1c1821d1996023404f82ad004a4df4117577bad1a33f2bbcc21705ee02340ce83f5072a160c1c8857f022e046463e8c51013e016c01296d7024a04cc653800725c213346f5568d843a1874b14464b8cb6210a289c70d0c96144a410c70f0e1a0ffcb4640038cd6000c41053a180924e82bbbc43919695dd6305845325f158a6387870d07fe58a2bb9c4730821144e28986d6aee3111c2298d9caedf36442218d8aaedb1b5428c55f7887233c2af4d5e9087e112c6ce55e99b7210e46d05551aaa210e42218da4aaa336f42278d9ca3bf192c19751d39a8e017c6dc51cd83724af27a3c60d099611b42064f459b8236a421d8c189e43182c3048db2998b1a3c66284a51e41331666284a5019238247a284a501923be425280c904a23bda7a2c4a501923be47a1825d1de93c3e1478f0e9e870194af44f298fa64c72790c0c91e09142e2e8850a9e2318949024cc5894a1a44345868f019247347a38f431e42096c1328f111e5233143888f44a39b09a477c51c18e460d749a951af876a07ca89ad5cf04c6095c814513188fe353a882c13f132a511a812c3c50b5649fa80ac0d309365ac276ec7b50f761db490187f302e6207a763c5b5079e083a75bc179250e0d2cae44e89863e57da739c4f1096613d4275856b286913d6031803d09e919fe31f8ec70012015437097651d8e19fc02086e9009a554412982471ce5391e88291cd235e11248e9467f9d8e5d9437386e11c8e00fc74492eb0cfe096475b4e899d8e391c01f86e700125d943708e89226a19fa75bd18922ea10dc8b34e898c7e4992723c63f1d8e002437386e11d6e391c9328e889d8f195c37086e723be4d24bb28edd1c8e3a2497584331d8e44c419990149d8f11448124e89a35e11448e94e478dc23b1c9ca86e11d125d9421983331c8d3b7620d8eb79d6e3b7421d91c09d6f10dc2228eb6a3bf1b9c37093492eda42bc8dcc4372111441688291c1086a477a882c421087a46e233fc67f220944d61238259226a445abb6c63f0dc210c484c576b848e447abb4c06101115d9e0d384ff0a755d9637086e920ed24562398033122a4bfabb1d19d086e46528dcd1b9086e4732bb0d02d20820924727575f8a4e309a812d025066644fa89ad135086e44c2baece8d086e3a3abadc13509e15a1e1da9686aeb315d42ec452189961482af7c0152bdd3b6676b8edd0e223b62879c59f21e543ee3f485c0a1e713ac2ba85dc8cff43ec21b90f28c6b18d433f5325a64a1702babc17907920a7abaac5a103f548162cf854124095d4eac187cd04055d4666b87cd18155d3e23f85c6ae9b) (q (ReplayFast.packedGroup 6 0x1740018ddb0c3a016c38783950e1a0e0c1c5821d0c7a181400893770d1a35b41568de70386363c1f481d6838701740018e890e22378202ec51300b61c3c386821d0f92017430e863d0e5a18140089377046a1a1c1ca8383055a070c2368976838700442b88d790562216c6a8824f1836044caae921125610176289884b08da11bc02e8df50276314202ec7c90a26212c2378c0900ba04ec0e1405d8f92144c425846f00b9212e3e489d1109604ec6288483181230b2425c9d10f92212c6ba8c51090631f442d8d4d049e3064089831690971f244e8805d9812120c318805b18fe212c635864904d22fac99593a5190e317c9ae805c9813216c54d8045182a34dc1348c0917f93056022825704a23004604c0610226022a54dcc3f04a230ea4e8c5131536016c4e88d7495372a6c289805b01420e541c182ad13a237d41488b429537144c24187c900b6188c4e88d75153631f442d8d4c9537144c2b8857f049e093460c8d9307de356c6fd84f3194e13445eb484b98fa31ac1288c668f93144c02d870f043a12043e48e030276188c33b8c5908de212c6fc89d18c624d5a425c70d12ee1954a3847c98902144c02d860f08da1f2460f8057005e10443e592470e9620a44258d7d020e099412780811b2e35549cc933d1952067c668484b9bf218c49ac47c98cd21204001869f007e0e541c193b92c36120c64182ad0e67018401f857102264ac490896888d4f0bdc9a74513800636843998da90d4e36b434385128d4f000c6d085130d4e19a43998da90c3a1c3c1ca870d0706087431e8605002208cc15687331b52187410e870d0e1e18f43028011046a08cc42d8d3f0e5a0e542b88d65049e3024089968924224dca353c0030d4e3682399c0031b4212042418db118e6216c5f646a7890631ca289c4811b61000638686cb0de61b6c37a82f71ba637946c784cd0001103601997728563120c63f41c3890630b2001c1c30a4a330c02d870d0562000c6d48c1900ae103431393a32b46329c36586a70356133418f81d10e66364c6fe8253267e3532206ccc3000636a41588c190386016c6fd84cb19721f043e39297106e212cbb38dfd199a4cfc5f840038562000c2068c088007330c0e1852505621c34ab280030c4e4e8c214c31f2b461b2a001ccc303860ac431895650c16016c00186231ab62a6c13489d11b01000e0e18cc3056218c4ab283f700b6000c61082691b01000e21484cb0e22274461486e500063092214cc1b04d235e2158ccc308524e8c1f78cfd0a260ac464a82671925144e661842907de373a158c05b1986070c67e8631056100060d684fd00021cca214ccc319fa070c292857f0ae213ac01f805b072a0e2c3188f210a2636cc214931d19a61f2460a8d5904a236023e4c5130f9110a602d87cf248e333c65684290f931f246cc44299ab60c742148623188a4f1a289cf210c62070c02d8f290a26328c6588d3b04ce34da658c25504a23582651cca3196e094465d4ca3807e4dea5f6cd3f04a23592289c1c30a4a15fc2b884eb2656144c5f684cb099e36d464b83372a8e361c2f58d5a97db13fc2bc84210a4a15fc28c805b1795144e2bc8421038614942bf857109d64cac28c803f00b60e541c58bed182a33542898cbe982b01949b581172ba2369a5f6c1c30a4a4cac66187068387070c915882799ce099c67147c984ce36020e1c1c31a1a1bac6618deb0c6237ac60a8da500b615c42bf803f07de13ac6f887c919464c4418e81c52ce91f2630587c8885300fc18e81c52bfa05ba209c00d0012065a206c2691ac9070e67c8cc919da1bdc66188270386103425f93a11a121344645440d8852182c661882703864e2c37b863907ee016c2b8857f081a356c2798413153730845f687c98f9232d2209d2f925ca2a6c3e0440d80b617ac31193a50006308412b8d588007182c35486531052491cbba8413081a000c60d44299986209c0e1938b0dee18e41fb805b0ae215fc6fd8c190c261aa465887c1252e10a427b91cd25ca13cc6ad85eb0c464e946fa8d4d042e1cac32d8df90d221c446ff52e594e6155403c84a51435473625f84d12742329a658c61300b632d497c8ca7097e4e82413ccfd00b618e43058653104e4a5c02e8cb08fa71f4c02e4cc9998637ac67c8cc9182b30541348d7099f3473467c4915922a31428e6d1cd2457330c67e51cda39a182c31c8cc300b6194c413929700ba55949c58cb0a39b330c6e7cda91b0e099c6b24cc9807e3694305863900b615c42bf83ef09d637c43298829104e491c94b977700ba328c664831d2399364608b83169ab701249cb4cc38caa187402d870f0e1a08744c28604988b0e541c18cc28a27132c27e8bca824b0494220843b1b41049660884351811016e0928d5b26de143c02d8513188a4c3c6788bf5088a33e26adc05b0a26313e6788bf5087633b2622c3830ae20e442bf86c9189e13ba092c12519f92fdebb88c0d08723022092c51300b633c42238bf480b7144c1ca8383007e016c5fb961b045e4dbc11a8623024a3704af49551188a023c661c1190559311603280631986350c0e483331b1504965fb936f007e586c02d806300ca144c09297830232023c6768439086e37ac0e48d90824b57a40924bf780b601842898bf700321c3c386821d24de57a46ad8db918ea370430e8c450c09) (ReplayFast.packedGroup 6 0x17542c347c58e560ffc84c8c1f086e1f04857472b8e560ffc1fe8ced211241e4675843d13fa41f23a6c01900220232059c0b307fa0ffc83c8985185230b483f844320fa111c72880190022415404683fd0392099c83440b3930a30a46168019187210ec21b8439213a429c72c8c3b20e202cc050811917de4c243b687751f52204c42c85c7103e0c1443e40b3930a30e421c8c29185a427421b90a70876396461d9071216e008c00c8011003e3c140198c4701664c249c680891f523f640ce812718a22084b0a9249189502ce4c28c29185a30e421c8f05216e427482e80b305223112059c985187210e46148c2d0876396484e81171ec2417485b8f05188e00cc21b80230032004400f80b30e9a1f146258c519026171c4c84c4ba406208440f86130829311e2398c458d2e42c261dc0190022103a61cc98507fe30a4616908f2132113c84683ff0dfa41ac1339056985b0ffc616908b0d324262616cc2d002210ec21b8c39215e398433f86ff218a41dc97083371fbd30e661684370df21a6484d4c2d87fa422434c907a985326141ff83fd183e308437c8c2520f210f483e4c25889210d48464c2187fe0ff46109079087e41fa610c4350896423a60fc3ff07fa422421a9098983304fc7d34c1588a655ea608d73d1931302654d958497fb086410d873097e30ec48e047c18f8233cc67a89fd21492fb61e8820e96df15842e24a9b81564fc2395ca9b0e560ff42e785d519da33ac90c4a9b87fa41ea4fec5d30b9a48624e8c76f0fde13524a4c3b107d924562d485c290fb21f49078948909711c4840482f875e1db4901953d17dd20a6237846d0e6520863b692032b06134440f47d38d6e04d4a3747c9986648623e0c5d71a1e175c2e585d11a224862399d50918811cae1fe90888d5f39e488846a7887645aa330d1870a0a3ffa329c1192ab9192632e866105a118f603293108c67134465a8305249118c60df954e8c5b3b54735825d1d25182e819905b04b6395a303c3b527f1179e2da85dc8bcb416c72b80fb1ebd0b5616a90a7213610fc84645138a263f4c28090968a2713fc27e8fdc885310a47d084cb1f5910a626784cd210910362418f6684ab097412a43438aa213c216ac2d5213a110c84542d588aa10f484742b18b3e176a12ac21704c2453210bd1a304b245e20ebc3af2446310202ec6c906510006937800080b712046be4001842e4bac00082172d1a0d0c5f8400180ba000402d8395070608740eb861d2d1a3674606803f2772586c1588dc5055a11b416a8dc90e66095216ac70f0e1a18f44bb860485630004b468d9d00ba016c09d8c4708de2f220ebc1d7042d09562428c7483af08740eb82550562306c311882105a90ac61588d0107fe1c3c386821d0c46208430286471afa09446aa42b1843a0ac46d6862310422fb2158c05b0c5a017430586531052491c9488067007e0ffc10e82b10276188c4108a9a85630e0c2b88c550562121463f425583ae0ffc02e805b0e1e0e54386838b043a37d46d4813b0c46314441086051aea11bc6a686471bf20b3415e8b6c83af103467e8ced25d601742368607007e19a41ff848f00b61c3c38685710afe087434f86470c0a189c12a8d371ab210a46a484eb1e8e132c0eb87c50bca20bc35287230ce20b8c5d944299ab2019c2b8857f2626324427992e284ab019c319825104aa36046b081d71ae2103e0e4808c83af075c7a3440d98324bac16ac6af17f90ac608980972562021c012814923dd075e923882926b10176000805b19ea075c33482b100ba0b546e08da91832183c6718ccb122a103216ad68d181a4ee43478c4505aa372202ec2b119ea075c000840f1b8210a402e8dcb0e221bec6e844298002362c00082651ad1103e158968d1aea093c9758d4c854b018c152440da66e34121a1c2692acd0ac61588ce280bb1c3431393a300b90b5601f867900b60e542bc838b1e8653e40458d4318ea0b5403182c513fa084c0698ae6856333d40eb8669042e0ac401f80672da2045c622977d2e5a08ca158c21704d209449758bfc842f000467841d78002016c0eb8d9d1b8a188c6b486951b82085c606803f046a0bdc1338d8b07de0c746e580031935085e34a8dc104d235a20ebc21d07fe5a340eb8da91bea188c4108d751a9a093c60c803f00ce5b44bbc823483af4bac67181c384a2337202ec6f70851000e3058cb5081e491c2f393548003000c289805d0002375c0e18de103ae016c09d86231ada09a413382511822363c6a3803f2656356cbc18de50d4e327a0ebc00300021a7c02e80030a2600046eb860b0c62016c6b6826904a230446a3932b0c9237949d287d3198d070e6b6826904ce30441f78d8e80030174289800300b618740e193a3193e000437995a28387000c02e81c30d0e377c2438c791bc601740018de103861a1c6ef8d6d0a26016c1ca838b0ae215fc6a382cd057a09346c79399193e13cc2688b6e8387187402e85130006108402d870f0e1a08746ed81c31bbe18dc32d81d70c0a18fc3218de51a8e474c10b8c4b2c3a35b41278c110e66121c63c4217842e183c1fb840d0f824a5c39592ef0d52374c3798de083af00449bb805d0006070c1ca8383055a075c6f382b10df6363a158cd6d0c3a004411a8019072a0e2c132824d1822351c39982d11871075e00183430387))))) (q (q (q (ReplayFast.packedGroup 6 0x3d044cd888309423dbc790801107fa007c88880c51e3d44464cd8883094207941ea88830e3a008c00c936121f2507c4578191130a023c03d81791c813dbe7908f6f0d1a37ec4c24f6f9336124c8528f218b523c844b886910b1e3dbc347848f222220743de83c112e217e400c83a324fe0f7c02a8267049a4512888c48f0b894436872910b04a2435a4a7c94f198226b2880c81323e143e64b888d926c224027bacc9329d93dbe7a08f218d161a442ff85f91e8e1a141e6924b1e42266c46c8c7512513d1e2dd84a69d9f3b343888ece9e8b181c342472b81c21caa7a0c71f12e13ca6237846d1e0d33c609f8cf09e4309ec2fc801907660ab408a805505953c7e83d9721213d30ae1ff83fd18552fde5fb8f449e0b535464c4e8987560a440f54e7981662362739c001072a0e0c1544e47a4420812701c5a32be537fe2c88d929bfb5cec90095049bf730841ff83fd20f6422c21c909c9bf304fc7c94df1a1f658426f5cdeb12c9327e1fe8c9f211134061dd8d009bd7108c4aa4de7888e3ab26f2c3c1108d37861ff83fd211641ec21d8e549bbf43e42e04ddba88e04fc9e54dd78fbe205a6e9c81d1ba31ef46564dcf884612226e5c58f1b8937260508cf69b8b1c7ca934dc1898a200a6dac47f07bd36ce24985c4985730ac5f94db18ad613ca12ac6790911085e12a82169b5317046d2c8111b4347fc6a54d7f9afe4a12412c5911049366602a82ce9b2f050475b4d938b821fa4a764d8fa21a463c12291469aff1ddc2e04d7d87965d426acc34b036d355637486a49aa7124c24b89769aa30d441138ce69a935b1c3b54d47a50a118406b849324c135161e596789a8711849e74d3f8b46150c2754d0d8322147a684c6c90aa23512680c0bf244d33e61e183da99eb5844a2284d699e714dc03f81b699e3101c7d04cefa8a621641b68d7e99d71af47d64ce785da593a66ac6bd2071334e2a88c5899a3101c83d4ccf88523e9a666c22705ae08e48634cc987620d74aa44cc78b62076c2558d532e7501761f4838500b9330e3b69518997f41ac727844720e132ee21d8e58996f438486a824f1ce132c61b081d48eb30ea43ac8cc0995b0e8ca984ca98b52124c9414ca3879e524264fc3ff213230b421c90b699271fa42e34c91918625dc05889129317262c09f889c990f204c641c7db28b131fe730824920a131f6aab976098f31c74a0f4c758cde342a639c81318d7480c660457b8af617723b0d2370ec22fca62cc75f1309311e365870a9877097412291388cc319848b547c58b66146a3afc75f0f8a1c8ca0f874c98730f3c9d5475f8ebe25c24cfc3cd25451d7e4cf871d0ebe311c21e8c3918b230b461d4c598ebe311c2218c39133e0ff434c907e988f0ff461c83ff20f130e64cf871d0ebe10dc227844907fe30b4847499f8ebe30e462c899f188d319e1ec905698bf41a41ec905498b3317c62c499f8f8a0064988801126f6022c3af83ff07fa1bd437484a509e2147c4cf4c5f889e10dc1ff908e98b30ffc1fe907f088641e2623cc470ebe0ffc84c83fd237131462da8c4b8b421772623c75f07fe311c83583fd086e41a2623c3d907fa311c21b9054988f0ffc82b4c398ebe30e41ff84370892422a61cc3ff07fa391c3af8c3b1872004400c87c50ebe0ffc1fe937b26221bd4374851f09e217844cf4c3998720f648ad843d22b930ee1ff83fd187646ac22a91a69877110c21e91b298730ffc1fe9763087a464a614c3d129bd24864ad840712c124662b591ee8ebf24842f880110ebe08d400c87c5011a30a41af8919011630e408b868f26f230ec622c24d20dd30ee89e84871ee930e600880190f8a02343af89190be208d42fc835f187210d48d08055049a44da61cc5f900320ff48cb8055049a44b2614c3fd20fa248421c90a692430ffc846491987fe0ff448c8c2922d5246600880190f8a022c1ff83fd22d6246408b868f1efe121c8c1475f87fe42341fe875f124230a68bf843922bd24863af83fd1242246400c87c507fa312434a82ab1e3e457c61c918092431d7c00c87c51242312434a96b492430ff448cd177086a457a3afc91912421a543af492187fa429c21c907c92330ff448c8c29214d246648c868f0ebf00642fc83ff07fa248421a875f048a3112490c5f9003240c41228055226d24663e2801907fa30a461d892118920aac48c49218d421bec4908435206209648d04921a1de09648cb49198bf20ff46148c3b002200643e2808b022e24841228919188b01548964921a202121c7b74919848a096448c828f123f0a347a049198bf200643e283ff07fa246421184071242247c73980550dea448a61dc0190f8a0ff434f91bb21fa4794624828f05563cfc61cc473123130a621c825d21dd1a9e353915e984b5c34222845b08a246aa4d7c43708863ac24d2c3b326a5267e4cf89af0a522692410c42317851f161fe87c5104211144fec4371ca121f62278ebc90431f1441083ff07fa114483c482187fe394a3e2c3ff07fa1f0683e908d0876395a39bc5ab07925caa395c3d1240d174e24090be8b9f10044c245cd83ba230a200c3ff07fa1002059c3ff07fa261405984018e561734200873719de10d43e045cd87fe33c421c8435185a33f2200c7c50e56100420185cf104217342e9858690430ffc6128c2d05a9173e20084030b9e) (ReplayFast.packedGroup 6 0x597c3da47c38f86338a41cc25d048a35323afc00110721d7c6954839851e0a3462a47c38f8633f412e800119b11f0e37d8d108ebf0a4461b46e3800234dc68b82491801016e02d8d6c854b00f4152464b893647c231bc3551bf91826259854109d5079e09f81e68bff0e341bf83248bf343b481845f1844e0a622e7c00301764a022e6cfcf1c9e067c7cf448594d612121c4c0030712009a279c00d25b112165de8bc10a5629b2241cb550a6a2952201d08109a242e2200d71b080239641279048880309a41288e4a803f0ba41f1401185ce572a001c011137a17e47a08003003e24044c2875f0a9626dc2928011137a100c1e28551135a162cb69401f803e334c00140b3893649fa00fc01f002226f42fc8f411cf1007e62c8525002226f42fc8f410b1e24544099203130a121437e86ef0df237ec4a7801100064844a4b8cdb0ad60e149038115094d00663f787dc802330c4001c5f90166000c7a089bc8007000c00c8011003e15c42bc80891856261200fcc5900060064008801f0802167c2e885a10a8e2614044898b0922378200fcc590006006400f85cb0b6a03a42414401800648640ee8d9d1d0230ac7a2897d0b9a1f0c44c40b38b9e02cc20085250ebe230c200852509e6380c44e840089e71adc20085250ebe2264201858f1b8a374442c44038bf225c2200c5f912e222bc2c783ff9ba624521feccad09425d3a1f9c0ab1de1064e07083d124a504961ce835507bd008e2db872a8007261401189bd0ebe04942aa8d53032613dc00183ff07e60ff442e89ad1336101c2428c2d20f2420c83d86e30dde41fc31b8697210e421430490810d52192a092c023137a17e47a08985090a26143af8543024a5a7c2d18819004626f44bb83fd08061bbc279813508021d7c29285f92d49100601189bd130a1d7c29286f91842171c40a8767111601fc0db835512164a0c4a04125824a23620c9c5f91e81049601189bd0bf23d040594023930a1d7c2a680231e8a04942e888c90326263c7d24193915e04fc4d64125930a064c2da84008047064c2da81df130a1d7c2a680230022168441c92190716486c08a81130249064e4c2875f0a9a151c2fc80230032064c60f889312ca2584474817b0be23d146fc88bc8be317e460f8893130a1d7c2a3896511d205ec0118019032615342ff85f107fa510c488895b110619dc3379012983f26143af85470a9a41ca200c4010e3a51da242cc1f193d04961ff83fd0249120e2418003090939f62b885790bbd1d36067874c925301e40874913879a48ca3a6d04b20c117e639180190bf21d3492d85f1002202441ae8235130a39f494a4905817e0a9a3a6d4370e992276292875f12511d363a685ff0be219dc767474d8e9a26f42c78905091e227442b87f323e1227639180030bfe17c433b869d012239f4489488b913a4a0c4454ecf80061c744c280910d3a39f637f875e9b7354dc1248263228931fe63f903c9b3b00640088088992347a4648825904ba09148924c919e62091c88c4c4f8e460faa4bbc5a7136d244e489948112ed121624290a1090e3d72241c003090a12042418f6497ef163c24d85c4920b000c48287230d41233e39193608e9b1c943a68c590ba23b3a464cc590ba2168446788c88f9310fc22c8eaa8e9b316462785cb094a2fdc00f8011018a3dbc24785530e9a1f246158c90890b000c1ff908b1eb612148494c4f800639f462c4125824a36e4606844d1b3930ae1ff83fd189e30ac90c4f4598b2008c00885530a9a05aa5fbc1dd17ee486462c85cb1d9f000c73ec6a31bd71bfc0484cf1a06239f48904bf7876a0e2c1f640038bfe17e400189bd19e22fdc3938f4497ef33c400189bd0b4207746f592191d9e432438e85df17ee2612864c0030b9f173c4de4deba192000c4de85b31d9e008c00c85b5032631641ff83fd0a9a43e447488931bd605ec441900ca1f3000c4de8c590a9a16d42d98ecf20e5432600189bd0b6626da5fbc003137a0ffc00c801107fa1a3c252808917ed3a062a68c5891a3096c122825d1d01233e62c83ff07fa151c2a688c311a2233c20384230922469a839c99b136e26b44578cc712013dbe00c802724320e0c1ca8f3b80020a9a678c003137a3b3c62c83fd0a9a56344cd88d9135a261467888ae931f266c2488984931756341ff88c9131e25dc4c584231f453cde82f83d920e5399e86490d9049e399a798d10f04964542790c0f102413b3e00189bd1863154c62c47c998b23c042e885cb18621f224aac3b50e3a4fe2494c97d0a6a2262490c7230c0d220e490895480073c844cd8f6f0006124c38e86a5003200444c2875f0de63d04a0f88af011a01fc76740039ede3d044cd84931ede220c79b88d90d0e19a438e899b0b1a3c841ff802300320ff479880b1125258cc48085ab075e507c4578191250e05e41e48779202e5d4c807901d240604f421c80030e353cde38e85ff0be200441da924b0cee0e1c04880bf054e0d7411a4f319ede1c74008801f11b23cc40659633120216ac5f7941f0ed65b1c4574f319e423c02441cf6f13363c84008801f1106128488886871e823cdc0f280ab018a3cc279bc3d50e3a0ffc011801907fa236487c9361283e06444578179202e403c891901c9e633c8488886871336220c25083ff07fa3cdc7988f3b224710e44c251119ede)) (q (ReplayFast.packedGroup 6 0x50448d4987913605044c34ceba06e0c1c85c488b9f563eb435e8f6f0cde246a201c87711161d84434944328d6241c30085f3001e008430186cb02de250c49e841d0cee19bc2018faa90ef1d842f9800f0042180c0b4918f0d9642844a58877028204f446548779f5a1af44d4486190d2218443b813d19d5463e445946b10fd460e3908c50911717cc00787611116153420e802102de180c36580f3002e02244bc84d1228f01ec45544d1843a394471492cf1cba13444a14979801e00840b785f30c061b2c44a893b12f20504675488b81e6003c00b80890c0217ec2f986032222263c3e0889512a20ba491647c191161f0289ec5b5002e00749a09135841e0f440755121a10641e488ec4871eb1333e8428ccea1431d84850889e8ec3451c1b0913d0aa644d438e85e1223a03cc0078221002e0084111821d003a444404580c50ec2460c2b6856b0ae244840e691870d2a1ba41558519077a066c1cc820921cd461e10f821d2091460e0078553226a1c742f9841b223a03cc00b808b228e44f410f8021043a179c9fd819b039a05c487991798dea41228a3d13d0aa644d438e911d01e6003c00b801d228e179c074808b018a439a8a3c553223a03cc00780172242022c0ea513da23a03cc00b801d226a1c742a985a10bce03a42f0821f001e087404590490d2a439c06383bb2e2144d63909124a09344d4ae79049049240d2892c21f043a40f4828824520cd448e1a39118a243003c010859f0b4205c288ed46510fd4466a60960e90f721ec430859d07925d42888c5fb002e499287cd5ff2b0523f61e288fca1eb33049098124a1db167c2a685d8a1931dac8ff92fca143223c44288911d9f1af47675085827e050445b504b83b616c4825507380f654ba7f1c513211a42b42828fd689c313847f190f4a09711849ce5013a012252c46a88ab027a0084007900902d2404c7cf502d874e58ea135c21f043a09aa812d02506960d1c4485025911e0d3c49b50138692252c804c00f0042088c10e8327064a1b240b54f9581aa034c4704f81801e00740634f41a4ca147a459c907111204f44594efb9e823d4277bc21f043a3bd477b82471df53dc61499037051a417a149c293052240aa7b7c93d0d7a261a66ac22719a93d761e694f09ea3087c10e8f45a05a410412290529e83087c10e96cb207d3cc644280a911113b3e1a396349d0302b40558a9c9cf339e4720900903523e5273cce791c5e06947df4e798342067c752484585a2211416549e589262792701c9af1d5537ee16895d9122937e60098009018937864ca9582987b30f41014dd19a1249bc0af4d3b8026002469d4dc5a7ea1b2a6e1c5950f55079e2cd813f03ce101c3b8876f0fbe1fbc6dec4770ac613526cec3c305b25a626c0c3d1243535e6947876a9ae3368c24d95209adb128c2e34d698b1a12848124d6582f614bc14f4d6187a203841054d538cde327a6a6c3d1000534ee2da894f01ba0832697d4d3021d34ae29785c29a3f481cab6890a9a37169c5e74cf58976063428e4cd98a5e309a669d54f001a4e3264fc3a328ba0f8264ac3a10152542cba4473d8e7a3302646c35f039d236e27788db09d5202e2da880a98e347fc2e440038b6a486c001820e98df0f14ae4820298b316849fd4c55a93a4a1261fc597028a33d2150c2a105460e6261bc33706664472618d003066a3faa616c0970086000a615d20718430dec0fc4c1f80da499a600c65d0c8e18125fcd0a31ece03f472f4bcf8b16170a003d583000e2fba53fc4ab0b4e1422535c0d308c212545e749fd8b664cea4ded3eb0a9a47d24dbc5ab2b4e17024d6c1152571197e32f899b8132119a001c0032411263e00196ea9317000cb8a498580065bd24bec003262925de0018dc292e3000ca86496580063dc24b0c0031f01256e00195fa929f000c99c4941800659a248ac003249d0a0e00182829223000c53f490b800631c2422c00310892406001947091d3000c68f48d9800653aa0aec00302b9232600192549187000c97b48bd8006518a0a3c003028d22be00192aa8c0b000c30240258006009244ed2650bea119a44cd26b00124d22449c11729f1222e44589fd1ca5222e228844520f1209e25587c38b2a51ca3afc0410831016e02d87c3104d14f63de80f1868e353a02dccfd1a22016c37c8d110f861d7c37685710afe14f430d84eb111635c46c080f1180235942658451171d222e000888b180a09645fc453d8002224c10f88990a7a222c5fc4899843e5582449c0030e1a1c3c637488b8002096c1328d1a8ebf00041c183910e59016e67e87c31a2200041c1839100b61cb6376832680b734443e18cfd00b61be49a5800307061c3439680010e1e0e542b886930d32195c32a82a9111613d4302875f23de0074b6d405b9a221f0c44986e100b5224e37c8d108e5b1be43964883807a018c094819725ae05ba396c2f70dda220c01e85710afe1b8402d81b9025205bc9a584ea81e300046b08d170606360202dc0030afe15e428e8d210716083c000870f072a1c3434686990cae19546f995470c0a1cb400e80f11ea214f402d8d68910700044418d1b1a5e0c14646488b9656241cb148dbc91074a84181830719291d7e000875f1a2e30fc1498d7890832afc5c9963d179914f612c82451a75015e02b84450a791b4642086d090bb) (q (ReplayFast.packedGroup 6 0x23e449249178742448a38ad5050f6a265c90185992cd90c9e00780170042088c10e801d0e2a59b435b858f0b320c9c075899091f30ba443f8221043a241447c83a111a923e610e8221120a250c77b88b1122e23f4a6088f90f6a100a77bc21d0442241410e834d11aa5414a6087b4920b0eec4824ef58e9a4184470cf65057a3d4a446c8e1111909ae007802104d521a610f88691dea447c125918c9deb091412e91449cef087c10e8e67048a096c73b402980520f9273dc3c52c26352a135c17104d539761a382ed2ce1392e3b688130c9537862d4927e9b8b0f34014482585b603544124d8f874e2f926c1c349069a24da6bac21f043a3c3478a82471e39349e17482e5121923860bc88e0897b12f49e9413189b604c2679c68b059d323e73d824b1d7926a6293829e8daf1b5c49b4981827a37824bcc71f12d91aee09e835727bd17a635d86b90bd124f6111821d076e0c92201c3af0e3e100a483c76d1026336236bc31b11aa25141a6871f0dae24f2455c52d184d1b5e1d0821d182244644834403869a0f7a18dc3d508060c6c48b9009076e249436b83d508060c6c48b9009076e2354007801d132e032cb74866f01620d6479546d7922e22aa18dc91711560f542018345122e1b5c46a8c8f0d920c6c4d489791a4e1dbc3b38cf3130134160c891110a3d252e35b894a991f0d1400780210782263c4cb816b191e15ec492498f8c0217ec2f986030b3e263c30449178dae0f54201835f043a152446a822128b657d490e95f510fe3bdc05480ab122d340e11082231a0634141cc4d37a8b644f2414c82921111f4e1db87d288bf01ec22f457b8446087498545738ae615ea629d009001e0084111821d0a9a1bdc6294d17865a1bdc19249b3869a36ba36bc34d0dad1f4e111821d064e1f4c19246d79a2e0f54201835f0aa617ec30186d720ea41bc00b89b309fa49448354d1787aa100c46a8d17076e0f5420188ab136605fc69393df00fe2602693c223043a04d409f832d0d9226a268bc8d507822494647899692770f141a7893a99d7163c3254cd5917e0f82667c21f043a3bec94a86fb20cd32de1d18d830e2d30deabf90c4851f3dc41478f068527163c45f428f85263bd41478ef898630f0487a4c1985da58fa5e7c5ab250d261e16c83da92f322acacd89a892eb123c08e45d98b6615042ec494b826a48124a1c21f04420f4443b493b82f216c461e492d9f2e408c1838fe491d714d45e748cb87725d5245fc7bb0fe6192a1f2d3ff07c922ce45988bf18623fe245fc339186e443a459d157186e400a44fc21f043a4394bb5915887cb24941f283cd129624cc10f821d199920e611382d721c9107e2d594ae8387087c10e81c31aea345c1258d368387087c10e81c31072349a1f2c41f07ca2256007801701190f9695d941d07ca507a444c21f043a363a20fc41f0e46507404883b507622224445c21f043a45e443048899116507c4598711043a2222445c6b7001e008410e941f02d2222c48387112185222e10e87111f660a3c7dc4889a0ce0a3c81e487b843e0874b85486190c232da43bc0e1059521c6866825121f921a610f821d22191d8610f821d19221a4c8749127048a454a36ece8b0492443a20fc21f001e005c20f86dd207e3bec1248361011a393236ec21f001e005c122825904b6392c82083610119107e10e821f252a003c00b9029206e40ac12786931c92507c0464335843e08748269063048a40e2014c22104460eccb888029073109ae20f8869066a0754379826a866b1d840758335110a234c13590850a6a1bcc7d34335843e05147cf8f9b1c520cd47d38199114e14cc44a43358dba0cd47d74869883e1bd48c34761843e087445b917901d6251413586f303aa223c29a8c18883f107c10f821d18fa087410f90490dfe1d8481c84cf20651d8610f876110c341341248e5c8ec3087c10e84cf20921bfc82382491cad107e10f821d1f323e6c1248e2881d7100c3b0800f004203ac20f85a1268e51ac0b7441f880621dc3b085f3001e0084301821d02d22184365841f111e222466a889e90c317cc007859f0a9a4fd42ba84d1883613b220fc021001e05a42f986030d9625e42f9800f002e01fc046841d09a103ae43b84030ec217cc00780170042180c07583b502d2107c2a686cb011225e420e84d110d201ec4304869801e0074061802102d2223c42f88851e6258bc44f441f80421d84007840301d60ed40b488770e4a18042f9860310d216d46e293f50bba107c33b8871111e221444f8145111521c66678943119604f444548698042005c3b08191080621dc007801d01d60ed4061808710e221a407490e690e3100c3928091043e08742d993fb0ada1474374929481d7100c39288770ec217cc00780170042180c9fc808901d615342a386cb02de10744bc819709a23e0476393c3228e21a2075c5f3001e005c00e911101d6031c20d8ca527861f0449d887112ea22fc475892d07520f2ca8e487788061c943b0821f001e008410e83b310ee16848f7816f0a9a1784b888695252921de2018877123521a63b0886910be21ec431491b8766003c110821d003a55ba43bc4030e4a1d8410f800f002e0874048945b011a1bfc82444038ec218042f9800f0042180c10e88770b42100c8c786cb02de47bc1dd8677111633ac4c3866f1112) (ReplayFast.packedGroup 6 0x14485640399232083a01bc02b216a00dc69a8e5e806f00ac85a8037207609748324037807200dc8278065005642d4026803f20ca099c2069075215a0fbc9bd863d0a2613c4214851f1795014612e840d007e40ea01cc40f006f00ac85a825120c900be0e08cd2805700ac8278cf500a242b437f80391cbe0144856938b1fba014c7d78127009a421c01b802f20ea06843198c2080a700e472f8051215a4e2c7ee802b14fe413a028c02b209e00e472f9317212e18ec30e82f7005e0134843805100c63f7498e87cf0eba4c3453f8fae80a300e472f861d007e00ac827808d06be3464832402f8072397c0269087005e42b421b9317212d00be01c8e5f005e40ec01f8051212e019c32097450119014601c8e5f005e40ec01f804d210e10d4851868f1126174a01cc02b090100be681802b80564de472f906501f6378c7b3402b80724de472f804d210e00bc7d7803720ca378c7b3805100561f2c3a5808104ca1144651402b80a630549bc8e5f005e3ebc02690870c1e00ac85686f3218232d421d9395212d014e85193790822014c77b4411a146397c083906480a74de472f933d1fba014c0269087089a00e40178faf006e02043a49247196a148201cd3791cbe00bc7d7819f267a3f72017c643005e551c72f402f8a76428c026908700ea00bc226933d1fba014c01c903b27324bc49d1907500d643040d28bf90c2602043a49247082211b423790bb02763c2201cc53b2146097c01c90748ba7174c7b3453b8a7642b437990c10d2a42ec37c8d108a7714ec27b9321267a144a29dcf071e1a0134843933d1fba32e43e388370dfe1bd485690c108a2069c265853a9973013484386ff0dea42b465c90c09e1b18f472f45218dea430201cc04d210e113401c933d1fba1bec37f90c50dea42b42de90c1034e1482783d3791def3bdc72f4a7fa73229fa77bd07504ca41926dac04b269134d6134906499eb33d481d4d118e224312681ccf5209d01360269064881f4bac827440d84ce103a026c04d24de40ea026c04d04ba42d2026d065009a425c98b8e5f272a340a026c04d1ece103468890a2881b01342064d118d1e174e24390be809b0134030806b1cbe1206827824f20c901362e9903b009a1204856906525e2413c126824f1a21346612690749a23397c207c40f20e9120683285d32076120472f92f11a07093c82744818a4a0134046861d29f2143c1af9317212e120485f868d0d921c122e9d0650ba6428c12d8e5f0082224a2e9ccf5209e419412d8e5f262e216c2e990969947328c83a4cf5848a419266ec04126cd328e37f90ac98431bcc8604c158d2a42ea240c481090e428c08b8f6694ff0ccc83a49fd8b3211842b449af8012499a4cbc09924f12646382867f0e15262e106820b0ad630824a1c03f271d241e48394ec842f085c81849338742156a45bc3c7116d24be6219440904b126c41249258a4e29fa150c001054118de1ce8636922f0ec4651491183be485a47ec445135d23e62258c1491df16ac68c45d98b3e1762470c54113f923562db8cf48c13167c304474d870e1d3230ec61d2c31234e1d39214918b3fa4aa548b785ba4f3245ac3b9131522c61d794a2913716b4a774885875a34d242fc8192d9d0c4600083108fa70d7ca11474d872a2442008c3c500211cce0af87d11a111c566da85c28d134a3c40843278e4e4d8217cc7272c650ad64928327056a0eccb888221043a0a9c17c80bf0d111b5e25087368d1324cc10f88ef079e595c36b86890e9a238236bd05105763da217cc2f906030ecca16835d20110be6110821d07660a9c05097110cd21ccc45b83a9118a166438c884d23fe50b439180eb110a58cc4698bcf11610ad64928221043a0ad4b8891f907760be410e9711077622e411091f912ae167407589672982204c38a42f98dae235410e8916856b0c9c492885f056a0dec110821d054e028433482f905ba0ba443342f984420874482873311a90ad63348221043a0ad448288d50e66028415383b7122e1b5a15ac66905f223bc1dd82b485f3088c11080a5125e016c44d8399077622d215ac3c311aa0e840ec8669043e087462081d7109a215c1a287730fa6560c36b82f906021e9c15a82b921ae1a24869489b90ce02ac399485f8cd20c9c492885f01421ccc45c80bf113523be33480a52452087c66e8d11057a1a24681489b90da0b7c495485f8cd22494110821d054e0eec1db88b9126e53042ce8c411026215c3b98cd71122255c42f886d28ca259c38ac951093a47c2193c3270e2a25b242fc59907360eec38c963911711c56492821f122637144778e7287af0f5c0078017010e39da1ebc21f001e005c10e824d04b209940438e62864f2494110821d11f223f438a834507ae250c46a83bb2e220a9c33480a1064e21543ef835910be226c2cc8d8492871c5447e800f0442087400e81e512860edcab7494387aa0d4c36b47158e2a079447e800f0442087400e894306f655ba4a1c71503ca23f410f8221059a0874afa82ab0d0e1a2485b825d20791c562fd85f3043e0884301822311aa07741dd97110e2a0b3414188ef8d12344238ac8d507765c4433483d111de0e8c38a48ef910e23bc656859929061ed247ec221043a241446a8991074208744a194c10f6a23f41ef4991843a088448283d5204a0d141db900891f3)))) (q (q (ReplayFast.packedGroup 6 0x3c48a421d801e242a0e1c00f1201059600788e882bb003c46c40c3801e0572014c00f1191009600788bc8043003c302401d801e009200bc4611135003e0b2800f002e3d44391831a801f059400b871d001e008477d400f843e08740b28c91002e003c00e80c307c90076014800f003a087c10e81651922005c110893728ca259c4a886930d320aa44868227092e40c2014c00f043e08740b28c91002e088c396400f86f60e0c0148259043e08740b28c91002e17cc00786f90dc21bb40af832b12ba070c43d88610996107435741c386f60e0c014821f043a05946488017044206e434688b3059a070a12cc37b070600a410f821d02ca324400b871d044209646c183bd050e1a3415a82cd221e08e4495425986f60e0c0148221003a0874482890d02ca005c6c187490ec1007610e8165003a0964436826b07760ee4180426b803a0594007822304d61f1c10e816504b221b41358301921a349c49b82271b064362135c21f043a059464880c3002d096610f821d02ca324400b83e50766030e3499710803b059400e80170e3a0a1c15a8cce803b003c00e83e5121a030c43688b905ca02a46ba41c3802e1c74010892b002e1c7416b82b482cb005c10f821d0df64a52075c1f303ea0dec01ac56b041d008617182b4802f00d4a0f800f002e023401a87cb0c0217ec2f9800f0c06070c01092b126c23d7458e4021838600d41f283b32e2244940b280eb0f96087c007822100420874482811520260c04678816911161adc19a86ff26665bcc27885bd04d5070e01a821f043a070c94a83e507665c4434a8120838703ac01a83e512364d841f2821d043e05ac4cf83b32e22070c12782451c91070e00b80210322087c0e188d104b61a1c71c8e85057e22320e1c21f043a40a20b2c035082205920b5c833049e096c7b54165812200d2075c035012200d41b0803507ca1f2c30085fb043e005c10e80eb21be070c3298dc50f9d03ae01a83e507665c4430085fb0be6087c301821d0d0e244c44a86e300520f3c0758b1d10c61ffa075c035043e22543718029079e0f941d997110d0e244c34a8017003a3c8201ac21f043a00d40b280eb02d6093412c90d682d7087c10e90eb048a44aa075c16b043e08740b28035060a03ac448832512a2103403f824d04b2398a075c03502ca05aca328305044208744368d2707ae03aca5683b72e2d0c1610f821d07b23d120b5c03502d60b8c425416b82ca120410f821d1922254433f8c3682cb25b401a821f043a0ba417182b5090221fc252875d252900d60b28efb006a0d7c18280eb0901059677d8035043e005c10e81652622437a0b2cefb02ca05ac00b80210dd21bfc682431b869a15ea0b2cefb068a05ac37380eb06be059445188f712c60e8c2d883c907b6480494341659df605ac37380eb071e00d41af8345026a1b7418d83c102ca0e8c1ed87b30f6e47fc3b38d4b110e23cc0bf852b03651b762fd801724a223940c086dd1ff51b9e77d8035043e005c10e93110902564236ec9510846258a290c4a502410c960078017011a5194045416b864a227c2408035064a087c10e8c91001e00842da852127d605ac3948c508af70d444484521864a03ac10f821d1922088436e8553295a1784290869523f10c9601a821f043a0c94182848101d60d7c2bd8c510dfe225486f457b81d60c641af8c531a6d0c960108017006a06ec007883d06c60c8418284810a8e31444c7816a860b087c00b821d2622564201ac03509020c1410f8221002e008410e80eb064a0d7c0c881970a8e314418d85210af60edc37a82a721be516caae45218c0217cc007801d0cee032c290890d0e923c8a192c0eb04460874192893d07720c6c007801d019614846ba4305843a087c1829294866b087c10e9294860b087c18286ff0dce22ca182c035043e08741828fb721ba445c12482471d260cd48a743059f3a00d410e874b1fc20c14374821d043e431c19c90e2860b087486c886906564384182873a8e9700d43a58869043a0cac41f83070e7703ac39d4869843e1b6c459483f843e446c12391548e9700d410f821d107e21a43a586f510c11d2e35b8307044608743a58889111e1c7c19683b90636229a444c35f0dba1cea3a5c74b112121a60d181ab1c7520fe01a8335801e005c045808d0dea51941af873b060e0cd239dc9370e3e251201ac21f001e005c10e8fb921ca21a444f95910dea1ba437f88892322462418384cf0c2a1aa435f883f0e7602349bd819d200a049c01a48678d2a0aa2431cf9510c6035c433484b89020ad241bc5b5190a153c34c82b08f9f1a1435147cb8442087498383e48f8f055c962475d89021bfc2f042d385a61d748a082491dbd1d76131824b1d0509ae13589a08e970d7c49b47498cde255a394c00f002e007407586f30dfe261236ec0eb295a0c6a31ec39d1cf518ee7948efc8c67089cad646138162503464c45d3a47a07ca29dcf1f1e52212a290c90d117202c44ab45139b7254dc86b8257221512064bc89b888db163ca0d8cc088530bb4398441186ba03aa207c58f0e3e327a206c21f043a399c73b86dc87df1f4402484f084cf100437d90671cc2093c8284081a5d6433a029c6a30cba1a92028c72127f501361158970806f049c02c87288057419401590b5009a421c01b84531cbe10e484b8067089e) (q (ReplayFast.packedGroup 6 0x2fc45388f1111a2372453c0bf016a02841f888a504464d1445d88a7116a264a1f5c1570292055409a83f1116623ec4a387fb112e1af40dd871d1cba0fac4b448b3829205541fb892502ea23fc3fdc8a513151fe61f883fb07ee1fe44d188f51312169c45991af03e603ac4af83bb02ea1c7c48e85090ff65202459c0bb016a22cc45d47f987e21fe44c988fb118e02ec05a88b5116625a2463c3f107ea0feca4b81f3128e0eec35e8923117b134c94e8cb2916b0fc41fa83f9014202ec05a80bf0446248c6b0866f126211f469890d08ff322d42d383fb07ee22eca4b81f3077622f43fc850902ea03ac47388e311831c7c44b48bd87ea0fec3f6920309a61af449f893912121c7ca4048bb814202fc4cc892707ea0fe4337847d0fbe2154a4088b98e3e25ba45ad1af017602d447f88b3844600d23e7c7cf0c75227e24985c08f9f16bc0ed889f242216243e748a787ea0fe4487888d12b1227e2d781db0e5a50b444f472d87e2268c3968946914b037406c801c913f076c2c7889f11271c7c44948a38b1e0fd4451872d0d7a33a40778d0691470fd41fd8939268e04d426a849b26492286a898810913f257c396893891370f4410f820a912f16543ea489585ce18f2396c3f507f60fe42ca86bd0e5921b61fa83fb07f2162c436463b8c7622b2449c3fb07f2076c9b1463b82fe18ea445c58f06e30e8c1fd83f90e2a0dc49b1473f806a23d231dc5df0c76235c445871d0e7e4d8447f48918e3a4d8239fc5df07ee0fec2d385090e7e2054373896e911b19bc23e488b8bbe0fdc1fd85a70a121cfc40a858f0b851b9e2c7871f0b8518ee2d381db0b1e18ea2efc3f1137500a60149304864b0ed41e78324806b0f3c01a93468b2f1fb4a3e43f18dce165c44683f10bbe235c2d093c3268e028409a89990e770fd41fd83f90e751b9e2ef88931115165e37389b5112222542d781810bbe165c0ec863a912b177c449c529130522461f885df112623b4448852b2856225a449c5df0a5223fc448c88d07e2177c1fb83f9194a1ff4763488fa6da58c2446c983092226623fec175019e2aea3e7c1810c751ca60bf85088bbf177c1f8c3f112dd177e39485df11ae1f3ca1588ac8f9f07644c186e7136a14c49fa85a50b6a23fc2ce817b0c75177ea1588a10dce25ec2ef8729119a16740ec899d02fe16b431d4729911626ac3928ca1076a16840f283f707f215342ee85e10f9e22b44c185a5091e14c439487fd0e82122c06b93f91269222e37389b4881b1c8420646e78a8e1b9a39dc593003311dc00c84d48dcf1b9c1f889590dce16cca55859907e2254c2d088bb28b621bc24f888a8dcf0fd437389830e4a42bc84493e324ea106485b804108b63982373c5b30e3a312c373873b28ae220239dc9990e76235c445c3f507f23022444c5a12955221e39294288c770fec1fb863a90ff480c3b695831296207a43dc54d05610fc61f8899890e7016c2c348698fca1222430c42d24ce17ac004841a907f106c30447c380e249922efc5df0a6e14c44ce45df914214a4452445da4f618a4baa43f188ba0fc439085e1091e12942ef88808a7f0d1429f45df91fe0f142ef445d8b6a11742cf83f1295511761f8845d107e1c84a2d87c310e50cd61dd91f7017247bc0608334907f11741f8872128b63144440887b11ad1ffe20c841700124e023eac3f507f6330435e929e8f8f4b5428d86d5065d1f0e1f88c510bc2230424787c68bbf034c3e1445d930626ac47f845d11ae21ec44087d50ffe177a3eac9830a6e177ea3288ac88bb26ac4c185a108ba14a402889b488bb076c4d5859313060fd41fd83f90b62124440187d90fd611dc26984d501421af409a88cb12990fc62928547136a117447f83f110c111762a689ab107e235c2d089830a8e14942da85530e4222b42ef845d094a220222ec59307ea0fec1fc849f08ba21a43ea87db0fda11d438884d2907f153441f487b893e1f1a22ec3f507ee01ec22e48718fca1faa436d38709a921a61fa83f72132212c844486380ce02221f8c5af0e520fc4b9d48618aa622b2425c9af083120fe4d585250aa61ffc456483d87420d549918cd6906716841dd91f7001e47ba3ffc3f507f6165c09f89d12b3518ee31d87f90a111f3e47f832711ad1f2e2da85a10bbd1f1e1fa83f929fa166c54d47c387ee0fe42d8926304091d863ed84748ebb4e6c23b474b83b60fec1fc85690f02080a2edc5a10bb51d26170951e8e7716742cc88c68e5b4ff4403472987f60fdc0bd85088dcf123c2f046e38b6e50d236ec0791ab11abe61d88708cff49146e546538fd2363a163c3c704720b7c163463b87f20fec3d546178a6a33043e188570abe1fcc475460588c208143bc877d0fb61d5c3a08477021210ec2454603a0d241c421c906a8c0301b442845fb86364d6c04f453b8a7618ea2f9c1490635017e02f843725de4bb430b45e7a5ea07aa2e7cc650a6a324a2dec2e124fd15ee056827505b653d44424481877607e2208c0e1059d10362a985e687cb0f942068a33028a29ca206c13d02822af21f2caa714c204fc5c743d782265572007c00f18590ef60078d3a871f003c6004335801e3532001c00f00050c960078d1e8637003c2e74305801e58a2180c00f11690ad6007897c84d7003c4b04259801e256a111c00f129d08860078940843f) (ReplayFast.packedGroup 6 0x365213bcdd319d508a6176943082ef05dc5f1417dac16204c6754177950205dc44788cf1452126c5668bf1174a163c2d48d930a722f420bbc88f1502232c1d98a2919920f3c39188cf07d20d1401a858f13622dfc5668ba503b20ebca76813d00f20b7c1e3823905da1dac3b8876f27be593c3d387a10f061e640be8177045209dc13c833d04e20c3439c862f0bd1232e391936114522dfc566882516b109b611c807904d923263918948911f223c5f148c7869e36ea460c5ab11775b1c40848b59ba61712447c8b50b1e223c44b8a291173405458f48b5911e2f0a459c71f05263652456c0d105c250e244bc71f1785223e5f18b1f1452225c44748a785ca59ca44bca811242225c451c723286d225e2d58b59159a35246a04893ac16204a447cb1f15022dfc0ca8a2905be03440769578911b03441e5807905be303a445d49b047a01bc9a2488187a236041078183043d21e639093ea90eb19bca4093d719ed21be3bc877b0e621e94b33486d84720d3416e910e90d719bc309405d86ba0172432d53f250d201e2d0840c832f1c94a1b412f825e065a402c58f1009065e0378196900b52049228db28ffb32643f48db28ff30b6495243ef845e4f541f745df8aa25c7a1fdc59d0ed621347448c4087f316346d943f78e4e181a01ac3f7006a177c2c881d907f60fe42d48803102236cc4cc47f18ed620444268bef2a7a17123f3c7232c650fde38e80350bbe16443f3942d115a0fdc3f8835d129a3544b19892687ef00d42ef859111fe16ac1fb47f1a90e1f9e4b7871f0bbd1f5636a86d300411d261e18748843b0eec05f81fa83df07bc0b1847d001e087403686e28f9f16dc0ae8212806b177c01a88d68e97375c407459783ee0deca6f4035806a165c3a543f787f60fe447f81db07ed1d2e456853913051cfe38f83a30b1e33bc6e545978b2e00d2396c625082d165e2cb89ab0a66260a2cbcca112de07dc1cd81590b1e14941fd83f90e3e165c0ed85ab078a1d2c40181750f665b540e7459783ee0dec2cb94df11fd165e4da852d130505360fb94b906fa0dec05d80b50299157604b81cd29ee00ec00e450782ae4df4a4b831b0316020c0e643f187e2538c0aa81491149134e24b85c488fb16dc25985a303ba08349038c2b02ba0e2c98d43f5877650ba1f8c18929be538c075838506f603748f796a706350dc66e985c283e31c8c9254035806a235c4da899907e226ec0f888810942163c1fa83fb07f20dc405084770fba1f6c3f7881308fa25bc1da85071356135426981350d6e1af44a6835d06520e141f3447d8e3e171a1b8c1f111020fc44dd8371026a07cc8d783bb12de249c38f882286e30fc44dd81f1110212842c783f507f60fe41b884750fba1f7c3f7885509aa26ac283896f0e3e59b21b8c3f11376163c1fa83fb0cd219bc49383bb0902489c2d18935135613543f587f523fe1ef420f88ff119e25bc38f8d9483e30fc44dd858f07ea0fec1fc837112de07c447f81db0b56201440387df0fde11f492191af0b4604d426a89aa88fb0fc44dd858f07ea0fe405080bf08fa19bc49341f187e226ec1fa83fb0b6e0f3c61c8325041e55b406789ab031a0c6c24981f1235e165c3f3437187e226ec2c7871f06e223fc39689ab0faa253439d88ad069e0fc42ae89ba8e7706242a5815719191cb6011893507460fc44dd871f2b6a5a7c4a68927068e18eea4082d92cf9157638f85a91115141e65088ad0a0e23fc2db83248a0f0fc44dd858f07f60fe40ed85ab07ef15a43c0928687d712ec0c6814f26850dc62d5858f112507c61fb83f90b52122a01ac8d70c760fac39681f1006a177c2d3837110de21d438f849307ea0fe42df92831026141c43243718b4e1cb41fa83f906e2256425088b90b7e4a0c409890f0a0f1f6c1dd94a708ed0dc62d383fb07ee1c7c373837110221fdc28383370a1100d601a85de86b7125423b403583e246bc650872d0aba2204396835b0936169c1fd83f9006a1f3c4784035a68e15ac1fb83f9006a0f3c3fe920686b7169c8d780a107ea0fec1fb83f9094211dc3ec87dd0fb61fdc40187ef102624940ed84d30b7e05d435b86bd0e3a00d41ad88e28abb169c05083f507f60fdc1fc88791312128423b87d90fee200c28481db02ea1cfa0f8c72d07ea0fec1fc813502aa05640ab87f11102157405081f10e76169c3fc8989094211dc3ec87db1006204c0ed85bf112223d23fcc73b0b4e0f54451473b87e2268c4c984950e751fc61f889bb02b2055c3f88155026a1cb41fa83fb07f2169c3fc895f0e3e4d8c20c8ce88ff3169c1fa83fb09aa1fb440988b90faa16fc250886a8fe30fc44c989591312230449f455d82ae056409a83f1110215744c98989127e169c44b886d0e3a076c9b088f08abb0ed40ab8159026a1cb41f883f507f615744d1894709aa225c35e87ef0e3a214c659965d124619a4447455da48615ac39683fb07f2169c250855d11fe1f3e0ed8dde8abb0f3c10781bb27610fae31d83eb194249640fb94b906fa0dec05d80b5029a1574396c3f10b1e16644c9455d81420fc41fa83fb07f222ec4c988fb1246076c2d7866f10061f6423e414d829a22942abc22304150fae31d87cf07d616242ab855d0b1e484439643eb8ff205240aa813507ea0fec1fc89ab09aa1fac3f887f50fee1f7c3cf83eb0142))) (q (ReplayFast.packedGroup 6 0x16f61ce85bc81e30e740784185831606121ffc0b911e9012602483ff07fa16ac5378bb909421cfe2c688bb0b890ffe02483fd12820eec0fb80490b562e2cb728bb9177e12844ab43fd8b1e405204bc5ab11421712024c3fd012e01241dd8a4b163212842c683ff163612cc2d188190a8612048f78afd014204d41aa873f0d6e13ac202874b0c950ffe29a8dd30b8d0ff604b8b09009324e40f7804907fe55ac5d08b9b14ce14d41fe43ff831a0f042c788bf07460ffc29a8b7b12b22f5a4b0c34f0e2922fe52e85a909360b84b99404983de0eec45f818d018207cc0248004917f163c1e08961117e04924b0ca5d14fa0b84b3f493983de16ec5378bbf1772128449c8b8b10be2ec42538cd092bf02249c6895d80c208324adc3872ada22ba0c6c5b707a2481c107818d043d256617084a11bc1025e1dd81f71282025c2c78b091636254457e495798e617124a9c6bd1625025ea6f88ed077e025c2c783a305d233524a8c3470d7a32da4a7c2ed129b08e419d4185830a00724a5c1850292073a4a0d56b1281251e4578398928b16a4249846c9283055c9be9497017200740c5893f8a9632320f7c3bb0b46150c24081ef23dd24f605c809f0ade120249cc34b183124d638f8a16812f235449294e30a96537c1c383bb126a1b94a91967b0292007404b8221055924d6492854b29c606242db89352a46074cb3d8149003a025c240856d26ce146a46ac54b124a538c0c4957d11aa4b54036856d003a025c240493780da007249ac34529c6526c39d854b0b2e163c5b58bb9177e2e2c17686bd198208e42d4846128a6213489f8d5d0986200a498c3a72a391d162d58745083d05be00a800902dd24ae29a8bde924f49dc36e412f825e0b2a486c2e71ae123de97882ce88f3163429984070b82375c23c45e78742179a47ac0c1003923a62c8858d158514f69648f9e852720740bec39d0a7900de0be803728560a4c51482e9178505f6486817c91730e8cb0a9504867b1f6c6c4417d97c628a419e817d0b1e1c7c45c433d82fa28a45e08b050b1e225c48c417d852628a4474833d02fa23d41738b5891eb2f0459e8ab5112e53620bec8f517c6225c566817d074633ac409881d0f7a0f041ef9615174905f61db817c91eb2f0455a858f112e192c409876d2b0a2ed2474c293145223a41738bc1112e519c5da48e9806e23a45ac88ed87a209ec1dd89250072226c10f82232b0e481a01cc183029200e2474c29314520cf619e8bc291af0e9c0f548cd808207523aac27b0766490415386231ab64dbc27847399bf24ab2149c293006e50ac01b82930e722f0c2a98a2911d21c745ec8599119a2b3405594fd0ed647fc46b88ed0ea9235e2da83d1240e1784067848f11ad23362a98c5111da2c7c47a80a1015a47dc5ac4739852600dc39c8a290e42154c2f0848f16fe23dc5ec473997860a4c01b8acd100e168439c8a2916fe2f6458f85991c0223d44668b5891ff101c23b429397c623fc51483c1052524961dd968e85271c7c1d1829307c1248e1b08c4e90130ed4404491d876620261b092a88e6b1cd4404491b8b1e246632587778eee575248ac58f0b8a4914a4049138eda47f2487d55f0ef12436a168036921708fc2fb85eb0d96567a484d4af12031f34a6e48ff806e23eea168bc291ef02ac06a88d691c7033c6c04037806e2a02447c0ab11ad00de01b888f14522d641738bd916b202b46c487e30eb6238a474c72120cd1d566d18b1e806f00dc4478a2902ee23a447688f717b22c7c2cc8755159a02ac47a4755963e2f644768a290776034c2d88461092a368c3bc877d0ef61f6c3ab87410ece122c47a8bd1014201ec3aa92272eaa0f64334813508ea10dc0db48f7911e23a451488ed163e544c3d98cac91e3034c47848f597a2034c2d888f1892a1812476c3c5163d23a601b888f145205dc19a8bd9159a53f405587710eae0ba4471c8e317a10cd62d083348eab01eca9a403782ee1d544474035806a00da003c035000d202601a88088e6b00d439a4843806a210a3aac75514522f645bf8e0116b11d563aa8a2917b253f405587710eae2dfc17095988eab28a41d1875511d223b45b98b1505c223c2476c75507462dfc51482e111d223b4478d2fd23fe1ecc69c48ed85c22c3c1a7807b07b637dc6c6475597b228a45bf8acd05c216d439085a1077623b49f591ef0eaa2f445ef81350ece0d3c83948eda3ee0284acc48e9878a0f0c576488f9502223c5e18bd902ee2b344768a292b0a02ac3b588e923fe575447848f38d4619546f948f1ab0a1dc43ef88f11b122b72478cbf115f256143b887df01561c9c2ce83b3134a09ec1a282ed2c9e0894ac782a891db2f64514958501561dac8ff88e9163e2dfc1e48d6a91d31c9c2da83cf122e58c49f580c902da23a4778453b8a763c7a474c13d027e2e72473c5950d7a5972472c2db04ea22120f3c0ab093e14dc0f348e380f6598a46ec3c902f2236609f975291af47cc5f7488f82ee28a44478bc307ee03b458f80d3032a23460bc8f48919b028424048cb8c5249ec905488f82ee0c9c5e142778b3a335a0bbcbe3150205dc38f827714511ce61e18b7e82ef05dc5e1462f8cde02b442a88570fbe1fcc5b7847a8bd309ec1dd83d103be34946e3954102ca0b446fd80e501c651ec2b88300867b0b845bf4279917e) (q (ReplayFast.packedGroup 6 0x193c00d81ef2b0256d42f489410b1e126c38e85bb177e2ee4537897b0b5214d42e088110fca123433c82428d3f25f44944243894e054a0f7c1ef0936163c3278bbf17161af42d4869314de23b4a7188d512f62dac1218239069250cc36f904c8d27050429a89270b8119fe22d844f1d59193e38f801a8bff14e44db41918ece568200dc01b0321173e259854326bd14ee55c96fd17dd0c8e0b2801e80935754584401b80360124371427f81ae2682116cbbf15723194537422b8a66283a0c8c01b142d03e606980d515c9007e13d937f26e61a746fc88f68037006c07c801f2b0234940b28f4702a71a8c35086550385006e53f8049064629fc116973f003e163c00d835f02a6088434987070d6e372c42b87f32e0e17120a9c01f06be03e4692958102ca09ec024858f26fe4dcc6fc82cf00aa4bc436a869f0e0e123c35b867f0b89006e11680f9003e09ec53f804900360884349827f24e61b2425983b718ee5b24278935f054e054c4c98df90321006e692958102ca09ec1db937f05524dcc6fc822b059e031402a92eb00361b54686422d8092007c07c8d252b02059413d8a7f076e16dc1e8818d240e48cc115954d26e60a9c34b86930386011c3278a332dda124c50c40f994fe03e42a5822d011e273c50e807f1cc108b607c8a7f0a861bf437c822d25a2555428792eb14662872191c5430a9609fe4e789d9144e5c1c2e7422d8a96023a0c7c6c70cae1c2a07cc18f14fe007c07c90af06be16ec6e89703134642241168221217a129c7b6422d86be54e461b40f9803e063c1af8a7f009216ec6e89703094e03e436c86e1044251a4993955527b2022c16a8df90a76286207cc01f031e0d7cac0953901f255f4981818b045a195c32a868d131e09fc010422daaaa4a54115808a81f303e49c9926b00ce074a07cc0f92aa9063e00f818f064625741e985ff264e1b24687808f045a1f5413f8c7f06222a9a116c22d18fd17fe36487052a72023c2ff495d864642bc53f96a286470c8c37086e5264e023caaa4323803e25742599581011e54e458786570caa1bec346802118fa09fc191856f131d257653f85bb2d46129cb83909a831f007c53f8a9b031e42bcb5195390d92023c55385ffad9231fa0c7ca9b003e1b8437295392aaa16dc2ff818f12b917fe1db80872aba5a2401e85fe953716dc00f8a7f15f242bcb5184b315361b2428c926b0e012be62db8af909664ba428c924d011e4e4c587d2732d92412257cd6a3011e54e472b904704a6095c83786fb214d2a9e385834d2ec9263e3498655131d2a6e259851900e24ba253fc58f0c9620743de8c12943f16a423084930915274e06b96b0938f0f244d047498b220a4c325401f809216ec00f858f0e92283c50189d3092e16a42e288130eda5844a768a13138e15143b696111426512409a9203074e234c38b86b709e2129c93790308e93007cb83874892db1ed40784749803e28342c7874892d313c447ad26f05551d262d483fd8526171200fc049003e0ff4371cceb10261db458743fd87fa2a4c67588130eda53f458c401f8936012400f84b30a861b8c0248969003e12cc02485430e921b8e0c487c725aa1b8c36a93d924ca004c00485bb094e031407a47498966150c2db874907a2481c47a85190b76129c85286e512d91d260248748803f126c00f49b98caa1a3c6f949b58a1e0aaa00fc5bb094e012457c8049003e152c53f86fd12db25b4836401f80922a6ca718c29009221040c48a1f0a66171c80d881d0f7a007c4da824313712a6e0b68a9b1f4a2a9c1f247c7831216dc3e34b8f8bee17ac36a8b6f8d961c0258ecbb91716363c55c4a7f82da429453f8fb092b3204c40e87bd11711d263a489591406283c4e38a1113a614e424e8f7492b3163c1e089cf13b240b450647498e9225644b4cbb114de2e2c55c85391ee91d261e0874912d225b458e83a307bd2c763da87bb0eda1fcc2e3853914f2299c6c78a3a961f2ee4ac28ab895f32efc5c5963d1571007e1a2801e95772c6c57e896314952a9e299853914f92a6e0b68fa7213629fe25183e4946728cc539ca73087232ea539d08f08a6394a519d07920fe111c728474997622dc45e48749157d287e5eb8acb177e1d245bd49d1a14e42342238e568c0732fc02086028cb319644eb89cd027a28224ddc2dd254926e689b8333234126d680d851f23ba0ce4975913683f70eec00e83ff03f526c61dd83ff115e07ee0aa81fa9357035c1b449a18b565aba179c2f32941198e331809d08cd185e1a38714809301244d58a171446287450683a3093a185c6368989139e14e41aa91310b8d185e5068a270c2e14cc4d0973f08d926be1ff82ac93570124ada8a171446289c50e8533093a171c40e87bd128232b44e749a3943e14cc50c49a191da25045008a0d05ba59fa23fccad08fe36ca4cfc493139526764f59757139d26662d487149313262467d49938ada4e0a4c7c6670041262e24996b09313513ca704617939e289c5068141139e289c30b8a0c9307150c371497d85d20b7c5b5497b81aa2daa4bcc70106421c22378d4c911f2379c8d345ff854e0e3437885fe92df22bc04f496d869e0d1c5334969894612845e44967897214724b1c1410c2d256625196e2927315bc04f48f5a5d64ecc91948bf89721ad2450c01b09764f4a3a5c0b90309) (ReplayFast.packedGroup 6 0x1a7c28c4d1ba50a2a4a68ccae119322a4a688c0cf2b61343e74089d9016227e2686ca5d250a292a684c5a907f1341ebab8af0981f039c607445f8946117a04fc8af013d2a9e2498aa684870e9c1214d058b4251e2681c5271a3533d6024803687af01841eb4c3d878a30f2441c1b9110533be1d78edc99d339cc6cf44038782100a4dec59f137933562c885c099a70f0c1e28af0815f0e7c38a401b815e006c24b8bc899a3163c49e4ccf89365c1a65fc59107421c52014c34f005132ee24984971751274e09e9752815f124c00dc0af0e3e2dac057871f003522d62d485c08037006c53794cb1612163c2328d7e8e7f0cec1608730881732645a040af8036102c057858f14ba2bc42d588b4815f102c00d94cb16ca295c39f8ae4814f2fbc62080af014e19ac33687348817163c2058cbb13a5102e205858d1771102e65f801b29961a242e244098816102439a4cbf80362c224e9c01b14de274c2c68a7893a7274c5254cbb9ba647c2207c3c3081d32e65458cd715e509fe1e5827e996b2ddc4118b2699472454a40866f0ac24f3a646cb41157230445dc401b80361c7c00d8c8d16ee29e42d4858f18761712207c2d90cde103a646c01b191a297423fc58d0b5211fa61dc81d0f7a30ea649c3b7122532361e1858d0b520e8c63fc2dd24fd31f61a2891298770b748f5422d87860b64ae540298742353a00dcbb9003616a4014822d126a2dac1f5ce01168108b661d891513e100a600d822d0b1e29bc0ae8b8b16d62d0413a83c705da0d2c1f58bbf0a8600a4232909a87d70ea429a81410d7a521200dc22d14de006c05f969f16d605742c78b8b0b6e2efc29a83ea845b08b45dc8ab918ea2d02116ca6f177211941168543157216a42c785c110261f6c3b68d9317161b245f79583014204d4278840528b219a447a422d8b1e16a42e088130eda08b223ec13f170d00a62db84b308fa345406e8115005118ee1d1863a88fb168c2db847d017630aa232c53917610fae1f58bbf0b464c14615816302a222921f5c3a905da0d2c1e386bd028231dc186827304ea1e645a088530776504438d415d8b6e0fac23280bb016a22940ae820c98ef1af41a582ed02825212232c5b707d6314c3fd815d114a1192629c3b902c207ca627c58d0ea61d5c3ed881708f615842e04c47964602b45b24c45ae522daa49cc5a9122911969038387127230aa142c465050930ee5b58c37968252945dc4c198dca1bf428f493d87461c52024c01b009224f4a1b4049803650b40244c0f9402035c4f540499832150c0248c0f011e2fe4616c9cf0a722872610c8131227480c4894c19983224f4a0f801a9833006c9ff801b127a58c41e780492e7e5a8c4e789eb144e365c50646afa9361aba600cc01140130560b68fb0981f150ca9c4c0984c64392600d28513d52fe682d9047049e395a5e5d09d208a094482c4913a876244a357d5890d5d251e3588946973b1d943b387ed102a51d42e04b8fa4de31dc1544b1d84d2096c88540fd9efe03f47494b0f847e5134321869c95f357349584aa78b52509254dc3c9136d29fe29289b694d749dcb8e49a3a08e311482d498f871a04cc4574867a7460aaa432ca792eae2c623e7c50f24ad1abea9d87ce88bf14e422f408989661acc35780888d67010401e84ec8d5f018c03394348d3f4c7c28d44c189822972024c01b127a50dc024893d003637ac024854b0a8624f4432801b0b7602441ae898f0d3e513425386a28d3f023c2dd86b3094e023c35186a50c8e5b6434f86f100f205b41f28b7105be38aa0c6c6af21ba445c125917e8093006c49e80490121039e06980d515e1012600d836106ba24f41d985bb011e039c32b86550dd206341f6804901da0e1cb0d886701fd06361d981df0b6e0f3c0c6895d92ba1472073c361011e0d744c78b8f0966129c36a86a30c8e5db428f85b701ce03fa4c7c4a711ed260eb0f82ac92f7429c823825120b516062c0818c92bb4e4c28c4941834a38a249ec723003506b613d83b3287e49020ccc1991c52393c0d68e568c9f160432744d18d8a1342494cdf92ab9249e03c95ce91ef1a8c029868490cb006c391941f119e50dc076808f0b761b8e25380fe8983171c40891ff179e130457546ab8d56311a36cce1504a2382a359ca7500fa55d452e469faab65aa2311c2ad0c460a9a327c57f0d660e6204fc01d07fe027a29dc27d1279130657189631479063625c86b329fe0082024c00925b63d0200dc049126a006a02fc5910a6637c2024c64f031a012434f853a8093193c0c68bb900be532c2c684a12b6a1304024405f831a193c5c5805f163a1a7ea8d8b08897f11842c6880f245e11d202fc64f031a2ee41d4869f18da26242d184bf0776193c53781f923de028409a8b09299601243bc877b05da0f244328eb702f20d2c3cb87db0f4a29ac19d830900be203a34fc64f299601242c684a1098347fc40897250b8107be91a965c831b1b640f7858f0c9e2ee425096fd157214ec2d4846103b21dac3b8876d10061d5c3ef8813101e1704202852509822efc684937114de06344bd869e8db307bc00d864f1716163c5dc84a1163a5bf455c83a90b5211843b587710ede1db43ba81d90ad21f943ef87991026203c6c285c10e2213045df824314de06244c18421143e033ca87897a84870bb409e965a83df)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x589c3b549e583e2333c2c68179079230b44db446583e2163457389e508ca47c24f2cae703e201244098905a4062b42232c4a113c907c623281f08e271ec43ce44c5a3fe2f3a25fc4610b56076c90187db0b1a2d043378cb30f56516435b84a9080a131469f8bbe83e307c4684436b84f624120f8cdd306d607c465c436b83e22b9c545801b2996204c901858d29022b541dd80bf244e19a438c871306d60ea457995b51606124c40987db102216342308dc1097d35c60b1815101b7036c06f801c9ad7101ca2c4d19a9022d02545ca8b08cb07c423288c18e3e2c22232c71f0b5623042c6849308ca1702545ca8b15ce3424409876d1a312a2e00d81f10b1a2b9c68488131ba62a2a65cd4cb07f12a2e3b68a8b2a0e32e26adc3a3118d253e3b68ab919ae582c1db8b8a8817102c55c41f180360f340f8894e9a23124c4db49ed8b5627b2569c76d19ae326456947f1875e16343f84b9d8766582c5ce494f803634442c6894f152605e41e485ff157d253e6ad894f18ea2b824a7cbf11ab62bf4a76876f0f321dc43ef87230b1a0ecc13d89a5129e0d141b682432c9e11842498711044a594c23d4d5d99ae326459a4d5b8b562fc42c688bb0926170429c817907925d4c09e8b929ab305e41e489d29a23006c6888ae715253446608888d15ce2b825cec81307f12b9e2d588bb07f122361d9960b0e87204c68445f1823e048401d80ca8af714cc23644758a722afa133cca91539006e23a8b7708ea099c52e858d0e3a006c2f88aa326c2492c57883bf0af517c62f88c75164d17c62c6871d2c662bc41e4857b82f217fc5b8448d9932127487d4483815a0b9469187430be111d62c784750092006c2418a79199e123458c857b15ce2b1a2bdc4750906288c024882516a1123651185ab1119120e23a8049003612346678483149629544e785b71a2215ea241c01b04ce1c7423a848d199e35641928e010092006c4ec8ae713d50c9602489f915c22a742db8325122e120c5aa8b3502821af45ce86dc9ab3006c1338475091a1c746ac882504ea07644f583cf078e0bf44a48a0c9ab311d40248ccf03ca343c5f7876d102616a439fd70919a9123623a8049091a295447789ce891b11d40248ccf0b5635646ad83cb250e05e43bc877d0ef626dc3a087a50a6a1234ada8a2711de120a246c179079616ac0ed80490e7e27e4068848c8e7f0f2c0ed88ef2d262832246c9f9166a0ea41a582ed0e7e12326adca9d11de27626acc1e51a1e35e45f74d4da3fe343223ac47504ce006c38e8a791a922d4463b8ac71a9a2c641e789491aa22e6a6a6c3cb1a9931de5a883b527fe31dc5cd4d4d8b564a1c0bc87792ea61db409e805d07622e6a6a4c3b32c662c642d592870ef21db402e8ac713a3492c1c393ff13a10176a768c652b062e6c5eb813500b91d1664c80b12b750bf61d6866f193202c43b587712ae61e9c3c482fc88eb006c133871d08ea1d14525963326c2328e52a8c7514751d1623a801b04ce1c7465193ff078e34ec1d68d4704ea31d43a24d47876a4d8457e8c778c3e30e616b96728e8b2a4c55f8aad079e16dc24e853918ee55b461c8acb2936150c3a24d3b95c20f3c9b097091692252454e849d166a16a46ff4ca3878e4ffc4a74b5d98ca560ca108b1a929f1c74b1983b315fa253c5ae8a92929f0ea4176834b03b253b4b27876b0ee21dbc11287a70fbe1e641398243054e1c446e444758036099c38e81fd03b60f2c4a7847514aa328c9ff8a6699470bb4b2f87791a1911d600d93ff0766299c17683a908e92d76925838713a111d61e585ab03b607f468684610926035c3bc877d23fe1f6c3988741102209cc24585c114ea10dc23a9413101d253e1e585ab03b6253c94381790ef217fc9ff96931725253e1e58b5d27fe253a5aec1790bfe2d224a7c3cb129e0e1c4e881790bfe2d7455f494f87660f2c2d5924b07d20d1494381790ef61e945ae894f15592d762d592870ef21db41e581790bfe53b45c94ae9892643ea550c4931bfd29662d58d4693db14d46cb45ff893a17fa317c62f0d4927461da80bf120a59448d748f78942267a3a2c539213634d408b93350d1e2742133c74504ce006c4f68a590b1e1c8c47b8ae9079e4d844a48aa11aa22d724f6c74500361c8c16b906691ef5d5c29c8b6c8e8b163c00d82670e4629e45a8963310ca14e45e442678926099a317c2c911ed13062c68ca284cf099c024858d0e8a27b4260862f164d2b9e1da83cf0b6e56c419295cd257235224f6c93913d91d16133801b1a761c8c0248ae726c216343a2946715c12b9e2dd80c915cd3526664820f257a07ca69dc049127227e2573cd0f094e3cf2571d48113f12a160568a8495a352045704abb8b521abe3f483f889835204593426780361abc2c6910115761c8c2608267147b28f429c8ae689831c8c568936109812b46133876d150e28f464c8ae315a2349e1d8835d12252aee2c685ab0b8a20448ff928714b91306857854327fe1302357c01b0b1a1abc391827f1576099e61c90a50122045ca4d82669577292c29c8b108d5f006c69d93ff0e461abc9b090af0a862aea357c7231a4e0f3c61c90a5215e024435781170dfe1002693cd27149534ee34485c69a6f19d46df4d35a0b6411c15e90aa95c72a1c7ba8ae29a4f2a4c7ba8afc9a3f29d42038a7c8d3f) (ReplayFast.packedGroup 6 0x5da262d741098a171a2ffc34b13011316297858d098a1b3c2ff88c08d9f14bc5f8868915262a8457e46898a5e16342ffc17b09262a6a262c52f0b1a13144608b6b02f60f2c68844c58a5e163444f83b31022204c8ff876d250e2a4c26288c906ba0e145ae45c78b1a2c7c1e481790bfe2f421fcc5a71a550dc62078adc86cf169c29785c686cb0d945f2427f878e1b3a0c8c49304fd04962d5868907f102be06b8c8080ef01dc057801b024902be05780770b1a006c0c8837114522d641a7839f06ce0f041ef87b30f7647fc3f98c2f163e1cac2d283f88e8714bc38a44b1873e0e7459a41918b1a1d0c1e08191006e169c258419183220dc62d3852f06e120beab58cab03e61d562b583fb829e22941fd4191817e366c1dd8bdf11ee0d3c29a956b03e632b409a814f0f6e06443fd474387820d3c2c687430b4e14bc49e474394522e94b4f8c3117bd12fe2d4880486cf103c5bf40af80ee006c057812581e6128401b8dd3180d02be03b858d003604941b38acd153a169c297834f078202ba1b3c3a106ce1d0c66c436787821d545ac41258b1a04942d3852f0b86204440e91ff0f421ef4b9d84bf105e27645498aa304f60f44070834f078205fc1658d4f046e0d9a417c3a10b8f0f044b044bf8b4e14bc61d85c2824b163409283b7159a0f041d0834f1a9e56743da80a124061c6425f8669244e2dfa25fc34f0742353c3da876d23da04d43dd87f30f721e0c901858d196e20bc38c86b70b8e19a40d59409044a0b74a924125869e12fc2d3852f0782170c40e87bd024a1c541d08aac897f0f0425f4823876e09ec79d8910898b2a4c66b8afc897f2e948168acc896314bc1d1896080ef163400d8077096200dc29794e5142e128425f85c0896301dc00d858d096200dc2d3852f0b8612fe40a8767097d12c62c6801b096200dc29784c48d9f0d444a644c5919e267225fc17f098912c625880c91a1e1c8c78544b18b1a12c467a852f0942169c2e088150ece1c8c048834500f234b2258c58d003628a44ec8cd910261db466b8a0d0a5e33244ce43fb841a099e4b9811a826f0384aeb8d6080ef01dc2c6801b026e53945e1852f0b86204c9018d1929ca14bc2e188150ece0eec05f81f3026a05fc1a881b2826f006c3919361032a3f7c0bf872326c21634463872326c214e49a64077803601dc1338ab90036228c09b426784ce539425f83fb167a11ae3578c9887f73364409876d0815099e1e6872304ce0d060708d6127f20dfcaeb4267911a5d045f8858d1a12204c45d8ad2814f371c0b24077803601dc0538ab90e4658cc09bcacd0a5e099a053c58d07f62b3203bc01b117207642c688230b4e33642978811102620543d0876d24061d9c66b890d16d625ac2058b8b02fe0ebc5f795830e320edc09b846b1226200c1a28239096206d41a080770d9e029a486c723122e58cc6ae482397861f9c41148f79256231a45cc58d1172336429788131a0e1db490181f119ae2b445848d2715f922e6ba088b9163d231ebab8b1e91734a1c8ff87f0904730445ac43fb95462a4c0f8c3cb1ac9006e0f8801b14f10c963d983fb2b95006e00d871f0649006e19283c103e20c941a7801b07460f7c3dd87f319d6288a00dc01b03e20c9401183a310462c642d588c690470f1458c4325864a07c45dc44c580f20d440da432583e21314192849714e11316262892100351316192801b1046006c0f88ac70b1e2fc45cd8cd70ed647fc5e78b18864b07c453c83250e3a006c1e681f124962fc45cd858f158e131458c8023009235445a844c5a9da13143b5432580360f34391924b003607c453c858f17e20c94011804914462b1ca6c8b50864b2c645638b9b0b565354a7641f1803607c419288238b6e1cac6674517989e348a23fc5170a2a1c02192c32508fe119423f8823064a07c438e93610092328a23fc32508fe208c49a804915aa0cf42c685a90b82130629c84838e3e2ec219ec33d102511fe41181f1064a006c23f871d26c22fc463a89d909062ab223fc1f1064a1c7400d9361104601242c689f9153a343cb9b8bf10ee21dbc59a87df0f3236143888242864b0c9441188f71272208c0248a55064b11fc249882303e20c9446784c1119e01245a044c1942e02b42604325904601242c68c8d064a44049019480864b006c0f8882317e21c8c02481fd0b1a0c944fc8e4b1ab9208e0f885b70e56006a3aac34f18f51d0ea99881c897f16344a7874285eb16a4100c29307f107c60f88a4b040207c417a84658e3e29ba17ac01b0e3a0f349258a3b2c9229540588c990ee21f7c52a866f19ed0a861ae83b3079a5bdc0029241035a1d54150800d0d820bd2100c1f1040211940248a6f139e208c52a4465840207c400d8a6f092616ac2c685c5122a204c40e8a5524061ef4b3696f10cd20d146808a3b117231a4533420183e2006c1e68723249616ac51d8c11173a29520f8c20108ca230400d820103e201245f88ae113d612842418afc840307c454589e508ca2b9c05680491aea08041e2890c840302b425085ab0b1a12fc06987530ef2204c1008109034e17026bac58d1972533469fc7710fbe362265cc71f15712b9e0248ad58e3e2d02545c1f108ca1c7400d89e50092181c38e83cd129203241f6809106fe0d146878ef905ca2cd45459736890719bc2414a8b85da)) (q (ReplayFast.packedGroup 6 0x1b3c517451994aa29744e78a3b075619bc28c4745864e292a2ffc7272495146613a82db0e890bf613a82fc89df29545338a3b292629f2086ca83021a17fc5378a7909de273c1d1851914960cd451d94fd0eda1ed4309c3c105d2184a28cc9cf092a11841d1859903b60f142d880d32a2254743bc877d14761eac3a083bb0952122c2108a750c0a108c0508037244e16cc2a382210a3113be2cc8721094a2194a2193e9149628ec23081db078a16c444f83b711220594ac086c305e22a040c08d4b2ea61de409a87ab065212a42558f7714fa1bac2cf84ee9123292c0a98a752b0212444488a809147592cb78489f869a292c0ed944314761664252872114ce0d8c176923b14fa15342ec8a81032a5a140c08d4b20161de427c87aa9123145c0ca81810846405a2ffc5ff14f1219632b86750d4921761e182dd0c2517fe2ff8a6e8ec31af461f45ff95061d8452e85ff0e42273c1708a4b14ea035403e8d8d0ea21d4c3f2876d002e561401b8a3b0a8e31422ffc3c50bfe270c1d182e9136654422ffc9cf05c212542d885ff1a891d865418721094a297416e834d0472414ca2d903f0dfe5134351475b8f0227f2309c34d07b50436541861314f229bc52a87610eb60432344c68914751d6e17389ce821b1d844e780ad092a36243ec87e323fe1d6ca88810d11c6292a3b0ca790ec2295228bc517085920beb6c92750d491d8633784a50e4217842a68a751a3e124483d96d9213d1cd61dc8d29029e0c6c0fc46138c2629e452e8a551c02273a367ce01137d184e53c8a8314ba295436784a50e421f2c537866f0c2628ea367ca550cde1664a2d8d0d0a9a29d468f84610ef212443b041ada56e57acb4581ac8d1334fc64c464782ba20ba212c599084905461e1834705da21740a845ff80fa29d2157c50f055d171e8d991d908a23b2a2b2d265065e5b1228bcc1f08dd1426b878c251c0513165188a69028a297a237c64725d60b3a213d19b1e5a11bc8d24127824e02b40558a2c824f26fc05889c0800f049c003442585b20f0c6a9441186960c061808cd687f716a437343f98b1e59b21bac375155205045604375827a04fc5ca4367884a109c39a405d8b1e01dc1b3871f1772006c5ec871d00ba0dd4467852f163205ec1e48ccf136d0dd66a4892118ee2dda1b3c07700360d9c03b8bb900ba1c8c9b0801b00ee2f64297886480bb163c02e871f00ba01dc00d836787460d9c5ec405d8b1e0fe402e807706ea2ee438e891686eb0dd403b8ac70a5e171c5cd43f980ba01dc1fc8cc917710fe61ba83f910261db403b8ac719ae2e6a0f8c2810039017603b8b1907f607c438e801b2e8201dc5dc83b1250e1de43b6805d158d0fee03b8b1906ea01dc563817b0a5e17fc5cd41f186ea01dc2c783f9158e204c3b68cd717362c640f88bb917e22dda1bac01b00ee2f6219ec355073a0f6a0a8c39f0786261a03bc0770e3e0542180c13d132909fe0bf803684cf124c6bf417785ae56da0a8c0770b1a006c0bb84c50a2e1a24a728ad5112e14bc133801b00ee05dc26285170d12054444b852f15aa0ee4a72858d0b7620645df84ab0cde09fc070872b1ac215ac7f48461092634a40fc830112e602840378121273a33cc2aa8dec84ff131428b868916d6006c03b8177098a145c3448151112e05fc56a866f10322efc29794e5067a15ac1ba80a104fd0dd61dc8c5307f607ca13fc49308c205fc255858d19ee4e743ec83750f4209fa19ec49308c219bc1d68819177e12ac1dc858d03f202849ce83750ac9054600d8177098a145c34494e500ee054401b852f0b1a2b54133c33d126905460bb84c50a2e1a2403b801b15aa225c5c5866f02a2237c5df41518926539456a889705da05fc33783a50a5e10441bd837f08c2099c07082d102a219e40508cf70d9e1f62133d4e515aa225c176817f0cde0e942978b6b078e09d45d8842302a202842848cf682a34c140b18151114a099c3fd44118b4619bc44b94e5256a07e418d80a10aca2dac6b0806f08c233dc20887d90cf21b3e3f28dcf1761159633783c704ea2ec467b84230a131f643fb87a70aca1422344c89100ed145e0bb84c50a2e006c03b86cf112d145e9ff801b00ee145c0ca852f076a1c7449080910c3e1a240bd8fcd1fae3f2c37f825d1fb11a2638e8af11a8e2b8228bc19512422c7c5bf8b5902f20b5c7e644c582ee01dc00d8689098a539444f44c58036228c01b85a70a5e343c2628bf10a2d131629785a70b1a13144ec8a9d067b128419e85c08a2f22e45f789d9153a19bc2508516917316343b8876d0f12204c2e084a113f228041d6866f2969228e1e781fd00ee1c7400d891707da0dfc09b88a30b4e14bc69d88b9157e2a8c11c82d700fe36aa45cc58d15d22432451c71d0b1a34ec5668d5117491a260bb8688913f163456a8ab9112e32642978ae88d13006c44f868915c231d4549489f96b231d4566488d8d7a59820bbc01b00ee05dc446889729ca16340bf852f0926170440a876706a206d403f8bb0905f0eec05f882e911b1c74b1944c58a5e13142508a0d0b8f05fc2ff44c58a5e169c2c685c11bfe204c1d78d6f141905de00d80770e3a16ec26281770b8e1b3e34488c08b8f0eec03b871d27f201dc38e801b13a25d046678c0f0a5e16342e0881123fe1f949438c01002e2c420bbcbc313a2) (q (ReplayFast.packedGroup 6 0x49458449bb97721c7c5dc89bb16311a7e926869e950f32fc1a28a8695a309d416b94889357163c4d54aa996361ecc8ff85a919de346a550c06101192a6e6af85c89317035c4c5478d83161e3236bc5270dad1fc66d087f08a0f2d84178c2f1285a141a52bc5330946170236bc181136d141e17888eb0a0e2dac52b86d718860d7c5518913876e244c3da84028daf163c67a818114021b5c5bb4a87876e3084373450785e21ccc52b82f116d62a1c2838b7b16fe28f61e2858f1479141e2a5850716f616ac5518cef08052a1e52b8b6b0b1e40545004a5782e62bc251ec5272da511e624e84788e87152c2834059840a001e02c800703d10bc65b093ff05e21d0a475c71f16d50bc638f82f08e8729740b988eb0e862b945438a3d07820d3c2d48cbe8e871d0c475c5ab11d60f146ad48eb8b1e5d5c29c8b628e872b943a18cad15da1eec3f995b50b5223ac57549e58fd25372178ca5700ee2d920b9c2f102e633245b0417385e205cc5b542f193ca0bc45164a69815602a459649e5a85a0bc40b98b8a904b108c8e342f182e629a417895ab0ab6539441281d90b222f0c4f2871d1ba22ee45df849308c212ac29385bf1b86204a4f2c55b178620942c881d929ca27945df84ab0a4e2ee424984611b864cb2412c26b15710bc6664817314d22a6c4128049076e33d4550871d05e22efc2938a170b220b7c545807d17612a861db8a1706be1644610864a904b2a6c50b882516812a6e6648a9b15720d7c06089351772380456a4a9b95720d7c0608c37142d2a2e24d80d51a5e22d2538c05d14dd29a60b9805d199229ba531c52f149b149c53e4a2f8a5e09e62968a7482e709e40b98b6084f31c7c517817304f2293453185a9155a2e6c5d287fb09262cd4941852d1725298e1f88aac8ff70fd46558925029215bc3fd4a4d82e60b742d4859107865cc4518c497172528be0b98a2d80ba299a0b9c17304f228b4517826b15461c7c6e8835f16fe2ddc5bd8c112ebe2c9c6498812945f017452e4a2d8ab6006a4f2c733076e0bc22f3c39f05b256da0b9c71f02e609e42f383a304d6163c1e189e5158e16a42498c7e93cb0edc1af89c392261ed4b9c45e782e609e42f3805d0c8e28ea2f3c3c30036017453c8a810b4e0b741d085910bce327c238927e927312ec45241738e3e05ca2adc54b0fa505ce13c855b02e609ae9089497017602d413541738ab60e8c2c781730b522a745a881d91a1211843f8881310061db490191ed1b9613246e88b5482e7163c11687bb0fe605cc6848ac682e708b43dd87f30f6a1db416c83c31b3a56cc2d481731ba22f5a3e9c93902b61f4a459c497157d1f4e49c8189010a07322adc05d14aa01742128a7884f3156c13c8b610e3e1f4c1af80c119ea0edc1af8aa31226204c4558b708fa71c7c65a8a008ab7270c459858f07aa24d41d18cf50b4e0f0c16e855b0a5a2872178c35f0aa21b243e987050e160bc4b0449c39166270c67a40c182ae525c69480c1017215ac111820d2c06072a4e1c3c305c2126c42348b391661c7c1ea96f90786163c1d185a92e0e49fa499c591126522d624d88b48e87169c1e083a30e3e163c1a7874284f309e452e871f0b1e32b43dd87f30c96280213cc05d0e3e163c13c89ce85f714e46b642b783b605e443781ff05760adca4540cb8196046a14ec59d074a02c414e9481109a215c3d3877305f520f62ce883c93830f2ca0b49bf8b3a0c940eb94992b390d061e7872306811b6636c824f04d23c6a14ec66f01620a74a4049b3876a187a4ced48d278a1a724cac1812b8e35da125c24b1ce2442412b90d492c319fc4b04987801a00240cd424b930e092c1318e86930f450c1248ee08cff261c33f85c6930f112422a84571d6126068548e5b03563eaa0d3cfa71f26069c714496b9d965b742218eb892c35aec764494f8096106a4a6c00902d10abeb6c82ae927b1f6c2774939a9c64df4452426b844615b42b5820f041a0e1406e88a504d604ca497d27b20f9030eba180c2925711bc93240c38196030ca7d490da59a4da408d476384722e022acc7630ab2599247fc52b220923de3e394e291c70e141c682f110891ec63d895de91bf118428c48c981860732463c787186922ee13d892e912309ec44847fb817e22943fd8187013d22e60aa81f48bcf166c2f3489f8eea4fb2448c3d1026d20be041801c8f1b052c0ad801c8e8b0d1c5d3421b967e02c455b42198432086c3d346cf8e4e3162344d2bf1b1118be255904a8c0b168402845ff88c2166433782e7015a36249ce87e306ee1e3444245938cde52046b188548a3316b4a5844ef8b26118424888fe832f19540e18982824f16b423084911b9d0436541810d024e065c53c851909de0be451d89cf2b0a35343b544ef8e4e13bc1df96308a331c9c2529429241a1bfc351944d0a3117e61f295828a3329d42488bca89df4f0c05083270e8a273c6078599092a16c43028a74824f04340938a82876316d49fa4127824e0ec41fb8a79139e1a2452a43b1824e0fdc39384a528524fe490683b10a9a151c37f882f0a2e1a94a4684ef149a298c53882270bf1049e53c85ff0a3217fc09387448bff1c9c2529429241a1bfc317412783fa049c9e18c0f014217fc52a8a5d139e12542d883bf05b6391a093c1270d9e2fbc3b591ff250a57544e146cf945a) (ReplayFast.packedGroup 6 0x1c5c38c81430126183426480351b8620b423184610ce10a26022828915260bbc2c7828b07f60eac409881d0eda480c3de97490e320a4469e428b809a5254144804516110a26177858f009a076c2d585c31022204c8ff920305160eb438c949505122ae2145c2ef0b1e0134a4a835f075616ac2e188130eda480c38c8e8925965d24145881123fe076c1e48d4b053e1e9c5e183310a96453a144c3c52596334414485c885df0bbc0228b1b0a662c42177c2ef15960bbc2998abe85df16ac0ed858f062e100c1e2832523fe1724102832507560bdc026819d134e001c3b687750f6a2164ae582ef07bd100e5f88bbe862f16ac2998cef062e0f1417195ca862f2fc45d842ef98820a2614495a484f316ac3bb85c284c3405455c425f85ce0f04ae54253950a39b456c40978936025a119c1811879087e35b96fa83834bac326805481cb261c962838505de03920adc0692bb503964c3819b258a5ae40379300808b0134022814b06be35840c3818307a2038407281d502b607c2072c04d008a052c1af8d6107a203840de95d706fe03920a5cd61030e060c07083d1010a07c2072d5d711d2046a022c3d1009a0394a4b8157242215ac90392b925ba01141af970503aa1bcc96840e5809a087c0a580e507a2537c1af82330d8e07049db9077207a098412390b726f241420a5c14b02b606e444d41c1809a0f44a6f803706be087c07287330d6e1bb436393b7038241bc853826120650706296870681cb087c02683d129be09e42d4852503824b1c2c7820b0b86039440e87bd009a071c1af808b062e0cac20186ef0de63864301421f809a0f4413c835f0b52163c12981d503a6052c0ad8187043e07c2129c5250b8620743de84030fa21be483b8e6104a6097c32a865720a240f49d380548fa34b44aaa87d125d628ca201c8a308051c1e293887c84670cac01f823326ee2004383440393aa100c50748a398262ec243eca1b157a503c5a2440b88162ee2417d11b1d36095c8c54279a92a013210bc34d1145013610b805d009a09e400d8a80809b01742c7801b009a5d042e18a4b1b4a2a022f8c5f120b5208e38f8bbe8f270f044cc440f881e29da346d59701191936326851e8be3411c4bd8bf9048a4ee481944c393ca3352026c04d042f0bdc02c8bf101f9059e17b8bf100b103f602e846481c7092481f404d85ee016402680fd014e006c0ef83b704f61b241e8882301c6039410b8311054e059c63682b482cf4ac40b38413008e083c2ba8db0842f0394071821718da261210bc3b704f6574c3c983b704f60f440ef882301c6039410f896526a20004a9540fd809a163c17b805917e20f4434680e1103203f42618217091e0a0440c80e10be11a3600d803700ba163c417868c8c6316442c68a348a135c3c2848c2511fa21f2026c2f700b2013405385a9010e0174305c49314f1021e02e80868987574499782172e8625d2242c6e51aa9085e02e868c81fb017400d84c3146d021e52a805d122a29e2026c04d2bfa0bdc02c805d003620bc043863101fa09ecaa6889a810f085c02682f700b20f4404389cb2b2d013600d82f700b22fc401b805d07a2077c026882f01fa09ec1db8ce90622371c33481c3090a195430586fd1281208e13d898a81fb006c17b805917e200dc02e89ba809b017407e882f042e0bdc02c89c301ca038c1db85e92ba6001402688229387017417b8059105e006c5f880371377163c346ca550b4e171440e87bd1391085e00d82f700b22fc401b85a7138503f602e882f1e8e0bdc02c83d11376272c168868d01fa143c10b49cb80360bdc02c8bf1006e169c02e827b0b1e171440e87bd14aa2726537839f05c634f24e1c05d0d6e163c2e288132406372c53740fd8b76006c2aa808f00ba00dc52680fd2362272c4e68407139126ee769917d04ca46923fcc441239d12162dd84850a4e14bc1fc92450ff126ae76d8e430a0a3aea07ed6c101fa3e324cfc26504d241c24c6c6f30655262e1e895d7041525064a08b1d1dc925068c68c091d3d021e04396892a8524260d08940814f0f440ef827b1a4a0edc053819283e307c4ae848e9871a4eb2417c49b133d04be1c6812e881f103c51b475b8eb62702400c5ef1a651fe667589cc80b34ffc538871f00ee141c02e8a710ff220042d3805910320edc1d18d4b030228ec3bc8c7d18790166283807700ba29c43fc88011032163c4548a5500b228ea400ca4d13551fe602e817314e201dc2d385070ff214b452147f987860d3466844c390020174207cc1114a10dc656385ab144624245a841918a863d7a092c085105d01de9ff850702e6130c01b81250ff201dc2c6871f032101de03b835f06e22a4438f840f13162b721b8cc4306e101de03b8a468ff305cc28384c3024a00dc58a898d100206741af87f911d22b0c38f8059169a262e1db89c280b31c7c1d085ab078608b419287b519de47fc3b680590b911fe64008c43169a1c7c3fc4125960a2ed444b812488f300dc6219497167a028433784791759200602e8a768987141c0b984c30e3e130c4dd858d1316006c4008dd1120b0f0c5548a9307420b741f048018e860124b5b8801120a1ed2261c9bb0036152ca658ad31182076c57287431ba22ae45df955314b2118494286790ef21db46e18d350986560a572c049126a23bc56a4ad39376)))) (q (q (ReplayFast.packedGroup 6 0xdbc3c392030f7a0a541f183032e9511e6a338bb88807519c5cd43258402057ca5c80a103ae27e45118ae310aa19bc3ef832484030804201849b03ae124c4fa42ef93f212845a8420185de08042d381d708e3164400389f916a22cd4235c6530b89118ea6b85911e0a288a100d42d04010bbea1682ee880750b4201421f8b1e169c2968991043e16fa201c4030936080620185a729ae080455c42ef800e169c2c785c5103a1ef41774403a85a075c00389d9141a07c60f888ab14390fee6878a22853b2a74a338ac683e320743de80f1142d075e0af83df03ae07c40b9814d159a07645ac8bd9053a2dfa1f0c461220d075e0f8817303ae057c0a683e1285a07645a08bb9053a2daa1f0d42d1571075e2d3815f029a07c40b9834705da0f041d1858f07c2076407889bf2b3a075c3dd8b5108e25b0a1f0ca9d158e18ec55143df8a8a0f7a0f8c15f07a21cac6b080e1045a052c2ba856b030e060c2a8811b0186002c0f843df896623da1d5c933116616fa100c2e71bc9057e0af8201144e2d54a338bd685131574075420182be08041448c9d18522ee450b8b41294a2daa144c15f051200da192ccf714450a2629385a7199e11b40038b3519522e6a100c15f000e12c4100803729be30a41df817305125c9c1f08c6b0f690a261ea82888403057c100428994025be4b3f42018956149c2d38ccf08da333c0038a0d166a17fc5cd415f82be0c940af8201045a0fc41d58289285a2cf21d5c15f04020fc447d815f0a4e32a4a168bb882bf08040af8b55045a05cc5bd83470c762f5a0afc20107e2057c5ac822d051305cc293894516a1057e100822d02e60a240af858b045a0f040b9839d07e22dcc230849305da0d1c35e87590cde441c14681ee851308b40b9815f045a05cc2d4852708da251424b8b6c845b1cac6b080e10ad615dc0c38183063617ec45c801c81670b840594201851208b410094d916a908061168201144d0a26565822d840208b41d5800705121db44098d032c7a2e2c64e8ba4875708b4100800705121db43da80f106d3001c50694d916690a26b088a0d18b62cd2116c369051205cc2c582010b522ae464e822d0e790da6144833102e60e741ea858b040216a44ec8a9701650cc61e18aa2862f126c4ec42ef955a03c455c42898b1630a42d48201045a170c4099203000e3304556420184020a24177942d02e62efc0ec8b7b02a22d52177c20115950a261008007029603842d48acb0b222e84090811b091e02842e287e911ad080610082892c7a05ca145c08511490a26a168289159a2ae4a6f83bf040205cc2c582ef152a0b7414542ef840205cc2c58aa305b20a2e35e95b2851308040b9827998e6340a100c58b029603842d4820104f20c5c14481212c22123ca6a4279840230a42d480e102960bbc145827906621abcb084331800e11ac598428b97b209e62c58d0310261db4b89811a8403001c100828b1559080661485a901c2052c0038aad04f22ad41008ac2853b09d41e3829c864b50b45df4289993a0f3c0ef800702e62e5c598814b0e5635840708579030e060c08d88c3051232a218bc317028a086218bc5270b5205cc0a580e10242123c0038b3525062e6a177c00717722d04a498b8a851716a41e781df02961cac6b080e10af2061c0c181210236123c461846d0513149465842798b52383429381210236123c05085bf10261f6c56384ef157d05de1138176845b149c01b422b85ca276210cc527104d057e16c967e828710149af40af8e9a199a04bc05d1495004649e8812800f163c1018097000e0bdc026801100ee05cc17880af0e66149c0a140af8b4e02bc2e141438a5a2c32057c81d0f7a08b45844097800e0bdc008817315c1001e02680072a02086410182f7009a001c008807709ee0bc4057852d0286525c05080970b262f220a1c15f1b36089405081431761001e2c782f700220bc403b8219040601340ce8dd104f2149c1158acb074608ac116921f000d09e61e596d284330bdc008807705e2013439983cb09ee0a22101d42d009902be17b8011015e0bc20a1c22d183a179a072c90128950116426885723fe1dcc02240078b1e0f142d58325000e31c2022c203000f47fc0ed82050432001a008c04d0e66011402681430772055c008835f0b1e09e43a18ae12e820a2c2e1852501ca073a145c8132406520458c4279808a004413c828b05de163c32589ea85df0f041ea881d0f7a5ab4ae5428b808a00445704279808a0044026825fa85a2c22008c04d0286055c1dc8011292a525c90880b5017616241af8743012e0f1412f808312e2579212fc1d503961494b7740978b5608ac0268bb508f22eea008c143009a540404b8011006e097c1454097809a50b404b425f878a352c0c091ff053e1ecc293825f144d08ae1e4818113522efa008c011051616ac5118ccf122900460a1828b045601340ab80110f6647fc2e48175127d08ae0268143285a540404bc27904560f2404b422b8456284a04bc04d0286540404b4279809a50b413c8a1685130604144829e851701342c7942d05160e8c4fc8b512e4635a2145c91913e10a265aa852716b1050e022828915c20a2454e828916aa0bdc026819d0b1e0a240a180350a662d220a1c04d292a2d0201ac3c5075e16ac0ed85c306d20a7c409876d24062ff40f481eb000e) (q (ReplayFast.packedGroup 6 0x2fbc35b8669026a02844b44035824e00640af8331006a123c0f68913066200d40f28497108100d619885ab0b22171440e87bd25320d14409876d23da04d440891ff0b9205d42c9819d039e14941e285910d2600d2093c019024e0cc46e88201068e28c2100c3a12a0a0f7c3da41ed878a0cc41d085ab0b220d14b5594c32b39049e2a885ab066216442e28811102620748ff876d0f7a17248f6853f253100660af812711220804580849308c216a4198859103b22bfc0f68b030af61abc00c950315e507b60af81271122080458083310b2237445798d0910261db490194c12892207c93780bd826a1adc1a140b7814202f405b81190d8e07b2100c201024d11c61e0869284030cc40af88910b52164423885c5102615f4b0583b704022bf22bec33107bf1db48f681352406057c2a894c1103e49bc6bd428b8aa21bb20ebc54b11ee538c0eb84bb05150bc61e18692824f049c0af82f709a60bc41988dd11612079448241278dce2c240af84d306620f7c04281270a961c1a093ccbb074e132409343df80b6057c26984c9066207940eb83de89930f1c5b543df99760e9c093c5a90b22076409397470b7d0b0e5d4852d1769049e408881d0fca049c5dc41d78a9623dca6f94e30b6e0f7c264856d0afa12ec1bd838701ba075c012966e824f2dac5d88bc305da0f8c09382c30f5d1b9e19886ef0b521b9c57e46ef87820cc40af84d30d2616a419885910dde1712383c8f71272538a377c4971a122f22376c1210246036406e80bd04462322373c59108e2334c34985c488e3124c23846c7826a06140e646c5abae0732349c3a7102658dc40e44c983120732258cafd0962169c03b44b196122bf46698a8687c7208450f433182be0cc40a380bf1956048c08d8589091e033c4e383e288f32ecc5dd84611a390f8e0af8331028e02fc091848f24b2310c3fd83e3161a12c457a43e387c6057c198925918861fec3068af308f22c0a1f1c15f0662496405f81470246046c067848f1956162462187fb2d622c4457e85a90af62c6a1d5c39d05ba51b2198c69306620f8c5494331a85a2ae40af84d30752163c349833102be134c2d48aa3157e11e416e83531596213c1ef87bb159a1fcc29683aa80331274299927d080e006440995c509921d72357c49d24fa101c643469382be22442d4942d15722afc549858f092e171440e87bd069a5bc21cdc52d073511e62d484788cff0f244ca40c198860302338c58b14ad0abe31482ae8ccf0f141ed46538b623152326d727188918ee1e38ad08c63149433f460d8e462742301c5951119102e1e2840a8bf7017431845e78b5658b21fcc71f07f1165e2c7810c8a0f141c5af4593850e057a2b0c19d0099016617b805880ef0bdc03b42f185ee0bc202ec19d00b9157e1e3886e8a8b162c34944ef83c22282269c89102e512fe25094d52b0911ae6858a2287fb045c997430b89425352148c30b2d660a44787430ba1fe247c8c0429fa78e4da40ea415fa85a057a00bc0d3002d057e0af8b41097e057c5dc4293874a089c235415f89a60bd426983fd074616342a5815f078a16ac1858293000e0e7c595829f165d134e1fe800706162cb40af85ab05260e7c5a1854516950ff6185815f09a613bc2c685ab0abe2d1c24e83fc8abf0c2c0af84d309de0e8c2d5823289df001c5988b2b0b1a0f1429696d289a7001c1d1815f0b560c2c59682331699057e185815f15c10a7e2998407125e0a7a185c4bf061500662c6849d080e14cc26988130b7e15842af801889a71f6c3f68dbc861713bc149839f09de001c0af82930616134c5eb85ab1792151666085330a8a215a269c00717350c2e185839f82b233ec982804713110c2e57b8b1309a6214c3cc86bd073e0b8c113835306160db43ac45458fe61b9a277c4ef02be5d042a2880517b115162a2815f05260f040ac9741000e15442c994810cde213468991ff068a2a6a14fc29f0e2a05d48814593873e08cc5cd45458526057c2a244ef82be5d0400384ef0b1e164c4028b9712a22f522c9c805147a2f5a277c15f000e13bc2c98d091629164e6818b1a8a8b056498280a110ea2c62277c8132406134ea408dcb12a62bda258c58b0b52255a23cc4970af511ae1a4964688c72efcb1e8b8a88170f2c5b544038a0e58445b343698a5a32a2192c4a108d50a4e149840b15762ee2177c22715590a4e177829306d2100c19289591a110c962c885ab064a2d0a201c5910b561ff42018bc886d3001c59a85910b56001c3fe8b9a85270a4c177c15f05de0da457085a908c6125c6088b0a88c71714231881288e3125c58544638eda326458c44038b2216ac19243e395462afc14ec58f05390a4e55f858f0b56001c556829309a50e6e24b882486d3057c0038a890b522a3424b858f07f90c964ac84d285df16442c68a8e853b0f2c06b8497134108ce1a38232840358f458d41d782e2078496140cd8a8a12cc1e887c70199057e0eb8201006e057c6678597053a16a42388a9c853b075c100803702be165c17794d905390c0e1b48aac85df08040eb815f13f228a42cb89d9199e16a423142958aa205642d192d309da1b1497d420182be080465085a703ae001c2c78295166a0bbc1fe8b40852b08040af832503ae52e40fb80a1073632842d380070b1e333c201847905ce171493f8813103a) (ReplayFast.packedGroup 6 0x9ec230849305520aac241837b0142235c3b587710eda47fc3f287df1026081440785c1019e10dc12a82d0816f03f444b81391972152c38e85a905da2ee42498349075202f456a81e91046163c17b81ed026a02dc3348221045a1adc0f7422d8bbe1c0434a9030816f12cc03b827b08c2124c2a58483016e4dbc1a184ed0c4e1b04afc93850ad605941bd8009246602040e041edac0e512205bc27b05520aac818837b022a046405b9253206639243b58679088a21a20f4c05f090502f61a482ed0162089c9f7882319321dc43b787df0f32203c1498309080a02f209cc07701fa225c0f4813906ce1d0c23241e981fa225c00d80fd112e01dc2a5839f1176208c56a8bb9090614cc20382f70e3a089c0f4899d278a24349d983de83d343bcb6c86290521075e1d2822c8327006c0f4407783d2006c38f81e901fa01dc1b38b6b03262ee414b83a91972075ca6588c103b21c7407e80770b1e2ee41b382ed16d61324249846101ae29640f692850cf21de43be877f0eda1f6c3a0848311ae122c1bc84370142111415c82c128b219a434e82ab0c3a4ea473a41d7a9be0e2c0eb429783d2152c1cf8cab124a208c2b6856b0832120c20385330d3e08e4896419381fa01dc1b38ad516d613245dc81931972076417e419395aa07a41f888c116d6035c1e581db01fa01dc1b381930f2218ea0f4c0fd112d059e1d482d7044e09d41e382ed06920a5c38887a881fb07a4a16816703d250b407e871d06d258cc02e858f14f228ec5338a4b074e0604b4e8d4b14fa1de43b681eb0142100ca16871d2c66292c1e489a50542124c53f436983d250b407e85a700ba29e451d8a5514ea14b41b442f18b2214bc17844039496299c1a48a5d05da035c1f1c2390cfd0f7e28793690a110e6e262833108f90da62c8848c8517499c9de806d041507a6145804d03d20d9e38f8b8a83d3169c07e8cb90516119429781e91bfd0a2e38f80fd19720a2c46085910b4e2ee41b38dd11046149c241849d1b510d9e16180fd19720a2c4608b8b068e208c2a885a706ce13dc24185172bcd0d9e0f68b6a868f149c17742c38a5a120a145c0fd19722ee414582f709a60b0a145cbb901fa32e45c583a9068e0a2c161cad519321db440982c28517154407e8cb90b22169c27b828b091e120c29684230b8242344098cc304cd0d1e4118527068d0a2e2a884f705164b1c1cd8482868f03f465c8823028a12ac5dc859103b2169c2308218866304f40a08ab285eb352c0c081db073a18f41a382ed0abd0bc60bf841085df12ac3b042c38b1e169c27b8cbb0b8214b41618aaf18ea2cda133d2c724ce01b408d4233a2d64c8488b422d8d7a19bc0f742198d7a4e220c9d69316d503f602e81930e3a11949b08a4b076a060427b81950c1a03f402c89b324960e2c04881dd0b7629d429682190aaa1bfc2d1968723de16e426e865f132e1a7210ccfff1fca091412d8ff31b4e390a0c9c71f032507a624b8482832750b4241819305ee206413588231182076c0f44193a85a120c29680fd032649642a881592972049c05a80bb096e0fbc00e8083039a523cb5e4193a85a120c296858f177213dc41184ab080e064c0a380bf0776046c0f980cf026a135443883e2832750b424188231716086446081db03262b5210cc52d0b1e2ee40a687fb10462b542558201880e1af445e41ed8b1a099a0e7c4610a321f646b54127852a52e207ec0fd024e1c7430384f708ca22ec56a85170906108c171905681fb073c09380fd0e3a181c460846503b6120c5c58819104607a65dc84610b1e125c2d384ab080e2e2ca4b80a10eb9073e38e860709ee049c23284830a2e22ec56a80fd1182076c0c9882303ee15440ac94b906f60dfc1cd80bb023226b43624193977211842c785a7095619bc3d688e682731c7430385611715049e38f852f01fa1c7430388c102f6163c1e48cbb136d03f638e8607045a03f2049c2ef1539021e2968a608063006400d805d1502024c04389210061024e0438019009a017401887230c1a26cc0494031806216ac02e801914f21fc451d409394ce297441c8a54810f006402e8a6f0032017401885ab00362a040268a67073a08ca018c019012e00642d48031024e021a018c7e70062006402e8a45009a28fc17a8a40806300c4049872b0ad632ac0e740938032017453c801900ba006c54080930926169c00c8086812700c4b4f81ec806300c402e8019149500d63498d088063006402e80350062013453340318062006400d805d081e169c3058086806300640c98679075217ec02e8a3b0c16006c02e85a90b8a20444098a79150222a43f2876d2406118455381eb03d21c6440f8489012600c409c866b0cda1ae41b340358032017401a801900ba08046848a788403297453782f1147507b600c805d00362a0400c805d006a07b400c805d14f2006402e85a90432124c10042198032298a100c46d2506293a0f6c01900ba0fd409a821914f9073e00c805d14f2006402e801b14aa2a041b48a7481bb03749a280630241049e02e80190c1500d602c8173147d0066a1681cf02be049c01a80190b560cc42c88cbb0b8a204cb0583b708c5073e01a80190b560cc42c88cbb0b8a204440991ff0eda049c9428402824f00642d583310b2200d465d85c51026480c3b6815f0aa20ebc40f87192b06))) (q (ReplayFast.packedGroup 6 0x57c67a8097032627ac54983af043e2c6c2a8822d16120d843918203162108b666982e1108e128c588421f8022057c67a81931a06149c13c881309622bf41b08c92812f064c04b821f032600440af8cf5045a2c6c6508b191612128466982e1108d08b6008815f19ea087c0c98d03103a1ef46ca825e843f064c4f5404980220122101c4a3043d064e0c98a01035b004448d41938b56064c20f91ff102200445fb419380220a7450e4157830208a2088c25513cd012692c815e8037004400d804902bd02de13d81ac80ef0044018405f802258cc0af401f8f9a09da008c20306e2017c1b38077022223040b983d103be24d438e8011076e33d413d8d250bd208b46e38cb902ca02ac05b801e8023080c2d4805f06ce01dc0268dd1104624d41b88ad5015a004424140b78cd202da088c11109360da2088c20300be0d9c0268dd1104608ec101805f06ce01dc1b4804d032600dc1e4837119ea2b54056854b0b1a0d7c2d584c30b8226dc65c881702ea055c3ab81d100ea044211dc5330905044617281108327064c116c203058508a60ed875a8407080c02f8c79145903961aa87bd0f3e51fc19e4011802219c205bc58d19ee375c45a40938b4e2a0202fc093016e208c02f84650a6a162c03b8935116a20543b38465028201dc49a8483069641ca02fc093016e208c072848300be120c299858b00ee24d445a88130fb608a446088ed15aa545c1b8422980ee24d424185330b161ddc45a405f80ee24d42518cb90b52017a05bc077285a07ec049942d0e3a02dc9b0822900ba29e42cb8a7d14960f2425086d6845301dc15c82fd13da27aa05bd42d00ee02dc0fdc01b006d02de2d381fb285a024c05b849b045a151456541fb812601dc4ec82fd05da05de1a4923a812701dc04985a302ee24d40fd8465090601ec29c8229006e12cc2a1823b0b6e022472b423b88ca120c29c8077126a01ec46080d31cae3d7c3599768845305dc0fd8465090614e403b893500f6169c211834b02fe03342ac81b483f705dc04980e500ee08a467a83bb052e02e4636827b02b215442d182f709060a545c7852d096a12dc278819703f64e14afc818d0476070a114c17715aa154403b893505ee0fbc453417781ca255404940cd8a5e29ac1ef40938e3e024c0668cb90b1e01dc49a840319e90336b2480e4812701dc04989351972163c56a94dd0eda204c0668465098222d2066c09301ca01dc0bb8037197224d456a94dd0ed647fc06695d5118105de0498cb900ee24d456a94dd0eda204c2c783a481270bdc03b8177006e08a415089d91476150c04983ef011e01e47358e650a720b9454c42a18542103c3b8876d0eae204c16085a909361cfa160c2a10152126ca73849b29a229d2150c2b90b520a841608dfe845301dc01b8c9d0b1e08a44ec8a930b560f2454e8ac7157e0a4605688f0845301dc01b8c9d05220bc4570822916a10bc6a6e876b0ee247fc3ef8d892baa2c62148ca2313f219bc1bc4177a85a0394178817714762afc29785a70b1e01dc18b85c1102e1f5c40887f70fca13dc38e842308be145c32882910cf212242b1872885230bdc34e8a9d012608aca4690da82ef16442078177052229d2178c07713b20bc44e742db9b122f22072c0e505b623aa201cbb91b1e1db440983a587be120a16dc0e506d225f4072807705b633d42c78369090614b403e8a8a85b7039447580e515aa1c7c13a836905b60e94072858f17721284056866f099256f21b8c71f17710396072805d18f229720bbc7e907bd039602e82f70e3a03940bb83b52c66187c1b88a55111633321b8c177124603920bbc0e50e3a58cc02e836918f229e451d8d8f280205da072c05d05ee01dc38e80e519ea507c20140e580ba0bdc38e80e506e229541b08ca1121650621b8c05d06d20dc453c88ef14950dc607283b505ee1c741b08ca10c3e242c66640e586d201dc20882db01ca00dc00d807706d2104416d80e5006e03241b0955306e2094c11c83491e2d0dc603b88ef06e110465708077083e1de43b6973706e103962c783a504ea039454982530c665332072c0e511de2b1a0bbc3a714aa02a40bb440f8b225334a768a5487bf14b445a437993f211ac4ec436986d2017415c42a18a720a821b4c07718f224d217ec077144d0b0624b82a0857301dc4e742a180ee287201cc1df077655b44928039128d0a5e2d1969085271dbc3b386dc8523126c116425581aa2baa116c52f0b4e37fa114c3c91261031615482ab0c5609f402380c4840b0e9c17b822526de5d6c0f641f5873a0d4c0f4c2e907b5064e1e481810b1e26da0c7c349045104e61ce835319f103f696693c703e902f689c912d08a639fa05bca3b14ea02dc53e407780ee02f4a16801a817b01dca1680fd00ba2a0205bc49700bd01de38f80b706ce013407e8897016e0d9cac0858f00ee1c742a5855b06be3744a6588c1031e208c1e48165090614cc24b85c1102247fc10280cf059e4bac41184830a662ee4b818407237e121c8d440b783262ee438e807701fa225c24985a90a9604e41d4858f197202f456a889104f623041e481e9104602dc112822d0ce619d411082550e021b0412c816502a6120c148837b000a2e3c08a811908de1f02148c669108a497c0678117040a29cc641877884ab195434380211be60e14957422d80ee) (q (ReplayFast.packedGroup 6 0x50b4026805706be525c06092110ad600c402c80390d6e36dc66d4059800e2f1202bc00700322e9a026c007003201349078019009a001c4f481810b5e0ee451081f7144a12ac114404d800e282c57d8b89078e06042d780d1040e47fc3d983a310b900d69a0820f00370dec6ec40198032201c0038b81003600c401a804d05c20f0c00383a917b62f845ad82ed02b20172026c01b006200d435e803985c2001c5ed95bf16b500d6003801b00620b8400c82f703ba06741dd9259124a00d438e8bdb17c203542cc8461092a1af402b856b0ade15c40268187030622bc04f83ff041207cc1cc81bb037a1ab401c870480af12ac2d683bb23de015c09a8e5d0f2a1e743f287a10fc2122c02f880c809b001c00c9259003600c45f086bd09562f6c24a84610b3203542d682f70e8a0eec1d4856d0ad615bc2b8820d2caa0164a4d804d0f2a2134b238e5d11ce089409a866903e6178c2ae80610dee1bfc1254059841a12ac2d682f700b203ac09a8e5d0f2a1e743f288030fc2122c65e805f89fe135a02cd25907fe4ed403081ca80af001c1dd848123de028409a8e5d0f2a1e6c3ce87e50eae1f84245810b00ae135a01ac00705c259fc5f0401b800e00644918bc48033006c02c85530e4234140768575024e232c01a8b1b1622039c00c8b18806b34142ba81270069017613a85990cde02b4ad788e5275e1adc3c585670f620d0a02cc00700362c82026c78f10060ddc163401b809a01640038b8105ea006a02cc7211a0a15d4093404d8036013402c8553115a03b45bd8b7101ce017202cc0070036013402c8b79095616bc0ed95110f02300c5ba4059803622b4026c031006b154c51380ed181e288c4658019143900c60038a2a8037006ca15801b0e42154c68285e101da15d42d281271196013402c8031177e123c35e803516462d9462383e08063232c02685a1077647bc09a803080b327ec5078a11142614a420380d71f09013607689e115fe2c0458180f9003100c607681db00b203e40188b6716c601345b24031977e00c45d4805d8a523d7a018c4ab03b600c43bc944a80b3283c5088a13009b14a42308599009312ac10c403587d62ee200dd42d000e2c1c00d8a148063165435e87ed2406370c26c846911cd006e0038b69079603440ed83a900362cfc13a84290ef235da00dc0070036001c5b484ab176e16bc0ab401ba4b22ef200cc4070a523e12008c37b041d001e00d8031009200d4008800704f6013400c83d103be0edc6e38d2502ca0b449b9858f0cd201642d38ccf0b8a204c90183f90062013402c85a70022006c01a80190b1e525455c8a17097e2ee2024c031009a004400c8035000e52541db80492c161de43da805d016627aa02ec031009a352c02c40498b1e00c40268011003200d4a4a801b13b20984549403180ee0124018801b00220c0a024c05f012e00c467a805d012601240434097806a00440af891d00bf01742c88011006228345c5864b10261db4a7e8b9a80bb006c0188aac809333d42978092806301dc02480310022017402f8a2f19ea5364b84405f80620124616405d803611d451d4049809201642d3801102be006c01a805d00be24740c9405f8b2201642d38011093611c42e2405d80b20124008815f006a247400881f0809300c402c852d00362afa018c0110062012404b805f019a024c02e81fa819b025c00d8011147627641a580cd19ea00dc54e85430e4608ac8c440cd8b1e006c0bf80cd157d017e024809700be07ec0088907184e11c4537405f80360ea451d8ab906aa163c02f4097812e16440088059184e204c3b6944924065854469881f0d6e0bfc2a882052065025e02c85a70022057c00d80350b1e170c40e87bd01e2247455c4093806a00440b98cf480bb00442d38907139e536c52a4049812e012404b801100b206b402e8462809301242d48092835b025c01a801102be01640b9c3b31126309a04bc01b00222b2c4b1827900b228ea049ccf500b2006c00885910b86204c3b694ed2892584432c94db149d017e008879280bb0e7400d8e0d0022169c1e0861680930044483834714f9006e02e805f012e292c101805f14f21634008804901e6006c04984a10b8a20743de804d01e2299a02fc097006a00440af88ed1632025c02c85a7006a00440af88ed0092163425085c5103a1ef402f80b398262c2204bc1ad0091017e008891d02bd01260088031139e00d4008815f00b223b44f5858f0302333c39b403580ba00d40248a5d00b300440af801919e9012601a8049285a2972024c04900220164018803502e62dac55187491401012601a805f0092297202fc03500b205cc008827916f500d602e805902e60ea42c780b3002200c400d821f006e169c02f8193012e01640b980b3002200c400d80370b4e087c02f81930786288c01a89d880bf0164391805e832700440188193142d087e10f80110062006c51d8a79139e024c192421f8b2216345634193802200c455c96fd1772164418588d6816701640c980490b1e05cc0088031003629e44e78093094202cc101c8cf14dd064e2c7805902e60044018801b006e169c13c8a7d17ae289c25080b312462efa059c011078616f204bc5a907860044059405980ee01640c98af080b3064c04b820300b22a4c00889eb14962bf4a76876d10260bec58842038022) (ReplayFast.packedGroup 6 0x16cc9f34367889e48fc3df4347a14e13fc847433f826a0332193c32703590c962d7817b11b1001e0038ac8862f001c3b1410d800e043210dc00704350c2e0038a488607001cb0042ff800e5a5a17ec0072bc50bee00395a885eb001c52942f1800e2c9216ac00715dd0b1e0038a5a8587001c5ee42c1800e29ea15cc00717790abe0038b788543001c5f0429d800e2d5a14bc00717810a560038be28523001c58b4289800e2bea13ec007160d09e60038a6c84cf001c5db4261800e2cca12fc007173109560038a648477001c5cf4233800e2e8a116c007171108ae0038a828453001c51c421f800e2b7a10cc007169d08260038b3e840f001c5a94203800e2ada100c007159d07ee0038aaa83ef001c5ba41f1800e2df20f7c00716d1073e0038bda8397001c5c041bd801200542e98480837737e462441ad8b42484402b41938b6a486c68a8002831f1c34387802082e70e8c16e83590ccd057e1d093232b3505661bd936c82af001c5678ba71d9e2f8209bc38704fa155a081d31720d503362d08d288187016405ec0bd000e51945ed40bd800e1664a3280bd2c02042c5678be317c20bb40ec80cc817b001ca328bdb000e51942a88103017a0f042cd81d92c02042c0618b810ec62f8c2d6846105ba04dc3d987d907561c74003846117c61d8c5e98423092208cc0ab81592642099c73a80a108a211da0acce8f22261144a038b0e82af4b1c6d39112826f0bb43d08803031e140c19d40c387a20384395814b112204dc08d85750ad60a0406140bd800e2c8408580070bce166c0ec855108c22f8c5e9833f084602f46a58b810ef2145c3d584f92119042e0038ba68207001ca328ace81d70464b1240d185c659ca066c4610a321e5445840bd8b5e4a1423084230922035c931409f800e28ac02bc017006e152c02b8007013e014400b8037167e2e245db80bd073e2ef205ec66f28aa239a00dc017006e538c00d94de813f005c01b854b00ae014400b8037013e537c1bd94e30a9637642b687c6813f01440039697013e017c62e87b323fe017204fc0070e89025e2d88d728127258431880930b8e11348dd409388b25c6202ec00700b9021e745914d02063c72039c007167e089c5c4405dabaa2c82028d42d0093005c01b854b00ae005c01b804904f624941dd854b00a21b540188221244e0aa405c805d094e121202ec007002e00dc0c281d3094e10c430e96012a52001c16a8bae80a3005c01b83bb0a96014402e814903760714018899303f20ffc04f86e280bb24941dd91ef03e61d2c4c94051802e00dc024892504f60eec0fb854b1296014405c848103e6264c0dc8031244e188c6e686970d2a1aaa028c54b030a0074abe81d3085610c2024c007077607dc00b80370a9601243668051100e538c0c49655019e01741a2805907462e045d38be1116e1af41768795061a04d4144405d802e00dc02480510442537c1c394e32caa0eec2a5967b135d014600b80370a96014402bc5b31111014600b803700920f4c11086d5124a0eec2a580ed0a76061402886e50dd201cc02e805723de07cc0e6856b0a36332c24240738776077400a86b129fe1a14253869a80a3001c00b8037030a03b40e98da72c0200c4aca80870125012600b803711aa03b400b8037124a152c29d8185132601440038017006e2354492853b030a55f42a58993299e0eec8f7804900e6019c0e9834503ee106425380312b2a02f437a8097010f001c04340bd800e02b43188763017903060038b8907520bb40f740ad800e2f4a04fc18b00da55f204bc00716d22e245838bbd0472034435e8f788127001c5b48b0701a23dca043d2a7164254448ff83a31acd01761dd81dd02aa05240248583128d015e1dd856d097626c4327404982aa052404f40199aae008200bc007002e52b49078007002e52b4515401780320174a4f805d0aa601242d08017012610343908d050bc215d42d2848f024e021c57e83c517362cd40568056810f281c4f789df140a021c504409380ba012400c833523ee496405087211a0a16941e08a0d00ae2bf200bc05d0092168400c8a03170a024c594840d15e6005c5c14093970a154c27b83bb04f649645c382af1706145c049405797422e6c5c9859511e1012602e8019293e01742a985a1081a1c8468285e10aea169424781271196012402b8097018203340758b1a819b12ac29480cd0a5241f4203889516a103065e684ab0181025e50e8a27095614a44fc8097144503ae1e28bcd17ae2d542cc8290819b2b8404b8b1881832d242ff8bc880af012402e87211a0a15d42a985e1024e123c2d0840d00ad02ce5d580d308f1005e3448016812f165410040878cde16640ed81ce80af2ee450b8b4116122efc3378599015a18ba024c05d0e4234142ba8553024e232c2d285a1081a0eec8f78135010e012402b8b1916362c44203852905d2457a024ca23144e27ac0248a1c8127101c29484232351021e5dc8b0917622efc024c59908c2076c294804880ef16d4440405d800e2e9c00c880900b9017e0038b5a80bb001c02c803100ba2d6c1738bdb044e362469895c280bb001c0188059003223b4590805785d218f201cc0071641006601c94ad00322d84a1680390b4252b400c8b8b081a00e400c94ad141a22b457e4039800e006401c850713fe0136003920e8073))))) (q (q (q (ReplayFast.packedGroup 6 0xebc0a18bcd02fe0d3c47f41438b3a0764056859f0a9a16b45e49585015611843b5877110061f7c254814306b509b650e859d14ea0e4c5c983c1192a2d2450e83d5076e00a43da87b919265304b058783068a08945b896e104d904fe1d783a114ea2f442588b49027e0c94588973b1bfa18dc3bc834519262e4a192c0ad0b6a1294390886510f642945e48417105104fe5e883a114ea16740ec80ad0e3a12941928b110b6a43b409f8bc9179a560c46f876a896302b4258871d094a0c9458893e916e221ac5e443258b3a02b41e285af02f60c94ba89753179a2e4c09a859f0a9a0d6462b44b198222f221d0cbd109620e845d880ad074651942068017143a167c5e48abf179a2f940ec84ab0eea16b44fe43a189622ec45e880ad28ca005c50e8abf16220e841e2951d179112c6a1580ac827f16d425287210f9621ec55f813f1799128e62e8b4883d30f141d183d52886012401b810d181647fc3d98a1d069e07a21acc56d2eb10d5e5348c4c847710b42fb85f5045102a67408ac101522d2a114d2670026005425e41a383460432035c5cd121201aa0fdc5770bb905161ac83570459001e003822904aa05141604007800e08ec0fd44a1809a042a024d443295a012224ec5ad1805126e2308652892f106c7888418892707942fc4411a87e05621fcc031040208aca16805907f202ac0e74373874e43e215ad6112462239a14dc1952bc10a662a481cc8437086c1334273891a191c14c810d04e60d3c02c429987460eb41044273839e12340ae82950772016413981f318a61d540fc42738c8e017c33780a1016a02ec1b987a30f0e480c14c829b21a232cc112827303961adc15a83d11ac201bc43b4373814204340bf83c10c8e017c33788c705364344139837303960cec1e8841087bb16641e083dd0cde017a246c04d0061122e06980d505a9122613e822d04065a7415c428184d622440a580e11316046c1c6837f050257c2241c15905951206432816502a511f615982dd047a4a2223cc21f119e2a7223bc19d03ca04f429e4095812a098223ac3c903b61e9c1399626881f0c6c08d40db9c9a036c7ce440383b202ac44f89fc86b711841ad43f9806208041d18613243e2fba1f9c3f308060fe42078eba8357507c0d54471a4be49921f2cfd3033e3e8a0d5c3cd07da0dfc0d583e5094a02442f086ff02464ccc35243e580821a320d5c09108e20f344a4943724964fa4252945b297a08bc37f854d032a145c3518683021a0f941de95471bd206ac24881a6835706ac225843f20190f960ca83e5269a3e4a238c3cd1292492c0b6854d285111b60b684dd27c90a0e0c78282845f08bc966803f02450fee00b873b006d010e143804307f50b2632e82c90d090e6e235883e86630e6c1988aa488d71824025920488d302c44fb44658b4220cc6ee44639056177222fd195233a10ec752442b80b20f0c0e544298caa195c0c7439387820e4a11dc13f04750d9e2668366883f02ac133435386a60952208c23710ed095e12b9133049243da12bc26304ae432a207c403087e3b52201c3f307f2115421e8ebc87f3116422b87f887e725acb6e845b088a47221f7c56d26e90fae1a6834914bd0f9e27e84ff204d0f861bd9514877b0ef437888f90f910f7e7ed83df1cb50aa640d82a887bf067c7d543cb9fb2067c7d4432d8a1e0cb431092f28357407480c84352021069e0bf81791629068e0d381a3033e06ac7eb41a39cae068c71b4171a4d64e4c00a800903a607341af8170877b1bc41de844d086a3af21deceb1088246aa1d5c8a52681049604180850232045c4b78124874b1b2490243938b3a40b21c4c3892eba3a4a1c4c6a708a211148ad42ef9d2a0bbc8b5845b22d90bbe222844722fd0a4e395856b195505561de85b50b4217cc0aa88a51855094eb6c89b483cf53cc12c409583ce017c54e809504a614942a3854d15ba0bbc56d4253812a2b5c3908a9d027a0bdc0ce945b13b603241298ef11e0605b429893e315b9025639082f7033a0a4c2a6859f27d64f8ca2d8575006e05ec04a84f311b64b24268409581922a747eb8ef30a6202543a34293953a04f417b819d02da0a4c5a2817906963e4c0ca94bd07110a4e864961083cf017c0f3852528b616d443c81e705ee06740b68a9d027a0324149853716a90e264fb807b27bd0a4e5a183f313e5079e0ce8a9d07120e4c02f85470a9a0e941d583cb07be0f840f3829313ed0f8614989f487bf0a4c4f941e783ce27e21e5cca51d8e151c25280d908264b84b6f43ab83b22cf459d859d0c062ce446f87ea874b153409e83551f3e1bdc7d686bd16a90e4e1c482f7033a05b42a6805e852704f4149958287132a7409e82f7033a3e9c0b6805f0b6a21e21c0c03d28a24c4206fc725122d036eafe960c80d7173471b81a91f25010e68780a9158d009e1d581e103be01ac06d80df0e9e009c021810d2b720aa66448bf3033e32ba035c381079a0f9c052866907560e4c1c083cb2dee0aa41eb838900d62fc41d243cb86ba48dc004806b00c208bc2c243ab86c20eaa1d2c585074a00241c443ab87024aa21d2c5852c36240c60b8bfb04a22ffa1cfc34b05da1af4a0541d78b2a075a1cec0bd06c50de630d86210d490dde11c81ee86e312eca50898f06fa0aa2075c1190976021404194a1131e0df407582ac86d3) (ReplayFast.packedGroup 6 0xc9621f8028864710f4014431b887600a2187c43900510c3621b802885f310d401442ef88b600a210bc459005107b622a802883d30e9c0f64193842e07a2021cd0f008505ee92f817a82c7058c0c941bd877606f2173c3c52ea504be09784c484a709ac1fd41558c52094a0a4c14902a902f61ea80bc813f0f5404f413985ba04e216dc0f3064d06b607981ac80af03cc02b42cb8c364a6a022c59d00890ade1e382b6831f063c4bb4015802a253214dc029071249d41774293889200a2143c49100510a0617182dd05e109e629b802884db1b4c4b342438cc213fc27e9002842f0f9c80f850523cd07d67fd86610a0245ca0f4d019239e14048eb41078b66118a03dc07b0051041624c8028810f021c08381048087010c5a841ab85ca0ba459c419983aa066408641a3839a068a0c3c00d002a023208fcaa1023d038607080288127024c01441838c424a6a0bdd32126320b2a0afc4230051056e09e83c902f216c4ba9414b87a2497c2388517065e562a097c19d0661041e08381011e4d038622f94c71d4211048c9407f80fe00a2065c14506a609e2053c3f3005101c61bc841c80470d04011814b02be0a02011c14b014e008c0708d611fd2104c06583d101c23584011814b025e057c90385790ad6077c1dc8d2910321cd41cc89730f9e01c40ad81210d1e05de5198028819705ec065414b82964fa40bb822a8297008c6b093e901c2052c0c18187081e030a0bbd3e900b2008c6b0819d08264fa40af80e107a20d3c0bb810b08ee080414981cf00be1c74143866f1e6e192433b88010c3105de9f4834f074606740bb829300be073c17183dc82ef0804115859d00b20f04816810a82bf4fa40af83d101c2481c2b580231ac20d8c0bb8d2910321cd44b9807102b60484347802910be1554284417b9ac2018c0a5808c82ef03840af84131fd2029c9bd80ca82bf03841e894df0296358408d8183030e0c6c061835f050103961de802881bf142401440ad880e00a204ec09d126d00a60148bb102be037c056942d02f62afc39280e5092615340bb9585171905de0af80ad28522812072c0e501be05ec13b8abe82bf500c05640df81be0396a168a7481bf037c27b80e481bf057c05681ab03d22e4406f817683d307a405685470e4a057c3b8875702f62afc57a85e1091e221c17c8a0516560d5ca7341e9815a037c58841ab82be1dac8ff81fd02ee06acaea8a1c835702b42a3888682ef50b45c8835d269a0a6a0b4c95d0e11057e0af80ad0e4e1dac8ff8169178e0ec42a694291616575450c416985da05ec0bb8abe82bf05ec55f82ed015a1c9c17b876f0f3250b4086813d0696090c91d86b702be1c4460a805b285a0bdc0bd859f01ca16cc902846b073605a42f684ee82bf2f34a16810d015a1c9c3b887df0ed647fc1d8854d28524bf40bd8abf13c60356055962a81475904b26404f9eaa11947e6402982be00a405683d501ca2dc450e854707860b843908bc90b3206ac2478e0101aa11845a4888f157e0eec0248c5114ea03b458881db2a2216c432991ff0f0215a46a28e470cfa19ec3d9804f0142028c19e8b931b362f244bf80ad179a117425784ad08123df20d5c0ad01ca151c960415f815a057c07285b3094a21ea0afc1ab005202b40728b71179a16cc2a383c3094a51942ed8a75157e0d3c0af41ab80520b745b84029805205ec55f8bc919321dc43ef81ab05b628720d5c02902f62afc64c87710fbe304438e866f016255cc3ba81ab0b3a02b407285b303b612948768bcd0b621184a6289fc82f705ec07241ab815a03940d58605157d06ae05680e516220f44a6f8a7500524fa450e834f1a821db43da87710f120b9c14384a306de22145e4402980522c441d181ab2a2247fc3d98612835700a450e8b49162206ac0569443157e03940f48841172621fc4b641e9815a510c55f83b7042d06ae05680e50b661c742a384a509020d642fb86d32cd61f0c28e4029815a4fa450e81ab16920f4407294df14ea07a455f8bc929fa1db43da802883d32afc1e880ad27d21c7407294df14ea16745e494fd01561dc43b787df0f32361433487110366090c5c941b39a4a560419141ab815a0cd45a4417b8c0a02b20a1c3631c9d0506ae694f8827f151c5b740e5827e2afc072814110322e4a0a0c0ad027e2afc072854d0282460c5884141874229d40a08bb106aa0e8453a8bd12e7647fc3d983c5015a04fc55f80e50a9a516c50e81e9094505061d08a7517a205ec2d780ad027e2afc1d485a1268e04d41e4834b05da352cae087790ef61e5c3d2830904920cea072c3a114ea2f445e6852b02862ec41d181ab1726050435e860306aa1fd43b4879f01ca06dc12d830e83572f441d08a75027e2afc5e6814317620ee41d185950a5602b42d0817f069e06ac58893bf23de028409a81b30eca1d9c3ed87ed0f6e52cc6a787110e3a1f2c2528bc91b0a28720d5c34f02fe02b42d7833f18dd050e5e883a114ea04fc55f852b015a16844679347162204d42d78eb728062e4a09fc3a114ea2f44056813f1762050c5c9835d01be2c440bd829a828702b4392859d04ee1dac3b791ff0fde180c5e683b1162235f45b881ab19c2287209fc3af074229d45e8813f143a09b40a18b93027a0d5413b87710ede1db43ef87990f6a2f24055962b0e220c341b681f48287)) (q (ReplayFast.packedGroup 6 0x3e410d409b840603cc04d926f01e60aac0a0928a800b00141bd9252840700b447a81e781e6026e10196ac80db01b41b080f50136079c0b5c16b01f60baa0f3c1e7013603d49bc826685d755140b5833502023bb20f3c09b00da0d841ea82db035a01dc0f380f701f20b3c66282cd99e609ec24141e781ea086a0b5d54507e603dc710830d1c3d026e036836107aa0b6c03b92eb013603e40b584b3258e5d34424416b87aa0b6c07a836100da026c07996a100ee03e4975859f09da13ac9d182ab0d2e0da4963816a81374bac2cf82eb0a2e11bc16785b30966079c304406d87aa167c1b082eb00ee03cc1fd92eb276601b4076926701d249a42d984b30136161c1c582cc87f70d841ea82db035a03d403b80f3244a0ba403e96fd07e7383c708830d1c25080e17281ab00fa080c54e436187aa0b6c0d6807701e61ce41ea82db035a03cc1b0803b1bf2022a1f7c3ef1f0a3e241878f8e87df0fbc7c1835b1f150fbe18683311f0d0f7606080ad05d22d921b0c3dd07aa0b6c0d680f500ee03cc6fc80f9125603ec1b043e782be00da1b0c0f301920d8472b83e39ca60c3472840f985d203e21eec3d505b606b407a80f31c2e37e41ee83e300520cd41778f8324d63e1a1f1cf8506da0c6c7c7926b1f110f769cf92fb0bd649941ee8f8f06763e221eec33505de3e2a1b0c27b171e37e41bd95d085b750ac1ea40f5a85a03d200bc017006d0ac6b1883b3070e260a145d09d06da41ea126cf5b06763d820a0d68b21cd03d62a9855101e601dc246805701ea152c01b40f581e61234174848880ef0a2c2a980f5051601dc079824d02823292126c2e901ea020c03b828b1b4e03cc158803705b60b7c54f8b6501560d840dd92c702be3c941268f1886c34b0414540c181e60ba406042b1851603d40c48721048903d6158828b05b601dc07985530e421034642856d01ea23dc01b833f053e2be42f242b180ee0a2c2a98721190a074c158920d01e600dca4782e901820b8619f89a28563152491c429f9cae0404781409d8b3e12cca1a809d0b0d0a2ea16828b05c20162145c077039505ee133804b119901dea1683d507a2537c03b880b05b603cc01b85530e4210342f0856d02f60a2c64280c90562195432b8695137201541c6837f0e9a0d8437486db2bda0a7c14782e90be20cfc59d436180561ad436182e90be213ec1b042b184ce105c40094b682f71c842a985e107a2537c03b827b02f60ac40aa89b904cd0ac62da854f106e321415882670d2e49bcb6643d5a85a0f161748058878738dc2828e5286c30b940d58b3b16522a742558402842b057c75d40f585d20d845df40e3842a4bac07a83c301c640aa1e1c6fb0dea55c2149c3c306a60a4c74643c39d2200a48ae40f5842a1a5432086e90df60f0c7488e9d05263a341e293330c8203d21e1c64106a600a48bd915d26660f5407ac0f507ba0cbc1e143dd8bb25b6207ac60101ea047451443d589ee1404b9a8ffc878b13dc28097351c75085610a8695078908561ea8335078a40ac10a8e970c221ba437a8e9d1d3613f431c86a90d1e3a6432d884287ab0f1434a916f0df645d437a871122e10f161e28e91066a45a21e2c32306a63a3a1e1c0f5023a00c21dec54b10950ec69638c1f02410e9e148802303ed0e8611c807f1c710b1616283a1057e0aec7fb43a19e960af47a742c59fd640041628f4c87330d044d5439385da0f8a17ac09505e90e262d08017284e00da1b8c3af0e36213442b91ff0ee6319497e8b1a86cb09e403f8dda81cb029c27180e4868f02c4337847a8393056492941c5870e58940ac4083804a06fc0e481c528b6020a1a1c993284d099e133908f214e0c3483f40838e42091496380371fc61b7c37489bd01061d7c13342f38082125a133c26706620d6c83c4267a11a0c3c83e4245a84e15b44c993d90f89086e7af8f5b061a3d62101c0ab01a6125408487510ea647fc3b683651b4507ee2d9851b183215b42ee41c1859e5a820c6c0410832167cb2141338ade07ea092d16122da0c348bf40eba2be0cc48ad40c196ce0b7c50940bd838a07240df8025017a16d410783d102824d0205ec5b5041e0e149a08085022e22941f78132813f0e1c1bd841081070d1c7ec402586c203ac04f8031010606fc060814700b20d7c05e8085115e00940928c192afa1ba436a86d3031a17b4311837b0382271434e886507fa1a120e0c1c30555063611a87d50ce60aaa092c0c1013e00c40418025039206fc0a3805906be02f40e08085262e4f6421894cf0bd6049411a818d1bd20aac0f68293251644bc8b0824521e103ae0e4809f0062020c0df80c1028e01641af80bd038202140e280eb04064c5c2b285eb046a4a52101c1c5013e00c4060814700b20d7c05e81bf01d6020c042957d0daa080cb11848484070bcc0e183708183027c018835f26d20e240398345038a082411682ed0726080c2ce808504ce086c3379493050e030415c90310d6e04641a1928b1e250e4e133828703ae40c415c811926090e261af936901a3042c068805e86df089c085409f86c203cc02c819d06be027c1fc402988a200a21b6c45300510d6e227802880fb01f40144359893e00a21abc44d00510d56225802886a7115c01443418a6200a219fc52900510cee2238028866b11140144331888600a2193c4410051) (q (ReplayFast.packedGroup 6 0xc06c91f70b4209cc07e83dd0252058c7048e49051a27e20b1c07f021904a606c91f7000600d41398e4d24164efc1bd812902c64154014831b20b610bc82b43dd81b2000c139810d119e003c91640d9919e000c018800f094e041482c4003821a233c011800307ea051403982810181000e2da85a1277e482c615837b01b2000c01e946087af0f5c08c82112682220c8f743c58b420e2c1c1800323dd0dbe1e283dc806b16842da80348573452c745833b22a1058e93884df02c509ce1398063054a557490542738b6a4d04107806106f655a2116c8cf04e508261b7805e80e7233c104802303de0b5c039826b04e501ce10481ef05ae08b4039902b278a03f49ea93692782168c41786bd057101461fa825300a10fd665587fb0b12043432380230ff602fc1fa969f119e05bc11e8363028a04d420782b9045a0ddc35e83a9073e44a43348866881f11f40e5440d8c0a28a20aac15504010c3619a8331061a393482e934b20a910263479337210242c41879090880f459c8ba830d23110ff68b1916f061a46021fdd18522e20c348b243e387c600a419a907887e741bc727802920d10fbe8a4914b061a453a1eec3dd236903ae075916a87d71c742ea887287bb472c18d8ecc878b0f1417c83271d650f168d683571d7d0e9682d90590646415a1cdc0ad050e41ea1ccc94f09ce084e2f58213002649921b4d0a91cb60bbc01483352162420444c909086c339441aa8e5886b338cc1928e2c86330d6418c835706aa3aa21acd1951d4a0db48d143199d42085c8cc431186ae41fa175d01d06ae404216fc2df1dad0ba637f898c85bf0c9c8e842499fce39141248ff485b747841ab8ede857b0d541b68ecc85270a4c15e833106763b5a15ecebf05de4742159c701137a20044a742939dbe479419a91d485173984844831b213109061208ed71d660d6c76f4241848246f417791c284830db401491e48437086c75f8ed7061a3aca10dc21b237a0cd48d6421b80520c6c8e842138bda119a101c28b1ca9079e72b83311ca5070e72c81e71cad06ce84490a505f242620d6c6290ebe048a0d5c29322be45dc1ab8e9281ef03dc0d5907f05f2423a0d5c355064a41e20c7c0bf1a6e063a0b4c56b0ada05a20d3c28103de0b5c104416b98220bc20aac13d09410506a0284f082571ba437a8657117e0592092d1a3232a0c3c8ce41018b3632649ee834681f317f409594fe81ef422c83d830f2139009e1e6827b07664adcaf580272d16489c1538311287903ae749831b22bd035619a830d1d19031609280eb061e0d6c8b540a39f4a028c78040c186c6414a059c3c902f24eea02bc04d00ad00660e18018810f080425082770ee21f7c06a81ce80d30b7c16a400f806601b407b810d00f6393c007835900d1003e0078033010e043407b82e917662ac41d7836480d300cc0368069021a01ec72a400f80660d8c1e2806d00d203fc086809b0b4201ec6e68e55019a52ec1ac800f034e38da04dd2b30dfa1f2a043c03301e6021c0b5848d06c5021e0368033021a01ec07b81430a9a01b403480ff0066043403d80f701e61b2404d80871d4e574c1a095b5006d026e2a6859f00d203ccb64809b297600da04dc033021a01ec03680c080d30504390806d006605ac0a080690a9a0d8c04d86c9016503061a096f30c5a4bac99e86e9073102ce08680f3006e0d0403d80f902fe3b6494584131c85026e2a696c90d92167c07983a5096656d42e7839b1b6a0c649e480c503561c8434e8e81198901a6174897d028200cc3908069021a01ec03680f3013600dc28b80b324de49d4b6c84190d3a002412089268167057c75580ad1771026e0a080330e4201a40d9810d00f601b42a380b300f606ac04d862924de49d4b6c96bd1dde216c34e40b382aa026c5dc4069836600cc0b583630282123c086807b00da030417482e5167605540348547035a5c047578ed525d60ff2034c27b021a01ec07980370166145c0bf815f163638fc60685b502022444034933083670ba4019810d04f22efa0d6c72101e61a5430281b282d703dc019810d00f601b4727414181e6129a080c3d12bae084a07dd06b20da0c9c72740f9821a01ec0798609006e0d0472b40f7806603d61a8810c813709e41fd407786a20faa036c0f3011e00ce036803306c201dc07992251ba901b61b08dcd0067050403b80f507aa0b6c0d68361013601b407982030d1e1a5407d80f901ee04040b580ed1bc60acc0198eaf1dae11cc0d58159246500ce728830d00663afc760847325fe183c32d882d106220d49368635082a3b1426586db1d8504069759391059e389c70f8e1b057a0f7207cc0fb07e64bac9c882cf01f2381207dc10101f6086c01483ef27223baa10dc1011dde3ccc9c883688407026c1018101080e0bac10d440780520bbc79a42038136080c97580f305d25bf436c44039dc60d6c75a42038406086c75783fd861e3aea1fdc0ad1d5d080e10183ef07f5080e198830d04050fee755835b1d790fbe0808029066a3cba1b4c31b1e710bae080836d1e65086e79f81011da9080e75881011e69079e1ad8e50828301dc1ea82db035a079c1ea80f300ee489404180f505b606b41b0809b02821a2c34a8203000a369c64842038d2a03cc91296d11e8633cc07c83ee828303cc03b922501ea0aacb688f43059a) (ReplayFast.packedGroup 6 0x59a046c3c704ea0eb40ed817913821de49ff873105da042a042c05100e60114252848f075a1c7404283a70b32118404682d5119e332410080910a0e0d1c1a282ed027a1f741139604811b16641d6871d0c0e08041a380b10fc61dd40f540858b620214230871d0119021638e8085011b07dc3038bf10402356412f4085875a16643378101040224849ff80910a0e0d14176822703ae0abc2d19687268e028409a847b0e260c22039c4a5000a017a037c479043e07946648094809f11840804045894a001402f84a500de016403984a507820114002808503ee05ac2cc866f2902080464f8859103205f40274085894a10940e74073894a073c252848f000a01cc252800500be0114337948110aa1f7c040c5a30b32123c230945908f61014050930503f235c41bd837f02360b44345840880df01bc2528599008a001424780812d0e028402f866f1a865202040c06f094a001424780738402166402f846127a101be25281ce808b129402281ce80a350b40864045894a1664247800500be19bca4088550fbe0a840569458800b02040608005008a1a5c0394045800a020402892eb008a1a4434c817724de0aac611811524a5011600280c100e60202002c0c1017602040378051094a045c08c8025010a00149bc804526fe07249c2869101b21c2a022c11900a2020408b800526f249bc0608085094a02ec100808d091e19a43458675054650f492988e3077e2b141d782f7004a06749758267038e0ca435b871b10aa1f7c1d781cf007251642d880ad0089030604080510182045c08c8943000b591400240c1821a014497580c102ee49bc04f40c181820dec040827b00a21a3c3218df2818301bc25280bb021a0804040827b00a24bac11b8b8f02ee194434a92272c4247e4050822505fa2fbc3b8807f0f0609ba05dc08104f6014497583bb1a020dac45d8b8f0d2a250c0bb40818102014204fc07f1c92396412e8e4c81034bac040408d80a24bac0118081a7c208f411f8da7001217ac20d817680df01449758723286e4f8411e8da7161e0024945817680a301449ff8051076603f408c81c5283901462528051040203f408b808100de0234012808506062b1404f81ef0a0e03641768ecf1e8a0abc9c28204813f414c82082bb1ead023607e806f094a032c0c3810d022e02041b19053011a558c8208f571f9e0aec094408d80de0d8c07e8119022e023401f92df013e082a046c2ab0d2a3242037c0fd022e01bc0468187017655341c39207041616dcaa740bb811a129403780fd0232045c04092df0416056434580cc811b129403780fd023234dc1db811701020214a71813708364b1c156868b0d2a374405d406f894a03f408b8081091e00e40e581cf093619e477a405181fa0464b7b8117010212941dd80c10006051cb4f8cab007a13d4086808d0ada15ac03381bd062a18340a1806f0aaa01420a1ccab0ad615b4ac0852307a61b540c740518a3601447c886910d1e19144bc412982f20b5207ec0fd0252043403f9558827316c40bc9577250d04a62528081039503f6252808103961294a1680590102129416e8317207d0206040811702320b32040c4010d2a1a3c91982cf022a0562039c4a5285a0164252942d11760204726834d20a60d7c06c807320b60bbc82e4081894a04a4132825b04d203f4040807306be3744063906881031294094942d1176267c040835f073904a6252942d117639841ec8e4f06be03640398e5908024bac0f3407384f61a5403989b881030d342a58ac50402096c13480fd07e60d7c0ab810b09660bb40f4813509e2073427686f50ad6020420040fd84f649bc5c7903506f626e2071c3c905fe09f206cc54b018502ee06c907920ae424c7ad82bf0175036606c830f223a420a06cd0b3090e3d82066cef50395031e15080ad039d030608c81f2817707dc05682ae8173080441e84a0816b04f4ac1876d0f6a0cf404dc2dd03950266001820080e70decb10406f84f20d041614057a296319c8ba405183de07c415782d5198e07da027c50705b20982024d4030061006e73a902b21be091c74586ff01c63a4a008c24303e9000e4678003009e01242da85a10036052490591ef017602d41118010809f000c467805100ae013c06c8030809f000c46780570062008c039814d04d60fc466f804f20be01bc10c820704c20bc414e84ab02721ef424e406f8cde097c0a881f6809f523401ac2092055000e01a8003091a0fd406c822c806b000c066814f02c2030400180cd029e0ee49df810d119e09cc04d803507fe02e40379341019e02648298e4d034a013a04cc00f06a23f3c0bf840c80df09cc037812906a241041278e4e806b026c1398003019a05841dc93bf0b42043446781dd01fa00d406388c520a6338c7268099035e143204dc003013609cc1dc93bf028600d430288c48287033418e8313064205840a7881907724efc2da80b912b647e41e2832d0b42077430286950ce605dc11485f7085903060ae88a50756553c2904003821a000c060807b01e609cc467800f1c9903064678003001e030408640038006050a060c1450181050e467836300ee414a094c35120a503f6b5092b91b01000e0b1800281b3008c0944003800603f405f802301b204a6140807281b3233c2d083d701b103f6467803104e6036603b81428007)))) (q (q (ReplayFast.packedGroup 6 0x33c050890f012d017602c804d006200541a6800500be0b8c829802506be048c96680d08037000c01c804d0062001402c80150396035c02e831705ba0d347bd835f02160e4c14a854b2aa6006a02ec0251b4e21b2027c28720d9005602c801500060134018800500d2017438e83d90072013c35086a5045605e43bc877b0caa1f6c3b382e305ba01fc02f81cb036a06c468086810a4a09e409a8ac5039e0a84230828704b20502034c05d000601a4100804d0062001400a83d90072013c11585b102f20b9c3bc88dd1ab204d43b682a102162fbc36480a1024601d409c852509e201340188005006a4a2a034c01500d20b8c02f40698cd2005404d810d009a00c405f8005074600541b58225009e1de43cb920300d21c741ec8481039e01cc08582ed11ce0c2415081350b460872039c003007256046cd8295198e0a82034c3a30f0a000c49d8290802b016400a834f045501760018059074600e449d822a802b0e8c00a8daf009f000c01c92fd045500b635284012dce4a52011c0030071006e0d5926f003633c41a996bc802b038c001c015199200b40278003009a00c401186ff0caa08fc02e402d809e01a4016404f809e1544001406999920052016c00300d200b437e804d0062001401182fd20a641b48388251064a4104926906a805b013401880050d4a42dc852821706aa3984016908880d30134018800500461c7435186a5289a4a54200803f0276047a027c003002a01340188069009e08040ae82530aa9017617e805d208101a602680310006008c32a823f002a4ffc37f8068809f013c0268031002a156c00283b1035a03da027c01527fe0bf41d7822b008f0d941504003802a332400140358082011a001c059006a01740268031000608041d783450046072c16e885d0f6a1ee43b6878317de0284027949b207d013e0268031000a008c08e80751b4e09c488b81ed222900d601a804d0062008c002804f009a00c400a91fb004601a602c886d0395013e9268da7014d00d60268031004600548fd93e1009e0bf43e9803505c20134018801523f6008c9f082fd00b2374443682ae80bb01340188023062d013e02e804f20dd01760268031000a41b2027c32306a6040c7274035809a00c4011829710da07c200ac035009e1f9c0268031004610ac08680150006080402c82dd016a141a027c035000601340188023285a030ca7194df0b6e0624a4d837b070e152c13681970802044c0e24015806a000c026803100460054a1680c329c60c0ca6f85b70312414ca4d837b070e02f42a5840104da065a00ac04d006200d40018201004604343f3830306c610ac085813d107a3ed41bb80152b2500d60268031000a008c02781a7045e00d2027d42d009a00c4002822f0046037411e80030e4602441a282f5009e141c94a82d724d61bfc1d2404f8006080402680310b3a008c61c822719ce0b1a026c04d00ba0f54027806880bb0174a16808080d30174a16804d00e60174079810d02aa02141d9872327f2021c0348078810f01cc08684a10402017404282770ed647fc1d9872307da0efc6d1408580e60134086808105ca0252040c073021a055402680f300f301e406d407380ba233c040848b01e603b4a16810d010a01cc07f929311a1021602e88cf0102122c07980ed00d23d52040c92100bb016402683c1001e0c0c1d183db0f6647fc04081fd00b9020600783c101e600e400180b907f1013e04c810d094204f42ce82ed069607a4104810d094209dc3b78767069604f40f281df01e6129c04083cf0e460ecc432808f00f604140278e2f036206dc01b816d01f205d429287d52ced020607984a7021a128413b876d0f6a0bb41a5813d06e607940438711020a03c420f80a2809f01ec1a081b680935a6c9324047808e048a021c5490489009e00f80d3010a043400f807b091e009c0598108804f013c02480050142009c021404f80920214086801f00f6123c1e4817903fe1de43be876d0eae043c08493ff01022a8c0278aac810302ac13b8b9a809f0ea4027404980e60214086801f00f61c9c1da93f7241a0fb409a8345077e034c0bc95dc808b0d0413c8a290b664f8c62589d6803f001404080450192007c042810d011e01fc7044045810201cc042810d0e4e00142d083b527ee01246ee920d07da04d4b2c8345077e4f8c0228a28810301cc042810d0e4e001405880b707ee0124040809f2752100205bc005010a04349ff80b681630014047401f8142007c0584027876601cc39381fd000a4d4c913868b004d02de506815b13b1007e03993c3010a04340fe800527fe02dc50689d9003e300205bc3b303fa00141e680b70d16489a058c07301424f0c0028042811b0acc8794085a85601ca040c695056101ce00284a6809f0bb41a582b6808b0d04b4a4005894a0114002848f0402017c02781ce808b011403984a500b101ce03984a5000a123c02f81cf0396166433780230072076c04080c705420214a2c82950fb21f7c8ff885525fa239c08687430215020625280730396008c01c85b103b6001402f81cf0cde11842cc80810fb247fc40192fd0952049c0864085839e118406393f3054101ce252800500e61294002805f02160b6466f815080e7206442f80c700be0b6482a4045810a01cc02284a5285a04340468039119e3324100810b03b2) (q (ReplayFast.packedGroup 6 0x186c182407580ea3acc328926f25d60b4a085c06f021501d6840811310c201d428a84e507bd044e84082ef00ea21840428def19fe26041cc927a80eb0bbc03a8117264244ec9de94150225045e17780751bde33fc08ac0850ffe01a425985870426106c00580091139044e85d83392041042e026884a80eb043403a83bc820f0d6471740f381e64a2a082c1051d8a0cc47714105866a0bbc8eb410386760c9471740d980d2020426d80d882033d6c1878f6081ff021403484b301b100a60e1802906da0bbc83e40cf82be033a06cc0d90b0e0174000c383000103f67ea8fd305f23f4207cc2a9021903ce00594be81e3390471e83551c8900a601481c281d713cc0d14029a14e00a483f40e583ce0bbc19d908c81130214034808881c713a40ea40dd9eb23d7c1ad8f60819f424484c80af8e224252032c02102ca02ba01ec03d00ca01cc042806300ce033c2b6805d01ba099a01ec065010601cc0ce80e3007a03940758fbd1f763f0498b835b1f8503ae27b80eb20d20d9c83740eb820641c2072c08301c600fc07292eb262e3242072c03f205e03949bc824720850396041807302f5038e039803901150196032807300723374041906a80cb01cc01c8041010653a4039803919ba06e49b280651fa60ccc82140dd8dc2147a009c00b0026022a06dc073015b006c02f4043815a0cfc83e40038086000a022c045000503661f58002811b023400140d78532000a06ac2f30005034e0fd800281a30d0c00140cf8f8a000a066c18d0005027604e800281971b3c00140c7827e000a061c133000503062b98002817f041c00140bd88da000a05dcd05000502e641b8002816f238400140b59b02000a059cc51000502ae7638002814f142c00140a5994a000a051cc850005026e9df800281334fec0014097a7c6000a04ad3eb0005024e9a080028123482c00140878422000a042c5b3000502062e5800280f3150400140758a9e000a039c549000501be2a3800280d3167c00140618b6a000a02fc5e1000501762ee800280b7175c00140598ba2000a029c5a1000501462a98002809f1904975832f059d01362a68002808f1c940014039a8b6000a018c03100723b441aa8ee280730db41ab91e28063471475a8217236d009600185790ae200042ee8583072e15fc1f54001804a00c402380010006154c2a6816d0a8e10a4252875f258e19646538c97061e326a000c003008e00c401285530a9a05b4000839501e6043449482a7191600e41ba40478006011c2a9810d00f62fd2023c003006200942a9854d02da129432c8c8a80733a0461940318006009400083911a2e129400185530a9a57bc00193090a8e10a42728038804b000c2b881f9004a20643148429094a00c201cd26702ed00c600194ad011e33b45fa836d19f90096001854d000615c48f785d7000a0e240b7854724ce000c2b881f90c520e2c8f785d7000a0e240b7930907da05dc37f8077004900b6001805b0e3a39f2012cd8b180a0c6c6c34023a0de3f3c27f906a80371c84001400781d6001c06a915a802b0f8c72b908d063641f2003c0eb01aa00a47474003802a4ffc0268031285a043403f8003000e183410086bb0215001e00381cb009a00c4002872300361a8c32b823100be30e40854003a85a04340268031000a1c8c00d802302ea1a84334800302f24ffc14483a9004a18340a98221158a080425c813d073e0a842a186c113264f22012c0030512001c16a804d00620014391801b0d46195c1188c3900dd008e00381cb009a00c4002872300361a8c00393e1000650b40ca830b021a008c1a0835104723fb437f8ff280470134018942d021a001439186a3000e000c0f8830b032a4f841d082c504720d4469080611fe23fb47f7931127b64ffc37a86ff064624b4119401b809a00c4a1680070006008c086830b25760d7400d860d0402072c17d80030072042c2f389d28037001ca26804d00621c8c002802d25760d7400d4023a7fe008c00382c900461a1c003944d004a3244b119554804b0134018942d021a183410083af004608843438723068a00943808543008d009602680310c1a08041d78ac500460ecc33a86690d0e1c8c00286b70e36215c3b981eb01420094b40838f01ca0714b184025800e1442011c723009a00c400286a50cae19549ff801b0766260c1c683870cca16041f487d5098e008200dd3c5000e017c0858c390395001e00380510029001e00a801b000e013401880050e461a94350809127f20df4095401b833a000c00a830b17e21c8c303810b04020d2c03f9616800f01340188005002a50b4003810d0006065418587230c0e08042ce8bf102160d2c18096170a2e0d4c19a9016800f01340188005002a1c8c303820117e250b43348023000e1bd435180530d06006a003c023068a01340188005002a0f343918669014a001c01288f30d460e341bf86570caa1ba49578282804b008c1a280070a8601340188005002a1c8c3038bf1285a197434387010faa0de427883810125001e00a8bf1285a1c8c30380070402560c3b586690eea2164012810b0b3a0ebc1e6800305da0e7c23a8b1a804b095447382c080474aec00a401b8b3a000c35b825906e20b0415a8254802b01640268031002a0d34011801b000a017445d8201039e01a4012804e80d3013401881210246) (ReplayFast.packedGroup 6 0x1b2c05196bf00621404201807d030227aa018d6bf01fe0bbc124402f8042000c00e8005006e006c430802f0062023420c40318e0249bc004925d02be095c01a402f90c249bc36f86250e5a106c051898703261384017833b066226aa017c193005e098c75d402f820a0bbc2808e3e8043020c00d870b00420104a27402180064b1c13340138c860702001c0850036025400d80030ebe49d4937872d0832105cb6c80090bd601d402a85130e22092a001c013003601cc04c8003005e074a001c0730006004c06f801b03160142009c00300e600f421082668007036c018801b00e600e404286550cae1a54347942d00424c5c04180130186000c05f966b030a0a9436d8065003200fcb50832b00660fba010c085003602ec03980210dd205c405f402180e60fcc06d942d0d1e1a5432b8655006201cc01c80332b02008414281d30f1a0752019c34d0692280a018c033003602640428095007600c40c580730092012c028d265086617dc2f5816906be031a025c03b010a01cc00d809505350126039801b010a025405d8171053500ee018801b00e600e401e81bf054a108402f92bb01aa02fc007803b0d2a1b6c1fd84070e220ff201dc421018900c600d800300e6074c00d802f86be021405d8073012a034c06880d70daa0122016c15f22423bfc23990908057000402f401d815a0006037802f000200b437f86fd003a00ac03380b6803b00b437f801d005f000401686fd0dfe0134018802f0216047c1938217211d00d66478e68805f0144017810c8063060c352402f800200b437e86ff0d4a000401686ff02460134a2f800100de00d413f8fd48057080c0908360803b03dc000c06f00a201340408059000200ac9639267001208ec0f181dd03c203e4af7801c8057001401686ff005601c4272817680570014028808f005e00b4375802b000a1bfc0378051006e0f0c08683e506760f2a017c005005a1bfc0378051009a00bc0928176805f01bc017402d809601bc028810d007601ac02d802d00b2014c9638319034a0d8472a402d807601bc9638031010200b4035805b00760144086806f009a08ec67281a517e500c600d807700d6016c037803b00a20434025941504fe045c018402d800200b2035c42f0075014e037803b10a23484028810d009a014caf7806a80b701bc02d974d007501de089803a80b700ec025806f009a016c078808100b20004657823a80b700ec03792c68077016c01d804b01fa0244043807700a2043437c804b18be0d3c8cd4091810e016c028810d069e0384835408780b6012c95d806f009a021c5da839b1775021e028817f021901de02d804b01ed016e025805b00ee05da02dc00500de00dc02d805100961bcc34a808f00ea0a2c0af80ae8077012c037803b000a016c01b807702ee1bcc34a80ce80ef0014038c051011d00ee0288077011e01dc037897300ee0144086804b2576013403881190df24e2c01d82e90122021c097837520d6109c62f80e185f241b2043cfbf1f760be47de407180ee021c82c804b2576014402680f71f4a1be49c5803b03660ba40488070810f01dc02592bb00a2013407b811b0df24e2c01d81b305d202441ec812f1f460be47d0403b80764b8203bc04b01c2014407a407187b204ba025c06f00a20134272804b00e204343af806a80e313cc20c404b80960204002806f00a2013403881032dfd01c6028804b000a020403884e5009a18a404896d90216143c95d806f00ee021c0058009082644d2043c04b00b601bc026841d01de20043814077a40e024c04380b5070a0f84209928d2d4201dc15c40718082257a025c05100de012c030807101f6040e209820d041e0f44ae640fb809a1062038c04d0359012e085804d0a1e4aec028804b05964c3c174807701f5012e0838051021601c4020804b02060432038c01b009a01c2083c06f00a213cc02696ff024500c618c80f1066e00c2072c0e51cb103fe7218e3d06b63912060c525008e017c06180c1004e0d0413c811101fe00da081c103020e39e40cf81a9064e401a083c103023a39e40d08e45064a38fa081c10702063f1c1938fc88207041c08182171f89048e0378123009a0144092c4130831048e21780f681e303c4175836d042e403a090c203042e0c4208fce59064a394a08ecea51d460c9475441198232049208dc00520b2415c17c9054822f019c08b411982320be41aa919e823346641929192822f001469080b7a5ce1a8a03ac11700ea02dc1b79275016e046408d8327066a01348ed411b823201d405b91cb06a6013416f411980ea02dc1b781171d7e3b34191811905bd045e05b8075022e3afc76683251dbd045e08b8217064e475208bd1e10676472a05bc075016e045c848833b2161045e03a8117043601440b180b6822f045c08cc61b009a105a08bd0a9016e0cd403a9090816f001403a8ebf022e086c1498ed702321bd43748ee7217602dc354863909fa143cb7f8e6f0096185471a84cf060e1afc368883a816f42ec05b84fd006d046608b807504360a4c6da819881b30164040858701b204c42f78416822f001403a8ebf00de0f9a03accff00ea101408b82410232020402d80590236306c03780950475046e1b690b08233045c03a82bd05b5045e1b4811380de5d3203ac075022633fc8408115822a2182089cdf51b5a))) (q (ReplayFast.packedGroup 5 0x294055800300161a3c9c9933d29524ca4ae6934900020052005c009079e011c1f6838306fe252400287e7014a02ac001800b085e00440478176802300241e7804707da0e0c05280ab03be036407986630d39002e064806103be043402e80c30ada01a405e8011001602a413c829f1d25004699480cd0296099a005ce151c262f9c198835b1c22045470740098002002c009800900221a3c027801480230004014400f810a0004347804f0cae1954b3580648017000c9378013021a027c001869924ea36d49a4804d012e03aa004c005002e00244ee800f00060434008807b001600140768001019600dc047801c8013004400280ed00060434004801f0182000404785e4803f000c086801100f60014076808f1c39002600b8b09001e0044001810d00f6123c08787570f72000c08683a30011005e001810d002201ec24780270816005c326952c802f002c1dd801101ce009c2058003021a01ec2478da30efa1d5c08480a10135004600289eb003e00440028a1680230014001810d180228048ff87b302e5003e0028c0e80170014607800501da000c0868011001e01ec6318c611c2e045443192c700ce4c5c00580dd113a029a007c011000a03b40018c6318c204547ac80171dd237e4494926b001e0db47b0401798c2318c08a8f59000a288c2398f630d2a000406e40118022005c00280ed000604340108a29068200047af40219eb6008470b824d066a064493a40218ebe01e4044401d8682388a00bc017000a03b40018ee91eb63d64494831b1c2d005e00280ed002e00460098010802f00145118f5908e6040434a8f628027000c05840118006043403d800501da385a007cbe917d60454932926724d6387c2fa8e2513360d6c0538e22801b17dc3e1826c80130f0469c4003800200740028003006e0074010800f2692002c002927501720024074869524de4e7c155800d269636d4001974d0026066c0e886e90021004e3478005285a004c6cc96a0801f50b4017800f0066000c00e8005002e06ec010974d0d1e1a545118023244a00b2011c01d000a288c0198003002e06ec01180210d1e1a5405c80b507a24de46c89233051e010c4fb40238066008c036802f80060084ba6803520ad008e0188033005e000c041801d00425d3434c8005142e008c02b8035861a416a011c02f0006020c00e80212e9a1a5400296a1055600fc0458063069a008a019c00300425d3400a403180060074010974d000a005c0dd8014805f020c95d40218006006c010802f0e121c2ca0a80e301bd00be0108003003a001401b801b06be00bc06f932124ce505421693bd00121c042fb85eb046a) (q (ReplayFast.packedGroup 3 0x400380e50017006c0048061012a0264001800525d60034007800b08fe1a74219968102d20c7c04790488017002c004806103be000c002809317da1cbc8ef93292b9a027428e812d0345003e004806127665cbc99a400b87060092003c00100120184005869900ba030c03492750022004c05f863f0d2a0014347800900c2195c0078006802700249c993910125001e001808f2cd6001c00c96a080230004001810d000a00dcba68341011e0852005c009000a002c0008a23079e011c1f6838312921f9c064806103be000c086805d018601a405e8659011e38c4703827908d20112005c009079e011c1f6837f000a) (ReplayFast.packedGroup 2 0x3600ac001810d00fe00140008009003602ca002c001000e002c00292c710c200a2002c003000a002c01b800700020024030800d00d2006c02e400d821a0d0400782148017001c000800900c2006c04a800b001a003e3af8266801b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36486 : (runProg 6 (evenMask 217) (s36486,get4 s36486 0) p36486).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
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
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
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
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
  have Z1480 := (m.upC 28 0 [20, 12] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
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
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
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
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 62] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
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
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6249 := (m.poolC false [10, 27] [12] 0 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 57] [12] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 63] [12] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6633 := (m.poolC false [43, 53] [12] 0 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  intro h16 h20 h27 h39 h62 h63 h80 h88 h91 h100 h102 h103 h120 h124 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u126 := (R u62 Z3158 62)
  have good : Claims4 f s36486 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3729,(R Z7339 u88 88),(R u1 Z3 1)⟩,⟨(R Z746 u16 16),(R (R Z4825 u63 63) u127 127),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5984 u88 88),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2517 113),Z6674,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z163,(R (R Z4047 u63 63) u127 127),(R (R Z7448 u16 16) u80 80),Z163⟩,⟨(R u93 Z1082 93),(R (R Z5046 u63 63) u127 127),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u39 Z1983 39),Z6154,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u120 Z2817 120),Z6812,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z365,(R (R Z4252 u63 63) u127 127),Z7548,Z365⟩,⟨Z1321,(R Z5259 u102 102),Z1321,Z1321⟩,⟨Z2199,(R (R Z6332 u16 16) u80 80),Z2199,Z2199⟩,⟨(R u124 Z3099 124),(R (R Z6938 u16 16) u80 80),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨(R u27 Z531 27),(R (R (R Z4586 u63 63) u100 100) u127 127),(R Z7668 u88 88),(R u27 Z531 27)⟩,⟨(R u93 Z1487 93),(R (R Z5580 u63 63) u127 127),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2324 109),(R Z6484 u88 88),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3467,(R Z7112 u88 88),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3767,Z7378,(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4871 u102 102),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1765,Z6020,Z1765,Z1765⟩,⟨(R u113 Z2554 113),Z6739,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z247,Z4095,(R (R Z7464 u16 16) u80 80),Z247⟩,⟨Z1128,(R Z5106 u102 102),Z1128,Z1128⟩,⟨Z2045,Z6206,Z2045,Z2045⟩,⟨(R u120 (R Z2890 u88 88) 120),Z6829,(R u120 (R Z2890 u88 88) 120),(R u120 (R Z2890 u88 88) 120)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z4348,Z7578,(R (R Z404 u80 80) u88 88)⟩,⟨Z1349,(R (R Z5306 u63 63) u127 127),Z1349,Z1349⟩,⟨Z2240,Z6368,Z2240,Z2240⟩,⟨(R u124 (R u120 Z3307 120) 124),(R Z6976 u88 88),(R u124 (R u120 Z3307 120) 124),(R u124 (R u120 Z3307 120) 124)⟩⟩,⟨⟨Z568,Z4654,Z7705,Z568⟩,⟨(R u29 Z1503 29),(R (R Z5637 u63 63) u127 127),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2359 109),Z6540,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3572,(R (R Z7192 u16 16) u80 80),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3850,(R (R Z7412 u16 16) u80 80),(R u65 Z65 65)⟩,⟨(R (R Z986 u84 84) u91 91),Z4926,(R (R Z986 u84 84) u91 91),(R (R Z986 u84 84) u91 91)⟩,⟨Z1825,Z6058,Z1825,Z1825⟩,⟨(R u113 Z2604 113),Z6771,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z290,(R Z4151 u100 100),(R (R Z7486 u16 16) u80 80),Z290⟩,⟨Z1161,(R Z5158 u102 102),Z1161,Z1161⟩,⟨Z2138,Z6258,Z2138,Z2138⟩,⟨(R u124 Z2975 124),Z6852,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z475,(R Z4436 u102 102),Z7618,Z475⟩,⟨(R u27 Z1384 27),(R (R Z5463 u63 63) u127 127),(R u27 Z1384 27),(R u27 Z1384 27)⟩,⟨Z2269,Z6414,Z2269,Z2269⟩,⟨Z3335,Z7017,Z3335,Z3335⟩⟩,⟨⟨Z600,Z4736,Z7753,Z600⟩,⟨(R u29 (R u27 Z1554 27) 29),Z5738,(R u29 (R u27 Z1554 27) 29),(R u29 (R u27 Z1554 27) 29)⟩,⟨(R Z2457 u16 16),Z6580,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3632,Z7241,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3978,(R (R (R Z7430 u16 16) u80 80) u88 88),(R u65 Z115 65)⟩,⟨(R u20 Z1004 20),(R Z4981 u100 100),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R u45 (R u39 Z1873 39) 45),(R (R Z6110 u16 16) u80 80),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u113 Z2714 113),(R (R Z6792 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z334,Z4198,(R Z7509 u88 88),Z334⟩,⟨Z1209,(R (R Z5221 u63 63) u127 127),Z1209,Z1209⟩,⟨Z2175,(R (R (R Z6302 u16 16) u80 80) u88 88),Z2175,Z2175⟩,⟨(R u124 Z3083 124),Z6871,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z502,Z4528,(R Z7646 u88 88),Z502⟩,⟨(R u124 Z1458 124),(R (R Z5520 u63 63) u127 127),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u45 Z2303 45),(R Z6452 u88 88),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3420,(R (R Z7076 u16 16) u80 80),Z3420,Z3420⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4773,Z7803,(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1630 u16 16),(R (R Z5846 u63 63) u127 127),(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R Z2486 u80 80),Z6620,(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3677,(R Z7308 u88 88),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3738,Z7345,(R u65 Z19 65)⟩,⟨Z767,Z4831,Z767,Z767⟩,⟨Z1729,Z5992,Z1729,Z1729⟩,⟨(R u49 Z2524 49),(R (R Z6716 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z189 u100 100),Z4062,(R (R Z7452 u16 16) u80 80),(R Z189 u100 100)⟩,⟨Z1099,Z5060,Z1099,Z1099⟩,⟨(R u39 Z1998 39),(R (R Z6174 u16 16) u80 80),(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R u120 Z2868 120),Z6817,(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨(R Z375 u16 16),Z4319,Z7554,(R Z375 u16 16)⟩,⟨Z1328,(R (R Z5267 u63 63) u127 127),Z1328,Z1328⟩,⟨Z2211,(R (R Z6340 u16 16) u80 80),Z2211,Z2211⟩,⟨(R u124 Z3103 124),(R (R Z6944 u16 16) u80 80),(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩,⟨⟨Z545,(R Z4595 u102 102),(R Z7672 u88 88),Z545⟩,⟨(R u93 Z1491 93),Z5603,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2329,Z6498,Z2329,Z2329⟩,⟨Z3531,Z7138,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3794,(R (R Z7398 u16 16) u80 80),(R u1 Z36 1)⟩,⟨(R u20 Z897 20),(R (R Z4893 u63 63) u127 127),(R u20 Z897 20),(R u20 Z897 20)⟩,⟨Z1789,Z6028,Z1789,Z1789⟩,⟨(R u113 Z2558 113),(R (R Z6749 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z261,(R (R Z4117 u63 63) u127 127),(R (R Z7469 u16 16) u80 80),Z261⟩,⟨(R Z1143 u88 88),(R Z5118 u102 102),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2083,Z6220,Z2083,Z2083⟩,⟨(R u49 Z2895 49),Z6833,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4368 u63 63) u127 127),Z7585,(R u65 Z434 65)⟩,⟨Z1356,Z5432,Z1356,Z1356⟩,⟨Z2244,Z6382,Z2244,Z2244⟩,⟨Z3317,Z6986,Z3317,Z3317⟩⟩,⟨⟨Z579,(R (R Z4670 u63 63) u127 127),Z7734,Z579⟩,⟨(R u62 (R u29 Z1507 29) 62),(R (R Z5708 u100 100) u102 102),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z6548,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨Z3591,(R (R Z7196 u16 16) u80 80),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3866,(R (R Z7417 u16 16) u80 80),(R u65 Z69 65)⟩,⟨(R u20 Z992 20),Z4932,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1829,Z6070,Z1829,Z1829⟩,⟨(R u113 Z2614 113),(R (R Z6779 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z297 u102 102),(R Z4156 u102 102),Z7490,(R Z297 u102 102)⟩,⟨Z1193,Z5173,Z1193,Z1193⟩,⟨Z2146,Z6268,Z2146,Z2146⟩,⟨(R u124 Z2988 124),Z6856,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z486,Z4452,(R Z7633 u88 88),Z486⟩,⟨(R u27 (R u20 Z1415 20) 27),(R (R (R Z5472 u63 63) u100 100) u127 127),(R u27 (R u20 Z1415 20) 27),(R u27 (R u20 Z1415 20) 27)⟩,⟨Z2275,Z6424,Z2275,Z2275⟩,⟨Z3352,(R (R Z7053 u16 16) u80 80),Z3352,Z3352⟩⟩,⟨⟨Z611,(R Z4741 u100 100),Z7770,Z611⟩,⟨(R u29 (R u27 Z1565 27) 29),(R (R (R (R Z5760 u63 63) u100 100) u102 102) u127 127),(R u29 (R u27 Z1565 27) 29),(R u29 (R u27 Z1565 27) 29)⟩,⟨(R Z2461 u16 16),Z6588,(R Z2461 u16 16),(R Z2461 u16 16)⟩,⟨Z3639,Z7266,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3998,(R (R Z7434 u16 16) u80 80),(R u65 Z125 65)⟩,⟨(R u20 Z1008 20),Z5005,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z1930,(R Z6122 u88 88),Z1930,Z1930⟩,⟨Z2734,Z6797,Z2734,Z2734⟩⟩,⟨⟨(R Z348 u103 103),Z4212,Z7517,(R Z348 u103 103)⟩,⟨(R u20 Z1218 20),(R Z5226 u102 102),(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨Z2182,(R (R Z6309 u16 16) u80 80),Z2182,Z2182⟩,⟨(R u124 Z3087 124),(R (R Z6886 u16 16) u80 80),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z506,Z4535,(R Z7652 u88 88),Z506⟩,⟨(R u29 Z1470 29),Z5537,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R (R u45 Z2312 45) u61 61),(R Z6460 u88 88),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3439,(R (R Z7081 u16 16) u80 80),Z3439,Z3439⟩⟩,⟨⟨(R Z694 u16 16),Z4779,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R Z1654 u88 88),Z5958,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2505 49),Z6630,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3684,Z7318,Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3758,Z7356,(R u65 Z23 65)⟩,⟨(R Z774 u80 80),(R Z4850 u102 102),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1735,Z6000,Z1735,Z1735⟩,⟨(R u49 Z2529 49),Z6722,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R (R Z193 u84 84) u100 100),Z4078,(R (R Z7456 u16 16) u80 80),(R (R Z193 u84 84) u100 100)⟩,⟨Z1111,Z5067,Z1111,Z1111⟩,⟨(R u39 Z2031 39),Z6184,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R u120 Z2874 120),(R Z6821 u88 88),(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨(R Z379 u16 16),Z4328,(R Z7568 u88 88),(R Z379 u16 16)⟩,⟨Z1335,(R (R (R Z5276 u63 63) u100 100) u127 127),Z1335,Z1335⟩,⟨Z2222,(R (R Z6348 u16 16) u80 80),Z2222,Z2222⟩,⟨(R u62 Z3169 62),Z6953,(R u62 Z3169 62),(R u62 Z3169 62)⟩⟩,⟨⟨(R Z559 u91 91),(R Z4602 u102 102),(R Z7687 u88 88),(R Z559 u91 91)⟩,⟨(R u93 Z1495 93),(R Z5611 u100 100),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2333 45),Z6508,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3538,Z7154,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3816,(R (R Z7403 u16 16) u80 80),(R u1 Z40 1)⟩,⟨(R Z931 u84 84),Z4910,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R (R Z1814 u100 100) u103 103),(R (R Z6042 u16 16) u80 80),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u49 Z2578 49),Z6757,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z267,Z4122,(R (R Z7474 u16 16) u80 80),Z267⟩,⟨(R Z1147 u88 88),(R Z5139 u102 102),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u45 Z2095 45),(R (R Z6236 u16 16) u80 80),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u113 Z2934 113),Z6842,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4403,Z7596,(R u65 Z447 65)⟩,⟨(R u27 Z1363 27),Z5437,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2251,Z6394,Z2251,Z2251⟩,⟨Z3323,Z6993,Z3323,Z3323⟩⟩,⟨⟨(R Z586 u16 16),(R (R Z4689 u63 63) u127 127),Z7741,(R Z586 u16 16)⟩,⟨(R u93 Z1527 93),(R (R (R Z5716 u63 63) u100 100) u127 127),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 (R u39 Z2397 39) 45),Z6556,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,⟨Z3613,(R (R Z7201 u16 16) u80 80),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3875,(R (R Z7422 u16 16) u80 80),(R u1 Z89 1)⟩,⟨(R u20 Z996 20),Z4960,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1833,Z6080,Z1833,Z1833⟩,⟨Z2628,(R (R Z6783 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨Z308,Z4168,Z7496,Z308⟩,⟨(R Z1198 u88 88),Z5208,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2156,Z6280,Z2156,Z2156⟩,⟨(R (R Z3020 u60 60) u63 63),Z6861,(R (R Z3020 u60 60) u63 63),(R (R Z3020 u60 60) u63 63)⟩⟩,⟨⟨Z492,(R Z4514 u100 100),(R Z7637 u88 88),Z492⟩,⟨(R u27 (R u20 Z1421 20) 27),(R (R (R Z5480 u63 63) u102 102) u127 127),(R u27 (R u20 Z1421 20) 27),(R u27 (R u20 Z1421 20) 27)⟩,⟨(R u124 Z2284 124),Z6432,(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨Z3392,(R (R Z7068 u16 16) u80 80),Z3392,Z3392⟩⟩,⟨⟨Z615,Z4755,Z7777,Z615⟩,⟨(R u93 Z1593 93),(R (R (R Z5778 u63 63) u100 100) u127 127),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2472,Z6600,Z2472,Z2472⟩,⟨Z3647,(R (R Z7297 u16 16) u80 80),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4010 u100 100),(R (R Z7438 u16 16) u80 80),(R u65 Z129 65)⟩,⟨(R u20 Z1014 20),(R (R Z5012 u100 100) u102 102),(R u20 Z1014 20),(R u20 Z1014 20)⟩,⟨Z1940,Z6130,Z1940,Z1940⟩,⟨(R Z2757 u56 56),Z6803,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R Z352 u103 103),(R Z4219 u102 102),Z7525,(R Z352 u103 103)⟩,⟨(R u93 Z1287 93),(R (R Z5234 u63 63) u127 127),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2186,(R (R Z6316 u16 16) u80 80),Z2186,Z2186⟩,⟨(R u124 Z3091 124),(R (R Z6902 u16 16) u80 80),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨Z510,(R (R Z4552 u63 63) u127 127),(R Z7657 u88 88),Z510⟩,⟨(R u29 Z1475 29),(R (R (R Z5550 u63 63) u100 100) u127 127),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2316 109),(R Z6468 u88 88),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3455,(R Z7095 u88 88),Z3455,Z3455⟩⟩,⟨⟨Z715,Z4802,Z715,Z715⟩,⟨(R (R Z1658 u80 80) u88 88),Z5968,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2509 113),Z6644,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3712,Z7324,Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3762,Z7364,(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z4859 u100 100) u102 102),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1760 u100 100) u102 102),Z6008,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u113 Z2549 113),Z6734,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4084 u100 100),(R (R Z7460 u16 16) u80 80),(R u65 Z227 65)⟩,⟨Z1118,(R Z5092 u100 100),Z1118,Z1118⟩,⟨(R u39 Z2037 39),Z6198,(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨(R u120 Z2883 120),(R Z6825 u88 88),(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨Z392,(R Z4336 u102 102),(R Z7572 u88 88),Z392⟩,⟨Z1345,(R (R (R Z5284 u63 63) u102 102) u127 127),Z1345,Z1345⟩,⟨Z2236,Z6358,Z2236,Z2236⟩,⟨(R u62 (R Z3182 u61 61) 62),Z6962,(R u62 (R Z3182 u61 61) 62),(R u62 (R Z3182 u61 61) 62)⟩⟩,⟨⟨(R Z563 u91 91),(R (R (R Z4619 u63 63) u102 102) u127 127),Z7691,(R Z563 u91 91)⟩,⟨(R u93 Z1499 93),(R Z5620 u102 102),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u62 (R u45 Z2337 45) 62),Z6524,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨Z3566,(R (R Z7188 u16 16) u80 80),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3830,(R (R Z7408 u16 16) u80 80),(R u1 Z45 1)⟩,⟨(R u27 (R u20 Z941 20) 27),Z4916,(R u27 (R u20 Z941 20) 27),(R u27 (R u20 Z941 20) 27)⟩,⟨Z1821,Z6050,Z1821,Z1821⟩,⟨(R u49 Z2589 49),Z6766,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z281,Z4146,(R (R Z7480 u16 16) u80 80),Z281⟩,⟨Z1152,(R (R Z5147 u63 63) u127 127),Z1152,Z1152⟩,⟨(R u109 Z2121 109),(R Z6246 u88 88),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u62 Z2953 62),Z6848,(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨Z465,Z4427,Z7612,Z465⟩,⟨(R u27 Z1380 27),(R Z5455 u102 102),(R u27 Z1380 27),(R u27 Z1380 27)⟩,⟨Z2260,Z6406,Z2260,Z2260⟩,⟨Z3327,Z7002,Z3327,Z3327⟩⟩,⟨⟨Z593,(R (R Z4706 u63 63) u127 127),Z7747,Z593⟩,⟨(R u93 Z1532 93),(R (R (R Z5724 u63 63) u102 102) u127 127),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R (R Z2433 u103 103) u127 127),Z6572,(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩,⟨Z3617,(R Z7237 u88 88),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3879,(R (R (R Z7426 u16 16) u80 80) u88 88),(R u1 Z99 1)⟩,⟨(R u20 Z1000 20),(R Z4970 u102 102),(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1837,Z6088,Z1837,Z1837⟩,⟨Z2681,(R (R Z6787 u16 16) u80 80),Z2681,Z2681⟩⟩,⟨⟨Z328,(R (R Z4188 u63 63) u127 127),(R Z7501 u88 88),Z328⟩,⟨Z1203,(R Z5213 u102 102),Z1203,Z1203⟩,⟨Z2161,(R (R Z6296 u16 16) u80 80),Z2161,Z2161⟩,⟨(R u124 Z3079 124),Z6866,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z498,(R Z4519 u102 102),(R Z7642 u88 88),Z498⟩,⟨(R u20 Z1430 20),(R (R Z5498 u63 63) u127 127),(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R u45 Z2298 45),Z6440,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3397,(R (R Z7072 u16 16) u80 80),Z3397,Z3397⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4767 u63 63) u127 127),Z7797,(R u45 (R u29 Z628 29) 45)⟩,⟨Z1624,(R (R (R Z5806 u63 63) u102 102) u127 127),Z1624,Z1624⟩,⟨Z2482,Z6610,Z2482,Z2482⟩,⟨Z3671,(R (R Z7301 u16 16) u80 80),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z4023,(R (R Z7444 u16 16) u80 80),(R u20 Z158 20)⟩,⟨(R u29 Z1057 29),(R (R (R Z5028 u63 63) u102 102) u127 127),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1947,Z6140,Z1947,Z1947⟩,⟨Z2787,Z6808,Z2787,Z2787⟩⟩,⟨⟨Z357,Z4234,Z7537,Z357⟩,⟨Z1310,Z5241,Z1310,Z1310⟩,⟨Z2192,(R (R Z6324 u16 16) u80 80),Z2192,Z2192⟩,⟨(R u124 Z3095 124),(R (R (R Z6934 u16 16) u80 80) u88 88),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨(R u27 Z518 27),(R Z4562 u100 100),(R Z7661 u88 88),(R u27 Z518 27)⟩,⟨(R (R u29 Z1483 29) u61 61),Z5567,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2320 109),(R Z6476 u88 88),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3462,Z7104,Z3462,Z3462⟩⟩,⟨⟨(R Z721 u80 80),(R (R Z4812 u63 63) u127 127),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5976,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2513 113),Z6660,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3718,(R Z7332 u88 88),Z3718,Z3718⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3733,(R Z7341 u88 88),(R u1 Z6 1)⟩,⟨(R Z747 u16 16),Z4827,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5986,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2519 113),Z6676,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z172,(R (R Z4048 u63 63) u127 127),(R (R Z7449 u16 16) u80 80),Z172⟩,⟨(R u93 Z1083 93),(R (R Z5050 u63 63) u127 127),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u39 Z1984 39),Z6156,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u120 Z2820 120),Z6813,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z366,Z4314,Z7550,Z366⟩,⟨Z1322,Z5261,Z1322,Z1322⟩,⟨Z2205,(R (R Z6334 u16 16) u80 80),Z2205,Z2205⟩,⟨(R u124 Z3100 124),(R (R Z6939 u16 16) u80 80),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨Z539,(R (R (R Z4587 u63 63) u100 100) u127 127),(R Z7669 u88 88),Z539⟩,⟨(R u93 Z1488 93),(R Z5598 u100 100),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2325 109),(R Z6486 u88 88),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3512,Z7128,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3773,Z7380,(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z4875 u63 63) u102 102) u127 127),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u39 Z1770 39),Z6022,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2555 113),Z6741,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z251,Z4098,(R (R Z7466 u16 16) u80 80),Z251⟩,⟨Z1139,(R (R Z5114 u63 63) u127 127),Z1139,Z1139⟩,⟨Z2048,Z6208,Z2048,Z2048⟩,⟨(R u120 (R Z2891 u88 88) 120),Z6830,(R u120 (R Z2891 u88 88) 120),(R u120 (R Z2891 u88 88) 120)⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z4351,Z7581,(R (R Z405 u80 80) u88 88)⟩,⟨Z1353,Z5420,Z1353,Z1353⟩,⟨Z2241,Z6374,Z2241,Z2241⟩,⟨(R u124 (R u120 Z3308 120) 124),(R Z6977 u88 88),(R u124 (R u120 Z3308 120) 124),(R u124 (R u120 Z3308 120) 124)⟩⟩,⟨⟨Z569,Z4655,Z7706,Z569⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5638,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u109 Z2362 109),Z6542,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3574,(R (R Z7193 u16 16) u80 80),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3852,(R (R Z7414 u16 16) u80 80),(R u65 Z66 65)⟩,⟨(R Z988 u91 91),(R Z4927 u100 100),(R Z988 u91 91),(R Z988 u91 91)⟩,⟨Z1826,Z6062,Z1826,Z1826⟩,⟨(R u113 Z2605 113),Z6772,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z294,(R Z4152 u100 100),(R (R Z7487 u16 16) u80 80),Z294⟩,⟨Z1164,(R Z5159 u102 102),Z1164,Z1164⟩,⟨Z2140,Z6260,Z2140,Z2140⟩,⟨(R u124 Z2976 124),Z6853,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z477,Z4442,Z7620,Z477⟩,⟨(R u27 Z1385 27),(R (R Z5464 u100 100) u102 102),(R u27 Z1385 27),(R u27 Z1385 27)⟩,⟨(R u124 Z2271 124),Z6416,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3337,Z7022,Z3337,Z3337⟩⟩,⟨⟨Z601,Z4737,Z7754,Z601⟩,⟨(R u29 Z1555 29),(R (R Z5742 u63 63) u127 127),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R Z2458 u16 16),Z6582,(R Z2458 u16 16),(R Z2458 u16 16)⟩,⟨Z3633,Z7242,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3982,(R (R (R Z7431 u16 16) u80 80) u88 88),(R u65 Z116 65)⟩,⟨(R u20 Z1005 20),(R Z4982 u102 102),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R u45 (R u39 Z1885 39) 45),(R (R Z6112 u16 16) u80 80),(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨(R u113 Z2719 113),Z6793,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z340,Z4203,(R Z7510 u88 88),Z340⟩,⟨(R u20 Z1212 20),Z5222,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z2176,(R (R (R Z6304 u16 16) u80 80) u88 88),Z2176,Z2176⟩,⟨(R u124 Z3084 124),Z6872,(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨Z503,Z4530,(R Z7647 u88 88),Z503⟩,⟨(R (R Z1460 u84 84) u91 91),(R Z5532 u100 100),(R (R Z1460 u84 84) u91 91),(R (R Z1460 u84 84) u91 91)⟩,⟨(R u45 Z2306 45),(R Z6454 u88 88),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3432,(R (R Z7077 u16 16) u80 80),Z3432,Z3432⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4774 u100 100),Z7806,(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1631 u16 16),(R (R Z5856 u63 63) u127 127),(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R Z2487 u80 80),Z6622,(R Z2487 u80 80),(R Z2487 u80 80)⟩,⟨Z3679,Z7311,Z3679,Z3679⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3739,Z7346,(R u65 Z20 65)⟩,⟨(R Z771 u80 80),Z4833,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1730,Z5994,Z1730,Z1730⟩,⟨(R u49 Z2525 49),Z6718,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z4064,(R (R Z7453 u16 16) u80 80),(R (R Z190 u84 84) u100 100)⟩,⟨Z1105,Z5062,Z1105,Z1105⟩,⟨(R u39 Z1999 39),(R (R Z6176 u16 16) u80 80),(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨(R u120 Z2869 120),(R Z6818 u88 88),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z376,Z4320,Z7556,Z376⟩,⟨Z1329,(R (R Z5268 u100 100) u102 102),Z1329,Z1329⟩,⟨Z2217,(R (R Z6342 u16 16) u80 80),Z2217,Z2217⟩,⟨(R u124 Z3104 124),(R (R Z6945 u16 16) u80 80),(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩,⟨⟨Z547,(R Z4596 u102 102),(R Z7675 u88 88),Z547⟩,⟨(R u93 Z1492 93),(R (R Z5607 u63 63) u127 127),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2330 45),Z6500,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3533,Z7139,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3799,(R (R (R Z7399 u16 16) u80 80) u88 88),(R u1 Z37 1)⟩,⟨Z926,(R (R Z4897 u63 63) u127 127),Z926,Z926⟩,⟨Z1811,Z6030,Z1811,Z1811⟩,⟨Z2574,(R Z6752 u88 88),Z2574,Z2574⟩⟩,⟨⟨Z262,(R (R Z4118 u63 63) u127 127),(R (R Z7470 u16 16) u80 80),Z262⟩,⟨(R Z1144 u88 88),Z5122,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u45 Z2084 45),Z6222,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u113 Z2921 113),Z6839,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4378,Z7587,(R u65 Z440 65)⟩,⟨Z1357,(R Z5433 u100 100),Z1357,Z1357⟩,⟨Z2246,Z6384,Z2246,Z2246⟩,⟨Z3318,Z6987,Z3318,Z3318⟩⟩,⟨⟨Z580,(R (R Z4671 u63 63) u127 127),Z7735,Z580⟩,⟨(R u29 Z1508 29),(R Z5710 u100 100),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2386 45),Z6550,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3593,(R (R Z7197 u16 16) u80 80),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3868,(R (R Z7419 u16 16) u80 80),(R u65 Z70 65)⟩,⟨(R u20 Z993 20),(R (R Z4936 u63 63) u127 127),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1830,Z6072,Z1830,Z1830⟩,⟨(R u113 Z2615 113),(R (R Z6780 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z298 u102 102),Z4162,Z7492,(R Z298 u102 102)⟩,⟨(R Z1195 u88 88),(R (R Z5177 u63 63) u127 127),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2150,Z6270,Z2150,Z2150⟩,⟨(R Z2997 u126 126),Z6857,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z488,(R (R Z4466 u63 63) u127 127),(R Z7634 u88 88),Z488⟩,⟨(R u27 Z1416 27),(R Z5474 u102 102),(R u27 Z1416 27),(R u27 Z1416 27)⟩,⟨(R u124 Z2278 124),Z6426,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3359,Z7055,Z3359,Z3359⟩⟩,⟨⟨(R Z612 u80 80),(R Z4742 u102 102),Z7771,(R Z612 u80 80)⟩,⟨(R u29 Z1567 29),(R Z5768 u100 100),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2466,Z6592,Z2466,Z2466⟩,⟨Z3641,(R (R Z7293 u16 16) u80 80),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3999,(R (R Z7435 u16 16) u80 80),(R u65 Z126 65)⟩,⟨(R u20 Z1009 20),Z5006,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1934,(R Z6124 u88 88),Z1934,Z1934⟩,⟨(R u62 Z2742 62),Z6799,(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨(R Z349 u103 103),(R Z4214 u100 100),Z7521,(R Z349 u103 103)⟩,⟨(R Z1225 u56 56),Z5228,(R Z1225 u56 56),(R Z1225 u56 56)⟩,⟨Z2183,(R (R Z6310 u16 16) u80 80),Z2183,Z2183⟩,⟨(R u124 Z3088 124),Z6891,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨Z507,(R (R Z4549 u63 63) u127 127),(R Z7653 u88 88),Z507⟩,⟨(R u29 Z1471 29),(R (R Z5541 u63 63) u127 127),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2313 109),(R Z6462 u88 88),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3451,Z7082,Z3451,Z3451⟩⟩,⟨⟨(R Z695 u16 16),(R (R Z4783 u63 63) u127 127),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R Z1655 u80 80),Z5960,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2506 113),Z6632,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3707,(R Z7320 u88 88),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3759,Z7357,(R u65 Z24 65)⟩,⟨Z776,Z4852,Z776,Z776⟩,⟨Z1736,Z6002,Z1736,Z1736⟩,⟨(R u49 Z2530 49),Z6724,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u1 Z195 1),Z4080,(R (R Z7457 u16 16) u80 80),(R u1 Z195 1)⟩,⟨Z1114,(R (R Z5072 u63 63) u127 127),Z1114,Z1114⟩,⟨(R u39 Z2032 39),(R Z6188 u88 88),(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u120 Z2877 120),(R Z6822 u88 88),(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨Z380,(R Z4332 u100 100),(R Z7569 u88 88),Z380⟩,⟨Z1336,(R Z5278 u102 102),Z1336,Z1336⟩,⟨Z2223,Z6350,Z2223,Z2223⟩,⟨(R u62 (R Z3179 u61 61) 62),Z6954,(R u62 (R Z3179 u61 61) 62),(R u62 (R Z3179 u61 61) 62)⟩⟩,⟨⟨Z560,(R Z4603 u102 102),Z7688,Z560⟩,⟨(R u93 Z1496 93),(R (R (R Z5616 u63 63) u100 100) u127 127),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2334 45),Z6512,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3551,(R (R Z7173 u16 16) u80 80),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3817,(R (R Z7404 u16 16) u80 80),(R u1 Z42 1)⟩,⟨(R Z932 u84 84),(R Z4911 u100 100),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R Z1817 u103 103),(R (R Z6044 u16 16) u80 80),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2579 49),Z6758,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z270,Z4130,(R (R Z7475 u16 16) u80 80),Z270⟩,⟨Z1148,Z5141,Z1148,Z1148⟩,⟨(R u109 Z2110 109),Z6238,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u113 Z2939 113),Z6843,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z455,(R (R Z4418 u63 63) u127 127),Z7599,Z455⟩,⟨(R u27 Z1368 27),Z5438,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨Z2253,Z6398,Z2253,Z2253⟩,⟨Z3324,Z6994,Z3324,Z3324⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z4690 u63 63) u127 127),Z7742,(R Z588 u16 16)⟩,⟨(R u93 Z1528 93),(R Z5718 u102 102),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2409 109),Z6560,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3614,Z7214,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3876,(R (R (R Z7423 u16 16) u80 80) u88 88),(R u1 Z90 1)⟩,⟨(R u20 Z997 20),Z4961,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1834,Z6082,Z1834,Z1834⟩,⟨(R (R Z2649 u56 56) u60 60),(R (R Z6784 u16 16) u80 80),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨(R u39 Z309 39),Z4170,Z7497,(R u39 Z309 39)⟩,⟨(R Z1199 u88 88),Z5209,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2157,Z6284,Z2157,Z2157⟩,⟨(R u124 Z3028 124),Z6862,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z495,(R Z4515 u100 100),(R Z7638 u88 88),Z495⟩,⟨(R u20 Z1424 20),Z5489,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u124 Z2287 124),Z6434,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨Z3393,(R (R Z7069 u16 16) u80 80),Z3393,Z3393⟩⟩,⟨⟨(R Z616 u80 80),Z4757,Z7781,(R Z616 u80 80)⟩,⟨(R (R Z1604 u91 91) u127 127),(R (R (R Z5782 u63 63) u100 100) u127 127),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨Z2473,Z6604,Z2473,Z2473⟩,⟨Z3649,(R (R Z7298 u16 16) u80 80),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4011 u100 100),(R (R Z7439 u16 16) u80 80),(R u65 Z130 65)⟩,⟨Z1042,(R Z5014 u100 100),Z1042,Z1042⟩,⟨Z1943,Z6132,Z1943,Z1943⟩,⟨(R u120 Z2764 120),Z6805,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z353,Z4226,Z7530,Z353⟩,⟨(R u93 Z1299 93),Z5236,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2187,(R (R Z6318 u16 16) u80 80),Z2187,Z2187⟩,⟨(R u124 Z3092 124),(R (R Z6917 u16 16) u80 80),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨Z511,(R (R Z4553 u100 100) u102 102),(R Z7658 u88 88),Z511⟩,⟨(R u29 Z1477 29),(R Z5553 u102 102),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2317 109),(R Z6470 u88 88),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3456,Z7096,Z3456,Z3456⟩⟩,⟨⟨(R Z718 u80 80),(R Z4803 u100 100),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1659,(R (R Z5970 u16 16) u80 80),Z1659,Z1659⟩,⟨(R u113 Z2510 113),Z6654,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3713,Z7325,Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3763,Z7370,(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4861 u100 100),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1761 u100 100) u102 102),Z6012,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u113 Z2551 113),Z6735,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4086 u102 102),(R (R Z7461 u16 16) u80 80),(R u65 Z232 65)⟩,⟨Z1119,(R Z5093 u102 102),Z1119,Z1119⟩,⟨(R u39 Z2039 39),Z6200,(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨(R u120 Z2887 120),(R Z6826 u88 88),(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4342,(R Z7575 u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1346,(R (R Z5297 u63 63) u127 127),Z1346,Z1346⟩,⟨Z2237,Z6360,Z2237,Z2237⟩,⟨(R u62 (R Z3183 u61 61) 62),Z6965,(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨(R Z564 u91 91),(R (R (R Z4620 u63 63) u102 102) u127 127),Z7696,(R Z564 u91 91)⟩,⟨Z1500,(R (R (R Z5624 u63 63) u102 102) u127 127),Z1500,Z1500⟩,⟨(R u45 Z2338 45),Z6534,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3568,(R (R Z7189 u16 16) u80 80),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3842,(R (R Z7409 u16 16) u80 80),(R u65 Z62 65)⟩,⟨Z981,(R (R Z4920 u63 63) u127 127),Z981,Z981⟩,⟨Z1822,Z6052,Z1822,Z1822⟩,⟨(R u49 Z2591 49),(R Z6767 u88 88),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z284,Z4147,(R (R Z7481 u16 16) u80 80),Z284⟩,⟨Z1154,(R (R Z5148 u100 100) u102 102),Z1154,Z1154⟩,⟨(R u109 Z2122 109),(R Z6248 u88 88),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u62 Z2964 62),Z6849,(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨Z466,(R Z4430 u100 100),Z7613,Z466⟩,⟨(R u27 Z1381 27),Z5457,(R u27 Z1381 27),(R u27 Z1381 27)⟩,⟨(R Z2266 u60 60),Z6408,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3328,Z7010,Z3328,Z3328⟩⟩,⟨⟨Z594,(R (R Z4707 u63 63) u127 127),Z7748,Z594⟩,⟨(R u93 Z1534 93),Z5732,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2435,Z6574,Z2435,Z2435⟩,⟨Z3618,Z7238,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3881,(R (R (R Z7427 u16 16) u80 80) u88 88),(R u1 Z100 1)⟩,⟨(R u20 Z1001 20),Z4974,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1838,Z6090,Z1838,Z1838⟩,⟨(R u49 Z2682 49),(R (R Z6788 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z329,Z4194,(R Z7503 u88 88),Z329⟩,⟨Z1204,Z5215,Z1204,Z1204⟩,⟨Z2164,(R (R Z6298 u16 16) u80 80),Z2164,Z2164⟩,⟨(R u124 Z3080 124),Z6867,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z499,(R Z4520 u102 102),(R Z7643 u88 88),Z499⟩,⟨Z1451,(R (R Z5502 u63 63) u127 127),Z1451,Z1451⟩,⟨(R u45 Z2299 45),Z6444,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3399,(R (R Z7073 u16 16) u80 80),Z3399,Z3399⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4769,Z7798,(R u45 (R u29 Z634 29) 45)⟩,⟨(R Z1627 u16 16),(R (R (R Z5810 u63 63) u102 102) u127 127),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R Z2483 u80 80),Z6612,(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3672,(R (R Z7302 u16 16) u80 80),Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z159,Z4026,(R (R Z7445 u16 16) u80 80),Z159⟩,⟨(R u93 Z1070 93),Z5037,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1948,Z6146,Z1948,Z1948⟩,⟨(R u39 Z2803 39),Z6809,(R u39 Z2803 39),(R u39 Z2803 39)⟩⟩,⟨⟨Z359,Z4235,Z7538,Z359⟩,⟨Z1315,Z5242,Z1315,Z1315⟩,⟨Z2195,(R (R Z6326 u16 16) u80 80),Z2195,Z2195⟩,⟨(R u124 Z3096 124),(R (R Z6935 u16 16) u80 80),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨Z519,(R Z4563 u100 100),(R Z7665 u88 88),Z519⟩,⟨(R u93 Z1484 93),(R (R Z5571 u63 63) u127 127),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2321 109),(R Z6478 u88 88),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3463,(R Z7107 u88 88),Z3463,Z3463⟩⟩,⟨⟨Z722,Z4815,Z722,Z722⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5978,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2514 113),Z6664,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3719,(R Z7334 u88 88),Z3719,Z3719⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3735,(R Z7342 u88 88),(R u1 Z9 1)⟩,⟨(R Z748 u16 16),(R Z4828 u100 100),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1712,Z5988,Z1712,Z1712⟩,⟨(R u113 Z2521 113),Z6713,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z178,Z4050,(R (R Z7450 u16 16) u80 80),Z178⟩,⟨(R u93 Z1088 93),Z5058,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u39 Z1987 39),Z6162,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R (R Z2839 u103 103) u127 127),Z6814,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z369,Z4316,Z7551,Z369⟩,⟨Z1323,Z5262,Z1323,Z1323⟩,⟨Z2209,(R (R Z6336 u16 16) u80 80),Z2209,Z2209⟩,⟨(R u124 Z3101 124),(R (R Z6940 u16 16) u80 80),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨Z542,(R (R (R Z4588 u63 63) u100 100) u127 127),(R Z7670 u88 88),Z542⟩,⟨(R u93 Z1489 93),(R Z5599 u102 102),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2326 109),Z6494,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3527,Z7130,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3774,Z7382,(R u65 Z34 65)⟩,⟨Z883,Z4884,Z883,Z883⟩,⟨(R u39 Z1782 39),Z6024,(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R u113 Z2556 113),Z6742,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z255,Z4099,(R (R Z7467 u16 16) u80 80),Z255⟩,⟨Z1140,Z5116,Z1140,Z1140⟩,⟨(R u120 Z2076 120),Z6210,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u120 (R Z2892 u88 88) 120),Z6831,(R u120 (R Z2892 u88 88) 120),(R u120 (R Z2892 u88 88) 120)⟩⟩,⟨⟨Z406,(R (R Z4366 u63 63) u127 127),Z7582,Z406⟩,⟨Z1354,Z5426,Z1354,Z1354⟩,⟨Z2242,Z6378,Z2242,Z2242⟩,⟨(R u124 Z3309 124),Z6983,(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨Z573,Z4656,Z7711,Z573⟩,⟨(R u29 Z1505 29),(R (R Z5642 u63 63) u127 127),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2382,Z6544,Z2382,Z2382⟩,⟨Z3575,(R (R Z7194 u16 16) u80 80),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3854,(R (R Z7415 u16 16) u80 80),(R u65 Z67 65)⟩,⟨(R u20 Z990 20),(R Z4928 u102 102),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1827,Z6066,Z1827,Z1827⟩,⟨(R u113 Z2612 113),Z6773,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4154 u102 102),(R (R Z7488 u16 16) u80 80),(R Z295 u102 102)⟩,⟨Z1167,(R Z5160 u102 102),Z1167,Z1167⟩,⟨Z2144,Z6262,Z2144,Z2144⟩,⟨(R u124 Z2986 124),Z6854,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z478,Z4450,Z7622,Z478⟩,⟨Z1413,(R Z5466 u100 100),Z1413,Z1413⟩,⟨Z2272,Z6418,Z2272,Z2272⟩,⟨Z3339,Z7024,Z3339,Z3339⟩⟩,⟨⟨Z605,Z4738,Z7757,Z605⟩,⟨(R u29 Z1556 29),(R (R Z5746 u63 63) u127 127),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R Z2459 u16 16),Z6584,(R Z2459 u16 16),(R Z2459 u16 16)⟩,⟨Z3635,Z7257,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3991,(R (R (R Z7432 u16 16) u80 80) u88 88),(R u65 Z117 65)⟩,⟨(R u20 Z1006 20),Z4986,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨(R u109 Z1917 109),Z6118,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2720 113),(R Z6794 u88 88),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z343,Z4210,(R Z7511 u88 88),Z343⟩,⟨(R u20 Z1213 20),Z5224,(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨Z2177,(R (R Z6306 u16 16) u80 80),Z2177,Z2177⟩,⟨(R u124 Z3085 124),Z6873,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z504,Z4532,(R Z7649 u88 88),Z504⟩,⟨(R u29 Z1468 29),(R Z5533 u102 102),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2308 45),(R Z6456 u88 88),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3433,(R (R Z7078 u16 16) u80 80),Z3433,Z3433⟩⟩,⟨⟨Z671,(R Z4775 u102 102),Z7818,Z671⟩,⟨Z1645,Z5954,Z1645,Z1645⟩,⟨(R u49 Z2495 49),Z6624,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3680,Z7313,Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3741,Z7353,(R u65 Z21 65)⟩,⟨(R Z772 u80 80),(R (R Z4837 u63 63) u127 127),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1733,Z5996,Z1733,Z1733⟩,⟨(R u49 Z2527 49),Z6720,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),Z4066,(R (R Z7454 u16 16) u80 80),(R (R Z191 u84 84) u100 100)⟩,⟨Z1107,(R Z5063 u100 100),Z1107,Z1107⟩,⟨(R u39 Z2001 39),Z6180,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R u120 Z2871 120),(R Z6819 u88 88),(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨(R Z377 u16 16),Z4326,Z7565,(R Z377 u16 16)⟩,⟨Z1330,(R Z5270 u100 100),Z1330,Z1330⟩,⟨Z2219,(R (R Z6344 u16 16) u80 80),Z2219,Z2219⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6947 u88 88),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z551,(R Z4597 u102 102),(R Z7677 u88 88),Z551⟩,⟨(R u93 Z1493 93),(R (R Z5608 u100 100) u102 102),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2331 45),Z6502,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3534,Z7145,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3810,(R (R Z7400 u16 16) u80 80),(R u1 Z38 1)⟩,⟨Z927,Z4906,Z927,Z927⟩,⟨(R (R Z1812 u100 100) u103 103),Z6032,(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u49 Z2576 49),Z6755,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z263,(R (R Z4119 u63 63) u127 127),(R (R Z7472 u16 16) u80 80),Z263⟩,⟨(R Z1145 u88 88),(R (R Z5126 u63 63) u127 127),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u45 Z2089 45),Z6224,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R u113 Z2928 113),Z6840,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4382 u100 100),Z7590,(R u65 Z441 65)⟩,⟨Z1358,(R Z5434 u102 102),Z1358,Z1358⟩,⟨Z2247,Z6386,Z2247,Z2247⟩,⟨Z3319,Z6991,Z3319,Z3319⟩⟩,⟨⟨Z581,(R (R Z4672 u63 63) u127 127),Z7736,Z581⟩,⟨(R u62 (R u29 Z1509 29) 62),(R Z5711 u100 100),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z6552,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨Z3595,(R (R Z7199 u16 16) u80 80),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3873,(R (R Z7420 u16 16) u80 80),(R u65 Z71 65)⟩,⟨(R u20 Z994 20),(R Z4957 u102 102),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1831,Z6074,Z1831,Z1831⟩,⟨(R u113 Z2616 113),(R (R (R Z6781 u16 16) u80 80) u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z299 u102 102),Z4163,Z7494,(R Z299 u102 102)⟩,⟨(R Z1196 u88 88),(R (R Z5182 u63 63) u127 127),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2151,Z6272,Z2151,Z2151⟩,⟨Z2999,Z6858,Z2999,Z2999⟩⟩,⟨⟨Z489,(R (R Z4467 u63 63) u127 127),(R Z7635 u88 88),Z489⟩,⟨(R u27 (R u20 Z1418 20) 27),(R Z5475 u102 102),(R u27 (R u20 Z1418 20) 27),(R u27 (R u20 Z1418 20) 27)⟩,⟨(R u124 Z2280 124),Z6428,(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨Z3375,(R Z7056 u88 88),Z3375,Z3375⟩⟩,⟨⟨(R Z613 u80 80),Z4744,Z7775,(R Z613 u80 80)⟩,⟨(R u93 Z1581 93),(R (R (R Z5773 u63 63) u100 100) u127 127),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2467,Z6594,Z2467,Z2467⟩,⟨Z3642,(R (R (R Z7295 u16 16) u80 80) u88 88),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4006,(R (R Z7436 u16 16) u80 80),(R u65 Z127 65)⟩,⟨(R u20 Z1010 20),Z5007,(R u20 Z1010 20),(R u20 Z1010 20)⟩,⟨Z1936,Z6126,Z1936,Z1936⟩,⟨(R u62 Z2751 62),Z6800,(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨(R Z350 u103 103),(R Z4215 u100 100),Z7522,(R Z350 u103 103)⟩,⟨(R u29 (R u27 Z1255 27) 29),Z5229,(R u29 (R u27 Z1255 27) 29),(R u29 (R u27 Z1255 27) 29)⟩,⟨Z2184,(R (R Z6312 u16 16) u80 80),Z2184,Z2184⟩,⟨(R u124 Z3089 124),Z6892,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z508,(R (R Z4550 u63 63) u127 127),(R Z7654 u88 88),Z508⟩,⟨(R u29 Z1473 29),(R (R Z5542 u100 100) u102 102),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2314 109),(R Z6464 u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3452,(R Z7083 u88 88),Z3452,Z3452⟩⟩,⟨⟨Z696,Z4799,Z696,Z696⟩,⟨(R (R Z1656 u80 80) u88 88),Z5964,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2507 113),Z6633,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3708,Z7321,Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3760,Z7361,(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4854,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1737,Z6004,Z1737,Z1737⟩,⟨(R u49 Z2531 49),Z6725,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4082 u100 100),(R (R Z7458 u16 16) u80 80),(R u1 Z201 1)⟩,⟨Z1116,Z5088,Z1116,Z1116⟩,⟨(R u39 Z2034 39),Z6192,(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨(R u120 Z2878 120),(R Z6823 u88 88),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨Z383,(R Z4333 u102 102),(R Z7570 u88 88),Z383⟩,⟨Z1341,(R Z5279 u102 102),Z1341,Z1341⟩,⟨Z2224,(R Z6354 u88 88),Z2224,Z2224⟩,⟨(R u62 (R Z3180 u61 61) 62),(R Z6959 u88 88),(R u62 (R Z3180 u61 61) 62),(R u62 (R Z3180 u61 61) 62)⟩⟩,⟨⟨(R Z561 u91 91),(R Z4604 u102 102),Z7689,(R Z561 u91 91)⟩,⟨(R u93 Z1497 93),(R Z5618 u102 102),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u62 (R u45 Z2335 45) 62),Z6518,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3563,Z7180,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3818,(R (R Z7405 u16 16) u80 80),(R u1 Z43 1)⟩,⟨(R Z933 u84 84),(R Z4912 u102 102),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1819,Z6046,Z1819,Z1819⟩,⟨(R u49 Z2586 49),Z6759,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z275,Z4134,(R (R Z7477 u16 16) u80 80),Z275⟩,⟨Z1149,Z5142,Z1149,Z1149⟩,⟨(R u109 Z2115 109),Z6242,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2942,Z6846,Z2942,Z2942⟩⟩,⟨⟨Z459,(R (R Z4419 u63 63) u127 127),Z7604,Z459⟩,⟨(R u27 Z1369 27),(R (R Z5442 u63 63) u127 127),(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨Z2255,(R Z6402 u88 88),Z2255,Z2255⟩,⟨Z3325,Z6995,Z3325,Z3325⟩⟩,⟨⟨(R Z590 u16 16),(R (R Z4691 u63 63) u127 127),Z7743,(R Z590 u16 16)⟩,⟨(R u93 Z1529 93),(R Z5719 u102 102),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2412 109),Z6564,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3615,(R Z7227 u88 88),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3877,(R (R (R Z7424 u16 16) u80 80) u88 88),(R u1 Z91 1)⟩,⟨(R u20 Z998 20),(R (R Z4965 u63 63) u127 127),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1835,Z6084,Z1835,Z1835⟩,⟨(R u124 (R u120 Z2659 120) 124),(R (R Z6785 u16 16) u80 80),(R u124 (R u120 Z2659 120) 124),(R u124 (R u120 Z2659 120) 124)⟩⟩,⟨⟨(R u39 Z310 39),(R (R Z4186 u63 63) u127 127),Z7498,(R u39 Z310 39)⟩,⟨Z1200,Z5211,Z1200,Z1200⟩,⟨Z2158,Z6288,Z2158,Z2158⟩,⟨(R u124 Z3033 124),Z6863,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z496,(R Z4516 u100 100),(R Z7640 u88 88),Z496⟩,⟨Z1425,(R (R Z5493 u63 63) u127 127),Z1425,Z1425⟩,⟨(R Z2290 u100 100),Z6436,(R Z2290 u100 100),(R Z2290 u100 100)⟩,⟨Z3394,(R (R (R Z7070 u16 16) u80 80) u88 88),Z3394,Z3394⟩⟩,⟨⟨(R Z617 u80 80),(R Z4758 u100 100),Z7782,(R Z617 u80 80)⟩,⟨Z1606,(R Z5796 u102 102),Z1606,Z1606⟩,⟨Z2475,Z6606,Z2475,Z2475⟩,⟨Z3653,(R (R Z7299 u16 16) u80 80),Z3653,Z3653⟩⟩⟩,⟨⟨⟨Z141,(R Z4015 u102 102),(R (R Z7442 u16 16) u80 80),Z141⟩,⟨(R u29 Z1044 29),(R (R (R Z5020 u63 63) u100 100) u127 127),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1945,Z6136,Z1945,Z1945⟩,⟨(R u120 Z2773 120),(R Z6806 u88 88),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z354,Z4227,Z7532,Z354⟩,⟨(R Z1304 u91 91),(R Z5237 u100 100),(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨Z2188,(R (R Z6320 u16 16) u80 80),Z2188,Z2188⟩,⟨(R u124 Z3093 124),(R (R Z6932 u16 16) u80 80),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z512,(R (R Z4554 u100 100) u102 102),(R Z7659 u88 88),Z512⟩,⟨(R u29 Z1478 29),(R Z5554 u102 102),(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u109 Z2318 109),(R Z6472 u88 88),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3458,Z7100,Z3458,Z3458⟩⟩,⟨⟨(R Z719 u80 80),(R Z4804 u102 102),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5972 u16 16) u80 80),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2511 113),Z6656,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3715,Z7326,Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3764,Z7371,(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z4867 u63 63) u100 100) u127 127),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1762 u100 100),Z6014,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2552 113),(R Z6736 u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4088 u102 102),(R (R Z7462 u16 16) u80 80),(R u65 Z233 65)⟩,⟨Z1120,(R (R Z5101 u63 63) u127 127),Z1120,Z1120⟩,⟨Z2041,Z6202,Z2041,Z2041⟩,⟨(R u120 (R Z2888 u88 88) 120),(R Z6827 u88 88),(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩⟩,⟨⟨(R Z402 u88 88),Z4343,(R Z7576 u88 88),(R Z402 u88 88)⟩,⟨Z1347,Z5298,Z1347,Z1347⟩,⟨Z2238,Z6362,Z2238,Z2238⟩,⟨Z3264,(R Z6971 u88 88),Z3264,Z3264⟩⟩,⟨⟨Z565,Z4651,Z7697,Z565⟩,⟨(R u29 Z1501 29),Z5632,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u62 (R u45 Z2339 45) 62),Z6536,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨Z3569,(R (R (R Z7190 u16 16) u80 80) u88 88),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3848,(R (R Z7410 u16 16) u80 80),(R u65 Z63 65)⟩,⟨(R (R Z983 u84 84) u91 91),Z4923,(R (R Z983 u84 84) u91 91),(R (R Z983 u84 84) u91 91)⟩,⟨Z1823,(R Z6054 u88 88),Z1823,Z1823⟩,⟨(R u113 Z2602 113),Z6769,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z285,Z4148,(R (R Z7482 u16 16) u80 80),Z285⟩,⟨Z1155,(R Z5150 u100 100),Z1155,Z1155⟩,⟨Z2133,Z6249,Z2133,Z2133⟩,⟨(R u62 Z2965 62),Z6850,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z471,(R Z4434 u102 102),Z7614,Z471⟩,⟨(R u27 Z1382 27),Z5458,(R u27 Z1382 27),(R u27 Z1382 27)⟩,⟨(R Z2267 u60 60),Z6410,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z3331,Z7015,Z3331,Z3331⟩⟩,⟨⟨Z595,(R (R Z4708 u63 63) u127 127),Z7749,Z595⟩,⟨(R Z1552 u126 126),Z5733,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨Z2452,Z6576,Z2452,Z2452⟩,⟨Z3619,Z7239,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z3970 u63 63) u127 127),(R (R (R Z7428 u16 16) u80 80) u88 88),(R u1 Z103 1)⟩,⟨(R u20 Z1002 20),(R (R Z4978 u63 63) u127 127),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1840,Z6106,Z1840,Z1840⟩,⟨(R u113 Z2708 113),(R (R Z6790 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z331,Z4195,(R Z7505 u88 88),Z331⟩,⟨(R u20 Z1206 20),Z5216,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z2166,(R (R Z6300 u16 16) u80 80),Z2166,Z2166⟩,⟨(R u124 Z3081 124),Z6868,(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨Z500,Z4526,(R Z7644 u88 88),Z500⟩,⟨(R u124 Z1452 124),(R Z5512 u102 102),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u45 Z2301 45),Z6445,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3413,(R (R Z7074 u16 16) u80 80),Z3413,Z3413⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4770,Z7801,(R u109 (R u93 Z654 93) 109)⟩,⟨Z1628,Z5838,Z1628,Z1628⟩,⟨(R Z2484 u80 80),Z6614,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3674,(R (R Z7305 u16 16) u80 80),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z4032,(R (R Z7446 u16 16) u80 80),(R u20 Z160 20)⟩,⟨(R u93 Z1076 93),(R (R Z5041 u63 63) u127 127),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1949,Z6148,Z1949,Z1949⟩,⟨(R u39 Z2806 39),Z6810,(R u39 Z2806 39),(R u39 Z2806 39)⟩⟩,⟨⟨Z360,(R (R Z4250 u63 63) u127 127),Z7546,Z360⟩,⟨Z1316,(R (R Z5246 u63 63) u127 127),Z1316,Z1316⟩,⟨Z2197,(R (R Z6328 u16 16) u80 80),Z2197,Z2197⟩,⟨(R u124 Z3097 124),(R (R Z6936 u16 16) u80 80),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R u27 Z520 27),(R Z4564 u100 100),(R Z7666 u88 88),(R u27 Z520 27)⟩,⟨(R u93 Z1485 93),Z5572,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2322 109),(R Z6480 u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3464,(R Z7108 u88 88),Z3464,Z3464⟩⟩,⟨⟨Z724,(R Z4816 u100 100),Z724,Z724⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5980,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2515 113),Z6668,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3721,(R Z7335 u88 88),Z3721,Z3721⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3737,Z7344,(R u1 Z18 1)⟩,⟨Z750,(R Z4829 u102 102),Z750,Z750⟩,⟨Z1723,Z5990,Z1723,Z1723⟩,⟨(R u49 Z2523 49),Z6714,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z188 u84 84),Z4054,(R (R Z7451 u16 16) u80 80),(R Z188 u84 84)⟩,⟨Z1095,Z5059,Z1095,Z1095⟩,⟨(R u39 Z1996 39),Z6164,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u120 Z2867 120),Z6815,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z372,Z4318,Z7552,Z372⟩,⟨Z1327,Z5263,Z1327,Z1327⟩,⟨Z2210,(R (R Z6337 u16 16) u80 80),Z2210,Z2210⟩,⟨(R u124 Z3102 124),(R (R Z6941 u16 16) u80 80),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨Z543,(R Z4594 u102 102),(R Z7671 u88 88),Z543⟩,⟨(R u93 Z1490 93),Z5601,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2328 109),Z6496,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3528,Z7131,Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z35,Z3793,Z7386,Z35⟩,⟨(R u20 Z894 20),(R (R Z4888 u63 63) u127 127),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u39 Z1783 39),Z6026,(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R u113 Z2557 113),Z6744,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z256,Z4102,(R (R Z7468 u16 16) u80 80),Z256⟩,⟨(R Z1142 u88 88),(R Z5117 u100 100),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R (R (R Z2078 u100 100) u102 102) u103 103),Z6212,(R (R (R Z2078 u100 100) u102 102) u103 103),(R (R (R Z2078 u100 100) u102 102) u103 103)⟩,⟨Z2893,Z6832,Z2893,Z2893⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4367 u63 63) u127 127),Z7583,(R u1 Z408 1)⟩,⟨Z1355,(R (R Z5430 u63 63) u127 127),Z1355,Z1355⟩,⟨Z2243,Z6380,Z2243,Z2243⟩,⟨(R u120 Z3310 120),Z6984,(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩,⟨⟨Z574,(R (R Z4669 u63 63) u127 127),Z7733,Z574⟩,⟨(R u29 Z1506 29),(R (R Z5646 u63 63) u127 127),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2383 45),Z6546,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3589,(R (R Z7195 u16 16) u80 80),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3861,(R (R Z7416 u16 16) u80 80),(R u65 Z68 65)⟩,⟨(R u20 Z991 20),Z4931,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1828,Z6068,Z1828,Z1828⟩,⟨(R u113 Z2613 113),Z6778,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z296 u102 102),(R Z4155 u102 102),(R Z7489 u88 88),(R Z296 u102 102)⟩,⟨Z1169,(R (R (R Z5164 u63 63) u102 102) u127 127),Z1169,Z1169⟩,⟨Z2145,Z6264,Z2145,Z2145⟩,⟨(R u124 Z2987 124),Z6855,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z483,Z4451,Z7631,Z483⟩,⟨(R u27 Z1414 27),(R Z5467 u100 100),(R u27 Z1414 27),(R u27 Z1414 27)⟩,⟨(R u124 Z2274 124),Z6420,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3351,Z7026,Z3351,Z3351⟩⟩,⟨⟨Z606,Z4740,Z7769,Z606⟩,⟨(R u29 (R u27 Z1564 27) 29),(R (R Z5754 u100 100) u102 102),(R u29 (R u27 Z1564 27) 29),(R u29 (R u27 Z1564 27) 29)⟩,⟨(R Z2460 u16 16),Z6586,(R Z2460 u16 16),(R Z2460 u16 16)⟩,⟨Z3637,Z7259,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3994,(R (R (R Z7433 u16 16) u80 80) u88 88),(R u65 Z118 65)⟩,⟨(R u20 Z1007 20),(R (R Z4990 u63 63) u127 127),(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨(R (R Z1920 u102 102) u103 103),Z6120,(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,⟨Z2731,Z6795,Z2731,Z2731⟩⟩,⟨⟨Z347,Z4211,Z7516,Z347⟩,⟨Z1215,(R Z5225 u100 100),Z1215,Z1215⟩,⟨Z2180,(R (R Z6308 u16 16) u80 80),Z2180,Z2180⟩,⟨(R u124 Z3086 124),Z6875,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨Z505,Z4534,(R Z7651 u88 88),Z505⟩,⟨(R u29 Z1469 29),Z5535,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2310 45),(R Z6458 u88 88),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3434,(R (R Z7080 u16 16) u80 80),Z3434,Z3434⟩⟩,⟨⟨(R Z693 u16 16),Z4777,Z7821,(R Z693 u16 16)⟩,⟨(R (R Z1653 u80 80) u88 88),Z5956,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2496 49),Z6628,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3682,Z7314,Z3682,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3756,Z7354,(R u65 Z22 65)⟩,⟨(R Z773 u80 80),(R Z4849 u100 100),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1734,Z5998,Z1734,Z1734⟩,⟨(R u49 Z2528 49),Z6721,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R (R Z192 u84 84) u100 100),Z4070,(R (R Z7455 u16 16) u80 80),(R (R Z192 u84 84) u100 100)⟩,⟨Z1108,(R Z5064 u102 102),Z1108,Z1108⟩,⟨Z2030,Z6182,Z2030,Z2030⟩,⟨(R u120 Z2872 120),(R Z6820 u88 88),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R Z378 u16 16),Z4327,(R Z7567 u88 88),(R Z378 u16 16)⟩,⟨Z1333,(R Z5271 u100 100),Z1333,Z1333⟩,⟨Z2220,(R (R Z6346 u16 16) u80 80),Z2220,Z2220⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6952,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z556,(R Z4600 u102 102),(R Z7686 u88 88),Z556⟩,⟨(R u93 Z1494 93),(R Z5610 u100 100),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u62 (R u45 Z2332 45) 62),Z6504,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3536,Z7152,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3813,(R (R Z7402 u16 16) u80 80),(R u1 Z39 1)⟩,⟨(R Z930 u84 84),Z4907,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R (R Z1813 u100 100) u103 103),Z6034,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u49 Z2577 49),Z6756,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z265,(R (R Z4120 u63 63) u127 127),(R (R Z7473 u16 16) u80 80),Z265⟩,⟨Z1146,(R Z5138 u100 100),Z1146,Z1146⟩,⟨(R u45 Z2090 45),(R (R Z6234 u16 16) u80 80),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u113 Z2933 113),Z6841,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4386 u102 102),Z7591,(R u65 Z446 65)⟩,⟨Z1359,Z5436,Z1359,Z1359⟩,⟨Z2249,Z6392,Z2249,Z2249⟩,⟨Z3320,Z6992,Z3320,Z3320⟩⟩,⟨⟨Z585,Z4676,Z7740,Z585⟩,⟨(R u62 (R u29 Z1510 29) 62),(R Z5712 u100 100),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u45 Z2395 45),Z6554,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3596,(R (R Z7200 u16 16) u80 80),Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z88,Z3874,(R (R Z7421 u16 16) u80 80),Z88⟩,⟨(R u20 Z995 20),Z4959,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1832,Z6078,Z1832,Z1832⟩,⟨(R u113 Z2617 113),(R (R Z6782 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z300,Z4164,Z7495,Z300⟩,⟨(R Z1197 u88 88),(R (R Z5186 u63 63) u127 127),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2152,Z6278,Z2152,Z2152⟩,⟨(R u27 Z3019 27),Z6860,(R u27 Z3019 27),(R u27 Z3019 27)⟩⟩,⟨⟨Z491,(R (R Z4468 u63 63) u127 127),(R Z7636 u88 88),Z491⟩,⟨(R u27 Z1419 27),(R Z5476 u102 102),(R u27 Z1419 27),(R u27 Z1419 27)⟩,⟨Z2281,Z6430,Z2281,Z2281⟩,⟨Z3378,Z7064,Z3378,Z3378⟩⟩,⟨⟨(R Z614 u80 80),(R (R Z4750 u63 63) u127 127),Z7776,(R Z614 u80 80)⟩,⟨(R u93 Z1582 93),(R Z5774 u100 100),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2469,Z6596,Z2469,Z2469⟩,⟨Z3644,(R (R Z7296 u16 16) u80 80),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4007,(R (R Z7437 u16 16) u80 80),(R u65 Z128 65)⟩,⟨(R u20 Z1013 20),(R (R Z5011 u63 63) u127 127),(R u20 Z1013 20),(R u20 Z1013 20)⟩,⟨Z1937,Z6128,Z1937,Z1937⟩,⟨(R u62 Z2754 62),Z6801,(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨(R Z351 u103 103),(R Z4218 u102 102),Z7524,(R Z351 u103 103)⟩,⟨(R u93 Z1286 93),Z5230,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2185,(R (R Z6314 u16 16) u80 80),Z2185,Z2185⟩,⟨(R u124 Z3090 124),Z6894,(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨Z509,(R (R Z4551 u63 63) u127 127),(R Z7655 u88 88),Z509⟩,⟨(R u29 Z1474 29),(R Z5544 u100 100),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2315 109),(R Z6466 u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3454,Z7088,Z3454,Z3454⟩⟩,⟨⟨Z714,Z4800,Z714,Z714⟩,⟨(R (R Z1657 u80 80) u88 88),Z5966,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2508 113),Z6636,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3710,Z7323,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3761,Z7362,(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4858 u63 63) u127 127),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1759 u100 100) u102 102),Z6006,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u49 Z2532 49),(R (R Z6733 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4083 u100 100),(R (R Z7459 u16 16) u80 80),(R u65 Z221 65)⟩,⟨Z1117,Z5091,Z1117,Z1117⟩,⟨(R u39 Z2035 39),Z6196,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u120 Z2880 120),(R Z6824 u88 88),(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨Z386,(R Z4334 u102 102),(R Z7571 u88 88),Z386⟩,⟨Z1344,(R Z5280 u102 102),Z1344,Z1344⟩,⟨Z2235,(R Z6356 u88 88),Z2235,Z2235⟩,⟨(R u62 (R Z3181 u61 61) 62),Z6960,(R u62 (R Z3181 u61 61) 62),(R u62 (R Z3181 u61 61) 62)⟩⟩,⟨⟨(R Z562 u91 91),(R (R (R Z4618 u63 63) u102 102) u127 127),Z7690,(R Z562 u91 91)⟩,⟨(R u93 Z1498 93),(R Z5619 u102 102),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2336 45),Z6520,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3564,Z7181,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3823,(R (R Z7406 u16 16) u80 80),(R u1 Z44 1)⟩,⟨Z936,Z4915,Z936,Z936⟩,⟨Z1820,Z6048,Z1820,Z1820⟩,⟨(R u49 Z2587 49),(R (R Z6764 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z276,Z4138,(R (R Z7478 u16 16) u80 80),Z276⟩,⟨Z1151,Z5143,Z1151,Z1151⟩,⟨(R u109 Z2116 109),Z6244,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2946,Z6847,Z2946,Z2946⟩⟩,⟨⟨Z460,Z4426,Z7605,Z460⟩,⟨(R u27 Z1370 27),(R Z5454 u100 100),(R u27 Z1370 27),(R u27 Z1370 27)⟩,⟨Z2257,(R Z6404 u88 88),Z2257,Z2257⟩,⟨Z3326,Z7001,Z3326,Z3326⟩⟩,⟨⟨(R Z591 u16 16),(R (R Z4692 u63 63) u127 127),Z7746,(R Z591 u16 16)⟩,⟨(R u93 Z1531 93),(R Z5720 u102 102),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2421 109),Z6570,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3616,(R Z7231 u88 88),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3878,(R (R (R Z7425 u16 16) u80 80) u88 88),(R u1 Z92 1)⟩,⟨(R u20 Z999 20),Z4968,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1836,Z6086,Z1836,Z1836⟩,⟨(R u124 (R u120 Z2665 120) 124),(R (R Z6786 u16 16) u80 80),(R u124 (R u120 Z2665 120) 124),(R u124 (R u120 Z2665 120) 124)⟩⟩,⟨⟨(R u39 Z320 39),(R (R Z4187 u63 63) u127 127),Z7500,(R u39 Z320 39)⟩,⟨(R u20 Z1202 20),(R Z5212 u100 100),(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z2159,(R (R Z6294 u16 16) u80 80),Z2159,Z2159⟩,⟨(R (R Z3051 u91 91) u127 127),Z6864,(R (R Z3051 u91 91) u127 127),(R (R Z3051 u91 91) u127 127)⟩⟩,⟨⟨Z497,(R Z4518 u102 102),(R Z7641 u88 88),Z497⟩,⟨(R u20 Z1427 20),Z5494,(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R u45 Z2297 45),Z6438,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3395,(R (R Z7071 u16 16) u80 80),Z3395,Z3395⟩⟩,⟨⟨Z618,Z4761,Z7785,Z618⟩,⟨Z1617,(R (R (R Z5801 u63 63) u102 102) u127 127),Z1617,Z1617⟩,⟨Z2478,Z6608,Z2478,Z2478⟩,⟨Z3656,(R (R Z7300 u16 16) u80 80),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u20 Z149 20),Z4022,(R (R Z7443 u16 16) u80 80),(R u20 Z149 20)⟩,⟨(R u29 Z1056 29),(R Z5023 u102 102),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1946,Z6138,Z1946,Z1946⟩,⟨(R (R Z2785 u102 102) u126 126),Z6807,(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨Z356,Z4230,Z7533,Z356⟩,⟨Z1307,(R Z5238 u102 102),Z1307,Z1307⟩,⟨Z2189,(R (R Z6322 u16 16) u80 80),Z2189,Z2189⟩,⟨(R u124 Z3094 124),(R (R Z6933 u16 16) u80 80),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R u27 Z515 27),(R (R Z4556 u100 100) u102 102),(R Z7660 u88 88),(R u27 Z515 27)⟩,⟨(R u29 Z1480 29),(R (R (R Z5558 u63 63) u102 102) u127 127),(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨(R u109 Z2319 109),(R Z6474 u88 88),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3460,Z7101,Z3460,Z3460⟩⟩,⟨⟨(R Z720 u80 80),Z4806,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5974,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2512 113),Z6658,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3716,Z7328,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3765,Z7377,(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4869 u102 102),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1763 u102 102),Z6016,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2553 113),Z6738,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z244,Z4094,(R (R Z7463 u16 16) u80 80),Z244⟩,⟨Z1121,Z5104,Z1121,Z1121⟩,⟨Z2043,Z6204,Z2043,Z2043⟩,⟨(R u120 (R Z2889 u88 88) 120),(R Z6828 u88 88),(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z4344,(R Z7577 u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1348,(R (R Z5302 u63 63) u127 127),Z1348,Z1348⟩,⟨Z2239,Z6366,Z2239,Z2239⟩,⟨(R u62 Z3280 62),(R Z6975 u88 88),(R u62 Z3280 62),(R u62 Z3280 62)⟩⟩,⟨⟨Z567,Z4652,Z7699,Z567⟩,⟨(R u29 Z1502 29),Z5633,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2356 109),Z6538,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3570,(R (R Z7191 u16 16) u80 80),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3849,(R (R (R Z7411 u16 16) u80 80) u88 88),(R u65 Z64 65)⟩,⟨(R (R Z984 u84 84) u91 91),Z4924,(R (R Z984 u84 84) u91 91),(R (R Z984 u84 84) u91 91)⟩,⟨Z1824,(R Z6056 u88 88),Z1824,Z1824⟩,⟨(R u113 Z2603 113),Z6770,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z287,(R Z4150 u100 100),(R (R Z7484 u16 16) u80 80),Z287⟩,⟨Z1158,(R (R (R Z5156 u63 63) u100 100) u127 127),Z1158,Z1158⟩,⟨Z2136,Z6256,Z2136,Z2136⟩,⟨(R Z2970 u60 60),Z6851,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z472,(R Z4435 u102 102),Z7617,Z472⟩,⟨(R u27 Z1383 27),Z5459,(R u27 Z1383 27),(R u27 Z1383 27)⟩,⟨(R Z2268 u60 60),Z6412,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨Z3333,Z7016,Z3333,Z3333⟩⟩,⟨⟨Z599,Z4733,Z7750,Z599⟩,⟨Z1553,(R (R Z5737 u63 63) u127 127),Z1553,Z1553⟩,⟨Z2456,Z6578,Z2456,Z2456⟩,⟨Z3620,Z7240,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3974,(R (R (R Z7429 u16 16) u80 80) u88 88),(R u1 Z104 1)⟩,⟨(R u20 Z1003 20),Z4980,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1843,Z6108,Z1843,Z1843⟩,⟨(R u113 Z2713 113),(R (R Z6791 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z332,Z4196,(R Z7506 u88 88),Z332⟩,⟨(R u20 Z1207 20),Z5217,(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨Z2171,(R (R (R Z6301 u16 16) u80 80) u88 88),Z2171,Z2171⟩,⟨(R u124 Z3082 124),Z6869,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z501,Z4527,(R Z7645 u88 88),Z501⟩,⟨(R u124 Z1455 124),Z5516,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u45 Z2302 45),(R Z6450 u88 88),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3417,(R (R Z7075 u16 16) u80 80),Z3417,Z3417⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4771,Z7802,(R u109 (R u93 Z660 93) 109)⟩,⟨(R Z1629 u16 16),(R (R Z5842 u63 63) u127 127),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R Z2485 u80 80),Z6616,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3675,(R (R Z7306 u16 16) u80 80),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),(R (R Z4046 u63 63) u127 127),(R (R Z7447 u16 16) u80 80),(R u20 Z161 20)⟩,⟨(R u93 Z1077 93),Z5042,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1950,Z6152,Z1950,Z1950⟩,⟨(R (R Z2809 u56 56) u63 63),Z6811,(R (R Z2809 u56 56) u63 63),(R (R Z2809 u56 56) u63 63)⟩⟩,⟨⟨Z363,(R (R Z4251 u63 63) u127 127),Z7547,Z363⟩,⟨Z1317,(R Z5258 u100 100),Z1317,Z1317⟩,⟨Z2198,(R (R Z6330 u16 16) u80 80),Z2198,Z2198⟩,⟨(R u124 Z3098 124),(R (R Z6937 u16 16) u80 80),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u27 Z522 27),(R (R (R Z4585 u63 63) u100 100) u127 127),(R Z7667 u88 88),(R u27 Z522 27)⟩,⟨(R u93 Z1486 93),(R (R Z5576 u63 63) u127 127),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2323 109),(R Z6482 u88 88),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3465,(R Z7111 u88 88),Z3465,Z3465⟩⟩,⟨⟨(R Z745 u16 16),Z4821,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5982 u88 88),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2516 113),Z6672,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3726,(R Z7336 u88 88),Z3726,Z3726⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36486 ok36486)
