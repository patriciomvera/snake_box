import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1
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
private def s32307 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375457) (lf 57349) (lf 57349)) (node (lf 1288046537603203086) (lf 8264952072126085890064) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 1614019) (lf 1130534357481406472) (lf 1614019) (lf 1614019)) (node (lf 1892455) (lf 7231871349203642138632) (lf 1892455) (lf 1892455))) (node (node (lf 22541666164743) (lf 963849490866397200) (lf 22541666164743) (lf 22541666164743)) (node (lf 57727112241161) (lf 8855401009271242670104) (lf 57727112241161) (lf 57727112241161)) (node (lf 12249124504285601153036) (lf 1130512368053829652) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 7449927727) (lf 127553281785876) (lf 7449927727) (lf 7449927727))) (node (node (lf 774704907479523460) (lf 1080971123556745246) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 61026049810471) (lf 7379481342685233922078) (lf 61026049810471) (lf 61026049810471)) (node (lf 135804116066455) (lf 1130512369261789222) (lf 135804116066455) (lf 135804116066455)) (node (lf 2072827) (lf 16510681192) (lf 2072827) (lf 2072827))) (node (node (lf 47830433718279) (lf 131954482479180) (lf 47830433718279) (lf 47830433718279)) (node (lf 466997) (lf 1135001672419475500) (lf 466997) (lf 466997)) (node (lf 794719) (lf 1130534363923857512) (lf 794719) (lf 794719)) (node (lf 3440927) (lf 1153052359779008582) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1597587) (lf 3195245) (lf 1597587) (lf 1597587)) (node (lf 1400995) (lf 6420169582758764707864) (lf 1400995) (lf 1400995)) (node (lf 12027736550504384708614) (lf 828747552983023628) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15503777959) (lf 8707754990291166740488) (lf 15503777959) (lf 15503777959))) (node (node (lf 84122371432581) (lf 878297595049787416) (lf 84122371432581) (lf 84122371432581)) (node (lf 128104447402121) (lf 7379454319987958022172) (lf 128104447402121) (lf 128104447402121)) (node (lf 1071978770662473870) (lf 1130537656955863062) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 132507192107241) (lf 140753998364694) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 11745353871) (lf 783720897659125804) (lf 11745353871) (lf 11745353871)) (node (lf 7583670289) (lf 1134993975838081054) (lf 7583670289) (lf 7583670289)) (node (lf 12691792317210438467608) (lf 1130512370469748792) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3129438) (lf 8560118002699601379364) (lf 3129438) (lf 3129438))) (node (node (lf 1253401) (lf 6346364587667236257808) (lf 1253401) (lf 1253401)) (node (lf 1564861) (lf 900818886621462580) (lf 1564861) (lf 1564861)) (node (lf 193520556818520) (lf 140754334629998) (lf 193520556818520) (lf 193520556818520)) (lf 3375405))) (node (node (node (lf 11074084997) (lf 3219847) (lf 11074084997) (lf 11074084997)) (node (lf 6641602578041397330052) (lf 6346436649659320827928) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 57729259970569) (lf 698139315632504846) (lf 57729259970569) (lf 57729259970569)) (node (lf 1080992019110232232) (lf 6789041407241773760524) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 1006739467) (lf 878288799225069596) (lf 1006739467) (lf 1006739467)) (node (lf 11745468587) (lf 9297942725255005323292) (lf 11745468587) (lf 11745468587)) (node (lf 16309215443) (lf 16846225512) (lf 16309215443) (lf 16309215443)) (node (lf 16577880243) (lf 16510140454) (lf 16577880243) (lf 16577880243))) (node (node (lf 10134659219) (lf 900827139535339566) (lf 10134659219) (lf 10134659219)) (node (lf 64325255864357) (lf 9297942731852075089960) (lf 64325255864357) (lf 64325255864357)) (node (lf 614427) (lf 1130533261996294212) (lf 614427) (lf 614427)) (node (lf 3416479) (lf 8707745999584586399782) (lf 3416479) (lf 3416479))) (node (node (lf 101715094462601) (lf 8855139796094808195088) (lf 101715094462601) (lf 101715094462601)) (node (lf 1548349) (lf 9298167929425630068808) (lf 1548349) (lf 1548349)) (node (lf 1876163) (lf 9002650693891923230728) (lf 1876163) (lf 1876163)) (lf 3391803))) (node (node (node (lf 4764852231) (lf 13086851107) (lf 4764852231) (lf 4764852231)) (node (lf 127005338427527) (lf 8855220865286147522584) (lf 127005338427527) (lf 127005338427527)) (node (lf 119310502109321) (lf 1044920335231418382) (lf 119310502109321) (lf 119310502109321)) (node (lf 139104396091627) (lf 90169483231246) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 24740957888517) (lf 1080971123422527516) (lf 24740957888517) (lf 24740957888517)) (node (lf 130303739125901) (lf 9298167905236374257692) (lf 130303739125901) (lf 130303739125901)) (node (lf 1098997070428668052) (lf 891802896575283236) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 135805928259798) (lf 16510386244) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 10537312403) (lf 109956263641155) (lf 10537312403) (lf 10537312403)) (node (lf 134702591025301) (lf 6641611587432091074604) (lf 134702591025301) (lf 134702591025301)) (node (lf 9224371956932425629850) (lf 1130534361642156102) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3244303) (lf 7969885260326791331908) (lf 3244303) (lf 3244303))) (node (node (lf 1286299) (lf 7895963147455695224848) (lf 1286299) (lf 1286299)) (node (lf 16980091037) (lf 1130493675550572552) (lf 16980091037) (lf 16980091037)) (node (lf 7047258149) (lf 108860778528776) (lf 7047258149) (lf 7047258149)) (lf 3342663)))) (node (node (node (node (lf 1106053) (lf 3490145) (lf 1106053) (lf 1106053)) (node (lf 105014031999119) (lf 8265042144118633463824) (lf 105014031999119) (lf 105014031999119)) (node (lf 1613893) (lf 138005219180552) (lf 1613893) (lf 1613893)) (node (lf 7449927751) (lf 8707610875103090622472) (lf 7449927751) (lf 7449927751))) (node (node (lf 79790579942186610048679940) (lf 1080943082922860560) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 31338833158153) (lf 6198817663272125448220) (lf 31338833158153) (lf 31338833158153)) (node (lf 1958091) (lf 1130533258775068692) (lf 1958091) (lf 1958091)) (node (lf 16175194343) (lf 9002758786880050085908) (lf 16175194343) (lf 16175194343))) (node (node (lf 9961448974183116652550) (lf 783718705078321192) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 1071961176664260774) (lf 7379508364282998194206) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 9076770979996205891734) (lf 1130531060959739942) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1711436585663037532) (lf 16510713964) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 5838725143) (lf 1008923977362178134) (lf 5838725143) (lf 5838725143)) (node (lf 3825639465) (lf 810743595539005486) (lf 3825639465) (lf 3825639465)) (node (lf 778271) (lf 138005219967080) (lf 778271) (lf 778271)) (node (lf 3178789) (lf 1153052360986968152) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1409359877) (lf 3244399) (lf 1409359877) (lf 1409359877)) (node (lf 29140078338053) (lf 8264843990133075312664) (lf 29140078338053) (lf 29140078338053)) (node (lf 14430036103) (lf 1130512367516958732) (lf 14430036103) (lf 14430036103)) (node (lf 7584161833) (lf 1153030365385375752) (lf 7584161833) (lf 7584161833))) (node (node (lf 110512261111941) (lf 83567984271384) (lf 110512261111941) (lf 110512261111941)) (node (lf 128105521160329) (lf 9297915703657241051164) (lf 128105521160329) (lf 128105521160329)) (node (lf 1974497) (lf 11141341222) (lf 1974497) (lf 1974497)) (node (lf 16175194345) (lf 108862657576996) (lf 16175194345) (lf 16175194345))) (node (node (lf 1140973581) (lf 900827139401121836) (lf 1140973581) (lf 1140973581)) (node (lf 11216124825265393434640) (lf 9298239963929923944478) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 123709622509721) (lf 1130533261190987832) (lf 123709622509721) (lf 123709622509721)) (node (lf 17249050849) (lf 9002902910864219226148) (lf 17249050849) (lf 17249050849))) (node (node (lf 31337759301641) (lf 684626313297985552) (lf 31337759301641) (lf 31337759301641)) (node (lf 2056381) (lf 1008905279020564532) (lf 2056381) (lf 2056381)) (node (lf 15101305049) (lf 6124949611188743929864) (lf 15101305049) (lf 15101305049)) (lf 3244337))) (node (node (node (lf 13221601413) (lf 3441021) (lf 13221601413) (lf 13221601413)) (node (lf 8412526040113556504708) (lf 8264898033328603856920) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 128106595147973) (lf 16845488142) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040960235) (lf 127552744914956) (lf 16040960235) (lf 16040960235))) (node (node (lf 13624254603) (lf 878296495806578716) (lf 13624254603) (lf 13624254603)) (node (lf 15772016811) (lf 8855247889082935050268) (lf 15772016811) (lf 15772016811)) (node (lf 14161584277) (lf 15973179502) (lf 14161584277) (lf 14161584277)) (node (lf 8389566579) (lf 118759604551736) (lf 8389566579) (lf 8389566579))) (node (node (lf 7748434236364146507923) (lf 107214061273134) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93091568025198314593337380) (lf 7896107275837910876200) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1810635) (lf 1130537660042870852) (lf 1810635) (lf 1810635)) (node (lf 3514795) (lf 7969885243834116915238) (lf 3514795) (lf 3514795))) (node (node (lf 119307280490633) (lf 6420178585559972954128) (lf 119307280490633) (lf 119307280490633)) (node (lf 4094009373) (lf 1135030259721961548) (lf 4094009373) (lf 4094009373)) (node (lf 1892547) (lf 7305577260705321746440) (lf 1892547) (lf 1892547)) (lf 3350935))) (node (node (node (lf 9597689991) (lf 702640711203520528) (lf 9597689991) (lf 9597689991)) (node (lf 1035920284480454790) (lf 8855247886883911794712) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 15638012041) (lf 1130534357884059662) (lf 15638012041) (lf 15638012041)) (node (lf 132507057823917) (lf 118756785979406) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 81000834017446539126980612) (lf 878297595452440606) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1062952877763674276) (lf 6641584558137745408030) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 48934106488855) (lf 1044925283906158628) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577773782) (lf 129755660517446) (lf 16577773782) (lf 16577773782))) (node (node (lf 10537345173) (lf 1008916274136809539) (lf 10537345173) (lf 10537345173)) (node (lf 9002857885867424759956) (lf 8855220876281263800364) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6510321693) (lf 138005219688518) (lf 6510321693) (lf 6510321693)) (node (lf 3277077) (lf 1153040265016705092) (lf 3277077) (lf 3277077))) (node (node (lf 1286173) (lf 6420241635954756255760) (lf 1286173) (lf 1286173)) (node (lf 17248542905) (lf 1130504670667014152) (lf 17248542905) (lf 17248542905)) (node (lf 7852564517) (lf 130851011411976) (lf 7852564517) (lf 7852564517)) (lf 3490125)))) (node (node (node (node (lf 1597573) (lf 3260771) (lf 1597573) (lf 1597573)) (node (lf 999903581552459918) (lf 1080943082922934288) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 11953940561512599404548) (lf 698139315498287116) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16577798375) (lf 7231952413996934955016) (lf 16577798375) (lf 16577798375))) (node (node (lf 79791760605869320014209030) (lf 702645109250031640) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 7046897705) (lf 7379409283991684235292) (lf 7046897705) (lf 7046897705)) (node (lf 1630351) (lf 882790749182656534) (lf 1630351) (lf 1630351)) (node (lf 16040911023) (lf 91269531746326) (lf 16040911023) (lf 16040911023))) (node (node (lf 9731956871) (lf 92369916100648) (lf 9731956871) (lf 9731956871)) (node (lf 3154485289) (lf 9297969747952281223198) (lf 3154485289) (lf 3154485289)) (node (lf 6510288983) (lf 1130534359494672422) (lf 6510288983) (lf 6510288983)) (node (lf 14020088509751603462204) (lf 16510779508) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 118208171532435) (lf 1080987068958376032) (lf 118208171532435) (lf 118208171532435)) (node (lf 12416622745) (lf 8855337970971087274030) (lf 12416622745) (lf 12416622745)) (node (lf 1827031) (lf 1130534364192292972) (lf 1827031) (lf 1827031)) (lf 3309861))) (node (node (node (lf 2483134469) (lf 3457393) (lf 2483134469) (lf 2483134469)) (node (lf 88255274414891845003001860) (lf 6346391613663047041048) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 48933166964805) (lf 1130531059214909452) (lf 48933166964805) (lf 48933166964805)) (node (lf 128108608430249) (lf 1153040260990173192) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 110512261243017) (lf 963877532842246168) (lf 110512261243017) (lf 110512261243017)) (node (lf 1044936279962468488) (lf 8264916049926136627228) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 15101141137) (lf 13154607172) (lf 15101141137) (lf 15101141137)) (node (lf 17248952557) (lf 16510124068) (lf 17248952557) (lf 17248952557))) (node (node (lf 79724190736521) (lf 963864884029186092) (lf 79724190736521) (lf 79724190736521)) (node (lf 7717953587) (lf 8264916056523206393896) (lf 7717953587) (lf 7717953587)) (node (lf 14564270233) (lf 138005219573816) (lf 14564270233) (lf 14564270233)) (node (lf 3187075) (lf 1153040262869221412) (lf 3187075) (lf 3187075))) (node (node (lf 48932092846089) (lf 5829873768000938803216) (lf 48932092846089) (lf 48932092846089)) (node (lf 2056383) (lf 8855446060660679245876) (lf 2056383) (lf 2056383)) (node (lf 843877) (lf 5460875831733246869512) (lf 843877) (lf 843877)) (lf 3391797))) (node (node (node (lf 7231862348606289805445) (lf 3359103) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 6912548903) (lf 774702703892070424) (lf 6912548903) (lf 6912548903)) (node (lf 13490512009) (lf 828747553117241358) (lf 13490512009) (lf 13490512009)) (node (lf 1941613) (lf 6789140486433576091660) (lf 1941613) (lf 1941613))) (node (node (lf 7453250302387237781643) (lf 900805692213452828) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7315234859) (lf 8855337961075482624028) (lf 7315234859) (lf 7315234859)) (node (lf 16443449541) (lf 2056438) (lf 16443449541) (lf 16443449541)) (node (lf 7852564533) (lf 16510287928) (lf 7852564533) (lf 7852564533))) (node (node (lf 15944596496389) (lf 1135014320159031342) (lf 15944596496389) (lf 15944596496389)) (node (lf 101716973740197) (lf 963862685006004264) (lf 101716973740197) (lf 101716973740197)) (node (lf 1827019) (lf 140754334285892) (lf 1827019) (lf 1827019)) (node (lf 3227913) (lf 1153040263003439142) (lf 3227913) (lf 3227913))) (node (node (lf 972861642219094152) (lf 8264852992934283558928) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1548461) (lf 9298240000213807661152) (lf 1548461) (lf 1548461)) (node (lf 1925283) (lf 6124994647185017716744) (lf 1925283) (lf 1925283)) (lf 3227973))) (node (node (node (lf 10134610055) (lf 774708755769425936) (lf 10134610055) (lf 10134610055)) (node (lf 31338833174565) (lf 8265042148516679974936) (lf 31338833174565) (lf 31338833174565)) (node (lf 1925323) (lf 698140415546802196) (lf 1925323) (lf 1925323)) (node (lf 9298240007368016167084) (lf 134149948997646) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 86321394720901) (lf 86866519416862) (lf 86321394720901) (lf 86321394720901)) (node (lf 1062952877763625100) (lf 8855193846986918133790) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 119311441748167) (lf 1098968479434702884) (lf 119311441748167) (lf 119311441748167)) (node (lf 7852466233) (lf 127557845188696) (lf 7852466233) (lf 7852466233))) (node (node (lf 12147990677) (lf 1135017065582231619) (lf 12147990677) (lf 12147990677)) (node (lf 3825524759) (lf 8855247897879028072492) (lf 3825524759) (lf 3825524759)) (node (lf 1843421) (lf 1130533263338471512) (lf 1843421) (lf 1843421)) (node (lf 3375389) (lf 8560262136579375169606) (lf 3375389) (lf 3375389))) (node (node (lf 10478164998020038606860) (lf 8855211853688846254096) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 17181425852) (lf 1130512367248523272) (lf 17181425852) (lf 17181425852)) (node (lf 15638241477) (lf 6125057697579801018376) (lf 15638241477) (lf 15638241477)) (lf 3490135)))) (node (node (node (node (lf 1597575) (lf 3211625) (lf 1597575) (lf 1597575)) (node (lf 352291) (lf 9298167898639304491024) (lf 352291) (lf 352291)) (node (lf 12027736550504451858498) (lf 738675560435449868) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 16040911047) (lf 8560172030501967134728) (lf 16040911047) (lf 16040911047))) (node (node (lf 110510650499207) (lf 774702701744513048) (lf 110510650499207) (lf 110510650499207)) (node (lf 92919941079177) (lf 9297870667660967264284) (lf 92919941079177) (lf 92919941079177)) (node (lf 13624729743) (lf 972862741730230294) (lf 13624729743) (lf 13624729743)) (node (lf 7584211053) (lf 130851950936086) (lf 7584211053) (lf 7584211053))) (node (node (lf 10671480971) (lf 1080971124227833896) (lf 10671480971) (lf 10671480971)) (node (lf 7583686697) (lf 8855337962174994251806) (lf 7583686697) (lf 7583686697)) (node (lf 6510288969) (lf 140754334040102) (lf 6510288969) (lf 6510288969)) (node (lf 9445872513900345000124) (lf 8560036937906308562980) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 963857191877664914) (lf 1135039060579942512) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 499763) (lf 1135002771931103278) (lf 499763) (lf 499763)) (node (lf 1585320401457348696) (lf 1099009161364930670) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3227943))) (node (node (node (lf 4630814725) (lf 3424633) (lf 4630814725) (lf 4630814725)) (node (lf 125905692598437) (lf 711652309108768792) (lf 125905692598437) (lf 125905692598437)) (node (lf 48933166964745) (lf 1130534357749841932) (lf 48933166964745) (lf 48933166964745)) (node (lf 1080992019110461640) (lf 9003083039456151584776) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 7379454317793297612932) (lf 1080971123154092056) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 3020251147) (lf 783712102170083356) (lf 3020251147) (lf 3020251147)) (node (lf 5839151123) (lf 16845946950) (lf 5839151123) (lf 5839151123)) (node (lf 7852679251) (lf 108862791794726) (lf 7852679251) (lf 7852679251))) (node (node (lf 79724123619464) (lf 1008913530458210348) (lf 79724123619464) (lf 79724123619464)) (node (lf 16308920467) (lf 7379481348182792060968) (lf 16308920467) (lf 16308920467)) (node (lf 761931) (lf 1130522266879852612) (lf 761931) (lf 761931)) (node (lf 3260675) (lf 8560118003799113007142) (lf 3260675) (lf 3260675))) (node (node (lf 10330573028832560971784) (lf 6641530507245635469328) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1400987) (lf 1080973869248512072) (lf 1400987) (lf 1400987)) (node (lf 106994141370981130044981282) (lf 6124958618387998687240) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3408183))) (node (node (node (lf 2617319431) (lf 3473791) (lf 2617319431) (lf 2617319431)) (node (lf 88859811084653856798556166) (lf 6641611576436974796824) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14564270277) (lf 891797947900542990) (lf 14564270277) (lf 14564270277)) (node (lf 62129722466349) (lf 1153052355886694412) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 15944059559941) (lf 963856087936163868) (lf 15944059559941) (lf 15944059559941)) (node (lf 59926403915789) (lf 1080949679992700956) (lf 59926403915789) (lf 59926403915789)) (node (lf 16443285653) (lf 747687708499165220) (lf 16443285653) (lf 16443285653)) (node (lf 16980549861) (lf 127556503011396) (lf 16980549861) (lf 16980549861))) (node (node (lf 10182836929063844724740) (lf 1008905279020367907) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 103916265447589) (lf 8265105207707556298792) (lf 103916265447589) (lf 103916265447589)) (node (lf 2056403) (lf 1130531063107223622) (lf 2056403) (lf 2056403)) (node (lf 3195149) (lf 1108019659892752422) (lf 3195149) (lf 3195149))) (node (node (lf 972878684850651272) (lf 6420223621556246741008) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 12685058205) (lf 698139315229851656) (lf 12685058205) (lf 12685058205)) (node (lf 1876069) (lf 90169080578056) (lf 1876069) (lf 1876069)) (lf 3162439))) (node (node (node (lf 13355901063) (lf 900799095143686160) (lf 13355901063) (lf 13355901063)) (node (lf 2751782921) (lf 1008889885857775640) (lf 2751782921) (lf 2751782921)) (node (lf 59929625468941) (lf 1130504671472320532) (lf 59929625468941) (lf 59929625468941)) (node (lf 1135039063399366828) (lf 1107994369514323982) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 702640716170477700) (lf 1008893184392323102) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 3154436111) (lf 7379472335485979164702) (lf 3154436111) (lf 3154436111)) (node (lf 119311441649815) (lf 1130504672680280102) (lf 119311441649815) (lf 119311441649815)) (node (lf 206715971371064) (lf 17181638744) (lf 206715971371064) (lf 206715971371064))) (node (node (lf 1677910035) (lf 123156241842252) (lf 1677910035) (lf 1677910035)) (node (lf 170428060712982) (lf 8855337969871575646252) (lf 170428060712982) (lf 170428060712982)) (node (lf 1810589) (lf 138005219835992) (lf 1810589) (lf 1810589)) (node (lf 3490077) (lf 1153040265150922822) (lf 3490077) (lf 3490077))) (node (node (lf 990895282651873428) (lf 7895990169053459496976) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 565315) (lf 1130531058946473992) (lf 565315) (lf 565315)) (node (lf 15906676901) (lf 8781388844198808289288) (lf 15906676901) (lf 15906676901)) (lf 3440987))))) (node (node (node (node (node (lf 90117) (lf 3408225) (lf 90117) (lf 90117)) (node (lf 10551960965571011592206) (lf 8855247882485865283600) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1630403) (lf 1098963530357309448) (lf 1630403) (lf 1630403)) (node (lf 7449944167) (lf 7305658325498614562824) (lf 7449944167) (lf 7449944167))) (node (node (lf 40133315338245) (lf 1008885487810928656) (lf 40133315338245) (lf 40133315338245)) (node (lf 3825541157) (lf 8855446045267516456984) (lf 3825541157) (lf 3825541157)) (node (lf 100344827939107644646129676) (lf 1130522263658627092) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 13503521126143666995246) (lf 129752305074196) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 1171471) (lf 1134993975838007326) (lf 1171471) (lf 1171471)) (node (lf 61026049777679) (lf 783713201681711134) (lf 61026049777679) (lf 61026049777679)) (node (lf 9076798002144061571270) (lf 972868789379727398) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2056435) (lf 17181769832) (lf 2056435) (lf 2056435))) (node (node (lf 5838675991) (lf 138546787221571) (lf 5838675991) (lf 5838675991)) (node (lf 3825541145) (lf 8265105209906579554348) (lf 3825541145) (lf 3825541145)) (node (lf 6510338079) (lf 1099005862830047336) (lf 6510338079) (lf 6510338079)) (node (lf 3473695) (lf 1108019662040236102) (lf 3473695) (lf 3473695)))) (node (node (node (lf 7158066364012550996100) (lf 3244397) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1466531) (lf 6641530511643681980440) (lf 1466531) (lf 1466531)) (node (lf 14430052551) (lf 882790748511567884) (lf 14430052551) (lf 14430052551)) (node (lf 9076870068535266164902) (lf 8781541966586139164680) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 92918464454789) (lf 878300893584719896) (lf 92918464454789) (lf 92918464454789)) (node (lf 101716168319113) (lf 756690504405811228) (lf 101716168319113) (lf 101716168319113)) (node (lf 1843401) (lf 138005219295254) (lf 1843401) (lf 1843401)) (node (lf 141303419363565) (lf 91270471270436) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 6420178585566483398790) (lf 878297596391964716) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 7583637521) (lf 8265105202209998159902) (lf 7583637521) (lf 7583637521)) (node (lf 15101272279) (lf 1130522266074546232) (lf 15101272279) (lf 15101272279)) (node (lf 25636487262) (lf 1153029267752779812) (lf 25636487262) (lf 25636487262))) (node (node (lf 13745439023113) (lf 6420151563962208682000) (lf 13745439023113) (lf 13745439023113)) (node (lf 1548467) (lf 8265042163909842763828) (lf 1548467) (lf 1548467)) (node (lf 193520556802136) (lf 138005220065396) (lf 193520556802136) (lf 193520556802136)) (lf 3391789))) (node (node (node (lf 13221568645) (lf 3375485) (lf 13221568645) (lf 13221568645)) (node (lf 8412526040113757855906) (lf 6420223625954293252120) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 57730333745161) (lf 698140415144149006) (lf 57730333745161) (lf 57730333745161)) (node (lf 1080992018976014504) (lf 90169349013516) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 80396297311661228071944203) (lf 756694358065217564) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 11611234443) (lf 7379508363183486566428) (lf 11611234443) (lf 11611234443)) (node (lf 14430134419) (lf 15838576667) (lf 14430134419) (lf 14430134419)) (node (lf 16309182643) (lf 17181229094) (lf 16309182643) (lf 16309182643))) (node (node (lf 12013707411) (lf 95662612267043) (lf 12013707411) (lf 12013707411)) (node (lf 64325255864341) (lf 8264952085320225423400) (lf 64325255864341) (lf 64325255864341)) (node (lf 12765570287955020955674) (lf 1071964473856475204) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3424517) (lf 8781532975879558823974) (lf 3424517) (lf 3424517))) (node (node (lf 119307280507017) (lf 9297861653864642740240) (lf 119307280507017) (lf 119307280507017)) (node (lf 4094074925) (lf 9298239987019668127816) (lf 4094074925) (lf 4094074925)) (node (lf 1876131) (lf 1107963582785634312) (lf 1876131) (lf 1876131)) (lf 3440955))) (node (node (node (lf 2617434119) (lf 123158389325859) (lf 2617434119) (lf 2617434119)) (node (lf 783718705347707014) (lf 9297942723055982067736) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 128106595131529) (lf 1130531059349127182) (lf 128106595131529) (lf 128106595131529)) (node (lf 132507057873069) (lf 91268994875406) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 42333143932933) (lf 1134992876326379548) (lf 42333143932933) (lf 42333143932933)) (node (lf 130304812884133) (lf 9298239962830412316700) (lf 130304812884133) (lf 130304812884133)) (node (lf 1098999269451923604) (lf 1130512369127571492) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 16577872102) (lf 17181474884) (lf 16577872102) (lf 16577872102))) (node (node (lf 12147925139) (lf 109964249628744) (lf 12147925139) (lf 12147925139)) (node (lf 134702322458773) (lf 7379481350381815316524) (lf 134702322458773) (lf 134702322458773)) (node (lf 1810525) (lf 1098987171132375110) (lf 1810525) (lf 1810525)) (node (lf 3326223) (lf 8560181070686570725444) (lf 3326223) (lf 3326223))) (node (node (lf 1302683) (lf 8264898028930557345808) (lf 1302683) (lf 1302683)) (node (lf 1564847) (lf 747682759421771784) (lf 1564847) (lf 1564847)) (node (lf 7315693637) (lf 118756383326216) (lf 7315693637) (lf 7315693637)) (lf 3375437)))) (node (node (node (node (lf 1138821) (lf 3514795) (lf 1138821) (lf 1138821)) (node (lf 855771350710796430) (lf 8855337954478412857360) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 42336097181701) (lf 140747891343368) (lf 42336097181701) (lf 42336097181701)) (node (lf 7449927719) (lf 9002758780282980319240) (lf 7449927719) (lf 7449927719))) (node (node (lf 79791760533807327459983364) (lf 1080971122617221136) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 57728185999397) (lf 6346391615862070296604) (lf 57728185999397) (lf 57728185999397)) (node (lf 1663119) (lf 1071941933398343700) (lf 1663119) (lf 1663119)) (node (lf 132507192058031) (lf 8781478922788425629716) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 9961448981879765196806) (lf 878297596123529256) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 1071952929991475342) (lf 810734799445983262) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 9076798002144061472918) (lf 1062940781927301158) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1711436585663037500) (lf 17181802604) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 118207768879251) (lf 1080981565829988419) (lf 118207768879251) (lf 118207768879251)) (node (lf 3825639449) (lf 8264952088618760306734) (lf 3825639449) (lf 3825639449)) (node (lf 15101321431) (lf 140753058881640) (lf 15101321431) (lf 15101321431)) (node (lf 3195173) (lf 1108019664724590702) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2483101701) (lf 3285391) (lf 2483101701) (lf 2483101701)) (node (lf 88253503491431971867082756) (lf 8855139800492854706200) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 15503777927) (lf 972862741059141644) (lf 15503777927) (lf 15503777927)) (node (lf 7047028777) (lf 8560262102494514708488) (lf 7047028777) (lf 7047028777))) (node (node (lf 92919001391241) (lf 83567984533528) (lf 92919001391241) (lf 92919001391241)) (node (lf 828755251310133384) (lf 6420241642551826022428) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1843345) (lf 16845684774) (lf 1843345) (lf 1843345)) (node (lf 17248952559) (lf 118758262374436) (lf 17248952559) (lf 17248952559))) (node (node (lf 1140973577) (lf 94563100622883) (lf 1140973577) (lf 1140973577)) (node (lf 1369155862324903952) (lf 6420241649148895789096) (lf 1369155862324903952) (lf 1369155862324903952)) (node (lf 119311441666201) (lf 1071957876786708536) (lf 119311441666201) (lf 119311441666201)) (node (lf 17248952545) (lf 1107994370990719012) (lf 17248952545) (lf 17248952545))) (node (node (lf 48929945346057) (lf 8264825971336519286800) (lf 48929945346057) (lf 48929945346057)) (node (lf 1564851) (lf 1080962874132234292) (lf 1564851) (lf 1564851)) (node (lf 17248821469) (lf 6789032397843495747592) (lf 17248821469) (lf 17248821469)) (lf 3309873))) (node (node (node (lf 11074183301) (lf 3473789) (lf 11074183301) (lf 11074183301)) (node (lf 1368103) (lf 9297915701458217795608) (lf 1368103) (lf 1368103)) (node (lf 110514274869385) (lf 738675560569667598) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906726091) (lf 129751768203276) (lf 15906726091) (lf 15906726091))) (node (node (lf 11476787339) (lf 783715955829489692) (lf 11476787339) (lf 11476787339)) (node (lf 8633859947400709554314) (lf 9297969746852769595420) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14832836805) (lf 16846274670) (lf 14832836805) (lf 14832836805)) (node (lf 7852679221) (lf 127555697705016) (lf 7852679221) (lf 7852679221))) (node (node (lf 1220629) (lf 963877534318641198) (lf 1220629) (lf 1220629)) (node (lf 93091568025198314593337364) (lf 8265042157312772997160) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 2056413) (lf 135253084823620) (lf 2056413) (lf 2056413)) (node (lf 3547567) (lf 8707755006783841157158) (lf 3547567) (lf 3547567))) (node (node (lf 119309428007061) (lf 6641539514444890226704) (lf 119309428007061) (lf 119309428007061)) (node (lf 8389107757) (lf 1135039055815114828) (lf 8389107757) (lf 8389107757)) (node (lf 1892515) (lf 8707529810309797806088) (lf 1892515) (lf 1892515)) (lf 3547567))) (node (node (node (lf 10134560903) (lf 878287698908119056) (lf 10134560903) (lf 10134560903)) (node (lf 1035923583015338118) (lf 9297969744653746339864) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 128107668906121) (lf 1098963530759962638) (lf 128107668906121) (lf 128107668906121)) (node (lf 139104396091565) (lf 127552879132686) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 86321394720907) (lf 810734798842003486) (lf 86321394720907) (lf 86321394720907)) (node (lf 1062944631225090188) (lf 7379454321087469649950) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12617996333166656897094) (lf 1062939682415673380) (lf 12617996333166656897094) (lf 12617996333166656897094)) (node (lf 135805928259798) (lf 134153707094086) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 10268876933) (lf 1008916280780783688) (lf 10268876933) (lf 10268876933)) (node (lf 9002839869819446395028) (lf 7379508371979579588652) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 8389369933) (lf 140754334302278) (lf 8389369933) (lf 8389369933)) (node (lf 3375385) (lf 1153049061109858372) (lf 3375385) (lf 3375385))) (node (node (lf 10478020865789331144716) (lf 7379472327789397770256) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 12752224440) (lf 882790748243132424) (lf 12752224440) (lf 12752224440)) (node (lf 6778560549) (lf 134149546344456) (lf 6778560549) (lf 6778560549)) (lf 3277139)))) (node (node (node (node (lf 1138823) (lf 3309923) (lf 1138823) (lf 1138823)) (node (lf 8191210140077751713934) (lf 1134986279256686608) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 15369543813) (lf 698140415009931276) (lf 15369543813) (lf 15369543813)) (node (lf 15638257863) (lf 7305739390291907379208) (lf 15638257863) (lf 15638257863))) (node (node (lf 79791760605869320014209028) (lf 878287699444989976) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 7046766601) (lf 711654508132024348) (lf 7046766601) (lf 7046766601)) (node (lf 1958111) (lf 1130511268676403222) (lf 1958111) (lf 1958111)) (node (lf 1080995317913796782) (lf 108861718052886) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 96217938927759) (lf 107213658619944) (lf 96217938927759) (lf 96217938927759)) (node (lf 3154485265) (lf 900806791993557022) (lf 3154485265) (lf 3154485265)) (node (lf 5973401673) (lf 1098969578946330662) (lf 5973401673) (lf 5973401673)) (node (lf 141304224719085) (lf 2097398) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 118208171532423) (lf 1135030259721961539) (lf 118208171532423) (lf 118208171532423)) (node (lf 101716973658265) (lf 9298059828740921819182) (lf 101716973658265) (lf 101716973658265)) (node (lf 14967038111) (lf 1099008061853302892) (lf 14967038111) (lf 14967038111)) (lf 3326245))) (node (node (node (lf 4630618117) (lf 3482023) (lf 4630618117) (lf 4630618117)) (node (lf 88255274414894044026257412) (lf 6420178589958019465240) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 57729259987013) (lf 1062934733606715404) (lf 57729259987013) (lf 57729259987013)) (node (lf 132506789388457) (lf 1108013060809621512) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 6198790635083801870468) (lf 1008889885857701912) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1044936279962452104) (lf 8855211860285916020764) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 16174882961) (lf 16845930564) (lf 16174882961) (lf 16174882961)) (node (lf 17248952553) (lf 17181212708) (lf 17248952553) (lf 17248952553))) (node (node (lf 9731956877) (lf 1008900880973791267) (lf 9731956877) (lf 9731956877)) (node (lf 417811) (lf 8855211866882985787432) (lf 417811) (lf 417811)) (node (lf 1008925627905540248) (lf 891820488761327684) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3195139) (lf 1108013062688669732) (lf 3195139) (lf 3195139))) (node (node (lf 10330428896601853558792) (lf 6198808649475800924176) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1466539) (lf 9298167918430513791028) (lf 1466539) (lf 1466539)) (node (lf 876645) (lf 5534662808028219293704) (lf 876645) (lf 876645)) (lf 3424565))) (node (node (node (lf 1105927) (lf 3383707) (lf 1105927) (lf 1105927)) (node (lf 56627600613383) (lf 8264916047727113371672) (lf 56627600613383) (lf 56627600613383)) (node (lf 128107668906183) (lf 1130504671069667342) (lf 128107668906183) (lf 128107668906183)) (node (lf 68726792478797) (lf 1153011673955860492) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 1155085) (lf 900827138327379996) (lf 1155085) (lf 1155085)) (node (lf 3020201997) (lf 9298059818845317169180) (lf 3020201997) (lf 3020201997)) (node (lf 14564237461) (lf 2097179) (lf 14564237461) (lf 14564237461)) (node (lf 16980549875) (lf 17181376568) (lf 16980549875) (lf 16980549875))) (node (node (lf 29139004497941) (lf 900827139937992756) (lf 29139004497941) (lf 29139004497941)) (node (lf 101716973740181) (lf 1008898681950797864) (lf 101716973740181) (lf 101716973740181)) (node (lf 2056415) (lf 972886381565771846) (lf 2056415) (lf 2056415)) (node (lf 3293449) (lf 1108013062822887462) (lf 3293449) (lf 3293449))) (node (node (lf 972878684850667668) (lf 8855148803294062952464) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1548445) (lf 698134917183275016) (lf 1548445) (lf 1548445)) (node (lf 1990851) (lf 7305586267904576503816) (lf 1990851) (lf 1990851)) (lf 3260741))) (node (node (node (lf 11208351879) (lf 878296495001272336) (lf 11208351879) (lf 11208351879)) (node (lf 22542605918217) (lf 8855337958876459368472) (lf 22542605918217) (lf 22542605918217)) (node (lf 1663115) (lf 10403086356) (lf 1663115) (lf 1663115)) (node (lf 1080994218402152620) (lf 16509943822) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 95117487743109) (lf 107212987531294) (lf 95117487743109) (lf 95117487743109)) (node (lf 1433647) (lf 9297915704756752678942) (lf 1433647) (lf 1433647)) (node (lf 122610110881991) (lf 135250937339940) (lf 122610110881991) (lf 122610110881991)) (node (lf 7047159865) (lf 130856380121176) (lf 7047159865) (lf 7047159865))) (node (node (lf 12147925125) (lf 1135017070347386952) (lf 12147925125) (lf 12147925125)) (node (lf 1396146674166186006) (lf 9297969755648862617644) (lf 1396146674166186006) (lf 1396146674166186006)) (node (lf 16980386013) (lf 1071975468972752984) (lf 16980386013) (lf 16980386013)) (node (lf 3391773) (lf 8707836089169320017990) (lf 3391773) (lf 3391773))) (node (node (lf 85837127663780156267462668) (lf 6641611572038928285712) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 17181425848) (lf 972862740790706184) (lf 17181425848) (lf 17181425848)) (node (lf 15638241445) (lf 7305649318299359805448) (lf 15638241445) (lf 15638241445)) (lf 3211609)))) (node (node (node (node (lf 1204363) (lf 3309929) (lf 1204363) (lf 1204363)) (node (lf 417827) (lf 9298239956233342550032) (lf 417827) (lf 417827)) (node (lf 12027664485213765386246) (lf 1130493675819008012) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 16040911015) (lf 1153029265873731592) (lf 16040911015) (lf 16040911015))) (node (node (lf 92919001325703) (lf 774702703288090648) (lf 92919001325703) (lf 92919001325703)) (node (lf 128104447402149) (lf 6346436651858344083484) (lf 128104447402149) (lf 128104447402149)) (node (lf 16040681615) (lf 1044920335768289302) (lf 16040681615) (lf 16040681615)) (node (lf 7584211049) (lf 16510009366) (lf 7584211049) (lf 7584211049))) (node (node (lf 11745222795) (lf 1135014319756378152) (lf 11745222795) (lf 11745222795)) (node (lf 7583686673) (lf 9298059819944828796958) (lf 7583686673) (lf 7583686673)) (node (lf 53332287234073) (lf 882806692436803640) (lf 53332287234073) (lf 53332287234073)) (node (lf 9445872513899808129212) (lf 9002758795676143108132) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 963853893275631750) (lf 5756068777307456864272) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 499739) (lf 8265105211006091182126) (lf 499739) (lf 499739)) (node (lf 1585320401457348696) (lf 1130537662861443182) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3260711))) (node (node (node (lf 78582687194285503361908741) (lf 3449251) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 99517145063557) (lf 8264852997332330070040) (lf 99517145063557) (lf 99517145063557)) (node (lf 57729259986953) (lf 1098963530625744908) (lf 57729259986953) (lf 57729259986953)) (node (lf 1080992019110461608) (lf 1108016359344553992) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 7379454317793767399558) (lf 1134990677303123992) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 7181017131) (lf 7895990175650529263644) (lf 7181017131) (lf 7181017131)) (node (lf 12470512451469747699730) (lf 14496784472) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16577896691) (lf 118758396592166) (lf 16577896691) (lf 16577896691))) (node (node (lf 1204243) (lf 1080958479508570156) (lf 1204243) (lf 1204243)) (node (lf 1089970077883973778) (lf 783718699239850024) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 761883) (lf 1044942876092203076) (lf 761883) (lf 761883)) (node (lf 3293443) (lf 1107986674543427622) (lf 3293443) (lf 3293443))) (node (node (lf 84122774184073) (lf 7379400270195359711248) (lf 84122774184073) (lf 84122774184073)) (node (lf 2056363) (lf 1135017065582264392) (lf 2056363) (lf 2056363)) (node (lf 1892581) (lf 7969633025762309292040) (lf 1892581) (lf 1892581)) (lf 3424567))) (node (node (node (lf 4764803079) (lf 3506559) (lf 4764803079) (lf 4764803079)) (node (lf 96218610196615) (lf 7379481339386699038744) (lf 96218610196615) (lf 96218610196615)) (node (lf 15638012101) (lf 1130512367651176462) (lf 15638012101) (lf 15638012101)) (node (lf 68726792429645) (lf 82472901722126) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 24740957921293) (lf 1008892084880957468) (lf 24740957921293) (lf 24740957921293)) (node (lf 90673421238057828838834188) (lf 1134992876326453276) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1098999269854691524) (lf 828752501791981604) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 139104664461493) (lf 129755526299716) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 86321931657363) (lf 1008905279020490804) (lf 86321931657363) (lf 86321931657363)) (node (lf 103916265447573) (lf 8855446054063609479208) (lf 103916265447573) (lf 103916265447573)) (node (lf 1728667) (lf 1062958374113345606) (lf 1728667) (lf 1728667)) (node (lf 3244301) (lf 7305793459875714990136) (lf 3244301) (lf 3244301))) (node (node (lf 237595) (lf 6641584550441164013584) (lf 237595) (lf 237595)) (node (lf 16980091061) (lf 10402988040) (lf 16980091061) (lf 16980091061)) (node (lf 7315726437) (lf 91268592222216) (lf 7315726437) (lf 7315726437)) (lf 3211591))) (node (node (node (lf 13356032135) (lf 900827137522073616) (lf 13356032135) (lf 13356032135)) (node (lf 7046766631) (lf 1080947480969445400) (lf 7046766631) (lf 7046766631)) (node (lf 12249124504285601153092) (lf 882790749048438804) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 1957999) (lf 1153040261392826382) (lf 1957999) (lf 1957999))) (node (node (lf 774698310208405636) (lf 1008893184392585246) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 7449468967) (lf 774706002426953758) (lf 7449468967) (lf 7449468967)) (node (lf 135804250415255) (lf 882796796832153638) (lf 135804250415255) (lf 135804250415255)) (node (lf 1693417238545760312) (lf 129757942218856) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 2080579607) (lf 123151745384515) (lf 2080579607) (lf 2080579607)) (node (lf 1515577) (lf 9298059827641410191404) (lf 1515577) (lf 1515577)) (node (lf 16980353181) (lf 1062977065811017832) (lf 16980353181) (lf 16980353181)) (node (lf 3522845) (lf 1153049061244076102) (lf 3522845) (lf 3522845))) (node (node (lf 990895282651873420) (lf 8264925050528321617936) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 581699) (lf 1062934733338279944) (lf 581699) (lf 581699)) (node (lf 16443547845) (lf 9002749773083725561864) (lf 16443547845) (lf 16443547845)) (lf 3473755))))) (node (node (node (node (node (lf 90119) (lf 3440993) (lf 90119) (lf 90119)) (node (lf 1288081172555055126) (lf 900799095412162576) (lf 1288081172555055126) (lf 1288081172555055126)) (node (lf 1663171) (lf 1130537656016338952) (lf 1663171) (lf 1663171)) (node (lf 7047274567) (lf 7969741112153366380552) (lf 7047274567) (lf 7047274567))) (node (node (lf 22541666230281) (lf 1008885487811190800) (lf 22541666230281) (lf 22541666230281)) (node (lf 2751766537) (lf 9298167903037351002136) (lf 2751766537) (lf 2751766537)) (node (lf 12249124504285601103884) (lf 1044920335634071572) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 16175194347) (lf 16509992980) (lf 16175194347) (lf 16175194347))) (node (node (lf 25840603766799) (lf 774711505823563816) (lf 25840603766799) (lf 25840603766799)) (node (lf 131403384938639) (lf 8264925058224903012382) (lf 131403384938639) (lf 131403384938639)) (node (lf 8191327264458147414166) (lf 1130522264866586662) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2056427) (lf 130857722298476) (lf 2056427) (lf 2056427))) (node (node (lf 2080563219) (lf 138551552344140) (lf 2080563219) (lf 2080563219)) (node (lf 466985) (lf 8855446056262632734764) (lf 466985) (lf 466985)) (node (lf 778327) (lf 1130537662458789992) (lf 778327) (lf 778327)) (node (lf 3490079) (lf 1153049062452035672) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1089541) (lf 3309933) (lf 1089541) (lf 1089541)) (node (lf 1351717) (lf 7379400274593406222360) (lf 1351717) (lf 1351717)) (node (lf 118210990497927) (lf 1130511268005314572) (lf 118210990497927) (lf 118210990497927)) (node (lf 1908841) (lf 9002902895471056437256) (lf 1908841) (lf 1908841))) (node (node (lf 92919001325701) (lf 900803493190197272) (lf 92919001325701) (lf 92919001325701)) (node (lf 128105521160357) (lf 8264898035527627112476) (lf 128105521160357) (lf 128105521160357)) (node (lf 1974473) (lf 11007123492) (lf 1974473) (lf 1974473)) (node (lf 16175194349) (lf 101166076067876) (lf 16175194349) (lf 16175194349))) (node (node (lf 1187857) (lf 810742495423397932) (lf 1187857) (lf 1187857)) (node (lf 1369119578441187344) (lf 8855446048566051340318) (lf 1369119578441187344) (lf 1369119578441187344)) (node (lf 14564384969) (lf 1044936279022436408) (lf 14564384969) (lf 14564384969)) (node (lf 25636487262) (lf 7969885242734605287460) (lf 25636487262) (lf 25636487262))) (node (node (lf 31337759301653) (lf 6641512492847125954576) (lf 31337759301653) (lf 31337759301653)) (node (lf 1548459) (lf 8855337974269622157364) (lf 1548459) (lf 1548459)) (node (lf 15101321433) (lf 17181925622) (lf 15101321433) (lf 15101321433)) (lf 3178801))) (node (node (node (lf 10000375941) (lf 3391869) (lf 10000375941) (lf 10000375941)) (node (lf 8412490009117514285188) (lf 7379454317788934766616) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 13490512069) (lf 1130485979371716622) (lf 13490512069) (lf 13490512069)) (node (lf 1925227) (lf 107761535320076) (lf 1925227) (lf 1925227))) (node (node (lf 9597722763) (lf 878294296783290396) (lf 9597722763) (lf 9597722763)) (node (lf 15772000427) (lf 810733699934355484) (lf 15772000427) (lf 15772000427)) (node (lf 16443449555) (lf 15838961772) (lf 16443449555) (lf 16443449555)) (node (lf 9224480056519836713138) (lf 107764488110136) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12013723795) (lf 95668450983982) (lf 12013723795) (lf 12013723795)) (node (lf 64324987297813) (lf 8855247895680004816936) (lf 64324987297813) (lf 64324987297813)) (node (lf 1827037) (lf 1130534361507938372) (lf 1827037) (lf 1827037)) (node (lf 3449251) (lf 1107993271613292582) (lf 3449251) (lf 3449251))) (node (node (lf 119309428007063) (lf 6198817656675055681552) (lf 119309428007063) (lf 119309428007063)) (node (lf 4094074909) (lf 1080981565829988428) (lf 4094074909) (lf 4094074909)) (node (lf 1925351) (lf 6051198663690790535176) (lf 1925351) (lf 1925351)) (lf 3506491))) (node (node (node (lf 4764917767) (lf 684626312694005776) (lf 4764917767) (lf 4764917767)) (node (lf 1035923583082487970) (lf 810731500911099928) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 15638143177) (lf 1062934733740933134) (lf 15638143177) (lf 15638143177)) (node (lf 139104127639725) (lf 107761669537806) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 42334217805837) (lf 1135014318951071772) (lf 42334217805837) (lf 42334217805837)) (node (lf 130303739076749) (lf 6346436652957855711262) (lf 130303739076749) (lf 130303739076749)) (node (lf 1098999269854576788) (lf 972867689868099620) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 16577872086) (lf 118760544075846) (lf 16577872086) (lf 16577872086))) (node (node (lf 86321931657349) (lf 963880277192015939) (lf 86321931657349) (lf 86321931657349)) (node (lf 6936804533563976614036) (lf 783720898263105580) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 6510321741) (lf 1130537660177088582) (lf 6510321741) (lf 6510321741)) (node (lf 3457297) (lf 1153030369411907652) (lf 3457297) (lf 3457297))) (node (node (lf 1269907) (lf 8855193839290336739344) (lf 1269907) (lf 1269907)) (node (lf 1564831) (lf 1130494775062216712) (lf 1564831) (lf 1564831)) (node (lf 7315693605) (lf 127552476479496) (lf 7315693605) (lf 7315693605)) (lf 3391821)))) (node (node (node (node (lf 1204357) (lf 3539297) (lf 1204357) (lf 1204357)) (node (lf 999886538786652302) (lf 9298059812248247402512) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 97926681079912863791333380) (lf 140754333794312) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6912794663) (lf 1107976776925364232) (lf 6912794663) (lf 6912794663))) (node (node (lf 79791760605864921497911300) (lf 1134986279256612880) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 57727112224777) (lf 6420178592157042720796) (lf 57727112224777) (lf 57727112224777)) (node (lf 1827015) (lf 738675561106538518) (lf 1827015) (lf 1827015)) (node (lf 16175194287) (lf 9002893894868871446548) (lf 16175194287) (lf 16175194287))) (node (node (lf 9731956875) (lf 878300894658461736) (lf 9731956875) (lf 9731956875)) (node (lf 1071961176664260750) (lf 8264952079822667284510) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 9076798001593970114710) (lf 1130533259983028262) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1711436585662906428) (lf 16510730350) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 118208171548823) (lf 1135024762163740739) (lf 118208171548823) (lf 118208171548823)) (node (lf 3825541145) (lf 900815588086579246) (lf 3825541145) (lf 3825541145)) (node (lf 1843423) (lf 140754334580840) (lf 1843423) (lf 1843423)) (lf 3227941))) (node (node (node (lf 4630585349) (lf 3309935) (lf 4630585349) (lf 4630585349)) (node (lf 88255274414894044227608610) (lf 9297861658262689251352) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 8486466154191170060422) (lf 1130522263121756172) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 108807456308923179341512744) (lf 8707836055084459556872) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 110511187435657) (lf 107212584878104) (lf 110511187435657) (lf 110511187435657)) (node (lf 1044936279962468516) (lf 774704902915325980) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1974417) (lf 12349300792) (lf 1974417) (lf 1974417)) (node (lf 141303419347177) (lf 127554355527716) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1140957193) (lf 94568939356204) (lf 1140957193) (lf 1140957193)) (node (lf 1466419) (lf 7379472340983537303592) (lf 1466419) (lf 1466419)) (node (lf 15101272265) (lf 1130534360702631992) (lf 15101272265) (lf 15101272265)) (node (lf 141304157569248) (lf 1153030367264423972) (lf 141304157569248) (lf 141304157569248))) (node (node (lf 31337759285257) (lf 8855121781696298680336) (lf 31337759285257) (lf 31337759285257)) (node (lf 1564843) (lf 8265105214304626065460) (lf 1564843) (lf 1564843)) (node (lf 17248821465) (lf 8559919828922833928200) (lf 17248821465) (lf 17248821465)) (lf 3326257))) (node (node (node (lf 13221666949) (lf 3506557) (lf 13221666949) (lf 13221666949)) (node (lf 3154452519) (lf 6420241640352802766872) (lf 3154452519) (lf 3154452519)) (node (lf 14564270279) (lf 747682759824424974) (lf 14564270279) (lf 14564270279)) (node (lf 15906726059) (lf 16509927436) (lf 15906726059) (lf 15906726059))) (node (node (lf 13624270987) (lf 878297595318222876) (lf 13624270987) (lf 13624270987)) (node (lf 1417261) (lf 900805692481929244) (lf 1417261) (lf 1417261)) (node (lf 16443482329) (lf 16375832692) (lf 16443482329) (lf 16443482329)) (node (lf 8389566565) (lf 130854232637496) (lf 8389566565) (lf 8389566565))) (node (node (lf 15944596496403) (lf 1008913530592428078) (lf 15944596496403) (lf 15944596496403)) (node (lf 93091568007182266614972436) (lf 8855337967672552390696) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 1810587) (lf 138005219672132) (lf 1810587) (lf 1810587)) (node (lf 3178761) (lf 1153030367398641702) (lf 3178761) (lf 3178761))) (node (node (lf 119309428007049) (lf 7379409277394614468624) (lf 119309428007049) (lf 119309428007049)) (node (lf 8389107741) (lf 8855446079352376918102) (lf 8389107741) (lf 8389107741)) (node (lf 1990891) (lf 8781316786604770230280) (lf 1990891) (lf 1990891)) (lf 3178821))) (node (node (node (lf 11208302727) (lf 878288798419763216) (lf 11208302727) (lf 11208302727)) (node (lf 1384489) (lf 900803493458673688) (lf 1384489) (lf 1384489)) (node (lf 8560262138234951729288) (lf 138005219229710) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 139104127590573) (lf 129751902421006) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 95117487743115) (lf 900806791725080606) (lf 95117487743115) (lf 95117487743115)) (node (lf 1062952877763674252) (lf 756691603917439006) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 103366625961301253300994070) (lf 1130533259848810532) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 7852597337) (lf 16510402630) (lf 7852597337) (lf 7852597337))) (node (node (lf 12147957909) (lf 1080973869248479299) (lf 12147957909) (lf 12147957909)) (node (lf 9002857884217955877012) (lf 810742496027377708) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6241755165) (lf 1044953871208480856) (lf 6241755165) (lf 6241755165)) (node (lf 3408153) (lf 1153051260133146692) (lf 3408153) (lf 3408153))) (node (node (lf 10478164980977407000588) (lf 774698305845559312) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 140750240579768) (lf 1130511267736879112) (lf 140750240579768) (lf 140750240579768)) (node (lf 15906709733) (lf 16509894664) (lf 15906709733) (lf 15906709733)) (lf 3408215)))) (node (node (node (node (lf 1204359) (lf 3342691) (lf 1204359) (lf 1204359)) (node (lf 303139) (lf 8265105194513416765456) (lf 303139) (lf 303139)) (node (lf 1026930679425286276) (lf 10403020812) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15638257831) (lf 7305793433487435923464) (lf 15638257831) (lf 15638257831))) (node (node (lf 84122371432583) (lf 711652308504789016) (lf 84122371432583) (lf 84122371432583)) (node (lf 57728185999369) (lf 8264852999531353325596) (lf 57728185999369) (lf 57728185999369)) (node (lf 1958031) (lf 891797948437413910) (lf 1958031) (lf 1958031)) (node (lf 1974385) (lf 127553416003606) (lf 1974385) (lf 1974385))) (node (node (lf 10671497359) (lf 1008898686447255592) (lf 10671497359) (lf 10671497359)) (node (lf 7583686701) (lf 7896107270340352737310) (lf 7583686701) (lf 7583686701)) (node (lf 48934106505241) (lf 1130537658029604902) (lf 48934106505241) (lf 48934106505241)) (node (lf 141304224653533) (lf 6789149506826970382372) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 711652314142883974) (lf 1135030264486920288) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 12416524441) (lf 1008901980485681198) (lf 12416524441) (lf 12416524441)) (node (lf 1826975) (lf 1130537662727225452) (lf 1826975) (lf 1826975)) (lf 3162407))) (node (node (node (lf 2483200005) (lf 3252619) (lf 2483200005) (lf 2483200005)) (node (lf 99517413531813) (lf 6641539518842936737816) (lf 99517413531813) (lf 99517413531813)) (node (lf 40136939708425) (lf 1130533258238197772) (lf 40136939708425) (lf 40136939708425)) (node (lf 128108474212521) (lf 1153049057083326472) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 7379382255801213173892) (lf 1008913529116033048) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1400875) (lf 9297933718055750565916) (lf 1400875) (lf 1400875)) (node (lf 16175079569) (lf 13288128539) (lf 16175079569) (lf 16175079569)) (node (lf 1153054011731837160) (lf 101166210285606) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 9731956873) (lf 1008900885470511148) (lf 9731956873) (lf 9731956873)) (node (lf 12148170899) (lf 9297933724652820332584) (lf 12148170899) (lf 12148170899)) (node (lf 778333) (lf 1130512371275055172) (lf 778333) (lf 778333)) (node (lf 3219847) (lf 1153049058962374692) (lf 3219847) (lf 3219847))) (node (node (lf 10330573028832560988180) (lf 6346382602065745772560) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1466523) (lf 9298239976024551850036) (lf 1466523) (lf 1466523)) (node (lf 843843) (lf 78074452492296) (lf 843843) (lf 843843)) (lf 3506485))) (node (node (node (lf 1006706695) (lf 3408255) (lf 1006706695) (lf 1006706695)) (node (lf 3154436103) (lf 8855211858086892765208) (lf 3154436103) (lf 3154436103)) (node (lf 119310502125705) (lf 882790748645785614) (lf 119310502125705) (lf 119310502125705)) (node (lf 68727060930637) (lf 8560036924712169029644) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 15944059559947) (lf 85767007789084) (lf 15944059559947) (lf 15944059559947)) (node (lf 7315234853) (lf 963856087936237596) (lf 7315234853) (lf 7315234853)) (node (lf 16443449493) (lf 2097307) (lf 16443449493) (lf 16443449493)) (node (lf 139104664576181) (lf 108864805060676) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 29139004465157) (lf 107214463926324) (lf 29139004465157) (lf 29139004465157)) (node (lf 134702591025331) (lf 1080956277062467624) (lf 134702591025331) (lf 134702591025331)) (node (lf 1826971) (lf 1130522267014070342) (lf 1826971) (lf 1826971)) (node (lf 3326217) (lf 1153049059096592422) (lf 3326217) (lf 3326217))) (node (node (lf 7969822186296669536392) (lf 9297870661063897497616) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 2072765) (lf 1130480481410842632) (lf 2072765) (lf 2072765)) (node (lf 1990819) (lf 7969669054559328321544) (lf 1990819) (lf 1990819)) (lf 3293509))) (node (node (node (lf 13355835527) (lf 878297594512916496) (lf 13355835527) (lf 13355835527)) (node (lf 57727112241189) (lf 9298059816646293913624) (lf 57727112241189) (lf 57727112241189)) (node (lf 59928551710733) (lf 738675560972320788) (lf 59928551710733) (lf 59928551710733)) (node (lf 1135039063399415980) (lf 17181032462) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 95118293082253) (lf 963857187447791646) (lf 95118293082253) (lf 95118293082253)) (node (lf 3154468903) (lf 6420241643651337650206) (lf 3154468903) (lf 3154468903)) (node (lf 135804653084887) (lf 140748495478820) (lf 135804653084887) (lf 135804653084887)) (node (lf 206715971502168) (lf 134154915053656) (lf 206715971502168) (lf 206715971502168))) (node (node (lf 6641530511650192507012) (lf 117653516156995) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 170428060811302) (lf 900814488574951468) (lf 170428060811302) (lf 170428060811302)) (node (lf 15101304989) (lf 1130534362850115672) (lf 15101304989) (lf 15101304989)) (node (lf 3440925) (lf 8781623065464292442182) (lf 3440925) (lf 3440925))) (node (node (lf 846763051944411276) (lf 7379481334988652527632) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 17181409464) (lf 1130522262853320712) (lf 17181409464) (lf 17181409464)) (node (lf 16443613413) (lf 7969732104954111623176) (lf 16443613413) (lf 16443613413)) (lf 3359067)))) (node (node (node (node (lf 1335435) (lf 3342697) (lf 1335435) (lf 1335435)) (node (lf 1351843) (lf 5829873772398985314328) (lf 1351843) (lf 1351843)) (node (lf 12027736542807803314182) (lf 747682759690207244) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16577781959) (lf 7969885227341442498568) (lf 16577781959) (lf 16577781959))) (node (node (lf 110511187370119) (lf 878296495538143256) (lf 110511187370119) (lf 110511187370119)) (node (lf 101716168335497) (lf 6420223628153316507676) (lf 101716168335497) (lf 101716168335497)) (node (lf 14966907023) (lf 1130531059885998102) (lf 14966907023) (lf 14966907023)) (node (lf 7584194665) (lf 17181098006) (lf 7584194665) (lf 7584194665))) (node (node (lf 10671480967) (lf 783720896249823267) (lf 10671480967) (lf 10671480967)) (node (lf 3020234769) (lf 1008893184392658974) (lf 3020234769) (lf 3020234769)) (node (lf 6510288921) (lf 1130511270958104632) (lf 6510288921) (lf 6510288921)) (node (lf 9335178535360133824700) (lf 1107976778804412452) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 963857191877664902) (lf 5829855753602429288464) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 417835) (lf 8855446057362144362542) (lf 417835) (lf 417835)) (node (lf 1585320401457348696) (lf 138005220016238) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3309863))) (node (node (node (lf 9463472261) (lf 3539321) (lf 9463472261) (lf 9463472261)) (node (lf 99517413499013) (lf 8855148807692109463576) (lf 99517413499013) (lf 99517413499013)) (node (lf 57730333745221) (lf 135250333237260) (lf 57730333745221) (lf 57730333745221)) (node (lf 8855486620552901755048) (lf 1108019657879486472) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 7379454317793767399556) (lf 1135014318682636312) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 3154468875) (lf 8264925057125391384604) (lf 3154468875) (lf 3154468875)) (node (lf 1761491) (lf 16846094424) (lf 1761491) (lf 1761491)) (node (lf 16443662515) (lf 127554489745446) (lf 16443662515) (lf 16443662515))) (node (node (lf 1543675923) (lf 1080971124496269356) (lf 1543675923) (lf 1543675923)) (node (lf 1482805) (lf 8264925063722461151272) (lf 1482805) (lf 1482805)) (node (lf 778315) (lf 1130531062973005892) (lf 778315) (lf 778315)) (node (lf 3326211) (lf 7305793449980110340134) (lf 3326211) (lf 3326211))) (node (node (lf 101715094462613) (lf 702640711807500304) (lf 101715094462613) (lf 101715094462613)) (node (lf 2056347) (lf 9298122893429356281928) (lf 2056347) (lf 2056347)) (node (lf 1925349) (lf 8707502788712033533960) (lf 1925349) (lf 1925349)) (lf 3522871))) (node (node (node (lf 1543626759) (lf 3539327) (lf 1543626759) (lf 1543626759)) (node (lf 127005338443943) (lf 783709903146827800) (lf 127005338443943) (lf 127005338443943)) (node (lf 13490495625) (lf 972862741193359374) (lf 13490495625) (lf 13490495625)) (node (lf 68726792233005) (lf 7231799294908138962958) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 42333143965709) (lf 1008913529384468508) (lf 42333143965709) (lf 42333143965709)) (node (lf 95119232770189) (lf 8855401011470265925660) (lf 95119232770189) (lf 95119232770189)) (node (lf 990910679371776148) (lf 882795697320525860) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 16980549813) (lf 130855037943876) (lf 16980549813) (lf 16980549813))) (node (node (lf 99516071190675) (lf 1008913530995081268) (lf 99516071190675) (lf 99516071190675)) (node (lf 101716973625493) (lf 9298167911833444024360) (lf 101716973625493) (lf 101716973625493)) (node (lf 2056395) (lf 1130533262130511942) (lf 2056395) (lf 2056395)) (node (lf 3162383) (lf 1153051259327840312) (lf 3162383) (lf 3162383))) (node (node (lf 253979) (lf 7379454313390888255504) (lf 253979) (lf 253979)) (node (lf 12684992669) (lf 16845438984) (lf 12684992669) (lf 12684992669)) (node (lf 7852597349) (lf 101164197019656) (lf 7852597349) (lf 7852597349)) (lf 3227975))) (node (node (node (lf 7305658333200028598407) (lf 79169937760272) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 31338833174537) (lf 1134990677303197720) (lf 31338833174537) (lf 31338833174537)) (node (lf 12249052438445024641036) (lf 1130511268542185492) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 7584210991) (lf 8781695092272004923406) (lf 7584210991) (lf 7584210991))) (node (node (lf 774704907479523466) (lf 1008913529518686238) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 7449468943) (lf 8264916051025648255006) (lf 7449468943) (lf 7449468943)) (node (lf 118211661586583) (lf 1130511269750145062) (lf 118211661586583) (lf 118211661586583)) (node (lf 206715166064696) (lf 130857453863016) (lf 206715166064696) (lf 206715166064696))) (node (node (lf 47830836387863) (lf 123158389325900) (lf 47830836387863) (lf 47830836387863)) (node (lf 3825639465) (lf 1008900880974053420) (lf 3825639465) (lf 3825639465)) (node (lf 1826911) (lf 1130533264412213352) (lf 1826911) (lf 1826911)) (node (lf 3359007) (lf 8781713137456840015942) (lf 3359007) (lf 3359007))) (node (node (lf 8117414155484147122316) (lf 9297942718657935556624) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 614467) (lf 1130533257969762312) (lf 614467) (lf 614467)) (node (lf 16443547813) (lf 1107975677413720072) (lf 16443547813) (lf 16443547813)) (lf 3539291))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3473761) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1288081172555055118) (lf 7896107262643771342864) (lf 1288081172555055118) (lf 1288081172555055118)) (node (lf 1728707) (lf 135250333204488) (lf 1728707) (lf 1728707)) (node (lf 7047274535) (lf 8560036922513145774088) (lf 7047274535) (lf 7047274535))) (node (node (lf 40133852274697) (lf 1008913528579162128) (lf 40133852274697) (lf 40133852274697)) (node (lf 7046766629) (lf 9298239960631389061144) (lf 7046766629) (lf 7046766629)) (node (lf 1663175) (lf 1130531059751780372) (lf 1663175) (lf 1663175)) (node (lf 132507192090799) (lf 17181081620) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 81604190059559036492267526) (lf 878296496611885096) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 855780147877691534) (lf 8855220868584682405918) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 9076798002144061571222) (lf 1044926383417786406) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2072701) (lf 134156257230956) (lf 2072701) (lf 2072701))) (node (node (lf 47830836371475) (lf 1008923970718318659) (lf 47830836371475) (lf 47830836371475)) (node (lf 466969) (lf 9298167914032467279916) (lf 466969) (lf 466969)) (node (lf 6376054815) (lf 135255500742760) (lf 6376054815) (lf 6376054815)) (node (lf 3522847) (lf 1153051261475323992) (lf 3522847) (lf 3522847)))) (node (node (node (lf 872488965) (lf 3162479) (lf 872488965) (lf 872488965)) (node (lf 29140078370853) (lf 702645109854011416) (lf 29140078370853) (lf 29140078370853)) (node (lf 15503909063) (lf 891797947766325260) (lf 15503909063) (lf 15503909063)) (node (lf 7584161865) (lf 1107994369111670792) (lf 7584161865) (lf 7584161865))) (node (node (lf 110511187370117) (lf 900827138058944536) (lf 110511187370117) (lf 110511187370117)) (node (lf 128104447385737) (lf 8855193845887406506012) (lf 128104447385737) (lf 128104447385737)) (node (lf 1646737) (lf 16845668388) (lf 1646737) (lf 1646737)) (node (lf 141303419363561) (lf 107763145932836) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 9346855575561) (lf 878300894926897196) (lf 9346855575561) (lf 9346855575561)) (node (lf 1369155862459154472) (lf 9298167906335885885470) (lf 1369155862459154472) (lf 1369155862459154472)) (node (lf 14564384921) (lf 1130531062167699512) (lf 14564384921) (lf 14564384921)) (node (lf 17249050865) (lf 8781541981979301953572) (lf 17249050865) (lf 17249050865))) (node (node (lf 48929945346069) (lf 7379382255796850196496) (lf 48929945346069) (lf 48929945346069)) (node (lf 1548443) (lf 9298059832039456702516) (lf 1548443) (lf 1548443)) (node (lf 17248821471) (lf 76974940848136) (lf 17248821471) (lf 17248821471)) (lf 3211569))) (node (node (node (lf 11074117765) (lf 3416479) (lf 11074117765) (lf 11074117765)) (node (lf 8412526037914533249156) (lf 756688305382555672) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 119310502125765) (lf 10403037198) (lf 119310502125765) (lf 119310502125765)) (node (lf 7449976939) (lf 108861046964236) (lf 7449976939) (lf 7449976939))) (node (node (lf 11476770955) (lf 774708756574732316) (lf 11476770955) (lf 11476770955)) (node (lf 11745452171) (lf 8264952078723155656732) (lf 11745452171) (lf 11745452171)) (node (lf 14564352149) (lf 16846258284) (lf 14564352149) (lf 14564352149)) (node (lf 2007157) (lf 108863999754296) (lf 2007157) (lf 2007157))) (node (node (lf 14161207443) (lf 95662612439086) (lf 14161207443) (lf 14161207443)) (node (lf 93089501971846011145191444) (lf 900812289551695912) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1810643) (lf 1098986071620747332) (lf 1810643) (lf 1810643)) (node (lf 3482023) (lf 1153029267886997542) (lf 3482023) (lf 3482023))) (node (node (lf 101715094446217) (lf 6346391609265000529936) (lf 101715094446217) (lf 101715094446217)) (node (lf 8389107765) (lf 1080987063388209228) (lf 8389107765) (lf 8389107765)) (node (lf 1990887) (lf 6124985639985762959368) (lf 1990887) (lf 1990887)) (lf 3522875))) (node (node (node (lf 4765048839) (lf 878285499884830736) (lf 4765048839) (lf 4765048839)) (node (lf 8486285992611741450374) (lf 8264952076524132401176) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14564270217) (lf 1071941932995690510) (lf 14564270217) (lf 14564270217)) (node (lf 139104396091621) (lf 108861181181966) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 80999653353768227677749252) (lf 774706001822973982) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 846771849111306380) (lf 6420223629252828135454) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1761367) (lf 1130522264732368932) (lf 1761367) (lf 1761367)) (node (lf 135805928259798) (lf 127556637229126) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 99516339658901) (lf 963880284506996808) (lf 99516339658901) (lf 99516339658901)) (node (lf 9002857885867424759972) (lf 8264925065921484406828) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8389402717) (lf 135253219041350) (lf 8389402717) (lf 8389402717)) (node (lf 3178773) (lf 8560262135479863541828) (lf 3178773) (lf 3178773))) (node (node (lf 1269899) (lf 9297915697060171284496) (lf 1269899) (lf 1269899)) (node (lf 12819226783) (lf 828747552714588168) (lf 12819226783) (lf 12819226783)) (node (lf 7852564549) (lf 129751499767816) (lf 7852564549) (lf 7852564549)) (lf 3457357)))) (node (node (node (node (lf 1335429) (lf 3162467) (lf 1335429) (lf 1335429)) (node (lf 999903581552459926) (lf 1008885487811264528) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 11953940559313576148996) (lf 698136016963354636) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16040927463) (lf 1153012773199069192) (lf 16040927463) (lf 16040927463))) (node (node (lf 79791760605869319544422404) (lf 1135014318145765392) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 3825541129) (lf 6641539521041959993372) (lf 3825541129) (lf 3825541129)) (node (lf 1958087) (lf 747682760361295894) (lf 1958087) (lf 1958087)) (node (lf 16040943791) (lf 1153055654958497812) (lf 16040943791) (lf 16040943791))) (node (node (lf 96216999387271) (lf 900827139132686376) (lf 96216999387271) (lf 96216999387271)) (node (lf 1071961176664227982) (lf 8855247890182446678046) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1777753) (lf 1071947981182058534) (lf 1777753) (lf 1777753)) (node (lf 1711436585126035516) (lf 17181818990) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 118207768879239) (lf 1080987066810892384) (lf 118207768879239) (lf 118207768879239)) (node (lf 12416622761) (lf 8265042160611307880494) (lf 12416622761) (lf 12416622761)) (node (lf 15101321375) (lf 1071986464089030764) (lf 15101321375) (lf 15101321375)) (lf 3260709))) (node (node (node (lf 1409392645) (lf 3342703) (lf 1409392645) (lf 1409392645)) (node (lf 88255274378863047984037892) (lf 6198817661073102192664) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1646665) (lf 1044920335097200652) (lf 1646665) (lf 1646665)) (node (lf 132506789404841) (lf 8781623031379431981064) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 110512261177481) (lf 963853888912908312) (lf 110512261177481) (lf 110512261177481)) (node (lf 1044928033423917192) (lf 7895981168451274506268) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 16175079625) (lf 13153894427) (lf 16175079625) (lf 16175079625)) (node (lf 16175177961) (lf 129753378816036) (lf 16175177961) (lf 16175177961))) (node (node (lf 1224988445433233416) (lf 107213927055404) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 434227) (lf 774711499985092648) (lf 434227) (lf 434227)) (node (lf 15101272217) (lf 1130537659237564472) (lf 15101272217) (lf 15101272217)) (node (lf 3162371) (lf 8560262117887677497380) (lf 3162371) (lf 3162371))) (node (node (lf 48929945329673) (lf 9297843639466133225488) (lf 48929945329673) (lf 48929945329673)) (node (lf 1564827) (lf 8855401024664405458996) (lf 1564827) (lf 1564827)) (node (lf 1153045214564942040) (lf 8707493781512778776584) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3375413))) (node (node (node (lf 13221798021) (lf 3539325) (lf 13221798021) (lf 13221798021)) (node (lf 2751782919) (lf 6641602569237720039448) (lf 2751782919) (lf 2751782919)) (node (lf 15638012103) (lf 1130494775464869902) (lf 15638012103) (lf 15638012103)) (node (lf 9224444023324234301610) (lf 17181016076) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 13624500363) (lf 878300893853155356) (lf 13624500363) (lf 13624500363)) (node (lf 3020251173) (lf 8265042150715703230492) (lf 3020251173) (lf 3020251173)) (node (lf 14832836757) (lf 2015387) (lf 14832836757) (lf 14832836757)) (node (lf 8389566517) (lf 134152767569976) (lf 8389566517) (lf 8389566517))) (node (node (lf 29139004465171) (lf 1080971124630487086) (lf 29139004465171) (lf 29139004465171)) (node (lf 93091568025198314593222676) (lf 9298059825442386935848) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1827027) (lf 140750642962500) (lf 1827027) (lf 1827027)) (node (lf 3211529) (lf 8781623047872106397734) (lf 3211529) (lf 3211529))) (node (node (lf 828746454143238280) (lf 711647911062257680) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1548469) (lf 9298167937122211463254) (lf 1548469) (lf 1548469)) (node (lf 1925315) (lf 82472499068936) (lf 1925315) (lf 1925315)) (lf 3195205))) (node (node (node (lf 13355786375) (lf 878294295977984016) (lf 13355786375) (lf 13355786375)) (node (lf 2751782949) (lf 7896107267041817853976) (lf 2751782949) (lf 2751782949)) (node (lf 1663051) (lf 140747891392526) (lf 1663051) (lf 1663051)) (node (lf 1135039063399416036) (lf 130851414065166) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 95118293049483) (lf 900827138461597726) (lf 95118293049483) (lf 95118293049483)) (node (lf 8707709974640019669132) (lf 8264898036627138740254) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12617996332616565440534) (lf 1071946881670430756) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 7852597305) (lf 17181491270) (lf 7852597305) (lf 7852597305))) (node (node (lf 10537312389) (lf 1080973874818842696) (lf 10537312389) (lf 10537312389)) (node (lf 9002857885867424645268) (lf 8264952087519248678956) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 8389369885) (lf 1130531064315183192) (lf 8389369885) (lf 8389369885)) (node (lf 3424537) (lf 1153052359644790852) (lf 3424537) (lf 3424537))) (node (node (lf 10478164998020038606868) (lf 8264916043329066860560) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 140750240579768) (lf 891797947497889800) (lf 140750240579768) (lf 140750240579768)) (node (lf 16443580645) (lf 17180983304) (lf 16443580645) (lf 16443580645)) (lf 3424599)))) (node (node (node (node (lf 1335431) (lf 3178857) (lf 1335431) (lf 1335431)) (node (lf 319523) (lf 8855446040869469945872) (lf 319523) (lf 319523)) (node (lf 1630279) (lf 738667307118845964) (lf 1630279) (lf 1630279)) (node (lf 16577847527) (lf 7969876220142187741192) (lf 16577847527) (lf 16577847527))) (node (node (lf 92918464454791) (lf 878288798956634136) (lf 92918464454791) (lf 92918464454791)) (node (lf 101716168335525) (lf 8855148809891132719132) (lf 101716168335525) (lf 101716168335525)) (node (lf 16040681671) (lf 1130512368188047382) (lf 16040681671) (lf 16040681671)) (node (lf 62129856946281) (lf 129752439291926) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 11745239183) (lf 1008913530189774888) (lf 11745239183) (lf 11745239183)) (node (lf 3154452497) (lf 8265042151815214858270) (lf 3154452497) (lf 3154452497)) (node (lf 5973401625) (lf 138005219426342) (lf 5973401625) (lf 5973401625)) (node (lf 9445872513900345131196) (lf 7305658340891777351716) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 7895918115861830975622) (lf 1135039055815114819) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 101716906541208) (lf 1080959575597350958) (lf 101716906541208) (lf 101716906541208)) (node (lf 1843297) (lf 140754334613612) (lf 1843297) (lf 1843297)) (lf 3211559))) (node (node (node (lf 4630683653) (lf 3408249) (lf 4630683653) (lf 4630683653)) (node (lf 95119098552453) (lf 7379409281792660979736) (lf 95119098552453) (lf 95119098552453)) (node (lf 57730333745223) (lf 1071941932861472780) (lf 57730333745223) (lf 57730333745223)) (node (lf 132506789159081) (lf 9003074032256896827400) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 7379454313395251101828) (lf 1080947480969371672) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 3154485291) (lf 7379481341585722294300) (lf 3154485291) (lf 3154485291)) (node (lf 131956429357200) (lf 13288824902) (lf 131956429357200) (lf 131956429357200)) (node (lf 1990771) (lf 107763280150566) (lf 1990771) (lf 1990771))) (node (node (lf 9731940489) (lf 1008900880973979692) (lf 9731940489) (lf 9731940489)) (node (lf 16308936883) (lf 6641611585233067819048) (lf 16308936883) (lf 16308936883)) (node (lf 761939) (lf 972885282054144068) (lf 761939) (lf 761939)) (node (lf 3227907) (lf 1108019659758534692) (lf 3227907) (lf 3227907))) (node (node (lf 10330573028832560988168) (lf 6420169578360718196752) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 2056371) (lf 1008916274136842312) (lf 2056371) (lf 2056371)) (node (lf 843811) (lf 6051171642093026263048) (lf 843811) (lf 843811)) (lf 3359031))) (node (node (node (lf 1543577607) (lf 3441023) (lf 1543577607) (lf 1543577607)) (node (lf 6912598055) (lf 9297933715856727310360) (lf 6912598055) (lf 6912598055)) (node (lf 128106595147913) (lf 1130511268139532302) (lf 128106595147913) (lf 128106595147913)) (node (lf 68727060930605) (lf 8707691942095406694412) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 42333143932939) (lf 107212853313564) (lf 42333143932939) (lf 42333143932939)) (node (lf 7315234829) (lf 1008892084881031196) (lf 7315234829) (lf 7315234829)) (node (lf 14832672917) (lf 2097403) (lf 14832672917) (lf 14832672917)) (node (lf 16443662517) (lf 118760409858116) (lf 16443662517) (lf 16443662517))) (node (node (lf 83417800140907063963435012) (lf 963869282075697204) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 134702322573461) (lf 1134999473396219944) (lf 134702322573461) (lf 134702322573461)) (node (lf 1728715) (lf 1044943975603830854) (lf 1728715) (lf 1728715)) (node (lf 3457291) (lf 8781713119864653971494) (lf 3457291) (lf 3457291))) (node (node (lf 972878684850667656) (lf 6346436645261274316816) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 12685058221) (lf 698136016694919176) (lf 12685058221) (lf 12685058221)) (node (lf 8929278100447367282850) (lf 8781325793804024987656) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3342661))) (node (node (node (lf 11208417415) (lf 878300893047848976) (lf 11208417415) (lf 11208417415)) (node (lf 3825541159) (lf 963853888912982040) (lf 3825541159) (lf 3825541159)) (node (lf 59928551661581) (lf 1130494775867523092) (lf 59928551661581) (lf 59928551661581)) (node (lf 1135037413930598572) (lf 1153029266276384782) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 95118293049477) (lf 963877533244899358) (lf 95118293049477) (lf 95118293049477)) (node (lf 3154468879) (lf 6641602572536254922782) (lf 3154468879) (lf 3154468879)) (node (lf 135804250415303) (lf 828753601303609382) (lf 135804250415303) (lf 135804250415303)) (node (lf 206715971502136) (lf 16510550104) (lf 206715971502136) (lf 206715971502136))) (node (node (lf 1237015) (lf 117660831105100) (lf 1237015) (lf 1237015)) (node (lf 170428060811286) (lf 8265042159511796252716) (lf 170428060811286) (lf 170428060811286)) (node (lf 2072797) (lf 1130537661385048152) (lf 2072797) (lf 2072797)) (node (lf 3473693) (lf 1108004268877217862) (lf 3473693) (lf 3473693))) (node (node (lf 990878240020267148) (lf 783705505100316688) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1597507) (lf 1044920334828765192) (lf 1597507) (lf 1597507)) (node (lf 15906676933) (lf 8707601867903835865096) (lf 15906676933) (lf 15906676933)) (lf 3391835)))) (node (node (node (node (lf 1597579) (lf 3178861) (lf 1597579) (lf 1597579)) (node (lf 1368227) (lf 6346382606463792283672) (lf 1368227) (lf 1368227)) (node (lf 98531217821732469624815622) (lf 1130494775330652172) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16577781927) (lf 8560181037701221892104) (lf 16577781927) (lf 16577781927))) (node (node (lf 110512261111943) (lf 783709901133471768) (lf 110512261111943) (lf 110512261111943)) (node (lf 128105521160359) (lf 6641584557038233780252) (lf 128105521160359) (lf 128105521160359)) (node (lf 16040648847) (lf 1130534358420930582) (lf 16040648847) (lf 16040648847)) (node (lf 1657386792662171752) (lf 7305658333195195957270) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 11745222791) (lf 783720904101576748) (lf 11745222791) (lf 11745222791)) (node (lf 7583670313) (lf 1080950779504328734) (lf 7583670313) (lf 7583670313)) (node (lf 5973286937) (lf 891813891691561016) (lf 5973286937) (lf 5973286937)) (node (lf 3129454) (lf 1153012775078117412) (lf 3129454) (lf 3129454))) (node (node (lf 963857191810515078) (lf 6198790635077291409424) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1414163271698956314) (lf 9298167915131978907694) (lf 1414163271698956314) (lf 1414163271698956314)) (node (lf 193520556818524) (lf 140753461534830) (lf 193520556818524) (lf 193520556818524)) (lf 3326247))) (node (node (node (lf 10000343173) (lf 3187075) (lf 10000343173) (lf 10000343173)) (node (lf 125906229502117) (lf 9297870665461944008728) (lf 125906229502117) (lf 125906229502117)) (node (lf 48933166948361) (lf 140747891376140) (lf 48933166948361) (lf 48933166948361)) (node (lf 1049465172316979368) (lf 78074720927756) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1138699) (lf 711654507528044572) (lf 1138699) (lf 1138699)) (node (lf 7181033515) (lf 8855220867485170778140) (lf 7181033515) (lf 7181033515)) (node (lf 1728659) (lf 15570526312) (lf 1728659) (lf 1728659)) (node (lf 16577880275) (lf 130853024677926) (lf 16577880275) (lf 16577880275))) (node (node (lf 5570207763) (lf 1135014320024813612) (lf 5570207763) (lf 5570207763)) (node (lf 31339638464533) (lf 8855220874082240544808) (lf 31339638464533) (lf 31339638464533)) (node (lf 778267) (lf 1062957274601717828) (lf 778267) (lf 778267)) (node (lf 3350935) (lf 7969876236634862157862) (lf 3350935) (lf 3350935))) (node (node (lf 119307280507029) (lf 8264843985735028801552) (lf 119307280507029) (lf 119307280507029)) (node (lf 9224227824150015983770) (lf 8855446071655795523656) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1990885) (lf 8781289765007005958152) (lf 1990885) (lf 1990885)) (lf 3359035))) (node (node (node (lf 2617368583) (lf 109964249595939) (lf 2617368583) (lf 2617368583)) (node (lf 127004935774343) (lf 8264925054926368129048) (lf 127004935774343) (lf 127004935774343)) (node (lf 128107668906181) (lf 1130522263255973902) (lf 128107668906181) (lf 128107668906181)) (node (lf 110016382146554406048989228) (lf 7305586271203111387150) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 42334217707533) (lf 1080949679992627228) (lf 42334217707533) (lf 42334217707533)) (node (lf 130303739125925) (lf 8855446047466539712540) (lf 130303739125925) (lf 130303739125925)) (node (lf 1098999269854691476) (lf 1130511269615927332) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 1135041812513980596) (lf 134153572876356) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 10268876947) (lf 1080962874132037667) (lf 10268876947) (lf 10268876947)) (node (lf 134702591025317) (lf 9298239969427482083368) (lf 134702591025317) (lf 134702591025317)) (node (lf 1663131) (lf 1071965573368102982) (lf 1663131) (lf 1663131)) (node (lf 3211535) (lf 1108019661100711992) (lf 3211535) (lf 3211535))) (node (node (lf 221195) (lf 756683907336044560) (lf 221195) (lf 221195)) (node (lf 16980091053) (lf 738675560167014408) (lf 16980091053) (lf 16980091053)) (node (lf 7047258181) (lf 107761266884616) (lf 7047258181) (lf 7047258181)) (lf 3293511))) (node (node (node (lf 1122313) (lf 107212048007184) (lf 1122313) (lf 1122313)) (node (lf 57728185999399) (lf 8265105198911463276568) (lf 57728185999399) (lf 57728185999399)) (node (lf 12249124496039062568972) (lf 891797948303196180) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7449960495) (lf 107762072190996) (lf 7449960495) (lf 7449960495))) (node (node (lf 774704907278172292) (lf 1080950779503992862) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 25841409253391) (lf 8855211861385427648542) (lf 25841409253391) (lf 25841409253391)) (node (lf 135804116164759) (lf 891803996086911014) (lf 135804116164759) (lf 135804116164759)) (node (lf 1693417238545760312) (lf 134155988795496) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 1677910023) (lf 131948912148547) (lf 1677910023) (lf 1677910023)) (node (lf 3825639449) (lf 1080958476085723180) (lf 3825639449) (lf 3825639449)) (node (lf 6510338135) (lf 1071984265065775208) (lf 6510338135) (lf 6510338135)) (node (lf 3408159) (lf 1153051260267364422) (lf 3408159) (lf 3408159))) (node (node (lf 1302559) (lf 7379508356586416799760) (lf 1302559) (lf 1302559)) (node (lf 680003) (lf 1071941932593037320) (lf 680003) (lf 680003)) (node (lf 15369543845) (lf 1153011673687425032) (lf 15369543845) (lf 15369543845)) (lf 3318163))))))
set_option maxRecDepth 524288 in
private def p32307 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e943ca50ef8c1a019c28550d78c2a0a8423190d6a1db155c28150eb8802012420a435b86b60d4c1df50c1a182023a874c6470cbd439e36086e2a1cb1b041df50e389ce1b92107c20f21114286309840308a64282870c5c90b96008a868c5f121a14096201861108a6409286fc6090d054376304841ca1b7016c20e50d9843e09a286bc5f10c7d43563ed90668127192433940918122000404950d385f61a0a868c4490c71433e3069050a19b0fe486250cb8ee61dfa864c2c9077d415682a87cea18f00b485950c5805a103a816c6152059430e17c8258a1831d543e487e120cd42fe25e850ca17b3fac3ed450b8a161e7a85dc617106242e62e68692a16f410c40b50b585f60962859c3f90bce103a285c7c90fc21072284c5090a9e142a858c6bb0bf6175a857c08f0ea71ffc3a950ad838601ac05c50ab8c3a01bc21650a9807a04c437450a78bde18fa39ac2150e6942960cd8199001a045405a50a38f321d8641a8760a14313e421643a3801a00240ca436f855211ac05d436b86de0e8c1b5509f83ba16043908f99040942762c884230a053fa603d8fe8a13705a42bc84de833b116c2f886388333067400a8198a133426484d8ead05123b2a84dc28d052a3a9284ccde51bba0a2c6ec4679828205d233ac6790b7a19d284bc5ff049107de2bc81f6899313242b050958c921a4a849c6bb0dbd424635d85fb0dbd046608c8022a11f16ec846c5bd0d2507ee0f081fa903b037c56b47318f92207216cc731102d08be10a803105b208ba0fdc57903f5422e0b88368a113031409150878b221582374c0c501f51b9637285c70dd142160b0907a84d7087c30f826aa1070f8c7fe420f8b2a083a42ec3a5075a0fc23e3c85d073e1f2c3e3508186ee41fe42b87bb90761eea83ec57909b23e3a83dc5791f1d41e617482f1058603e2108c3e7042141de0f081faa0eb031407c507383ce078407c507184420b0c011505180b64142837cf95072a05d2836c3e307d541ae02d802b20a11f663a687318e621f6420e5069802e175a833c60d083b0fec20e5065809a137a831c3fb00ce107a830c05900ce389282fc3a707720b9a82ec21f0c36175a82dcfa50e99416614e861b00da099a82bc08d0f171e2c82ac8410e9d1ea641a87a8a0a718b412c8fa5102d1e9641f87a4a0a30fec20e808d209f1f6441f874ca09b0b04183504b8d86158235fc5d70e061afc2b050498e2619ba823c45f0c712116307863a8e8321143a088030b3920e642486f90e8b1d1441c440d87f2103220cc3fb083141163c49043907e1f62820d0411d7a09bc7565041850e09ec751503f842a08ba81ec06b016913162628560a0770f1c38550398c1e18e281bc21f0c36175c00c82688e6b0cfc2f080350461032e16080cb0245040636e871881fb03f400581008e3707740bd82048db31b6436985d68a730f2c32e870e890b078c107447f88fe14e424243f58e021c6438d86bb0bea175a1f9c21d008217f41af82a3048d02f61fa83a107e502ee05e800901751cce00387350e6540d606480faa067167c818c723205f3e5c400476f90761dba816c21f053e09a2815c5e1045d40562019014a053123c7375027897a141a812c4f70859408e30a8268a04317bc31d501f880208740278022904f0b0417344fd907e209a246c487091a13f42b0501d98d2319c2b0501ba02e206280cc5ff009e10523eac7ff0fa9405e420878aa02b13e4226842c9fc7050c1df479389ee1b9a39fc73f0f2503460f380d08efb3f8c3be5013846e008a406c491091e0c323a5c7870b3e1d2c4065003a0061df2808c67b0619403e30f8268a01b087c135500b828a0652804c14103291de62ba8778a00f0484186500587ba07e2801c853100140060b7816100453ffe0af816b00453ff6160830c83f315e40fc4ffb9fca167a7fcc3951f8908462ca81e3024208427fbc21f0c4209aa7fac3d307e13fce25e84e29fe31f443adc8350eb53fbe1ea83f09fbf07847ef47d382b21f4c3b4c82b0ed1208e41a88229fdb1c0438d4feb90821f3a7f4c62104d13f9e3b988028f47211c3d14fe59f3a200a7f1c85310851fc640587f09fc31d143f74fd783c23f5a7efc3d303f53f763ea87ff0f213f6e1e88fbe8fe71f3c42087f29fb31ecc41d87749faf15ec1f081fa9fab1b3c1e3870c9fa719243384fd183c6083c42b81770e8a1eec1bb485190a2214c3d74fcf85820c2277fc6110c713bd63678f109d9316ec37146438c861bb43778ec88c873b2c3788ef08c8319042dd86429d9f3b3c77a86f31dfd3f363a4884c9f97034c3288fbe9063185c37147478e8e20c27e4cf9710853f1e7ce8fbc9f8b0f441f54fbd878a3ef27e1c39507d53e4e1c88f929f83088411183be9f7f0b041764fbd8ade1b3c3864773908e1dca7ddc23507ae0b9a3d8c8470f613ee620284070ac13ede1a88fb29f6b052c36384de9f670b041eb83be9f63076c2b781ee9f5f0f640b38f8e9f5b0cbc1bb4fab8ade1c327d4c16d03b13e9e3c48fa5907e1e52407c731101e16e27d1c14100453e860f182109f3f12f426f4f9d908e21127cdc8530ef93e6642d878590161e127cbc85310a13e561c78f93879e0faa3bcc3dd03f51d263a487789f230f842bd81f983c205a40fc4f8f83c207e22d1c0b103b116862d185350b413e3632783b90ac1) (ReplayFast.packedGroup 6 0x46b62248414a357188413351a780aa469a8d4c42f0c7d469e855904f011546960e1903ca347122c84350b7a16e10728cdc05f2335468601882d3207d467e01b833f046146762358041054e42b28cdc0c102523c628ccc5fd048d465e1eb8fbea32b17cc22b86130c7d464e0b68f9ea323062c0a4518f84f60be459c518d80d6070405c518b80da13928c4c5f30489461e1f18f948f4b179c01b87a4a30b405c40c862ca10f12f48435183807217ac207833f23031f5c39f8230a2ff00e42f59100a2fb019c30690b4a2f7450c3c45179850e10f48ba51778f1e1da40ac51758bd640fc7ee840ea2e717fc1234a07940e269c0be89cca2e30f441f583ad05d945be021845d016d45b62ff8244a2d701ac0e080b2a2d3010412047a58f4a103a8b3c5950909459688990b0a2c70b3485451618072103a8afc607050209628aec7b906ed456e02c828122311e7e306806705f61e7a8acc30522af186c8064853860a214a263c4cf098d135e03284d6a2ab16743ab8802a1e7018485582fd21e519163228682a2a71714337515187ca0fc27f8c5e3018200cc16b80e91fe210328a7c21114bd453630785ed0d4218ea8a5c5ed0c7545261b084daa28f0f8c1f751458ae213728a1d0430e691fee32487faa283060c0bd8b14948b29145a4817d15d544fe2ef8812a27b0be412c45b384b21e647d29107102e16cc34147378e6e042278cc2f91e313c861e98f8e9e2b00dc8594ecf9d9e3c8413d8f148e6f1d8439b50bda17a107a41dc06f107543a602190e899c733846718560a277165410651318e761e72895d0b10bbe00dc889c81922033fac20750e98be2105286ecf9b0409430e02f82f90c0e0962858c5df0c59429603090468f3f1e7c39a50a38bee1052829c6c50bad03ae0758022a08f1cd430682f90f3d40ae39580bc9f1b163c7d04f198212428c12c479f8fc21e7c12c4ecf852209dc78c48538c36099a423c037081d21063b48006907f1884216483b8c2610b2419c61f0dc520ae22591308217017c085481580e24292409c60720a520462ed910090171c147c646438c863b3a404c05522251ffe34c90e88ffb016486147fb880242c23fbc2152055040638081008feb17c482341ef83b607ba100c1dd0401081e0ee8206845b08541164233842a08ca115c215045508c610a823083e3076c0f841f383b607ca0f5c1db03d507b60ed81ec88230fe4208420583ba0812101c1dd0405107e1fd841e84b3085c12c442187f610823e5c43d22551ef63e587bc8f0f1f2c3c3477b8f961dea3f4c80b10111f2640587e88e7b1f2439e47ad8f921eb23aac7c90ea91cee3ff873a8fbf1ffc3ef40c39066030a3f3c8330fcd1d964198764807720ec01d47b390761eca3abc8470ead1ce642387388fcb211c3f247c190a61f023dbc8530f6d12ee41584ba8eb321043ac472f907e1cba2dcc8150b711fae40985b88f8b20442dc45438ffa150a3e1c7fb0a851f063fa85428eaf1fdc2a144bb8fd612ea1cfc7c5073d1d0e3e1839e8e731f041cf40c38eae030a01dc7430075001e39c80068e6f1cdc003472f8e5e001a39dc73b000d1cf639e800683ef07840fb50ab80c243721b7c1cd06dd425e20190aaa0cf087484b5059843e4162117c5e5045d1cd6033906685170a2c39a4fc587c63f1280ac07920291de60f08778829307940a446c58e061b12165c2210595099e10f826684cb087c13241f583c207d20fec1e103f9092610e8248848f08741234243843a090a122c21d0489098e10f82628c9f1c1432747198e021c6238bc7010e2d10b6201842c8677088c19d4241843a0902106c1e30419084e0f182128417078c105471d8e021c727d5c3cd1f5510562008414a27301dc80747638c3a1d8a816c077205944de03d8ff6a033100480c5135804617241335133897a140a824c5f520910bc6239856085d70bac1d282f0a263010c20185fb082944be21e87f8a25b0304084512b806e1fe2829c27b20a544a622a840309ee42aa893c5f721d509a610f861b04d14496036829d201d1e7e3e4879ea2030a448805053842e0bec34d90528a17181428551238c0a0b62819c581206542de85b862ca243155c2865115843e187c132500f843e403a26bc3fb2229132626b84c8881f0fe420750c587f2177c862511f824e023288ec07704d5446e302841c8b6716cc3165119805206bc04751178236008a88ac4e9083d42d610b90b48ff30fe42ef840e8fdf13ac2a187ef10761fe2889c607218544460648560a21f177c301869b0c594436096808ca217192c2b047318eaa1cc431651098e621d52880c69d0c59428682a808e906b071c880482fa0b60222414c0792141131e2638560893b12742b04763880601e4280842c82170be430683fb221220a441788350f921f743b184210312042a884c6470d321a0a410c84110411d7641f875ca20f20d441450e985ae178c23b90e8a20b1e5419451038392440601f80b8a1ff1a0c3cf87c9105d1efe42987bf073d434630990d0a187085c13c90c2a1fb17b432486a10ce543ee3aa87c90fc2106e1fd841aa1f3072401f80b49fd3087c7f45023837602e2272c21f20451386270854709c943de3538844a1eb1074879c1090ec21f72878c6110c7543562ab85510a051f3e31d85d705921a1c18647a58f9e210403390d48f2b)) (q (ReplayFast.packedGroup 6 0x914136829905362f4c617802d08821a743029164a6570e9c1dc82ed186607940f38c371246087c995802304da0a1c2e082451831248e61b8c330bb60e9c1dc82ed03ca0ebc0f38c1d06120bec48f82d51832087480f80231846100c61380670866204a48fc1e503ce248c48f8022a657180c2ed869503ca079c10f80230802100c6118c27086618b440b904326664cac99ac2d518314cce10f81e503ce4ccc136829317a6010401185c104894cce0f381e5203e308c301821f2662008c20185c1184e0914219829921b62f4a998c1e703ca407c611804100962f4c608844122554cbe047921700b6303c996c491184d4cae2018c2708661294494420382fa080a080c57707b60402994c35f04854c9e07281f0a64b17dc2fa84da8443088410f8306a64715e406680c50ac20ea483b53218ad2494298fcfd7008a4bc20c9c1910326008a98ec58103b615a43ab531b897a149426e436386c60c3a98cc2c706194c5e36a86db0bad4c562c09313a54240bc2ce53118b260634242530f8ad24c02986c56926023f9c2ce530b8ad24c04984cfe70b3d4c1e1039305a006167297ac52725e944862c8912109414c0e25e859108461494282909f82ee427a980c3c901b607c2049c6a501254bfe3518308a5fb0f8438c52ad8af64ab2978c57b25e10c3e2fe824882cf15ec0b3430b861e0eb418552fb82d207da96cc3d925b14be608b92f78d1a0c3297ac16909b94bce2ba8fae82cf059c978c3e11f1d4b562b992d4a5df19ec12592ed87c60c22975c5671fa94ba62618148a5cf0f8c7e152e58b1a14bc2d752e387aa3fb2970c3d303f14b7e0398262a5bb19f4391c5890e450d3e1e1822707120d3a96dc47301a14b660b381f4a4cf052c93352d787c63e4a96ac7291fd942e62e390b8a5a715ac38752d186c21b7a3e3c32f0f8e1c82967c25b072d4b361678346a59701dc80452c989aa497a907c6c1241d4b1e1e7923e907320e47d552c58df2490c390501182064042961c5f904851d0e3dd8742a5831ce43dc8372a46715c491952bf90ae212439085350e1d41ee1e9907aa06b40d426352bd8cfa1c7a95dc67b022e0c3295cc14b0a1e076281dc6cf20754ade39380bca56b090c959c5fd0bf21c72958c5770e314abe32e856b0e214ab61f08fec8a7315ac29c50a981a60c2418782b521520b6c11282ae821b11cc08647eb8e761faa955c6690cc6175a954c5850e414a9e1608117060d4a963679294a5473e5c950c5810e414a0e1ee80f503ea056c0b28095015641c4941529b81e64a6a94fc23506c94a7633e8722a53703b4011410d821a034294cc2350555495615a9254a52f162439047c98f9211ea94ac32f24f54a4e1258374a4f70f1c93d529186ee4a3e3dd8780a51b17ec20a528b8c360992944c72124861bda943c3dd0aea4892941c0f525054a164218fd4a50707d417682e702ca49f2940c2ed24ff0b9c93ec5f9048d49ee1a587b310921c3293cc3950136075a93bc23524e649d638982e8a4e708d41b3527187a248fa937c4bd0a0949b683f8374a4d703d47eb52699faa2b0a933c6c706d149961268374a4c70cbc12683750f76215c390526182da0da292fc58d0b5d497617a8374a4570a8c915525b87aa48fa91cc3e72471496628885a0a4af1c847cc8206a4ab089417352539f2e1c82928c15303dd493e42a8f9d1fa949361b6924b87660ba2924c3ad05d1491e0b88f8ea48b3f2438652438e8a215a920cfc90e4148fe1f183f0a47b15d4790523b865e1efa919c58b246548b6916847ca473044c7c652378a5e15c42d75235872a02f2919c5230b5d48c61258308a45f185413252238e8a21220d9d223036548b63f38776a457010405c47f18fe2216a3e4c7c9109948a62fe8242a44f21243a286fea44b03d483b52238ee61db2910c2e7243f0b14337521d809a428a90dc5f304853a7e2ba8fde9ba715d483b40659d3e374c03380651ba1374e74f8e0300c6374a74fc05700b2016c74f504f80b210e4306808f209e107a90cc5eb234120ee22b883aa42f01540958088a42b06b48cf878b01213e8e0388fa2a427183412c5211a34204b482b520f82860cea906c07322b1482e015812d20ae4782904c12d0121481e30785f30d5218f2850c02d0362428485952058be618ea901c5ff08b243aa429c07310a548063df87af069547fe3a68fa5101147b601491eca3fb0cfc11551fb8d5206728fcc2850bd20d1404491f78f1608c28e2c04b238945862f59160a3eb164c7d051f38012091a8f8c5ef053e21128f7c42f0c7147b621f840ea3d71af419d51e980ee43628f3c04b0bfa0d8c12351e58bbe44028f1c12b20a147862f091a0a3bf0cec2df8246a3bb181421d802b23b7178427951d9804e41428ebc02d011d47562f086030d3646148d0511f804e015488f51d3852e3fa28e8c4f9088e20fa279c731011913c627984f10ac145de8bb8230a39f111487551cd8be2116c87551cb805a41428e4c4810f871f9c3e151c78bd24682272c29b09c946b62f891ac893b126424e50b58c1642d28e2c2a50be6470e1ae8246a383182c3fe51bd868246f28dfc5ef0c7146f62f48230a3771f6404751b98c1609623cdc7690f3546de2f8845f0c7d46d6046905b04b146ce880808ea363119432044538c26114c31f5101a2021d3a8d7c6150c7d) (ReplayFast.packedGroup 6 0x24963238699183217940128285207e405c40c87910ea61e2410a800f00220e9c1da8d5b185e185414f8c21124a308c1fc8c3d101e1adc2eb85ef0c6630ec1b3834116e130f63048c3d184e40942488c2b181e06c490b49259842306410a800f00220e9c1da804d0be230441b285d7067e1adc4928b610d02203a6adc6030c5a10ec89b8c269a7f0e9c1dc82ed03ce078c5958b3305fa303c685c4ad024524b64968c1496ff079c0f1933e925b112402183a707720bb44918cc90d3247c40f381e3125a2dfc117878d10461ea43ff8c33267e3152619c2fd02520ca25bfc04303ce078c66e847716ca2cbc17e80a30246312a496c0430d3224b466e847716fd24b61368043050e09bc61984771a7624b467d4c338d322dfe5b28c3316fd33ae23b8b2e98cb053439d494988ee1042491c923199124b630a82669247079c0f2901f089201041d383b905da191c34c892d12922f4c4918c1d04ce180430a8c2f05264cc2491c2791245252634c82d7129211dc5b28b7f165e30ce18b84ad13d9252616b869917d604b44a48cfb04ce188430a8d331a7610ec1498b2d166612cc4eb494985f609e4595492d8d32012c02081e703ca407c012826d125a0b5c4a48beb18f604b46198cfb05f6182c02c83290f2a0962619c26d03ce079480f82970536346c69d81ad0c062fec408910924112fee21d91371a65252623b85e30ffe24ee41287d5082124b613686990c8e01045e98923183a0a6c61786032661248e17d860b00b243fc12c4449874e0ee417681e5075e079c224892d043a089480f93430046100c49d894905ae4cdc61b8c23184e307449183090d320bec617894f054e18dc5e984351281252620183b903c20ebc6198d8f1a7e356c5fd83091a160bec4a480e511992fee304803304da0a6414d8bfb1af604b421a805b011a1a6c88490b0927733141d383b905da079c0f2892d043a008c1128449075e4cdc184893b266924b622483a707720bb40f283af03ce47c44968c65061a0c2410f802319d64ce461b8699127a4cac61786b3187d4ce62008477196133ae8f881e1119230cc67580dd01c621cc99c8d7b026a4cec1428bfa98cb47c40f281e703c6247c99a893b1b1e33ac17d82fd0062342c632821f0246008c09285c92672099c6bd826d267524ee48f892d08ee24ec2af81e50aaa079c823821f00464d1620184a0927707940f381e3024612b425393490046170c49d841526894d26200893d268b1a646a15335923e07940f381e3186630dc34c82fb05fa3074607821f0246008c256893ca3e347c499a8c32a3e30b4c16b8ceaa08f411c17e82f91a1d411e2af85550a9a156c62688c785f64072224c3a707720bb40f283af03ce47c42248495060e4d14463821d203e4d0c0118403269230746078c23184e017c8238433086a30bc1538bd2a6930b5c9a5891e918f0ebc1d383b905da47c424a8307089207940f3934905ae231c48f802308024d2e496847719f60be462a5349983a303c60c82f905aa247a463c3af074e0ee417691f1092a0c1c224934903c20b5c46385c3125a11dc06e8871094e12b420a893b0d3a34ea9a4c2d7123e172c2e186a912760c6c4389347894e18e29a2d1f103ca079c136934505ae247c18c934308964d1c01186a912754d1e354893ca68707940f39342a68b09b460e826f04f630648c48c2ea687091410e85c1004524b60f281e7125a24bc0114d939b2609bc1428be29b27336413c8bde8897112c143827b19b1112e674826f1a0d11261d383b905da47c40f281e71866342c6c98023043a170c67582d304de24149a18d3f0892356c3068c33043a33ac169890503c2231c01885c3125a105406e842f10e241440578bfa889310542258449055d4d0e685821d19d609bc61992190f123e949a1848f1ab54d0e30680672685364e1d383b905da47c46858c330802100c69f8d5b006618340338d9319d60b4c2f5826f207e1e247d29343a27a12546324d939a16100c6ad860d080234fc01985c1048a09241368d931af60a9c5fd812d086a41426c9c26d1a16100c6ad80670c1a100469f84331b264d0c3ef841ca687019c30681e703c61e74861825918ca0bcc99fc1350245364e2008d3f0806356c219862504da342c033803317f60ac4096835f011a364c3a78feb216547c60f281e7043e008c20084030b8247c46198d3f1ab600cc99f8ceb048a09b414c829b17f635ec096844126831814828533f880234fc01985c10c360784169892f1192037499c8d7b0d524cec13682850c7a11a45fd533b880234fc2f582d30066100c6ad890705422fec21a933aa67321cc2018d5b080234fc21982870fee24a44838791015e1d4c5fd805b011947c62008403266e0b542f2892f2672308c613803923e230bc34e860508660a1c99ed1850fed47c62a6840105aa24bc99c8c230072100c61385e50b82186c1d386a9127a195461f893f0e3a47c487b91bf184209b4150842f08ca40fc5e98c2b0f22016c0d890aea6730b542f285c10806100430d83a70a9a00c423b8d33267234ec354893d0caa353c49f871d21ee46fc13682a1085e2fac99dc05b24214ce616a84010d3a24f43558d4ea66f1704201840103c24cdc16b892f119211dc06e8cdd1a6621cc122829905362fac69d843b0d3a24a4259893ca66f308c6138c190bc6))) (q (q (ReplayFast.packedGroup 6 0xb5c01280c10b9a1cc469d804f009a33a46428215050a08bc3c4878d0f221cbc3ad875301ce05340444731825a10d441145cd8d3a176c149843b0c0a1cc488f4051804a123c09682d71aae1a7414980510f2e1e9c19482f3092a3164861915719fd01462ed855f03ca15542a6855b03ce3fac80b822f19c6407c699847708821032007c7910ea64822002c00f050a17948d087910ea608ec2248025091e0014908911f00b6125462c40058d520e9c00282850bca46843c48fa50c1e0b5c1dc82ed00a210d421c85cd033a34da2e6c6a90c1e17343fa8d468b9b016c35482850c1e17348d8829f0fea33ec306913d092a31522e6c54d074e1c7411283b506ce202c1a085cd16d9202e3fa8d1a80a30a142f291a10f221f5401280510fea252469940518a9a156c6a9843f20ca34ca002c2850bca46843c6875b0c1e04b416b80250bde01440748005242210bc354863880a3009402884798c1e47ea028c4770bde179430786a90c720a14217844f2422016c699400f8476183c22481e50a9a156c0f3800f08f2014480f804b0be61aa431c846509b91f3e2a6855b09c517365b8865516e5014616b8025074e0ee4176854d19b201643e7871d19e21734307807f0d522e040ce86cf00a205cc5b647cf84da04b42f785cd0c1e1aa40ce863919ba10bc2f1840d20aa02322e6c60f08ee47ec66e4479801e0b5c03f823b074e0ee417684791b2617342f790f719e917361d3854d0e3a2cd467a86a7166619545974479847611241d383b905da07942a6855b03ce407c02585f308f2173499484e28b9b0b5c67b8d1b04f233aa23cc2d7051e1732007c23b001e11e22e6cb2f21ee11dc6a744798c1e4362007c00f0476183c09682d70892009414d920d1896030435484790e9e1d640748477033a337223cc055051e0094046892d242d003e007829b053e336a007c23b0c1e04b4224800f00220e9c1dc82ed075e214c133880b0be611e42e687ce904711dc7f8480ba01e33ca23cc8530c1e00440f281e7203e17cc82e847918a2346c23b91a91fe111e61da855b201e2bfa11dc449001e00441d383b905da157c2aa83af0a9a0ed42ad880b08f20c2411d826d10460a14149828f13e224ac6778d7f127634aa4f8c3b50ab630646178c21127717cc30a900f1a7d24ae2a6855f089215542ad880b07720ebc23c8309047609b4411828505260a3c49d830d004a003c00883a705da04b44958d7b08ee27c26bdc2d7022e27b2495c92b1a76178c3ff8477086a209641287d5081924ae30483fb05ae191c30a8d7b19b6346c2f985e30ffe11dc2eb881f12561adc4074d7b8c2a0ed42ad900f19e617cc69fc5d715ff4ca4362493b801e00441da855b009e2bfc6744823847609b41dc83af08f20c242a685550abe156c4058449001e00441da882312761024416828717ee2bfe30a85f1201e175c362845b214d24ee4118bd308f2332434c864705e62fac3ff881f09fa437c57f482387720ebc23c830d022e112402183b9075e11e4184823b1992208c41682831a3644946a5482387720ebc23c8449008247c42a6855f007e1a64323823b06120bcc01285550ab6208c60c87ff103e13f43418609101a338a411c69904da15342ad82870506208c23b8c2f184211a430a90a706de137a411c5e30c8e24ec32f423b88f21124012823b104620b416a85e5207e1e2427e8d3f17fe010c6a14d3f85e60ee41d786470d321a0c3048aff008620346994aff87720ebc4068bee90470ee417983af061a208c57f86470d32342c5e987ff103e203427e90df17dd342e0208ca495ff2ffc0208cee9047178c01282d5207e1e243c6879109fa208c3ea8aff129230da57fc6470d321a0c3ff86092659248e80b87a6905b20b4027804317bd20b65f5804119b908ee1dc83af08f20c2418682f30892009411d91f11246179481f87890f1a13f43d4882d06521a5434e86991afe30dc30a84911abe016c9088439086a35cc3fa8d42905b0ee41d782f3025a30dc40686470d321a0c3048c2684770ee41d7847906120c341798449074e0bb40f281e7203e08ec0968c371a7e20343238699184e182402d8683083a1eae3ef882c8477012c0f381e5203e0bcc01281e315fe08ec34c8d0b1a7e0b5c19487a70f5620843a987ff011231ec0d081a31ab70e8c6484d3f984610d49964d0b8d32079c0f2901f011a1d3c3a687511fd6410c3d4832905ae308c60885e323da42cc6158c3b266630bc14d861508ca429a11dcc371a860b5c23b8b2f04760a5c5b683811a552bfe0f381e5203e016c9968aff0922357a57fc69905ae0ca43d388210ffe27c62488d32924700942af85550a9a156c8f88c1919de04b434c83290f4e1eac41087530ffe33740268c751246022402d849119c5248e0f281e30342068c0ca8c8c88f3248c23c8ca4925b06b40d881a918ea3394646804d1052337421a8ce0924b44240464479925a248c23c826d1b260a1414382670c2a2fda23cc92d17b624944918cc90c8e47c434c85e5045e1e34411865f08f21ea4619892d025a47c41d383b905da079c0f189f11a16311a4f8c9f10272078c57f84a7092212ac65b8b79170a10e461ec583260d249649683a707720bb4224892319921a648f8854d0aaa157c2ad880b004a30645e985e5050a40fc3c48fa51a7e249460e80592169) (ReplayFast.packedGroup 6 0xebc248830d025a009c14981e10f4e0b4c62580c100aa0bf449080e5171224740a98196924326dc2568abe923b03940a78943128e1cca3d3c69b025a009c14987a70eb2405c5b98c4b0182015417e80e7123a24845b0814f0e651e9e09680270e9e1e9c1198c330652310c8e8904696e304b401382930abe15542a6855b19c634cc6af8d5305a6478457f804d0d361e343c88c7f0f521d4c194823305e60bec64a8d67223a33fa492c3a7077208ec173800f000a0ed45e98bff17be1a6c169828723c21e343d48c3317ae12445f7843708662fcc5f58aff009a2f642688c0306da0d1460586b116e108ee00783b903ca0ebc0f3901f04762f4c5ff8beb0d3610cc5f7849117ae0c3409482fd124a09b413d91ab17c524960f381e5043a100c01181e1124a2cfc55f823716d203945cb492583ce079410e84030046078425689d9136e27dc11b80e513d108ee0f381e5203e0ee41d78293088210ec6118d431a6604b43018491061a315406080551e322fec67d41978e9e0222007c00f17b60a4c6b1823b004e04b46a5819726823fda0cbcd4b17b6003c6b1823b03ce079480f8925025a0a4c1dc83af092220340cb874d0ea63e9440d8d73089a43d463388091a1e188485b50f58d36443c5c882fd18a942de6338809201a343a6b9cd73221e34da80ac05500ae317480a8c42832f009c904911f011a068462e8057032e310a7fbc02703ce079480f82931abe34cc7f8d10f0bbe444a6a5cbdb001e358c11d802703ce079480f82931a9631ac2ef8495091e3164880911e9a972f6c0078d63047604b47f8423b83ce079480f8c2b1846352c11d8c369a97079c0f2901f184600b42ef82930d36180c8878d4b102e309c82190da847700b411d4d6397b6358c34d8ff7183230dc015823b891e309c85b823aa1bf308c862c5f7012542de24a8d3e9fef358c34d8bdb0526009c09690df091e33226b1c92517b60a4c0078d63004e04b485b90c521ea3fdc67250f5874e0ee417381e1089a2b445bc80e5177142de302805b1b1e02346728753103618b485885dd19ba13446784d63852630ac60c85e10056352c613860500b642da6a5c293091e30dc6a58603024a18b48848d62a1c3065c64850dfa6824316149855f0aaa15342ad8ce32416475402c80551abe33fc8ac8c58a04b34cc6c78cdc9fef0a4c90591d500aa35cc24f8c5c9ac74cbc04681a100ae304e0cb8c12924b2f6c6b189251b3304b460a4925800a1a9434a82930abe15542a6855b124a36647f88ce323aa357a7f8c0270475366660c8c271b1f016c8ee4925800a1a9414981e503ce407c6c78c23186e309c016910f00b624926c7c1e703ca407c34a82931b32350c6af86051b1d366601381e703ca407c34a82930c06363c8288d329b1f009c6bdc5df22c9358e5ed800f1976001435284ad1a97124422683b9075e0c3469f89f51fee411a69fc12b025a303a689c067102533ae060812921e531c603090f496e70a1c8f0400f800a0ee40f283a703ce2dcc0078bd317d617dc80f82e717be0a1c8ea8bff0c921bb46018c0b0e261a8c3384c6b891e34ca5fbc04d0cf1003e149850f000a0ee40f283a703ce1bcc3768bf7203e0b9c0078c3b19e2482c8ea805900aa3664689915918d5003e0f381e5203e0a4c26c8ceb187e33d4638800f23c133ae38986b10ce931c60f281e3034206ac0d7819518e12fde2a6855b1a36351c6a78bf71a952dce287800508121bcc3768ceb05262dca675c54d0ab62f9c6018c0b180e2fde2fa86bb0e264b4426e4b738dda00b467590c50f9a3fac7d290431032443c6bd90b11b1e2dcc69f805b17ee145c0474d3f9a7e358a6c7c05904b20c6c0464d7b99d643147f58819221e1024287854d0ab6181430384db16e634fe6b38cff0d7620ca675c02d23c92fde02d841e96e7123c2488c37223e319a5b6c64920b92cd626e81e503c215342ad914902e9065e0f281e309f2065a597c23d05cd2bfe2fb8459082927c638984da9293016c144894893db09f44a4c1b1011d24ee0f281e721c124b635791b092571abc320482d8a1e1372411c5ed0d5e119431c480b8bda1a8431c47cf8be2117c8d745cd8f160222224c00f045d08ee1499340800b0014662423380ae068c044400588921734002855b0a9a0146021803f09b900162e6844904760014028802517e6202c2478bef0f9e11dc4168beb0bca01345ec8233202e206423c8bf70d3a0a1c30284370c5903a6060812901d1202e224823b000a014440584770f9d202e217882d17d6179422d844517ee2fbc34e82870c0a461411747cf889208ec00283a707720bb402882d7092a2f5c094813913d917361d383b905da112411d80050b9a2f6a119c5e5044a0b5c117823304da364c14383450c362fdc8538c028b9b01440218cb1008600fc16b84770b9a11dc233848f16ea31fc2198c850c1e1aa48df87ce8b9b119c2478b750b9a1fd665b8433197d1736021803f0f9e183c85381e1155a00fc02083a7076a02941548a5106ca054c5b64051804a2f4c0218041007e308c8f88c1900a230bc2e687ce8e6315342ad84dc8b9b183c23486a9237d01462f1869d050e1fdc80b8819091e309c21986050c59001660a823b08920094096800500a21734279849518c113ce02d869d0bb60a4c21d860509e5173602d83fb025a)) (q (ReplayFast.packedGroup 6 0x4b4623806917b50016002800f089608842e8842f08d211440578871053230546588cbf196e32a409485df1a26311c24a8cc890e302bc002800f089608842e88469085e09b460a89050252125462340af800a003c22582210ba202bc05483b903ca0e9c0f388c5004608741738d6710e1231600785d1000a112c11080b1015e10bc13683b9074e0784433886b182a232c17388c501ca21ca465c2a3070e32b2462cca5196200e42f590ff2431174600283a70772003c2e8804105ce2314049844b044209b41d78c151992232c186830909220a848b289049197010465282d316fe311c09482fd1b312316002800f089608842e8804104da17b446286a51196241665f8c15194a475466448cb800a231435283a7001e174402085ed07720b9c225822104da0ebc8b28491101a30546528cc9188e0b4c09482fd219d231600285f5074e0ee400785d100820b9c22582210146153433a84b711871ca438c486f918621bc219843d1aa5230e6998d3b086e34da437d1591aad17460f281e70ba2170e2e085c3004517460f381e50ba2008c2e7800510de19cc3588cd490df0014007844b04420ee41d382e7054626da3fac05f1e311746002800f07720e9c0f083af043a087c2e882e70ce6024c358830916fe411c48f88cb128a039461f444b8bee010c22e84148443452400783b9074e0ebc3fa821d043e0b9c225890510de0b4c1108b7f092a0c22110c21f183a0ebc1108c0f05f22422437c1e11186087460c80e512211fd646283a70772003c437804105ce00948ab91491a16305465882d316e61e343c887a90faa44bc65d8467165a1fd424784911992311c34d8c32918b003c437804122ae0a1c652486fa2ae079c0f2802310de09ec49d90d9195121be2e084032292003c00288c5048e241c43789f1121e45963fa8cb093e3173c2e0854d0ab6119c259866f13e23352483c00f075e04947c980b2918b078446283b9074e0b9c4838c1501ca244a8acc4311ad9455e65f9149801e00142af83b90aaa0ebc2f686af08d218f430786150c260c245bf84a096c72e4459c831f16c543fe7ee840ca1ef01049a14d63985e0b4c6744c239ac6308a87ac6ad0c75436e65282831959359e6b38c14a19f366448f50b78abe15542a6855b184e0b4c671503999520bec664501f98c20be46834ff799b20be46254d9993d2028c5954d73940a26ec07289ea9acf0b4c6524d6385a6337269fc3b9075e079c0f18123093e0c22483c1e503ce241448380228b9b17348fe4d2584f2433a635c5ed0d4240e25ffc6150c752fee14f914c97df162492b4be38d4219242f683b9074e0b9c3394bd7811a416c85a482f80b220bc85a4bd3827227624a1c1e503c2012c1ae81cb02e924861478d24801f003c65f8921000a0ee40f283a7075e079c2f686af12860b9c10e8bfb17a62ffc69f8c6b17de18ec11b829b00462f8c18482fb23de33ac4a08c0717ad34fe0f381e5203e24ec11b804b23621cc25fdcbfb1242157c2aa8d3f1a9f184c2504d3f97f60ee449083a712860b9c00286af0bda31ac4a34cdb983a343c67f8ceb189931ae10e81e503ce100c2278023046e18f25fdc3a70772250c17380050d5e17b45fd842f0c8208dc49d86389827009c0168c2297f712440f381e5074e0ee44a182e7203e001435785ed124232c465b8c15005a016c0968bfb0fc21d540468279051e32a46568c038c2a304a5fdccc9092232dc30490da97d732c421a8cb6936f0e9c1d783ea928f157c2aa84a0928700142a6894317d6156c5fd846509b5250e0f381e5000a1abc2f686730b9e174401180250b8a19d45f5894312420ee41d7871317f610bc232844f1806301c1848947182631ac66d8d4f1b3226dc69f4d4f983233bc670812d1a9718248284d3f811a024402d81b11aa526de61f874f202e26dc6a74cdb98d6308468f8d1b19b6016c2f5921098d70a141478cda98270a7c31d4c0783ce078c253812298072fec22785551242157c2504bfb800a1abc2f686730b8a18e25f5c6af0bda19cc2e2819c928724845e980050d5e250c33a4be79f4e42d24a1cbeb1286302c389821d0a9a156c5f38bf38096138a5f3c6af0bda07940f380230b9e19ca4a3c615032d250e5ff86af0bda2f7c4a3894317f6251c5f98be718152fce14f900f180d2f9e5f387131806208c3788bf297f72f7c1698bff077207841d78be30612364c17d921915561e3406e8bd98f520c924a3cbdf0c0218543098be31b262fbc17d806724323e9c12c4943928e250c90c49478bd600cc3c887d523de1032490c005124243f44a34b97972e10e421a8d36972f34cc21f8d5296c300ac0138c18936f0a1490c4947801e32fa1b1c04b06c524860078921197d250e136863a924b0ee41d7891c9243183c00286490d4a0e9c1dc82e70bf20ebc31d829b123b12543d3c3070d25065e14d863a801f00141dc81e5074e079c00781970476407c17390c48477123c11d8441087631aa11dcbef08662faa0cbc00f085e00141dc83a704760b9c4928443088210ec0cb8c2b1832308c613802b243a124460884d11a7e303c61d805523f206840d18c12832f2dc4664849105261a6c48e819719ca1e9c62e491d8d3633743d38c54832f1a6c2488293074e0ed457f804d09a20db40cb8c7518821e9e16991e1124630ca0cbc69b0772) (q (ReplayFast.packedGroup 6 0x4cf216cc60500b616dc16c910e8b6716dc0f08d5f20e6354c07e8025008e34cc1668ce1221e406c3fb410780fa16dc083821f0b661b5c6af86030d363fc42db8cc503ca079c69984010092008c3ae805323b51b5e2db93408b67087c2db8cc503ca07840f38025000600b401586d70d361d7487985b300e6008c200818520491d762af81e10aaa15342ad81e7030a338a36bc1e103ce061467745b383c2079c625818585ca03fa083c1071992181c02c85b705f61a6c2d9410780fa16dc66281e103ce33fc687869b1b1e3364172804701fd01f62db8cc5000a003c0048053030a01f40398071020e27c436b875d183a33fc64780270c0a02343a687532086206c26b890915fe340a3aec5b7000a01f40398107198a06144f886d70eba304c0138029184e30dc6088d130bba136461d475d800a014c00785b7011a1d347d2915f05f616dc303800f20a2357a36bc00500a6003c6178d071afe009c5eb4107892a01f60c2800500a6003c2db810700fa355c62c8c2701821b5c88f874d1f4a1d748618cff02120bcc17e8d5f198a17e400280190c92417435290b88daf10bc22090191a6501f60028053001e16dc03e843b0c0a4764302843b0b6e303c3ec86d680fb00140298009001e16dc6628c2f18c2009c488808d0e9a3e9403e8c9b00ee341c0c3c60d0ff901f66628c61185e0014004891119d635fc007818500fe05dc03e861b030e0bcc35290948cc719243518692830f3314004891100a616dc013808d0e9a1d748964107830a0014029800f0b6e33141dc83af03c6417c5b08921011a1d3c3a6901720861fec1fd866305e60c1c186807704b6041c6748c2f18c2326c10a921105a6030439985b115ca061c20f4107801e001402985b716c202343a6875d2086417c302841f1286312c60c8c8d018206240834943801e001402985b70c0a331490591cb21bd1fee6ab90b70fee3382331c663001e16dc5b08cc5030a24849a0800500fe0abc12f800f00a616dc5b08cc5030a2484046874f202e005c6748c2f18c248649088ceb1a7617a46bf8d870ff6360a490d05f000a00244888d57184e11042218d33218a2dc2488c43b087210d46b68aff1a75198e0c28663128d1cc662590ab19dd198e03f8cc50d4a003c2db8bd320be003c03f813913ae0c544f2418580fe001403d8185055e0ebc03a83b9060e014c00485b7198a123c40486631a0e336460e873119f5202622290a28cc7001402986631afe33bc61b8d430e631104905466396c2417c0028053001e42d43ce8753011a1cc41818b2b184611046b14185800a01d403d807900a6003c03f86630562123c43885b7030a20246338c61189a44fc62a48098dae1d343a98fa51036242440491c11afd24266838d0f221e33ea438c445203106162db842f2032304c3988185088224ec67d8c911286202463d879d0ea608ca0c2c731182630bc64d8d07203e34ec060843f03091cc6630844118a906160c28d6d0e9a250c1198c848daf447c60a46c59ff61c3a331c00500ea01ec2db8663091e411a331c3af000a01d41dc807b060e003c03f8bd28b6f33141368663209e244478c8cad000a01ec1dac26d0cc6413c78c8cad000a2444039904f0abe155425086490cc609b41da855b1222186c36b91e905260a146ab8c61193633a41fd805b025617e46568005185e0064004802701824174123835d06be321436281a3027a445417981090ebe1d8439987dd0ea216dc685808b1a7610bc80c46d785262482331c26d229a09b46058cad000a1cc45ed86630dae01cc03d89468cc7198c13685ed181632b448490f08cc709b449686630c2a302c13685ed195a001400482470e622f6c36b835f238a156c2a684de8daf09e44384663876a156c605826d195a001400491890bda091c00c821d0c76198c2eb86d70d8932b60238cac98171cc41368d930c2a33d48678c0a99eb1cc46c9826d050a185467a90cf8bda43d282bc04b09c1339667284d90dda33c2827c73117b53c66652828d197d32b62fc82e504891cc66568ca900da1cc413680051e32436a656c73104ee32b2057c615015d24ae09880048e6324ac0e681c708961cc278cc2e521ed24ae4958b35801200f400245c383ca079c2e1492b966a04dc002809900da09b4495891e966b112c136854d0ab602ec2338b349b33415488c4d8b8bd20d148bb4d67854a114a6a9c04920e534de1dc83a703c2079c07c80fd008e0ba2685c435083933de0f081e701fd326609b803d016d31be0f281e7043e01ec0114c3f8bd600e482b903e8b6b17cc2294185842e1d747d28259020e16d40c2872e965b162410349458bb60a043164909928a24245964b7f8ade0f343874b2d87720ebc0028073061201a45ed80750d5e24444f884a520722ce24f8c005001232fc2208443087634cc57f8d52928b24241dc83af0d5e1ac418684a5128a31bc2568005001e2cb45ed89f11b152cb6225806f0176073443749f18526276417e8d9e928b0ee41d7830d188e30546648cbf231e33ac6548923196d24ee22084431a6d248e03d91aa8a2b14540be8c98923f32fc13d8ca8922309e41498d0692131a8c66a49078b124a5c7cc871a920b2dcc465c92306512316884881090e30a3c67b484185f6441485a45d190820562110c1ab09d2413a057c6af0c75003e0028c150252) (ReplayFast.packedGroup 6 0x112c0c2ccb1197610c465b409981262cd404885b70e620ee42aa83af0ab6078c037809900da01ac04b8095060e141459c8a451011024e59a809320e60012049c093166a02442db85550ab601bc036809f013a01a40358505030a0ebc1dc830703c627644cf89c513c205f440440938b6e02443ae8005001e0ebc03683b900d20c1c28a809300de15542ad806b0a0a33140f187fb1012277404d8a069013323c17c8c428ff7112c437451580de15542ad806b0a0a078c4fa89d913f2272404d85151345024e3ae8005198a31ac03780928ebb2cd483942678bd600e43ae409184ce024403787a7966a1cc63988004860b02d405b81cd0559024603e8bdb166a1fec3d38091198a0ee41d7844b0e620c14002806d00d20c1c4048069188d202603691651952463c17c809713e91fee0488cbe8f4f119c133475da1660d148c0409180fa02442358bda8123024413383a7075e190415483ea8e6304dc839426780fa2f6a11dc0390bd640fa049c55f0aaa01a425040918d5e331203eccc50126024411d807d04ce2faa182c125030b41cc0074091998a01f42f686af030a184c0484185996e01f40c28305004e00a46088c1309a630ac5b091c5184213643788c3a830b0c140158ca5198a024c0f081e7030916c614d8cac860b024c182907300b616dc092808d0e9e405c66290510b6233dc16682e5207e329236bc01920d10c16662807d000a0c1432486a10c1e1b5c03989248daf183c32486a107720ebc3d3914d05362f8a182c05b0b6e003c046874d20863e94662807d0bda0c1436b861520a216c43048c3724221cc414d863b0d5a367a36bc41719b6411c909430580b6003c046874d1f4a00140398cc9216a32a2133c45b2145024e0048005008e0114024802500fa16dc66283b9075e08ec404861501260c1436b830d04ce0a7c3ae805b12121fec0d68911011e1ff43a690430e6124466a18c550256469a3fdc009000a01140128c8b0ff6352a484cd2b18a2202e30491e28ffb1f640d690af0f211d766998c7f19c2316468f85eb0256485236bc1e100120014024823b198a01f44048305026603f41668047004a16dc652917519610c1630a8009000a01244118b96812701f44048615047600240028049198a202c5cb8cc500fa202430a8009000a1ff4182823b0bda202c04980f30eba0b345fd8047008a012401285b712761d3c80b86d718f633748fe8d1a8daf331403e88090c2a002400287fd060a08ec00885ed012603cc3ae82cd0cf6011c02480250b6e1b5c09589108daf16dc36b8c3f19c1202e232880a8daf16dc662808d20a21d3c2d88feb202e40fc36b8cdc9013242411d8cc500fa16dc4908009000a012467d8cff086a009468788090c12478c626490984760024002804900fa16dc662824b00b224245cb89211012411c49d874d1f4a42d412c860d1abd24ee0048005008a0094046808f02561fec0d78c5c92431abc324860f12492426125823b198a01f4004855f0aaa208c30784a110130ee41d78309000a079c0f1813302451ff632486a10d2508ee03e8613047633123fcc5eb24291f662f5919e8b67184c11dc5ed0d5e0246227863880fb01fc2db8cc507720ebc03e8091085e449c65f843b088224ec69985b300120094022823b18f6350c248830d18aa04ac3ec882f226e33ea3ecc1a1034643822d9c4030b6e33140f081e718de41cc07f8cfb02660b34172860718aa33743fe802b1f4e1fda083c21d008e008a048ccbf00fa01fc662810708060244012802d005600a463789090b650246083848f00fa041c04884030b6e1fe46378049008a011c6a1869b0fb204ac2488c548ff301f408380910ff216dc662890919f6248402c8c550256202404649098bee473a404d04712111fe666285b70012014c03d807520e60494404808d19f647fc62a4091820e01f42db8cc503c2079c20480910ff200240298075091e41cc07f8125059a0b940468c3f1fee24223fcc107091e02442ef8409020e01f42db8921208e1fe402a8909128704ac04649098e9a1d4c7d2881b22be24223fccc4d0ff201644094921826634fa048c107080601f46378045012204ac49084911881248624785b702561fe4301869b225524468ba8c4a8ff704ac620409180fa041c2018c6f008a177c2db91130122443c2478c8a812316dc08385df2202177c8898621011a024402a81af202a127c88787f98abe15542a6855b092240723ecc1e319ba31ec2f08d430c0618b440d8753012208cc0d08d5a8daf42cc6778cf319e2192435d85f520b916ce66e8c7b0bf232b4172824906ba0ac2083c07d020e16cc012802d005600a466281e103ce03fc1728cdd18ea2bfc67245b383c2079c2d986d7024a03e236bc5b30dae16dc66281e103ce41cc09980ff18b20b34172805519c202343c587f68b67331432485b3008e00242db82cd01e61f6480b87f719491f663ae87db223632da3aec1e703c6016c02c805519fe316418281228b67011c02280490b6e07840f180fd024a16cc3a7808d0122016c02b81a1074632522d9c5b7198a405c16c8c7b204a337434a85e1046219cc1a285f51a8d0b667f587f8820f01f408381250b6e07842d9805b0c0a0b6483980fd004a011c1668cef0fee411420e42d98c0a16dc0f0869b05b241cc07e80250092011c1668cdd0bc2))))) (q (q (q (ReplayFast.packedGroup 6 0x51c1aacb3d14be02146ed827b064637943598b9c828f46041c7823d043a083c0f190cf07ae0fc40a38223077e0b0c0c991a70d121b9476082fb1e19088e655872d05f61aac6654147847a08fc10e83d703c63c642eb8703077e0b0c8388193028e1b94671420fa3020e3c86783d707e20e44677812504460ecc19b833506a60d541a882e905ce083c6a18ff6841f078c107820a9fef433c0cd85931f4203147fb50cf929a0c5c48b4ff7804601247fb85bb0b8a109c33786ad0d46188c27d84e09fef433c95590411fee2a928d9c03d016546be08c820a8e131df438451ab97d20a445fc51a98a8a1524250515992464a2c88a826325be01dc8c49158a34f0c6c18b8b5aa33f01ac0ca518f819642241765189862e40548c2cbef15dd46061eb83eaa2f300f405a50bda17a383a8acd12122b145de034915f016545d630886e2a2db01a405b915f8016048a884d1091609456e1d1806b016545665cd8b051d47161c9548189202109c6138828904fa3a8a138cddb04e2376213fd15904fe09f46f251599d7a0a546ed5157967a2d6c87a8aeea25b16fc31d41b3879a06cc7d84ff7879a07a466e8fcd1fed44ae3db8770a2130934884510580e601dc72d4cefa20a0e3c5ae8cef07c644aa677d12d220a0e44542837b22ae2c9c0bd8f99216e092c6775157a25a0b04882838f16ba0c8c8038bd0a25b44141c7912ca29301f4007913f8ca234da89ec071019544168828fc522593e6616083071f9e040c33d8f99165944be08192f6922308fc488512d96ba44ae18b8b9ea23f0f941f5511780da4362889c26325be01dc1055109870a3ad2882d105164e02f43968bef020604145cf83e30d1a3ff26a1c0ef1a8544161f28f94a203004c07c50ff8cf61eec42b871ea1ef0acc156806d04d543d633e90f39b263e667cc8722a1d31e1442d9296a1c30b04803c3e7200d437e0bd8376a1b705dc24250c7810e147c0dc50c5a22a4a2c89b826325be01dc89050c3a22a44dc13180770a1142f66ff82751c6942de2c4871aa15f364c593509b866a05041b2509587660db2845c53f0e4141ce57e8d9316cd41a61af82e8a0cf20249808b7ca00f1a34803505f8aee1c7282ec3010e3d29161d58a44a0a7164441f504f8d0e09741845047846a0baa812c773203f20245e443db8aee0f6c36e871ca03b149c2705015967a041457750119f320812807ca070ee13fee4048b7c9fef2d6c6488b529fe31c8c8088b2c9fdf4a5c5774fb79f9a242278cc705058a0efa6cfd29715f9364e2c48ce49b1f281c4214d8780d202da69dcd3b1739360e5b38c8f1579046608e81189aff149c25e909a9ac715bc3874301873a0c041ba4d5f823e445a6adc1e5066a3eca6abc56f079a352c0f74d538a56075a6a5cfcd1f55351e55e88091729350e07b802287b30f648454d3f8c920ba269dc105164934ce53f8189147534ae1d983a506cd347e0ae80229a3710149a24d0f926a24e42eb498f931e26442eb4d0b8cae2df2683c56b0ade2b5a681c30919ea0c32679cf8f19e641da67fca290e362a5267dc17704960de267bc073201d33d603990d899e7011407d4cf1a0ee3e3c02286e899df4a3c1bc4ceb846a0aba674c337077d3396082820699c708741af823f20a533862df85bb0dcd0bbe177836c996f0f5c65b4cdd96a620245524cdb80da098a66cc2c107ae01f47db82e6999305dc1bb4cb785d232a61a883be994b0d741754b618af22d8264dc14b0d8e138264ac17b0401309e1ec8c26992319549694c8f8ade4c02177c3b305dd323634286890bad322e11a82b28d170b0417446878d0e1a2c2eb4c85850a48424f8c9f1250531fe01a91f88f4f10cc3d3482f84f220ba4a2c607128931ee0f0932293db01644f649498872252263ac287241531be01c9178812717a40494c6b80b6342a633c4bd25e9080e2c38202846700a41194c61878a494262ec3d724e53166221915a98ab00d48fe4c51850e4752626c28d1b1d312e01c9174988f017c89e44bb87fe12ea061c1df0185310e1e48bd692130f34484455580de1552331c6170cc531060339212987717f49944c37887e431a617c1bd259530b61e592ae98570f749124c278af2491a611c07923a1308613d90c2983b0f947c64c198d32182417e89f98c8e1a0a3aec59513f10d5e1ab875c9827013c8b64c1187aa4b52607c57b25f9302e23190e8907f01ec41f4bfb809e419a5f5c3e526212f8e2b2859e97af15b49934bd38ad20f1428e859d1fce4c825cbd019224e0b9a5b8d077263e03ea5b0cf8f20ee03148004b3582de07f2572c3cd0ade1dcc7ce81ef24ce3eaa522c3db02da1b741b44a078b12494a404c56d101127e61f38121042527d62c0859c93e303d496c49e184ba1a2c7e749d7985a30ac2b04947875a0e8417445d1818200bc2e8493b8b0e05f4102492b8b06167c81988010cf63e6c8418103040d24963938fee822b04547d04921a05e1c82488c3d724960d9a484c56f03e121be3a58206901303740f847fb8bea2db23d3c02d0bbe46cc302802d0bbe145c85e840e8ebb050c8f5473180b2457a2aac4511931115e22b90e88a2b01ac0a081bb0335041e0f281e7020d0d1627b86e484631c4c04cc5ad0e59024e1a282308123177c21e881280fb01f45ed8093012201a44954091998a024404c87a700de) (ReplayFast.packedGroup 6 0x1d2463051ff8ade49ea8fec2ed05d247ee0239198a34f11442824dcfa34e373a8fcc4070802136a8f8d0b7150547be1f18924a3cb128421184b6a3bb192c25051818026002407d41638b1208120a3c1630422051a1aad18100820d920a3d1dd071e0e440a38354a07b0e8c81e51e1a0123e3a8eec16323b70f3c83651d99b1e14e28eac6751e15474632e8bc6a3970f347d885d112113c660908f18a383060c0bd8b22a367092c8d7c67b107b040c185435586aa0c748b347bd8f7a20f28c4c471210d46169478372a3030d9449a8244a2cf294c4838afca203281c59250c98e0a4322347c68f0d22175a857cbef152933a63818ce89a97352c5ae5015a02a2cc41908b5aa02b0c741918b8486a30d4418642759bca376c13a8dd8903b207455880dd16f90d861b08c0e82c7051c0b1838f2029207606d881c9a97352c5525073897a138c26f8525224d1fc63f884eaa0cf130c2b043d98dba0f6282ec7810ede06d24bcc97912fa008a720ced117d61b926c1cb05216e297a49ac3650bfa0da240fc39f1b25058e6138162873f1e141cf47eb855a0acc036900c8d9b193c51d467f86262af20b1c14702c6444c0a38163173a0c845b3425790b61e1449d41638daa0f3c88f816304ae28a44838a9484af0f3c88f8163157a0f3c570814715620f2c15b9101152a07746c9877f0e720cb49304163a15e051c6c181632225095612b82550fd5197e038819482c7360c0a3816306262e1a0b1cd830626051c52986951b060f3c880907307ca0e1c0a3856f079a058c83343019f2e1edc82e87be82c724d44998937127215bc1e681db024a1dc43bd8f970f6e213c38f8fab0e1e1a0433f83010d9a1b2440787bf103e0cb432f836706d20374025816301fa459c08c83031c81459e49a89390f6e0de41ba8177065a46bc0b183689b07051c5cf8b671b061dec4278539172942be1e79167223e44048399261065a0adc1e481db0f7e1ce43b8877f191e42ba839c14720e5459e0a38b9f1b061dc47cb929725522c145f58b9aa2b30e340db51578c3a1b8a880c6dd220144b67cb92bca2030f3c88f9100a03f1dc480f511386360c4c5c24d4b9a96323a880d101028e0c4c839510997de2c9a839d0730f0a216c6cf51018d8e051c867cb9f157a352c6c15069970e036c57050378ab2152c26e419f8a4e067a13fc27f1bba3ad41408ecaa02b405418983171661405659e831d16cd0d861b092f0999333242424fb3a112002483a4cb7a36600f48804bdd8af64bc41b0871c96b31624944491581a64952327c10517dd0d4634890d9060d051e1eb814706a20e3c1f5838f07ae0eac1d69277017916de92483ec86a3193c1c883510b6e08441aa45b7828e193c1a883e305822cbc332866d0ca249c439387010b6e3ecc1078337122a211481b9040922b051c327835107c60b0459786510b6e1c0466c92710e4e0e4409283092106245403991b317ba02141918a82965f1c041eb8cb705d215341af871c86a3051c1a88b3d165e1c9c8d34b2f8202051a1a8cb2f16b1083e1eb8351041d2cbe5978925028d2cbe3278147075a0fa4597866b16b12cbe1eb90690e2d193e7e2864e922b0b0430a8d0307ae21148a6823f05d11b6e1f283ee8c9f0f5c88f864f15de0c5c58246d58e4e0402327c147024a2cbc59e8d930b121e1442d9157122a245c1eb87270cd60fb4956871725c60eb436a86db0a8a152417482ed0e4a08f433d90750c9d2cbe80a8b2f16b140560a38265251618545ac87270cd61ad26a7c611225a1b8a6a1c0dd03d92d6618b8d428c9f1ad43278d4f0bad051e0a383e316b1404607780d09fef0f344044f198d1a0c2a677c3cd1f612d660a383e516b20e441c78355062e2f6e582890714bd2d6637b8147075a0f5c5ac823505d21ac405e4b59828e2d641f2915896b3051c1d683d70dee2d6411a82e9055a1ab405e4b598dee051c1f28b2f817a2cbc80a83851d6a09ec3598eca965f46145f791088def1cb405e42618b12404439141479e321bdc1c7839119de051c160812516b2186c130861521062cbc08183551fee02145ed8bdc9fef2fbc51d4b5987ae051c37b83f1071e0b045ac8d029e3308440a34bdd97ba37947d9828706a23762597c3d723662cba677c3d707e2051c7e78b598d1a1cb2597cb2f01651bde7e28147a302051c1c8838f19b6098c03b911316b10d5657789071491088e043851f036d083e16f83be828f46040a3820f07ae0fc41c783910446462459e8a5f160a05ec748832304f62e743598e9484470fc40358222841f0f5c1f8838f07221bdc1aa8cef041e46246e7cb3d1a870c8c5ce4cef824a46cc5acd189167a297c582808502f6373a1aac3d707220e3c1f88125047a0d5237bc3f1024a0e8c1aac0b3044746241aa4147828e16540d9420f8d620baa0d9c48500e23e820a3cc2722ce051c1eb820f23020e3c1c8837b19de05dc1118b3d14be2af482080850c4a06cc0a5836d0d8e3eac42487450ded088e0a3820f03c646041c790cf07ae0fc467782231f820efc5ac8317154a0f340b9836d19ba1b1c6a54b5985860f5c838819302820db43638317154a2d647d5884319c73e5c9544147841e078c8c0838f219e0f5c1f88391024a08f41ae80b306aa088c1df9071028e05242a78484828f0f5c8c083f1024a0e3c1c8823d0166)) (q (ReplayFast.packedGroup 6 0x1944336871516da01f424084c108de15820eac39507a21a2c14c852703a940961e28d4b20493fc67cd8f971fe140961e28b1d065e0e0440487711f2e1edc38f83750cf6092c7e74d9f87a20f8c0a3872d1b3e3f2c81280dd1639367e0ed814717660f146cf50259f963edc968481d81b20f4415e814725ce20745638a2907160cbc3ae812102ee420c87f83769f630484841481d857a03641e892e703c60f8c1608147024a3ec438083bf065a20745338ba9070e15b406e90af175a164c81287e30aee12f42b0846f090219447df868b01924402812c7b706ee05dc3ae481d81b20af47d883d103c60f8c1608701077e0cb497383c507024094404881d14f2034c0a98c6105ce14d4112872110a20d1a812c0d9057a3ec41e881e307c60b0438083bf065a1dc41c083c503b63f1e1f1927a9f630b040a38fb117662ea41e68ff70ef6213c648900717613ec60ed83d125ce0f8c1e28fb10ee20e04197927a9f630f144048bc91f6229e26a3c72d24e10afe1bf8346857b036415f82bd1a8e2af454a90f51fa22b7a6a3c2bd1f8e2c140a38b8b078a403c6a34fc78c9e036415f8fc71fa319ac39391089f8f0af40a38b0d078a3f44592912d0ee10afe15e8147057e2af45c59247173d0afe7e38147158e2ecc58683cd020a4b4c15f4fc79f8e2b8454a8d930efe3e746838fd49f8f0f147e38b271b2640943bf4fc7a262364c7e3877ea2630f140a392d1109a1d247e8c809163933261e38c9097af08dc05282b2857b051c15e8aa516862cf40ed83c5065e0e04180877119b90af606c814717ae0af45c58fd10e4e33227e8c14722622e2c664c31b17610af606c8bd7057a0cbc1f28abd07021654664872715be3f4495e4cc9999244c6335910899932af418d8ade857b03645eb83810b2a0f141f282bd1a8e1dc419787b719910af61e281db20d21c9c18d82bd178d2f5e06c83d11f860f940a38bd714ce2b1c5d98b8b079a0e1c2ca8ba910121dc47cb87b70e3e0bec86d8378a20308dc07c4bd781b20f447e18bd715c22af451483c707161b3c19792730e4214d429f91011fa9444e01e80f8a03f16ec3494bd781b20f447e181db078a2f5c1c09113065e0c0480f511381b20f447e1838122262f5a7e1c3e51f85444e1e281db065e3ef4880c301108542be0c192f49f63054c7d8506987ca3f661e883f097af4a2c5cf49378ade482206ccbd7028e2dbc55883c501b20f8c49b8d4b15f939461fd8fd897af03640a383e317ae2b1c1e18d4b04222a526a5c381065e07742c4929717de1f1c42b8103056a1eec949830697af0f246a58e510e4e03641088321178e2f5c88087709caf1aec3714e5181b2496c6a54daba23e0d2a67dc75d19f63c6249bc21101b1207640481eb02a629e233fc2b504960c1a06cc0d90cfe2ac457e8b67028e2dbc1e28d93126e1dfa33fc67f024a352c83480fd103a03640ed83c906262cf46a38771160a3e6c0a38b8b065e2cb40958d83072a1efc16882cf0702395c6d58e510cce029412450698642444c5ce46cb8d961b442dc4ffb8c26175a49bc7731ff524ce36392ca857f20245d440d99a960f541f28147215e2ac45988b6f16ce076c1e280d90e4e0fb45be837b057b20243b88255865e0c0206ccb671562051c5b783c503b624dc4998b8520d20dec1ca8a5302a60cbc95e885510ae49cc3b987390f761b2c36881eb057a0afc1ba837701b205e412a50af9a9642bc897c3e51249447e36392b0a21315dc97150cfa4e64af2857c31306422e72834c3d5223d367e593858907c6051c5d99109219e1f1a6a5cd9f1a962c9c5708b870792281c80f4fd980ce44c46204d9f9a96367c7ec8ab120d20f8c54a8589028e2b1c1e381dd0f8e42bc867c2b5225d41a654a8abd056e051c56383c703ba364c3bf832f0e713f666a58d9f15be2a540a39257158d367e6a58fd9028e2dbc7e388551b3d3f666a58c8f0ef6213c0a3900f25a139061e692829a97352c0a383e51fb241a45708bb303b60f1419783811c820e54542815303d61dc47cb87b706021efc38f8375173e0ad433d92309c832ecc1c08e4117660cbc1e281db170e2a140a981eb0ee21dd43df87b325993f666a590cf24c23f62867c211028e4b7c10890cea4f71edc3df82b50eba04840bb830704960dca7ecc14716de0cbc558856f0d9e0e047ec8beb170620e493d850f0a26052c2d18b76a5eb42049544155829e055439e5261828e0dec1ca8fd90422498496fc31317154986108837b072a3f64867c313219d3f660a38ab116de294c1e2926102a60cbc3678fd89a97352c59852d58bf24b5296cc5f3048d4b4e3b8877b1f36213c96952d58082091a969cb2d25a33ef45864fcb85823f2c42a877f1fe14b2e1128348a55f17bc31d85c70dbd4a3e2f982ea8efb1df47ea50cf8d9e433a945c56f14be48269048fbca5071dcc7ce8fb106863eaa930c56f24c133d630a8cf49a972d740a38b430d9e352a7e5c3cd0ade1dcc7ce8fcaa4e70cbc42a88570f62499e3dd874506960ddc0d386f8a4c331846478a52a4af0f1c503884319222b5a928cff71f9a3242927c5bb0dbd3f2e4848fcb0e1d492e55e9247960a48962b7921da49e4a5a90ac77303dd45ce0279172a4271dd43d98346a42306242c38377251e0812906c5ef0dbd482e15a87be9fb33f641a55209909a) (ReplayFast.packedGroup 6 0x3f041ea923f063e2bf45b38fd38b121a1a7e0c31f15fa48945c34a15878a336c08a86bd057a2bbc2c4832f1f8202f4938837b167a28547f74fc199b6045415e8aef0b120f1435e8b31244a1f1c5ae82b707aa48fc59e4d8399b6045415e8adf16b62c942c4837d244a2f441ea923f24c62e726b1c855253934ee2bb86d90e31336e15e8025142e336c9388cfe98cf05ec6334cff93c60c7c4f74cdb804a285c60bc9fb0632278a1bbc8450c1e42321abc3cd0ee63e744848d6301a6482215ec0bd06f60e541bb8115057a0d5a5edd29d1f92324250ac7c710ae1eec92e44718d9e47fa180c57918550af605e837b072a0ddc08a8d3b057a07841e983f1247e0eb41d883010af6303c956926b0bea11c43398c1703321ccc324867d1d310c068e88bdb01ea19f417682e71e1e192411c866e857b04541ca86bd057a0c0450a8bdb07c605e42a08a28942b1624197839506f605e451483c5257a1f1c5f7885705fe1eec1ba430187aa0cbc08a86bd072a0dec54a8a3b078a336c7cd8f9706021efc6c1871f056a0f8c95d42bd942a4a5c2c4885510b63e743c290b7057a33fa50aca95147624dc59341158b2a0f9408a4377804a280450b89ab065e42bc50a859106ee05e44e84dcfa0fe437a1bbc3e5090a08440bb89fb06ee41fc95e4cdb8ee21ebc66d4d338ada318266dc3c502a631841a585630d8e1c62633d185216d305e5c58b050e162e6a5acc5ed1fa506de1c381b6966b17f436f48f98af2319a3fec02d0ff91b5e047878b207d005e00b86d70bad20de034915f01691e8e2fc82488f4301dc8064783828a0efa32fc01b0cbd1cce8e08d328037006c00a81228daf1b5c00f8122828b0514392c6c106751c2e19792108df7047c18546bf84c6336c03b81ce8d7b076c0ee8a9485b70b6c94246b5a4861bf2343c37d24c50e662bc83dd01ee2cd2012c399004a49c46e746618c52447c5ac4541878a352a29dc077201511c62fa8470873f089c7594399804a40521b9ceb3061f48a4961871685eb195c385402584da0092164cf9721160c02012c02505910b6e1e382559f2e422c12a4229898215820efc579210d069e17a837281b3187435f402581b2051c1e992610d6a4ab4328866b24f60e7c8a3837b004a2c345338ba916de162485b817b01be1dfc3c187810f0a1e8c3b287bb10b60ddc1bc8725073a0e64125867b05b60c2c1128103242604ba012c0d907a6498435a8c0f255a17d4328866b24f60e7c8a3837b0e0207841f18fc10cc21b1c2bd8147004a07741978179116a294c1e181a70f461ec439c834b056a052c1df81fd0d7a175c343862f04ba42a20d3c58910aa1dfc3dc8725165a46cc1ba4179a3d642da012c70103c23f049568661181e17d447e8a3b004a0ad41df86bd209e175a012d2ad0cd62bf41e18b1d01be0cbc3288c0f0bea049401287e50e72150429d8480804b2bf41e1832f11f623e417988550f7220dc1bb837500c605e412581a70f7e14fc0ef87250cf6182c18582590f2e1ccc0128229061e1ba460b41a795fa0f0c47e870103c23f04363857b0f421ebc1a5814b034e07f437d86d30c4a1a1c854439f828e0e7c5c5831316dd0e7e879832f23e20e7a93dc395256d0e7e0ee839f14be294c933877ea3e306848f5839ea1e72c141898afc8d6b03641e9923f0d691b361e38d4a8d6b03649308147017a0dec1ca8bdb0d9a43fc35a865123e243ca933c2b707861ce2879cb27078e1b3c19792bf0f66499a35ac14724c202f41ca8bdb0d9a43fc1bd86b50c6e0a7c15490f323e3364c8f5c7810f76437a879d1eb162e021c17d8e0e8d6b051c87f86b50cf643cc8f5470b8d9e1c2a8f5cb27078e1b3c939871ea1ff241c58650df865e0dfc86f50c988ce43e23f5c5bb0bf21faa1cfcd931b050b26941928b01b24ab460783e10e021c1c0a382c90cca49ec2fa81e107c60b047e090ff077e1af42eb825d0d1e3f3a164cc0f255a0f842bd839f07c60b221abcb0d120e299a164c147024a17d40f086730c920b24864830d06ae47ac0fe800d0dd1433e1e18d4a9a772ec45928a8323e20cbc0bd9290873f303c36390cf072a0e7c69d83811da5433e1cf8d3b17b60e0487a8afd14760f0c8674471a10e11c4339425784ae4aa28f2c59123c94a4e1bf834a873f051c5d8832f073d34ee0a3831b17150e7e0a38b85173a34ec5d88b2507860adc59681dd073d4a2e06c928307c24542941c0d924c24744938927ba4f602f41ca831b17b549ee69d8bef164949861e99150a3a319d47858d0b9a162f245c3865917a1342e8e886551a1547468e88b84a4af14c42d150ff932a43fc928c3df077d491e11c82ac803b17e43374017803a005c091523186fe0dda909c07f010e0abc31b8ba2a41319441754cdd878a054c9098c608d870f3492842bd9f7a2a120eac6c309860cea06cc2bd03aa084457780d9028e2d0c55283c505820f8c66e8ff10ee144c633591fd0e2d3f2e1f183d11f9544260a58346a2030cbc1a443398e060ce41df50ff8ba6008419d50258036003407c481d803603e20eac2bd01b2051c1f1881d03aa2b1c54a8f9904960cbc6cfc38124da4a5a0eac3d1247e0f8c16081471b3e40944ae8b0d0b123e647f88ea30ee21f8c5f79297175a040c42d859121061e1410290b702ee299c5d4856d01ba350c0a581d50e02))) (q (q (ReplayFast.packedGroup 6 0x328c8948735192d14061b88d3122521cd46904455853232aa20ec26d05320a8c33188191fd61074300860718ee368a20ec2a326963e943818455083a308440a934d208609b47d290b50a021c0c63686eb0c2e1cd46b04c6d89ce13ec20f86f31aa914063818d2d0c2e1bac2738501083e348240ac26d26963e9485a904318da367424f87351ad1107622a82992696410c40a841d1a01205614c88151a2d31de14c84030e0a1c0c2a58559043a4d0c2eb8cfd0bfa345478a8c770a2a13e426d481588a21d8a22ac70308aa20549a6c61d0a021baa40ac2991029115614c84551a2e019c6b448159972019c65544558546205469884550de635e240ac29926963e946558c2118d9115622a84f9038620529a5c81705460a64153826d0cc633029a1c7050e06087420085ff0bad42c62fe84da9b4b100c382855d077a154c2a5821d0bfe204606c8d888cc71c142ae83bd0aa6152c10e8663080620442ff80d92685204638283bb0762204467c8d1d0c0e443c8588d2d0d2a186440686929023100c382855d0e060ef42a9854b043a204406c85d70c3235348878d9c9b4336448878d40902317e42fe88110c0e1bbc68a481190221bbc6ca466387760ec46d0934b0cc6125418346639b46198c6908cf9092a42946294da38c0a181c68046638e0a20446d186170d261a548588d410cc635426d1c6ef10223c246d186f31af208c46d2534b8e0a1c0c10e84010bfe175c30b9343a6864d263798d30a68734c43778d7909a2368a6d0cda11a42358488786ef0de634d46b284d11aa9368630293431a5a20443778d911b361bcc6ba82311b414d0e302869b221e18b42ee93430f3e33f29a1c79f268534a62258d28a68b112c6b8534399f2345437984d11a094d069a08c5b189e344c6345341a0863e946108d112156340299fc5df0bba352299ec60d04de311c7d3823a91870f54461533b80da0a7405b533985aa40fa99bc06d00820a6405b53358bf63e7a362c6550d894cce307861b055d4cc62b39314a65f19f4819532d8796195c36251fb8b1e0f94242505d82f61c6c1bf905ca04700b42f1840e834b119c64c4157834a04f401b81568daf0b5414286d69ef30d7c8fd403f80d600fc8114e319c623de4714532b8f1646f27c4c4951f113de67b2843f1ef138c69958e31086a3da2995c4310872386a994c06705f642d43cac795064d4436013827922194c9e02c82790119418e3069062904b11dc01988250ffd1eae3d58c189bbb3a9475a82731bb94c962b884daa647160c990c59f205e4a5a983c3d303f515262ab854909b50d9e1e7836707d916de1e885b6a60b0eb41f652fd8a3a16827cfc5710a463e7a177c3d7046a0bba885d3250cde1c1488550cba1960812857c32f215d4bde1ea872907e14b7e1c886f6a5a71fa428c85a0a3e70f140f7426584ca098c2dd91f29a8715b46a142318d6208c23d3c05b0f4d252601589489a0f159c6834093806a024a601c5ef18054b461e29320874f0ee403e8651074e0bb293bc3d724ed1b162b386c48673079419c49118bde2442818c58120621672965c5670ad223928afc3c903e103fe009800901fd44d610f913482bb05748af52c3a54620027e6cfcd0a714aee387884d0fd227d2572c7731212034c1eb82ed07662b92958c50f26294a462c884a0a51744741574c178b2214122a7c54f182d400e801859ea50718842eb527d8b064c2271fc8030b3d369e6d38db5025a38fa89ccc270d620f6c56d89218b022482709d1390a05384670884331c25484e70b92131c55498e2dd842c924324842cf436787560e841b350eda1da128292bc57b0e392d5e2b3856516ad49363798cc0934f146428e89a6a49715a42b289bca35746ac14782931a4d3dc62c0859e9ecf1b8c2864f619ec23d9c21a8f70a4873d8470b9213886638727b0c43b08823d82904c5f90ced47fe328807ca3e31dcc40185a0a3a3146456651c18a322a828d9c3e3226d413e027904ea323159498a5185872605b492b515f897e0cd48c84adb8ace15a42b28adaa23f159c2b28a128017002c0048122898b133426250f38ee6310a854c3d72499347e01f8d1f0171369e09581291b4d42360378041016d400e8018204a117160c9828204995332a406f80db152532a64e780e513610d661ac8ca8a09f0f5c024804d05dd40562f985ef20f20bac1748045212906360c6852b0a093fbe7f590cc9e9f159c2b28b209d7f12f484384870a09360e17e82f91d7d358e17e82f91e9d33fe31586fe99b7160c4374c178aae128248ac6b30c851b9e2e985c90dcd1e0e1e281db0ee61ec439c81f3122a0d1a330c6cf1859084e0f1878304250af615e866107a6305c5d88b43247e360a60bc66107a60af40128cdb19fe3fbc9388c1699ff336c33083d3057a33fc08a923f1ac60c6418f8b669ac72bbc5988b3d03ba162419792671ac533fe66d8025057a33fa66dc66107a60af40128a17247e2e7466d8fef81ea07d47fa83ad05ce3f06176804b24f9336e5ad83111709198615e866117622d0c66d8b6f24e2360e18c8b8a99b719845d882bd142b0c7c5a1466199b6045415e8661152a2a942c48a1524e21a1c55e4a158cc20af45528d83063e2ac2330cd8319b6045450a8fc107a202f4938837b1fde0c643308b049fdf0c649258b9e9f8328546c18cdb022a) (ReplayFast.packedGroup 6 0x309602d8029035a023a5f9cc2517e530e63818832984b30e42a5855909c60d141ae81cb072d2fce06883450e0634e46bc8c391aee2fcc6418ec913ad2fce38188330f4a34124ebc04b238524d66cb80998e020262438c34523ce40da408cc8923ce36522fec655198d140617d8b3888570eec1d4881081a310bc21580d10a02406426b85fd0ba231122fec0d1085e4064215850109ae35ac2e8c5ad0e021acc3964501998210ac280413b8e021cb2068c42b085e0d141dd83a90082034409d92d9048245cc12385f90ba2356433185fd0176204609b82ec8bfb01b40358c971a0207341b88d208ba30d1409d917300824b64068806b00da10bc6a48137017632cc21984311ade07342e8413b885610bc1a283bb075204ec05d8137197217f42198cb31826112c17646bf868a33ac60945fd8856034403480190aa61c142ae8703043a33042f985d70c1e12822e8cc9d1a120dc4693413b87623e4a068c041085610bc1a283bb0752034420085c10b9209141238c9905da04ec33183b71ade35642188d3c876f1abc31e413b885e02e42e483a9076e2fcc11890a71b1a20442008cb281a310bc1a28041016e0eec2ae813b193204d4068413b868a010421780b9034202dc21587050776157438183a90aa60ec42a583b70ab20874011813b1a62326409a8d49067a347c0a481c106aa24d41a882ed0bae1afc22586630ba235546b789d71a72317c6918d050c1e358c01980c104ee085c72845d18bfa34046148c5b1a6a320410b805f07f217422fec431184a315c67e8c7d1a3a00bc060821705f209dc728442b885e10ac43885fd068a010403780b9211a100c1dd855d043a155409a80d1004635240ae9097203235326a4c34507760ea412082470bf20bb2698d0ad22060522438c42b194234c44388d3c9a6310ac2218d310aa6100c10e854b0e0a15741de85ff01b20d146098ceb1af134c63818d391a6235322fec42b10e22fb2215c4030e0a1c0c10e85fd0bae10ac10e8705080617f42a9854b0aba0ef406c8c87087a11042178c09043a1c0c38284030bae186468a834507760edc2ac8041211a09141668841215a440c0a4802325360432420c1251aea04d462f8d050d3609ec02f884097e7440c0e683688bfb321c21e8441085e17f40378bf508b230222fec5fd0812152c2ac8bf30b7610b424885f91a8a2fd427b8c089a8b100c1a283bb0aba0ea410e855501720344176802302ba0902643cca11981318e10b833d017206841fc83bb0aba04d409b8c631862034402f80231a3e04ec2e88c86994308742f98ca09a5334bc3768d229a2b1c1438184032505188e87d808e8a173fac6a24345868a0a5c37544598e0634c21a2c345195510763819156868b142c40b8fa5083a1bac22c8d2904da30e460286ed18122fd4381834510622fc48be8c008a17107437584591a52142c5f68c39180a1bb45fa838f1a29142e20e84591a52142c60286ed17ea1c0c604862308662fc4698c61d0f25188e1368703221e20c4600450b98721baa22ccd290c46116421d80590a15116631187971fd634a437584591a6230e499f8d511a921bb469c4d458bbe3542698c7030e0234c44388d650dda355222ccd4508b240626a2c6eb1872188c3cb8feb1a524cfc6a28d51888243326a2cd35068a3532311c0591a5209b4311842f088210ec80c8d35216a123c6a24d1597f633ae02783bb07523452311c6eb0e061c046988d290c4601646a888191fd64cfc13690b5219a33aa6a8d33f04da016485a86070c5a33ac016873106364c9c7f7874e99d71c0c6a688311a8930e638187011a612cd63a6904321c6418a311c26d00b242d46948c212686188c40b881b0ea6443459a86191872125462d4c399a5201648918622966b17fc61c91cf22863582311c26d00b242d49a185ff009e34a437582a5083a1c1438187011aa2188c30b8d9115fe35d433b86ed19d62cd46cd46239aa217fc38287010c463c24352866e8c474d0c43886229aa31a744a24d3186be2cd2696c699108134a637582a5198134569018aff05d9328e38186e299431c1438184031ff5327e382855d077a154c2a58d4d1a6a100c06c4c93836206b46414c778c2e3002206c477081931b622091d698a735bc21d8bf4988b354421a8c0c8dd70ea41d883ea89af135c5fa8d55086a34e226bc4d717da10e469a44d7886210fc5f844558e0645d220ec70305320a8c20e84550dd633448ab84d70aa615643b1c5050dc9135e02083a9076e44a43b185ff09a2134c1b4824922521d8c268842f07760ea46228d290ca2135a622c6ef1a2a0dc465047638ec610cc6498cfd06e234723b1cd211a020dc464b46eb883a10bc0208c450ec6070c27c91a50dd606623b1c41d085e31143b18d79188a107421782a30ec64d2422a4c45883a140422a4815996620462198cb88dd7154c1d881351f41198e3318433086e34e2331cd55087a34d2280ccb9085e10cc80c8cb289af43ac1764455854e330220ec2a7083a135c6ac84552252362226bc41d054e4d2c14c91431a111156153841d1b4a100c382855d077a154c2a5821d1022152c2ac90b0883b4d2c8218fa5054609b420e84550c0e3084280866300c60dc485a8c531a5a348c26b849f1a41198e38185530ab231146518491192e141403386eb216a185c64f45018a02)) (q (ReplayFast.packedGroup 6 0x3dc206ac0070ade133404280070ade100440188050ee63e743b78cef12123eac5bf8037081a1b1c328813f0f9a143c29885251faa22b44bb895501aa129c43f40d599de053448480d3029621841fb8c8f01aa24bc39782ef025a06048ac89128a8b03749164085800e151425380848a8b1f1435c80070ade24243bb87730fce200c2cf853d08fa13362cf857d105902163e286b9000e021443f84cd094a222a266c3cd0ade1b1464886550a7a1f22042c0d317ea133406e80db0109133638385cf0b82035e358866e810b1f1435c80d70a8a001c2b78401125e20b4401813f08ce14c429284cf115a25dc2bf8085099a2f4c48982ef12a902160428dde905b100c20385a10b3e496428e858312ee22b40c688f281af035c0a58cef0ee61dec401884f0b423eac28786c723f1035e200840701ae21343f4882d0b41035e200840701ae3eaa3e2cbf50802169c2d58cb319623ee235cc6b9000e1d9e253856f0e0e17042e98401110e11d40a38fd50dbe21342708749029633ba35cc0070e0e17042e98c0d094e221c23a81470d9e1b7c29881e90042004420088b502a605d474644bb9312095c47e44b9879e0fc223ac887028e257209fc7731f3a2fb2003c13f12d6001c2b78bf310063dc209fc00701031004203857101021374363814b1aad020620084072649001e04080070ae204fc129c855255104fe20084070ee63e746778fab0296035e36384e28103001c273850f12c6307c42f856f03b6100c1fb80210032004400f896b0b3a200c3b98f9d19de24246218fab16fe052c01780d308ea035c49486c70ca21d5c25c853303421b3c4a9815905de2b948cb8767226a07340e280650e5d001e2878963183e217c2b781db07ee008400c80110802007c4b3852312d6167440187731f3a33bc4848c431f562dfc0a5802f01a611d406b89290d8e194423b865b0ca61d5c35c813f09761f140038527114e31844a982ef232e243c89a80b90102094c7004c1f8b0a259c2918c1e8b4b16b466a85a4983f16044b545a58b5a16942d48cd71f7130362d68bf4980b3edc5bf4bf588023b8a5f9cf9d0ee610045f6cfab193633ba36bc5e50dad2fa62dd85c50ce52f560368834977f049c0444b3580ae2cd259cc5e10c592cd601581a90512023a4fcc059221a415420648c387a648fa438cde3025639a2412c3cb0cae159c387481187a62d82406c5f50e26424a206c5e3081913a677684e91d351afe2f280d08d2f1bbc775461f817a0fac1ea872c88bf0a1c66043458c92407c3374295852a2d6c3138b4a852b18a43158bbe81b315cc46140d185aa0a0c81f4001868a0344000917301b2479c1af82952032111422d845d2686493463c8d2717d234849a4861f19f22cd462c4295868a03648f3845f190600048b9835f1a464d0c30080d12032117422d844517ea35bc6aa8c9300520a5402d91ba81b30d14000845f01b217fc4eb854b0ab2137a06cc45f0002036422d86971a52349a34bc00101b2116c22f86bf08be1a5a35fc6ef17e635da34bcd850de235ba22fc6bf000110ae2cb872c848b117c80c41a580b209e469640d9a032000200ec1cd017100060008871068a00746ac85f301b235ac359863a81b318446b4401d990e0006000801d091e332a00ec8711971000600e8651068a0364000804100de1144846813508563514931824480030364301801d0d2e176c068834507760ec40008bed052618b440b8fa5034a303467e41a585f61cc2000c0d9003a176c0688345104a06944068bd51ef230140008feb1032443c1de8c39181100060688345216600044098fe917c920360688293221e20647f59022834b007406885db104a036431283452356443c40b84fd034a203417982fb1246307a406c603003a1a5c4fc41a581a218948d5910f102e13f406c8603003a1a5c3238345034a1a0c17982fb12462f920d2c34501a2007434b910f005a19ec06c881b0ea6204459c812b102e13f4301864707760ec43418491101a0bec0d24b3993ca12944ee481187760ec40928133264e02341868055034b248c62740d9803a19ec2ed887101a234d44128c2901b2443c40c88171fd606948118bf0834b21c469a801d0bb603441a28811034a355462d87cb23ce3202408c06900da4d0206cc871052209ec1498d211a0220445f8401d90e2036400e8d5c902344946b4401d803a1ac46b540d981a20d143828703043a100c65080d91a7a35f465685f9186234542eb80331a12180430c8d8105f6103c5fc804100de11448468c63048d103e13c812d00b246d206cc48f068a0eec1d880d9181a0ef613d8caa81b30ef406c840f188a3642207c0d1068a443c40c8feb188a103c016803317fa155461a440f8bbe034420743bd90e208746a085f9193d036620180d10e0a15741de85530a9608744088da1221e17e406c8d9c9023205c7d2821d102236442fc8d151a2230842488c68902320647f580d1068a1a6c59c8b4d089a00741a28d710f961bb44084b39902e3e9459c834507760ec4606c80d12452ce61a283bb07520ec41848b390d620bb4686855505f61cc45fe4b3981a20d1468c82fb0e622ce42288c0c988b1c143809208803b1c14380801c881b00cc2064bf38dda3112438cbf30a1e21c45f9850f18b7152c2ac84da988b1bcc697451589ce14525f9cbf30dd5) (q (ReplayFast.packedGroup 6 0x91c367875b0dc60a1471e475b9e3609e46fd46e78dce1a5c2e485c1003200442e9872723de253480692350d8a02f448b82470dc607341268f1d050a383239dc9950b82174c4ae86df0d9e0e047af46e78ba617042e485cf131e1a5c298852712d618e437086271e011b161c880bc8d2f1b1434b86e68d8b052c2fe469781a225ac0a585c90b82100c2e9840109c21b7c36283930d2d06362c9818c8d8b221c0a585c10ba6100436246e781a225ac0a585c10ba6100435c88870d8b051c27085fd0dbd1ae605681d88d2f12cc056863b08d917f620084070bcb15dc26e45a78e0207842bd8fb88aff335c66a8fb88a5b37bc1398ec284e309c46ee4033895200ca0c0c00119da35f46c88c51186900ce251852d006606022a2c901020a253a019c72901a200ca177c2ef1302197449e42ef8caa195c4974033894600cc4b9418181a225bc092896305de497c0c08e9f0ae6234c4b980dd0caa392a296c0d1094612ac43d44f58b161412266c5190a3e22d223bc3e523e906161f1904c81a3061427a843701a211dc21785c90b8210042668ed889eb100406884031da903460c28431087a100c0688ee688ef061420184011dde10c4771440d800e26521fbc5750b5d085e2f29338830b13d410b818508ee0a9c79883f70a5a019c27a8217081a09b42008f691f0e131425787891cf63e9485a8f888a5b13d40c2821708ee0a847a844f58a8a11da262c2d5047512be16a933c88ef11dc778440d88ee103435786b11f09103623b840d1de111de1fb843308023b5a1fbc4031dc9085e2018ee5085e17242e0863f08023bc42198ed6830b10042018185042e10bc2e485c10c7210042018185042e1acc71842179ec210e4221843f1ec506160c284770d66085c1fb44778802100c71842178806100410b8431086e38621fbc4030802484a1a1c5cf0b9217042e9898f12fa19544ca41858b82172421781850802100c92186391c5506162e085c9085e100c1a1843103090d0e2008403085e17242e08e151c2e10dc31c8e1885df004400f925f0aea03e210bce15087a387a0c2c43d0c72387a0c0c5cf0b82497c2b9866e829f3b5c77284351bc5053624a8e2e81d3160c80140d786e23b42030c3e71f4100ce25484a300661c1c003806111a615d4202840701ae16342b040d7894600cc4b787070b9e17044b1866f0bf901862e785c10022100400f81e11962234c25884af01f2235c3378c1508ee3312019c40308020182003c4030802001c01980618f8a035c03085a50309035e2018cb908660344660406180c2101420385a70b561582030c7c508063bbc21885a51df100ce003842f0806100406880331daa3b6421d84371bbe3b5c06b80e90b42200c3b98f9d19de3eac5bf86c700c207343778ec480c31944017814b01a610042018ed507ee006400880b5017204d473282d700c2030427a81810e76053c0a688a305de22720c0c217042a1312074c0d7006610042018ed5000e034476c84371dae10ec6ef842f07ee0064008886301d211d409a8e6500c203041a180b9116a13d40c08e7f005e31920c0c0110032001c21784010066100c76a80d11db210ec6ef84371dae03a423a83430172257406b80d309aa060227ac79d0f2230845b984c59d6e0a647534343880207340558ec50522245a074c0330802100c76a800701a23b6421b8ed70876377c0f48707067a0d0c73f815301d222d40e68ec48687008400881c902e903a619e85c10ba610041a186df1dbd035e019840108063b5400380d11db210dc76b843b1bbe10bc00c8011121239143b9877b026e200c42790f9016a16847d58e7f039a11d41a18ec48067001c068842f0032131421a843108663bc46f284f51d9600cc0698137121243e43b9877b1d02200c42785a11f560d0c23a4033800e131421980d1085e10c477884351bca13d47658f030e0e008400c8011003e392401980d701d243e48d280b51d023a540d0813d0afe39043e9852c81d3001c06884c50866392478187070b9e170407482cd05ae3bec358867081d3001c262843301a210d46f281351cd61c1c7818e4901ae00cc21880210032004400f80e90eb61f44296857f900616844bc452d9f3a3eac2f3841081af173c2e0847701ae3bea27ac0190022073405a80b9026e04d4151829d1c9239ac7568ebd05a64cf2262c00701a210bc201801900223b9c22085df087a378477284c51d8e073405a80b9026e04d413682a3053a391c7338ea91d7230847d391a0898b001c20180d11dce10f47728cb908024594202852d098a3bb427a86e68a5b001c20180d10d2e3b9a068c42f0b92170420180d1099a3bba068c52d085e10d421885451df237bc2e085c90c7e18e4411826d05520a9c15086a91e163b4c7598ec31e1e178c0684545885e17242e084cc81a300e40338be701a114b621785c90b82100477184cd8d6618e2206c42f0b92170431c41818b9e17242e08021003200442e9801f12f20604426874919de310c0a58d0f07ae08d484a8fba8303173c2e485c10ba62dfc29c8651208e343a09fcfcd188502162a28ff6810315bc3e48b7e800f001c042852d0101021604280110042007c00c80d512f2060442a8721027e035400385250a5a16144c4413f81aa001c040876681ab0354042813f100606063b98f9d121211dc5bf413f8ade) (ReplayFast.packedGroup 6 0x24f444988e1094e234c28d88c90b9e17042c0932d0b42239440283d50e8a189c339857707b61c7446786c707161bfa068c579069e100420380d1059e136a068c1e101aa15e47dc834f11de309c7ef890d01a210bc17780110b82092409b81250b9e19dc23285a508063bec6f38f051d5e3ba4143860320d5034601980210cd615f449e85910b3e200c7ce89290a660342486c4ad11df15e41e9801f19e50d3e2bc83d3003e33cc2bc83d30b9e17041a786730e3a129c019834f004212dc978811509aa03444b188ef1203159499148a3921a1b3c48d428da17a09cc1468f548a5b14b47594873806611c4010486b90d621cc451887e85073b3c141828704de3ce2466c5672641151694e89010a8a30f240fc1dd103d1d6e2b4800726121d6a3b3c76710d523062b4924b119a238487a88c0927b00cc01092e10b024a8442d87e908e2167a49ac117061524a649489630a7225ca40ac1cd038214220c0c51d11390356380803301aa173c2e0881481ab129406a80d10e0225cc494893d126a173c2e086771282258c32e8180926b1c0401985cf0b82253440ac67105de1c043968d9681ab00cc49a893d129a25042a58fdf126a12943808021102a03524a6c3a907621acc1f84181880235042018d5d0b4a35f421981809283004400f813301f524d62e787010b8219dc1778934927b154c2d28d1a91ef0eec47b49398e463f2429c48b1850a09bc1438e068b4b22c401080338b4a00ca497d2491fb121ee287887a924f47c496849179c36245c71440618226018248bc4331c690bbe1778999127e19644c24913981e135497840d591a603544b9490f80fa1a7465f48fd82062cb247bc00105d123760a580d303d922d62e785c10ce60f6c38b48158806100440a8cc09163124c33d9033105b20b4380866a91474c24621488780020eec1d482e890f715e48fc486387a60faa2a2c5451115218645e8007112521268789040905b158c23881e11f711f4e466800712a11ed661e88f68ecf001c447475b911e4c3c49f473ba1e6200a38bc955124e310c467466b8ace15944c244bb8b363f9c968447582a606d2238c5690aca235a1e5c51d0a2222c21a7c727181e1b1c956866b0af60f8400f92f111862dc40a580bd24c20dec1b084d501a212cc494894112a623bc1e182b7065e077490042cf8b82174c61386de833f1c042bb8fb8804300840cf8727069e067c010801f059e0d0e2bd83e106864ab21bec3df0cd61c5a1a7c2cf033e4bc40cf8021069e303c26a80d1096625aa1a7c0210e4e067a1a1c66b16e10b3e1a788dc833f067c4ae89950b9217042e986e30dbe3bd20cfc34f0ecd00860cf85cf0b9217042e9834f11ba00841678995078e0f2c4ae84751a1e03d433783431d0632948b842cf869e2374970834f11ba169c2ca88b509760d3c46e85910b4d008601085cf0b8219bc1a1872d1e1500860088021003e00641be834f11ba25e41e989910b9e17042d3857b24d64bc42be89390ce6196438e8cc306c63abc18a894d20da2f7416787c712b910363678f0686fb0df41a788dd0b4e11d42ca859111fa1a5c4c4437d88ea0cf42e785c10ba61b7c4ca86cf0cde0d0c783434f8ba617042e485cf08e2263c1be837b069e2534206895d078a07a40cf873b0eb60cbc1a5912d0f5d1cee2e985c10b92173c4c7894d004200440ba83950632245a238c73b07a20df420681e90b82100c0108011080211c40ba81c703960e54068824712d612cc23686af20f111c639d837d069e2534206895d033e172400c900d065e11c41ca8783122e1d6c1268e888f0717042e98fd10dbd1c46393866b25c511c61be837b081a25741e2819f08e21d6c1a544718f6621243da8749116a10344ae819f0eb61c442388cef18c226542b192e288e30df41bd840d12ba067c393847113291c4639d840d12ba0f14328866b132a15bc388473b86fa0dec1a7894d081a25741e281e903b6067c010801112720adc39d839502ea0cbc900875b8802101c36386cf0eb6265239dc939129a0c4448b437d800e265495b85d30b8217242e7898f06fa001c4ca83d5069e2534206895d03d2067c01080110d2619f418c891712fa15b439d88b502ea0e2c745473b881a25740cf8fc311fa1c8c19783810f0621521bec34f129a173c2e485c10ba624e41be8315131d0df600392b713290d3e1be840d12ba07a40cf85c1004200442e9873b132a1b7c3678fbd1d1e21240ba87b324e224e41a79235122d1cee1be83e3081a249415e437d8b820044206873b048e245c4ae819f0b9e172400c85d321b20cbc1be86e308e22654393898f0c7618a47a9826f1e651cee20683e303d2067c2e480210022174c371873b20de3a1239dc3eb07aa1cea206c33d08ea10340b688b5120e045447e419f833e22d40a5882d0fa5217e1c780bc905b052c20384010af2138c2e085d3184e4bc436f47d391ba054c206895c8fa30f840fe4767984e2372206c76708191f16708843b08823d6a3b3c401080e1b743adc57709c51b9e21a8de48d2f0cbc1c09210833f1b9c0a58697033e221c2e485d3028e1d6c371873a833f172401080190ba61d6c3b380ab039e1b8c39d83cf1f86067a3b3c9170b9200642e986e321b20e1439d8f3b25ae09344a6475b932a17242e080190022174c0e68391072a257436f891721b2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb04077811b25b51bfe26f8bf709b5117e25e909c8613000447b8ca70612117a003c58f1f1a001c24242e38ee63e746778fb50e190b7e16f82e3077d1bae053809d00451ba613c90b48dc3031402280068dbf3e841d090768db31b7483983da87eb185c7f6864907e919de02f90b48b4f169c32486d30ced1a3e02a89428cd7308482d92168c33192430c84cc804f01540138bbe8cc7162c89943b78bda0eda2fec1330dd1001e0038fa28baf001c69d45d3800e1a3a2e8c0071919173e0038d5e8233001c08c45c9800e2d822e0c00716d9169e00387fa8b4b001c9554193800e064a2cdc0071ffd15fe00393168aa7001c800454b800e4a6a2a2c00713e11406003907089af001c36c43f5800e0fd2266c0070bad008e003802289771cb40124471826a361a22ccd9923d9107620e8de10862377a20ec43f08723b52203c56725750f2e0038810877b406c14543bb8aa6156420e876287531c0c2a587010ab21b7c2fd84dc8133026437543098e0a1c042f6866e833b01b41509102813313340ce8cd700021c0426b83bd079601fc157809906121aac39684ab13ba04ac24a8c4886130ef41dd83b1061212ea04cc43b0a02026435586b119720eec1d88309077a116468b83a90922101a1d4c00107760ea41748b2b08e2329a280c44319790f2e1e5841d19a10f2e6688cd70a02135c1de8cb9086e15fc219819d0e061b8c37285bb079613ec62986630a8a210403581c1008602d21e5c3bb07620c242a98559090a141404c86950d62166c0e68ccb1956019c99490b507961e6409b90eb220e20dc6a08c1918ad166e5f28c0108064ca22bfc7030d5602644188d788a8b000467382d5268a198a280c4d7000214045f28be118122fc42f08ca31a2631da280c00119a232ac28085e10bbe176c66f844b19d9140665c8ca31a26185c66544d798723342266c19d198112ee6558501199511c616a8cc6880f15742a9854b0ab20be446344058c0a2ce2201c00117c20b545fe43cb80020f2c2018cec87970b541698c34833b335c0ce829f0795100e16b8c1a833b335c2a585590806184c35985d1033a46fc26d440399ae174466b870507760ec420186a70c1e2472201ccd708aa32e41e58701055209b43818d9d071e483420184d70f3e32aa201c54b0ab217c4832841487971acc320420382560b5461f419f826e45e2019c1290065041e25e852309b503c6024928c81d7001c17682e9018a404a06ac3b3074a0d92019c28705a62412010c00701e203aa002c007020e0012001cc710006414200fc01f1bca09e475e401f852609ec6ed4019a586168200bc59300c1004614487fc800f001c01989210041001e0088007006600842b185690aca30ac46b40118066008400b887f0aca0064008888b000e16942c0859f10023e5c94e8fb110e900660198021002e21fc2b2886d000e006400f80d51256048a06ac0330042005c43f85650022222c00385a521064cbc43a40d19002168200bc0d125c200cc01080170aca03540cf859111e622b412b8976833f00cc416802081ab00cc01085951059005e0688017002200cc2ca85a70e5a15e42bf40178066008400b8581033e20047cd80d5069e225a0cfc0330b3e008206ac5a5000e23f48414017802200cc01085a50b9e17242e08403080a174c00b84a10afa164420383cb13ea20047cd8f9701aa067c08282571295067e10187b481ab004401980210a8a23a2068c87301aa00cc01080d1033e13341e5851d114e4c0c44b419f80664c5401040d58066008406881e30b2a067c06a44079172225c87a88a08803160494e43038a3a249a068c0d1000e0f442d285c9080e172400c900c81a3034418185c90ba62fac37043038b4a001c17780d10b92173c2e985c1002e1694201840525221b82177c3e31f9d06067608f0d060639ca068c011006600842d285cf0b9217042e980d107c60f9400b88c11d823c347398303264623a2068c011000e0f442d283eb1f9e0e54068894f0646242a068c31b062e2462008c00707a217242e080190022174c0c080d1095a11c4371900d05de0f947e18f930f06091c20088a3200a12ec18b87d28977223c367887685df060497084ad0b92173c23885d30b82005c00c900d01a2001c34a82cd0b4a100c3b387d305de0c5c7338e63265239ba238c0070b4a172400c83e31f9e4364003818107a24b9a203c3e305824b9c6814401800e1a5416685a508063e0c7c58f591e6e09bc99442ef8b4a360c3e942cf81ea0b9a0c0c03301a2008406a8181059e21ea0c0c03300420344335931481ab1604430851d25961674400803325460082068cfd1000f00cc010893d01a211c4003834f1125001e0688033004211c449e8007080221ac06a859f10061dcc980818081ab00cc01080d1000e035449e82ef08e21004435859b10061dcc980889d09761b5438b44018b020082177c0d110e6001c0198021127a0bbc1a7c51d26290bbe44e88b90642219a06ac0330042034400385810eb6232447285670b3e200c7ce853911ad001e2568033004224f406880d5000e15a417788030ee60d3c44e92d111690d3e019802101aa15a449e80d105de200c3b980070ad20f240f7814b0bfa143c62188b5124e22b2177c0331ee20082003c007127e22f4177877310064bf2177cc4313090356019802101a2) (ReplayFast.packedGroup 6 0xc7608c210f3a1d4c993842f0829000e14b91d300ee098c86c8eed05e6180421d800281130a4c3358ec1203202247768fe9088e0a5c073c9191ded022680c842f0526485c3a6904300aa446a013ce8502b239cc0448eed004e3b0401887cf1d61009e22b8ded025600a402a91ad0f9e01247588e4d050a0b4c060802702120bcc491829f1da2145462a878b242d009e06080290ebe1d843ac90170ea2039c1158153004d022674291cd08b639340d78ec1181640646f68eb10b9a022477b41af88b600c480c8eb082b33a140d7807100d201d40398e9b1bda3bb476080311d6200a409e81a300a6002413c82211dee091476882a5236e4b64307833d1e1a05643cd90b4848b00a428a91cd1c9a04b441784791e1906be3228eb1035e091477b401d803a3b420d7c6451d621f3c0d78eec8f9f013c8d641af8c8a3ac46058ded09ca3b0413c8e85035e00a402c84392181191674280311d824734248845b1c9a3bb42e68ef7011237b4150804308e102261698035050a04b40d7805b087231fc04484491e221d3c78490170d5e31546018ed08b9b0b4c01a90d71bda0a14096805b0f9e0a7c76885150b9916ce29784b68a2b06c40d68ef709a63a12182c22f1da109be77b84d1045f1bbc788409183763a12018c22f1bda00c477680911dc2115c780826f091e112c7868f0905f61a6c16a89411ce61e5461040fb893e3bb2048c091128239ca048c03900623bb41178ded00de09bc112824b05f2017c28a8e4d007a03ec0928451091e3c3430590b50f2e1e6480b9107042e08ec78482cd064216cc780830501223bda2d9c5ed0d5e191433940fb845e37b428a8e4d007a017c0188eed04de123c09b8f0d0c1642d43cb901704760b3407d80bf0fe9145602f80311dda09bc28a9218845f08bc770802b00623bb42d987308bc3204c16b422f80b200c4776826f045e3c0430385e1216a3084786849f1ce5178601587971f4a405c2f08b73042e10bc72691271e112506018892989223bb2398c4911ce516ce17c80311dda09bc49482171e121cc42d98f008e630164137860708821cc47d285e08b6700c42d98eec9253016428ac7891f4a42d416b422f80623bb42488e7304de4734726822f05af123c786422f8c16466a018c26f00ce250411780311bda10d421c8ee11dee473472684791e1a42d43cb901709a2471c7884031845e10bc4a0860d00ce09bc16b8ee1007210c477b803106de3b4428a8797202e085c11d91bd1e120b3478886af17d246fa28ad0b5188e3c3424a8e7285af302c4a04259892a3c32117c9410c1a019c1378225128637b401884690a2a3b8422591cd1e120bac72682d7045e27ac3c48fa5216a0964786831b0d522de228ac941128637b42348031082e09bc49485151da20aa40e080ba928700ac4a18e4d025a34924a1c02b128209bc8e68ee10bd6450c3a687890d1e085c81f8e731e120b3409949419e02250c4a0917b16e5250e780860d04de0894125842f087610cc21b8ded1dc23bdc018894100860c145b980690f1239cc7d28c4692833c04112824b1c9a2504217843b086610dc6f68ee11dee00c401e83050ffa46042bc83dd09a63e3a4a0c60d00ce09bc4a08ded2286178601585e10e9a1e2440b808d207e0c8431649418bc2183413791430f9a205c316869d1e12112c8b08ee0927f3084739492789b23c42018c60d04de04dc09a8e4d1ce60b4c0188c47267a1e5c770901718161fdc78045158a2a249a49ec7910faa458228ad17f0fb61454831492984de24a4154836f1dee24ee28484e9169124a606b8e9a924f460c742491da0b61ba2099c6af0bfa04cc33a931f01f9246e3778ed092331bcc768491187c2495a1afc35f2331243621f90a083370034004819a921716b42328532920b07942a583a691fb052c0f948b59002167a2a8c55111690b7e00082de905b149c41646d98aee1b6247bc037082123ce1bf90ae8dd3016437448ef8d422d62331c5230cc511ae1e89146820f15c4083419d88d60672474c29d17a923960008be091c30e0493942f587860bd23f5c5ed0fd5083e000820e91af00c464247f985121fe2467c5ed12210d6600083588a37233c5ab81250ad2159429a85631546235c5a3851b0b4220047cd8f970e2e2cec1f081e10e02081c49d810316a2421c23987230cf6420c67948d78aca233c981825716a1234e25e85250e05233e2b4856515464b8452348c98e024942167c3dd059d22e66c188b8918f018c85a8f0c918309bc1438f54917b19f478748b99cc60bec73748b58aae125c28148ada272051a453c3c51011228e9788573181e13542d748a182ee305a44ec67d04c1223e363888e85af0b5c16a8e42912f0b4c6374893965a46bc391488f82963e7a3e8c57b0fa1222e28c931490ff0f0c0ee887b8b12107243bc5670b0249047ea487588ba119c270441d856e1f1a0a7c41d029d09d613a8ebd04e63ab2439c17725e921b624690ec90d719f476648678a6a4372093c1271bdd218619792309083029411b82aa905b1b748c94307861a17041834811828e28223fec013001203e23fdc3e525ed1f4e0c483811f591ed614c91168f0705b47cf411387ce044c105400787ce001a3adc3d30aea374c3ad8f8e8ecf16543b1cfa1036617223add1fb0dc2307238bc58319c91c0e2118c168237)) (q (ReplayFast.packedGroup 6 0x3ac42f582a11bda0a7c768826d043e00cc776805b11ae3934027874f202e0152027c0031dc200b43478b35009d01560018ee100220a6c75885eb054237b40198eed00b6235c726802d053e3b4413686bf04763c2416690fd02663c344058e728067000c770801105363ac401980031dc200441508ded005a09b43478730807f000c7708011054237b4016829f1da20a6c758826d035a01ec3c88753242e39cc4948027886a3092008c0571d62015401f918b1bda000c77080271d0a00dc09582851ce61244776843500b61b5c00882671e123b4478886af1805015e02a918b1bda04ac02b8e7280f70a243ec4055807e462c6f680031dc2009c7428037015e39cc02a807b0fae1d5490b808b050a10d421f8eb11dda16d477b407b815e00fc8c58ded004e3a1430a80031dc201ec78483b7044210bc2328ed103b21fe4147899f1d6216c409c407ba31637b40578e7300aa00fc0138e850c2a000c77085e323da3bdc23290a71e223c5463f84351d623bb403d84e4815f00fc8c58ded00063b840138e85006e01cc2488eed086a016c045874f1fd63c5478880af1e121b5c2728eb0815f17bc057405780e6139201fd18b1bda009c74281ad03463b448168e9a806745fc3a74027804e18540018ee1007e37b40168033085e11942278ef71dda13a402d902d00ee3b44272828f03623ac4486808f1e221d3c2f79017045618ea019c03f1bda009c273861500063b841db883f1e123bb421a80331dee429c78880571d36035c75891c509ca3b44039828f01ce39ca06bc0031dc200b40ce8ed12362035c7ee822a833b2cd4144932a80af00cc77b802709ce06fc4858f12806700fc6f680031dc2009c273883f1dda10d430a83b71e12087c274902d00ee3b442728203051e06c47588e73089200ca01fc02709ce0674234883b1dee00fc2744027804e471475880571bda11a4474405780063b8401c902d1d36015c06b87d70eaa1cfc11591b11dee10fc0d58285011d08ae0018ee10d5e3c2414284c481af035c3598f1281af000c77091b101ad08860018ee10d5e24b406bcc031dee30dc788402781ae39cc013918b1bda080e30a8ed100063b846678cd1051e0884776807b20a613942438eb1040610fc2638ef684070edc78480550006080c77042218c2a0edc78480e780063b8421a802d0d1e1d3c3a69017208613148558eb1240e3c3206bc027231637b4768861500063b84039885309ca3c341478eb109220edc7768f09086a016c30484c5208a107a013c0271fd23bb2013d18b1bda016c2178ed100063b842328ef708361f6c3f08feb0eaa30dc4a48f1123ce3ac2001c0e71bda009c780800321ae3b02001c003004e3c040738ded08c6088401f8e9b00623ac48e280d68443009c78080e71bda06be153815980623ac2073c003004e3c0426980e71d62471477b8ed109b21bc478840e7800601340138f0101ce46b477640e7850a000c2698ef70872016c20b802b01ce3a6c27481ab0c45039e0188ec10006009c78084d31dee40b476880e7124d04260188ec081cf17a4015894906820a248fb404f9d361b8473940338dc23932013c00309b23c4401380298dda3bda013c4d3000700a40198eb1009e000c73980271e02039c23084d11e2211c4151891a803b09b4148801c81133bdc044891881cf009c78080291dee00cc75880e701130fcc04440fb8e6a3b02073c0e71e0102263768f108053000c73989291bda009c780843b01123b0402c82931d0a00a40198eb1000639cc07d8f0d02123c2434e894502b213ca084c5ff009e009c78086a515fe192477b866f0dda3c4c3898f1081f7181c02c804f05f6204c20785db1c9a3c2417285fc8113009c78082931d0a00a40198eb101123c242ed869d01f63c3430181091dda10ec279805b0c5a0566096881b1c9a1d4c90191191ded0426001873081f7022478480271e0200cc75880031ce63a1442982971da203ec149843b0c0a23146124089804e3c040198eb1009e2bfc77b86ed0de63c44768829706bd00ce0018e73004e3c047428035050e00cc0448819202e2dcc3fb8e4d059a01242fe40899bda3c0414384911dda022434d8258811310ec202403380623b047808287008600cc80b881908963c2434e84911dda18140ac8b391da210bc14e847080670a1c5b987f722c63932001c033000611746f64003806610bc0018eb100623b040138f01050e3a1401a812b0d1e04243a787531e12405c40d85f70fee024c1668f110b4e3c34301869b167100ce0018eb100623b040138f01050e3a1401a803305e60bf478680891e121a7410b9017103206bc6f6812b021106be0138f0120b23b440ac8eed105608ba0acc605167210dc1374109804e3c040018eb1050e3a1401a82170f221d4c34e80311d821a3c1198c4d08863a6c7768c231ded02260018eb100623b040138f011d0a00d401982fd1e1a186c17985f7082a00248064033811237b402a812b02123c248938e4d006631d434d843b1e1a123c7764109850e1a7410b82d511950226021810901123932084c0330d3a428c7844089808600c47608287224e3c2434e821705aa1e343d48329024a43ac99d85fb0609000e74285ff000600bc0148e4d1bda11748754003800637b422e9018800717fc02780271e023a140958293011206b40d18ed11d36) (ReplayFast.packedGroup 6 0x8e0448022811b0a3485e8f1f05023cd2045c14b09bd02262e585d50dc6000a036d2452551018e25e85230a0d017e1f388c880b708e434540599cea049c72740579826415a027c4c90826170a019cdef04f23b0a018c25b0df500a67f48e12804f4aa428b86b4803b0ac402082ac8023017406087368007009c0088f0100063b8400e84411bda10cc776806f087a3bdc2178058804f004478080031dc200742208ded08663bb42478f0d085e00cc037843d1dee00a476880271d621a6c01887970f32208488386ef1e263c441188f090c8e1ffc7268c990532434c760403180223c040018ee1003a11046f684331dda009c758848f087a3bdc01884f91d36231c76086210f6900c60088f0100063b8400e84331dda10bc41f8ec1092224fa013c0291da200740018ee100223c042198eed087a3bdc2208ded07f2085401c80310386072474d8e85027a0a2c19f87890f1e1da40ab81e9092239cc013805d1c9a1cbc01e8137017e03e2018c01d085e000c77080111e0210cc77684411bda01bc0cf8e4d004f004478080031dc200742198eed091e3c342ef869b004d00a60088f0100063b8400e84411bda10cc776848f1e1a01bc21e8ef7085e177c0e6819f1c9a1a6c9158eb1004f4684169878d0f5230cc398401d80063b840138ded005a00a40088f01003a205c40d90430ea61a3c739849509223c34776860318d5007601480111e02000c770910f1e1a12540088f0100623bdc00e844d1dda18140018ee1004e37b4016802923c639ca01fc0d3027100c601480111e02000c770910f1e1a00440018027003a143c247846c804f00740088f01004e3b040188eb108ce0222013c01d00223c04013860508a23bb2013c01d00223c0401386950d361a747868f091e2619242338ef70dda4124788402780063b8401480111e0235ec0088f0100063b8401b80391d0a3ac414c91e71e22009c48d402980223c041498287052237b47588ed1004f0fcc78880111e0200742338028803b00746f680031dc20044780850b004d00ce0088f010c060b5a013c8190fb61d3c0018ee1003a37b401680111e020a4c887868f1e1a39cc24f8eed0f4e016c3028ef7083e31b427381a10a6616b4789401d80063b840088f0100663b04036801d004e00fc40c910f04d23c3201fc0031dc200fc0198ec100da009c8818e85006e004416c8f00804f00fc0198ec100223c0414c8eb1053a3b443778f11004e1354742403f80223c040198ec11dee00fc14e8918807f3bdc01f801d00223c04027893b231a246200ec0111e0200741438eb0803b00cc760806d00223c0400180410522007476883f311d21382027c0331d8201b40088f01009e015c02cc287003a0104758405780663b047f480331d820a6475880571c9a0a74768804f00da004478080031dc2123c09b8f0d21f2443c1de8e8480af00447808c5105ad013e77b804f00663b0414e8ed100221bcc780404f80663fa4760403f80223c040018ee1007a010472688971d6100ce0088f0104f600cc776803f214a39ca01fc0111e02000c77085df00663bb46898258806700fc0198e72807f000c77080111e02177c02f85e0806701bc0188eb10082004478080031dc2177c24f8f0d1026443c03188191d363fac09a8847012202d2013c0111e02000c770893d051500460088ec102b200fc3078f0d004e37b402791951dda0104019846908e2190473986af21561eac784403f804e37b402791951dda00cc0088ec100063b8401f91c507e6015c742403f807e3b4202bc7a51e2100fe0138ded009e465477685f300660044760863b1e261a9c78682770f3d00ce02780271bda000c770842f007e3bdc2188eed0c2600cc75885f3211a12b431e404f804e37b400881af1d8100fe02780331d6200440138ded1d823b448ce803e809f00447608159004e37b41b78125085e0aa40e680111d8217cc020919d08a618fc05c8e9b1dda183c0348f0d1ce6042c4968f08804f004476080031dc2009c768804f086a10fc7768ef700623ac42f98d66809f00447608279004e3b440018ee100223b04027808d1d0a023c75882a500ae016422c85e30115023e02c85eb04e61162046c0271da2004476091c502b1022e8a68f0880f71ee4430405780223b0413c8f0d009e009c76880111d8201640198eb1238a3a1448e9118809f00447608159009e3a6c0138ed100223b0402c80031dc200b48e282a51d0a068c13c808f0e9e1d347f58fa51e2a1ba47888f0d1ef2453472689f91e11013e0138ed100223b0402780331d6217cc15286e91e1a01563548844809f3bdc4148eed002243bc760402780223b0402c80031dc200b413e8055004e1e743a987df13da023c77b81a91d3620a4027405580063b840088ec1086a10fc7768ef7105200fe1b88e9a804f0044760805904fa01540138eed091e00fa02ac0271dda0044760849f0dd23c32013c0331d6208740088ec104fa01640018ee1005a0dc46208e9b05e601543f08755004e023c0468e8503420494025814100ae046432f4057825639ca02ac01101f5013e39a8eec807f3b047868181237100ce084801180063b8430a801104da0a8414d829f1bda3ac4768802d006610bc21a843f1dda3bdc41484911d3639cc0d492170e9e405c8de822b237e3c42019c03f1d0a000c77080110536))) (q (q (ReplayFast.packedGroup 6 0x636074808125c2236a0b7c1dd07fe0ff419f40e982de094c0b7826f02e2143c28c851111a2236421184bd0b2249bc0c6817701d222fa137c16f02e2147444842578bde17b4488421d8852305a0b7c16f02e2087428e92e1117508767c881710a3a14640b782570a1e229410e889502c30584978421d82e214742c081dd1156159410e88550e41095e12b851d0a223e4445742578a2226320b7c17102de144428e88af051225d20b7c16f0b02159c1ff83fd03f2401497d8d7f07420f0406986c726221c3442187c103ba09ba0b7c1710a3a095a0b0c593097a05840b7820d18f6035c011842504b108362c984bd0af207841068fa10dbe035c1d8911084af22ac12b889b0cba104a12bc2570602219212bc1250b02159c04083f907fe0fec1fe88ab0442200440187c10fca3e746578cd3196a11f429c8445096e1ac4069889b20320baa0b8c1712662095a146c579097a0a9a144c567200a4bec06982891261095e14c817104ae46444ba425784ae05c42c0828d0736067414892c30b3a159447842918522241c455439b851a0a3c481898302e20a462b2829084af05c41468299073605a42c083ff07fa4bc45f58f211206158c12b439b9f2226320b8c28d053205c21afc28f11f5080e3dd820282e302044c3808102e24b844594171a0f6020414788fb0b12052c0b8905d12b50d0627b8002860b3e4445942d98fa215ec839891085af05c436c87d0833b164c23b83e51fae4bc40ce8484854f149426f429187fe0ff40ee858322a90a3e2c98156851b020446d825301024c5446d428b8102159c2b5897a85130fe41fe828c84df0fe41fe88e7051a23c212bc1dd22a9094e2b288d481130f4c1f2808882af0f4c1f28156810b09341bc408184de128c1fc8081010a0a24129896525c2309c457834112ae0e2c12b898d0d9e4b1212bce9f0e52304448991271ed1094e144825309464b841af88ed04ae2292144c08104de128c468835f11b1094e040808504de47ec09b817704a62362139c38b0df1080e42b9296810b09bc2c2858911b204dc47a4081810a076c1fd80810a26080c1454081894602044b042678c4e1bd2129c26705110216040826f12e902060ed856d04a609cc13781db0ada094c2b8858f010a0f2c2d7898d0e5602044c54273895609ca129c3ff07fa16143ab825285170ffc1fd83fd0b0a1fba139c26f11ea09cc44040858a1e15b40ed826f23f605dc145811511021fec042898c85171614147426f8a4609ba139c5890ada0a2a137c4ab04de07a42ba8f210b160fdc13982a705220b62153c26f03d215d479081370b160fdc1e58273060a128c15388ed120615ac20782d707790a9e2c5826f07ee15d418284a303d23c841e582731d3e034c1ff83fd03ba162414882a70ad619548e442a792e20b5c45d4291a5c209ba139c72b094612ac4b6888905ae09cc45b426f8956128c18283f524661cac2c5826f0796105c1488081111a0a2c16b858908090a46182858b079609bc1fc84a307ea48cc395841707fe0ff443488e307ce0a4416b847b073622443f18beb0f82162415344179112265c46f808587f20ff404243f58b160f2c18284a311a225c404084a912d90a2e1fc83ff07fa076c1454305a4661cac182897e85af0fe41fd81a10a3e0b5a182c4170e561ca425189611306235431383050946258428f83f508370edc13b430587f20fec18244179d3e128c4b083f90836189c28f841688374b8445544179dae4734778441387f20ff42b587c90a71103e1e38290880b22ec5f5890287eb23c45f588aa87cf194432a8c1111c50f2e2b987290b5d09be2b185af0e5209bc471856d13050a3e1ff83fb051d03c66bf88f901e24bea1dec89525e623aa1dbcf9d0ee633bc4478faa80c7162c0314371813215821b7c415020d0d7e289829884fb162413e43418a26147c457400787ba1de40778f8f01ee001a16bc0871bc63b5c16b8ee4867f16243e043298a460a6a16cc69509460fe41fd887905b2189c28f83059dae3bc48688ee485b312ac43242d7808601bc05a42d388e6421a040c3f907fa0202153c3f907fa23c404088be854315d41ee8779033a3e3a14dc6e500050a661ff83fb255216143f8429187f20ff432a87c919210a3e10e87ed09d90a3629c865d10961f9c241428b81ba1f0c23e428987fe0fec277428183ba0ffc1fe85430f0e0812131c3fb0a2e080c0ee83ff07fa161c28b87570fda098a13ec75704ef215494b427382d2237a137c56f0ad62352134c65516fd020632a80808407080c133cfe110ae4aa2131c3ff07f605f427642598b2649ba122c147143108ce0238022846308c47b584351ef508c6220843b1ec908be0df8fe7114d08ae11a90f6844315ac7b8421f98c244ac430421d87fa0ffc3ab42038a6e14d427541fb87ba03d47df41c982b600820e1c6111cad06fe2b28f70836320445d141af804605d407781fa835b19248ee408981121d9a0d4c0891209067604486e0832702243754181811218620acc08907e9001e044800682af02243b1413781121d6a075c08901d500860448020826b02241e541338112175a093c0890ba5046604485d0821702242e741098112046207dc0890b91039e04485a481af02240c940c18112166a05fc0890afd02e60448552815f02242a540918112135a047c0890999) (ReplayFast.packedGroup 6 0x424c317822a837315dc25e931b09b605043898482825f01ac037926e81f3108c28487032176153a06ac23501a9014e89b805280ff1acc5eb405380a6184c15840538562134c155400f87d2014c10a87270d621acc355850f0b42200c292838f072a01fc248848b001e01a4151819f05d5003e7ce87730a4a0264287800f1a6e421c2b18579099641d42208237099a0d5c934400f8132003c8438563262901fe28785a1100a1dbc403876510063e74292838f072a0dec07c807f053a0a8c17580d3033e04bc21487fd1b0646a479084f7029606e45318fd514b103e623b85910a4a02641c7839504da0f441668da71a6e0d048d484a108e603e414b82e1224209ac41980090b7e105422083271896377c1ccc12b1cc90c9e6ec812b1cc10b860d58c2f1e4103e66d382af046e0b7407c83bf210a1c94001421589d2014a075c50101d506ce1579333201902a6738812b1bd5014e1f4805301521ac435984a5097a0e541e882150366124432f8c168367164c0d98485032203ac229823709220bac281819f2515085625e83d1072a11dc10a82a309ca0baa10ac591110e369c69b87fd0356154c60b8507055e109c37182dd21c906be15190788153014c2cb8395096e12f41f485910e06427488e81af0b6a122c0f180fb046e02a415784550ac215dc39641af871e0e541e88477074619e40d58da7054621d4406907883570e8c3fe85b081f716442428191021101e6261850103a9014e1f4838f072a09b41e882cd03c20b8434a8079085e18dc25e8579210a03ec7c79077082616d40298425013e11b4438907d0d621aac44381af052e01dc28488330d6e0e640d5812b05fa37946f58dd91bce0c9c2ee8603042a191c3d6835e835736d47308e6d1cb606ac01586d6873339bc0958de8835f0abc16e83bf241e000a03cc3d105c207841f4838f072a026425e85790732421407d8f8f20ee06bc3598591043a01e488e8145233e0efc16e82ae85c307841f4838f07a21204215857b25e23f5c07784bd0172027c381909d223a051446482dd05c20abc0e1871c8b6b197c38144d19fb6134417445b1903a06522d7cfb300164a022d3c3c71591169603980690561166e11b82ac8b0f0b041e8927f1fb50cee2dd915284170f441f2820b03220cec106457fa23a42722adc55b03a905965508b4702ca2d3a0f2c1e51fc5156691082ea8aa744dc13585088a97159c2b28a7c8a8736b413d8da8835b13e417681ad0cdd14de349854e8a2b2b9c9978af08a233aec77290a51cd1142e5218221145d13e617685f905cd13ce0ea8591213a13cc04c83be83ab15640ea83be89ef159c2b28b9884cb09fc132909889e7075428185070852402a278c633248d13be295870289db0cbc0a9929289d715dc41644e98a4a1202272c03d20f101e625e850300f2409a270c5191601137e287801889af146456944d38be618e202fc2c100bd127e28c849e89a3011c83a44cd97762b4c4538ba6892f125c2784441899a110421986e688833b9c2208de0899b3b5476c843b1bbd13260f29066893f16042cf8801140e12765488b09045e2c4a241c2ed05d6012c28044818b2e12da23cc51d133911c628e89a888d70cec2e390d8851b4c6c848828c846312f460b40d781de035a07bc231122d035e07b80d688c3127428644598a9e305a224c18f0891104e077841288af427c60b4453875a06cc2804451870a4992227c18f24f1042e967810b0309113696b8fc507c6020416081e125e23f5c464815b037a072c90780ef004610a4284444b90ee272a224c18b0045083628083be823b0b9c17585ed243d03ee10683dd023a03ea106c3990419111e03a8022888b4204950441f8b024c2a1b5d2a1205e4bf206ac0d524ea0daa20bc2351f760bac3898d2a86c30d841cb441381ee008a0dfd2c3037d023e3368665011d103e1ca902a880b160c2b3927d121204a443743ff8b0223321fec3d11f850fee16086ab0d62340c17485bb048d0fe63f48f7087eb159c2cf8fe50a7108862c1874b0e2d05967fb877310060882040c16501ee07da003c575000d0046040801087cf02048e543bd81021b2a0aac08102a90e6e040873c86bf02042dc433f8102203a182c6270df90a9e235908305de0a7c67a42998caa1202140c2810ee10a462d68ed6851711cc8084289871e322a140cf9b216d09f60948cda84df15ec38841a78efe1e0439c87bb034d098e8f5871a80af0904914805684a71cac461418d858205c67f8928482df1ca493840e98e762f8a040c0810b0203a42b483ff07fa4c7471f413387aa04ca040c08101d205c404080e903b60ff41ff816f11660a6c5f5827d11f505be074808102e202040b7811511f616240bd828082df0204074888502de05c62b6897a82df0ff41ff808101d2076c0b787c10ee2051c4ad88a712f505be04080e90afa16242c288fb130e2fac459814712b631840a987750ede0e2c86389690a4a108c9378177043d058611e90a881d303a4040816102e2261a0b0c08101d2058447d816f1326236c131830482e3020407488db02de264c16b895b02c223ec1f081f91166373c074808102c24a5c47d4161810203a446d816f13260f840b8850f03f222cc28b851f130e05844b4416f81d2020446d8171031a22cc28b898706be020407488db184e256c145816f2509)) (q (ReplayFast.packedGroup 6 0x2c938803c80ff2784160829704b6209c34584130672039a01ec00b017a01fc1c89235007a0f441f883e5075a02fc0fc85ae817f39d4094812b1c9e37bc2aa81c1039a116203fc00b07a20fc41f2803d017e3c3c8628ec305f6032c08191771bde09e403f8cdb15cd032e73a81290256393c6f785550176456c2338458817f002c1e883f107ca0b3405e803d1e1e02fc73a865f03aa09b47878695094a20dc6f7812d1c9e12448448eef00e64ca476140bf84da0bf40958def05520a747818ec30d36180c3ca8c46811b47942ab8473096e14ac21184ef21aa112488e884080b30b84284403d892a00f202ac0cb21120b9a020c60d084100f600580bd008200f41ca86a906ed010601e800b0082015402c848f0d4a02f41e880eb125d0166020803d218a2fac33d801f0301015685c8831007a165c25b852b08bd010601e800b246900f600583d100b202f401e83970082453480a80548083016401e808d196e02ec2528467091e002c05e80bf008245ac85d8508817f002c1e881fc811b123c01e800b07a2016405e867b1b4e43141cb81af0d0a1a2425286a5011a3de41be820a811b0ba483c83b3008a01241b680bf01ee02340b2420b95b640ca0d7c597096e123c2c890b9106212f42928502807b00f4354805906ae1ff401e85912292129424784890d4a067c44381b30472046426085610ac611dc0d592b10a0900f600583d1017a00f430782a50d260b1469f403d8912452401e8327068900f62cb84b700b20d5c3fe800b07a2217c05e9149110e00f40d980472172082c0d588d2807b00f40d74357801602f46d383d1054607f642e82e6832705dc287908a80b301648a484a5091202640ef4059a292016430786930e0a064a02cd0b9211e002c33d835700b2110495682e50b8249841b08283030301fc8194059a172423c2c8800b07a2016460792ad0af61f440c0815907f50166847800b0b220f442cb83450ab20bb41d682c507da1a4c4eb84270c2e07f42a38503096e119c02c4357a172423c005859707b211042c88701255a15ec17285c106ae0aba220d149068a221c0c943d98b22016485c8831211e0f6495681810fa2303c1fdc4d522650f6684783d1068a156417682a326090d5e25b8489013e132420941d591a612020c9c48903bd002e00591490326165c1ab811f87a24b9c7e292d705820f8c0ea8591023e1a341778fe919ee14340e28502823f047c1e892e70b224b5c16083e303aa1cb438088c9089a0a2c38a856109360bbc67b846b031611821abc3d125ce452496b82c107c60754841818506a2186c8f4800907f613bc25b400d801a08dc235428b85820f442684193851612942cb800b22920a2c211821107c60b0439688c9097a01ae2c88193023e402c28686c1106201ac177428b80163f141e8859709021a34177828b115a0e5a145c2970d621a2a0c9c59121060614348853b21ce1432035d00b10661432007c59109e6075436081450dc6109c282400b80d62fac007800b07a2165c25281930e5a4b844698577105a0d5a0c9c00f094a01ac2958beb00160f442cb90c501f20b4c0c7818b0e5a0a2c1ec83eb075e064c19343d9838206f400f845b26350a2e03f828a832711cc0c983a381820762035c00f094a01aa1acc35905cd0d5e89e85ae80d7003c469800f0b2e1cb4035848b00e2301c193c701064d01ae00590c5001e002c03584410b2e1cb423b83d101f20d5c1d1915b07d609fc6d3827107564b641ec81aa86af11041ab80f88883119c232801e86af0e5c8ad8da7184e06aa035c477084610bc03f806b097a1494469857f0a210d0632f88d2864f15dc84342d38846151c8d490bb21390a2e9918514842b12f42f241b98bda4a3a0a4c3b30292140203fc5650a362bb2035c51d0a15003e2cb800f0e4e12da007c00b00fe003c1e885970e5a22b435886b30372463c0358073003d06e61f28beb072e0faa075c0410722205412380b58b7e3b2203fc00b0b2201fc05d8beb218a120439386b10d661aac05a84a12352153c23980eb00d641040208247089216fc2dd8f6681d70e447d7911322e102d62aa908d05d501fe005859708ee120439388ad0d6601ac862801e80d716045ab859f10063e7403592eb16820884579406b966e0884574400fa2da2fac05d400b8016129400583d1001e0fac1f283b1075e165c396806b00fe45c438a91a280ff422403888d280d7165c396800b00d6149407c406b8016003c1e883eb07ca0ec41d7807f00d602c422e846720124bc40d581b880ff369c00d852b0b460114224857705a5006e211859103564bc48048077097a14940ef82b10a0618c422d8e570a91002e1e8800f07d60f9400584810d621acc2d2918e801701fc293801b00fe026c0078481256e002c2c8855309e2409c10a891480ff003c00d84810016164405a84df0b2204ba00dc00f0902002c2c883d107d60d042ab848709be305a005c3d1001e0fac1f2848100fe002c00d80710d6203aa03fc4810b220f4400783eb07560c9c03f844908e60d040dd929f001e12041e883eb064e01fc22483ad05164adc1f28adb093e4c521a0c6b30d560ac48d984a0864f0fac1f2903d1b4e1acc35582b1035646cc03b91a923c102d605a8237007a0bac356859b21ee44dc85f42e189821b8a115c4bd00a204bc05a42159cae) (q (ReplayFast.packedGroup 6 0x289c2028a7c835702740ab820f247e0f3c8f78adb000203f472781bf035609f4105420f82ae02741f181bf1fea083c0358a26841f06fc04e801702ae0f8c7fa834f0ad2241c54941578452164c0ab8581095a00040df820f047329444d4930b144d08a60df87270b0208a451c88cd14f908a639392fd10020d3c5038f4e841f1c9c106cadb069d082e54983031615043e0f18577007a043c78c41fd864226720fdc5971a8d032e7e283d10582032c27c8fdb0ab20e5c33782970c920bba0efca0703bd043e39386d5026609741cb402185ae002e38083e310c60084967810f00160c2a0d6c7070e5901fe16081fd035a0f8c4318ff507a607ec03f86a305dd00861e99307210a00820fec0f5019507e633d893483ef356c59786510cda01f466c8ce9015e043c18341df8aca22d20eac3e305824be20e1ca471f2a29920d9d2271fa906be2648022835b0f4c07a82cf1f8207da068c383010902ce2bb8327007a02ca04ec1bf013a29740d6809f051e2c0c28e80d0813b02740df81ad0ad206bc2a589a9144e067425e8a39012206cc2878456835f14740df809d035a06bc0d9c1bf013a00040d681b30626159c5c0819d01a22bea0d9c56900020c4c55641af8ad2447c4de819d120e273a0d6c1bf013a00041a789a914a2164420f8a27262a1464536930302ae28e20d5c471262902760df811503562c0c981809d01a3281c06841ab822a12b40df81ab0ac615a40d68b1f152630ac18a8afa835b12b40df890714f61004981885b25a629b20d5c4ad037e0d3c9978a7a830314645364165879a169a005c4890015051652a8539150d027628e851914b50246380800b08e615dc0f0803d084e10a4048809c825b0e2c23a400d80120032094c6ad054d048e2b58298823f0f1427640f989ce0a6a075c0010535039e2f388f6819f04948a440cb9f8a0b041f183a707a20d6205fc59110d902ee2c88ebe806b00d46c540b3819e0b2a053c17711a5027e2b485651571027605c82d880f303241934071827a0042035c5691241012e124804b008e1f42005c1e103bd0006000800b24e1003e1f182c107a2221c17491df077d002e00780010016165c00f868d023e420a005c00b001e1c9c88f84a5134e4c52007c00f0002165c396844d07a24b9c035828b23fe047a035c00107c60b04841818506a21a448f484bd0a4e0872007c00107c60b042cb800f23b61cb43808b2f0ca201f466c835b0db1003e00082110856003c00fc07d227e0e9a007c5770e0212f41f182c107a20efc193800f00d6125c24c90828003007c00086c500e10006000913900e3002c00f8beb000216047e892e1249622d4503844b13a9007e000801f1fa212f400580710ace4c5428789a708f2108c22b407193aa241c4d7401f8016164c0ab924b262a002c00084a5134d006e30985028003002c04f92e12496007c0008527218601c42408ec3003609ec78140718002002c038401f813e000400585970a4e4b84862924b0e5a15dc41680710902234c00d801f04ca0a0c0dd91730429007e1e883e90722247c00f809d014e070403c84ee8037027c29584230b2200041bb801b1a9e140a00dc423013e2fac005854f0206006a04fc001218a12f404f800100160f4427380711d86120421784230a4a234c84e8eef1df2418c3ed87e11fd61d5405980bb07de02fc1f2915a81770e5c11e823f06ba45ac8788e871bde316478140b3885e3acc29688c122c2118c771409f80024314000800b0b2e1cb425e857700e2027c1f480b30846149484e839707b60ed4336820f1091027e25e85910176149484e80bf025e027a05fc27f04e2184490240bb8c8202ec13f40b38c8202ec00f409f80a202ca038c9e513b2277c034c565265d016633e903080ab1c941064001800248d402a401b99b6006a02ac05507a200040ea91510cbd0156000848108461644217826d097a14944698503223a39d477790a51d8500f638291888037274c99789c8800300f41e8806900360004039918f0246015480680050fd603342e283270cdd000601e801b000212040588340800300f400d806907a2165c15582b1090218c4245846500b21cb4000807124f100060008591231e0014047871504510166211865f00b216d200dc01b090202c404f8069007a0f441f583ad08ba119c05f80f92012085205fc4230b220f440d688d3233e42140d5408da0322e5c174401b80d2165c24080bf003614ac04680f90c361e8200dc48111a601a41e883eb0b2e120405f872d075e00f41d88591223a01dc00d900d22e2186c38a852510d902fe1e8806907d60ebc240803d0b2e0aac1588237046a1cb4232845b05a603e405f844908e60c9a05fc3d107d60ec41d7801b263641dc33c4069807a0f4405f82a3019601a402a40cb817e0e5401e8597096e032c23380f88197027c8cf90090986117423382d309b902fe1ca803d017e197c0ea40bf83aa12042cb8423017e0a5c14f911d00ee06cc8f2852521a902fe1e8800b04da0e541c784810846164421783e9059a139c2cb84bd0a4a140c16985112176051423891e50aca11bc2af855d077e02fc157846d05ba102483b85810dfe167c72b88030c021f9423e847b019610643ee87a906560c9434c869d1b0639f2065ce6723363ae205fc45b0386136a01ec42b08ee078c24583268017) (ReplayFast.packedGroup 6 0xf8c4648fd7263e4bc40a183530216104a06ac381028a0cbc92e4071879a0b8a003c0710952001a05cc3a5058e33ca038c00700e202e4870800700e202e48f78a8514f215ac0ea89ab028e299c16083e302e228ea05cc07114f202e454280d5022a26ac0a38a6707ca15ac7ea8843109a3e5c3a4859525523fdc53f8a29090a035c98340d594f202e4542856b14be28ec06a89ab028e299c0c0c77d1b25035625680068173001c7e8807194f2001c52980b901aa299c0a389ab23de2a148ec8a3b002e01c206ac0b914f203541088a53150a28ec36781599b1e30b206ac00723de02e606a8a3b0172299c0a38115135502e606a8a3b14a629e40ac8a850d9e30b4421884d1f2e1d246218a29051e02e20acc0d5147644bc00340d594a629e406a91d91509035600380d50daa299a06ac87f14bd02e69548a7e80e303e453f400780e2001c05c89ab01aa056452f801f0302084451d418187c60b04464832d028e299c7cc824b1b3d056603880b913560c6c54140d580e202e44d5814714ce2a0c52983c301aa28ec18a914e81ab051c53390f514be031e1f18d4a81730454038800714f22a0c51d80b91452046c52980d507c60b047cc81590a9a06a4487825b018e2ffa0acc8c900061b0441940d59506046c52985890ada07741ea8a5f25ba215442d87730f0a2cb418c82f714920514533885f071e03520a2c3c50f8d046e8078c4281ab105c46e80d4817301c451d8071000e49ac5298a83062a0c7c52f8a4907c6461c8678a6680e3001c05c816f023601c453d8a2b14c21ca425589ad028a1dfc6c987fb147905163b988a7020229a2038c72907aa15cc0388159000501c605c816f09460364363872925ee02f41f2837b117a01c208dc72901c7163445140b9817229540a28a610626038a05ccc1101b217d433986490e52051405c88bd14b902e60a287010e52304406c85f50ce61924325811b095603f405c8e590cfa067c52641458e52496a08dd23d03c2163426383f681c712ac4d640cb87be1c741ed91fc818f0f7c33685ef0e3901c65198a5b0b12189c944400780e2001c3964071800e29e45428a830caa47540038a79150a2a0c32a80711186297c33e820a80e3001c012906914762a1453c8a8314523f2c03840078236001c0638a7b14a2032c19089a8819729ec18a8a5d07c6032c421831f05ea070a065d239140e28e2063c0070236031c52a8145027e210c5158f97026e4a5c51e40c78236001c33a86550196038c2ba8e9f07a604dc6798cf12302031c7368181033a0c540cfc321134506764d0831b149906060c081fd0a72210c1f18ff0830319544d084a3033e055e0958de681c719540c040cb819604dc07181570a72210c7cb8315252e28ca0abca31149a16245ed83c7184e293a071c0cb247a052c09b83d30caa15ac1f1906d06f6038c29c831f10863e6c7cb8157145e3e54106415791261c8c34d8efb09620a7c32040e3826e28c40718a410c523bec258864081c70f8c7ca86cd149d032e0658a1f0a72210c7cb80e314424b740ce40e3a472281c50e40cb8caa09a409f8c0501c6210c4268f9b0e9233bc0ab80cb022a28c20abc899024a0bcc91c81571461060607e8e4b017302e406f80dd143d02e64cd80e51341001e08d84ab000e29ec4d480b90636297205cc0b9042228e205cc9a914f602e487a8a5d1f96007c513923d1f8a0f8c16081ff07a23a8c0d58a76817326a453d927121ea2972003c4ab0236001c4d68181026e28f405c864f14c102e609b8a3d1d3e03bc91e83e301723e620c0c9ad0ad628ac7fb80dd0ee21dec6028f9b1f2e213c3288fab0d8e060451e83e5183a4aa47ea8a8114d203ec8278106830326b47e58d9314c1001e2558007030207c409b899d063628ca0f8c11b0956001c0f8831b133609a4896884284173c2c1a28f0e83e3268c3618a208303001c08d84ab030216240f8831b248233246138a5883e316244d18bdb078e309c4d241818196288487a899a81971b0c0384007823615ac255801f03023f141bd80cb03e2001c91e814b041608369528a3484173f1416083e307a2461c1ad8309145d07c61088a1c8197046c32a8c0501a6032a0c0c3e302363e640c08e9f247a03bc05cc3e310c6309c96780b8835716b42518099077e0d6c90784f2833b045450e40718b1219541e68269180a2f6c421884d01c6227c7cd874902c62cb40388cee83030b041f1865500fa0f447cc8ff11f96210c6648a2319d220cc001411b950e046c52b8181064226ba0c0ca8703020c54531418187c648e451f831f14963e548678a6a82372a1c25589af023628fc108831b14c5046e53e89af21ea298c1f182c11f323fc43b88fc5030229ac96788a7145a48f408d80b88303461c1918a4a82eb04f41f3415782c601c4596410f85d224cc38e409d80420a6a017c1e502e900861b581bf021e29ec2c08021000226a4528932d261629f4513819d1472281c400930303021682010c36b037e043c04e83e30b2e00bc0108a26805f06fc1b5809d002e28e4092858111520bcc2b4892b0b3e336c528880110060f247cd877303de07c40b1802f00e100867fa80210e59043e107800102ae06fc0d592610b0208e404e81570356082c1ea810f228d082e0ab81ab24c208320d5c157013a230c107809d037e47bc0d58a391352))))) (q (q (q (ReplayFast.packedGroup 6 0x159c04a80af0b06031c0b680cb1f260eac1b28369053608f4363815d0a4e07c40e9917102ee1944384820481970e440b683cf1f260a6c1d5852700c301847d440c781d6025404e808b015e160c2b392e1018e27a455583cd16ca4c2440440c7815e160c063813f261627da063d2e1015e160c1fa8ab8815f02bc1c88567053605b498a84e10a561ae2057c0af25c22a3409f8b0280bb01740ba81ee8117027404589210ac615a47d78ac08117022c04e40af81d62bd204fc5c7249d025603b809c811f06fc5c4408b82ce027c490407d83ba05ec0d3820105f20bdc960404b8a4e0e8a017c32f24ce457200ac54304f20a4c72a400f8e5a0af2005c115002a002c1ef8701001e0b048ed83e303ed003e00a810100160054007802f0e4e241c5828aef06322c92017c38f00960cd4017404b871e49dc1d68f94805f0f6c36e841718ba02bc19b8097011e097c94c4015822a003c87f807d23de0af4007800b24d6012c1bf807d07c60b040d083df0e020cbc14d808b163a15b466e8015044a1c4c38a802f05cd022e633824b1f3101f6007807d022a43fa03ec00b24d6003c08a837f009601f410c8b0480fb0f1412a81790ee234cc58e402f81e600bc839401582a60f140ed8cdd03de08943b8920b05d1003e2568007001e02f41c882bc801f001c00783910451003e005808b01e60f7c003809505820f8c97381171ffa0d4400a8489092601f4089800f0a9a1c7203ec2c10e0219443368715060e01f482588c8812b04540458007012a03540a48115001649ac35e80c715de0c6458240c7801616240638abd1716051415a857701950356003808b012a002c93581150d7a035456f8b2517620f142c4832f0702042a06ac00b000e022c04a8ff9128e08941d78395022a03cc076926b0d7a002c06a8abd160a2e2c0f683c50b120cbc085c10b0e41035635e800b01aa2a5458692bd078a0cbc1c0810b90aa15dc08740d5a5ba215442b87b10e8a15dc055800b07be1c7436380d505360c9c224855703ae13bc2878267174503561978381069a4ae437c4095822a002c935866d05ca1c5438980950292034c06a8b95157a2c145c581ed0ada16241e2832f0e42484442a8b9b0ee623f483940d58d7a06bc063c58925ba215c3dd80d4812b0e5405581aa8117002c1ef8007018e002c003810b22e20fa40059171072a0bac112837b07be0bb49358115094e0a5432080950222022c0a4cb25173a2ec47e98b5a811719f455e8b0517160f14045409587be028404a83f3038220d438e85470291044609c84951df9042e00586510cda1c54389810a81ab0c6455280d51685042e00580070e0204540858b25173a2ec42c4832f07021a1c9088b5b02222f32085c007001649ac08a86bd094e0f7c0858abd160a07b45c58589078a1f1c1978721056a484442a82e7011a2e6c3d8822522123fca085c00b094e0454380829b0222042c0d7c31915dd042e33e92dd10b20c643a3810b169504462c8810d072a02ac09c81ab0222122c11b81ae82270b0497391fc818f4b9c08b81fc810b1c9c362406181560d52025c1791529009e2b6821e802f0f0c3d892cd0e71002e256800b0096005c01392d707222d6c1c28b9d049a0a6c8628eb4804f012c10d801780162a0c0638b5b070602145ce8907164a018400b81130afa2f340bb8721004e215c3dd827b06f1021612b8b5b15060e0c0bd82030109031e025800b1f2a461c1f28b9d070e2c9494b817b10ae216c3dd878506f20be4100404b80162ec40258b5b04722e141e1829b17d62c942c48687018e2e72025c00b04722e145d883c307aa0e549738fc300962e7459286bd10f508e60058bb115062e141e1823f173a0adc11c8257822a2c9211fc8f3179a005c0bc8b2484730cbc0ee874321bd08a61ea8a4507d5022e5c5832f03ba1624944929724221f1c363885517360ad43d8855b0a4e15dc045834683870cbc5a140ad815a070a0f6c381171507260ee85890f8d06a6470872080170454005407797d60a6a005c077001606a496b8b67072219f457e858902ce2ac496e826110aa216c0bb87730f0a081c08181c916620e1411441c98156073c09c814b01a607b42b68b7c835301dc5b7800b15fa07241f18541035108a6598862916ce3b2c1bb886a839301dc5b3800b15fa2df433e92dd04c221540bb877303920c6459841c996de0e54055804b039e2ac40a5856d23e501de03b81c900164b5c11440778392002c96b807684370e445228f948393002c0e483d5062a2c14973823e8393002c03b83d507c64b9c8678a1480ef002c7c88315157a046c5ca404b8156012c9788fd705560acc0e4825f04ae01dc31c846503ad002e8b3800b0472086c8c3823e8017086c58683c304720f8c51d838b00161af454a832f163a310c08b87710f6e1efc33f83748017086c51d8b0d047223cc0058b22847f0c7c5774239843608a618a8b048437241c003421982f22e2a107c5130609012e1f0857b2566012a106c0ad1aa5043e3d88739056a043a0aac15506be0ef419883488417044401141fd85823efc17392d5027107c607680af089202540eb41d585fe0dd20d5c2b303560aaa0e1c53103b1043e1ef810e835718549a341a99f222ac2086c2c30219067e10c821b0f7d06761c082da8287488c37e410b8c4e1a7a06bcfc50582) (ReplayFast.packedGroup 6 0x40c197838106ea092c0c28abf217622e2000c069000202b4480805280030024000806980123f141f1806901660dec7cc824b25420cbc93640538012160c93583d115724b74197838102261a1c42b921102ee2a8c3a28ad5072a02ac7fc820d075a023456691d100a61f1437e4001815a160c935808b011e159496e885b0fd2166400080ae811f2b140478319154502ce00492d724d62b142b29315015f129c07040ad801201a6935811502ba4c5428c84a7152101865648ea309d62b7202fc3b90165003611e800c80bb1a84094405987aa02b202bc1e300bd00be0458b8a80030cf4000402181da043200cc579051900461ef91308013002400c92e100ee00842c18011264100860858af715162bec11789c68033129c0108583001200640ef8b748043002403b80d50033146400492e1262a00462b4856515590026034818900d2160c004801100324c2c08d8a04803301a400885830ad2146498940118022159c38380690b064b8403b810b0b3e200c7ce8fd503a50046010800925c201dc00889bb15a62b342b281dc80230084970801124f6135c00c401180124b8400889c3063a2aa2008c02100124b840858011005e0c7454f402f802215dc1ea87270e321b1c97080690a3216848f78801100a3e6c3a2871703de2a72008c10b25c226e400889b2804300242404011844e0042004c4ad001100461ea872706e500262cb800902220024055839500d24b8408583d50aee41b407f8bfb00b200442b483c9004203cc287814b00c100460088ac915ba00bc55f40118022015c18a8ab680b3149c25e81d906c6136a02bc315022e2aea008c31501150026092806901d2002402b801116be04fc5aa40118ad2160c008859e80af01a400480e9024a06840858597015e0174113872d1d66015c287805902cd01761e485690b062e9c5d2805d104902be07485970c821cb43158f02801303a403492e1019600248e080ae8197073c568400981d2042c2cb80cb17f6090490d824322d2015c00485bb0a4e10b439680f68197042c97080cb0c82043a074c0690b06042c1ea85770c824ad40a4814f02aa064c0748b46832715a44454155844e0e247568eb31d4a18ac1f483110a822d8a0a7c1490c8204940aa8519029e01645a241558b062e94074819f00b1053e09285190c563bc429381aa8293190497080cb021e47048c88aa2821f4b84113831f15a218ac08785190a4e3cba087c6e51e65032e564831f153d01a603484a502924b8403b810b019612744e640cb821601dc9708149029e043c0d380cb02aa064a0d3d27b00d1043e28c810b00ee4b840a4814f034e032c2c0810f02ab3f540aa884c834f052403492e100ee042c1ea8727061e03f46548e53044e2a2420f89c48327275420f8a9882ab4b8403b80cb07f1053e547841f1395052603484b3029201dc085814f161221dc58d414fa5c201dc0a4810b029e146497080770292032c08585810b3a200c3b98f9d1886069c0c9414f951e2a641e18519035e2a4a0a4c06925c201dc08583d50e4e15dc05e92350e3230ec0a48519096606fc584414982ba4c52034c06925c201dc0a48a97083e274a0a4c07700d205242c080e92616273a0a4c07725c201a419089b080d34b8403b810b00d22a5c58781db079216040a78b2907aa0524973841d160d053e09f8b1e829301dc0858b0f25c22bc41c4814880d34b84085859703e248d41ca80690a62168c0b5872d0c3e0f542bb83e302aa03fa034c1f101560e5497080770216165c30f83e300a603fc5fd80690142053a0f8d2e100ee0c7c544858101d22bb207fc0ab05660aac30a900d00e603fc09c415586c61e8c38e41498b020f0c54b88ff15e2076c113832f254205140a4885510ae0ae415d86d10f621eec1a38375049e09440aa41ef871233fa0eeca9123de07720f6c2b7103d07761108ab683a72b2c1ff8a8e815f16040574069962601a458040218ad2160c07981d7029605dc865802080234cbc00841cf8b064cb456941bf873e2baa0d7c65d080d01862c180610b3902be55380af155106ae2b485830b3a20047cb92a900b22eba0c4d303053500be0ee8189005d069e7ea8b20833f14645d04193951e2bdc585813f1621038628c8ac280b3160c2b4859d00b200464008f9b02c6200c3b98569079200848af80e1027a3e6c0ee819f002105d60c7821c822f1f4c3de811682cf2ee409f8bc282bb15a42b28a9282934a844289100822f0e04107402f870200ba089c381065e1112088c72d2469043e4ea930d1531042e19e800125ae027202ec843109a3e6c3a482051f360774103819f00b903ce0ec8193039d031e02e81628023058c0088b2c815b1c9c8a340a18a4e0a6a030d215100500861e4856903dd000614d81bf00420e440ae83cf00023e4c1d5852702da01847d481d30142031a000c0ad0042068404580010daa4b8456d810b0c9e284c43e80f30a324c0c502410b844226f2056c10b0041025602e820480030254000802080c3149c0b6806080030e44000810b010a3d3c98a851902da02b4589410b8b2e13ac96f40018002273c57d858125c24c2c54940f3879a160c61e908b0b3a3f9c02e40d5894e2be2065c5670ad22a62047c393015608d464588cf0355022e045808e818f11240f8810c815f159c3a08824811702741c883cf0116)) (q (ReplayFast.packedGroup 6 0x4542072c11501ca0434044812917d6043c0688937039d039600580e50e4e06441ea80d1039e2fac08780890252082c07d832f0ada054c1e281db00d64af43b887af10aa07cc18a81e90e72034c92a819681cb002c5f5810f01a2073c044812902a60f141ea8069041615b47e88577032e1c6407286c703e61dd43d9811e81f7084411440d1822a02041f28beb0b26043c23b8211090a03ec114817701a204347ca892502c10346044812907ca03420b0c11106320642068c3cd1f2a044406887b90f763e7495f81731f560c4432886c702c2065a07cce971bce068c74140f181e203e45e240f18432001c0788271179609a458f91fb011205dc56c8387022a06441db876d04460932138c27304e203c2139c52301e109c62c583ca84d308644838006849b128c5dc421981e2086403892f315b203e45e28beb04ca2c7c20d8bca84330934078821904ca2f2c5f59225163d09369708ad884332f141978697163e0e04078887323f5064610c824d13a6064450d82690b1e0f2a134c32904310986919829a8323064403886cf04c226b41c5824d13a602244e081530ade4a520c8c24d13a6086413089ad011227041c3829b03223e7c36388390a3e128c5054191843209344e9829b23f6064460e817302110986126807713a5006619e8018849b093450d8261140e210c7ea856b1421093614d824d0431098610c807104c2099c50d42658b1614a41e5426180e20864483826104ca26b2133c7290201099697989c084c3086420d829a84bf1cb425c42558326002c0cb4149829203e4557414984aa2a2c0a48c1d0b1e078c12f80ab8ae212f4055425f8946052212ec18b02be4ba212ac2551566097455a8907143e097c4da8a0721ea210c5558aad19220c8c1e092e7153509760a4872904b9097e255814884bb241c50f814904ba162c91b814884bb3a8c557425790463c0a12ac4a90291094608a8220849f24dc040802e849b1ca491942078a2e09ca03cc727040e07847eb80790535081e25a800a8297052c08681cf0112077c1e9824d045247bc10c820702220c7c0cb9005072e3f12103d2e7040d09360e7824d032e0adc1e180890392077a126c1cf0112077c802820782f2043a0a5c14b25c2043a0a5c1cf06fe02240ef817b078e0cbc367907b02960d2c94a88670f5d07a61978153057d070e42a885b17de1dcc063c785018d06de0db800b017a12b439641b7895a003e1c8800b001d04de07581fb03de09a40fb408b887a1f2c3f9820680e306dc0458b0f00e21fec5da4071836e022c587813700e22ebc0458b0f079a2eac08a8a031012338c3b84071836e022c5878071026f04dc564407183d201c4383808b161e06dc8fd8003016a424c27d84ff0ae21bfa038c071036d022e0db808b0956280a000c0010385002e000800a800f00040034245800212ea121c001048906c600081b08483000439940258002009211fc0010d7908f60008d0a84730004529422f8002220a114c00113f5089e0008b6684430004582421d8002297a10dc001173d08660008a16842b00045e8420f80022f22106c00115c1082e0008a0e840f0004290420580022e0a101c001179908060008bce83fb000458b41fb80022a520fbc001163907c60008b0c83df000459241df800227420eec00112b107660008b6e83a700045d441cf800228020dfc00114cd06de0008bb0835f00045d941ab80022a0a0d3c0011451067e0008a84833b00045384197800227ba0c9c001170d06260008afc830b00045be416980022e120b3c001149105960008b4282bb000459e415b80022cc20aac00115dd053e0008b5c82930004558414780022b3a09cc00115ad04c60008ac6825300044df411b80022a9208bc00116a5044e0008b5a822300044f1410f800226aa086c0011431042e0008b9481ff000455e40f780022e6a079c001173903c60008bc681db000456f40eb80022c9a074c001178103860008bb681ab000450440cb80022e8a059c001171d02be0008b76811700045d8808b14d201c62b8807125c9022e000808b15922ec4057814b216e1dfc3c087730fca1dbc0658bb51822128c3288ba50166021c28f8baf02fa06da065c08b15923fdc5d540b380022ec429182151756102406e847e815f022c56482811a862eaa045d2e1120e29a2038c29b000201dc5878bb10a5e15c40d0895f097a1ca49708bb5159205942b7858900e2281c3bf8771011502b605a8efe8157122c1b8409d850e0a145fc404f818a04c48894013802611cc02740958be6065a047c001157a2b840ce8ac6811b00045d68ea31619022e04a8bee810b0004255800a80330064078829a80333e4414d852b02d212f400c909c80f301e41a1400f8002003a040c001028d01ae1c0825480d3000415e40118e4e0026042801080030274004800101d501861ee84131f7d00467ec9235075a0042029c31b06420c8c595400180d612b400483d100c2014c0008ae30b2e1cb405e887707222b22029c00907a2014c030c54501ea07d4040813902b60084105405380c221dc0298061000200242cb872d20d248d4034405380c2014c0008877158101a654c8aa90b061a1a030c0530002165c045872d246a02f41c88319153d014e00081fb00110006004926b000203e4950800315ba215c42d8beb0f761e1454b8b2d00c2) (ReplayFast.packedGroup 6 0x3e640a4400d801a210a002c005001202040f883c5047e00343b888a703ed00361c0832f1f2e1edc03587bf0e3e0dd411082b525dd00165f7800901020414002802f0b121c8442a8773114e042a002c009001a000434a824507aa02040088907037e1624046872110aa216442d87730e8e1e140b18177000a076462181d2800b0f8c34a80250276040c04082c11f32420c2ad861b0cf613bc0d8862702560c8c34f81650ca2016c12d82e9024e18e40029337046e0ce402a8e3280230f8c2a0400d820a02046c78fbd01be00ba004c22f025203b40ef8011067a00242b783cd252e241c0e1400980120034008c00901da077c09481cf02f2043c0088015021a3f440344015825203b40ef9225039d00460e781df03420044912810c802301c4034400d82020432004c0ed03be04a40068011002a04344838589253a2fbc087829b10ae1eec00483c5065e0e040ea81c8802b04a407681df00221a540d64011845e00042b783cd120e4874008400d81da077c094822f04520f8c00680010ade0f344838d4b0023281c94b8bef0ee2031c42d400d8d2a04a407681df0e5a08a41f189070a82043c14d800989d6073a000c017000e0034004800f002a00440678081000206140ec807902920f141ea872722a2062440486970ee208142bb803d1f36149c25e8133084e22840b14001863a02040b2815b0002045c1e1872707aa01e400f86db00b205540f6815c803f046c1ea872700020dec8a88155101215dc3b892e30e323e6c3db86670da60dd46c98b2d0232092c41e815c802b0e5400692b7001d003600a80eb001a005c0cf839500121624390885b0f0a007c6c9821a803f0f8c8ed8863035e15041064015801a003c00b819f17d602241f283fd246a08041068f93032616140ed81af028a4aa43728381056e215c10d87bb004d003600480dd001e002400b819f029e049407883d1200a03cc1f182c1003e0034174882700ba19a43fe8351018a013c83a80c10092005437290932039005679982931bf900360078009002e067c078900501e60834160807b029e0f8c0068047048e16ec3468d02801b0f8c1d38fdb0b0e0b7c02e92d5001a005200fc2c107c60f4411282e9104e017481287fd003e0d44027809d077e11ac45840f3835e03c4802820d078a0cbc0a7821b08a21ee43b98809041d03c60a7831d0325037609282428013002408684ad001d002600b800f0016043c393800900e3002c087800b032e49ec088831123de08a2013c1db065e05141ba82b505a2092c97f8f08802f241c00780170e4e03ac08a8243035e23cc0134017920e01c400b80ea80f703741074027804e080200bd06901e2064c0d7837f065e0224106815303b60f9414d8593090a05dc00b807a81e30f3c8a84071801e1b540078fd1001e241c897800f01e247bc03840f187aa002c105814b039e04a4197837f02a60f142b691f30eea1ecc6d5407183120c4c110400f801e06ac038890703dd01c6038800f035623cc013820281db009c14d407180e202040c8800b01da07bc1f2825e81db003c48381aa801f003c0c880ed010201c2076c0ed04060cbc07d837b072a044c2c292f5027e1a1c0bb913b024203ca076d2e10272085407d839100e2003c0c880ed1f7a21343a48ff701e104e65f581ef01f60e54089839100e2003c0c8802507d2162434380f31f2204e2007c00f01f703ec101813f07ca187a09fcea303dd03ee07d80f307c6187a09cc54101d903ee07d81b7032204145f581ee81f7009c5f781ee81cb0f5482f40df9f96076429c81d281b7036c1c5838902cd036e0b2838d037d0346026836e811f023c10482590a46009a061cbbb0cb22dea026c107009a3e7a02bc0571ae5023e0478027014f128c04c408f804e3e340f1848b010715c4843405f8aea0a84679403b81961b3c0744027811200ec02f803b004e341c38380d105e6023a02fc21101fd00ee5f58007007624dc013403b81a2074c01380d102620f340728beb037e20243bd884f0ee21edc7cb87750eee03740ee81250d8604fc6028fab00e2076432d865321c200bc18b83870e421b24164853d0e3e0e7419982fd0d020bec061833f06be0de43c4817702fe08b4469839b0362020c20581510075009e0138139004e039402f820f014e3f4401240a78e4e03c406881d317d6001c1c583c50e02054c1e883e503b603942c981e3065e0c6c085875d02420b048418fc702ee084c3b580a70369017e01380e500be036c0c2405f804e06145f580070792076c01380d103a6054c0f58771065e0dfc3df8fc7056e042a013c05f004e037c07280d1042203ec0b4831b044d03ee0ed83c918861dc419080f3056e48ec03840df804e017c076814904220c5407f405781ba037c0a4402780be015c23b812101ca2fac003859307ca436c07d802701fd03ee1bf832f01f60f1445382c90ee103ee07692bd20fe2182053c50f0aa20c9a02bc05f01a206bc07280d117d6001c1c380a70eba0484841805702ee19ec19690810e3d029e038831b005d017e06880a7035e017c1ef80fa80bf0f5439383e501a204c40ec8c430ee21edc1e4870103b6078c05e837b02c21efc19683bf19f6017a0b0c2b5056e401c01740a797d6001c0728161078a20242b687750ede44bc1bf8153218e03a4053821e82c344bc10640fb8e4e))) (q (q (ReplayFast.packedGroup 6 0x1340de815f24de015421280d08077020c01d902b0142022c32180030dca02b422d81068117020c1f192f71f26027c72b800280770e54021808307c64bdc7c980a1007607442b880870752027c72b829b0cc6124424780cf017d021e7cf829a807706f404381bd072a010c04183e325ee3e4c050815f02d60a6c2c58063016a0eec8498ccd007602a2043c3950086020c05086c70536162c031810724de02d48e784911b4d006600c8000807715c425e926f00761582029c053010e2da418e8b3e810f0c4c18b8b32807b00f4017407188da01c203fc4690c81010e021829a80e301c47738ef100de3b62021c08d010e190400881cd038e010c03f81c70022021c021808d0c8202640d081c7039a139c0458011038216ac05d408b98e632c465f808b197501fe77c8ee300fe3c0a021c043003d01c6038807500fe3b52038cee500e23b5a046c4a90021021e251801081070494040d2e10009009e21f802680ff10f4013407b8a3e009a03cc43b004d01de21c802680eb10dc0134073886a009a038c433004d01be218802680db110c013406b8c4e009a030c2c10171017e30a809480bb078406b405982f6087c29a8262804b0094004400d835214d429f800d0e19015e11f8057079a15bc48381f1001a3f5202bc1fb02f204c2027c087004d008e05180970045011e0378487010610b201ec019043500560408009802a309c004403b819a111a013c05900da016401384ab009d009e01e8a3700b2009c58c872b0075009e34a8059007a28dc0138b1b0076011c589403b807a48cc02b402780b21ca401381011611009e01e8a3700ba00ec0138c610ada2c4a02ec05900ba017c80787fb16120164133805f8ef6213c02c807100c201cc02f803b004e0f34395806a80bf241c02f407380e2017c4838b1a80e30164036cc1d0922023c14d406184c2016202fc03d000d017602e87750e8a1ecc3b78059007a00ec013805f00c2036436387fb00da0e0408f870b14dd01b651b82071629018602c803d0076009c53a8bbd0a2e04b40bb817d23f62c6a02ec77b109e1dc402c803b004e01843948fbd007a29d41c5803b004e0f147cd832f059242dc02e8b9280d72c645898c9116350186919805880bf1dec427803b1f7a009a02dc6950001016602c80d5022a07f401e89070339016601d8049824a001201ec01104c200ec01e87290016001201ec03d0e56004201ec077007a2eec01e872d0076009c14d841b162500f601e80478076009c14d872d008e2c64361806a808f00ec02d403d81d22c6c5e1929710aa1dcc023803b004e43d44538b9325ae2e9a01dc03b09520124044803b07a615d401e8bb91632282c02c82cd19e633c41898b9107c64c6497b867b12722f0a02cc089007a2c645dc803b247a07845bc805917220f8c0b782c11f8a2f0c2b5809906b605c45d2405980763a7c01e8b7901de01245058089163248f41e9805904da4014539817b020a364c3c2885b05e615d40f0805f1cb631240a08199032a12348828e671cc64ca4391405fa112017c03a80731d263a4424a93291d31016601e804914160c5c5a64049895600ee01e80e1001e02240fe8049016600ec005807f01d24764057403b809202cc1f1808903fa03840d880590ad600ec0c680ae8077035404087070076056202cc03d0001012602480d5007a003c0708059062602ba02cc08903fa03540d8826f01d215ac0c0404981c20c04044805903f900f6613803d0196022402481fc807b0184038803d184e01e40368539199227fc9438b6a80f3210c0388089140e01ae25589cc807b01c4044806b141a2c6c5dd9287007a2dea038c08900d604940388079009e2c6a03cc125011201e46648c27009e2c2203cce9f01a6210c42587e7024614f4929407180c201ac0448bbb1626363c036cc2720762e82030c06100d71ca403640618ca202640f0806b250e0f74044923d00e219545028b1321ea01845c6407181120f7404c81e1141a2c6c87a8b9300c30f8c1608fc503ca3e64030835b200a4b3a036c5751fea0e847c783ad01c6497c1f180bd00da3c2c03582e9238a1a74781406d8d2a0cec1a28f0f0d36095a035c0c30caa195c5ba405d84222c6a02dc41b004d016601e80ae80af066437291411d41013e0278907252e001c14d885b0a5e162c25e878502c605dc0318505016a187472b80d0809f06c4024c01102f2067201ec27721d23e7429c803d00922f0c02784b501d1013e01e80491f3a14e45e187731886009c2c4804f141a33941298b92809f03a433081b0809300f43b98c43004e1c1c000816302ee0a6c2c58523012249ba01ecf9d0a720c8401e80d5001603a201ec7731886009c7ce8539064200f4023c4ab141900f67c890b7000d009e0a3802715a61ca41308146804f0a6c013803d008e26ec5488ad121ea2adc1f18707159a15ac32a8049058205c44838ac325ae2892024c0fd0cea015c72540478952051a01ec4ab028d009e0a38c1d03c6162c055401fa66a105200cc019003e03fc7de88431f2e4a5c1284019803e0064110922501fd006611486cf078e009c10e801901fe15bc5f5806d01ed009e12780ff003f022411092e1002f241c10e401582960022008d2e1036e00160768009010200140fd8131065e0e0494b8bef10ae04143dd80ff06ea0f8c6a5824b0786) (ReplayFast.packedGroup 6 0x62200ac9db136648944f34001895a12a404084a9095a00540ff805d095a12a400a802700321a5400083c7000e0cbc1bf807c80331a5400c802e804f12b4254800509520f8c34684ad002a218c1cb803107c615e409a80610619002e00880068007002c00180bc8017002c2f885ef020e0a6a005c5ed0bde18cc072872c800717b4154802d0006055c001802d00160a7c2f6848f004e0bf417c8f56804f002c248829f091e0c2c1bd85ef0c6618d43128027010a12dc1ca838f01b2001c4f9809d13f9009e08584ab13ed000e013800b0b7616fc3c98002804f00b4015800b053e17cc31a8035004e04ac7558ebb05aa06942478ef2806b002c016802b053e0aa42f9826d1bb2376c26287891f4a19dc2478de8805b002c01b8035005a124414f85f31cc2398c16a81a5205100de24885ed1cd900d6015800b09220a7c15485f30bda09b46dc8db71b7a13143c484fd091e01946df402d801612441548db50c6a00ac01680270016124415485f30bda09b47308e6d10e213143c887d5006e16b473a402b801612442f8802b073200ac005829f0be617c42f68edb1d4e3adc16a81a5091e3b72015c2a90be2377a005c00b0be200d476a400b8be2002c01a82a91bbd002e31a8077005617c401a82910c6618d400586330e5a00ae01a82a90be2386c7b285ed0be200d47b680350be617c479185bf0c6a18cc2f685f1006a00e4136802b042e1e247d286e9030e39dc24a8f6e80730a7c7a08f47053e3cf41548e0100ee3cfc2d6800f0d323d0c4188f44806b0a7c2f985ed0c6a09b401a8073005a00e40208f171e9613143c887d51e9a16b401b4041807218d401a80730be617b41368041008616b47c086e90f2e405c0224043806a00b431a80730be617b4319826d001e01bc3cb86e91efa010c033406f806a00b47f5803680cf131434c8f26808b3cb42628f7e8083125401a863500e617cc2f685bf04da20c402040438f221f5401b40419e563c2473c82d5098a0be40958bd90f1900e631a803500e6009c14f82a90be617b42df826d011a3d2479284c50f123e943748f7510623dda01ac29f055217cc2f685bf04da00d46f98e031c42023c26240378c6618d42ec8042806b0a7c15485f30bda18cc31a85d904da01bc01a80371c0a37c47048039098a1e443ea804305520a7c2d68e0e806b00d415485f30bda18cc31a87890f9a01046fb8df5039602445ef88e5001e14cc34c84cf210e12246fc4041855217b431986350bb209b401c823b098a46841668403198a38b46d78041008712dc042841080830114255858d206900de13682a9008100d614f82a90be617b42f7863504da010c01b8035012a38947058e37042e12bc83087891b823e9485a84951c71010e6e48dc71b8a372c0338039042e12bc3c48db11f4a42d424a8dcc806b0a7c15485f30c6a09b404f806f0086068404980411c0a37c40e28035027a3742049c2a90be618cc31a826d0f121f3404980e71bea02142d940418c1a019c7d29043216a311c02084e719c2370c24a8e3a813f0a7c15485f30bda16fc1368df31c063884049808f8f1213f40328e231062389a032c6990c8e0bec3058682808700dc14f82a90be61764136804308221f343eb8fa50e7e024c6f880670c1a311c85a8db7092a37e2021c63500de0a7c154863304da021400384b7013e024c04787891f4a410c0218e051baa060c0204043853e0aa403285f10bda18d413685ad01f20b54707933d216a01040c18dd7092a010a04fc2a90be637d4048c5ad1bfd023e3198635010a12dc037829f055217cc2f6826d01261e247d290430122023470282d500ce42d40a6808e81230a7c15485f10bde18cc2de85bb04da16a42d6809109c612fc7078c4105e6066c0cc81090a6d02462738e0f0083019c020400b801612da047cdbb1c0a37d499e8e1c810b0e3c04780850956124414f848f061622e401e408f810a02440478655095618cc08a823d035e03ac0dc80f5036e021c02c8006811f0aa42f885ed0c6a023a046c08d1c4201bc716409d80f615ac04bc6cf0365025679480731bf5024631984ab001d00a62c58fe9005213d2047cde71db601cc774408d804e01cc7b940759bc601d46f0408b80160022043c0490012045400881a7120e07ea041c907047101760f88907037d005e00b822080ab1a54004824503420c6c02e8220801b1b3c1e3800c80a704540bd81a104820e1c0bb805311a601aa029c177022a1a5400588d3026e01ec0a1404d81ea0472021ce5f1cba01cc6d9403ba192469a00ec0830142010c01d80530006103c00e84a3015900761ca86e5089e09ac05a89b7081e049487b801d009a1e0c12440538106010c1ca80bd0e52028400186e5016a1aec72b90930ae212f4419861102da461426e90190559010e041829b04ca00ec0468053010640142b883d101160284092829b0b16018c25e818b00860fac1d683af076201542b040438106022c14d8663092212f403185710142010c0de8da7010e13742fd91ce811b12a4041408b810612a401d91150106028409280532176353c045804d8dca09942c58571097a01348858886811740e448f890f167d013637284bd246640142b882650b16158402683ab075a0fa412e805587a2442c8b882e901921ff4119404d8dca162c13280b507a23e4c1f590931f3e)) (q (ReplayFast.packedGroup 5 0x2da00dc02100320024097916e8027008c01284bd003200840ba870301820264009802e8007008400180ad003500a625e8032802b00544e24027804e009430e8e56800300a40004033a28a0002018c0470001007e00f8000805f0344000402d84ca0002013c06300010096083800080473e7c00040218b16000200cc5290001005e2b880008023128c000400f8b5a0002006c0a70001002e2548000801312ac00040058a46000600080050049000600280010116003412f802d07d2005c0058005001e00040088008802f00b400080090116001412f83ad00320f5c07a81f506ba0b3a006c00d02ee009c00581a1000a003c076801702ba22740aa400d804200641eb800d0002002411a8289071e426c0114021803200040108008804f00041f1808b000a097a00cc00d000a003c0008009011608f433a8efb094e01aa006c019001a0a7c016401180a63a72006c0050002022c39680190c2a0044002805f2042452c0068397079e48fc917400d800a0d9c2db80db0019000e32080030c71009601a80688033006401282a90059009600c800500fd005e0768017000a0c6400740198c4a001400780010012022c012802d006200cc01783d3004e0a940268019062a095200cc005001e00642b58315030900661ca8007071e0dec01b801900f500de002800f012e0c540ec402780020014007808b029e045c0138655184e0004045814f000a0594957840c805f00940168011010e03b40008009006e0f342b7803902aa059c0178843109a3e6c3a48c951212040c01f402f805e1c3a01cc025005a0e3c043803701da015c00540378002022c0a780ed0002022c075838f072a06bc02c819e80670004045815d071e00f2018c02d000200240188033054a00dc4a392a6806f03b4000808b006e03ac019802d230e0e540d7819f00b2021c01a88c2806f00cc01b8035007248d411c403981da062446192c7010e01640ec4037806200140078657006a3c2a019c0ed004a0554000808b029e00cc39188551f3a00d40178b7f1186021a01ac0050002022c3964033800207e400440318bda0014000808b006223bc338864d25d900c600280010116351a017c0010116053c002800f0caa045a016c0050002022c37b4027800a0004045833b22950096002800101161cb401940198002129c004400d8002022c33a823d1eb9001600084ad0011000602492e1001a0004002400d800e309c044802703e200340754005824a00943968019000900ae0dd803a804f4bc42bd83d300321c6438381252592016c0124019a5c2006400387290e4e003c48381250112015200cc7290e4e003c04483210106) (q (ReplayFast.packedGroup 3 0xc00d8d6d001a123400f40038016000a009c001000d003600b80ba80030a6c005801900020044001c4bd0005000600992e1001600740048191001a0e441ca802122e600b400c8beb002a18a425e800104e9008600c8071004e003400c81bd0051003600c81d7031e00340108017097a0094025401f803e379477880771dcd006e002801a801f003c6f7401f80ea01b403c8ee48037008400b822a8027008c00d80b1014a007c26c81bb002500960f382f08047006c01180b10136006401084bd006606ec0608099204e079c30e80308047006425e8033037608c200dc01b004200640048017097a04bc02880330056) (ReplayFast.packedGroup 1 0x130022001403d80010006378a002c001001e000e00881a10536002400d4001809e004414d80050012002c04c8001000e064403d806b002e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32307 : (runProg 6 (evenMask 217) (s32307,get4 s32307 0) p32307).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1.H4 := by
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
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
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
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3464 := (m.bitC 14 3 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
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
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [12] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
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
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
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
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 53] [12] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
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
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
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
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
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
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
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
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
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
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  intro h16 h24 h27 h60 h63 h64 h80 h88 h91 h96 h102 h103 h104 h106 h124 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u31 := (R u63 (R u29 (R u27 Z1566 27) 29) 63)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u59 := (R u63 (R u60 (R u27 Z3006 27) 60) 63)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s32307 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3758,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z745 u16 16) u31 31),Z4833,(R (R Z745 u16 16) u31 31),(R (R Z745 u16 16) u31 31)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6016,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2575,Z6808,Z2575,Z2575⟩⟩,⟨⟨Z149,Z4027,Z149,Z149⟩,⟨Z999,Z5043,Z999,Z999⟩,⟨(R Z1948 u40 40),Z6200,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u63 Z2805 63),(R (R Z7196 u16 16) u80 80),(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨(R Z299 u102 102),Z4240,(R Z299 u102 102),(R Z299 u102 102)⟩,⟨Z1161,Z5225,Z1161,Z1161⟩,⟨Z2235,Z6416,Z2235,Z2235⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R (R Z7477 u16 16) u59 59) u80 80),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z521,(R Z4608 u102 102),Z521,Z521⟩,⟨(R u60 (R u27 Z1417 27) 60),(R Z5479 u102 102),(R u60 (R u27 Z1417 27) 60),(R u60 (R u27 Z1417 27) 60)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6660,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3463,(R Z7793 u64 64),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3811,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4907,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1791 u39 39),Z6058,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2617 113),Z6851,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z178,Z4068,Z178,Z178⟩,⟨Z1025,Z5078,Z1025,Z1025⟩,⟨(R u103 Z2029 103),Z6284,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2867,(R (R Z7397 u59 59) u64 64),Z2867,Z2867⟩⟩,⟨⟨(R u103 Z346 103),Z4315,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u24 Z1217 24),(R Z5283 u102 102),(R u24 Z1217 24),(R u24 Z1217 24)⟩,⟨(R Z2264 u42 42),Z6500,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R (R u63 (R (R (R Z3234 u31 31) u59 59) u61 61) 63) u64 64),Z7516,(R (R u63 (R (R (R Z3234 u31 31) u59 59) u61 61) 63) u64 64),(R (R u63 (R (R (R Z3234 u31 31) u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨Z565,Z4736,Z565,Z565⟩,⟨(R u93 Z1484 93),(R Z5608 u102 102),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),(R Z6700 u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,Z3527⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3868,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z930,Z4937,Z930,Z930⟩,⟨Z1834,Z6102,Z1834,Z1834⟩,⟨(R Z2679 u124 124),Z6890,(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨(R u1 Z195 1),Z4124,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1070 93),Z5113,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u109 Z2121 109),(R (R Z6328 u16 16) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u113 Z2934 113),(R (R (R Z7421 u16 16) u59 59) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4384,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1322,Z5338,Z1322,Z1322⟩,⟨(R u45 Z2310 45),Z6552,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3331,Z7592,Z3331,Z3331⟩⟩,⟨⟨Z599,Z4764,Z599,Z599⟩,⟨Z1500,Z5781,Z1500,Z1500⟩,⟨(R u113 Z2509 113),Z6745,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z3938 u102 102),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z981,Z4975,Z981,Z981⟩,⟨Z1859,Z6146,Z1859,Z1859⟩,⟨Z2762,(R (R Z7068 u16 16) u80 80),Z2762,Z2762⟩⟩,⟨⟨Z264,Z4176,Z264,Z264⟩,⟨Z1131,Z5185,Z1131,Z1131⟩,⟨(R u106 Z2186 106),Z6366,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R (R Z3046 u124 124) u127 127),(R (R (R Z7451 u16 16) u59 59) u80 80),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R u106 Z492 106),(R Z4555 u102 102),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1349,Z5418,Z1349,Z1349⟩,⟨(R u109 Z2328 109),Z6588,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3385,Z7734,Z3385,Z3385⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4793,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1536 93),Z5976,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2526 49),(R (R Z6784 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3762,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z767,Z4863,Z767,Z767⟩,⟨Z1712,(R Z6024 u59 59),Z1712,Z1712⟩,⟨(R u49 Z2587 49),Z6813,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z162,Z4035,Z162,Z162⟩,⟨Z1003,Z5057,Z1003,Z1003⟩,⟨(R u104 (R u103 Z2006 103) 104),Z6216,(R u104 (R u103 Z2006 103) 104),(R u104 (R u103 Z2006 103) 104)⟩,⟨(R u103 Z2819 103),Z7224,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R Z323 u39 39),Z4258,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R Z1196 u88 88),Z5237,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2239,Z6428,Z2239,Z2239⟩,⟨(R (R Z3179 u61 61) u64 64),(R (R (R Z7481 u16 16) u59 59) u80 80),(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨(R u27 Z531 27),Z4676,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u60 Z1428 60),(R Z5512 u102 102),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u63 (R u45 Z2398 45) 63),(R Z6668 u59 59),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3488,(R Z7829 u64 64),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3821,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z900,Z4916,Z900,Z900⟩,⟨(R u103 Z1809 103),Z6068,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u60 Z2646 60),(R Z6855 u64 64),(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨Z183,(R Z4085 u102 102),Z183,Z183⟩,⟨Z1035,Z5086,Z1035,Z1035⟩,⟨(R u104 (R u103 Z2064 103) 104),(R (R Z6298 u16 16) u80 80),(R u104 (R u103 Z2064 103) 104),(R u104 (R u103 Z2064 103) 104)⟩,⟨(R u104 Z2872 104),(R (R Z7402 u16 16) u80 80),(R u104 Z2872 104),(R u104 Z2872 104)⟩⟩,⟨⟨(R u24 Z356 24),Z4332,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R u24 Z1224 24),Z5308,(R u24 Z1224 24),(R u24 Z1224 24)⟩,⟨Z2275,Z6516,Z2275,Z2275⟩,⟨(R u96 Z3306 96),Z7536,(R u96 Z3306 96),(R u96 Z3306 96)⟩⟩,⟨⟨Z573,(R Z4742 u102 102),Z573,Z573⟩,⟨(R u93 Z1488 93),(R Z5620 u102 102),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u104 Z2472 104),Z6718,(R u104 Z2472 104),(R u104 Z2472 104)⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3876,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z934,Z4947,Z934,Z934⟩,⟨Z1847,(R (R Z6112 u16 16) u80 80),Z1847,Z1847⟩,⟨(R u113 Z2708 113),(R (R Z6940 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4132,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1083 93),Z5123,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u106 Z2171 106),(R (R Z6334 u16 16) u80 80),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u60 Z2947 60),(R (R Z7437 u16 16) u80 80),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z455,(R Z4388 u102 102),Z455,Z455⟩,⟨Z1329,Z5376,Z1329,Z1329⟩,⟨(R u109 Z2315 109),Z6560,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3337,Z7598,Z3337,Z3337⟩⟩,⟨⟨Z606,Z4770,Z606,Z606⟩,⟨(R u29 Z1508 29),(R Z5809 u102 102),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2513 113),Z6755,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3979,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z986 u91 91),Z4987,(R Z986 u91 91),(R Z986 u91 91)⟩,⟨(R u104 Z1863 104),Z6156,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨Z2773,(R (R Z7075 u16 16) u80 80),Z2773,Z2773⟩⟩,⟨⟨Z270,Z4200,Z270,Z270⟩,⟨(R Z1143 u88 88),Z5195,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2198,Z6378,Z2198,Z2198⟩,⟨(R (R (R Z3050 u91 91) u124 124) u127 127),(R (R Z7456 u16 16) u80 80),(R (R (R Z3050 u91 91) u124 124) u127 127),(R (R (R Z3050 u91 91) u124 124) u127 127)⟩⟩,⟨⟨(R u106 Z498 106),Z4571,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1356,Z5427,Z1356,Z1356⟩,⟨(R u45 Z2333 45),(R Z6596 u59 59),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3417,(R Z7753 u64 64),Z3417,Z3417⟩⟩,⟨⟨Z671,Z4799,Z671,Z671⟩,⟨(R u96 Z1639 96),Z5988,(R u96 Z1639 96),(R u96 Z1639 96)⟩,⟨(R u49 Z2531 49),(R (R Z6789 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3771,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z774 u80 80),(R Z4872 u102 102),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R Z1737 u42 42),Z6034,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2603 113),Z6829,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z166,Z4051,Z166,Z166⟩,⟨(R u24 Z1007 24),Z5063,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨(R u104 (R u103 Z2010 103) 104),Z6254,(R u104 (R u103 Z2010 103) 104),(R u104 (R u103 Z2010 103) 104)⟩,⟨(R u103 Z2832 103),(R (R Z7294 u16 16) u80 80),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u103 Z333 103),(R Z4278 u102 102),(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R u24 Z1202 24),Z5245,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u60 Z2248 60),Z6436,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R Z3183 u61 61),(R (R (R Z7486 u16 16) u59 59) u80 80),(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨Z551,Z4696,Z551,Z551⟩,⟨(R u96 Z1451 96),Z5547,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6676,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3829,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z907,Z4922,Z907,Z907⟩,⟨Z1820,Z6080,Z1820,Z1820⟩,⟨Z2664,(R Z6868 u64 64),Z2664,Z2664⟩⟩,⟨⟨Z187,Z4100,Z187,Z187⟩,⟨(R Z1040 u88 88),Z5097,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u104 Z2074 104),(R (R Z6310 u16 16) u80 80),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u104 Z2880 104),(R (R (R Z7409 u16 16) u59 59) u80 80),(R u104 Z2880 104),(R u104 Z2880 104)⟩⟩,⟨⟨Z380,Z4347,Z380,Z380⟩,⟨(R u29 Z1261 29),Z5322,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u106 Z2283 106),(R Z6528 u59 59),(R u106 Z2283 106),(R u106 Z2283 106)⟩,⟨Z3318,(R Z7551 u64 64),Z3318,Z3318⟩⟩,⟨⟨Z585,Z4751,Z585,Z585⟩,⟨(R u93 Z1492 93),Z5643,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2490 49),Z6731,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3564⟩⟩,⟨⟨⟨Z87,Z3880,Z87,Z87⟩,⟨(R u27 Z945 27),(R Z4957 u102 102),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u104 Z1851 104),Z6126,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2734,Z6948,Z2734,Z2734⟩⟩,⟨⟨Z244,Z4151,Z244,Z244⟩,⟨(R u24 Z1099 24),Z5153,(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨(R u106 Z2176 106),(R (R (R Z6344 u16 16) u59 59) u80 80),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u60 Z2961 60),(R (R (R Z7442 u16 16) u59 59) u80 80),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨Z470,Z4416,Z470,Z470⟩,⟨Z1335,(R Z5384 u102 102),Z1335,Z1335⟩,⟨(R u109 Z2319 109),(R Z6568 u64 64),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3353,(R Z7617 u64 64),Z3353,Z3353⟩⟩,⟨⟨(R Z613 u80 80),Z4779,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u96 (R u93 Z1528 93) 96),Z5864,(R u96 (R u93 Z1528 93) 96),(R u96 (R u93 Z1528 93) 96)⟩,⟨(R u113 Z2517 113),Z6766,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3990,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z991,Z5016,Z991,Z991⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6170,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2782,(R (R Z7079 u16 16) u80 80),Z2782,Z2782⟩⟩,⟨⟨Z284,(R Z4219 u102 102),Z284,Z284⟩,⟨(R Z1147 u88 88),Z5204,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2217,Z6390,Z2217,Z2217⟩,⟨(R u60 Z3068 60),(R (R Z7468 u16 16) u80 80),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R u106 Z504 106),Z4583,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R u27 Z1368 27),Z5439,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u109 (R u106 Z2356 106) 109),Z6636,(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,⟨Z3451,Z7776,Z3451,Z3451⟩⟩,⟨⟨(R Z695 u16 16),Z4809,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u96 (R (R Z1656 u80 80) u88 88) 96),Z5996,(R u96 (R (R Z1656 u80 80) u88 88) 96),(R u96 (R (R Z1656 u80 80) u88 88) 96)⟩,⟨(R u113 Z2551 113),Z6793,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3794,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4896,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1786 u39 39),Z6046,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2613 113),Z6842,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z174,Z4061,Z174,Z174⟩,⟨Z1018,Z5071,Z1018,Z1018⟩,⟨(R u103 Z2016 103),Z6266,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u24 Z2844 24),(R (R Z7303 u16 16) u80 80),(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨(R u103 Z341 103),Z4300,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u24 Z1208 24),Z5273,(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨(R u60 Z2259 60),(R Z6448 u64 64),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3207,Z7495,Z3207,Z3207⟩⟩,⟨⟨(R Z561 u91 91),Z4716,(R Z561 u91 91),(R Z561 u91 91)⟩,⟨(R u29 Z1469 29),(R Z5557 u102 102),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R (R Z2456 u40 40) u64 64),Z6690,(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,Z3501⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3860,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z922,(R Z4928 u102 102),Z922,Z922⟩,⟨Z1827,Z6088,Z1827,Z1827⟩,⟨(R Z2675 u124 124),Z6878,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z191,Z4108,Z191,Z191⟩,⟨(R u29 Z1050 29),(R Z5106 u102 102),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u45 Z2096 45),(R (R Z6316 u16 16) u80 80),(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R u49 Z2901 49),(R (R Z7414 u16 16) u80 80),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4352,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u93 Z1299 93),Z5330,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u45 Z2299 45),Z6544,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3323,Z7582,Z3323,Z3323⟩⟩,⟨⟨(R Z591 u16 16),Z4755,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u93 Z1496 93),(R Z5757 u102 102),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2505 49),Z6735,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3574⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3884,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z959,Z4966,Z959,Z959⟩,⟨(R u104 Z1855 104),Z6134,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨Z2750,(R Z7033 u64 64),Z2750,Z2750⟩⟩,⟨⟨Z258,Z4167,Z258,Z258⟩,⟨Z1114,(R Z5161 u102 102),Z1114,Z1114⟩,⟨(R u106 Z2182 106),Z6350,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u106 Z2989 106),(R (R Z7447 u16 16) u80 80),(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨(R Z483 u42 42),Z4449,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1344,Z5403,Z1344,Z1344⟩,⟨(R u109 Z2323 109),Z6580,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3373,(R Z7630 u59 59),Z3373,Z3373⟩⟩,⟨⟨(R Z617 u80 80),Z4785,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1532 93),Z5962,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2522,(R (R Z6779 u16 16) u80 80),Z2522,Z2522⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4011,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u24 Z995 24),(R Z5024 u102 102),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1944,Z6192,Z1944,Z1944⟩,⟨(R Z2786 u102 102),(R Z7143 u59 59),(R Z2786 u102 102),(R Z2786 u102 102)⟩⟩,⟨⟨(R Z295 u102 102),Z4233,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u24 Z1154 24),Z5212,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z2224,Z6408,Z2224,Z2224⟩,⟨(R (R u60 (R Z3075 u59 59) 60) u64 64),(R (R (R Z7473 u16 16) u64 64) u80 80),(R (R u60 (R Z3075 u59 59) 60) u64 64),(R (R u60 (R Z3075 u59 59) 60) u64 64)⟩⟩,⟨⟨(R u27 Z515 27),(R Z4602 u102 102),(R u27 Z515 27),(R u27 Z515 27)⟩,⟨(R (R (R u27 Z1385 27) u31 31) u59 59),Z5469,(R (R (R u27 Z1385 27) u31 31) u59 59),(R (R (R u27 Z1385 27) u31 31) u59 59)⟩,⟨(R u109 (R u106 Z2362 106) 109),(R Z6648 u59 59),(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩,⟨Z3456,(R Z7781 u64 64),Z3456,Z3456⟩⟩,⟨⟨(R Z720 u80 80),Z4820,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6008,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2555 113),Z6802,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3759,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z746 u16 16),Z4834,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6018,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2576 49),Z6809,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z154,Z4029,Z154,Z154⟩,⟨(R u24 Z1000 24),Z5047,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1949,Z6208,Z1949,Z1949⟩,⟨(R Z2810 u39 39),(R (R Z7197 u16 16) u80 80),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z300,Z4247,Z300,Z300⟩,⟨Z1167,(R Z5226 u102 102),Z1167,Z1167⟩,⟨Z2236,Z6422,Z2236,Z2236⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u27 Z522 27),(R Z4615 u102 102),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u27 Z1421 27),Z5494,(R u27 Z1421 27),(R u27 Z1421 27)⟩,⟨(R u45 Z2386 45),Z6662,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3464,(R Z7794 u59 59),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3813,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4908,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u103 Z1796 103),Z6062,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2626,Z6852,Z2626,Z2626⟩⟩,⟨⟨Z179,Z4072,Z179,Z179⟩,⟨Z1029,(R Z5079 u102 102),Z1029,Z1029⟩,⟨(R u104 (R u103 Z2061 103) 104),(R Z6288 u59 59),(R u104 (R u103 Z2061 103) 104),(R u104 (R u103 Z2061 103) 104)⟩,⟨Z2868,(R (R Z7398 u16 16) u80 80),Z2868,Z2868⟩⟩,⟨⟨Z347,Z4316,Z347,Z347⟩,⟨(R u24 Z1220 24),Z5298,(R u24 Z1220 24),(R u24 Z1220 24)⟩,⟨(R u106 Z2269 106),Z6508,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R Z7530 u64 64),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨Z567,Z4737,Z567,Z567⟩,⟨(R u93 Z1485 93),Z5612,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R (R Z2461 u16 16) u40 40) u64 64),(R Z6704 u59 59),(R (R (R Z2461 u16 16) u40 40) u64 64),(R (R (R Z2461 u16 16) u40 40) u64 64)⟩,Z3528⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3873,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z931,Z4938,Z931,Z931⟩,⟨Z1838,Z6106,Z1838,Z1838⟩,⟨(R Z2680 u124 124),(R (R Z6932 u16 16) u80 80),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨Z218,Z4126,Z218,Z218⟩,⟨(R u93 Z1076 93),Z5117,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u109 Z2122 109),(R (R Z6329 u16 16) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u113 Z2939 113),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4385 u102 102),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1323,Z5347,Z1323,Z1323⟩,⟨(R (R u45 Z2312 45) u61 61),Z6554,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3332,Z7593,Z3332,Z3332⟩⟩,⟨⟨Z600,Z4766,Z600,Z600⟩,⟨(R u29 Z1505 29),Z5784,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2510 113),(R Z6746 u59 59),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3593⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3954,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z983 u91 91),Z4977,(R Z983 u91 91),(R Z983 u91 91)⟩,⟨Z1860,Z6148,Z1860,Z1860⟩,⟨Z2764,(R (R Z7069 u16 16) u80 80),Z2764,Z2764⟩⟩,⟨⟨Z265,Z4183,Z265,Z265⟩,⟨Z1139,Z5188,Z1139,Z1139⟩,⟨(R u106 Z2187 106),Z6368,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R (R (R Z3047 u91 91) u124 124) u127 127),(R (R (R Z7452 u16 16) u64 64) u80 80),(R (R (R Z3047 u91 91) u124 124) u127 127),(R (R (R Z3047 u91 91) u124 124) u127 127)⟩⟩,⟨⟨(R u106 Z495 106),(R Z4556 u102 102),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1353,Z5421,Z1353,Z1353⟩,⟨Z2329,Z6590,Z2329,Z2329⟩,⟨Z3390,Z7735,Z3390,Z3390⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4794,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u96 (R u93 Z1581 93) 96),Z5978,(R u96 (R u93 Z1581 93) 96),(R u96 (R u93 Z1581 93) 96)⟩,⟨(R u49 Z2528 49),(R (R Z6786 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3671⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3763,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z771 u80 80),Z4864,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1725,(R Z6026 u64 64),Z1725,Z1725⟩,⟨(R u49 Z2588 49),Z6815,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z163,Z4036,Z163,Z163⟩,⟨Z1004,Z5058,Z1004,Z1004⟩,⟨(R u104 (R u103 Z2007 103) 104),Z6218,(R u104 (R u103 Z2007 103) 104),(R u104 (R u103 Z2007 103) 104)⟩,⟨Z2820,Z7244,Z2820,Z2820⟩⟩,⟨⟨(R Z325 u39 39),Z4260,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨(R Z1197 u88 88),(R Z5238 u102 102),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2240,Z6430,Z2240,Z2240⟩,⟨(R (R Z3180 u61 61) u64 64),(R (R (R Z7482 u16 16) u64 64) u80 80),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨Z542,Z4679,Z542,Z542⟩,⟨(R u60 Z1429 60),Z5516,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u109 Z2409 109),(R Z6670 u64 64),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3489,(R Z7849 u59 59),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3823,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z904,Z4917,Z904,Z904⟩,⟨(R u103 Z1810 103),Z6074,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u60 Z2648 60),Z6863,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z184,(R Z4087 u102 102),Z184,Z184⟩,⟨(R Z1036 u88 88),Z5088,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u104 (R u103 Z2065 103) 104),(R (R Z6300 u16 16) u80 80),(R u104 (R u103 Z2065 103) 104),(R u104 (R u103 Z2065 103) 104)⟩,⟨(R u104 Z2874 104),(R (R Z7404 u16 16) u80 80),(R u104 Z2874 104),(R u104 Z2874 104)⟩⟩,⟨⟨(R u24 Z359 24),(R Z4333 u102 102),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R (R u24 Z1227 24) u32 32),Z5313,(R (R u24 Z1227 24) u32 32),(R (R u24 Z1227 24) u32 32)⟩,⟨Z2277,Z6518,Z2277,Z2277⟩,⟨(R u96 Z3310 96),(R Z7537 u59 59),(R u96 Z3310 96),(R u96 Z3310 96)⟩⟩,⟨⟨Z574,Z4746,Z574,Z574⟩,⟨(R u93 Z1489 93),(R Z5621 u102 102),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u104 Z2475 104),Z6720,(R u104 Z2475 104),(R u104 Z2475 104)⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3877,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z936,Z4950,Z936,Z936⟩,⟨Z1848,Z6114,Z1848,Z1848⟩,⟨(R u113 Z2713 113),(R (R Z6941 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4134,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1091,Z5125,Z1091,Z1091⟩,⟨(R u106 Z2173 106),(R (R Z6336 u16 16) u80 80),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u60 Z2950 60),(R (R Z7438 u16 16) u80 80),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨Z459,Z4400,Z459,Z459⟩,⟨Z1330,Z5377,Z1330,Z1330⟩,⟨(R u109 Z2316 109),(R Z6562 u59 59),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3339,Z7600,Z3339,Z3339⟩⟩,⟨⟨Z607,Z4771,Z607,Z607⟩,⟨(R u29 Z1509 29),(R Z5812 u102 102),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2514 113),Z6759,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3980,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z988 u91 91),Z4989,(R Z988 u91 91),(R Z988 u91 91)⟩,⟨Z1864,Z6158,Z1864,Z1864⟩,⟨Z2775,(R (R Z7076 u16 16) u80 80),Z2775,Z2775⟩⟩,⟨⟨Z275,Z4203,Z275,Z275⟩,⟨(R Z1144 u88 88),Z5198,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R Z2210 u59 59),Z6382,(R Z2210 u59 59),(R Z2210 u59 59)⟩,⟨(R (R Z3051 u91 91) u127 127),(R (R Z7458 u16 16) u80 80),(R (R Z3051 u91 91) u127 127),(R (R Z3051 u91 91) u127 127)⟩⟩,⟨⟨(R u106 Z500 106),Z4572,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1357,Z5433,Z1357,Z1357⟩,⟨(R u45 Z2337 45),(R Z6600 u64 64),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3432,(R Z7758 u64 64),Z3432,Z3432⟩⟩,⟨⟨(R Z692 u16 16),Z4803,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u96 (R (R Z1653 u80 80) u88 88) 96),Z5990,(R u96 (R (R Z1653 u80 80) u88 88) 96),(R u96 (R (R Z1653 u80 80) u88 88) 96)⟩,⟨(R u49 Z2532 49),(R (R Z6790 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3703⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3773,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z776,(R Z4874 u102 102),Z776,Z776⟩,⟨(R u106 Z1758 106),Z6038,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u113 Z2604 113),Z6830,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z167,Z4052,Z167,Z167⟩,⟨(R u24 Z1008 24),(R Z5064 u102 102),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u104 (R u103 Z2011 103) 104),Z6256,(R u104 (R u103 Z2011 103) 104),(R u104 (R u103 Z2011 103) 104)⟩,⟨(R Z2835 u127 127),(R (R Z7298 u16 16) u80 80),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z334,(R Z4280 u102 102),Z334,Z334⟩,⟨(R u24 Z1204 24),(R Z5268 u102 102),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R u60 Z2250 60),Z6438,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z3195,(R (R (R (R Z7488 u16 16) u59 59) u64 64) u80 80),Z3195,Z3195⟩⟩,⟨⟨Z556,Z4703,Z556,Z556⟩,⟨Z1453,Z5549,Z1453,Z1453⟩,⟨(R u109 Z2421 109),Z6678,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3496⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3830,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z908,Z4923,Z908,Z908⟩,⟨Z1821,Z6082,Z1821,Z1821⟩,⟨Z2667,(R Z6872 u59 59),Z2667,Z2667⟩⟩,⟨⟨Z188,Z4103,Z188,Z188⟩,⟨(R Z1041 u88 88),Z5098,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u104 Z2075 104),(R (R Z6312 u16 16) u80 80),(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R u104 Z2883 104),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u104 Z2883 104),(R u104 Z2883 104)⟩⟩,⟨⟨(R u104 Z383 104),Z4349,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨(R u29 (R u27 Z1266 27) 29),Z5323,(R u29 (R u27 Z1266 27) 29),(R u29 (R u27 Z1266 27) 29)⟩,⟨(R Z2293 u124 124),Z6534,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3319,(R Z7555 u59 59),Z3319,Z3319⟩⟩,⟨⟨(R Z586 u16 16),Z4752,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u93 Z1493 93),Z5645,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2491 49),Z6732,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3566⟩⟩,⟨⟨⟨Z88,Z3881,Z88,Z88⟩,⟨Z946,Z4961,Z946,Z946⟩,⟨Z1852,Z6128,Z1852,Z1852⟩,⟨Z2742,(R Z6958 u64 64),Z2742,Z2742⟩⟩,⟨⟨Z247,Z4152,Z247,Z247⟩,⟨(R u24 Z1107 24),Z5155,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u106 Z2177 106),(R (R (R Z6345 u16 16) u64 64) u80 80),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u106 Z2978 106),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨Z471,Z4432,Z471,Z471⟩,⟨Z1336,(R Z5385 u102 102),Z1336,Z1336⟩,⟨(R u109 Z2320 109),Z6574,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3357,(R Z7621 u59 59),Z3357,Z3357⟩⟩,⟨⟨(R Z614 u80 80),Z4780,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u96 (R u93 Z1529 93) 96),Z5954,(R u96 (R u93 Z1529 93) 96),(R u96 (R u93 Z1529 93) 96)⟩,⟨(R u113 Z2518 113),Z6770,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3992,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z992,Z5017,Z992,Z992⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z6174 u16 16) u80 80),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R Z2783 u102 102),(R (R (R Z7080 u16 16) u59 59) u80 80),(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨Z285,(R Z4220 u102 102),Z285,Z285⟩,⟨Z1148,Z5206,Z1148,Z1148⟩,⟨Z2220,(R Z6394 u59 59),Z2220,Z2220⟩,⟨(R u60 Z3072 60),(R (R Z7470 u16 16) u80 80),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R u106 Z505 106),Z4584,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R (R u27 Z1381 27) u31 31),Z5441,(R (R u27 Z1381 27) u31 31),(R (R u27 Z1381 27) u31 31)⟩,⟨(R u109 Z2358 109),Z6638,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3452,Z7777,Z3452,Z3452⟩⟩,⟨⟨Z696,Z4813,Z696,Z696⟩,⟨(R u96 (R (R Z1657 u80 80) u88 88) 96),Z6002,(R u96 (R (R Z1657 u80 80) u88 88) 96),(R u96 (R (R Z1657 u80 80) u88 88) 96)⟩,⟨(R u113 Z2552 113),Z6797,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3726⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3799,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4899,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1787 u39 39),Z6048,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2614 113),(R Z6847 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z175,Z4063,Z175,Z175⟩,⟨Z1019,Z5073,Z1019,Z1019⟩,⟨(R u103 Z2019 103),Z6270,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u24 Z2847 24),(R (R (R Z7305 u16 16) u59 59) u80 80),(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨(R u103 Z342 103),Z4308,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u24 Z1211 24),Z5275,(R u24 Z1211 24),(R u24 Z1211 24)⟩,⟨Z2260,Z6494,Z2260,Z2260⟩,⟨Z3208,Z7498,Z3208,Z3208⟩⟩,⟨⟨(R Z562 u91 91),Z4733,(R Z562 u91 91),(R Z562 u91 91)⟩,⟨(R u29 Z1471 29),Z5572,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R (R Z2457 u16 16) u40 40),Z6692,(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,Z3503⟩⟩,⟨⟨⟨Z61,Z3861,Z61,Z61⟩,⟨Z923,Z4932,Z923,Z923⟩,⟨Z1828,Z6090,Z1828,Z1828⟩,⟨(R Z2676 u124 124),(R Z6879 u59 59),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨Z192,Z4115,Z192,Z192⟩,⟨(R u29 Z1051 29),Z5109,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R Z2107 u42 42),(R (R Z6322 u16 16) u80 80),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u113 Z2921 113),(R (R Z7416 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z406,Z4354,Z406,Z406⟩,⟨(R Z1304 u91 91),(R Z5331 u102 102),(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R u45 Z2301 45),Z6546,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3325,(R Z7586 u59 59),Z3325,Z3325⟩⟩,⟨⟨Z593,Z4758,Z593,Z593⟩,⟨(R u93 Z1497 93),(R Z5759 u102 102),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2506 113),Z6741,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3885,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z968,Z4969,Z968,Z968⟩,⟨(R u104 Z1856 104),Z6136,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨Z2751,(R (R Z7053 u16 16) u80 80),Z2751,Z2751⟩⟩,⟨⟨Z261,Z4171,Z261,Z261⟩,⟨Z1120,(R Z5163 u102 102),Z1120,Z1120⟩,⟨(R u106 Z2183 106),Z6358,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨Z2990,(R (R Z7448 u16 16) u80 80),Z2990,Z2990⟩⟩,⟨⟨Z486,Z4451,Z486,Z486⟩,⟨Z1345,Z5408,Z1345,Z1345⟩,⟨(R u109 Z2324 109),Z6582,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3375,Z7688,Z3375,Z3375⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4786,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1533 93),(R (R Z5970 u16 16) u80 80),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2523 49),(R (R Z6780 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4012,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u24 Z996 24),(R Z5025 u102 102),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R Z1945 u40 40),Z6194,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2787,(R Z7157 u64 64),Z2787,Z2787⟩⟩,⟨⟨(R Z296 u102 102),Z4235,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u24 Z1155 24),(R Z5213 u102 102),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z2225,Z6410,Z2225,Z2225⟩,⟨(R u60 (R Z3076 u59 59) 60),(R (R Z7474 u16 16) u80 80),(R u60 (R Z3076 u59 59) 60),(R u60 (R Z3076 u59 59) 60)⟩⟩,⟨⟨(R u27 Z518 27),(R Z4603 u102 102),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1413,Z5471,Z1413,Z1413⟩,⟨(R u109 Z2365 109),Z6654,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3458,(R Z7786 u64 64),Z3458,Z3458⟩⟩,⟨⟨(R Z721 u80 80),Z4821,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6010,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2556 113),Z6803,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3760,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R Z747 u16 16) u31 31),(R Z4859 u102 102),(R (R Z747 u16 16) u31 31),(R (R Z747 u16 16) u31 31)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6020,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2578 49),Z6811,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z158,Z4031,Z158,Z158⟩,⟨(R u24 Z1001 24),Z5049,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R Z1950 u40 40),Z6210,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u103 Z2816 103),(R (R (R Z7200 u16 16) u59 59) u80 80),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z308,Z4254,Z308,Z308⟩,⟨Z1193,Z5230,Z1193,Z1193⟩,⟨Z2237,Z6424,Z2237,Z2237⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7479 u16 16) u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u27 Z524 27),(R Z4616 u102 102),(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R u60 (R u27 Z1422 27) 60),Z5499,(R u60 (R u27 Z1422 27) 60),(R u60 (R u27 Z1422 27) 60)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z6664,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3465,(R Z7822 u64 64),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z35,Z3816,Z35,Z35⟩,⟨Z883,Z4911,Z883,Z883⟩,⟨Z1800,Z6064,Z1800,Z1800⟩,⟨Z2628,Z6853,Z2628,Z2628⟩⟩,⟨⟨Z181,Z4083,Z181,Z181⟩,⟨Z1030,Z5083,Z1030,Z1030⟩,⟨(R u104 (R u103 Z2062 103) 104),(R (R Z6294 u16 16) u80 80),(R u104 (R u103 Z2062 103) 104),(R u104 (R u103 Z2062 103) 104)⟩,⟨(R u104 Z2869 104),(R (R Z7400 u16 16) u80 80),(R u104 Z2869 104),(R u104 Z2869 104)⟩⟩,⟨⟨Z353,Z4319,Z353,Z353⟩,⟨(R (R u24 Z1222 24) u32 32),Z5303,(R (R u24 Z1222 24) u32 32),(R (R u24 Z1222 24) u32 32)⟩,⟨(R u106 Z2270 106),Z6510,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u63 (R (R (R Z3237 u31 31) u59 59) u61 61) 63),Z7532,(R u63 (R (R (R Z3237 u31 31) u59 59) u61 61) 63),(R u63 (R (R (R Z3237 u31 31) u59 59) u61 61) 63)⟩⟩,⟨⟨Z568,Z4738,Z568,Z568⟩,⟨(R u93 Z1486 93),Z5613,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u104 Z2466 104),(R (R Z6712 u59 59) u64 64),(R u104 Z2466 104),(R u104 Z2466 104)⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3874,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z932,Z4942,Z932,Z932⟩,⟨(R u104 Z1845 104),Z6108,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2681,(R (R Z6936 u16 16) u80 80),Z2681,Z2681⟩⟩,⟨⟨(R u65 Z221 65),Z4128,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1077 93),(R Z5118 u102 102),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u106 Z2165 106),(R (R Z6330 u16 16) u80 80),(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨Z2942,(R (R Z7434 u16 16) u80 80),Z2942,Z2942⟩⟩,⟨⟨(R u65 Z446 65),(R Z4386 u102 102),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1327,Z5348,Z1327,Z1327⟩,⟨(R u109 Z2313 109),Z6556,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3333,(R Z7595 u59 59),Z3333,Z3333⟩⟩,⟨⟨Z601,Z4768,Z601,Z601⟩,⟨(R u29 Z1506 29),(R Z5803 u102 102),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2511 113),Z6750,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3595⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3975,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z984 u91 91),(R Z4982 u102 102),(R Z984 u91 91),(R Z984 u91 91)⟩,⟨(R u104 Z1861 104),Z6150,(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨Z2769,(R (R Z7072 u16 16) u80 80),Z2769,Z2769⟩⟩,⟨⟨Z267,Z4184,Z267,Z267⟩,⟨Z1140,Z5193,Z1140,Z1140⟩,⟨(R u106 Z2188 106),Z6374,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R (R (R Z3048 u91 91) u124 124) u127 127),(R (R Z7454 u16 16) u80 80),(R (R (R Z3048 u91 91) u124 124) u127 127),(R (R (R Z3048 u91 91) u124 124) u127 127)⟩⟩,⟨⟨Z496,Z4567,Z496,Z496⟩,⟨Z1354,(R Z5422 u102 102),Z1354,Z1354⟩,⟨(R u45 Z2331 45),Z6592,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3395,(R Z7740 u64 64),Z3395,Z3395⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4795,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u96 (R u93 Z1582 93) 96),Z5980,(R u96 (R u93 Z1582 93) 96),(R u96 (R u93 Z1582 93) 96)⟩,⟨(R u49 Z2529 49),(R (R Z6787 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3764,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z772 u80 80),Z4866,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1735,(R Z6028 u64 64),Z1735,Z1735⟩,⟨(R u49 Z2591 49),(R Z6816 u59 59),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z164,Z4043,Z164,Z164⟩,⟨Z1005,Z5059,Z1005,Z1005⟩,⟨(R u104 (R u103 Z2008 103) 104),Z6238,(R u104 (R u103 Z2008 103) 104),(R u104 (R u103 Z2008 103) 104)⟩,⟨(R u103 Z2823 103),Z7254,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u103 Z330 103),Z4264,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R Z1198 u88 88),Z5242,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2241,Z6432,Z2241,Z2241⟩,⟨(R (R Z3181 u61 61) u64 64),(R (R (R Z7484 u16 16) u59 59) u80 80),(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨Z545,Z4687,Z545,Z545⟩,⟨(R u60 Z1433 60),(R Z5542 u102 102),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z6672 u64 64),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3491⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3824,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z905,Z4919,Z905,Z905⟩,⟨Z1815,Z6076,Z1815,Z1815⟩,⟨Z2651,Z6864,Z2651,Z2651⟩⟩,⟨⟨Z185,(R Z4088 u102 102),Z185,Z185⟩,⟨(R Z1037 u88 88),(R Z5093 u102 102),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u104 (R u103 Z2066 103) 104),(R (R Z6306 u16 16) u80 80),(R u104 (R u103 Z2066 103) 104),(R u104 (R u103 Z2066 103) 104)⟩,⟨Z2877,(R (R Z7405 u16 16) u80 80),Z2877,Z2877⟩⟩,⟨⟨(R u24 Z365 24),(R Z4334 u102 102),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1254,Z5317,Z1254,Z1254⟩,⟨(R u106 Z2279 106),Z6520,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R (R Z3311 u124 124) u127 127),(R Z7538 u64 64),(R (R Z3311 u124 124) u127 127),(R (R Z3311 u124 124) u127 127)⟩⟩,⟨⟨Z579,Z4747,Z579,Z579⟩,⟨(R u93 Z1490 93),Z5638,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u104 Z2478 104),Z6725,(R u104 Z2478 104),(R u104 Z2478 104)⟩,Z3551⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3878,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u27 Z941 27),Z4952,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u104 Z1849 104),Z6118,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u113 Z2714 113),(R (R (R Z6944 u16 16) u59 59) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4136,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1095,(R Z5148 u102 102),Z1095,Z1095⟩,⟨(R u106 Z2174 106),(R (R Z6338 u16 16) u80 80),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u60 Z2957 60),(R (R Z7440 u16 16) u80 80),(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨Z460,Z4404,Z460,Z460⟩,⟨Z1331,Z5378,Z1331,Z1331⟩,⟨(R u109 Z2317 109),(R Z6564 u59 59),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3351,(R Z7604 u64 64),Z3351,Z3351⟩⟩,⟨⟨Z611,Z4774,Z611,Z611⟩,⟨(R u29 Z1510 29),Z5853,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2515 113),Z6760,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3984,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z989,(R Z5012 u102 102),Z989,Z989⟩,⟨Z1868,(R Z6164 u59 59),Z1868,Z1868⟩,⟨Z2778,(R (R Z7077 u16 16) u80 80),Z2778,Z2778⟩⟩,⟨⟨Z276,Z4215,Z276,Z276⟩,⟨(R Z1145 u88 88),(R Z5199 u102 102),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2211,Z6384,Z2211,Z2211⟩,⟨(R u60 Z3066 60),(R (R (R Z7459 u16 16) u59 59) u80 80),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R u106 Z501 106),Z4575,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1358,(R Z5434 u102 102),Z1358,Z1358⟩,⟨(R u45 Z2338 45),Z6630,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3433,(R Z7762 u64 64),Z3433,Z3433⟩⟩,⟨⟨(R Z693 u16 16),(R Z4804 u102 102),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u96 (R Z1654 u88 88) 96),Z5992,(R u96 (R Z1654 u88 88) 96),(R u96 (R Z1654 u88 88) 96)⟩,⟨(R u113 Z2549 113),(R (R (R Z6791 u16 16) u59 59) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3774,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4889,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1761 u102 102),(R (R Z6042 u16 16) u80 80),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2605 113),Z6839,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z172,Z4055,Z172,Z172⟩,⟨Z1009,Z5068,Z1009,Z1009⟩,⟨(R u104 (R u103 Z2013 103) 104),Z6258,(R u104 (R u103 Z2013 103) 104),(R u104 (R u103 Z2013 103) 104)⟩,⟨Z2840,(R (R Z7301 u16 16) u80 80),Z2840,Z2840⟩⟩,⟨⟨(R u103 Z335 103),Z4294,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨(R u24 Z1205 24),Z5271,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2251,Z6440,Z2251,Z2251⟩,⟨Z3198,Z7490,Z3198,Z3198⟩⟩,⟨⟨(R Z559 u91 91),Z4704,(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R u96 Z1456 96),(R Z5554 u102 102),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6680,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3854,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z920,Z4924,Z920,Z920⟩,⟨Z1822,Z6084,Z1822,Z1822⟩,⟨Z2670,(R Z6873 u64 64),Z2670,Z2670⟩⟩,⟨⟨Z189,Z4104,Z189,Z189⟩,⟨Z1042,Z5100,Z1042,Z1042⟩,⟨(R u104 Z2076 104),(R (R Z6313 u16 16) u80 80),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R Z2888 u88 88),(R (R Z7412 u16 16) u80 80),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R u104 Z386 104),Z4350,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R u93 Z1286 93),Z5325,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u45 Z2297 45),Z6536,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3320,(R Z7556 u64 64),Z3320,Z3320⟩⟩,⟨⟨(R Z588 u16 16),Z4753,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u93 Z1494 93),Z5648,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2497 49),(R (R Z6733 u16 16) u80 80),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3569⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3882,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u27 Z953 27),Z4962,(R u27 Z953 27),(R u27 Z953 27)⟩,⟨Z1853,Z6130,Z1853,Z1853⟩,⟨Z2748,Z6965,Z2748,Z2748⟩⟩,⟨⟨Z249,(R Z4155 u102 102),Z249,Z249⟩,⟨(R u24 Z1108 24),(R Z5159 u102 102),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u106 Z2178 106),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨Z2979,(R (R Z7444 u16 16) u80 80),Z2979,Z2979⟩⟩,⟨⟨Z476,(R Z4436 u102 102),Z476,Z476⟩,⟨Z1337,(R Z5386 u102 102),Z1337,Z1337⟩,⟨(R u109 Z2321 109),Z6576,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3359,(R Z7622 u64 64),Z3359,Z3359⟩⟩,⟨⟨Z615,Z4782,Z615,Z615⟩,⟨(R u96 (R u93 Z1530 93) 96),Z5956,(R u96 (R u93 Z1530 93) 96),(R u96 (R u93 Z1530 93) 96)⟩,⟨(R u113 Z2519 113),Z6772,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3996,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z993,Z5019,Z993,Z993⟩,⟨Z1934,Z6178,Z1934,Z1934⟩,⟨(R Z2784 u102 102),(R (R (R Z7081 u16 16) u64 64) u80 80),(R Z2784 u102 102),(R Z2784 u102 102)⟩⟩,⟨⟨Z287,Z4231,Z287,Z287⟩,⟨(R u24 Z1149 24),Z5208,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z2221,(R Z6398 u64 64),Z2221,Z2221⟩,⟨(R (R u60 (R Z3073 u59 59) 60) u64 64),(R (R Z7471 u16 16) u80 80),(R (R u60 (R Z3073 u59 59) 60) u64 64),(R (R u60 (R Z3073 u59 59) 60) u64 64)⟩⟩,⟨⟨Z506,(R Z4599 u102 102),Z506,Z506⟩,⟨(R (R (R u27 Z1382 27) u31 31) u59 59),(R Z5464 u102 102),(R (R (R u27 Z1382 27) u31 31) u59 59),(R (R (R u27 Z1382 27) u31 31) u59 59)⟩,⟨(R u109 Z2359 109),Z6640,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3454,Z7778,Z3454,Z3454⟩⟩,⟨⟨(R Z718 u80 80),Z4816,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u96 (R (R Z1658 u80 80) u88 88) 96),Z6004,(R u96 (R (R Z1658 u80 80) u88 88) 96),(R u96 (R (R Z1658 u80 80) u88 88) 96)⟩,⟨(R u113 Z2553 113),Z6799,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3800,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4904,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1788 u39 39),Z6050,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2615 113),Z6849,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z176,Z4064,Z176,Z176⟩,⟨Z1023,Z5074,Z1023,Z1023⟩,⟨(R u103 Z2021 103),Z6272,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u24 Z2853 24),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨(R u103 Z344 103),Z4313,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u24 Z1213 24),(R Z5280 u102 102),(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨(R u60 Z2261 60),Z6496,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨Z3209,(R Z7499 u59 59),Z3209,Z3209⟩⟩,⟨⟨(R Z563 u91 91),Z4734,(R Z563 u91 91),(R Z563 u91 91)⟩,⟨(R u29 Z1477 29),Z5577,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6696 u59 59),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3864,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z926,Z4933,Z926,Z926⟩,⟨Z1832,(R Z6094 u59 59),Z1832,Z1832⟩,⟨Z2677,(R Z6881 u59 59),Z2677,Z2677⟩⟩,⟨⟨Z193,Z4116,Z193,Z193⟩,⟨(R u29 Z1056 29),Z5110,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u109 (R u106 Z2110 106) 109),(R (R Z6324 u16 16) u80 80),(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨(R u113 Z2928 113),(R (R Z7417 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u1 Z408 1),Z4356,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1307,Z5335,Z1307,Z1307⟩,⟨(R u45 Z2303 45),Z6548,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3327,Z7588,Z3327,Z3327⟩⟩,⟨⟨Z594,(R Z4759 u102 102),Z594,Z594⟩,⟨(R u93 Z1498 93),Z5777,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2507 113),Z6743,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3579⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3886,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z969,(R Z4970 u102 102),Z969,Z969⟩,⟨(R u104 Z1857 104),Z6142,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2754,Z7058,Z2754,Z2754⟩⟩,⟨⟨Z262,Z4172,Z262,Z262⟩,⟨Z1127,Z5179,Z1127,Z1127⟩,⟨(R u106 Z2184 106),Z6362,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u106 Z2991 106),(R (R Z7449 u16 16) u80 80),(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨Z488,Z4452,Z488,Z488⟩,⟨Z1347,Z5410,Z1347,Z1347⟩,⟨(R u109 Z2325 109),Z6584,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3382,(R Z7726 u64 64),Z3382,Z3382⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4789,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1534 93),(R (R Z5972 u16 16) u80 80),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2524 49),(R (R Z6782 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3645⟩⟩,⟨⟨⟨Z139,(R Z4013 u102 102),Z139,Z139⟩,⟨Z997,(R Z5027 u102 102),Z997,Z997⟩,⟨(R Z1946 u40 40),Z6196,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u63 Z2796 63),Z7159,(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨(R Z297 u102 102),Z4236,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u24 Z1158 24),Z5217,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2230,Z6412,Z2230,Z2230⟩,⟨(R (R u60 (R Z3077 u59 59) 60) u64 64),(R (R Z7475 u16 16) u80 80),(R (R u60 (R Z3077 u59 59) 60) u64 64),(R (R u60 (R Z3077 u59 59) 60) u64 64)⟩⟩,⟨⟨Z519,(R Z4604 u102 102),Z519,Z519⟩,⟨(R u27 Z1415 27),(R Z5476 u102 102),(R u27 Z1415 27),(R u27 Z1415 27)⟩,⟨Z2382,Z6656,Z2382,Z2382⟩,⟨Z3460,Z7787,Z3460,Z3460⟩⟩,⟨⟨Z722,Z4824,Z722,Z722⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6012,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2557 113),(R Z6804 u59 59),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3761,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z748 u16 16) u31 31),Z4862,(R (R Z748 u16 16) u31 31),(R (R Z748 u16 16) u31 31)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6022 u59 59),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2579 49),Z6812,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z159,Z4032,Z159,Z159⟩,⟨(R u24 Z1002 24),Z5052,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u104 (R u103 Z2004 103) 104),Z6212,(R u104 (R u103 Z2004 103) 104),(R u104 (R u103 Z2004 103) 104)⟩,⟨Z2817,(R (R (R Z7201 u16 16) u64 64) u80 80),Z2817,Z2817⟩⟩,⟨⟨Z321,Z4256,Z321,Z321⟩,⟨(R Z1195 u88 88),Z5231,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2238,Z6426,Z2238,Z2238⟩,⟨Z3158,(R (R Z7480 u16 16) u80 80),Z3158,Z3158⟩⟩,⟨⟨Z525,Z4675,Z525,Z525⟩,⟨(R u60 (R u27 Z1423 27) 60),Z5501,(R u60 (R u27 Z1423 27) 60),(R u60 (R u27 Z1423 27) 60)⟩,⟨(R u45 Z2395 45),(R Z6666 u59 59),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3467,(R Z7826 u64 64),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3818,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z894,(R Z4912 u102 102),Z894,Z894⟩,⟨(R u103 Z1808 103),Z6066,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u60 Z2645 60),(R Z6854 u59 59),(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨Z182,Z4084,Z182,Z182⟩,⟨Z1031,Z5084,Z1031,Z1031⟩,⟨(R u104 (R u103 Z2063 103) 104),(R (R Z6296 u16 16) u80 80),(R u104 (R u103 Z2063 103) 104),(R u104 (R u103 Z2063 103) 104)⟩,⟨Z2871,(R (R Z7401 u16 16) u80 80),Z2871,Z2871⟩⟩,⟨⟨Z354,Z4320,Z354,Z354⟩,⟨(R (R u24 Z1223 24) u32 32),Z5305,(R (R u24 Z1223 24) u32 32),(R (R u24 Z1223 24) u32 32)⟩,⟨(R u106 Z2272 106),Z6512,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R u96 Z3305 96),Z7535,(R u96 Z3305 96),(R u96 Z3305 96)⟩⟩,⟨⟨Z569,Z4741,Z569,Z569⟩,⟨(R u93 Z1487 93),Z5615,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u104 Z2469 104),(R (R Z6716 u16 16) u80 80),(R u104 Z2469 104),(R u104 Z2469 104)⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3875,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z933,(R Z4943 u102 102),Z933,Z933⟩,⟨Z1846,(R (R Z6110 u16 16) u80 80),Z1846,Z1846⟩,⟨(R u49 Z2682 49),(R (R Z6937 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z226 65),Z4130,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1082 93),Z5122,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u106 Z2166 106),(R (R Z6332 u16 16) u80 80),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z2946,(R (R Z7435 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨(R u65 Z447 65),(R Z4387 u102 102),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1328,(R Z5373 u102 102),Z1328,Z1328⟩,⟨(R u109 Z2314 109),Z6558,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3335,(R Z7596 u64 64),Z3335,Z3335⟩⟩,⟨⟨Z605,Z4769,Z605,Z605⟩,⟨(R u29 Z1507 29),(R Z5807 u102 102),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2512 113),Z6751,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3596⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3976,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z985,Z4986,Z985,Z985⟩,⟨(R u104 Z1862 104),Z6154,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨Z2771,(R (R Z7073 u16 16) u80 80),Z2771,Z2771⟩⟩,⟨⟨Z268,Z4195,Z268,Z268⟩,⟨(R Z1142 u88 88),Z5194,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2189,Z6376,Z2189,Z2189⟩,⟨(R (R Z3049 u91 91) u124 124),(R (R Z7455 u16 16) u80 80),(R (R Z3049 u91 91) u124 124),(R (R Z3049 u91 91) u124 124)⟩⟩,⟨⟨Z497,Z4568,Z497,Z497⟩,⟨Z1355,Z5426,Z1355,Z1355⟩,⟨(R u45 Z2332 45),(R Z6594 u59 59),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3412,Z7748,Z3412,Z3412⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4797,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1593 93),Z5986,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2530 49),(R (R Z6788 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3765,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z773 u80 80),(R Z4871 u102 102),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R Z1736 u42 42),Z6030,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2602 113),(R Z6817 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z165,Z4044,Z165,Z165⟩,⟨(R u24 Z1006 24),Z5060,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R u104 (R u103 Z2009 103) 104),Z6242,(R u104 (R u103 Z2009 103) 104),(R u104 (R u103 Z2009 103) 104)⟩,⟨(R u103 Z2829 103),(R Z7291 u64 64),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z332,Z4276,Z332,Z332⟩,⟨(R Z1199 u88 88),Z5243,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2242,Z6434,Z2242,Z2242⟩,⟨(R (R Z3182 u61 61) u64 64),(R (R (R Z7485 u16 16) u64 64) u80 80),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨Z547,Z4694,Z547,Z547⟩,⟨(R u96 Z1450 96),Z5546,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u109 Z2412 109),Z6674,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3493⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3825,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z906,Z4921,Z906,Z906⟩,⟨Z1818,Z6078,Z1818,Z1818⟩,⟨Z2661,Z6865,Z2661,Z2661⟩⟩,⟨⟨Z186,Z4099,Z186,Z186⟩,⟨(R Z1038 u88 88),Z5096,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u104 Z2073 104),(R (R Z6309 u16 16) u80 80),(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R u104 Z2878 104),(R (R Z7406 u16 16) u80 80),(R u104 Z2878 104),(R u104 Z2878 104)⟩⟩,⟨⟨(R (R Z375 u16 16) u40 40),(R Z4336 u102 102),(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨(R u29 (R u27 Z1255 27) 29),(R Z5318 u102 102),(R u29 (R u27 Z1255 27) 29),(R u29 (R u27 Z1255 27) 29)⟩,⟨(R u106 Z2281 106),Z6524,(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨Z3317,Z7546,Z3317,Z3317⟩⟩,⟨⟨Z580,Z4749,Z580,Z580⟩,⟨(R u93 Z1491 93),Z5639,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R Z2484 u80 80),Z6726,(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3879,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u27 Z944 27),Z4953,(R u27 Z944 27),(R u27 Z944 27)⟩,⟨(R u104 Z1850 104),Z6120,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨Z2731,(R (R (R Z6945 u16 16) u64 64) u80 80),Z2731,Z2731⟩⟩,⟨⟨(R u65 Z239 65),Z4140,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u24 Z1096 24),Z5152,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R u106 Z2175 106),(R (R (R Z6342 u16 16) u59 59) u80 80),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u60 Z2959 60),(R (R Z7441 u16 16) u80 80),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z465,Z4408,Z465,Z465⟩,⟨Z1333,Z5380,Z1333,Z1333⟩,⟨(R u109 Z2318 109),(R Z6566 u64 64),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3352,Z7614,Z3352,Z3352⟩⟩,⟨⟨(R Z612 u80 80),(R Z4775 u102 102),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u96 (R u93 Z1527 93) 96),Z5855,(R u96 (R u93 Z1527 93) 96),(R u96 (R u93 Z1527 93) 96)⟩,⟨(R u113 Z2516 113),(R (R Z6764 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3988,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u24 Z990 24),Z5015,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1871,(R Z6166 u64 64),Z1871,Z1871⟩,⟨(R Z2781 u102 102),(R (R Z7078 u16 16) u80 80),(R Z2781 u102 102),(R Z2781 u102 102)⟩⟩,⟨⟨Z281,Z4216,Z281,Z281⟩,⟨Z1146,Z5203,Z1146,Z1146⟩,⟨(R Z2215 u59 59),Z6386,(R Z2215 u59 59),(R Z2215 u59 59)⟩,⟨(R u60 Z3067 60),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R u106 Z503 106),Z4576,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1359,Z5438,Z1359,Z1359⟩,⟨(R u45 Z2339 45),Z6632,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3434,(R Z7765 u64 64),Z3434,Z3434⟩⟩,⟨⟨(R Z694 u16 16),Z4808,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u96 (R Z1655 u80 80) 96),Z5994,(R u96 (R Z1655 u80 80) 96),(R u96 (R Z1655 u80 80) 96)⟩,⟨(R u113 Z2550 113),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3793,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4894,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1765,Z6045,Z1765,Z1765⟩,⟨(R u113 Z2612 113),Z6841,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z173,Z4056,Z173,Z173⟩,⟨Z1017,Z5069,Z1017,Z1017⟩,⟨(R u103 Z2015 103),Z6260,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2841,(R (R Z7302 u16 16) u80 80),Z2841,Z2841⟩⟩,⟨⟨(R u103 Z336 103),Z4296,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R u24 Z1207 24),Z5272,(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨(R u60 Z2252 60),(R Z6444 u59 59),(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨Z3206,Z7492,Z3206,Z3206⟩⟩,⟨⟨Z560,Z4715,Z560,Z560⟩,⟨(R (R Z1463 u91 91) u124 124),(R Z5555 u102 102),(R (R Z1463 u91 91) u124 124),(R (R Z1463 u91 91) u124 124)⟩,⟨Z2435,(R Z6688 u64 64),Z2435,Z2435⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3859,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z921,Z4927,Z921,Z921⟩,⟨Z1826,Z6086,Z1826,Z1826⟩,⟨Z2673,Z6875,Z2673,Z2673⟩⟩,⟨⟨Z190,Z4107,Z190,Z190⟩,⟨(R u29 Z1044 29),Z5105,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u104 (R Z2082 u102 102) 104),(R (R Z6314 u16 16) u80 80),(R u104 (R Z2082 u102 102) 104),(R u104 (R Z2082 u102 102) 104)⟩,⟨Z2893,(R (R Z7413 u16 16) u80 80),Z2893,Z2893⟩⟩,⟨⟨(R u104 Z392 104),Z4351,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R u93 Z1287 93),Z5327,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u45 Z2298 45),Z6542,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3321,(R Z7564 u59 59),Z3321,Z3321⟩⟩,⟨⟨(R Z590 u16 16),Z4754,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u93 Z1495 93),(R Z5756 u102 102),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2498 49),Z6734,(R u49 Z2498 49),(R u49 Z2498 49)⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3883,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u27 Z954 27),Z4964,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1854,Z6132,Z1854,Z1854⟩,⟨Z2749,Z6987,Z2749,Z2749⟩⟩,⟨⟨Z256,(R Z4156 u102 102),Z256,Z256⟩,⟨(R u24 Z1111 24),(R Z5160 u102 102),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u106 Z2180 106),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u106 Z2982 106),(R (R Z7446 u16 16) u80 80),(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨Z480,Z4447,Z480,Z480⟩,⟨Z1343,(R Z5388 u102 102),Z1343,Z1343⟩,⟨(R u109 Z2322 109),Z6578,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3366,Z7623,Z3366,Z3366⟩⟩,⟨⟨(R Z616 u80 80),Z4784,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1531 93),Z5958,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2521 113),Z6775,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4000,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u24 Z994 24),(R Z5023 u102 102),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1943,Z6184,Z1943,Z1943⟩,⟨(R Z2785 u102 102),(R Z7136 u64 64),(R Z2785 u102 102),(R Z2785 u102 102)⟩⟩,⟨⟨Z290,Z4232,Z290,Z290⟩,⟨(R u24 Z1151 24),Z5209,(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨Z2223,Z6406,Z2223,Z2223⟩,⟨(R (R u60 (R Z3074 u59 59) 60) u64 64),(R (R (R Z7472 u16 16) u59 59) u80 80),(R (R u60 (R Z3074 u59 59) 60) u64 64),(R (R u60 (R Z3074 u59 59) 60) u64 64)⟩⟩,⟨⟨Z512,(R Z4600 u102 102),Z512,Z512⟩,⟨(R (R (R u27 Z1383 27) u31 31) u59 59),Z5468,(R (R (R u27 Z1383 27) u31 31) u59 59),(R (R (R u27 Z1383 27) u31 31) u59 59)⟩,⟨(R u109 (R u106 Z2361 106) 109),Z6644,(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,⟨Z3455,(R Z7780 u59 59),Z3455,Z3455⟩⟩,⟨⟨(R Z719 u80 80),(R Z4817 u102 102),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1659,Z6006,Z1659,Z1659⟩,⟨(R u113 Z2554 113),Z6801,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3810,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4906,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1789,Z6052,Z1789,Z1789⟩,⟨(R u113 Z2616 113),Z6850,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z177,Z4065,Z177,Z177⟩,⟨Z1024,Z5075,Z1024,Z1024⟩,⟨(R u103 Z2022 103),Z6280,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R (R Z2861 u40 40) u64 64),Z7323,(R (R Z2861 u40 40) u64 64),(R (R Z2861 u40 40) u64 64)⟩⟩,⟨⟨(R u103 Z345 103),Z4314,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u24 Z1214 24),(R Z5281 u102 102),(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨(R u60 Z2262 60),Z6498,(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨(R (R u63 (R (R (R Z3233 u31 31) u59 59) u61 61) 63) u64 64),(R Z7500 u64 64),(R (R u63 (R (R (R Z3233 u31 31) u59 59) u61 61) 63) u64 64),(R (R u63 (R (R (R Z3233 u31 31) u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z564 u91 91),Z4735,(R Z564 u91 91),(R Z564 u91 91)⟩,⟨(R (R (R u29 Z1483 29) u31 31) u61 61),Z5579,(R (R (R u29 Z1483 29) u31 31) u61 61),(R (R (R u29 Z1483 29) u31 31) u61 61)⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),(R Z6698 u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3866,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z927,Z4935,Z927,Z927⟩,⟨Z1833,(R Z6098 u64 64),Z1833,Z1833⟩,⟨(R Z2678 u124 124),(R (R Z6886 u16 16) u80 80),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z194,Z4123,Z194,Z194⟩,⟨(R u29 Z1057 29),Z5111,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u109 (R u106 Z2116 106) 109),(R (R Z6326 u16 16) u80 80),(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨(R u113 Z2933 113),(R (R Z7419 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u1 Z415 1),Z4364,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1321,Z5336,Z1321,Z1321⟩,⟨(R u45 Z2305 45),Z6550,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3328,Z7590,Z3328,Z3328⟩⟩,⟨⟨Z595,Z4763,Z595,Z595⟩,⟨(R u93 Z1499 93),Z5779,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2508 113),Z6744,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3934,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z972,Z4974,Z972,Z972⟩,⟨Z1858,Z6144,Z1858,Z1858⟩,⟨Z2757,Z7059,Z2757,Z2757⟩⟩,⟨⟨Z263,Z4175,Z263,Z263⟩,⟨Z1128,Z5183,Z1128,Z1128⟩,⟨(R u106 Z2185 106),Z6364,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R Z2994 u124 124),(R (R Z7450 u16 16) u80 80),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u106 Z489 106),Z4453,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1348,Z5413,Z1348,Z1348⟩,⟨(R u109 Z2326 109),Z6586,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3384,(R Z7730 u59 59),Z3384,Z3384⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R Z4790 u102 102),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1535 93),Z5974,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2525 49),(R (R Z6783 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3649⟩⟩,⟨⟨⟨Z141,(R Z4016 u102 102),Z141,Z141⟩,⟨Z998,Z5042,Z998,Z998⟩,⟨(R Z1947 u40 40),Z6198,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u63 Z2802 63),(R (R Z7192 u16 16) u80 80),(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨(R Z298 u102 102),Z4237,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1160,Z5218,Z1160,Z1160⟩,⟨Z2231,Z6414,Z2231,Z2231⟩,⟨(R (R u60 Z3078 60) u64 64),(R (R Z7476 u16 16) u80 80),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R u27 Z520 27),(R Z4607 u102 102),(R u27 Z520 27),(R u27 Z520 27)⟩,⟨(R u27 Z1416 27),(R Z5477 u102 102),(R u27 Z1416 27),(R u27 Z1416 27)⟩,⟨(R u45 Z2383 45),Z6658,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3462,(R Z7790 u64 64),Z3462,Z3462⟩⟩,⟨⟨Z724,Z4828,Z724,Z724⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6014,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2558 113),(R Z6805 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3756⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32307 ok32307)
