import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1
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
private def s35497 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391803) (lf 57349) (lf 57349)) (node (lf 8191210140077751713934) (lf 117657945423896) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12685058205) (lf 1130538755527983112) (lf 12685058205) (lf 12685058205)) (node (lf 942147) (lf 81373390077966) (lf 942147) (lf 942147))) (node (node (lf 9740205152082650513412) (lf 3228023) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 57728186064937) (lf 105563719991326) (lf 57728186064937) (lf 57728186064937)) (node (lf 57729796874311) (lf 936833944711200790) (lf 57729796874311) (lf 57729796874311)) (node (lf 15638241449) (lf 108862657576996) (lf 15638241449) (lf 15638241449))) (node (node (lf 14026907785) (lf 1144001175226966046) (lf 14026907785) (lf 14026907785)) (node (lf 16040583311) (lf 7896071249239915102252) (lf 16040583311) (lf 16040583311)) (node (lf 15101206729) (lf 1130538757541249062) (lf 15101206729) (lf 15101206729)) (node (lf 16577880247) (lf 1044925280483213348) (lf 16577880247) (lf 16577880247))) (node (node (lf 100615582834835) (lf 13422362691) (lf 100615582834835) (lf 100615582834835)) (node (lf 93696104730989123407855638) (lf 7822320312737077985344) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1827019) (lf 7674521149379438624776) (lf 1827019) (lf 1827019)) (lf 3514795))) (node (node (node (lf 1204359) (lf 3490125) (lf 1204359) (lf 1204359)) (node (lf 99517413531813) (lf 7822176177757792567324) (lf 99517413531813) (lf 99517413531813)) (node (lf 17114325175) (lf 891797947766325260) (lf 17114325175) (lf 17114325175)) (node (lf 7852597349) (lf 792711603501269006) (lf 7852597349) (lf 7852597349))) (node (node (lf 110512261243017) (lf 3408255) (lf 110512261243017) (lf 110512261243017)) (node (lf 1044928033423917192) (lf 7822194198753371848744) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 15638012041) (lf 458779) (lf 15638012041) (lf 15638012041)) (node (lf 130307900154029) (lf 140748629475366) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 12013723795) (lf 900814494413422636) (lf 12013723795) (lf 12013723795)) (node (lf 11879686313) (lf 139649520484396) (lf 11879686313) (lf 11879686313)) (node (lf 14295916693) (lf 1153018272033013808) (lf 14295916693) (lf 14295916693)) (node (lf 140753999134952) (lf 1153012772662345766) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 7895918115861830975622) (lf 14362632278) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 31339772813337) (lf 117661166649416) (lf 31339772813337) (lf 31339772813337)) (node (lf 6241820701) (lf 8560027915313891016712) (lf 6241820701) (lf 6241820701)) (lf 3211543))) (node (node (node (lf 1122437) (lf 3440987) (lf 1122437) (lf 1122437)) (node (lf 10846928731713944436742) (lf 100066027552796) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 1153027620231151792) (lf 747682759824424974) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 7449944167) (lf 135249863294996) (lf 7449944167) (lf 7449944167))) (node (node (lf 10537246859) (lf 918823944382414872) (lf 10537246859) (lf 10537246859)) (node (lf 59926672416811) (lf 8264961092519480180776) (lf 59926672416811) (lf 59926672416811)) (node (lf 12249124504285802504204) (lf 17181925504) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 16577896691) (lf 17180917816) (lf 16577896691) (lf 16577896691))) (node (node (lf 86321931657363) (lf 900818886352986164) (lf 86321931657363) (lf 86321931657363)) (node (lf 31339638579221) (lf 8265042163909842763828) (lf 31339638579221) (lf 31339638579221)) (node (lf 103367511432038389123694614) (lf 1071965573368102982) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2089087) (lf 8781541988576371720240) (lf 2089087) (lf 2089087))) (node (node (lf 84122707067016) (lf 7895909108658213191704) (lf 84122707067016) (lf 84122707067016)) (node (lf 11584834534455200006170) (lf 9371954913417183887446) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 8523604055) (lf 1152996279987929096) (lf 8523604055) (lf 8523604055)) (lf 3195173))) (node (node (node (lf 4764917767) (lf 3178857) (lf 4764917767) (lf 4764917767)) (node (lf 31338833174565) (lf 8264898036627138740254) (lf 31338833174565) (lf 31338833174565)) (node (lf 125358017413252) (lf 1130500273425743892) (lf 125358017413252) (lf 125358017413252)) (node (lf 16040911015) (lf 738672806019235862) (lf 16040911015) (lf 16040911015))) (node (node (lf 2080497675) (lf 10940022812) (lf 2080497675) (lf 2080497675)) (node (lf 8707709976289488486564) (lf 9371954888128416448552) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5033746447) (lf 1153011674963247140) (lf 5033746447) (lf 5033746447)) (node (lf 16443416757) (lf 140753058660456) (lf 16443416757) (lf 16443416757))) (node (node (lf 7822122132367603810436) (lf 963870381587324982) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 134702322458773) (lf 8265006136212335362102) (lf 134702322458773) (lf 134702322458773)) (node (lf 6510256153) (lf 1130534364192292972) (lf 6510256153) (lf 6510256153)) (node (lf 17249067233) (lf 8781695123058330501190) (lf 17249067233) (lf 17249067233))) (node (node (lf 103914386137229) (lf 7822230218754297856024) (lf 103914386137229) (lf 103914386137229)) (node (lf 9224227824150015983770) (lf 1130494775062216712) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 12987084341976450695248) (lf 9395699724) (lf 12987084341976450695248) (lf 12987084341976450695248)) (lf 3211569)))) (node (node (node (node (lf 548871) (lf 3408193) (lf 548871) (lf 548871)) (node (lf 417827) (lf 6641539521041959993372) (lf 417827) (lf 417827)) (node (lf 4362592311) (lf 698136016963354636) (lf 4362592311) (lf 4362592311)) (node (lf 1925349) (lf 91268994875406) (lf 1925349) (lf 1925349))) (node (node (lf 10268778631) (lf 3449251) (lf 10268778631) (lf 10268778631)) (node (lf 92919941079177) (lf 7822338308443889827870) (lf 92919941079177) (lf 92919941079177)) (node (lf 7047094345) (lf 1071941933532561430) (lf 7047094345) (lf 7047094345)) (node (lf 7449976939) (lf 130852890460196) (lf 7449976939) (lf 7449976939))) (node (node (lf 114358739894408) (lf 810740296400142376) (lf 114358739894408) (lf 114358739894408)) (node (lf 1071961176731369614) (lf 7822320301741961707564) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 102158438002440724053245970) (lf 138000520904752) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577781975) (lf 8707755005684329529380) (lf 16577781975) (lf 16577781975))) (node (node (lf 118208171548823) (lf 963882476215304259) (lf 118208171548823) (lf 118208171548823)) (node (lf 100617327796375) (lf 7896125303430559924288) (lf 100617327796375) (lf 100617327796375)) (node (lf 2056403) (lf 91268592222216) (lf 2056403) (lf 2056403)) (lf 3227913))) (node (node (node (lf 1335443) (lf 3293521) (lf 1335443) (lf 1335443)) (node (lf 125905424130181) (lf 9371702679952213475356) (lf 125905424130181) (lf 125905424130181)) (node (lf 1581121) (lf 1130531059214909452) (lf 1581121) (lf 1581121)) (node (lf 7852564517) (lf 7674737325460087685134) (lf 7852564517) (lf 7852564517))) (node (node (lf 2885804043) (lf 3539327) (lf 2885804043) (lf 2885804043)) (node (lf 3020251147) (lf 9371720700947792756776) (lf 3020251147) (lf 3020251147)) (node (lf 630859) (lf 13288824902) (lf 630859) (lf 630859)) (node (lf 1067481769849749676) (lf 127555160834096) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 15944596496403) (lf 954857689941966892) (lf 15944596496403) (lf 15944596496403)) (node (lf 3691421747) (lf 7822239241346715402292) (lf 3691421747) (lf 3691421747)) (node (lf 1098999269653364884) (lf 127553751547960) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 17181884648) (lf 9445669805729839185958) (lf 17181884648) (lf 17181884648))) (node (node (lf 7896026205551422750854) (lf 15033172003) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 35737953542185) (lf 7896161338824648720460) (lf 35737953542185) (lf 35737953542185)) (node (lf 15101305045) (lf 6494001586253917896712) (lf 15101305045) (lf 15101305045)) (lf 3391773))) (node (node (node (lf 11074183301) (lf 3318163) (lf 11074183301) (lf 11074183301)) (node (lf 10847144912192639614982) (lf 9371810766343270563868) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 614467) (lf 891797947900542990) (lf 614467) (lf 614467)) (node (lf 7986864231) (lf 9445624759837960749076) (lf 7986864231) (lf 7986864231))) (node (node (lf 112710479093899) (lf 963853888912908312) (lf 112710479093899) (lf 112710479093899)) (node (lf 59926672416805) (lf 8265006128515753967656) (lf 59926672416805) (lf 59926672416805)) (node (lf 13758980237) (lf 1130500274499485732) (lf 13758980237) (lf 13758980237)) (node (lf 9224480056519836713138) (lf 130855172161606) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 117108525670547) (lf 963869282075697204) (lf 117108525670547) (lf 117108525670547)) (node (lf 64325255864357) (lf 7896125296833490157620) (lf 64325255864357) (lf 64325255864357)) (node (lf 1108007568553951430) (lf 1153059506604736582) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 141304358953199) (lf 9445795912016963928112) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 10268868744) (lf 6641584554839210524696) (lf 10268868744) (lf 10268868744)) (node (lf 1548443) (lf 1130480481410842632) (lf 1548443) (lf 1548443)) (node (lf 8523603999) (lf 9445624753240890982408) (lf 8523603999) (lf 8523603999)) (lf 3326245))) (node (node (node (lf 11208302727) (lf 3309929) (lf 11208302727) (lf 11208302727)) (node (lf 26940786663433) (lf 7084360459103108497438) (lf 26940786663433) (lf 26940786663433)) (node (lf 5839069255) (lf 1130531059751780372) (lf 5839069255) (lf 5839069255)) (node (lf 9076870068535266164902) (lf 7305703369191469744150) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1171595) (lf 810734798842003486) (lf 1171595) (lf 1171595)) (node (lf 8707709976289488437388) (lf 7527082324569524437036) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12322848423588385046542) (lf 91269867438118) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 69826975260727) (lf 140753327095916) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 7822230220957885309060) (lf 1144014369366499382) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1098977826827436180) (lf 7822338321638029361206) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1549291054145634328) (lf 1130538762775740532) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 141304291655872) (lf 9445831958406169002064) (lf 141304291655872) (lf 141304291655872))) (node (node (lf 990895282651873420) (lf 7527091320773662916632) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 4362575901) (lf 137997836550152) (lf 4362575901) (lf 4362575901)) (node (lf 123709958095056) (lf 135249326424076) (lf 123709958095056) (lf 123709958095056)) (lf 3391797)))) (node (node (node (node (lf 286739) (lf 3162439) (lf 286739) (lf 286739)) (node (lf 1466531) (lf 7822131141761518780444) (lf 1466531) (lf 1466531)) (node (lf 8523341879) (lf 10403020812) (lf 8523341879) (lf 8523341879)) (node (lf 1990887) (lf 114358739402766) (lf 1990887) (lf 1990887))) (node (node (lf 110511187370119) (lf 3391869) (lf 110511187370119) (lf 110511187370119)) (node (lf 128104447402121) (lf 8265105202209998159902) (lf 128104447402121) (lf 128104447402121)) (node (lf 14027399367) (lf 1153006726825377814) (lf 14027399367) (lf 14027399367)) (node (lf 9224444023324234301610) (lf 96768163708966) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 114361021595784) (lf 963862685005930536) (lf 114361021595784) (lf 114361021595784)) (node (lf 35737416605737) (lf 7896125292435443646508) (lf 35737416605737) (lf 35737416605737)) (node (lf 16309215443) (lf 1130517867491098672) (lf 16309215443) (lf 16309215443)) (node (lf 140204310421687) (lf 8781713118765142343716) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 100615985488019) (lf 1144026466477916236) (lf 100615985488019) (lf 100615985488019)) (node (lf 855784546461073558) (lf 116561118134336) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 9224371956932425629850) (lf 114358336749576) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3195149))) (node (node (node (lf 1409359877) (lf 3424597) (lf 1409359877) (lf 1409359877)) (node (lf 6641602578041397330052) (lf 7084360458003596869660) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 96718788228421268288241712) (lf 1130534357749841932) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 15638241445) (lf 90169885884436) (lf 15638241445) (lf 15638241445))) (node (node (lf 7453250302387237781643) (lf 810737553325326360) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11611234443) (lf 7896017203845363302440) (lf 11611234443) (lf 11611234443)) (node (lf 128656552321162) (lf 15570526312) (lf 128656552321162) (lf 128656552321162)) (node (lf 1957999) (lf 140749300564016) (lf 1957999) (lf 1957999))) (node (node (lf 46731190542357) (lf 11543273516) (lf 46731190542357) (lf 46731190542357)) (node (lf 92487031301390908245950482) (lf 7527136372163099492404) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 5839151127) (lf 138004682096696) (lf 5839151127) (lf 5839151127)) (node (lf 2056427) (lf 9445831935316424818726) (lf 2056427) (lf 2056427))) (node (node (lf 31337759301641) (lf 17046986878) (lf 31337759301641) (lf 31337759301641)) (node (lf 11511025036863824265240) (lf 9371909871923351961676) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 14832803997) (lf 9445480638052814864392) (lf 14832803997) (lf 14832803997)) (lf 3522845))) (node (node (node (lf 1006706695) (lf 3514795) (lf 1006706695) (lf 1006706695)) (node (lf 100616656707719) (lf 116558702215196) (lf 100616656707719) (lf 100616656707719)) (node (lf 13758963845) (lf 1071941932995690510) (lf 13758963845) (lf 13758963845)) (node (lf 7986798631) (lf 96767089967126) (lf 7986798631) (lf 7986798631))) (node (node (lf 11611119757) (lf 10201096216) (lf 11611119757) (lf 11611119757)) (node (lf 90673421238059478307651596) (lf 109962437656616) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 15906611405) (lf 1130512369127571492) (lf 15906611405) (lf 15906611405)) (node (lf 7852564533) (lf 127557308317776) (lf 7852564533) (lf 7852564533))) (node (node (lf 117108525703317) (lf 12080144436) (lf 117108525703317) (lf 117108525703317)) (node (lf 93091568025198314593337380) (lf 9371900851529957670964) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1108007568553853078) (lf 1130538760359821392) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 9445881521099733975230) (lf 1062977062656868408) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1302683) (lf 8264898033328603856920) (lf 1302683) (lf 1302683)) (node (lf 1564827) (lf 1130484879457419272) (lf 1564827) (lf 1564827)) (node (lf 17114587351) (lf 9445777875628221857800) (lf 17114587351) (lf 17114587351)) (lf 3260711))) (node (node (node (lf 13355835527) (lf 3285391) (lf 13355835527) (lf 13355835527)) (node (lf 57727112241161) (lf 9371756724247253647390) (lf 57727112241161) (lf 57727112241161)) (node (lf 118210990497927) (lf 16845553686) (lf 118210990497927) (lf 118210990497927)) (node (lf 13282128667113555558440) (lf 936831191234314262) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 10671480967) (lf 954852741804097566) (lf 10671480967) (lf 10671480967)) (node (lf 11879637135) (lf 7084369473998944649260) (lf 11879637135) (lf 11879637135)) (node (lf 5436448841) (lf 936839992360697894) (lf 5436448841) (lf 5436448841)) (node (lf 65427854778423) (lf 140753863966836) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 30238650343447) (lf 963875879145463872) (lf 30238650343447) (lf 30238650343447)) (node (lf 31339772796951) (lf 7896161326730020814902) (lf 31339772796951) (lf 31339772796951)) (node (lf 761931) (lf 81372987424776) (lf 761931) (lf 761931)) (lf 3219847)) (node (node (lf 10551960965571011592206) (lf 9371765728147973521432) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 499765) (lf 1130517864806744072) (lf 499765) (lf 499765)) (node (lf 140752589652176) (lf 9445480640251838119948) (lf 140752589652176) (lf 140752589652176)) (lf 3408183)))) (node (node (node (node (lf 1138821) (lf 3342663) (lf 1138821) (lf 1138821)) (node (lf 88255274414894044227608610) (lf 6346436651858344083484) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 12953575583) (lf 792718755963994124) (lf 12953575583) (lf 12953575583)) (node (lf 1990819) (lf 135249460641806) (lf 1990819) (lf 1990819))) (node (node (lf 110511187370117) (lf 3506557) (lf 110511187370117) (lf 110511187370117)) (node (lf 128104984289417) (lf 9371954882630858309662) (lf 128104984289417) (lf 128104984289417)) (node (lf 114912455614601) (lf 11141341222) (lf 114912455614601) (lf 114912455614601)) (node (lf 7315693645) (lf 127554489745446) (lf 7315693645) (lf 7315693645))) (node (node (lf 5570224147) (lf 810742501865848876) (lf 5570224147) (lf 5570224147)) (node (lf 1450157) (lf 116559775957036) (lf 1450157) (lf 1450157)) (node (lf 6241820693) (lf 1130533260654116912) (lf 6241820693) (lf 6241820693)) (node (lf 17249001717) (lf 8560081975002093977638) (lf 17249001717) (lf 17249001717))) (node (node (lf 118208171532423) (lf 14228414548) (lf 118208171532423) (lf 118208171532423)) (node (lf 1107989974220062870) (lf 139650862661696) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 794717) (lf 135249057988616) (lf 794717) (lf 794717)) (lf 3244303))) (node (node (node (lf 2483200005) (lf 3277145) (lf 2483200005) (lf 2483200005)) (node (lf 8412526040113556504708) (lf 9371756723147742019612) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 11806492703664571351088) (lf 1153006726154289164) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 2007269) (lf 114359142055956) (lf 2007269) (lf 2007269))) (node (node (lf 42333143932933) (lf 864774695634100248) (lf 42333143932933) (lf 42333143932933)) (node (lf 15771984011) (lf 7084369471799921393704) (lf 15771984011) (lf 15771984011)) (node (lf 12249052440094493458444) (lf 16846323828) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 17114718439) (lf 15838576696) (lf 17114718439) (lf 17114718439))) (node (node (lf 46732801187861) (lf 864790095440904244) (lf 46732801187861) (lf 46732801187861)) (node (lf 12282388627) (lf 105565196386356) (lf 12282388627) (lf 12282388627)) (node (lf 65426781003847) (lf 1130517868967493702) (lf 65426781003847) (lf 65426781003847)) (node (lf 1711438234930479164) (lf 1107982273275691056) (lf 1711438234930479164) (lf 1711438234930479164))) (node (node (lf 1677893641) (lf 6715317487938654404632) (lf 1677893641) (lf 1677893641)) (node (lf 516147) (lf 9371909876321398472788) (lf 516147) (lf 516147)) (node (lf 794719) (lf 891787497708126216) (lf 794719) (lf 794719)) (lf 3473695))) (node (node (node (lf 1543626759) (lf 3228003) (lf 1543626759) (lf 1543626759)) (node (lf 15503515783) (lf 139648446742556) (lf 15503515783) (lf 15503515783)) (node (lf 14295867525) (lf 16845537300) (lf 14295867525) (lf 14295867525)) (node (lf 15638257863) (lf 129752439291926) (lf 15638257863) (lf 15638257863))) (node (node (lf 112710479093893) (lf 774708756574732316) (lf 112710479093893) (lf 112710479093893)) (node (lf 103915460010125) (lf 8265105207707556298792) (lf 103915460010125) (lf 103915460010125)) (node (lf 7449747531) (lf 1071946881670430756) (lf 7449747531) (lf 7449747531)) (node (lf 16443662517) (lf 129757942218856) (lf 16443662517) (lf 16443662517))) (node (node (lf 99516339626117) (lf 900819985864613942) (lf 99516339626117) (lf 99516339626117)) (node (lf 134702322573477) (lf 9371954894725486215220) (lf 134702322573477) (lf 134702322573477)) (node (lf 6510272585) (lf 1071984265065775208) (lf 6510272585) (lf 6510272585)) (node (lf 8658083937) (lf 8707800060372300988486) (lf 8658083937) (lf 8658083937))) (node (node (lf 10478020865789331144716) (lf 7895981166252251250712) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 2056371) (lf 16845438984) (lf 2056371) (lf 2056371)) (node (lf 1843297) (lf 81373255860236) (lf 1843297) (lf 1843297)) (lf 3244331))) (node (node (node (lf 7305658333200028598407) (lf 3228021) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 31338833158153) (lf 8264961087021922041886) (lf 31338833158153) (lf 31338833158153)) (node (lf 1035945575462789254) (lf 1130494776001740822) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 15638257865) (lf 9445669796933746163734) (lf 15638257865) (lf 15638257865))) (node (node (lf 11879440521) (lf 1008893184392323102) (lf 11879440521) (lf 11879440521)) (node (lf 16040419495) (lf 7896026213243641315372) (lf 16040419495) (lf 16040419495)) (node (lf 1513262256791060552) (lf 1071947981182058534) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 13798700558169410289718) (lf 8707610890496253411364) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 47830836371475) (lf 1144019866924638272) (lf 47830836371475) (lf 47830836371475)) (node (lf 65424633258007) (lf 9371909859828724056118) (lf 65424633258007) (lf 65424633258007)) (node (lf 1810635) (lf 82472499068936) (lf 1810635) (lf 1810635)) (lf 3326211)) (node (node (lf 855771350710796430) (lf 7896125281440327368728) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12953559221) (lf 1071941932593037320) (lf 12953559221) (lf 12953559221)) (node (lf 942183) (lf 8707754992490189996044) (lf 942183) (lf 942183)) (lf 3211577))))) (node (node (node (node (node (lf 548869) (lf 3506491) (lf 548869) (lf 548869)) (node (lf 303139) (lf 123155503644696) (lf 303139) (lf 303139)) (node (lf 12684992669) (lf 1152996279987691528) (lf 12684992669) (lf 12684992669)) (node (lf 548899) (lf 82472901722126) (lf 548899) (lf 548899))) (node (node (lf 79791760605869319544422404) (lf 3252619) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 57727649128457) (lf 7822320294045380313118) (lf 57727649128457) (lf 57727649128457)) (node (lf 7047028807) (lf 1044920335768289302) (lf 7047028807) (lf 7047028807)) (node (lf 128108474212521) (lf 114360215797796) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 14027202701) (lf 774711505823563816) (lf 14027202701) (lf 14027202701)) (node (lf 855780697633505422) (lf 105564659515436) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 123159329734856) (lf 1153012774474874918) (lf 123159329734856) (lf 123159329734856)) (node (lf 17114783975) (lf 1062939679261130788) (lf 17114783975) (lf 17114783975))) (node (node (lf 118207768879251) (lf 1144024264971190339) (lf 118207768879251) (lf 118207768879251)) (node (lf 93696104703966975552176150) (lf 7896107289032050409536) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 2056415) (lf 8707538817509052563464) (lf 2056415) (lf 2056415)) (lf 3547567))) (node (node (node (lf 1335431) (lf 3359055) (lf 1335431) (lf 1335431)) (node (lf 95119098552453) (lf 7895963154052764991516) (lf 95119098552453) (lf 95119098552453)) (node (lf 1564831) (lf 1130512367516958732) (lf 1564831) (lf 1564831)) (node (lf 7047258149) (lf 8560081961807954444302) (lf 7047258149) (lf 7047258149))) (node (node (lf 7379454317793297612932) (lf 3441023) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1044931881915957384) (lf 7895981175048344272936) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 128107132035209) (lf 1269816) (lf 128107132035209) (lf 128107132035209)) (node (lf 130307497500845) (lf 11811618864) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 14161207443) (lf 900814488306475052) (lf 14161207443) (lf 14161207443)) (node (lf 12953460909) (lf 7084369478396991160372) (lf 12953460909) (lf 12953460909)) (node (lf 16443482325) (lf 108862053597240) (lf 16443482325) (lf 16443482325)) (node (lf 140753999134952) (lf 8560181054193896308774) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 7896026205551489900690) (lf 14362001475) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 35737953558569) (lf 123158724870216) (lf 35737953558569) (lf 35737953558569)) (node (lf 761933) (lf 8707601867903835865096) (lf 761933) (lf 761933)) (lf 3277079))) (node (node (node (lf 10000375941) (lf 3473755) (lf 10000375941) (lf 10000375941)) (node (lf 10847144912192706764834) (lf 7822284264148849655836) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 140750441922736) (lf 792718756098211854) (lf 140750441922736) (lf 140750441922736)) (node (lf 7986815079) (lf 140747421515796) (lf 7986815079) (lf 7986815079))) (node (node (lf 11610988683) (lf 918817891968114712) (lf 11610988683) (lf 11610988683)) (node (lf 59926403964965) (lf 100066832859176) (lf 59926403964965) (lf 59926403964965)) (node (lf 14027432139) (lf 747687708499165220) (lf 14027432139) (lf 14027432139)) (node (lf 16443662547) (lf 114362497499206) (lf 16443662547) (lf 16443662547))) (node (node (lf 99516071190675) (lf 918833290969448500) (lf 99516071190675) (lf 99516071190675)) (node (lf 64324987412517) (lf 109963242962996) (lf 64324987412517) (lf 64324987412517)) (node (lf 135804653068487) (lf 1130534361642156102) (lf 135804653068487) (lf 135804653068487)) (node (lf 14093889002893308969054) (lf 9076689893756261417008) (lf 14093889002893308969054) (lf 14093889002893308969054))) (node (node (lf 10268885140) (lf 85772107743256) (lf 10268885140) (lf 10268885140)) (node (lf 1564861) (lf 139652339056726) (lf 1564861) (lf 1564861)) (node (lf 6376054815) (lf 7674737322161552801800) (lf 6376054815) (lf 6376054815)) (lf 3227941))) (node (node (node (lf 4765048839) (lf 3211625) (lf 4765048839) (lf 4765048839)) (node (lf 22542605918217) (lf 92369580261406) (lf 22542605918217) (lf 22542605918217)) (node (lf 125358554284164) (lf 137998641856532) (lf 125358554284164) (lf 125358554284164)) (node (lf 16577781959) (lf 8707601875600417259542) (lf 16577781959) (lf 16577781959))) (node (node (lf 2080497671) (lf 10469531676) (lf 2080497671) (lf 2080497671)) (node (lf 8707655931444491223180) (lf 139649252048936) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 7449698319) (lf 1153059504323035172) (lf 7449698319) (lf 7449698319)) (node (lf 134705544077493) (lf 130857722298476) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 7822230220957885309074) (lf 12215148598) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 846776247694688404) (lf 105565330604086) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 5704851481) (lf 1130537662727225452) (lf 5704851481) (lf 5704851481)) (node (lf 17249067201) (lf 8781713137456840015942) (lf 17249067201) (lf 17249067201))) (node (node (lf 846763051944411276) (lf 7896017195049270280216) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1548349) (lf 792718755695558664) (lf 1548349) (lf 1548349)) (node (lf 141302345490641) (lf 108861046964236) (lf 141302345490641) (lf 141302345490641)) (lf 3244337)))) (node (node (node (node (lf 155659) (lf 3506497) (lf 155659) (lf 155659)) (node (lf 1351843) (lf 6715326497336932417564) (lf 1351843) (lf 1351843)) (node (lf 4362592287) (lf 698139315498287116) (lf 4362592287) (lf 4362592287)) (node (lf 1990885) (lf 96766553096206) (lf 1990885) (lf 1990885))) (node (node (lf 11342520455) (lf 3187075) (lf 11342520455) (lf 11342520455)) (node (lf 128104447402149) (lf 112160789856286) (lf 128104447402149) (lf 128104447402149)) (node (lf 5436416009) (lf 1130534358420930582) (lf 5436416009) (lf 5436416009)) (node (lf 16040960235) (lf 134151425392676) (lf 16040960235) (lf 16040960235))) (node (node (lf 936845489046913160) (lf 819747494782369827) (lf 936845489046913160) (lf 936845489046913160)) (node (lf 1071961176731336846) (lf 7896107278036934131756) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 14430150867) (lf 891809493645049904) (lf 14430150867) (lf 14430150867)) (node (lf 16577781943) (lf 9445624768634053771300) (lf 16577781943) (lf 16577781943))) (node (node (lf 100615582834823) (lf 13690830883) (lf 100615582834823) (lf 100615582834823)) (node (lf 135801968418983) (lf 112163071557696) (lf 135801968418983) (lf 135801968418983)) (node (lf 1728667) (lf 96766150443016) (lf 1728667) (lf 1728667)) (lf 3260681))) (node (node (node (lf 729663413244969092) (lf 3293523) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 99517413499013) (lf 7527046286976412385308) (lf 99517413499013) (lf 99517413499013)) (node (lf 35738222010417) (lf 1062934733606715404) (lf 35738222010417) (lf 35738222010417)) (node (lf 15906709733) (lf 8560181040999756775438) (lf 15906709733) (lf 15906709733))) (node (node (lf 9597722763) (lf 734172511369134104) (lf 9597722763) (lf 9597722763)) (node (lf 7181017131) (lf 6715425583125804515368) (lf 7181017131) (lf 7181017131)) (node (lf 15772262603) (lf 16845946950) (lf 15772262603) (lf 15772262603)) (node (lf 130307833036972) (lf 129754184122416) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 29139004465171) (lf 963864884029186092) (lf 29139004465171) (lf 29139004465171)) (node (lf 7717953587) (lf 8264961099116549947444) (lf 7717953587) (lf 7717953587)) (node (lf 1761367) (lf 138004279394360) (lf 1761367) (lf 1761367)) (node (lf 17181868264) (lf 8707908129171172032550) (lf 17181868264) (lf 17181868264))) (node (node (lf 1253401) (lf 15033720928) (lf 1253401) (lf 1253401)) (node (lf 35737953542169) (lf 116561923440716) (lf 35737953542169) (lf 35737953542169)) (node (lf 15101305037) (lf 747672308692598792) (lf 15101305037) (lf 15101305037)) (lf 3440925))) (node (node (node (lf 1220741) (lf 3375457) (lf 1220741) (lf 1220741)) (node (lf 12282306727) (lf 109961632350236) (lf 12282306727) (lf 12282306727)) (node (lf 680003) (lf 1130512367651176462) (lf 680003) (lf 680003)) (node (lf 7449927751) (lf 9445669795834234535956) (lf 7449927751) (lf 7449927751))) (node (node (lf 10537246853) (lf 1008895936929988632) (lf 10537246853) (lf 10537246853)) (node (lf 59926672416781) (lf 105564391079976) (lf 59926672416781) (lf 59926672416781)) (node (lf 14832771277) (lf 90170355810340) (lf 14832771277) (lf 14832771277)) (node (lf 2007157) (lf 134153707094086) (lf 2007157) (lf 2007157))) (node (node (lf 117110136283283) (lf 1008905283517022260) (lf 117110136283283) (lf 117110136283283)) (node (lf 64325255864341) (lf 112162266251316) (lf 64325255864341) (lf 64325255864341)) (node (lf 999917328870719638) (lf 1130533262801600592) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 140204310388959) (lf 1153030364848504888) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 237595) (lf 7084306412609045069848) (lf 237595) (lf 237595)) (node (lf 2056381) (lf 698136016694919176) (lf 2056381) (lf 2056381)) (node (lf 15101321431) (lf 8560226073697495678984) (lf 15101321431) (lf 15101321431)) (lf 3162407))) (node (node (node (lf 13355786375) (lf 3342697) (lf 13355786375) (lf 13355786375)) (node (lf 57727649128487) (lf 7527082316872943042590) (lf 57727649128487) (lf 57727649128487)) (node (lf 6912925767) (lf 1130534358286712852) (lf 6912925767) (lf 6912925767)) (node (lf 1908841) (lf 7674638250666331865110) (lf 1908841) (lf 1908841))) (node (node (lf 10671480967) (lf 864777994370547742) (lf 10671480967) (lf 10671480967)) (node (lf 11879669927) (lf 7822230229749414133804) (lf 11879669927) (lf 11879669927)) (node (lf 12322920488879407054862) (lf 137999849816102) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 65428660084791) (lf 135255903092846) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 1237015) (lf 900825483422752832) (lf 1237015) (lf 1237015)) (node (lf 9002857884217955877012) (lf 7896125297933001785398) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1549285556453179416) (lf 1153055655428358260) (lf 1549285556453179416) (lf 1549285556453179416)) (node (lf 3162371) (lf 9003083094431732973676) (lf 3162371) (lf 3162371))) (node (node (lf 8117414155484147122316) (lf 7822239225953552613400) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 532541) (lf 891797947497889800) (lf 532541) (lf 532541)) (node (lf 140752589668572) (lf 140746884644876) (lf 140752589668572) (lf 140752589668572)) (lf 3424565)))) (node (node (node (node (lf 548883) (lf 3211591) (lf 548883) (lf 548883)) (node (lf 1351717) (lf 7895918118056491204636) (lf 1351717) (lf 1351717)) (node (lf 8523341855) (lf 738675560435449868) (lf 8523341855) (lf 8523341855)) (node (lf 1892515) (lf 127552879132686) (lf 1892515) (lf 1892515))) (node (node (lf 10268778629) (lf 3416479) (lf 10268778629) (lf 10268778629)) (node (lf 97318121808009) (lf 117658348077086) (lf 97318121808009) (lf 97318121808009)) (node (lf 15638012103) (lf 1153059503383511062) (lf 15638012103) (lf 15638012103)) (node (lf 1941613) (lf 11140530214) (lf 1941613) (lf 1941613))) (node (node (lf 1204243) (lf 11275624488) (lf 1204243) (lf 1204243)) (node (lf 167129056116776) (lf 112161729380396) (lf 167129056116776) (lf 167129056116776)) (node (lf 14430134419) (lf 1044931880975925296) (lf 14430134419) (lf 14430134419)) (node (lf 140204310323415) (lf 792724797640802342) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 118208171532435) (lf 1144026463994478659) (lf 118208171532435) (lf 118208171532435)) (node (lf 1107989974220161190) (lf 9371900858127027437632) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1810525) (lf 127552476479496) (lf 1810525) (lf 1810525)) (lf 3244301))) (node (node (node (lf 2483101701) (lf 3424599) (lf 2483101701) (lf 2483101701)) (node (lf 8412526040113757855906) (lf 7822230220953321111580) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 11806492703664705601592) (lf 1130537656284774412) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16443613413) (lf 96766955749396) (lf 16443613413) (lf 16443613413))) (node (node (lf 1155085) (lf 819738698689306648) (lf 1155085) (lf 1155085)) (node (lf 15772000427) (lf 8264952085320225423400) (lf 15772000427) (lf 15772000427)) (node (lf 1679437) (lf 16846225512) (lf 1679437) (lf 1679437)) (node (lf 8523735147) (lf 13288128568) (lf 8523735147) (lf 8523735147))) (node (node (lf 29138736029701) (lf 1144008874291871788) (lf 29138736029701) (lf 29138736029701)) (node (lf 12282405043) (lf 7822284277342989189172) (lf 12282405043) (lf 12282405043)) (node (lf 7986667591) (lf 138005084799032) (lf 7986667591) (lf 7986667591)) (node (lf 8658002029) (lf 891809487940681776) (lf 8658002029) (lf 8658002029))) (node (node (lf 1677910025) (lf 17046683715) (lf 1677910025) (lf 1677910025)) (node (lf 11511056563710483300376) (lf 123158993305676) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 14832738461) (lf 792708304966385672) (lf 14832738461) (lf 14832738461)) (lf 3359007))) (node (node (node (lf 1543577607) (lf 3539297) (lf 1543577607) (lf 1543577607)) (node (lf 127005875314855) (lf 9371900838335818137628) (lf 127005875314855) (lf 127005875314855)) (node (lf 15369674953) (lf 1130534357884059662) (lf 15369674953) (lf 15369674953)) (node (lf 6912794663) (lf 10066788374) (lf 6912794663) (lf 6912794663))) (node (node (lf 13758603405) (lf 1144003925751349272) (lf 13758603405) (lf 13758603405)) (node (lf 130303739125925) (lf 9371846801737359360040) (lf 130303739125925) (lf 130303739125925)) (node (lf 14832738445) (lf 1044925283906158628) (lf 14832738445) (lf 14832738445)) (node (lf 7852433461) (lf 130855843250256) (lf 7852433461) (lf 7852433461))) (node (node (lf 99516071190661) (lf 1144013269854871604) (lf 99516071190661) (lf 99516071190661)) (node (lf 93091568025198314593337364) (lf 117659824472116) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6510272597) (lf 1153035864219058256) (lf 6510272597) (lf 6510272597)) (node (lf 9445881521099197104318) (lf 1071986461069115448) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1269907) (lf 92369177608216) (lf 1269907) (lf 1269907)) (node (lf 2056383) (lf 698140414741495816) (lf 2056383) (lf 2056383)) (node (lf 14967038111) (lf 8781713103371979554824) (lf 14967038111) (lf 14967038111)) (lf 3309863))) (node (node (node (lf 11208417415) (lf 3482023) (lf 11208417415) (lf 11208417415)) (node (lf 31339370061861) (lf 7084369466302363254814) (lf 31339370061861) (lf 31339370061861)) (node (lf 126458200129735) (lf 738675561106538518) (lf 126458200129735) (lf 126458200129735)) (node (lf 13282128667113555558440) (lf 1062931982679736342) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 9597722761) (lf 954849988058832926) (lf 9597722761) (lf 9597722761)) (node (lf 16040468647) (lf 7379517379178834346028) (lf 16040468647) (lf 16040468647)) (node (lf 6510223437) (lf 1044926383417786406) (lf 6510223437) (lf 6510223437)) (node (lf 13798732086116386390102) (lf 140753998184566) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 47830836387863) (lf 1008911880586788928) (lf 47830836387863) (lf 47830836387863)) (node (lf 31339772698647) (lf 116560447045686) (lf 31339772698647) (lf 31339772698647)) (node (lf 12765570287955020955674) (lf 6051198663690790535176) (lf 12765570287955020955674) (lf 12765570287955020955674)) (lf 3260675)) (node (node (lf 10551960982613777399830) (lf 7822284261949826400280) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4094009373) (lf 1044920334828765192) (lf 4094009373) (lf 4094009373)) (node (lf 843877) (lf 7305703363693911605260) (lf 843877) (lf 843877)) (lf 3424567)))) (node (node (node (node (lf 1204357) (lf 3375437) (lf 1204357) (lf 1204357)) (node (lf 88255274378863047984037892) (lf 6641584557038233780252) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 17114341567) (lf 1130500272888872972) (lf 17114341567) (lf 17114341567)) (node (lf 1089999768121016482) (lf 140747018862606) (lf 1089999768121016482) (lf 1089999768121016482))) (node (node (lf 11342651529) (lf 3539325) (lf 11342651529) (lf 11342651529)) (node (lf 792726454291169416) (lf 139648580960286) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 128106595147913) (lf 16845684774) (lf 128106595147913) (lf 128106595147913)) (node (lf 7315693613) (lf 129753513033766) (lf 7315693613) (lf 7315693613))) (node (node (lf 10134659219) (lf 819749701120606252) (lf 10134659219) (lf 10134659219)) (node (lf 12953460905) (lf 9371900847131911159852) (lf 12953460905) (lf 12953460905)) (node (lf 7852433429) (lf 1071953478740197424) (lf 7852433429) (lf 7852433429)) (node (lf 16577896681) (lf 9445525690541763067942) (lf 16577896681) (lf 16577896681))) (node (node (lf 118209782210711) (lf 14227767363) (lf 118209782210711) (lf 118209782210711)) (node (lf 9076653868811560468630) (lf 112163608428616) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510321693) (lf 140746616209416) (lf 6510321693) (lf 6510321693)) (lf 3178773))) (node (node (node (lf 9463472261) (lf 3293529) (lf 9463472261) (lf 9463472261)) (node (lf 1368103) (lf 7084369465202851627036) (lf 1368103) (lf 1368103)) (node (lf 106115624304816) (lf 1153059502712422412) (lf 106115624304816) (lf 106115624304816)) (node (lf 16443547813) (lf 127553281785876) (lf 16443547813) (lf 16443547813))) (node (node (lf 42334217805837) (lf 864780748853870616) (lf 42334217805837) (lf 42334217805837)) (node (lf 1417261) (lf 7379517376979811090472) (lf 1417261) (lf 1417261)) (node (lf 12249124497688531386380) (lf 16510050422) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 139654017663206) (lf 15972810808) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 83417800140907063963435012) (lf 864790088998453300) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 16308953267) (lf 9371810779537410097204) (lf 16308953267) (lf 16308953267)) (node (lf 47834326425623) (lf 1044943975603830854) (lf 47834326425623) (lf 47834326425623)) (node (lf 1711438234930348092) (lf 1153018270220484656) (lf 1711438234930348092) (lf 1711438234930348092))) (node (node (lf 3825410069) (lf 7084252369413516525592) (lf 3825410069) (lf 3825410069)) (node (lf 516139) (lf 123159530176596) (lf 516139) (lf 516139)) (node (lf 8523620447) (lf 936823494652919816) (lf 8523620447) (lf 8523620447)) (lf 3490079))) (node (node (node (lf 2617368583) (lf 3260771) (lf 2617368583) (lf 2617368583)) (node (lf 8486322021408760414342) (lf 6346436652957855711262) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 15369609349) (lf 738675560972320788) (lf 15369609349) (lf 15369609349)) (node (lf 15638257831) (lf 130851950936086) (lf 15638257831) (lf 15638257831))) (node (node (lf 112711552966797) (lf 819744752848519196) (lf 112711552966797) (lf 112711552966797)) (node (lf 130304812884133) (lf 117659019165736) (lf 130304812884133) (lf 130304812884133)) (node (lf 7449747527) (lf 1130534359360454692) (lf 7449747527) (lf 7449747527)) (node (lf 134706483601589) (lf 130857453863016) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 117108525670533) (lf 918834384642531382) (lf 117108525670533) (lf 117108525670533)) (node (lf 134702322573461) (lf 139650057355316) (lf 134702322573461) (lf 134702322573461)) (node (lf 6510272537) (lf 1130534363923857512) (lf 6510272537) (lf 6510272537)) (node (lf 8658083905) (lf 8781587036667273412678) (lf 8658083905) (lf 8658083905))) (node (node (lf 10478164998020038606868) (lf 94568200896536) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1400987) (lf 738675560167014408) (lf 1400987) (lf 1400987)) (node (lf 6510338129) (lf 9445408582657800060940) (lf 6510338129) (lf 6510338129)) (lf 3391789))) (node (node (node (lf 1122313) (lf 3277173) (lf 1122313) (lf 1122313)) (node (lf 57728185999397) (lf 100066161770526) (lf 57728185999397) (lf 57728185999397)) (node (lf 126458200121478) (lf 792718756635082774) (lf 126458200121478) (lf 126458200121478)) (node (lf 15638257833) (lf 91270471270436) (lf 15638257833) (lf 15638257833))) (node (node (lf 14026924169) (lf 10940039198) (lf 14026924169) (lf 14026924169)) (node (lf 12819161231) (lf 100067101294636) (lf 12819161231) (lf 12819161231)) (node (lf 123709085556937) (lf 1130534359494672422) (lf 123709085556937) (lf 123709085556937)) (node (lf 13798732086115580952630) (lf 9445480653445977653284) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 47832447049751) (lf 918844280247222339) (lf 47832447049751) (lf 47832447049751)) (node (lf 65424633159703) (lf 123157516910646) (lf 65424633159703) (lf 65424633159703)) (node (lf 2056413) (lf 6051207670890045292552) (lf 2056413) (lf 2056413)) (lf 3350935)) (node (node (lf 999886538786652302) (lf 112160387203096) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12953559213) (lf 1130534357481406472) (lf 12953559213) (lf 12953559213)) (node (lf 843843) (lf 9445624755439914237964) (lf 843843) (lf 843843)) (lf 3277113))))) (node (node (node (node (node (lf 90119) (lf 3350935) (lf 90119) (lf 90119)) (node (lf 319523) (lf 139648178307096) (lf 319523) (lf 319523)) (node (lf 864795044384964764) (lf 1153006725885853704) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 106994141370981130044981282) (lf 6493929531958414721038) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 9740205152083657170950) (lf 3277175) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 57728185999369) (lf 8265042151815214858270) (lf 57728185999369) (lf 57728185999369)) (node (lf 4899528713) (lf 1130531059885998102) (lf 4899528713) (lf 4899528713)) (node (lf 15638012073) (lf 127554355527716) (lf 15638012073) (lf 15638012073))) (node (node (lf 14027202697) (lf 810740295393411107) (lf 14027202697) (lf 14027202697)) (node (lf 1071961176731369638) (lf 9371810775139363586092) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 1728595) (lf 1153059504457252902) (lf 1728595) (lf 1728595)) (node (lf 17114783959) (lf 1153011673150717988) (lf 17114783959) (lf 17114783959))) (node (node (lf 87421443301511) (lf 954875282128011340) (lf 87421443301511) (lf 87421443301511)) (node (lf 93696104730989123407757334) (lf 109964048269376) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1826971) (lf 9445408580458776805384) (lf 1826971) (lf 1826971)) (lf 3178761))) (node (node (node (lf 1204363) (lf 3408207) (lf 1204363) (lf 1204363)) (node (lf 125905692598437) (lf 8264898035527627112476) (lf 125905692598437) (lf 125905692598437)) (node (lf 2089151) (lf 936833944040112140) (lf 2089151) (lf 2089151)) (node (lf 7852630117) (lf 9076590795872761413646) (lf 7852630117) (lf 7852630117))) (node (node (lf 1138699) (lf 3473791) (lf 1138699) (lf 1138699)) (node (lf 1044931881915941000) (lf 8264916056523206393896) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 1044949476249747592) (lf 2056248) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 130307833233612) (lf 108863462883376) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 7748434236364146507923) (lf 918828892922937388) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953460905) (lf 7379517383576880857140) (lf 12953460905) (lf 12953460905)) (node (lf 14832803989) (lf 138001997414456) (lf 14832803989) (lf 14832803989)) (node (lf 17181884660) (lf 9445624769733565399078) (lf 17181884660) (lf 17181884660))) (node (node (lf 7896026202252887867526) (lf 1144031964036055126) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 35737953558553) (lf 9371954905720602493000) (lf 35737953558553) (lf 35737953558553)) (node (lf 6241755165) (lf 9002749773083725561864) (lf 6241755165) (lf 6241755165)) (lf 3326231))) (node (node (node (lf 11074117765) (lf 3490139) (lf 11074117765) (lf 11074117765)) (node (lf 10847144904496058220550) (lf 7896071240443822080028) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 140750441906352) (lf 85221681070094) (lf 140750441906352) (lf 140750441906352)) (node (lf 7047274567) (lf 792714902036152340) (lf 7047274567) (lf 7047274567))) (node (node (lf 13758472331) (lf 954852741401444376) (lf 13758472331) (lf 13758472331)) (node (lf 59926403964941) (lf 7527136365566029725736) (lf 59926403964941) (lf 59926403964941)) (node (lf 114912724082829) (lf 1130494776941264932) (lf 114912724082829) (lf 114912724082829)) (node (lf 16443662515) (lf 127556637229126) (lf 16443662515) (lf 16443662515))) (node (node (lf 117108257235091) (lf 954862082686738484) (lf 117108257235091) (lf 117108257235091)) (node (lf 64324987412501) (lf 9371846808334429126708) (lf 64324987412501) (lf 64324987412501)) (node (lf 122609976533143) (lf 1130537660177088582) (lf 122609976533143) (lf 122609976533143)) (node (lf 14093889002893308837950) (lf 9445624775231123537968) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 84122707067016) (lf 7822131139562495524888) (lf 84122707067016) (lf 84122707067016)) (node (lf 1548467) (lf 139653010145376) (lf 1548467) (lf 1548467)) (node (lf 1040479) (lf 8560181037701221892104) (lf 1040479) (lf 1040479)) (lf 3260709))) (node (node (node (lf 9597689991) (lf 3228009) (lf 9597689991) (lf 9597689991)) (node (lf 57727112241189) (lf 94568603549726) (lf 57727112241189) (lf 57727112241189)) (node (lf 125358554316932) (lf 1130512368053829652) (lf 125358554316932) (lf 125358554316932)) (node (lf 16577781927) (lf 6494001593950499291158) (lf 16577781927) (lf 16577781927))) (node (node (lf 1215988393071165446) (lf 774708756708950046) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 8707709976289488486540) (lf 7084360466799689891884) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 7449665551) (lf 792724804284579878) (lf 7449665551) (lf 7449665551)) (node (lf 1103514964915290292) (lf 134156257230956) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 7822230218758660702340) (lf 12214362166) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1098981675319574692) (lf 7896107283534492270646) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 6510157849) (lf 1130537662861443182) (lf 6510157849) (lf 6510157849)) (node (lf 141304358772929) (lf 9445831952908610863174) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 990878240020267148) (lf 98966247473176) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4362575925) (lf 1130500272620437512) (lf 4362575925) (lf 4362575925)) (node (lf 141302345474257) (lf 129751768203276) (lf 141302345474257) (lf 141302345474257)) (lf 3309873)))) (node (node (node (node (lf 286731) (lf 3522881) (lf 286731) (lf 286731)) (node (lf 1368227) (lf 7084261378811794538524) (lf 1368227) (lf 1368227)) (node (lf 8523358271) (lf 1130484879725854732) (lf 8523358271) (lf 8523358271)) (node (lf 1876131) (lf 9529917454) (lf 1876131) (lf 1876131))) (node (node (lf 13490004103) (lf 3219847) (lf 13490004103) (lf 13490004103)) (node (lf 97318121824393) (lf 9371864810638310735902) (lf 97318121824393) (lf 97318121824393)) (node (lf 57729796874249) (lf 1130537656955863062) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906726091) (lf 135250937036836) (lf 15906726091) (lf 15906726091))) (node (node (lf 114361021612172) (lf 819747502097350696) (lf 114361021612172) (lf 114361021612172)) (node (lf 1071961176328683662) (lf 109962706092076) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 16309199059) (lf 1130512369932877872) (lf 16309199059) (lf 16309199059)) (node (lf 16577650871) (lf 8707908128071660404772) (lf 16577650871) (lf 16577650871))) (node (node (lf 118207768879239) (lf 13691543628) (lf 118207768879239) (lf 118207768879239)) (node (lf 105015642742935) (lf 9371864829330008408128) (lf 105015642742935) (lf 105015642742935)) (node (lf 2056395) (lf 9127264264) (lf 2056395) (lf 2056395)) (lf 3293449))) (node (node (node (lf 1089541) (lf 3342675) (lf 1089541) (lf 1089541)) (node (lf 125906229502117) (lf 7895981168451274506268) (lf 125906229502117) (lf 125906229502117)) (node (lf 70922862534705) (lf 1130533258238197772) (lf 70922862534705) (lf 70922862534705)) (node (lf 16443580645) (lf 8560226076996030562318) (lf 16443580645) (lf 16443580645))) (node (node (lf 13624254603) (lf 711652308504789016) (lf 13624254603) (lf 13624254603)) (node (lf 10994736873683535806474) (lf 7379508369780556333096) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 13758980235) (lf 13959913552) (lf 13758980235) (lf 13758980235)) (node (lf 1067481769849749676) (lf 134152230699056) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 15944596496389) (lf 1008900885470511148) (lf 15944596496389) (lf 15944596496389)) (node (lf 3691405331) (lf 100067638165556) (lf 3691405331) (lf 3691405331)) (node (lf 5839151175) (lf 138004547862584) (lf 5839151175) (lf 5839151175)) (node (lf 2089211) (lf 9445777892120896274470) (lf 2089211) (lf 2089211))) (node (node (lf 31337759301653) (lf 15033172035) (lf 31337759301653) (lf 31337759301653)) (node (lf 31339638497305) (lf 9371900864724097204300) (lf 31339638497305) (lf 31339638497305)) (node (lf 15101304989) (lf 8560036922513145774088) (lf 15101304989) (lf 15101304989)) (lf 3473693))) (node (node (node (lf 1351813) (lf 3408225) (lf 1351813) (lf 1351813)) (node (lf 11342766215) (lf 112160655638556) (lf 11342766215) (lf 11342766215)) (node (lf 14295867593) (lf 936833944174329870) (lf 14295867593) (lf 14295867593)) (node (lf 7449927719) (lf 9445831925420820168724) (lf 7449927719) (lf 7449927719))) (node (node (lf 11610988677) (lf 10200834072) (lf 11610988677) (lf 11610988677)) (node (lf 59926403915789) (lf 9371810772940340330536) (lf 59926403915789) (lf 59926403915789)) (node (lf 15906513101) (lf 137999715598372) (lf 15906513101) (lf 15906513101)) (node (lf 7852679253) (lf 135253218738246) (lf 7852679253) (lf 7852679253))) (node (node (lf 86321931657349) (lf 12080021539) (lf 86321931657349) (lf 86321931657349)) (node (lf 64324987297813) (lf 7896161325630509187124) (lf 64324987297813) (lf 64324987297813)) (node (lf 1108007568553951382) (lf 1071971070926241872) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 9445881521099734106334) (lf 1044949469739221048) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 253979) (lf 7379454317788934766616) (lf 253979) (lf 253979)) (node (lf 1564851) (lf 1130481580922486792) (lf 1564851) (lf 1564851)) (node (lf 17114603743) (lf 9445669789237164769288) (lf 17114603743) (lf 17114603743)) (lf 3211559))) (node (node (node (lf 10134610055) (lf 3195245) (lf 10134610055) (lf 10134610055)) (node (lf 31338833174537) (lf 8264952079822667284510) (lf 31338833174537) (lf 31338833174537)) (node (lf 5839052807) (lf 1130537656821645332) (lf 5839052807) (lf 5839052807)) (node (lf 1621353597059760200) (lf 9076590800270807924758) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 1171591) (lf 900806791725080606) (lf 1171591) (lf 1171591)) (node (lf 16040468651) (lf 7896017206044386557996) (lf 16040468651) (lf 16040468651)) (node (lf 12322920488879004368910) (lf 891803996086911014) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 69826975162455) (lf 140753461313646) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 17044108140563) (lf 918839882200670272) (lf 17044108140563) (lf 17044108140563)) (node (lf 1098981675319459988) (lf 112162400469046) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1549291054145536024) (lf 1153059509691744372) (lf 1549291054145536024) (lf 1549291054145536024)) (lf 3187075)) (node (node (lf 1302559) (lf 7896026202248525037592) (lf 1302559) (lf 1302559)) (node (lf 4094074925) (lf 1130512367248523272) (lf 4094074925) (lf 4094074925)) (node (lf 1153045214564942032) (lf 7305649320498383061004) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3522869)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260743) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 29140078370853) (lf 8264852999531353325596) (lf 29140078370853) (lf 29140078370853)) (node (lf 12953575607) (lf 1130493675819008012) (lf 12953575607) (lf 12953575607)) (node (lf 1990891) (lf 129751902421006) (lf 1990891) (lf 1990891))) (node (node (lf 13490004101) (lf 3441021) (lf 13490004101) (lf 13490004101)) (node (lf 128104984289445) (lf 9371909846634584522782) (lf 128104984289445) (lf 128104984289445)) (node (lf 13490512009) (lf 11007123492) (lf 13490512009) (lf 13490512009)) (node (lf 7315742797) (lf 108862791794726) (lf 7315742797) (lf 7315742797))) (node (node (lf 1543675923) (lf 1144006675268616232) (lf 1543675923) (lf 1543675923)) (node (lf 11879686313) (lf 9371864818334892130348) (lf 11879686313) (lf 11879686313)) (node (lf 1744981) (lf 1130531061630828592) (lf 1744981) (lf 1744981)) (node (lf 140204310192311) (lf 7305703377987562766374) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 118209782145171) (lf 963886874261880899) (lf 118209782145171) (lf 118209782145171)) (node (lf 1107989974220161174) (lf 117660629778496) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 6510321749) (lf 129751499767816) (lf 6510321749) (lf 6510321749)) (lf 3293453))) (node (node (node (lf 1409392645) (lf 3178841) (lf 1409392645) (lf 1409392645)) (node (lf 8412490009117514285188) (lf 7896017197248293535772) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 11806492703664705601584) (lf 1107970729880502284) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 1941733) (lf 9932570644) (lf 1941733) (lf 1941733))) (node (node (lf 24740957888523) (lf 819744752580083736) (lf 24740957888523) (lf 24740957888523)) (node (lf 1400971) (lf 98967321215016) (lf 1400971) (lf 1400971)) (node (lf 59928820162573) (lf 15838961772) (lf 59928820162573) (lf 59928820162573)) (node (lf 8523735143) (lf 13959299128) (lf 8523735143) (lf 8523735143))) (node (node (lf 46732801155093) (lf 1144008871808360492) (lf 46732801155093) (lf 46732801155093)) (node (lf 12148170899) (lf 7896071253637961613364) (lf 12148170899) (lf 12148170899)) (node (lf 5839052823) (lf 138005219033144) (lf 5839052823) (lf 5839052823)) (node (lf 7852630109) (lf 936845484885475376) (lf 7852630109) (lf 7852630109))) (node (node (lf 3825410071) (lf 6198808653873847435288) (lf 3825410071) (lf 3825410071)) (node (lf 516157) (lf 139651667968076) (lf 516157) (lf 516157)) (node (lf 1826911) (lf 8560081958509419560968) (lf 1826911) (lf 1826911)) (lf 3408159))) (node (node (node (lf 2617319431) (lf 3162467) (lf 2617319431) (lf 2617319431)) (node (lf 12282290311) (lf 117658213859356) (lf 12282290311) (lf 12282290311)) (node (lf 14295834757) (lf 1153006726288506894) (lf 14295834757) (lf 14295834757)) (node (lf 16040927463) (lf 108861718052886) (lf 16040927463) (lf 16040927463))) (node (node (lf 13758734477) (lf 1143997876692082712) (lf 13758734477) (lf 13758734477)) (node (lf 97318390243469) (lf 112161460944936) (lf 97318390243469) (lf 97318390243469)) (node (lf 15906480269) (lf 1062939682415673380) (lf 15906480269) (lf 15906480269)) (node (lf 13724904574675183108148) (lf 135253889826896) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 117108257235077) (lf 864791194952532022) (lf 117108257235077) (lf 117108257235077)) (node (lf 93091568025198314593222676) (lf 9371909858729212428340) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 5839167561) (lf 1153059507275825232) (lf 5839167561) (lf 5839167561)) (node (lf 9408965512754617893054) (lf 1153051255569743928) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1269899) (lf 9371702677753190219800) (lf 1269899) (lf 1269899)) (node (lf 1466539) (lf 1130485978969063432) (lf 1466539) (lf 1466539)) (node (lf 17114587295) (lf 9445795890026731372552) (lf 17114587295) (lf 17114587295)) (lf 3326247))) (node (node (node (lf 13355901063) (lf 3178869) (lf 13355901063) (lf 13355901063)) (node (lf 26940786647049) (lf 7527091324072197799966) (lf 26940786647049) (lf 26940786647049)) (node (lf 117661167575174) (lf 1130493676490096662) (lf 117661167575174) (lf 117661167575174)) (node (lf 1621353597059530792) (lf 1098960780235571222) (lf 1621353597059530792) (lf 1621353597059530792))) (node (node (lf 11879440525) (lf 963859941058854942) (lf 11879440525) (lf 11879440525)) (node (lf 16040583345) (lf 7527091331768779194412) (lf 16040583345) (lf 16040583345)) (node (lf 6510223433) (lf 1130531060959739942) (lf 6510223433) (lf 6510223433)) (node (lf 13798732086116386390070) (lf 747687701855387684) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 47832447000599) (lf 12886237248) (lf 47832447000599) (lf 47832447000599)) (node (lf 65424767508519) (lf 9371900852629469298742) (lf 65424767508519) (lf 65424767508519)) (node (lf 1827037) (lf 6493920521460625080328) (lf 1827037) (lf 1827037)) (lf 3285391)) (node (node (lf 10551960982613777399822) (lf 105563317338136) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 499757) (lf 1130531058946473992) (lf 499757) (lf 499757)) (node (lf 827459) (lf 9445525676248111906828) (lf 827459) (lf 827459)) (lf 3506487)))) (node (node (node (node (lf 1335429) (lf 3391821) (lf 1335429) (lf 1335429)) (node (lf 88255274414891845003001860) (lf 6715371533333206204444) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1564855) (lf 85221546852364) (lf 1564855) (lf 1564855)) (node (lf 1876069) (lf 6493992582353198022670) (lf 1876069) (lf 1876069))) (node (node (lf 13490135177) (lf 3359103) (lf 13490135177) (lf 13490135177)) (node (lf 1044931881915957412) (lf 6641602578033813061672) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 15638077641) (lf 11812429872) (lf 15638077641) (lf 15638077641)) (node (lf 7315497005) (lf 130853024677926) (lf 7315497005) (lf 7315497005))) (node (node (lf 12013707411) (lf 864785697394393132) (lf 12013707411) (lf 12013707411)) (node (lf 1450153) (lf 117659287601196) (lf 1450153) (lf 1450153)) (node (lf 12544308438262509879316) (lf 1130534360165761072) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 17249001705) (lf 1044926379994841126) (lf 17249001705) (lf 17249001705))) (node (node (lf 118209782145159) (lf 1144030864524427348) (lf 118209782145159) (lf 118209782145159)) (node (lf 35737953558581) (lf 116561655005256) (lf 35737953558581) (lf 35737953558581)) (node (lf 6241820749) (lf 6125057697579801018376) (lf 6241820749) (lf 6241820749)) (lf 3195157))) (node (node (node (lf 10000343173) (lf 3359067) (lf 10000343173) (lf 10000343173)) (node (lf 30239321546759) (lf 7822239228152575868956) (lf 30239321546759) (lf 30239321546759)) (node (lf 1153027620231151792) (lf 738675560569667598) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1876133) (lf 129752305074196) (lf 1876133) (lf 1876133))) (node (node (lf 9887797121270128132100) (lf 864774695835664408) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 26941055131685) (lf 7527091329569755938856) (lf 26941055131685) (lf 26941055131685)) (node (lf 100344827939109294114947084) (lf 16846340214) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7986913395) (lf 16375513144) (lf 7986913395) (lf 7986913395))) (node (node (lf 83418980732527781374738436) (lf 900818886352863267) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 8929043885775664726162) (lf 7822320306140008218676) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 65426781003799) (lf 1130531063107223622) (lf 65426781003799) (lf 65426781003799)) (node (lf 1711438234393477180) (lf 8560181059691454447664) (lf 1711438234393477180) (lf 1711438234393477180))) (node (node (lf 3825410057) (lf 7526974227183351070744) (lf 3825410057) (lf 3825410057)) (node (lf 516123) (lf 139652204838996) (lf 516123) (lf 516123)) (node (lf 6510338079) (lf 1044909887320424456) (lf 6510338079) (lf 6510338079)) (lf 3522847))) (node (node (node (lf 4764852231) (lf 3309923) (lf 4764852231) (lf 4764852231)) (node (lf 1384489) (lf 7084306415907579953182) (lf 1384489) (lf 1384489)) (node (lf 125358554317000) (lf 1130493676355878932) (lf 125358554317000) (lf 125358554317000)) (node (lf 16577847527) (lf 135249997512726) (lf 16577847527) (lf 16577847527))) (node (node (lf 7527046286980775231620) (lf 918820090991370268) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 130303739076749) (lf 9371909852132142661672) (lf 130303739076749) (lf 130303739076749)) (node (lf 5436399631) (lf 1130537657895387172) (lf 5436399631) (lf 5436399631)) (node (lf 16443547861) (lf 134155988795496) (lf 16443547861) (lf 16443547861))) (node (node (lf 117110136348821) (lf 954863187500105782) (lf 117110136348821) (lf 117110136348821)) (node (lf 103915996881045) (lf 7822284278442500816950) (lf 103915996881045) (lf 103915996881045)) (node (lf 5839069209) (lf 1130537662458789992) (lf 5839069209) (lf 5839069209)) (node (lf 70927023611969) (lf 9445669823322025230406) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 10478164998020038606860) (lf 9371720692151699734552) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 2056363) (lf 1130493675550572552) (lf 2056363) (lf 2056363)) (node (lf 8657838175) (lf 90169349013516) (lf 8657838175) (lf 8657838175)) (lf 3457325))) (node (node (node (lf 40134926082057) (lf 3162487) (lf 40134926082057) (lf 40134926082057)) (node (lf 57727112224777) (lf 9371765731446508404766) (lf 57727112224777) (lf 57727112224777)) (node (lf 1646665) (lf 137998776074262) (lf 1646665) (lf 1646665)) (node (lf 128108608430249) (lf 96768029491236) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 14027202703) (lf 10603749406) (lf 14027202703) (lf 14027202703)) (node (lf 16040583335) (lf 7527136367765052981292) (lf 16040583335) (lf 16040583335)) (node (lf 14027432137) (lf 1130537658029604902) (lf 14027432137) (lf 14027432137)) (node (lf 17114783987) (lf 792723698129174564) (lf 17114783987) (lf 17114783987))) (node (node (lf 84023517546404981246148614) (lf 963880277192015939) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 93694038668630720082395158) (lf 139650191573046) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1810587) (lf 6493929528659879837704) (lf 1810587) (lf 1810587)) (lf 3449251)) (node (node (lf 999903581552459926) (lf 9371864807339775852568) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12953559197) (lf 1098963530357309448) (lf 12953559197) (lf 12953559197)) (node (lf 942187) (lf 9445795892225754628108) (lf 942187) (lf 942187)) (lf 3309881))))) (node (node (node (node (node (lf 155655) (lf 3375425) (lf 155655) (lf 155655)) (node (lf 352291) (lf 6198817663272125448220) (lf 352291) (lf 352291)) (node (lf 1564735) (lf 1153059502443986952) (lf 1564735) (lf 1564735)) (node (lf 1892581) (lf 90169483231246) (lf 1892581) (lf 1892581))) (node (node (lf 9740205152083657170948) (lf 3342711) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 97318121824421) (lf 109961766567966) (lf 97318121824421) (lf 97318121824421)) (node (lf 57729259986953) (lf 1130533258909286422) (lf 57729259986953) (lf 57729259986953)) (node (lf 1049465172316979368) (lf 129753378816036) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 96766553849992) (lf 810740302842593320) (lf 96766553849992) (lf 96766553849992)) (node (lf 1071953479747289230) (lf 7527172396562072010796) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 5839167571) (lf 96767425577008) (lf 5839167571) (lf 5839167571)) (node (lf 17114783927) (lf 8560181053094384680996) (lf 17114783927) (lf 17114783927))) (node (node (lf 100615985504407) (lf 954875276826345539) (lf 100615985504407) (lf 100615985504407)) (node (lf 93696104730988573316399126) (lf 7822338327135587500096) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1728715) (lf 90169080578056) (lf 1728715) (lf 1728715)) (lf 3211529))) (node (node (node (lf 1335435) (lf 3457359) (lf 1335435) (lf 1335435)) (node (lf 125906229469349) (lf 92369446043676) (lf 125906229469349) (lf 125906229469349)) (node (lf 17114325151) (lf 1044920335097200652) (lf 17114325151) (lf 17114325151)) (node (lf 7315693605) (lf 1152999578522812430) (lf 7315693605) (lf 7315693605))) (node (node (lf 1006739467) (lf 3506559) (lf 1006739467) (lf 1006739467)) (node (lf 1400875) (lf 94569274638376) (lf 1400875) (lf 1400875)) (node (lf 1663051) (lf 13288128539) (lf 1663051) (lf 1663051)) (node (lf 130307833233580) (lf 114361021104176) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 1220629) (lf 918828887084392492) (lf 1220629) (lf 1220629)) (node (lf 1466419) (lf 7527091336166825705524) (lf 1466419) (lf 1466419)) (node (lf 16443416725) (lf 114359611818040) (lf 16443416725) (lf 16443416725)) (node (lf 16510779624) (lf 8560226090190170095654) (lf 16510779624) (lf 16510779624))) (node (node (lf 7896026205551489900678) (lf 1144031961552699459) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 31339772715033) (lf 139651399532616) (lf 31339772715033) (lf 31339772715033)) (node (lf 761885) (lf 9445471630853560107016) (lf 761885) (lf 761885)) (lf 3375389))) (node (node (node (lf 1155205) (lf 3539291) (lf 1155205) (lf 1155205)) (node (lf 88859811120682653817520134) (lf 105563585773596) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 581699) (lf 137998239203342) (lf 581699) (lf 581699)) (node (lf 7047274535) (lf 1153002877057695764) (lf 7047274535) (lf 7047274535))) (node (node (lf 95118293049483) (lf 954846689523949592) (lf 95118293049483) (lf 95118293049483)) (node (lf 26941055082509) (lf 7896071247040891846696) (lf 26941055082509) (lf 26941055082509)) (node (lf 15906480331) (lf 792723704772952100) (lf 15906480331) (lf 15906480331)) (node (lf 16577880275) (lf 129755660517446) (lf 16577880275) (lf 16577880275))) (node (node (lf 99516339626131) (lf 963869282075574307) (lf 99516339626131) (lf 99516339626131)) (node (lf 31339638464533) (lf 7822338320538517733428) (lf 31339638464533) (lf 31339638464533)) (node (lf 135804116066455) (lf 1130538759688732742) (lf 135804116066455) (lf 135804116066455)) (node (lf 14093889002892771967038) (lf 8560226095687728234544) (lf 14093889002892771967038) (lf 14093889002892771967038))) (node (node (lf 10268885128) (lf 86871619387416) (lf 10268885128) (lf 10268885128)) (node (lf 1548459) (lf 698134917183275016) (lf 1548459) (lf 1548459)) (node (lf 778271) (lf 8707754990291166740488) (lf 778271) (lf 778271)) (lf 3309861))) (node (node (node (lf 10134560903) (lf 3260777) (lf 10134560903) (lf 10134560903)) (node (lf 31339370061863) (lf 6715425577628246376478) (lf 31339370061863) (lf 31339370061863)) (node (lf 1630279) (lf 1130517865612050452) (lf 1630279) (lf 1630279)) (node (lf 15503777959) (lf 792716001547780118) (lf 15503777959) (lf 15503777959))) (node (node (lf 10671480971) (lf 774706001822973982) (lf 10671480971) (lf 10671480971)) (node (lf 8707709974640019669132) (lf 7379508371979579588652) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12322920488879407054918) (lf 1130500274633703462) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 2023543) (lf 135255768875116) (lf 2023543) (lf 2023543))) (node (node (lf 7822230220957683957892) (lf 1144014371850010678) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1098981675319574676) (lf 109963377180726) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1549291054145634376) (lf 1130538762373087342) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 17248821441) (lf 8781695128555888640080) (lf 17248821441) (lf 17248821441))) (node (node (lf 990895282651873428) (lf 7084369463003828371480) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 4362575917) (lf 85221278416904) (lf 4362575917) (lf 4362575917)) (node (lf 1153045214564942032) (lf 130851279847436) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3195187)))) (node (node (node (node (lf 548875) (lf 3547567) (lf 548875) (lf 548875)) (node (lf 1400995) (lf 7379409283991684235292) (lf 1400995) (lf 1400995)) (node (lf 4228309023) (lf 698140415009931276) (lf 4228309023) (lf 4228309023)) (node (lf 1925351) (lf 108861181181966) (lf 1925351) (lf 1925351))) (node (node (lf 92919001325703) (lf 3375485) (lf 92919001325703) (lf 92919001325703)) (node (lf 128104984289447) (lf 116558836432926) (lf 128104984289447) (lf 128104984289447)) (node (lf 7047028745) (lf 1130538756467507222) (lf 7047028745) (lf 7047028745)) (node (lf 16040943819) (lf 140748495257636) (lf 16040943819) (lf 16040943819))) (node (node (lf 114361021612168) (lf 864783498371137576) (lf 114361021612168) (lf 114361021612168)) (node (lf 1450033) (lf 7822338316140471222316) (lf 1450033) (lf 1450033)) (node (lf 14295916691) (lf 936845489918836784) (lf 14295916691) (lf 14295916691)) (node (lf 140204310421719) (lf 9445777891021384646692) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 118209782161559) (lf 13690830915) (lf 118209782161559) (lf 118209782161559)) (node (lf 135801968320663) (lf 7896161332227578953792) (lf 135801968320663) (lf 135801968320663)) (node (lf 1663131) (lf 108860778528776) (lf 1663131) (lf 1663131)) (lf 3326217))) (node (node (node (lf 872488965) (lf 3375445) (lf 872488965) (lf 872488965)) (node (lf 125906229436549) (lf 94568469331996) (lf 125906229436549) (lf 125906229436549)) (node (lf 11806208975238779568176) (lf 1071941932861472780) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1908965) (lf 82473304375316) (lf 1908965) (lf 1908965))) (node (node (lf 13624270987) (lf 774708756306296856) (lf 13624270987) (lf 13624270987)) (node (lf 1417387) (lf 7822230227550390878248) (lf 1417387) (lf 1417387)) (node (lf 15772246155) (lf 16846028880) (lf 15772246155) (lf 15772246155)) (node (lf 130307430383788) (lf 135251742343216) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 29139004497941) (lf 11544059948) (lf 29139004497941) (lf 29139004497941)) (node (lf 7717969971) (lf 9371765743541136310324) (lf 7717969971) (lf 7717969971)) (node (lf 7986667603) (lf 130852286480440) (lf 7986667603) (lf 7986667603)) (node (lf 2056435) (lf 9445795906519405789222) (lf 2056435) (lf 2056435))) (node (node (lf 1677910037) (lf 1144037461594194016) (lf 1677910037) (lf 1677910037)) (node (lf 35737953443865) (lf 117661435084876) (lf 35737953443865) (lf 35737953443865)) (node (lf 14832804045) (lf 8707610875103090622472) (lf 14832804045) (lf 14832804045)) (lf 3490077))) (node (node (node (lf 1105927) (lf 3490145) (lf 1105927) (lf 1105927)) (node (lf 15503532199) (lf 7896161312436369653788) (lf 15503532199) (lf 15503532199)) (node (lf 15369609417) (lf 1044920335231418382) (lf 15369609417) (lf 15369609417)) (node (lf 7986798663) (lf 91269531746326) (lf 7986798663) (lf 7986798663))) (node (node (lf 13758472325) (lf 10939990040) (lf 13758472325) (lf 13758472325)) (node (lf 90673421238059478307651620) (lf 7896107275837910876200) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14027432077) (lf 891802896575283236) (lf 14027432077) (lf 14027432077)) (node (lf 7852679221) (lf 140750776959046) (lf 7852679221) (lf 7852679221))) (node (node (lf 99516339658901) (lf 12080930868) (lf 99516339658901) (lf 99516339658901)) (node (lf 93089501971846011145191444) (lf 116560312827956) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1108003719927611542) (lf 1130537660848177232) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 9445881521099734106302) (lf 1153035862406725688) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1286299) (lf 7895963151853741735960) (lf 1286299) (lf 1286299)) (node (lf 1564843) (lf 698139315229851656) (lf 1564843) (lf 1564843)) (node (lf 15101321375) (lf 8707908112678497615880) (lf 15101321375) (lf 15101321375)) (lf 3227943))) (node (node (node (lf 11208351879) (lf 3244397) (lf 11208351879) (lf 11208351879)) (node (lf 57728185999399) (lf 98966650126366) (lf 57728185999399) (lf 57728185999399)) (node (lf 98531217821732469624815622) (lf 1130538756333289492) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1621353597059760168) (lf 891795194289520662) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 1302671) (lf 918821190502998046) (lf 1302671) (lf 1302671)) (node (lf 12819243175) (lf 98967589650476) (lf 12819243175) (lf 12819243175)) (node (lf 1712209) (lf 1130512369261789222) (lf 1712209) (lf 1712209)) (node (lf 69826975031351) (lf 135256305746036) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 17044108140551) (lf 954868679756505152) (lf 17044108140551) (lf 17044108140551)) (node (lf 1499191) (lf 9371864823832450269238) (lf 1499191) (lf 1499191)) (node (lf 1549291054011318296) (lf 9445363544462503018504) (lf 1549291054011318296) (lf 1549291054011318296)) (lf 3195139)) (node (node (lf 10551816850382935736334) (lf 100065759117336) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4094074909) (lf 936833943771676680) (lf 4094074909) (lf 4094074909)) (node (lf 140752589668560) (lf 9445471633052583362572) (lf 140752589668560) (lf 140752589668560)) (lf 3359031)))) (node (node (node (node (lf 1106053) (lf 3293511) (lf 1106053) (lf 1106053)) (node (lf 88253503491431971867082756) (lf 86871887822876) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1581247) (lf 1130494775330652172) (lf 1581247) (lf 1581247)) (node (lf 1925283) (lf 130851414065166) (lf 1925283) (lf 1925283))) (node (node (lf 92919001325701) (lf 3473789) (lf 92919001325701) (lf 92919001325701)) (node (lf 128104447385737) (lf 123155906297886) (lf 128104447385737) (lf 128104447385737)) (node (lf 128107132035271) (lf 16845668388) (lf 128107132035271) (lf 128107132035271)) (node (lf 7315742765) (lf 114360350015526) (lf 7315742765) (lf 7315742765))) (node (node (lf 3422740499) (lf 1144006672785104936) (lf 3422740499) (lf 3422740499)) (node (lf 12953460909) (lf 7896161321232462676012) (lf 12953460909) (lf 12953460909)) (node (lf 5704933397) (lf 1062946279485440048) (lf 5704933397) (lf 5704933397)) (node (lf 9372058511608756486326) (lf 7674638259462424887334) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 100615985488007) (lf 14227767331) (lf 100615985488007) (lf 100615985488007)) (node (lf 1107986125593821334) (lf 123158187999296) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 6510321741) (lf 130851011411976) (lf 6510321741) (lf 6510321741)) (lf 3162383))) (node (node (node (lf 2483134469) (lf 3211609) (lf 2483134469) (lf 2483134469)) (node (lf 8412526037914533249156) (lf 98966515908636) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 11806492703664705568816) (lf 1130538755796418572) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 15906676901) (lf 108861583835156) (lf 15906676901) (lf 15906676901))) (node (node (lf 42333143932939) (lf 819738699561877528) (lf 42333143932939) (lf 42333143932939)) (node (lf 1925291) (lf 9371756729744811786280) (lf 1925291) (lf 1925291)) (node (lf 12249124504285802504266) (lf 16375513115) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 17114718443) (lf 15570108472) (lf 17114718443) (lf 17114718443))) (node (node (lf 29139004465157) (lf 819754099167117364) (lf 29139004465157) (lf 29139004465157)) (node (lf 16308936883) (lf 8265006135112823734324) (lf 16308936883) (lf 16308936883)) (node (lf 7986667543) (lf 936857584546742342) (lf 7986667543) (lf 7986667543)) (node (lf 1711438234930479196) (lf 1044931877552980016) (lf 1711438234930479196) (lf 1711438234930479196))) (node (node (lf 31337759285257) (lf 6641530511643681980440) (lf 31337759285257) (lf 31337759285257)) (node (lf 499739) (lf 117661971955796) (lf 499739) (lf 499739)) (node (lf 6510338135) (lf 9445525674049088651272) (lf 6510338135) (lf 6510338135)) (lf 3440927))) (node (node (node (lf 4764803079) (lf 3195235) (lf 4764803079) (lf 4764803079)) (node (lf 15503646887) (lf 123155772080156) (lf 15503646887) (lf 15503646887)) (node (lf 15369674957) (lf 9932333076) (lf 15369674957) (lf 15369674957)) (node (lf 16577798375) (lf 114359276273686) (lf 16577798375) (lf 16577798375))) (node (node (lf 95118293049477) (lf 756694358065217564) (lf 95118293049477) (lf 95118293049477)) (node (lf 130304007577765) (lf 116559507521576) (lf 130304007577765) (lf 130304007577765)) (node (lf 8707854109071898132620) (lf 1130533259848810532) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16443662549) (lf 140751448047696) (lf 16443662549) (lf 16443662549))) (node (node (lf 117110136316053) (lf 900819991971561526) (lf 117110136316053) (lf 117110136316053)) (node (lf 99517816152213) (lf 123157382692916) (lf 99517816152213) (lf 99517816152213)) (node (lf 5839167513) (lf 1130533264412213352) (lf 5839167513) (lf 5839167513)) (node (lf 2105473) (lf 8560226107782356140102) (lf 2105473) (lf 2105473))) (node (node (lf 1286173) (lf 6715389545532692463640) (lf 1286173) (lf 1286173)) (node (lf 1466523) (lf 10402988040) (lf 1466523) (lf 1466523)) (node (lf 1144037465621446814) (lf 9445831918823750402056) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 3162411))) (node (node (node (lf 13356032135) (lf 3195253) (lf 13356032135) (lf 13356032135)) (node (lf 57727649128485) (lf 7896026205547059920926) (lf 57727649128485) (lf 57727649128485)) (node (lf 126457260597382) (lf 747682760361295894) (lf 126457260597382) (lf 126457260597382)) (node (lf 1621353596925313064) (lf 1107967979624529942) (lf 1621353596925313064) (lf 1621353596925313064))) (node (node (lf 14026924173) (lf 963857187447791646) (lf 14026924173) (lf 14026924173)) (node (lf 16040468623) (lf 7822239236948668891180) (lf 16040468623) (lf 16040468623)) (node (lf 53331750395977) (lf 1130533259983028262) (lf 53331750395977) (lf 53331750395977)) (node (lf 13798732086116386258998) (lf 8560036937906308562980) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 30238650327059) (lf 12885450816) (lf 30238650327059) (lf 30238650327059)) (node (lf 65424767508503) (lf 117659958689846) (lf 65424767508503) (lf 65424767508503)) (node (lf 1810643) (lf 9445399573259522048008) (lf 1810643) (lf 1810643)) (lf 3293443)) (node (node (lf 86441664369572064459407374) (lf 109961363914776) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 499741) (lf 1130533257969762312) (lf 499741) (lf 499741)) (node (lf 827427) (lf 1062926485121597452) (lf 827427) (lf 827427)) (lf 3178809)))) (node (node (node (node (lf 1138823) (lf 3457357) (lf 1138823) (lf 1138823)) (node (lf 88255274414894044026257412) (lf 7084306414808068325404) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12819292319) (lf 137998104985612) (lf 12819292319) (lf 12819292319)) (node (lf 7315726437) (lf 6494001589552452780046) (lf 7315726437) (lf 7315726437))) (node (node (lf 13490266249) (lf 3383707) (lf 13490266249) (lf 13490266249)) (node (lf 8560081976655523119240) (lf 6715389554328785485864) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 14027399305) (lf 16845766704) (lf 14027399305) (lf 14027399305)) (node (lf 13429720636300764741676) (lf 135251071254566) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 14161191059) (lf 864785690951942188) (lf 14161191059) (lf 14161191059)) (node (lf 1581233) (lf 123156845821996) (lf 1581233) (lf 1581233)) (node (lf 16443416787) (lf 1130538758212337712) (lf 16443416787) (lf 16443416787)) (node (lf 17248985321) (lf 1062940778772758566) (lf 17248985321) (lf 17248985321))) (node (node (lf 6715326495144419672198) (lf 1144030862041055299) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 31339772813353) (lf 8265105225299742343240) (lf 31339772813353) (lf 31339772813353)) (node (lf 761941) (lf 738665109437841416) (lf 761941) (lf 761941)) (lf 3277077))) (node (node (node (lf 11074084997) (lf 3391835) (lf 11074084997) (lf 11074084997)) (node (lf 56628540153895) (lf 7896026204447548293148) (lf 56628540153895) (lf 56628540153895)) (node (lf 140750441922748) (lf 1130493675953225742) (lf 140750441922748) (lf 140750441922748)) (node (lf 1892455) (lf 134150351650836) (lf 1892455) (lf 1892455))) (node (node (lf 9887797121271134789636) (lf 900803493190197272) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 26941055131661) (lf 7896026211044618059816) (lf 26941055131661) (lf 26941055131661)) (node (lf 12249124504285601153036) (lf 17180917787) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 7986896979) (lf 16509747256) (lf 7986896979) (lf 7986896979))) (node (node (lf 83418980840614172431630340) (lf 900818892459933748) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1482805) (lf 7896107282434980642868) (lf 1482805) (lf 1482805)) (node (lf 65426780905495) (lf 1130533262130511942) (lf 65426780905495) (lf 65426780905495)) (node (lf 1711431637323710524) (lf 8707755012281399296048) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 84122774184073) (lf 7822122132363240767512) (lf 84122774184073) (lf 84122774184073)) (node (lf 417835) (lf 123159664394326) (lf 417835) (lf 417835)) (node (lf 778327) (lf 1062924286098341896) (lf 778327) (lf 778327)) (lf 3178789))) (node (node (node (lf 2617434119) (lf 3342691) (lf 2617434119) (lf 2617434119)) (node (lf 26940786663461) (lf 7527028273677414498334) (lf 26940786663461) (lf 26940786663461)) (node (lf 116561924391044) (lf 1130494775867523092) (lf 116561924391044) (lf 116561924391044)) (node (lf 16040911047) (lf 140747555733526) (lf 16040911047) (lf 16040911047))) (node (node (lf 1171471) (lf 954852741669879836) (lf 1171471) (lf 1171471)) (node (lf 6936768500368374268044) (lf 123156577386536) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 7449747471) (lf 1130538757407031332) (lf 7449747471) (lf 7449747471)) (node (lf 16443547829) (lf 135255500439656) (lf 16443547829) (lf 16443547829))) (node (node (lf 6641530511650192507012) (lf 963870386754863158) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 134702859460757) (lf 7896071254737473241142) (lf 134702859460757) (lf 134702859460757)) (node (lf 6510256201) (lf 1130538761970434152) (lf 6510256201) (lf 6510256201)) (node (lf 8657838145) (lf 8707908146763358076998) (lf 8657838145) (lf 8657838145))) (node (node (lf 85837127663780156267462668) (lf 7084360455804573614104) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 2056347) (lf 747682759421771784) (lf 2056347) (lf 2056347)) (node (lf 8657838161) (lf 96766418878476) (lf 8657838161) (lf 8657838161)) (lf 3178801))) (node (node (node (lf 9740061028098481635332) (lf 3211639) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 31339370061833) (lf 7896071241543333707806) (lf 31339370061833) (lf 31339370061833)) (node (lf 5436416071) (lf 1130512368188047382) (lf 5436416071) (lf 5436416071)) (node (lf 15638241481) (lf 11006312484) (lf 15638241481) (lf 15638241481))) (node (node (lf 11879424137) (lf 1144003926154002462) (lf 11879424137) (lf 11879424137)) (node (lf 16040386703) (lf 7822284272944942678060) (lf 16040386703) (lf 16040386703)) (node (lf 15101206733) (lf 1107976778201088038) (lf 15101206733) (lf 15101206733)) (node (lf 16577880279) (lf 7305703376888051138596) (lf 16577880279) (lf 16577880279))) (node (node (lf 87421443301523) (lf 13423108168) (lf 87421443301523) (lf 87421443301523)) (node (lf 93696104730989123407855654) (lf 7527172407557188288576) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1827027) (lf 7305586267904576503816) (lf 1827027) (lf 1827027)) (lf 3482023)) (node (node (lf 999903581552459918) (lf 116558433779736) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12685058221) (lf 1130537656016338952) (lf 12685058221) (lf 12685058221)) (node (lf 876611) (lf 9445831921022773657612) (lf 876611) (lf 876611)) (lf 3359035))))))
set_option maxRecDepth 524288 in
private def p35497 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x223442b860484b7083412d50dd90ea21f6445887ca0f3081402a86a98ca241e2043c68b0d5102160428001010d436e3d487b48df70adc1f041e183c2059a37bc6fb0bf21bda86cc2050ca6091a86bc4470c9e14cc23750d590c219c2869c42721a317540fe486b90d61f5285bd04b216d43363238373216e417c86650cf90921f4a866c61f0ce5432e82a8860a1931a142524551892a41622a7c54f0afe15427f9c0771fe5431e285854ca18b1b0431c861a90d72014435866e8a7f193c29f846ea187427402b90c190d2020c3c6c8490f190e66331806b08f10e5e1cb83cd07314136101904ca16f081485b50bf840a0dd4137824720be19d23ccc8830f3142f600d8017033d42ee00b81a0a1730814136824520d2020a85bc64700be091a3d1c205022a06b41b9824702fa1f4443887a286db01c423b436986da0f141b450b5839a16ec20987451efe07ca859c5a92163172c2f44fd780ee3f5a857c1890ba61532856c1510b6214a2855c4fb0d5d42a61f583f515c9429e3af875b15c142962bd857508421d420d3c1bd037238d20d1c1a70042068a817c707205d428e1058045046142868508e35036a38ba850c1bb035e394a84fc11b02bd1abe2d485e88d571abc30486aa8fbb21cc3ee509d8c8a19ca84dc63d04712bae1668aeaa13314842c85097883a0e4284ac11b0341424e402886aa12318d47e4421b840600dc166821aa11f046c0b2477b8ce6080c16680370ef542360ae8366a1171d9c2f745f18b5216ac23245ef8be215d42f750898702421e45187f391121fca842c38f0e4d07a60e781e8a107173c2f450818a1a1b2283fc81310ef223443b507d8e921aea83dc20f056200aa83cc375048d41de20b843aa0eb008c30d5073888e018c237487b90e221ea838c33307c141be1e483db05bd41b60258160a0d70834330861aa0d33e343c2506781021f063e0888d0f0d419643287e391061f8a831c67120c3091482fcf8d10c120a642488288fbf222c3ef505d9022222c3c24c6d9a660d1c636505b912a20c64448830a0b3010423146c78c361cbc3638590a0af0fa4219505591162042829d05320aa3a6412f8e84a0ab09dc1358e7aa0a739f475482651d21001600280bca0a30dd455d504f8406086a361c72f0d8502fe05f87930f851b0e3618590a09b0d1c31180390439412e1d887cb11161fda824c11b02c1411e2548597097141162ea84270ea53e4620f8f90a0871cb42e887150ea141060e6840f02e207ca2b8c3f50d3a1cf2260c5e1086a213c428880a83fb07440fe44bb897615c4260477d8efa1eda222cb970eb62f120b4c1cb0a36076a0b1c163003605a2221c4450786110a3b8c04b08bd1dbe00a87710edd40e603a9038a07f1cb437e87510afe1b2281ec5e10e8e40ee44e884a9f6b0c5c7da50398a8e198c23d5037884a1d5281ac62f08b940ce318828b0d0d40c6311821aa05f10843a7502d8a3e148c2c8502b8c8219d2814c33b07c1409e2d784d6a04b1b8439350238cb211e2810c3330725407e80687f89073222c43047758eea20e42b547558e5a1d523fdc8710ff540761788e94a037082c026802aa033142c2c85005a00a15aa80bc4932011405631a84d108c9404e80886728f3b22343ce4c5198a631442c85011a01a218a807c63d009a1182806c88d0f81402e24b90098cb211da3e4c04906c205923bdc86b04361dec3e440b183aa02c2803c2ef05d60f82802c867200721c441c50018cbe199c182435986b218ec36286e48f071ef42f0878310a53ffe1e383089fcf00940d447b39fce1eca7fec6b106113fee2748ff98efe1ee27fbc84b0bc13fd634586ba9fe7199c23b4ff18cca096a7f7c121033d3fb608d819e9fd713ec2f447af8b5a1eba7f4c40303cd3f9e44f884a9fcb056c0a4802a9fc705140aa802a83cf16c40f34fe1829a00aa7efcfd50bc13f76333847a9fa7073c7e94fdb87fa11027ecc3fb087d1e4e44187929fa3073c7e84823913e208a3cfc8710f3d21be441886e8fdb1e0c3f64fd78cce096a413c7a910991dfe3bf88268fb7224c3ed4fd5912221323bec77d10653f4e2d98fd187fa07a27e7c3fb1f59036e2d980da9f9b1fac44487aa9f9706240e3474f8e5a1d3a7e4c68b0d4d3f1e3f5888911293f1632e86ba9f870abc1824fc1842a2d0a7dfc6110c2a1aea7dec6070c121aea7ddc78111313ee605986931f593ede44e888e9f6b0fec21d4fb387363ec61ea830c9f5f083c10883e09f5b0abc1724f9788123e5a7d5cf9d08653ea640487a991261ea23ebcf9d08611db63b687d705593e9e11083ff05bd1fa644987e89f4b049c36585289f470ccc7d0c2af07fe0f827cfc1cb0b4e076a7cec89110113e6e200814f08713e660f481e5080205927cbc32907013e562d3873a9f27055c0e44f9183a2061c0fe4f8f8c72118a7c6c88b0f953e2e4548431101b1e0c40648558eda21543024f89811e062c0e34f87823600aa0ffc1d103fd3e1628585289123224c4484f83900e3e0644f87b29eff229c3ddc8510f75227644f889c9efb02cc1724f7b87f210ea7bcc3ff05c13dde44e889f100d036e0e780db0f5f100c0f447818f021eba7bac5b90bc1079e0e7815103cd10e60e781e6886f10e41da84369ee7072c2cd83e903b53dc60e685bd081607ca7b7c0a103913db61d28409086d) (ReplayFast.packedGroup 6 0x124c23051c780d2028a240c4810ce1471601b82c7209d470e02f83732245470631d8236a32f465c43151bf866610741ca50658626419433a51bd8aea15328ddc3ff1f5946e60c18124a36f0a5c01f8069235146d63188234a367199c89651b18afe17a28d7c7fb076546b61a3904d203e0eca8d5c53508fe11ba8d4c65b0c62469e12d82371f4608d28d2c63d046d468e1e782e4a34318f411a519f85aa08d240ac8410a6a1dd63ba8814a33b00fc118519ba09a404e3119012a3334034431866ea32f403410e510b80d6442a55fc39706e62afa8cac14f232710048c8c5b30871463e3118672a31b191c1388244a31701541389120a313194c03191879f1a09128c2c11b22624252420c061108110f620a843ca3070adc30d51818dc21b7c232517f8a4e11928bec60f0d4945ee38e85eea1b3436470351799f7e1c5a8bbc3c703d145d630f866ca1b343648ba8e069023017c408517580d63a0c26f847b0cbe3a228b9c8030f4d45c632f847aa2df0dec29b8abea2db06d41bb853713d945ae21385d503fd45a6801856ea2cf21a433a5165829604928b1c6210ce5458614880a2802b1fec00a515f808245763178460a2b70ff421c5159850239f28abc33502494556106866104b600ac8a9c339024945462c085e8a29f1ef42b9514d88c2117c31c85288cef218433ac6770be619d286cd0d91d05452e2938f8ea29301ac23a514780d6408a8a2c2910cb61a1a8a1c5d50401450625680b0a233333c66885909f6710747d951118c561a1a886c05b0c8e091287ac4891d090d0615f83410ee5436626e8e80a19b18d423050c3883a0e4a85fc6550d0e1d847de50b9818200aa830c41f2097173c0ff50478ece110a818c6551fe93e662d6840103d13e5e3b085ee913f16b40f248938c3e19ba446c79f0029222e333847882d3166c0b448898c8e42fa442c0552171220e24390c290e7073c7cc48718c3e43d242fc64720c1217602a904a90b7018c86c485984de4332428c4832231213e32a91109093015488645f780be17da29fc4470a7d211e1019030908b13cc82341db8396076a0f7c1cd03dd07d60e681f48433080c10c421f8406087a10bc203042d0876101821c83bb072c0ee41df8396077a0ecc1cb03b1203e1ce8f9683ef07340fb41f3839a07ca0f8c1cd03e10926102824884830814120446f888e11ba121c20504851ef640787bc8f63203c3d8480190a22002410c851109d201642888208ef320143bc478f900a1e3a3ecc8490fb11dde42487769077212441d48179092205a3cac8490f29207e439881e8fd722243f547e791261f9a3b9c8930ee52076449881c9007227c40147ef913e1fba421c87111090ab644182ac866322341984791911a1e423b5c88b0ed5181642f8604907f2174302483d90b61812416c8590c0915ce42385729057210c2b94803907a15ca400c8450ae51f9e41f85728a1320b428447d9905614221e0c80307811dce40083c086631f9c19842ad8fb20ab200ac77300291dae3b580148eef1ddc00a47798ef2005287fc1cf21fd44fe32f8472a27b16b484150e5890a439284dc20b2135420639790808437189c10d504d84f6413289dc4171f6940ce32d90328f5f073c3d7412583a60492364c72f0d911d36396874c8ea31cb43a847538e5a1d4a0f1c1cf03c507960e781e483d7073c0f54239841608e211bc20b046d08ce1058232846b082c11a46918e621a4219ec211067908c6105823083f707440fd420183a208020fcc1d103f13e561fb8f949fe301cc7f851158cc64452821c421208541163969044a273133c230513787aa0f3c1c951358a161522899c17f005544c6073802a848f191c102905f048d0d6e1ad83e085d3218c3ce813e85c70b8c1e382e8a25f049c0e1512d892a11da895c66308ed44a603591278cbe11da41cc68b0d491f2e32287cb10724272876c63521d93e8e20e8fa2a24b198435d47d5900a1f5287ac2810ce1204613790f48f97081422387cb1022091c237836f0a560692830c26b040a41848155063840a418a870c6210cd940de2e89036a07b16ec81e47a5a1c21e9282fd05f0ce53fc6106838f1fe142667d4842e9083111c4204fdd80ee3f72292c5252131448e1028246a1eb081432390f4a24300c40dc8082908314d42374245840a0912419c57310662224420511f815a164288ec07108f5446e3208670a233188484e507d8d1641f2346c68d0b21424e3c790930ce1445e849878ea22b01d42a384788f47017c3d1487f8b5e14a242bc06b08ed004632486890df221fc443888d100a215c3d28605002205f2889c6550d0d444614c868690db2234436504b84da0dd482586a88f2f222c3cb47df8fbe0c4a3ffc89f0ffe0f02887c6810c35443610282690489436629a90d8a20320143d250d9888e09b4329910106e64362885c659093611da7ebc20d1fad44263868396a20f06fc05150f380c643ca882c3fb05bd440e386854ea203433c23750ff8b62079287ec5870b02152287dc3d506051f7e3ef87caa1f30f1c18150f786ee1be22fbc5f70be643d61b98246a1db011c87650f3a1ae433c354c2050d5143c6344869ea19f433c40b50ef8c56011c24990ed89aa1182269c4d309921642875c18f038d43a634586bb21cf1bf430d50e580ae435a871c4930d0d43864028886a1bf)) (q (ReplayFast.packedGroup 6 0x2f6a3f2c3db07a20c141848925005a4d6460c87e50c4e413c615c7c30fc60c4a3f2c02d0b1e16142be858b183230ac18987e50f1a012c62d8d0f010a01fc23e805719a9343e0db8cca99ab0db488c4c2b8c7e199c32d8ccf19a6015c30f848723d5306660c93471855306616382cb19a924961e483db05ca163c0e9857d03aa4d3c68b8c1926b2331c166892509ae00ac106861319ca343c12e934d0436342c9aed1890f7d343e1068ce50c261834481826523ae344a492ccc7059a074c0ea8925096a343c015820d0c1a3394230849f093a2f8c14f826312054d660e981d520354d3e9a781d303aa4d6416482cb2036304a9adc3db07a20c0a9acc3c907b60b940e981d5125e00aa9abc40b086524960e981d5124a00aa9aad35504be09d45ef5355998609a45ed5353a6a609dc1358cc2a6a7334c12f8cf2a69f074c0ea8c2b0056082c66a82c7269d4d4638f8750a69f0f241ed82e5125d4d3623b849509260a7a9a5d1870f7d4d2606f8302a68f0b2460947758a661dd486b53458cce01dc90353438176077296ac4f30b2e02ec0ee924725a94d063af85991f561cf299fc7310d1e164299ec20f041a0c0a057c5b1015e02ac2c883cb03d14cee2cd9272a673064c0cc802aa66f16ec0e5859b0fcd4c961b09324a66b0ad418452d58b2e4b52999c41f0ba6066c0fe5331883e061c0fc532f8ba606240fd532d8ba606240fe532b883e065c0fc53298b0e16042a6532781be043294bc31d021d3f1e1e383c3049a4a5a1aacfc706a94c9631d8238a647093414d5321884a0c2e38285d10ea10c1e18583cf060d4c7e0a890fea5eb100497a52498952492298ec7570bdd4c6e2838802a633092c1cb52fd8e2a4bf298bc24b262b44dc1825313831a071a988c63104714c3e4068572a61b17343b0930b884a1d4a7cdc5ad1f353dde7bb8744a49b0a9c926530981a60792983c31d01ee0c22982c14f03914c0e3698352a603144c09252ff87fa1d5c21f47658b5a1d9497c52fd831e0e52935c12724d6044297dc4130b921d1a97cc5cd0bd54bde20b831f08754bd60a781e2a5e718dc11a5289824e4a227bdc4171ef54bc61fc843e9ffb037c7fe52ef8e0e1d42976d2df1f76077a975c5a924b54ba61258304a5cf1d8c22152e5878e0f0c1e2824b060a1d241c952e387fa10fa970c0d31fa53dee18f8f7aa5bf1a742d1873ea5bb17343b085ea8ae3168c2b852db877e0af41a852d98da649c296bc63b0e4d3f8604d81c7020e072408d806d01d23f8296ac4a909794b4e04d81c8a5a3095484b52cf81260442966c6cb1f294b2e2068744a5930fc4369873aa58f088419a8362a58b12a440152c382d644ba960c075038d4afe27f85ab0bd14aee06692baa57b0abc18c842506114aee061802aa5730ccc1b352b78b02135a95ac63508c54ace373816b072d4ac621892af9f3a1cf2956c5292557161c26b5087a10e1d12954c0d502214a9e25484b6a54b055c294527187e249c439d52a38fe61eda950c63908c14a562019294a53f13fc2f4529d8b9a17a294dc50f02494a6612a929781da0c0a94ac5ad24854a4e06881e305ca0b7c0a692918c6e08da7ecc41b0ec63f62947c3f70b4e1a4c39e528d84420d9292fc3fb062e497a945c50b0a954a263658366a50f03440f144eb895213aa942d15109ad4a0e0938368a503055c1b3523d8c1648f28bcc65d22f149fe20a843aa4fb173c7c852578846495a93dc4130e8a49e67bf81f4a4ef198c23952758b8e05ec2348ffb03ed49ce09781daa4e33f1c1a9526f87aa0b82936c3cf05c149ae05981dea4d3057421c52679002229a932c31f24bd498e20b8308a4c31bbc3a2525f882e110292ec7570885496e2e585eaa4b30fb42ce80bb0272077a92bc0ef209549562d485eaa4a70c94221525181de0c22927cfbd2225493611d8304a4970c7c2215249897a491e40f87aca48b198c42b4805900a2262921c0d103d1490616f82b30d4948fe02590cca47b1854352523b882a3dea91cc049046148de18f9046a46b05ac3738394a467092c18152318c6208ca917c5ad03d148b603a8474a457105421f522980aa1214329808320ba11ba913c1bf2129451e01f82348937126c8a350e38c5e438a80fd1d90692407a912c05100fd3e1e0368f86a447194c1225067a0ce4712910c78d0109047608e833ca43f00cc83391fca43b02043c688692139486e2e68750a43301c489352178c8e19ca0f0c04303c2059c7d790b8a42b1e147c6918ca427011411a52118f0a3e341b98240a41f123433a4217868e085a8f6c63d23d9483613a8629069a01fc905c7c104394826145823683c3010c0f052078c7a01348d35205809218ec1b08236a40713cc5015201808e117a8ffc623213915162a2847aa3fb188c8e251fb8c7a013423251f9a2ce02128fbc08122cf1e348b351f58c8a121c01991f38c4647aa88dc623223547c601791ef80a202028f6c04d08c547ae8498080a3d306f404251e7892244e28f2c62f093a44e28f1c04d2351452e025914aa273011c89c51e18c5247128d4c28b2351472631791c8a3bf0b1c05e51dd80ee405a8ecc34923b1476e03a9008a39b19648e651d98c5208728ebc49d0d0d47562558690a3a70ccc1ca501fa03e0ec2326c64d0489474604091cfa0d209128e6c49706d9472e03991a8a393) (q (ReplayFast.packedGroup 6 0x1b41018c11092e00bc04087851f1a4154424918d18ed080e69d8c2719e600bc68b417997d605e41018d3b1892342c24b8c21196a1e5c8f887851f1a443467687890fc618dc3f2801712151e5e2468d3708fa27b2101c1790fca013c24b8203090e4d6c0398797005e02043c2878920aa1f8c3f28073196a18dc00b8497109231ec485c24d046a0aec18948498c8a21023cbc645090e125c6048c0f17b61e1482a884084071f9402784971a26309c017848501021e147c68203190601cc679876f8ca62122101cc4f184e1f940bc8beb00f605ac03c8cb5002e12142728d59009e18dc10182bb049a08d2101ccb50d16029c017849701021e1c3c880bd09661a920bccbeb0fca013c24b8cb507b60f440e8906f26ea2fbc04087870f0a403482a8bf3088e0c0c12a8073049a1e5c6898cd3184e313c641820320ce0b1c053876f0be6296c0bc846e8f2f111c3f2804f092e4dd404087850f2e4154322846f17f230f46098c73014e03940bc817b12161daa5fcc49723e92fce69d8d0b26b2211c6674befa0de4e3c2428d3b1842123469b936923f92fae1e887e500e20f6c03b830297c712444f64bdf989a32046128cf117b600bc053939697b747c46084bd39fbe1cf24f6c4cd201d125e65a849713da34a45e982850506341a5e9d3791a2527b631589ed04162f6c32b90e919462f5c5e98d1b04fe34ba5e9cca304ba27b45e78bd70fca2f4c03b8be300de13945ef4be39a1609fc6914bdf988a09fc6214bdb97b6328c5eb865b17a52f6e12e862b13da2f3c3f28017046e328c5eb820b07b60f441eb858b17a601bc184868b0c361b643644bd397a64dfc6724bd384d209b46834bcf808a35324f6cca313da2f8c62d8bda93db27b49bd8cc693db09e413a8d06892f32d45f989ed092e4ea46654bcb8c1e1a9a24bc49704ba0bcc4f693a7179d125e12e93a704ba4e14178858f0b0a15f42c58bcb187a2f4c61e849709be3a0a5e5c25d270a0bc44f682791796125c62284df1a4d2f2e4f6827905e22f2a5e9c4e522312f3e66c82791a5d2f2e9b88d2293db09745ef938519460bc45e585850b1627b45e980731fe20bcc5fc8bcf0a92125c26f8bee979f2f2c32d847b17d527b6651825d17be0bc45e589ed06de2ff24f6c25d17be328c1788bcb13da2f3c5fecfd717d733a45f54bcf84ba4e8c0b581d30792073c1e883d7072a1c6c1b28bcf17cf012c0b34bcf84ba2f7c9c28ca3089a124c24e938726dd27b65f381b502d60f241e8857d07ae162c5e781c513da0e5438d8bfd0a520d9c28d834b13c127b60b585850b163f5c5f5854b0a6a27b29d2c37b0a6e2dda9d1c04925e52f7e651825d274e2f7a5f9cbf3196934a66518bd697e7328c9d48bf3274634a25f9cbe7274a2fca9d4c25d274f01349794bdf99962f6c5ef826117cd33a617993a69997332c13c826d1985332e6748263199534a6694827d19954e8e14293a2a74f13945fc53a584f60a145ed53a397e609e4669539f831e070a9b8c4e51889353631b82dd04693146628937109ca3532651cca31932083403493529947328c12e826704c232549cf8c9ca74303cc07c87e4a73f00fc979c2d725e54d962939364a1c719648715397a72e1e120d8c26903620dcc912906904814e7631882950d0d4e6e0e981d5041a01dc015539984c602029cbc2050f2e3e34122824101ca17ec0bb876aa72b17240fa4c89991232b467c53938b4e0fdc39e53919f0610ca9c7cd13090e342a9c6cc5126e3137c26e8d4098a3163c2c2857d0b16313462884db189121c688b8870a45310b461c47df8fbe1932446c88d027d216e242885a995b06cc29a92288fcb1f949b8935519594e2e07d8302a6ab18d4020849f26a94e261e8933ca027404c9b653878d1618ac3524cada6e232b41069352a70b196c8884cada6ee4d6c656937119524e0e24a9218a6b3163c2c2857d0b1630841639118a6a7074c0ea8041005532b61e483db26b20b7c6569371193a30449bb938526a6074c0ea8041005611fc9c38c95058e027c9c1538792420b1c64a53858fca1a2c1e483db26b20b7c9b9538383a60754481802aa7030d2454e5371a6e204429bfc27f19d14df62f98244a6f309fc6944c4199f233b42728c40a6e307540e983c907b64dc49bc87e4a6f709d413f8ccaa6f31334355537787b60f441825375806600bc60953738c561a9a992c04926494dc680d82de98570b1c61551fd8506163c2c2857d0b1644646a0862323fa19048cc53698c6a4da28fac05723e94dbe5f58bf909b62fba9b6c27723f94dae025909ea6d31334043536780ae11ba9b2c36102cd4d8e345906aa6c318d49aa535f84560b7a9aac4cd08c14d3e02b8279269d4d46136934f837a020a9a6c6fd26a21b229a3c60f0d5924961ba8aaa8fcb327465a892500821f923bdc62704ee1914241877aa43b029c05e47e58fca2f5a8e8c47d0ce91f963f28c109a2f194c8e84d0f80ae187c1418487243930ae61591fc99ab015460cc64723a12f1e242848b1a6d1f960e981d50fca2f1c80d807b05352f1e3f282cb00f60f241ed82e526b24d5455347e58fca0bfc03d81068fcb24943f28bc704ea09fc0268cca978f1f944928bc71832316e1398be6978f010449247e5924a1f9462d8041178d1f8680687e098b70b2c18987e1201a086c60cc04d0082) (ReplayFast.packedGroup 6 0x1b6481f50378e0a40da90fc3350055484636f8726a41b1b7c3915209849a03c418351f3860a47cc18451fd856a0c3274bced11d06099474b4e079c12381c1328e12a3073ebc8c183e0a3eb01148da51f380de096a8f8cfa9086d475e9518382a3ab0cdc1f041ef82f607ba833d06706d5472e9c89040a3573e0c21751a1808e11928cfc025034946362ea84270ea9462e0ae81eaa2ff1ae430d4c7b8b6231ea159c2b323a9457e2048faaa28b203421951438b8607d2886c40b03e943be0b581c2a1d31ef460850e788460c32867c045233d33662008cd8a13705ec846c5c303e541f611382a49ef30abc7bc506f8c361c2c12b8392a0cf0f54173470b8e021c2c30d503b80be48427fdc40f24e93f7e01c920c827f00e409f44a3894645122bec6530af915ae144856a836301540d840af839e02ba7e3c3eb268135661f992d49a9b01549a84d41890a4d3a69dc3ed25b534de13b921e890319142404d2f8516472a639c6e118e5308620c8c209a5319048ba43d78c520f5a693c42125f9348e2e4927a9a370fbc9394d1787fe4a32689c48f2315085e01c82169a1718bc8eb4d0780c246aa02dc05b04891f6622587d88a13112c284433184120cc23b6c2070ed90ab610382ac993b0c5464e4c9987e6326262dc5c918b531262088c4897f30fdc5fc4cff851e4e1267cc063244533ce18e8fc699e3167c96445458cbe1512676c067244d33a61fa92de99cb100c9214cd98b6249a266ac26b221914fe030853e99a70ff40f34bdb8c6e2f6a3c5c6390f15333e02691a0999712848af488b80ee222a663c04d2135328e2098f81113a328a661c4192659328e2e48c5b03e61b9c0b5854c993b109435c824f1f8532662d29342992b169484c93429913173c2f54c838b4a10cc7d493429903403c87682de98f710e40f480ab1fc931de0ad81ea98e70ccc8464c5b88261d12628c3f70b4e1ea444881db25123e52627c59f02620fdc0ed4c4d8496425a624c5c124c131162e684210ea1310e2e48f81113a07cc1bb874498831b842944c3d81a24bd261ac0d3263d30be3838394984f10040f3488d814e00d44464c258b8605cc0f94c218646110260ed03b0e89306620e9232982717542138750982312a42ce8572981f15d42bf8c0b8dc24a92604c187083e0e425fec3ff044249bc9464bf98b4e07725f9c5b303d12fbe38190e697d7109c8a14bdf807e0a4c9794bdb808a0b7411c44d1898e13442c843858c664d8a1c1c38507720e0a5ebc5c71ff607c25e3c0330c46220a09fc51b069a04fa485c0552319212631b82db04691e2e025917e8afb210486791c28ad701a43329206892f197c35d43d7869a08721e8c01708ed091e35d870524ed05e61b98246807705e45eb803b00ca4e8201dc03b03a607541e8938900550f461ed83d100d20c0a101c06900ca0c0a01dc01700761f920bcccb50afa080c1eb817914b62f1a1ebc57d07b60f449cd83d710921f921ebc90b040715f40bc83db07a20f5c101939b239a0c0a1ebc3d70407080c65443d787ae05e48778cb487af125c2be82030fca0f5c0278d37273601d40388bde87af1f942be83db07a20f5c9cd884887af1f94027820302f2125c65a8c2117b600bc04087851f1a013c6a0864d19da01bc9c64203993a15f40bc8497196a074c0e7805707ae00bc0188a5b0406302c6128c1d037a02143c2878b20aa1fec86b8c350cae15ac0b3833f09b630bc83e9229076515ae0bc820307ae00bc02b8497183a06f4042878520aa435c61a86570f16400c7c68cb50afa296c61287e50a2a15ac2b785350bbe303c61c806d00e641f45f5420387ae00cc64a8cb50afa073c0ea82028b1f135406e43d78afa05e465a8a5b07ae119c2be937718a208340e981d50b1d0f5e1eb8cb502f218ac34586a509aa32d21ebc7e5196a05e42be8bef07ae01b403780230c561954345861b00ae125c040878520aa3e3435d922318ee14fc37e8cfe87af0f6c1e883030fca008c31586550d16186c1eb858b17e61b2436c920920de1a9a5f9c0230c5619548744bef892e0f6c1e8830900ae02043c290551f1a1f94037806d17de11bc5f9864d0a6a31da5f9c7e500de01b46444bef8c96194c67c4beb88ce488c6204bdb804618ac34586550c361aec2c283d107ae162c9a64a5b893a4d822bec017008e1f920bcc57d02f2242e65a847d21d915f62be8cb0909301c41814789837202122bec179008e05e465a84d50afa4e6c3c48179092e073c0ea80dd0576212442387c70f1a020402a8c98909332d40ea81cf01ba0b749cd849719aa330a3c4c179092e32d40e781d5005a1e2426a80dd057641922bec1790afa32d426a8cb50f2f1a2c31a86a48f13073c0ea87888afb05e49bb820d12161e5c6a08641092e32d40e981d5008e00ac2be804f23e51e5e24b8cb5039e075402b80810f0e40343cb80471092135442382bb01b91e5e24b8cb509ca136c8fa804709aa073c0ea879701ba03dc16e8e829217083465a81d303aa00b401988490afa13943cb858f80de00aa2bec58f039e16142be858b03aa080c88c4849839e07541018cd88f2f073c0ea820318791e260168033198e080e26a82dd01b905e65f58cb502f22fbc24287971a7505e60bc87e500de2fac027849704061e246108ced005e30623c4c4970fca013c5f5817900de)))) (q (q (ReplayFast.packedGroup 6 0xd4e194835281b303640f24187830e070a9bbc3eb0e79144637f85110a911b1e33186c6989b1edc3f9832907424eca1a1c41d0496104c2e48c4d26ee0e4a167c8910e721f6c3b98343059d52be3868724887f0ff421f54ad8d563ba4a10d421163d47c61d591f11a3552ae1ce91aaa95351343da54479cfe3e7ea238f9ea94f0b7c34594a58c6e1a921a9c3ef06a6510aa51c705218d528605982dea93f1a4c17152a387de04bc9518d1aa93b1c548634fcd87de510c7e69302a9373ee440454998eae497aa13c413284d525e19d8392a92b0c54125841d1efd524e1948350a9230c54125841d1f85505e2069416a91f14a436e8460a91b51f43a3548b8c26185c35d54899f0222747fe54878da6167c09a9270a90b1ac43a154659f3e3e540939464a9071b9ca275481a8863eec678547d87ee51f2a3fc3ab27de346aa3ec8a111524516a269144a8f7082c106829c86a704e41a9547982ea4222a3bc339072951d62428653110951ce1ce8ea2a8e3170c5e0546fa66227429d4c421275151b632c861aa8d70f141ca53f3883e4fcaa34c6850545518ea318c18a8cf1d8c3a854658d963e129a4c23b2691518e1ea8c4ca89b0fdca26546186723132844c4110dde42246244137825604dc3bc545f84aa0c0aa2ec3890605516e19d94598dae4202a2bc2eb226d51567c0889d246a0f547fe5453855e3ee445087b51ff951463738728a89f1b2c392544d8f5222447cf944b86963e52981c1392605512636e86d722fd511e1a68f94a88b1b74395544387de168409c81daa883169c09c92d8a87f2024a1ec40908653ee61fb85a70f5222447dc4ffd88263ff284dc40f21353ee65fc8fb90e7950ee32b8716a8731ea40ed5437809a4692951c7ab0fd60d3a5b0c17b0b860e0495181f2965750dc59583a916c150de1cf83a3166d0d4e7e68352a86b1b7430d473f8b4e0fdc39f8bf8808b01140218362a7f74fec403543387ce0b3a8bfc6b722fd0b461f382d0a863005c0b0542f8822310c3d3542d8b92104c0f9542b8826310a9cac413272919de7c6847d0ced20162008804a427505401f8362900b053c90992f4897712ec4028570a853068c729542788663e0c9d854258cba47f40155423837a3752a10c69d1765507e15a80c922814a0e3659282a4f71b8493d541d8c6218b41b452d18d62037c1834197832e4b42a0dc6330d4d08be0ac822f06d150660398306a82f4dfc3a35279a5f6104c2e49278a82b0d8c9ff8234a82718dc35346d986661b7c36c906e8df71cc437d5411913a504435892faa823103c0e68f81113a4e541bc80df0ffe0a9c184540f832e0644015540da81601cc18143798822172462d837903e5475639791d4a8170c2418194098cc2096a80cc5af2031501e2898590a80b0f9c21a5403866610849b45401841608441b253b5883e4ed20aec6e10b620572909d3ff24260d8a91ac5c908263e0444e9234a5df108497753ff86c618ec1b353fd883e0e4a0aec15d1f090f063dd83c0a7f7227462d53f9881a1d6c21a53f78ba60802978c41b0ec64bc27cecf9d08694fd67ce8f94a7e7174c0cd82008e7f1ec439f53f19b56367413d8dac9d333a646c68e9304e23ada9f7cfa908654fb6157831505c14fa62d093e89fdf019c7f7486590de21929f5c5a107d24fa609881daa7cf062c96842dd87fe0d8416e81ea887f106421f53e58b92104c199839327ba4dde373816b26ed4f8e13f828304d23c729f0c3f71f3d48ce28886ff0db248ca9efcff123194dd620985c926ea4bea7bfc4131efd4d861fb9360a7bb0ccc1c8473f91361cfa9edc1fd00da07fa9ecc88f113a31229ebd3d517d20a045fa53d597ca34241428d14a7a70f5416f4dd19ba236c29a6c12726994f463dd88a718b54f3e2e18413189205ec9ba53cda79a09e41368e7aa79b36241308d869d333a64137826d1b253a6674c82851b110d5e1ab83e0a797049c0e24f219e4236c413c8efaa7931d1462888a0a78f0ccc9e2c70707254f0e03381a4a3af08ec8eb4f7f855e0c0c7e180df0d623dfc9ca53c1883210ea9dfc309060619849dec06904b53dfe7bf92faa7771c1c60953b98ed23b029dbc4231f414ed6386819b07294ece0b88380a31716c48c553b18b9241029d7c5a3096a1cf26e8cda704ca37429cbc33326b23e8c3979396a75b10241d28432a55b16bc95653ab87d61cea9d4c7150ea94e863738c5aa72f0ccc7d1841d0e6241ba9c7c6e1271b055c1b453898cba1c5a9c3c24b07254e16342872aa6ff4514454537b9fae153a9bcc18d08e2153a9bbcc5b26eb3dfc0f9523598b648d40f953718422487a9a8c40d26a13ff697d8ffd27294dbe7dd8bf8a6d31c1c0b58394a6c322443d485a717f21cf4059935b8d2646ea95bc575256d4d661ff822d0dbe0d929a8c88f1136310c8a25133830a44ca9a7d2891f3d4d3611693438dbe0da29a0c17f25354bf628590aca5bf02cc81352db8b4e1cf296ac8910e794b260e983351f4144c62d383f72592076a078c0f122614b267dd8f949f2317547c852a5828e0564015528d8b8e4102944cfa9086949ee6678368a4eb3e0c0fa52738a0e30428dac685236949be1ea83c707b6460a934c3d5078e0d92930c1430055490e0ba8e52a4670cdc36452118cfe4842914c36506ce489e0248234a44726ac30d503f866e) (ReplayFast.packedGroup 6 0x18a4164813f04310016317847d07ae01042318515199612cc9aa8f5d052e0a6438e871b2386001412e842b1e623c6c77d8f2f069218a4196442b87ae3d7414b871d085600dc747442b87ae3d7438e871b238609742158ef123b21efc7c68cf91d9d10ae7ae82970e3a3a3a1ebc3d70e3a121476743d78e3a366a003c05b243a1e4c3e74005a3ca097423e829120660a3c7858f65000e012c231846114b614542598005037a366a002c3d7006647643e187c70f261e34002805700fd00160198f451bf60b1c002807e87af0d243148db71ade3754196c21b058e04fe3e187c510de21ec36a85fd0d3d001eab68e4d000e35dc6b7803507ae407c3e2813f235d001e019800723b104fe20487c510f61e7c3df862904761b9c0038c031b6e35dc6b7842b0a3604fc16386d50016045419685fd070e1fc43b68772800f1f1c3c687c50f3e35047a28e49027e001c7ef4f659bae12147b24f5d88fa373631786570d0d37266e4848509163d726e4cdcd08fe3722ab6c1bd037635da785cda7090a3c2a790cf2104da09846d34e4d868e0d24726490f8956135a486c90d121e0e74483556b9f0a11ca8fac29523e94e660199398aad30b54667556780aa09a404051f585aa47d2419c8330a8141ce3299072a3871c747604e279e96139471345f98daa17e48e155659cfe3a4c1318d8caac7109c0fe5561a5123dca7bbc40d0b823ddc9fc555f8f524f82aaec5ab25b9556e1d183a513a555662d585eaaaaf3ea49f055558aaa2d4aa75c5bb29d64b2aa58d4b116ad554e58c869d1755527ea4f8b569b47554c6d18dbf04c236baaa9d55304f209b477c55539e06098c78f55519b2a06f475c554f93fe280c2af89f6983b16ec60e488b91161c347eb5431804250c2aa6c5a91f091a3631a86a50e621a32aa5d3e12a93436c0f955479a36436c6125479865251e2940c333250155161ce8430aa8710943a7423387de076a0fbc41303ed08c61188233002e181c12d4bc784fa2f1a6a0c0331a8107be20781eea68305149a04c73880231ca644c5a919110f5e01c83d698430fec610533b87de4cea2a2c0750a8955061ed803b0d260f2417247cb80c61f2a949c40325252afe0b58abea30b01b48c2553f88aa4594015553187d254c2793c27704be3c9aa9ec9b50ab6288a012c02501b949d6370845524ea14a2a9dd14b06c554e61fa873a804b00940b05537831e440aa9ad3510ae14b561f592d4aa67007c00b80dcaa634fbc0ee51b9828646e2a97c5bb0b7a16dc54a552d8c721192a95cfbb0ae154a62058c24aa4f01cc84a4f7d98a22fe41ea8f7ca0af102c82b5525909a17825c1c55317051ece3d985e0aa47199c30d5521808e118279bc4d51e6d547e7f8854885730ae43484f199e32117aa8ec5bb0981546e1f484c088f3181c23c55198b0e15e429454eba9d6229a60ecc1d0bc1545e1e683c306c9545602a8888aa271034260411f823e0582a85c20b2a154f5e206903ca7ab4f5c9ea507787f241da8f9c3d5066647caa0ac01b066a052ca0a518b8802462a8b2c50f22c9544628781a8a7e30cdc9f84c8387e6320aa87c1bd13994f5e9eb827f050634aa6dad2a5087136b66d68db4aa1b0fa40ee550b841e0b829fcc3eb27f15426349803aa373144c8dc5343a01e11743b89342aa0f18b43188364aa0b18bc23155038822421e8438386aa0310347ce4f19809a3c6264ac3f3062232529f1c40102b2011c0f14dada7c636b46dec26b050236aa6d6d3e31b5a099c6de54ff88024dc41b3836504164a92a7ec1571edd468610591a08f0716f43c181f0a9f7033c0155165866a4592a7cc60d0c2e1ab2a7bc637228d46e619a91b8a68f181c9a354f5881610d2a79c6e306c94fc636d9080a4eb052c0155261a31a109c88a81fc8eab0f0c3aa51a1841a0a6a833c63508b93cde31a91a09e3b00f493080a28e23108438894968f671ecc0f94ef7881649d26d0cda11e023bdc132827d27e13c066d0828504de4fc277bcd9f04e23bd26d0cda11dee098413c93f09def3c741318dbc9b433c0477b826d1b413c661ff80470096419a6dacdb51e263c641428da89b6b3cdc6da826f1b653cde138826d1e6d049619a8143024953c6036806f27b953be1308e7ca9db10040e7921f9f5e487c1f054eb904217827cec3eb1f3a4eaa5f9c0d317e553a64488570a9cf16f420594e58bc21ecc0fa54e384d633e21bfc40906fd53869c881f4a9bf15dc0924e459b6606e4722519f803e467a7fec89d1f020abc18c841d1ff953762d88ce4a9b7510c86d909aa9b3008400b8166a86b1b5ca1a54d799323ea4a02529781364a5aa6ac40d08162a62a69c3c30ea1534617280492521533e7f181c8a93f2b7c1d68a02a5b70fdc3d4889117f24b6c059949ea99b142c65154cb9f6e1cf2803c18b04aa0e5a1c5c38b200d18ae31586330e4531362078c4ca993020c3e0904ea98f16c40f44b2b849644dc60c4ac196562b04559839d1591531606b814d03c5530e21393bb06160692a60c23900920722a5fc32916c3103c5b04a158396073450a40d98b66053406c5461830251827c5cf8b189152f63709280a97705ec84454b9831a01940e3545387f6105c18b945298ef16c420180d718ed52de0f5920505bd52d61fd922aa967174c8635455883a5152a58cadf042a2c7a9d9c41725c5)) (q (ReplayFast.packedGroup 6 0xcfc35e800f8daa21d443c88550f26003c05e4c9398fe11f409f8bf5286e47b464986210dc22ffa649cc7f17ea2fc4601820b0c7a14fc5f0847d0c7e31fc5fa8c9310da218c337826f17d1324e601865f17f6403c259813f199e0aec5f190f117ed31fe105863105ad090e0de91f8827f04fc121820b0c7a32ac29fc7310e5e548a09fc13f17b231fc29f4c8b8e621cb48924c7f84ba121c33a824318061994430905521ca32f2635c72f0e5a19941c78716981b2f6c0884bf189122fc2441c671222e559a428cc030cbe356c15d80550fbe3452121c2430a7f14fc65942d78e621cbca364243994a04fc33582a3048631fc428825d05ae220c30f862110de358a441c02f037a220a428cc0d0a4e338216bc13f0cd60a8c16b8c030c3e18846198d6305aa13549a342d784ba329409f866b0546090c63f8c0d05ae121c02b8c030c7e418a16bc487037a0b5c0178c1705aa4c9467e885118cf488443442d7837a324c44182d70c424c9467e4c0d84ba303462f803110de324a606c1bd090e015c601825d181a322c243803118ce43cc637865d09b631aa606c1bd19c6040c6064ce3890e015c6454ce1890e119c601863f0c7a0134335813f04ba1cbc23291ed0dca12941b084cf099a303464981bd1109324e67b81bd1923187c4414c0d805e00c46064c8f80da1f2a645d0c10ce931fe121813f17c2018c601863f04ba120c63f86748d3f01349b24243980618fc31e813f0cd60a8c652825d0e6216341ef85830af6082c34f8be117da1b1c600837510de2fdc44988611f1a090a34fc13f0cd60a8c34f8c8b10de34fa645c69f194a04fc33582a30c7a1cc42c683df0b0615ec10586c710de242e67b8ee700aa123c444469f84ba32944858c030b0618f4105857b0e6216341ef86c70c3e18fc34f8c8b19351a7e30f8d0100aa123c34f490b84ba33bc64788611f1a242a647cc030c7e224a645c86b20f1321602a8c7fa30e218263cc64722c521be398886e892f1cc4396849690df0b5ca0947d3a4421f4a3d1c75b1eed14fe33d8c02827f0a24149813f08fa31e429f924507b20f4c1c883dd0e5e160c39685890a96324a31dc4831a4914fe63c853f027e0a2414b825d0c7621bc23e848323da34946778c7f1a8e14dc3d18c650a4e1c9a63cc13f08fa31e488a863b85260a2414b87310e5e082c393863b0c36197c1ee83d3060931e609f8c070a7d30ee3848548980f120c6554c05a6aa358a29fc297196504fe14b853f180a04fc69e4c058a7e0a5c12e8c051f1a0a2467c8cf4827f0a5c14482930a7e09746028f8d1a5633d409f8c8507ba0f4c1829039187514fe6028f8d051209741e983d9180e0e4429f864718f21cbc2c1872d0b1231f46488c8f19c231fc2a580630e2e193432e8c8a99c3198c6014c9186ea090a63cc05f048914fe14483d907a6301c1c88293180a41541ee872f0e5a31e4648886f19de018429f846f1a0214ac649c7170cba0c12648cc07051231e467583d907a60e442c185891806198c680854d0a6e0ddc8b680a116c9301e603863f1805301e6028c07192209748c34c918512326a603cc0720720a24655806319353156692806319d530e65d184f31735301e1448c071872326a61dc2970e621cbc105865f25ae186a61ccca506ea32f2603c28904ba30147c682431935301614b825d10c219d46594c038e621cbc105863d0c3521de32f830490df19143238cee8ff334fc9aa8d388fef47b427d91fa8fe309ac031869e8f870b24827479f8eba4b2a3b6c3fd03c51a7e32390628bfb0f54a2e45f9881616f426045f787f63ee22bec75b27c9150e40484cb8f522244215c1691f290f4620d9466865b0b2413a94c8848f09842be424180ce00f4883413f86e6017c12040059eba1c74002813f048e11fc1968dc905223c92196d10b091647746d842479e520a448ee8dc8827f001438e8ed70e3a04fc23f8ece827f00147ae871b0e3a10ac123813f1aa633842458297180904fe38e871b000a04fc215824708fa44541e88f5d04ba470c3178657036a132c2458e83041647b4807851507ae0d2c1968e4a899704fc885871d0e360014215824708fa44541e88f5d04ba470c31786571b4e082c8f6900f0a2a0f5c1a58d77065b11cc37f8543065a186a1ebc37307621fdc1eb8f8d0bed10ae7b4848b2216375a123d1c30e3a001423e911507a20dcc7ae825d0c5e0d24314910b048e118c28a83d7036a0ec21ebc7f90fee21dc7c685f887a339e4245910b1b090cb62558524848f00b4025956d203d04fe002847d238618bc38d86570e3a0f2c39787311ada355430d848b08fe082c1069401180e35246718d05093644541a4870d19260dcc49b400588fa18bc32b8005239a04fc1e9872f07ba1cc4123861b041a0c3209fc32d000a473423e911523ca3d7412e91c30e36195c38e813f1ad6324462a81b523ba340c1e88c05053201ac3f243d186e600bc0d8901f1a424e74670413f88fa001409f800508fa195c1e8432d800a479438e832d23ba37c2196d1e50e3a470c23e8005222a376c0da8c390e3637fc61d8f5d04ba0dcc09f802d009a407c6f7413f827e18bc38d865708c6118426584c30a4a55aa09fc54324ed00168f28f5d04ba11f48e1862f0e361c741eb8041052e0a649aa8ccb08c612cc28a80051bfe37bc6fa8dfd0692) (q (ReplayFast.packedGroup 6 0x35bc2268ad0921735b469f48898a321e4c3358d6690f30fdc7d593928e6f33dc1378d2c8d8f12548a445198f261b1c277813f199e0aec601863d05aa160c2c4855123f631a428c86650a9221e456d90650e6d21e631e85190f2613bc8fd8c690e621cbc83588791a3a0a0469848798c7a1b1c2a8879309de47ec63484db1baa3432428c5e90ed11cde68685331a3d146627791fb18d20f741e983050b0618f436385510b12300c32e854909de47ec63487930cd604fc39b851910f2481439347378b0618f436385510b12300c32e854909de47ec6348793027e0b5442888888a33160c31e86c70aa216242a484ef23f631a43c9866b0fe204fc16a83d307b2146428d83930e521d5c39b88899a1a34246738c371a3d1cde3968d8515b62b0c5718c491f6e1cda43ccc6518c231bc62f853304d62b6a43bc6bd21ae41fc36a485195ae2edc1358d5d19dd1e4e3638793094232ca3c9c6c710f213bc601813f286e013416a83d307b247b465e87931a7a349432b865b1a8e0e4c677837516cd1e4e6208157014601946bb8c528d8f1e4c601863d04162224363887717d91b1e3c98c030d8e199c65546c791121e4c09f8ccf0576300c36388511a7a34346928cef0caa09fc02a87df1a851b1e44487930fe2300c31f82d5027e19ac9ea890b179e1b1c6118d0d19de00bc6d846c78cd6300c31f863d05aa1cc42c683df0b0615ec10586c7182e090c6848db119d5242e09f8ccf0576300c69f8d1919ee197c02a87df1ac122263c987f10c7a04fc398858d07be160c2bd820b274e34fc5fb8d2d18fe14fc363890b1aad1e4e3f884ef180604fc2338793197a4e9c6b6865509491e4e23384ef18061e4c32d84a527aa04fc16a8ad08f27300c44487931a2a19546ed479385aa300c4448c1f0fe218fc09f87930caa19746ab8cf5179e305c6d8479397ca18f409f82d50e621cbc105826909b6356c3c98ad0983f2fd432a8df0911322246f8866b0fe204fc16a80571bde459c040802f18622f3c6b64be589b633ea444c66b0fe2300c09f82d50cba2f9402b8def111233dc5e78c1723ed22263358def00ae300c32e87f11112327c16a8c1f2acd222633582d5027e305c5e78ee7111234b260fc2d522cd305e16a802f182d2f96601865d05aa2f84600806311122fa23f8cc030c7a082c6818c1f189621dc3f88bec90ef0f741e9853f10ed1fc660f82d51a0637d46258bf50c3e2f946fd87f117c137ee6818c4b0c7a1cc4397906b1be1312e09f8ccf0d260f741e58c1f05ca312c0798d76989704fc667869307ba0f2c60f82e5189603cc6294c4b827e333c34983dd0796307c1728dfb1896350a6fdc13f199e12546fd4c4b983e1a4c09f8ccf07ba0f2c1728dff092a312a6ffc13f1bfb333c6fdc0d5201d37d609f8ccf0d260f741e58c1f05ca340c6018c7f0caa37d406a8cca98a713746294c1f9a0613bc6018cbd183e128463f86551beb2fb46f8c4db17f5307e2778c6923f604fcab48cbd286e0f742c6857b0b12082c60f84a501f2023405892749acf04fc8129436986f09bc8794c1f89de31a48fd813f286e18f4398858d07be160c2bd820b0d8e409260bcc29182e30dca8a8c1e9a0701ec277813f199e0aec6018df11a0621446b384a51be9359e32a86570cb6359c6fe8dfb09b634326fdc0551bf537f626d8cee9bf709a43ef4d678b0616242a48d1d1a86359c67d82690a662b6a6afc1bd10b9340e277813f197a37c4601863d041619e403d87310b1a0f7c2c1857b094a14fc3638d031abd37c603d84ef0b0615ec3358df50bd237c26fac2d5027e32f49ea8ad09be319ac09f8ccf1be255a46f78adf09e6035456a4df18b06082c31e857b0e6216341ef807b09de19ac25286c70d2604fca1b84d7204a47ea6f7c07b27a9376e26d8d1c910709c43238882989703cc26f8c4a90cb34a443290f09a0b34941e983d90cae196c6a38d0519dd375e1428ad09bab0a046924db7a2260c126d8c26900aa473cab34da7993e36161358c9a9aef1cc41ee83d30e5a1aec33083029adf1cc4a524d6d89b63582618c4db186135ae64d826f194935762998d009aab06d440a4d21a14e34826a9c66504da33d26a4c057006206dc0414d21959a1d645644d05872609b48284d0399ea1b9c1e983d91a560e4c1368375158521be5fb886f17c9338e696828517ed3386136907897b30f741e58ce08f2719e430d42d585aa1e4c655848517b131062bd858918813386080810505c932f6634900e85ab18f46818bdf197a00fc23e813f0b1a15ec11a82d519c1314e26d8c52997b32f40328069020a0f4c6714d03997a0f4c032806919c70f741814cbd88fa04fc01f80a30af61624a1b8c0b23d9324e244847f1a791e4e23e858d0af61e4c6498cbd17be041407f8ce189ae403a65ec13f07a6082c667863d180614fc32f8fc290f331fc659479398fe11f409f87310b1a0f7c2c1857b0416123c31e9437201e14fc3638cf51abe21449d38c691aae1e4c31288791ab9214663f820b0c7a14fc67a813f199e3454134885098d304fc2c6857b274e55a426b4793891e31fc601865f1ab6160c105857b0e6216341ef863d0d8e357c29f8cf50c7e04fc66782bb08fa47b4807943717c644e46ab8c290d1221e43c98d5c90f30cfc09f920518d234ac0dc885c8f2700bc10285150966) (ReplayFast.packedGroup 6 0x306c6668cdd0696317260dcc6d06920d346314c15827e30546648c1b059a346283ac65b05224ef2832c67b221d418e09f8cdf068e31ba428c067014604141928850851b0a348e34fa99f524fe2828c0552731413e12b86ba9a9704fc311862119b92fc62478bf0992753a44044c2d992630b2688c57b0b124532616cd111a95305609f8c2d182a335a616c2c9058e30b280fc13f07ba0f2c16f90ed1b613fde09f8c96982b0b2c60a4fdf8c7214fa7e7d07508ed07561d58d6e808b107415783331f464b240ea9541008a00aca78945e9f770fdc05d92ec9f6f0f541e383629f57013466791bb234930ae13b8c2a9eef0314a7d4f75819642e27b4c02b0182057a7b2c31116253d7631b93629e9b006c85d4f4589ea2e6a79fc71122fd36f61418dbc9e6b0ea418884369e630c3ca2a4f2f855e3bfa796c0ef26613ca619992349e4b201c9ab4f1b81de108c785c2af06320c2267ac3e51e151e7e7c0889d1ee233d43cf4f0b875610ca77fc42324a13bf62e98bfa90df0fa44374ed39d6a06dc71c4e119c223b4c2728ec2882b10548e94ef5882e0c5c7e14ef181a20b7a3d9c1710f6539e63ac85709c9b104c6124e4b9ba2098c13e8f2c9c93378c74082cd1d8d37fea448ff69bf7106c3a74d11827e3a0c1648d109b630f746d84df589be3b226f9c42d1d7137c677a8efd04d2367a6f7c75d27ad376e8d595289baf21347ba4bfb81de2fea6ead4cb25f536c609f82e09b0b0fcc16581dc9aef0ff421d4d6faa523e0c9ab4d6d8b360fa42fc4d678b320fac2fc481588d620526b0c41b0ec64b8a6aed4c32ac5356e3af93aa9ab313cc2f04657884e0c2a291c6570a45355e09f91a69aab03bc8b54d53842a0c4477e4d4782e238ba69ec5c7039a141c87495289a570fe495c4d1f884e4cb268ec5b3261130be1998421185d1f5e1f887d719e1345604e81c89a073ea40ed4cfb87d64eb267bc0df03e133d60b586e70a9d339e4478cf099c74f34ab24cbd8d3a3562657c89119e1327e21093c6991f02749824c858ed21c9263fc16b1ee131e62dd879e98d30a5c11b4c618a023e5a62ac3171f9d314e28085ee9897172c2a44c419e7e3bfc1668df2986f0a5c3434c318b5a17aa3e1c6270f8530a6211932c983f17442c84bfd86422ff23d9c5bd081e1eca60bc5b910052fee21181fe97eb136c775481390264f825f2d52b19312f6610382090ee52f3e71c81bb1d692f3618f923a96cb0ccc628490b8642088417148898f52224443bd3e10a363e52220c3f9088121be206843290cb0fdc3d48891275e2fe2409cfbb27251ff6365812722611fde9b79392865b189c19647f18fe2395429b8ecc8fe314d42998e5c8f1f137470c465784ee195a3bac7751da2120c7614775891211fc76247378d1a3aa413d8ea28d1b09dc1398eb68caf148c13d8f348a473d341398f468a331284317884e8767188c13b848085ab1334319845d0a46147c34685e30a050816026813f27364d1209fc519195e1dd409f849105a904fe09f9437040a133437091fa85ab1fc439b8657076604fca1b8205240a300c66782bb0c7a0b54398872f0b06162437091fb096630ec3c78ce3050a09bc30f8be120d621945fd478f95ae2b6c2ab8553039227423bac205027e1e3ca1b47378e6e47b424e8cb28e6f04fca1b86e10409195e09f8205240a300c16a8c630fe22fa439b81b91a5631fc32b865b093a341469a8c5523da14543ba47f1827e333c9aa8bd88e6f04fca1b82050e6e3494248878f8dc247b239bc13f040a48146318be9006206e431e82d50e621cbc02b87371a6a43943ba8819102e14543c7886923f6344c04184cd19d6338c8358d291a611cde09f8205240a318c60182d50cca33ac689827122cd0ece09f9437040a1b843fb4205980618fc16a820523da47ec24f849d099e0ecc6958bf5185206f40178793110a33d21d9c13f199e08148fd84cf07ba0f2c26682e5061e47b4259849d093e0aec60182d507662fa4437873704de2f843c9c6650e4d1cde5ff86210c7e458c39388630cba21b48788bfa87670b5460182050fee47b424e91fb099a04fc39b8285286e0cfc39681bd0e561da421483b324421ff239bcd2d0f261c9a102cc030c7e04fca1b833f05aa1454102849f093a124439b8be91a5634cc692862100ae21dc69a866519d609c46428c788f2718fc32e86651a6233ac694827119091cde1028491093a127c1e5813f286e0f641b3814b02ae1454601863f05aa1cdc32e866519661e4c5ff8bed17f62f843108d5504de13945ea8c8f17991e4e14281bd13a51cde102849d1acd081609f94370796300c31e8ccf05aa0f744f6913905ca041410287930e6e409409f8ccf13da0f741e5863d22720b9408282d51bae300c332813f05aa2f841378ad08e6f04143c98be9204a199439b8cea840b04fc1e58ccf13da0f7431e913905ca041428a8c030c7e0b5463f86550cae196c3f88be91a4a34b46988d3519d6111c34490e5040a204c69986250d7a437a3f8c3d907a6195c32d839311121fc456848898b0616242a48be118022fb41ba853316c91fc632d86571a0a09b402b8d01037a1dd23c9c3cb07b20d9c0ab8d2b17ea06f44e68d5320491cde1388ad08a331e4c3f88c03027e222433285190e6e4e9c6d345198a3204fc4448c030cba198c3f882d51216))))) (q (q (q (ReplayFast.packedGroup 6 0x160c2bd911905aa0834398872f0a922b3c3938639049e186a1b9c17904a616242c6813f0b0615ec88c82d505ae0a8433583cb07b20dcc3738549167e54ec393437382f2094c2c4858d027e160c2bd911905aa0b5c32284470542083411d87310e5e0f2c39683d919be199430d90c50c3a18d41b2909d19ae24f45568b45167e21842e2854b0e1a05ac59293ed08222b9c8438697065e215216ac13f0a5614cc29a8cdf18d631d2129c2d702f20a84106813f0e621cbc1e585830e5a0f642c4862305aa18e48a5861b06c618fc33286730a92218c8068373155a2d1459f821d04a600e459286ef18dd0dce0bc82a10e5e1cc410682d50c72186c8a585890b0619942a48373092e14cc1278ace892f34941a38c6486e7418c69a42d585ae05e4106866b0e621cbc16a86350f26186a16ac2d70c4605e4150866b05aa34b469f8d630c8a42741a4886310c2403482a8727043a21040008c8708de14ac63542d5827e0f641e5836505ae188c0bc82a105aa24fc60d8645213a012c431886110d2403482a878d04362104652820d069235046198c8d17fe01cc08d81bf1ed10b5609f83d907960d945a182a185ae05e416a82a10d9604fc1ec83cb06ca1884247848309123fcc668895717da34e413d93551a7e0dcc6a186411126218c806821b0432308c16480ff1a190dce09f8cd105e6343480f82c915dd0b567f9863a85430834150863b1fbe34ca150c48f05420834241848906e60b5424b86390a7e1fe224bcc051a9d0dce241820d06e614fc31c84971ac90dce398872f1a8a350c31c906a85ab120c09f86411fe63514668914b04f63194449901120990a861068bff09063f7c5f6417985ae19ac660813f07ba0f7c1e583d91ad605e4150856917e21f143fd8373091e2f745ff863922960b5489c836317a22fdc5e482e7068e0b3454e47fb891e2fa23e2c48f17c10dce09f83d907961b2c1b2866b054235ac1e9848f17ba0d24241885d17da44541c88bd506e62aaa2b4c2d70cd604fc0bc82a11ad62b421ccc80d048f0e74a1e417985ae19ac660813f02f2369c14e8ad107a60f641238391027e19ac14e8da70b0616242b483990c8749142a543998732301a2b4c66b0e4e16242c1854d0082407c335813f0e620f2c1ec914b28360d8c68891490c7615a460a84cf185915a63968a9f15522a8c54e86ef20c5091e09f866b053a09041e5858307a615ec39680411a2210ec94f876882f30b5c66085830af61cb41238ff70c462aec0bc88510e321fec6808ceb18be190c82681bb0f8a40348d6900310c610a402086390ce61da423184830bb21454677886b0ad11fee652857b0e5a160c0bc88511fee2aec62c86470c4641340dd83470f8a40343fd88630762485c1ba84890e3235449aa88931dcd05e664d8ff71576329463886230b06162402f881102f21f34241900d209a1c642a6914b22923192435c52b2459091e16b8cc1027e160c2bd872d1a96091c6668cc504de191c5698c1b10a231d4435881095a704fc6668cc504de2b4c63a81b506e642da569c13f19ba0f641e583650cd616342c1857b0e5a1624428852918ba146c59e84830e4e445488c424785ae19ac66085830af61cb4123885118361c9c88a8ad290a300f40df885095a70b5c6608247027e0f641e58365168604fc1ec83cb06ca0f742c1857b0e5a16242448483008234e46a2885126aa06fc69f85291a223194267851b18460b9c575424785ae091c035866b22561c9a123c24705ad2aee13d826519d5091e6038cab194a326c1238c7092af120c49fcd450692349216bccb318c6330416b858d0af6332c49f810501fe135a49fc5830af618bc02087310e5a1a9c52d85e906461da23e0caef0d3a2d2a16bccb31982318c09f83cb07b20b5c5f48bdd0f82373438f836517fe0d2442e865b124b18bc343485d980204fc5ee8be907a60f645f0839304c224923e0c28f0f821c7c5ff47c197c204fc5ee8be90e621cbc1e583d307b21b2c1a483650f821c7460047c18dce0dd41c9893720c90b5e6598c6319822aec147825d0f820b5c09f83dd07a6122c2428e8319a2473424b830c85af04fc6628ccd0b1a160c2bd85890c5e0b5c88c90f30e3a337a16bc13f198a33341e983d90e3a0b5c1c98cdf06ea255a3e0ccb318c6330455d828f04ba00cc5698c970e3a338442e8d350f82340242ec0331a0a1c74670813f07b20f2c1b28ca5037a24fc1a4885c99c334cc67e8d691a9a41a4670493f99fa0d2449f862f05ad341665280331a0a351467787c1a3b21f046a64d058066015c6a087870f0a403482a91d921ae1c746b44c9799661c7c6604ad395a632cc55d86810e5e19643988fce957704fc64b8dcd006618bc87186870cb62b4c55d827904c633aa569c48519552aee1ec83d30cb60e4c2c485830a921cb45698d05159e2aec3778d351a0232e60de947498c732cc631862f0e5e1cc465c8d190c261a1a68cc72f0e6232e430d865b07ba0f4c6db4cb9a3424192631ccb3198204fc1e583d918c61c7c1b24c639966330463183d3079610ec2c1857b0e5a1da42f491e5203e4d5460a8aee98db0e94a134c63867e1c7c60d803d07961c7463181bf213e2fcc6654c638e3e0f4c1ec839520ea04fc6368c63192d31b62c485830a9a0f641e9839518fa33ac9d28d3498c70d2465c4c1b827e) (ReplayFast.packedGroup 6 0x2f562068d5516f921ae3fc8b7b0ff616e4404880b112220842b8871316da13d443544a791162f445b9918b165a2bac5b183ab07ca16c43fd81d516ee129c7604bd391162f44a638b7297a31fe42b08b7a9793108c07781f89117222c53d87fb0ff22dec5758b630b722f240688afb07ce034c6aa8b6d16fa165c279951297930c3c4458a7b08461fe45bd8aeb16c6258c06880d31aaa03bc5fd8afb16da2df40fc85750622165c2798ac31bde1ac41849209078e3dd408d84389547165c205875f0d3a2aaa445caeb16c6222c2d98b6d01a22bec34e8aa291171fe45bd8aeb16c633943af80d316da2bec4458b25a9d22132445c7f916f6165c2de8d588ff71fe45bd8aeb0ebe2d8a381c7030d72550a3fcc5ad0ff24b745be47f98b5a2c944f78aeb16c61d043fd888b16ee1fe492b8a7a91172bac5b185ad164a1fec5e4929515f6172c85884ff16da15c444b881f1116129c5b947fb8bd6173c2e587fa964b2c945e4c75715d62d8c3d0875b16f92c9694a8afb164a2dcc98f8c3501662db42d185710d3a12a45a2c897103e12fa59ec7610f412c967cd8b2d252a2bec2d68cf1112e207c592888b0b9e29ea592c5ad252a2bec7cd8b2d19e2225c40f8b3d16ee141c44a8831111e1b4c2cf8b2516da3474093851c967b172c4454b258b8e073428392c495d70ff497b4ae78d3a3ba2569c75727652b3e0738f86957707fc9ed8c7a955b106497f47138b321782387c7130e1e186a555c3eb255e10d2554c75d19e92a8e2c985ad0b662dec5b684f30b721d7c1f58bd2953b0abc54e4a9f855e3c2c18c8a9d86063eb47ae82de92af255c9908b7692af1e84520840b0b9a17ac2d58b6d0b522dcc1fb81cb0b26170ca94850703e627bc0b58c110f6244bc0ed493f87d2340c437493d8f522244a324893824e557a446d36b0a51222e2cf85e909de13fc5b684a9103b1a7425b47af87ca0eac2198735995e2022253c4290a16129c4f7815125fa1c6436e90af14f61cd43b484c9113e479c85847358a1617443b0888d0a9a2dec447816b09873e047b844a782ba2cb41d5850b12c6129c5be85d10ec21c144468b7b0a9a1524447816b00ea3e047b88a7b231a197ca24847709261c9a253c50b039e0fac21487570e8210343b484330b96201c4048ca3112229ec89e8ca50b22129c36593ab0b46130c5b644a7839e172c2858ca50b22129c27783eb08662024448881d1d7a222c2618eb916da1cd42b884b915f602cc3d7488d8a16073c4b1872d0ba21d8438285910a9a15245bd80750b32356c3658f850e4e056c7f284ad2391222e2e583eb08662024448869310f21cf452085a30b3e073c5b68b730a16113402784d090d711345b3474d8ba21d323fdca7b13de2ddc0b987fa90bb10341f285a70eb651fa42cc5cf20963e1c0fe47fb8b92104c0f987b50f521fec5b9855727d62ddc52088518b9630c23fdc5c9082607cc3dd88a71f02201c3ad83eb18b610cc37383ab0e4a1b8459647f996fa1d9c3fc855716e51fe63ab8b632a521eec4538c5b0dce0fac6b781d5075e2cb48128ac30d0a15745b347c58f5222449f08fa50e751efe28285288f4316b497c42d385a60b6c1f0479395961d6c5714775a3b21af43df887d0df1024604c809100551b6e134864c817b0b2c05e46c38156010c7c3467383fe18ee1e181e88c3b2b7c3af8aca8b1b183c19986110c0e41ba2bdc707188915a6038847486e33354834922486631b0c81686e4822f045c1b883310f4205f229fc7070e5114669f0888d17f113262e59134892f172c2858c3a87b306040c58f7686e7191c02a862304f200cc1b9912307b2020c1d09197242d0f66311909286e7191c311827920bd0ba602a921520a1044e8f6943702263e4c17485690226363c1b9900f0992130c761848b139a0f64088901d02110dce0de8eb285d3044c80784ad098647b4a1b82e902ae052c80d83731b1e1dd429f950f1d650dce80784c3099201c408442e9a3da403c2c394370dc221fa089d00f095612b426184c70992161c8f68515286e0cfc026863d0416125c1b980a300563c740d5811322ca46e443f922d0db6378c76387751d8a38dc30d80350c7e0ba48ba437380d2019c1b9806b1d2a3954763877510b23b1224bd00f0b0e47b42d7804d286e125c88584c909863b0c26380651c1e137c76485191f5514fe6c78ec5050a3aca1ecc23b201e130c2c3804d23da50dc31e83d90a7e3a642b48d8f04da3aca2b4d00f095650dc31e820b0cb2186c91984728a7f16bc24b837300d601941338ec31d8a383c752884f1be9125e60580a287b308ec256820b0cd609bc74c8373014600ac8b291b9245a3aca1b9c06b1d650b5e035912c85ab01248d442a1850e4d12129c03f18d105e6020845e809f013c12e82a102f2083416b866b0e621cbc16a87270cca3fc4445861b06e618d432283d904a631f46988d2d1082432c69443d98e5a3ef216ac20d0e621cbc31c853f20d60b541b9c13f1a4a09ec66842d5827e094c6668d3104ee342417884e5188d094e09f827b0502336c66482f109ca30fa027c1791fe60a840bc820d05ae19ac09f87310b1a1cbc2c1857b0b12094c88c864505aa0dcc1ec86650c36431430e8c1b213a012c430905510824d9c2378c7517ba013c02e838f023606fc61f80f11fd90f662c4858d027e)) (q (ReplayFast.packedGroup 6 0xe5a458d4a903e522be2e792be869b31bc1a6458f8e3e3ac21a6c8af003a00a410580271296057c1a68e8f1d62390c46c82c7059237ac2c78ee8869b22bc4a5947b12ba0d3239fc71f28f50d3601d88b5005200740af802304161c7c39f819f1c6a428473f8ebd069a22c24aed47b0e3a325a4a5c8af2342185c30681610d4e0f0c106820f060603cc105892f1197301c4ae8de4915f00ec00e80230416009c465840128f653fc5f9871f0e3653e47588c971d823a3c77482c9115d24861058984919700ec0b2820b1242232c496894b075626167518e7f0592185ca3d93731d7124864a78921119d2576602895c92430eac30b860d0d4e2484a3d495d9bba0b246ef492184161a1475c8ea31cfe0b242b289208f5f1ebc1dc948692ab0834108894388420e4a49cc5bd208124de2cc8d5a92534fd421948f183a223c248dc3e927de4faa48cd39525a24bea486c5bd0b3610cca988807101602cc7c0882103ea178406f84ef0215241e093954c8e7f083410784230e7d240e2cc8f9c91e31cb42138fae916b24e445a48af923a22bc1d2891a916b24dc4aa83ab11690dee70f8e2506f6381201dc41700760f2c21d48df920624ba46bc5010d5d00ee49788d708760ff41fc803b11e2082c106905304ba184c306801d00521a1c04e815f119e253c46f88e092071a744c648f191ae00ec1fc83fd12260074014820b129e238404d815f119e237e0978e33059238c246bc20d0416338c8d089128e7f03bc181403b80763ebc46b873e91b737c46d982631e25235e30b860d11ae236c30b860d041a097c3538e9a91af082c30b860d0d4e3a1a39fc3fd07f223c446f8903120e235c30b860d04161a9c75c8e87180e1cfa46fc3f9041a083ca3d88df01e60c0a478c20d041623c414d890291e30834105829b07fa0f8c46b84430b4e185c306820b0eae4e4c44c8781182a077246fc61726e6082c6f28eb908863a1c603871f12320d2477248db8d4e3aaa39fc3490e7d2316107821107f6542ca8483e09183185c309860d0c32488a356c16506a61d9c306801d0bde13fc23043538a02422a0b2c97511b6185c306801d0052186410583530b5a253c46286e502ca10e42018d1d0d5a237c47888c10d3a22bc09a89289183230409a898491e33a1c1a68ee491bf38f471f86d312861a7449448c5921a0d4c2d692dd129e0fac46d88cf1362321c1d581d526ae268440385cb29990d4e46d860d003a00a430c815f118a1b941a9894f11e204d409788de91e3008c0148e3f0da626743b0857b1992067c4ae8d4711e123162d492dd11b6233c47089b110ba253a3eec20d004600a410881a127fa0692168c89711361f7440682d1077610c21a9c8db06a62312664c0230052173c6ae4cc5884a1d42659c8bb12e932be106820b19c532ae2d5928491573a3c7608347115532963d48891289a511a635c39d18d5326e30b860d01b6100c352950a992f083410890c291b7325c46d891318de0c944ba4c9791b60974309860d041a082c64d809d0d0e414c0828c9699370974309860d041a082c6d086870a02325e845897491b7236c643d25711f531c61f58431101222444a788e10fae4a54638899891b7236c20583eb121a4d5c21a830f18de253c1d4891298df026c8d0490d8eae22ec637857b129e17344b1925506520e747e6899891b7201c4048f81113a321c46d8757117615ec4a7839d12c5236e4a78429073a0ea4a26890d13621d843d0857b11b52436106942d18b605ac37381c7072e026c4864c8da1de50b2643c8090f52321c3ab88bb18de253c2e6944324aa2662643c20b1cfe202444887a9100e3e041f58ec10ec2253c4d88cf11f3e50b44cc88e102d631f60a881c298eb16a496e4c71986a24bc2b8898c98df1d5c45d87a111c131ae96d943e98d343640e24c6391221ea41f88c6298cb1bbc5b04c63a89a3e7c782499d91be21744ce4c5f8ec2195a62ec40b081a23fa62cc3291f99311e1068211083e066c386839a988b10343ad87ae91771d6c4d848ab869244c21a9c8b1115622ec369948106a61d5c3ad88b50af6234a61fc18f221130ee1f7947e986712542a44c2d8ba2528a49cc93907420e7445d493991620e9449c4161803a00a4108820b06ca0d8c3708160984713ec2f74c1b841a08443868392935f23fc7b889ae91b32464457812f11b12fde5fb8bfe982b1a9c6034c1189b6383a603cc051d0e0b1c7554c05859a0b2c73e494392861b4c4c24c0189b6363a5ffc20d041639fc749825f1d452fde106820b29de3a425f8c41d06192fb61ce94be86a70e741a94be9883a0abc18481cf08060f8419c833b153a031c06b802a812f025c111829a97c3196488e4bdd849640825e9c5d9240627ea5e8c30926c60c0a1c2c333008a1cbc09f8db1070a0d924abc70d1655222e9c881f290d7403c9c7415782ae55323fdc59f0fcd1fe65b1875f16f62d8c53d874d16ee170c3b085cd094e29040e5925512ae55645b987bd24e62db23a6c7610b9a1c143a692dd0bde15dc2a4854d00ea140489344a78ff6222c25389ef25ea2cb498f8b7319e2226c406889910421fe45bd859915d62d8c1f285b90bc2154c2af84ef09e62ddc5b38b6d013a2fcc08883c3061e4cb421a840b14f5129e3fd888b15d62d8c5e88b7323162cb45e9840315f6129c53d886b19ea) (q (ReplayFast.packedGroup 6 0xabc181825519162fa47858385153e1ac460c87432a820f841fd801524ae4fcc1d88d212662241451289091396272445889d0944b54f4512490992122acc2ad8ab092132174564855b158d24165708add0ab62752458c40d0b7652321d8cd55002b107418c933d055e0c0c12a8a9f19161d0caa083e107f630645658d05083a0c6499e82af0606095454f8c8b0e8655041f083e317d23c2c1c28c191a0600545139369076215ec2058ab30b8e22c444543b1881616f47b8888b0f6a513455a4015883a0c6499e82af060609546458be91832289c6818319083a4cf415783031e160e1412a8a9f0d62306455b840b06de4dd497d9235114e51f43d388070f7624144848bf927c221bc9ca80a7022a00d40d683b100b2005255bc5a70816107418c933d055e0c0c12a87432a823c2c1c2825718322adc61d89d5020e3efc7de809317a2355c1714d03883a0c6499e82af0606095454f8c8b0e8655041f083fb1832340a682c319055e30645314743883a0c6499e82af0606095454f8c8b2576074c1f083fb05b2033406180d517d23c2c1c286b1183234145319257281e2fac30e839504021b9c2da8a2725b622843a18ae29a0b2b2c205825515aa289c55a85a31a06520461d8ad713a60514287818122a9340e30e857b0f25322e20e8319055e0c0c6458f0a8a47148c7414a9f883a0f1419c833b25762a7a1c2c3ff0709340604e81c699af174466b4cfd873a24fa677c3e9100e20247c087a91ee206bc0ed4ceb987a4a4a169c13f05a507561f281d499c313cc7a242a1827e0a8266fc5a51f750b5609f82d499bb07449db45fd879a17f266dc3a128f1335e0c7949c8ad704fc2b54cd1827e478a666c13f1a5d255638389548db7015436d41f78b9207da1eec3cf07b9332609f91b69483129c520457b8ec215ea129c63104a5325e1e58db085671a841594c87893244a2635c3f728c931a6332942498c70c747f04c5d880652da36cc41d0db12afe11d8abe988f419c78c4c43880236d260dc3cd23e530563ad950098130fdc9814c039806481a603c5d524c10f761ee926e8d930cec3644c05a8aa201a5ffc80719e92fde20d876306152b3e8688acf22d52fc6667938e935f0ce40c09096918b1fdc470457d8afa25d4497820d1dea2314396948a934b4b54404457d8afa24ba4cec42507c115f64ce836391c2082c1878363129e26840b089ab0afa258a4d0c3e918d526761878c9a9323100c77849858a02420a4b3c3292975257e2d2953092bb08341058bff17ee09cc1338e7a929737c412f82751b55250e20594ab2135231620b8317118924ce1f49560922b10343ae951c8ea717343a94907841a083c5f848ff82c225d247ac3e90b4a076a469c6170c1a036c35246058da21b3c30248bb87ee1d7c1d184328afb23844a7801d005215f40d583ab025e057c71a457d8afa1d7c4a788e107d2083410588f511fe317461f88d3194a202445d48ff8842306a47ac20d042223d4383894291eb15f43af88e1129e05841f48c5d11ea234c47f8433086a0ea41878c6f122923fe47f952f18ba1d7c2cd83e90416201c404880b1f021ea44488821135e07d47b98f9f0bc205ac06f812709de31a247ac75f129e23842be8c5d02c210a410588bb10121da463148bb8ebe51f463c86e707d20834219944d072e1ed40b58f7111f515f63af894f11c215f420f8c47117623d4373890711a61034a3e8c78920f21742ad89a491eb083410883929177107c3eec20d04224f122bec20d042230220b2c6cb120d05860b088e1085205942e588f50fba0f0c3fe857c8fbb22ec3ee457d841615f44d848f58ec21c14662489387d21ed47c092db100e0c3c21a436387fe1f720b0c1610b9a1d841b19255119e26842ab899886c705843b085cd11c2495c1b1802900464bbc0d4820d041e17bc0e3810527150d8e21481650ec2173497783c306c50e4608285ee86c7082c1088363024e4f843d38f8112c623ec84d89a082c326c42148165072205841e188e1041615f43fec20d041e0c3ca4583048afb1d6c2d3950127f21b2c404889306d10e464d888e1072215f43fe48d989fe32aa3fec75b081a10a40b2820d0422082c3ee83c30ffa1b2c1b4812727c21e9c44e88d90726258c92b8c4911e9236630986190dce1c5c3a2927d0b8223d23fec42902ca1d6c3ee83ff0b4e54047ca88990f022fe418786170c1a082c3539257180e23922bec75b081a10a40b28023005207b42be81a90386049c9f087a71886258a3eec21104160d943fe83628afb17243ad840d0b4e0fa410682110afa1f741e186e727911f7610682110416252a1c8c8e1072210a40b283e9041624cc62e88d9134a23fc2e187dd12ba05ac45d888a92bb082c214816507d208349ee95170d9622ec494494b872e0e4c0b583c303e60d8c3da8127287124ce93e87dd8c26186438b8ebf08520594011820b11b22694299847b1d650e46214816511c2184c10680230052186410887dd0e2e05841e183ff072206844ae8933129602ec457899092bb10a40b288e1041623624a5c16107fe007401388af01ba378246cc40d07d2169c3ad894a8fbb00a4011842902ca1f740d288e107d2082c46c895f134a169c3ad8409129724a4941893e91b323644b3924311a523663ad840d07d210cc403889d1892258a3eec20d0fba) (ReplayFast.packedGroup 6 0x121c32288711a91029e248836c810f06c476f828300723a34043878d10d2029c9078ed4814f47444f6408783623b7c14180391d1a39040298ed517c627b4766847d00ae4482029c283091a1e2201cc0511c3206c476f8e410072016c31182771d3e029c6cc82691dce18d405e8863201a4db44238de90576135407b80871daa014c77540bd9b323b7c13b8217017a3b3210bc05b1d3e3b7c13b821684d3366402d8e9f1dbe09dc01c87c3201a218c05e8ecd042f199c102918f0c821f8a102c47d06d902f624391fe814f016c74f8edf04ee029c8068863017a085c76640bd80de46ca053d36d156d014605e80511b32125424f864c80a302f423e80a71d1a06c476f82771c8200e402891ef1a6e08143c3878d1bd23b9c80688690c6a135442382bb010e446c77542178c461914337420583623b7c0538e8d04ee390401c87c30f8e1e3424791ee817b029c74681b11dbe390401c805b1d3e30ac6f480bd1fe63b3205ec64504ee188c8768ee723321f0a053c0df1c8218f40538035006237a46cc80bd05d23b3426e8ed5093e44e205ec63d009a32ec05e40a78c7a013465d82171b32029c05ec28900d208141348d56814f085c6cc863d01be06c476f8e9f19aa1f343c882e91d9a137476a849f26aa403c89c8ee7096637a405380bc85d30c3c16b865f060d085e0d88edf1c8206e410b42699d9a19843e742178506085c23e91f8842f0a0c1b88e9f201e3fcc7668d0f09ba3b9c2668ed4836339041348e19042e3abc1748ecd2216366401891dd1d3e405c03a8e5d03623afa174c2171d5e09a470c8e4105d23b548f2849d1bd200d40038ccb201e36644418e8c800f001c74f91e51bd2029c24e862f0966133477380bd0f2a1f1c2728eeb22260974145821b1d19001e8f28de9093a18bc329805b1d1a27b48078ee709660b2c003825d11090ba6134878e842f09a470c862f042e366488584a1109e1b6a10ece1922163b3431784a1109e1f3a10bc2691c8200c40dc821705d2097414a828f1d7e3a341a3807f9d3e3864028807f0f0e1e148068f8d26fa0872174ce190c5e0ba424e911321c61b6e77584e51d990ba670c8ed509ba0ba210bce4104d2386400b86db1cba01d47668217065a272e317849d110b444c3e7c4e51dd5085e242805104ba0a5489084dd1d7e3a343c38ed5201a479452d82171bd20b3477346db9c8206e401882691c32014403d816b03821b6c12e828f1d7e3a7c81d807e8db701ec0898e8d0db63a7c03c82630cb2124c4e68d0b158d1b6e70c865b00ee342c326cecd065b137476a4113802e01ec8fa811300f2196c6858108822747d497984670cb2124c8e48d0b23da044c81342699c8209a4032807100de36647668e9f00622744242832d20ba41ca134d0171d9a09a475780fd0db63b52196cd4d1d7d09a61968e8d0c9a366465d8cd11d3e09a472081b90062015424287ce8c9b0a5c8858ecd094218bc54f91131dd512063708724865b39043268e9f05e23abc1968ed523ca47346f48ecd0902220e163803904ea06e402b807f0f0e403410b8ebe865b3904326832d1d3d1f8e17f8eea865b13bc1788eaf007218bc3f1847d0942124c6cc81111d9a06e402b84db065a3bac773868b09aa1a923f1c2f11d5e1f8c6cc910b05fe2fd476647e389de00e403d8275091606e4088808521da1e1c773900d0f85193602d8eaf01f236643f18ecd0926408c8e68ed51d7e122c32647e380b63abc07c8d99007206e4242826300aa1f3e04191890f091b6e26d82f71dd517ce02d8eaf01f23664131803300da01c472e8cad1d99091602d8eaf01f2366424582451dbe016c75780f91b323afc0de82630066015404187870f0a40348ec8eef0be639048a5849323123b322f9c05b1d5e3afc07c8d990066015413181bd01061e1c8068347043a17cc442464d80b63abc07c8d990066098c02a81bd01061e1482a852b20e60ba680b8ecc848b09146cc848d05d1091602d80f91d5d016e02d8ecd048a36648858edf0c9a38640798c2b1bd119361228d9900b63b348858edf092a097c66a8c2b0f9e37a43f190ed06260b24773448181f63662122c03300aa016c766825f048a3b7c31186470902193466a8eeb1c32486423e8882890300cc3e68f8d201a272c9b687c308fa37a48768ee6848b00cc02a805b1d9a097c24984810db638648f787870f0a40347c687c3048a3b9c2f990ed238a37a236dc05b1d9a486436d8eea8903016c76684811c324734563c48b1da9120603d830f01be122c76a91e5020d016e240805b090a366202dc48100b611fc76a4481958e3664240805b1da92b1e329806304be473c82849cb8c464352240c25f13963b7c3118481231221824e5c4dd1c32272c55bc0f31bd1272e12f865300c612849a5830f23c23bbc38f89ca80b7194c12f810101f637a470c82c7006e016c00387cd0966403466588471dbd2a7e26d84e51daa03ec70c46dba0a241a436d40538c82083424691eb0ce2014c4348e5d0f1a1b0c04281b91c8128961378ebe93a301b403887f093973afc7578ef3088610b45c249c98e020cec1ca49098c5e5112482c5a3095215ca25dc69d0975134e0e785d10a16134a002c725000a1caa31dc1fb03f215d431d48b18036005c0d2474384ee404a1d8c32125510e160e992bb2a81005620e8319267a)))) (q (q (ReplayFast.packedGroup 6 0x8163568f9b02c106fe28090b0836f083410780ef21cd044e1d184308107044c3ab86130c1a08341058cb3064a020c1a9868712260e446d041b187ca250a089c31f0eae021c3d088fe817b0ea464a408381062302043c6170c26183430c8087244501be107820b01a201ba053c61305ad0296106820b01490286105820d01423c848e140a59d1e3b841328ea08143392c6e88efb04e23c3a043c75f12e902163af8d6681071d644d84081a9da1ab203fc4250ea501be20182e680b716643af8aaa80af3e0444e942d2566316a029d4350b623f947c240519fae547a01fc22b26e100e6151803f053900ce1c6838907c100c619c9300800f32ec018804b000e36640198ecd00723b7c31784a122963bbc0288e9f0cb63324251806905224ef47468ed51d7e028c12091bf2a6e0d2423f87f1167d014601c8edf000e36640288eaf01f20872028c033006200e476f80071b32128402882410fe2153c72e8ebf04ce2afa028c0391dbe001c6cc8299052e3abc02d8e8c807300e474680071b32014424f8ed508fa00cc766864509ba386407c80f31d5e1d0c6f4403980a2001c6cc803100723bbc293878b264a0d8490280db0142058a01cc05108fa00cc766864500723974420881710d2438201cc0071b32014424f8ed500663b3465d806700723a7c1448c030cc22fd201cc0071b320144018811b037e00e4777862100ce11f40198ecd144a1f2a01cc5270f9100ce0038d992216125401c400780a63b7c0198e5d000e3b34017c075202d001e01880531dbe001c7468ebf1976012c0198e5d199a3a7c10580571c321b0c6f4802f1971015e0038e8d00a63b7c65d8031009600cc72e8ccd1d3e121475f826d037a1394775865500de3abc14a805680df1f4c3b740338062014c76f80071d1a3afc0de807b197605ac0e380331d9a153c3f8885b1d3e0b54145806f0226273c13f8eae806700c40298edf000e3a3403d816b038e3afc0de862f0096124c80b91dd2392452c23180211d3e3bbc28a826d07ae0cfc66380db02bd001e0298edf000e3b3424991dd1d3e476c72e81b3006617cc80440338062014c76f80071d9a477474f82630926452c777803300fe0d2475f400780a63b7c003825d04ea098c7578e9f05e2196c70c80579a160cb2003c0531dbe121402b80810066021474f80871cba06cc041878520aa21043258eeb05fe386426e8ed5000e272c1478eae810f021474f820d0062014c76f8081096600cc025811b00e63afc0158d4100aa02943c38eef0f22452c24e8ed50f1e083417886c31d5e477c6f440858062014c76f804b010a3b548f28a5b1bd23b9c9ae821a810b13741228e18810300c40298edf00964724766878b1dde3afc02ac629006635041a482792415014e0428e9f00a63b340408e8d00aa2f1a040c08501023a7a042c27100a211f475f83731d1a021423e91e8810b191c028847d00621e143c68f8d10d220448b18e5d1dde046c3c5932501b61a7a040c0871d5e0a0c0298ecd00ae1914028847d006232ec31e8ebf014e3bac0428de9005e343c0408ee70f1a4d8c43491631dde4c9436282fd05a502161418ecd0c8a01ec028847d0cd600c40de84a5010a133c3c6878b10d2458c77740a78506014423e81bd18ce40aa043c087050a3afa043c0531d9a3afc01881bd178e3a3431e8287219e4e8c6f48ee7005e3242029c05108fa32ec0298eeb0c82021c75782a11d1a09f48c788690f1a47a475f408780a211f414191f900ab06f475f405380aa0a0c02940559d7e014423e824280a70bcc75740518cd600e6018914b0e4d00c675f81b11dbe00e46cc848f00623abc720828500a23a341b9919b1d3e19041798eea80a306c476f80391b320a140288ecd091e00c47578e4119760a8474f91671a25014672080391b3206c476f848f1d7e0a148b38d48807300e474680531d9a06c476f864500a2390475f827b2335014e01c8e8d1c8206c476f80511d7e09ec8cd863f05ad01460188eaf0362014476f403980623abc0d88edf0072014624481051da900e60188eaf00723b34082849500a500e60188eaf17be3b9c31e8293219e37a401c8041046a0aec0d88edf00a23b5475f86450c3e19b4431886110da3e3487884dd1dd6386417f8e9f04de33e2029c0311d5e2f7c020863d052608dc86791ed201e16bc26b86e12a31014601881051d5d00e625984b5201e127c76a403180a23b3401880391d1a06c476f848300a6021c12e867500aa2182043ce411dbe027475f82810376274a02ac28923123a7a029c0511d9a06c476f8483006200e4746863d009a082c72091ed201e16bc02985291d7e06ec02a82891d3e018c42f8eeb010e331c3948515090644eca2494e30ed21f442ec9168810f40948f64055a04a08da029c0391d1a47b40d8851f0e4d014601880391d1a18f40288e1903623b7c7209383092a154416b8eeb0cce3a7c13580fb1daa12248a485150a563afc0dd9005205500c60d88edf1c8236640188053091e366474f80551dbe0a0c8fb405383623b7c1418e41010e3b9c30f80bd1dd619040298ecd090e015c33888690f1a4482029c1b11dbe02f47758641010e3b9c30f828300a238647208667040a029c3388ed510d21e3402940bd810e3b9c0d88edf0506014470c8e410cc23afc0db80bd1d9a08148fc40bd8506) (ReplayFast.packedGroup 6 0x15c434e8b44827b140409e85ee837f073422584490ae61ef40f9413d8b8e1d9c09e87610c36238c4bb83eb0eae073422584490b5a18a43fd857d0b4619043118173089a06fc4c446418b5a261c2808bf3216210044ca81d51289188e205875711160e941d586228c53102c3ab87b5101207cc0da86208c472544639844d12b518861f593568c371d5c0e6844b0892169c1fb88030fce1e9c403888f0f6a4f849f48d1b0e76410409386cb0c3618840b981ad26ae25bcaa689708c4350b40f9840b12f1186e09381af285a254c69589688be716b42f4413d827a17ca30cc44b0892168c401888f0ae224c209ec13d18a515b62d58fea827b1d5c23e85d90ec204f429585cb0ada20d443e85c713660fac0e6844b089215bc3fd857d1336168c855898e8adf102c30085fb11421ed44048c5b03e643dc9ab413d8ec21d5c30b89a308fa176400980030c32167c2b7883710761e74434813d0c3623444cd815111c5186e23e85fb0bea111c71b84930cda38ea30cc5c30816073422584490fce22843da81f302d614dc9658d0111a9185e20581cd089611242d389a30b86200c3f387a711421ed49f081f3024e05ac29b81c325962352309c1270391183638a854e8be7140484589768bdb02740e2458f8ba64a2a2c6c41d04960c141ea83428afb112422587e68a4f107498b451f87d6457c9d544cd854245dc05844a382820a8224fc2610d51127618a8c18890f133483343bb87760b141608407a51207721ecc3e712290f5e18280f906190e4607f838d856a02c21c4c39f070b0ca496c4373879a3ec21b8c42506323f0a1b1c7631bf5014e73785331ced007600e805286c300741c2434d803a2b3a1a4c01d0d85024600e8090865b00741ec42e9803a1c3a173c01d10b10b5e00e858c85ab007455d4045803a0112150c01d1ee90a6600e8f76852f007479f428f803a3e1a144c01d2a7d09f600e8c4284eb0074a674269803a4a92133c01d2869098e00e940e848b00748994243803a31a2120c01d0db108ae00e917e84370074a2440f1803a03c2108c01d272d083e00e8c7a841b00745f7420b803a1c2a102c01d26a506de00e933882c300747f140bf803a3f92053c01d2575028600e8c62810f00748c2406f803a186a015c01d0055016e1698234807730d40698037a56a236200ec01d00b62572014c1e303ca0f0c2ba81fc804f099c1398d9c80470f9448a401d804e244c014801d0bb2008a013c029007625d200ec01d122600a401385ad0076016c106821104161ab42008365053623c439f80a72105009e01d8973004700ec02d8c9b010e0d3200ec01d00b6083c014820b1322185c30680230d4e009c27f88df1d55009e0148161004616b494e402380b6083c014820b1322185c30686a7122600a401d801d00b6083c1058991004613bc013891d125a021447240238052016c00e8eab041e082c4c88ea700de016c00e8eab041639f401481d71bbe008c01b821b096a02fa037c0d311bd009e02d820b041a008c080829a8047016c10588ca803b244c02d947b036e244c014816100de1d5c2be805b041e082c4c8803b003a008c013871f12422554a7f88b480df00ec037805b041e082c4c886170c1a1a9c04380a080df083c396801d0046009c03741b79226016c637416180b600a464d8913007632cc1a68974814f0404306861700b6326c3538cb309fe48bc46f83c30ffa3d22052c4fd0221028602d820b1dd23ac474782c90af9020e2d690b08077016c64d803a8053016c014803b01060fec059950b0d26231402d925c8053238405389751226016c1058029014a3ac474780a10af9029602d82110e7e345c1a64029814e25d448980a511fe016c00e802902be253c0b08769069a255415d88b50afa3a8a0b0ce43025e233a053c8ff010d0296052820512e9029604389751226016c106820b053a08441a683631cfa3a8c2c78ead1a2e0d244a740a1858e0b243fb408380b6083c1059105007502062008bf280b70c7c02d406f884a020202dc31d122625d4041830f0c26183400e8023004e016c05089ab0b72166403786870e3e0294a7f894f075210dc404880b112220846788d59133211344c640a591c2183418e861300de1a1c05089ab0b32244c11581b712ea0fac041830f22d632bc47d809d0816233c677843480df02844d5831d122608ac0db897501060c3c106820b00de238405281051d2e45ac27a84f311f625fc4c6840b048102962cc85b907d608341058f01086e202c2a18821133235642f0898d09ea11344bf406f814226ac18e8913045606dc4ba830f0c2e1834106820b22d601bc6578e0711f61a9c49780ff010a13740538e488143016c3b081b680b706dc18e891312ea020c30b86130c1a1864052868700b6488c0b085cd0b5a14042f6405b92ea06dc309831d0c1a020c48980a504861a1c1f5830f0b72166402d84c10d2613bc279898d0482238406985b309ae12842c080a11989090e20384090fba258a120c3eb086a150c2268998836f09043b489ab29160c74489897501060c3c0db88fb010a08ac77684df1c3509064ba89b1081a522c18e891307d6020c0db88fb0482233c636822b120e258a120c97502c2075c18e891301060c3c7cd894f075231c2115c20d041603e4671421d8ec23ba210bd0411f063db2037c8d300dd)) (q (ReplayFast.packedGroup 6 0x146c62b8e371006176c25c8e390166124497a894081b7145425980030bf617d422385710e7633c428d8e3723f638c410f900d10c619b471d80c9892640d2048c5990896079c048875f0192264c4cf80db232a157c49a895313061b4c6788895113620c4406851d1e6a049c7b789168193079c4cd81e701221d7c2cc844b0abe154c064897d1312036c8ca892b12921b4c6788895113620c4406851d1e6a049c7b789108193079c048875f0aa6157c2cc86010bf6347c38280070de6221c88085b907d606ac22584470892002447788ed232a23a4678888f1006329c24a856e8013004c004844b089207342058803037e201c0be8377086502460f480911a3e03242de8bf711d5032668f85d10b32112c2248bf712de25b447585b301b646540e6891f1276200c38283f50da620bc447851d0e76049c3ab94d3087102460f4899312f2267c2d980d91fa6157c8ad80c9130605040489313005507a62388d61134e154c4cf41e799a625dc0a8859903ce16f420590ef037d079e98f80b303ce0f0c6698fe90b3207a4996890109a615420f4c1e707864c7c4c780d9019211340f488f7134e175412281fc83d315644c040af8b3216ec3ac80af1346154c0f486190cea1e542cc89a30c321d043e58fe919a64c7c05984bf12611f2e4d1855313351e564c388ef0e8b079c98f83c50786032c06087948c33156c46841e99346156c2a9855903d216642dd8759134619d42ad80d30c3119d62258449039a499c33a41e983d2231c22688be83d3347406985b303d1186630c931f115907a606c814103d119d620986748c3323dc2a988f288e325c42a9896e815f02bc3ac85bb0b32112c224847119a6079c7f4931f25fa0f0c1f180b30d964cb439d888f10060734069855088e302bc4cd8c2908e1147e1ce851e88e3157c2c787590b32111c23881cd194e15bc24a88ec88e31d642dd85990896112440184708b1f053c8dc92f50542063404481c08adf112c0e688e919e21b4c44a88310c261472238c88f19e22542014c029265e05340a080f087a7212c1dec4f50bc10ede2258449039a1f9c2b740af91a215942b080af13350b562b0899a815f1d642dd85990896112405781cd0826200c3f3884b11421ed436c85e0815f1d642dd80af077a104420682d511da23ac22688ef2276186216ad33307962562057c0af05aa23f2057c50b0b621d642dd85990896112423888071012202c44e8803112220843a283b70e761b9c365852902b602bc476844d1ab223ba057c50b0ba652cc1e980af036d11c666c87cb07962504554896a8797174c66c85b1039e11c47c2843903ca1b741e183cb08aa0cc40fe80ad036d11c62e9850b0292056c1e980af036e00ac238858e87a7174c28585b1039e07ec0ff8673036e0f4c88f47cb91d22aa447546d98db21d1a075c403250d00a60c4932d265e00a41e683c301d610e4a6f82a08f9306dca5947c7888e11242dc84e685ab174c16a41478a26064c0a391568f8711245a293768f4306040c582a08f2b4d04078824503f118ee42289928c3703c431d44bf88921a7425f881f112e15c473c875f12f1154622488eb11ce23bc3af861a83d307a41e180f103f219cc0c2855104891e4621180f103f113b635880df09d91e3e3c6841f0b6207e40ff81910b020a8426687848f1b03ac9954789932631244ad47878baa0b523c2c0bf21fd15462c084cc85ab0ff420c82d488f301ac23c85508edf1d742194753a0723b3a39fc13d13591c560b590d28e1f05aca35470b9ff2139a36dd2fb0db3137c9ca413d827a48dc4bb46c5895601ba361d3e10b4e45ca34fc8ef1986230a269c72d09a519be8b59219180d134e269931e82cb22443d493e102ca3e5230bc5cb218d12ee22c802a827b12ec09e866f0c2e263c01dc0d90075185e25d86170b9a1d84aac898e8c2f12ec30b85ab131d185e34f85ef0eae42c484188e30356185c47e46ad9fe649dc1cb466f91a219bc09e86ad0b5613fc858929d134e15744c146ad897604f44bd89930b9a1d8492a86c28cdf19bc2d586ac8cdf1a7c25d813d12f619bc47785cf0d5e1b0e2b189868cdf1b0c25d88dd0b92073422584490b4e200c33787a727d51b0e46885ad0d5b04f434f90b1130215744d146a9a5aa228234fc4bb09fe263a33ac1bf0ca714dc62d4591809e1642311c5a70c4512ee25d87610ca519c623984750c0e005c23046538ca616a497c84ba8ca704f44c0899b0ca615544d146538e9a12ee92b84bb0ca519be3ad83eb0892112c0e6880111321cec20687e70f6a202c30085f5184a33d42b78661a1ba1b5225dd2570cde26cc330931f1fd202cc09e875b0ce223b447384f1097519c62d1813d089611240e685c9100220ac44c881f0ae212e427889228cc3238c2e288fd0b4a112422581cb0ae61ec42068661037d194e4d988fd11a210342e485a30eb606fc0da86528cdf495c337454ba15e152c384836c8cdf26cc4cd844b0892167433788fd039a1724401881b252a167409e8449130224c4278881c8cdf1674206813d089611244c088fd11c6158c0e685c911a2200c0df87a70cc305ac89788f48ca7073422584490b464c3c310464d889611242e092671891192e0c4897c8c8f1b9c5b04641813a3f2a09ed257027a23f2314c3331a4d188e3ad840d07d624fc0b289288c37) (q (ReplayFast.packedGroup 6 0x316ca1686e702d61052009c7672455003e33181e880130ba43e44003876e000c06480130e7e166c0e5844b08920fdc1e5800e8007036c057800302d230b40cd8009019225dc67d896482d3036c39f855b1345036e06480130e7e166c0e5844b08920fdc06d8169131e268c2db8803037f1e9c425888f17f24ebc2f041698e7e16e400983f701921cfc2cd81cb0896112440183470f4e212c447812717f217847ca873d016613bc36586932559036e001821f11a102be40380130e7e166c0e5844b0892305a001c00311f9002600188fd0012106c2ea81fd0192111c3b1875307a100260578003001211c448040af8192004c39f859b039616e42be884d1ab2032400983f70e7e166c0e58449089616e440088990e7a1a4c06d85730f622fe40598347024e3e5436595190afa21342f084ef204e263a001c73f0b7a0324009859b0396112c224800307ee003e2b988010f6222647ca81691335000e39f85bd0192004c2cd81cb089611244008899001e4b34001400f8e7e16f409383468007004c1fb801303961124225873f0b3616f4400889901924a3c009873f0b3616f4224844b039615cc3d881dd01665464064857d109a1784277880111321454813939300261cfc2cd85bd0892112c0e585730f62077405980c90afa21342f0842b096a000c4b6800f081e256c62a8d2b198e249c16687631d1d003e009873f0b3616f4224844b039615cc3d881db037e05ac0d781c31185000e064801303961124225873f0b3616f440088991f2a15f442685e10ae61ec40ee84b503b620343018601000617ec2fa85ff081610cc00780ae88571cfc2de80090192004c2cd81cb089611241fb83470ae620042be81270f62226442681dd1f2a1cf42f080b3275e1b2c0b4869309de264c956899e876f00244d941878136071206dc00901b61cfa057c0c929e90026004801303961124225873f0b3616ec400889908721ec4064899b07ee10aa004c009015e06ac39f85bb0192004c2cd844b08924cdc42685e109de072c400889908721ec44508741076e076c0ee812701663e5439e93af0d961a4ca8c84bf204e1a7c4778989030e1e2225fc0130892112c39f859b076e02bc21c87b103b6049c99b87b519190ede1fb8012815f234439f856513021cfc2b080af131e11344cd40af8e7e16ec06480130b36112c2249337109a3562004c73f0b760324009859b0896112499b884d0bc200241db88bd015e15944b5844d09e625b21dbc73f0192004c2258449266e10e43d8880907d210342198f7303762342007c34b1b0a003a004c1ab097e134c47e873f089611240099337114231e42cd80c90b760fa433a80090f4a0eda269c73f0b760324009859b0896112499b884d0bc21ed445086db11d512fe79689650e7e16ec06480130b36112c2249337109a178427a81cb0c9a12fc77e8970897f004c39f859b0192072c32684390f623dcc0938d150c96070a238c41900261cfc2cd81cb0896112418f8bfb17924bdc0778f2d0b6a06141e3882b0612502c3bf86b1252e13bc3e3443f8dc234aa064c73f0eb203244d9443980261cfc2cd81cb089611242dd8572879716e439f41e988f640e40388bea819310e41e5873f12ee2fdc4d185b7087e1b9c06488fd0e2a07a2064c73f0b6e112c22380c8887f1cfc1e5897717ee268c2db84390eae111c2248c1306c623f4358909b0bbe1c2a21cc3cb0eae004c39f859b0396112c22483f712ca4bbc81785b50d62200c2be87a7104a077405989770f8e13cc277898f24be424495b43cb8ebe1cfa1a6c7090dfe01ba1a3c0130396112c22486c285ab0fa40bd85c31115087e0c48c2c83d3004c2d381cb0896111c224883283cf100c06881ea82fb174c0db8200827b269467a4013827a004c4d640c982f6426c3be85408027004c47140af92de158445e4013815e004c06440db81b615842ad899f17ee265206dc8d5118e2fdc2a988c88193032416a88d08193166406487570ebe17744bb83fd2456234422584490aca156c06d81e717ee23dc0be896083cf112c224890112d205f60e6914f208103262d885990896112406483fd1fa202cc0be85650ab6036c0f38901130607342de88031036113431d41e797ee1d8c47b8cbf245616f42be89610f6a41020bec3fd11aa2fdc3b188c9197e10fc91585b70afa22b445b813b8f6a426a06dc78701b5032606488d10aca156c06d89a30baa0f2c382850b0cde152206dc9830796269a064ccd90b32112c22480c9120223544bc8953039a16f4205880317fd032666c80c90b32112c224813b039a16f4401857d100e1ed406d88bd11923dc484d8537116e1c1c003413b915a156c47b40db8ab625c44a483ab0c4103262cc8c2d02d616e447e81bf081625da048c4270699004e05780130122266c7f48cd3263e02cc4bb85990ebe1f0c34e8930802702bc00989b31ac225da009c5990ebe004c093814f12a2112c3698cf10133416c28e4013815e02443af83eb0aa6157c28a84b3035616640098003089617ec22480db111e225444b889b1062207c406817d0a3a079c09d8099196e032440191fb0bb63a2c25c83470e8610da04cc63908ca117404c81c883cf18042fd85f50f361e7443e88630de619b400380c90d8218e423293e30dc903262238ecb01923b720bec55f0b32112c22384490da6) (ReplayFast.packedGroup 6 0x28e24a2c7a91492346c7dc83ff1675250e2058cf5146d1a6634c8a48926b105c18f8d77126925062b08a8e927b212c4268f810f52410448b4935863e105c5fb89350eae1d6454d844116b629642de812f26761e9c7c0904116fa497c5908cdf0d9652ba49ac31f126a285c5fb85bd127a25047c090411482515452c4941911e15c4517493d97ee105c1578a590b7a5224425821e926b0c7c5f2893d14ca0c7c49e8bf7126a16ec54d493587f60c7c49a493d87ee2f945fb84170b7a24f459081bf291250441ea923515f506fe1fb8597037d24f62de83fb126b3ee449a493b82e2103c4754935909a087a498c84d120d1db60538858879f0f3c929876c925f05acaa5476d87fa03444c894d10ed924b65fb8bb49257365c0de8eba9253423c0f149278b72248e413821e92432134448891f8ae22992485d041094d119e41181cd0952139c2338549118f141440148b787ee22da431c221014e242c4638862923b15c44ed487b8bb2553c2b2887a922f290464c8afa922728142b08bbc922321343d48a651932285a483c5b9043d031e83d80c692071d74a75476f881a1dba16ac40f05a918de3af890280b718dc02d47af8b3633ba275c3ab0f5d0d7627984ea86af0d741ab4753883a1d4a246c3ff258d0a0e2468282888b213c222483f881620fa23cc49508f11276157849c920310745ee42d7883a0b5a47fc3f719490cc631c833091fb0fdc49e42d187ce0b4247dc3e91251222e205888a8f3f16ec3cf454387ee150a45dc409117501161ff804485070a0c8fc47df84d61f7a47bcf7311e706ec43748f188122f52477c75d1769174e1d285d291db13cc27a8b7e91d704bcaa548e989e62e2a34ccc991609192e34a86990c9517767ca86bd016f2fe49c980b9016e1a5434c85dc835b0fa47b981ad26ad00c601882a091cf283468d8a6891cb0334471d00f05c51e761f584328ba70fa4a1e41b782622cca0acc0a71f4d051e2e9814702b2032c06080f1036e07ea0acc5d3028e056430d81b701e219ca0acc40102b2078a339c1ff079e1e7433948e1a4661b7c03742b9895e0ae246fc3f121511b0644886c08c6718cc74148dd80821192360d28f0d81234e8078c8105c113ae2dc84ea8c673c9c469436b8c660daa46ace1d1c46099470f48d39e2e09947a345478a8e0712306c18f0c1923463968c1e919f09bc78b48c98ba24ea245fc2e510b21a92018c19500611c864e1856114a1153645f854c84cf099c39048c78c6621b2462c78b0391230e020952c918327fc4f294811385217eab6885f1b8122fe8ed8548917b4e4c39e88b787e228da45ad2db138522b69c98a16834f069c6b881bb1b19221672281bd037635d2441c60722f9132e26587b490fb06d46be487b8ac22e72438c183038921b692082e290c708849348fa690bf06e4723485b894a18bc232485985ca18dc16f419d84aa067488440c78056031c058484f8ebe213a42ac7572641213e3ac8b98908f0fdc26588a09087117431c8c469083142c2a48075218d20fe206840914f920f63499376907716e425484f309d120de2a68549031a449a41ac139127d20ce8f682e2906353640e2454b8312174c2a5482f8ed23b5a416c5e110572134429880d0e1520960e99406903b0e7462c48178e5a0abc4ce4811a01e18bc6d048018cfe11923fec5bd29c91fde8e487268fc754dc7f98c3e8fbb10344258853285620343b7469f81521a7a3e9c4df0bc11f462ec942d0f6a224449b86cb19091f3e2bb91bc8f9b4a8497e47cb8d461a8403747c9881a2aa23e3c71906cd0d5e09f83568f8719e433f806e8f4b4cfc159479d8af202c23c4c18f237d023e18a8221011e4c8a123c3e5048d035e0c68788818f031c06b4011913a316c7c08f71126e4ddc31086bd0c4a50ac008479b8da62a223cac50b0b5e302a3c4c18300551e1e0c1814103851df63ac8a048ef31b4c0938329073a49c23bbc6e7290a0c1a3b5ca010ac22eda3a9c24b292d0f461e88302880f0fa4203439b86720e6a06bc0d700551d0e37e822a8733214c1f283988e7f107497447158cca1c5a385c3eb289a4d5a384c3ef03b91bfe3928dcd0e5518163028b948de7100ca6246d989de135a2eec5dd0bf51b0e2cc8b250bc11b063d48f7c8d3f0ab42ff46198df21b4430c4675881a10245bc45f58daa21ec2fa466f8e5e40a2326c40d08162a52325c6bd0c771be430cc8430be90cee205833a8c0b1d6c5e140038006181228cc0030a3104de00181368c07000c3bc460180061daa008c003002117fe001882c8bf7000c41f45f5800620f22efc00310a9177600187768bb73ea49f5457d874a2dda2b9c40f02e215be098954a8aa316ac27d929c8a8306cc72f451da4021dc444f44d3875e0eac55844bfa5923e8c0d244718ebe2e52225c7a908932d4c99d8a54888f1d645e14439874a472a19dc40914ed0b4e7d682df153a0cec169442b913a4e8220acc4d20810f4609083ca876f16641db43cb80e606921dbc5711faa35621bccc99104e35621a3c413039a3e0444e83790ffd02be1fc833318a202ba18bc33306850ba6a448806859b169c3d3888f1b0a4e4a10fc5971ab102162e4841307ca10d4403889d0e8e3e049ca84df010907a67c0819b913a1b620b4c31720ed036e2d2841312be50bca8640c9878648d2057c7b51142)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd664918c9882bb1bb42fa400b82ba002c4fd42d7881a099c1f59351068e0eec9c94267900e0b34a02422f84220f7c022415d801617ec0ae419d8d9624da0aec5dd001605741338705206e174428585b104361ad20aec3590bba3bf445a8399001606740ae8b1507ce08ba0aec00b0bba22d41ac82d707ce1f640ae8561161d0b5e00585dd116a3bf41ac8399033a129c6368a8a84cf15845d5419d976a17643b486ab032a1f643868efd033a2a2c16b830f086a201c7c0889d1ee24e5497d856102d6037c3588fb304ae0bac5d58f811ee205ac3cf93291fe61a4422a91c904cd0b5e0ca86f70f92201c2b0800d175508be0ce8a8d16de16f421c419d881a102c54641958e1a10740e7840105ae0ccc91991bf033a1bec037819504824ffc117802b06ca0ad41ab46f78e1a3bf45358561168e00343e843598bba3bf41ac90370d6e1e621acc5dd116a0e6400582af01a2100c18c82e50d2617643b483590eb21fda1acc2af08060c6437b813f039e10743868fa307c203941ac87248fef16647e3813d075e0e945938fa715791f661f383e515d11d66204840b14e91ba620584388d6b3e142a4815b0fed177600585dd0bf71d5c99088ef116917760058a4d117222d400585dd0d6a0fa42cd80ef27e62c4c5b68bb511e217ec1d29037246654c448d8fc704562eac16585b90982114c67046b58b36108c07793f70332064c9f982af0632029ca058fa70bf72d2c4788c3a8bbb22d41f4859b1172108c07793f70332064c9f9800b0b76103461d85dd0b76166c1f487590bc21584206852b13162c4c5b68cfb074a201c404893f282e3f1c44e81290d121a6c63c86b509b21ba42fd87d9266d177618c85dc917322d40058a4d09862a2a45ac00b07322e2a3acc84d10a61ea440688f68bbb0abc78580a728161ac47d39417074a2c9a21fc3e708710e6600589fb1dfa002c4968aeb0eb2002c54585bb063e002c52683990f4e4cec2b08b4b17560fe40b486e116264f841668127035e06e40dd8e671b6610fc7f783668733105c7c0948920820f5491a8b6c82ef1d5c32b844480173bf400540118b720e6410f400b8022002c4e34011802221540058bd311720c642cb800b00222f4c2de85e1109a40dc35b879902ee48cc115822d116905de5e98bf7206e1adc3cc85970b7a17844258f8113ea3dc40b58c2d11810046008800b0ef900460058a05001605dc2ee801110963e049ca80df10a6203420989db13ea50141f38311061e1f744e9895713dd220644089da8023002c2ee817710963e049ca80df113a4bec3588f0b07860c647fe8c5b285a016442688910b2e14ac00880d11f5a1a4c473d37713e9177600585dc917316f42cb85e1109a224448e45dd940a05dc425884d11221772440cc991385177620b831f29120abc48e41778b7a165c5e985e08023212c7c0942d109a22443d486490b2e00444dd88b913ce05dc2ee401190a6203442688910022212a41ed411109519be34e8a648bfb092c98c839302d633dc2fe4467913a3e04a16891902d64dea018c41d20e1002e00587572642002c49a884e8017241c233866f006220f400547998806034418c8fad0f321a9241ec853101a213444884a7074a50f441e83e714c920f62cb840301a21ebe18c883d1f591e6620182af01a2216237bc2af132119be483884d112200c4005866f0576247a337c1cf14ca0844072894088cf00c43d743b582b605241aec0e901da00aa018c5bd043e00c42de800b10963e0448540318b7a087c018840b0b7a002c42588531f0220347b881f519ea05ac06f81eb0e1a4c648df8aef280a0b4e1888ab483d710740e78403055e034418c82d31e1506b618e824b013e51a2018c5bd001624d410f884d112223a42de8597006210740e78403055e034418c866f1f5a21643498bd10e7a037c1da87fc81cb100c15780d1063231dc4c88fad10b24a44352868b2921017647480318d862c0a006c41d0b623e0444e948912320f1c15a8255017e00c40f5400b926a002c3ab9321109d002e49a800b001a2444483400d8b7a003410f85bd109621344298f810f5220347b8816b035a250c49e870d237d00362de821f148e21343d48c991605002e483846706320abc2ec89350b2e212c42688230f5222444798741084a40dc38286b10d72001c47385b9095213cc1ae84e701be193c02e830300160034059950d142d003608681070a06027c9de400b8a560dbc37b88810f320394006800b0bba285a479c467063225144798853101a20fc67a8a9b129233ec505494990a62034426936110de0e9453348f3928a119c18c893510a6203442685d90ed22a6c4798cc10f920114504494588ce1ebe49a8a8088cf24d42de87af043e1c1481b86b10ba216f4425884d10a63e043d4880d2082119c2058f7119ea05ac0d68a41185e28da233c8e90b7a165c23347af8b7a251410f44c387d225243d793570f4e06d426149458b7a165c425884d10a63e043d4880d208225547b881ad128a29024aac5bd10963e04820859716c62516386894492a716ec10f48f38f52165c68d950d1ee602ccaa0821111e629c2473c7a9141a4d844734951a9120f0c7dc47d187d6201c3e8894f836a4d5a4a4cf7307d21ebc0dd9356928b107418c884b109a214c7c08ffd0f5220344a2840b1ee233d40b581ad23a6) (ReplayFast.packedGroup 6 0x239e91c919d0391025e07680e9012e00aa460c86b013a3e4a0acc319055e056245cc09b063a041a45ac16b038d224e0a181530055218e817870704361c92276d09b0f6e1fcc3dc877f02f610942e3840b073a0ca45f6837d0dce14e411d954309da0c0a047cb7b084a0c64396889316ae0ffc96487c507462b7c047886291270fa41ce948111160b545dd816b185a2efa2fec42506321cb42e98b570e0e224c1d4944d15be1ed42fe48b182d64f2a3b6c707084a0c6415789c9072a08ac1e283390ed9224e38384250632102c1f4843312be222c40380b302d63e044e4839503ea0f1406f8a9d257921ce2d286ab28422f142128b1f152e32645f2840b0952171c3d387571f02200c18581f3177e426c29e87f90e0e3b9a0acc08f02b10826115930a840f081c10487fe90db1d5c92d4865a7b215c22cec5bf263512e62ce84a909e212e23fbc9b90dde27023ecc41d0496082ca4b47d18b9207344638ca28f9316a429447c5a93618823d7c0a705c51e767fe8f248f1f1884403895110111e361fb87c48eb31ef4482436b86d611ca37bcc9928aa1e9a35ac3e70eb654d2325d37f2595188e18c8fac8beb426c5004519873a0b52236c5a52a190dae2b481a4843b26ec4f9813913bd069632f8ff3060d01fe501923708da069450189f50eae17d44fd807f0d56276c34e857b264207b44f7821d140101fe4fd85a307d64a544e1857b13de173421282af06324c8403f86b70ea2280410686e721362fb43da89e50f520ffc11694a103b908760d1817b1cb107f643683d506d5069650181a513f5045608a8518834b11b42bd846d13ea087494a8623138e173421393db03fa07443968c5f0ec2069492a81211f422302311c623043b276c355869d0439188e4f792951386109420485cd0ec24c8403f875114021adc84d82d5041a224c112955a8b63073c2018816897f2034310446d940a12fc23689fb13ea280c2d884a707d64a5448e93510be916c620685a3252a276c48e869d111e2aac187925728aa271a236ca05097e11b44fd8a030b6217d692b89c68b6312fc4e18be513b627d42fa85b113c917d67fe9495100e274c1d486208b630c64117457d82d6185a25fca0509031d6c4fa446d88da495c501446d93f6271c23689c7140a27bc9e78a0088db11b44f78a050b4627d44e183eb17ca036c9a889db0166239c18c935a88db28144f78a0313ea270c4f288c1073a188a224c75f1715111e3ab93ba888316649bb432392022b5202ec55b00ba002c5d74263856a00aa012c04300490176131844100b9098e131805d155a002c191855b14aa32f458e432380ba098c3ab8c2084c7017413183230883002c20d432395a60172131c00b00ba098c191841b8ab611c2191c00b00ba156c20d8a93064612043ab87a70f623e0444d84470e0e1c943658ce916390c8e5498757064652d4220844721b61122223c5bd20822dda131c00b00ba156c223420f82ea05cc53940e58f1a1e3c073820f0f0a02fc1e280cb0542098c94d405d801601742ad89070d6a213202ec0e500ba034420185970b72087c42688910f5d11ae532831114c5021e20180d1010d112e2dc87c881cb0394005855b0b610f2e21383d117d5067621381d10e5a0abc964831901de3e8c5f583cb0605039602e819d0016156c39680e503a2109c157831901de2fac1818073097e112a072ca5509862a4a05bc46d08d602da02ec6f70afa1d6407285f50c9616dc02e4759801617d43258b948d8316f41db464b9ac20672114c229045517d6005855b0897112c4984087a1a645ac458808703c5039607286f70afb4bc40ce40e581ca067400585f50ab615f432580d10806434ca6e88b11251192e2cb84f30eb115f62ad857c8beb3f640ce40e5833a039439685d386320112072c19d0bea174c2ad800b01ca15845c745d38806174a2bec597124e15f22fac55b033a002c4838597109a1ea42be85dd87f6174e1918763087915f65228d1b166909f60778bfb0f1a2f242ba85810322133413e419d833a1772110c3ff06323ee20cec55b033a192c2fa800b044215f466c876a8afb15f4405882112a515f62e983e70afa1dba2e9caf90ba628b2110c64b0bea002c110864b001631cc3b54221844220243d4848194aa326458e42218d82088447b8a5484431e9c44e8c790dce240456d419d8c9617d4005819d0ab61e742dd859716ee0e941108809101620842f0886514a9067632585d90bea10a43b4800b0ab612040ce879d81a2462c3b54481900e2274240419d84420ebc3ce819d1142120663c86e709021daa3cec30f27f11b061d78221881a1e720cec89106660ffc3608221033a0d92360c3ff0d82288a3e4c80b1042087a325c5f50016156c32547b387d6513c39d464b89e6192a3cfc3e506220854a1983bf069d192e2dd8597120617846f78649109a214c448880d0f92251c1f58cfb0e7a192c39d45dd801617723bbc55717211d6653f87b316bd17d62fa86f780160f7a376c31d04961ddc59545f595d617d235ac8910bf715c458e45f58ab6002c5e1800b172a002c2dd8a55043e21343d48449193205a458e45dd8ab62f0a2d8ca5517ca2c721efc55b172907fe0da8eba83f3107c0ff81f90aea0f7a21cc0ef281a2f221efc78d0f1e06441508873020e00f40f243bb811a042a1ccc5391005)) (q (ReplayFast.packedGroup 6 0xb8a4c4c4f5150d029604e80a4925f345404e8127125e071a4c3c3a305a9260e27188029303049c499411580b204540ed41e98b7a07a24bfc1bb036a552a4becaef0ae22d2a4bdc7371cf925e6829919d1b59003e0079171231925de6d68aca92eb154c5c84227844e53ca440c88113f525865c8896117291bce2ad855313fd002622c8457001103ae51a85531465031e0758ce50de605042bc80c692cb1ea4448896492c70ffc4b149738f861c9a4b8c4f52a4906460c8916492df01744e1496d94aa154c528496b96fa0e8c57149698dc2143c0a5887e927f4e3c7c9809b199d062649f8153127e062404981c092cb361422047018e02516a4b1c6e1297a4a043958725066e50ea4b0c5af11f923165e480ef01364a5c45c817f0532140c34288c50e4d1c462058dda8a4f092c20e87070e222cac98c8527072608ac07480ed02421a0401c802a8c3b036468e8bf302820f149f3861c8ea7174481b87050ea50afe0e6840f21361ed43d48773057e2fe24afc2a305361a04a60495d87ba0c124adc4191e5a4f041e3843892a30cb4498829886ab33c4369813906a9023e18f808e91e30ee4951408f811e2e5a167c3f1059d116e2108707068b0604a3b42978d264ada047cb570632116c04783a907560c74077946f1581023e22d8297011e0c3c18e83451a3a355491c876929623a3a1a2c437101222443d4880707ca2c7c52b81cb0b4e4e4c7ca8bf927c247c4162834514061ffc79688f088b70c7418c829708b61da4a588ccf1d1d1cf634992de8c3b00ac074941e88b7116c2058a9688b70f9414b830f086a20244488cf107ca0c3c21a88071f02023c54b8bbb0b8e07cc0fa816b01be30b44a8873d14050a5e5ab831d088a35542228757264218741d483e5011e0c3c5df8a970816256c81782f305da0bdc4ae8707135e401c14b82992282116c015462b8c563f224aecddb1405256e5df830f03622dea362d02708ae1b124acc01b002e06a2142c2f327bd09c6138828504f6098479542859e1a09bc77c42719ea23c0c1328f1e84db09c4136826f050a36ba136cf2b04da373a047c31f011d255e70a84dd1d8d023e18c808e84e33d446df82711e3d252671781b31ae1251e6e584831b8524460258460811f50844a4808f063a3ae44a389111591255603a81a092a70254046802a92a32a5c0ea8bbe92930c643554947875a0ebc59b461587d60eac30a4945823641b20afc01702bd11b625c924708d9250e0c58181014d250603981c6927f4cbc8dc80f0834b069423b493d808e037249ac0e9266924c619c8145253524b69fd886e9253331c1524919857e0b0415e8de11d722f6c73f491187562aca485d0a3233a041a309c61303bd240e27781088e7b070c0e3814502aa022401582b50e7923be04d81c68fb31f640374873856e3f123d0c09d09fa04223ced0390e4d1d662e494708ea7113441b473d828a058414c91408a97152c99746a987aa0cdc5e846a5980a10ca30dc4a90b390c8618c82af0ea633aa047c08f1765036e18e9462811f2e5c0478741088a01fc06d8a970b4630a47968283177e2deca1086a918910a0e18c82af0d49031e06880f10c36061406340db811e1d043b4844500fe52b4157831901b633ac1908a5681b7168c1f580970ea62dec52b935101b61cf4059869305051d4e20186f301a2078c45c814106b912360a681e4828705640a1848c8bfb030c05380d70112071a29cc40d1f1513b6194839d2975119e7c088b52859101e2d2840688571e840e3432187d22b7c206842b163e0c642338b7b279e0e8ca1e8321177d119e18c822f0f3a0ea45ab442b8622535a190c807061710ac233408f811e2e5a141c09b0642044408382e30a0603a41118f6f051e071a112c681044a0a9208ed31f02a21e840e1408f80fe0a0c2fe8bc50d26168c15783191aaa109454b84a90b8e0734047875706162efc29c8b7b023a295c84d87b50f521f9c5fc84ed016646ec5ab4539884a0c2c5df8d55152e102c0e685c70632025c817822f0e0e2b7c35c8b57200e0ea43b6847b02d63acc0f980070a721d622fec5fd17891a965e48f2d084603bc0bf81850872029c45c40978632092ca308097093917f62d18753011e1d5c15783191aaa4c846758a97177e12a42e38a57142a102c2fe8b7b02f6426caa587b5024e1f9c276850716ae2eec68a886a8bfb1d5c817870711ee1adc31586a4811f1d4c15783191aaa33ac54b85c714ae17f404747538136355454b85c7081608a45bd811d14ae023c3ab9321177e05ec309954a8c2b168c958411d880630f43cc85b101a2185408e81e285072f14a1086ab00fe2c7c1f385a31aaa2a5c205875316f60a0c56f831107464ac44398a57163e2b7c47b88ef16ae4bd40a780ff03910a0e3559421063a0a0c47bcdf31d550a0ea1085a326ee225c40f807f0d56508458f8d55152e026c3a98b7b081607342d188f710e6295c1418b57184e4bd40a78bbb01663dbc25c8ba2850712a444b881f111e0f9c1ce83291b7e1ffc15f82bd1bee12f478180cb09e20a0c61c91b51ea123de18e8eaa8ea701fc3559421163e355454b822910e62b7c52b875311de2d5a479c89303912016044802a8ea70ccc40242298e0e401c04d831d1656092ca30829b0ea6149c0748229005521ce0e6887291df0cfc10a83a91e06) (q (ReplayFast.packedGroup 6 0x45c458809d01362b4208bc3f31f2a4e4c36682c1022d16c62ec876917162e145cc8b6309fa316c97d9395285a0ddc26f8f4e87973dec04583cb0816099c7c08f7102d630bc21f85b1176e426c5b945b197ca022c2a9855f0a862ebc5d08b77280a080404e88bb061e071456d9469049a224a21fc705206e0d7c2a786b910ae071a1e5cb910aa6157c5c2835f17290e46386878886bf48cc3829037242208aa1adc26314c90b760bd888a852b3f5c12d865b0949064e7eb819304b501b6036941884c7022c2ec8423265a35547968bc9030a0a2c131831d0392224c49a91791189098e045828b127e2f240c2817f17f6160c2c08f2d1aaa108c0778f7b03a217640e481531126098c15a82010162096408187690dfe1c9481c885a85172f240c2817f17f6160479680ef0846024c04d82450722098a143c28b050e0a5418687430e4d0a2e18483030d6e0a2c106872684b30d7c1ad41698afe15d429440af8d322e32045c0af044e10fc0578319045e02bc18c822707fe0abc0458169033a16645e985b90bc2212c4268f8104b203443cc85b11f4e183c35b8c1a84b3002c16e86a882d3089c04583cb0bb205a43b480af06320abc06a8fa70df602bc18c83ff055e035417286931f4e05a4113808b138e0964390822713e91c864f7872107463f1a390c9b513aa0fa49a88440879727741e589c682d305a405746a99f72270221fd49913610b764d689c6844f02bc11382dd00ba067442742dd844e1d5c92f80ae844f02bc02e8227033b1cb421292c907fe0c6406a819d2a82205a0cec3ff055e0c6406a8201139a0b9442c819d0055089e21f805d0efa130c1138cd90aca1aa2113c77d015e017418c83ff055e035417282df1f4e10fc2ec81690ed21c842d9822705ba1bfa390c4c30e411df60578319055e017406a8fa70bb205a43b4877d0dc2113437f477d815e05a41b246fb8b66317411386fe887f10fc02e4269801616e44fc83b713b1089e100919301a609a40768226815f022c057805d1ef626c44ee89fb138e276c48e8be50aa6223c44c89c313fe3e043c08c732136245a2fac77d13f6106e4e183f997ca276a057c081015d0f7e209840f13e102be05787570776213c990841b13610eee1fc9264815f022c05783bb0b32271c4ed89c313ea0fd420582671f023dc40b583df140a30bc4f785f502d61c14616800713fe150c1bb935687bf102c13382d7029627ba1ddc0af07761bec1ef883d8ab629521efc4c307bd1bee04586fb077702bc21f85bd107a28bc52383f507761c348df890102d6289c1d7888a907b130c2b08b91089a15945c2443f811610fa3b5c7071201052e20e8f28815f022c978814b0b32271c4ed89c3140a16f41fa80af13de4f3c500876b0b5e113447e897113ed1dae50289c70b7a270c20b89ff0996211c9ca92fb09be178418f883c8297052c391c55b0ac2269c5db46fb8ab62a4a0a5d2f1029615845de844d0aca2e9a0a5c14b0aca1c84354c44d1495052e045843f246602bc0a585af089a23f43da89390aca2d9a0a5c5bd0ac2104c1fc808b16e605c449c9375216a1ed443d897f0d621b9c6288e5324220cd40a5819e887f1584547844d0aca2a1a1e5c9ef279e28121ddc5bd0986102c520843f145d0d962b08b9086af27a42b889d684b3102c20789e6844f13f41dd4201856a03a425680c50161067607686a882970c7c076814a832719942a7414ba4c60c1c12c83dc8117022c7bd8d55109d022e0c9814b01160c6400585d9033a3cbc0e8821108460ffc15791d5271205a43708c84811727440a540798116093403c41978b36165c4de414b8296064c66c876a829735540c986e102960c747bd85d9089a1da437f419189ea2e820a5c19313fa03bc37084230bb211640c8814b17d60f2c8cf81970402411481f89090455080622c820112d200aa100ccf32412089c115874928b1065ea068ccf24d1052e21186e101de11640c889fd1ef61da44d5814b07aa0cd41e88303040209342c0802b053202c20a5c4230dc203bc22c819113fa065c0a5844d06d20d9c1e38303061240cc391419781de065c67989de832f108c0e886fb06ce0d941ab82b50056022c4f9419181de0ccc0c8819713bf27b401549ab93563bfc1ea83c713bd27f622c817c8e4745e439149dfa452277c305920c93e7482412786ba93bb01740058a008cf7017433d48d18dce46fa33dc67b13b91dae2dc88d08cf7017436189fc849f093c33d82a2848315dc95541998df609020c9cefd0de61daa0bec0ef08464fdc0cc819302fa27b614c871693bf541c91449aba2f21c92131c26328151a0e1f9859b03b519f633e868300dd234602e859917a617844d5884c87970f5419983ca87a30f541e840098a1607442d788d1095600224e8c0ef0846074418c82af07fe3cbc06a91d51539273618c82af07fe4d7a007c075001d1c5e15a91408c17182c303871693971a1415249b389ea2e124d8c75f13e926b684d89ee93571ea444049a78aca11345d049a5821e043404482989347024c402499f8692071a265c3f7099526762cd85951421266e3af8a80933343bc7b8499589e62b5208bc1170ffd264e528855f149526462798a4c931f0fa44998d6d086a049c6708807013a3e0463f81c4931b224c1b448b1911e22647c0878103e622c49f0498b81aa) (ReplayFast.packedGroup 6 0x142c3a9405980b2183c5c847359f022274329c6532859183e02c8a470296150ea408b3883371e9c3d48f81109a066c2f041e987d2091c0f4880685bb0ea46a9421f873a0b7208bc14b030e241c5a54059908a087c02c811716320fa4205814b288604e42af87a912662024187935707522a9c586809b0c1d045e422821f00b2520420581171f02099a08bc3e908163dc40b58117061e0c4456b809b01b624341ce8b72822f102c7b8816b1ada24cc27a81270bda2e7202cc14b15de052c5a783e9081616f40e681ab0aa6157c5a1809d0996150c1338f7103ea4d5ca0280591162045a307c6851251061e1f4859b0816052c425884d10a63e043d4880d1ee2076ca02816b024e061c169c2d315dd087e517884514a2087c39a840b048e5014307899314820c3c04d824b28d11e0642588531f0220347b882471e6a05ac3c048458046052c53788450f11211e4838a8a908b2a3ca21855f0f52202453282471e6a298c53d81ad150d209e40482470b723cd45318a9b0dda29ea407c80f15fe510c572480f99321a0c5c3813916611e260118a168db73e0444e86da8f03102c3be80db14811df63078a188edf426c5964721a00e10741a2802a8e13115c115467586520e7484443d9a15a1b74a90434187da10341ec83410edd0d66331911c843f052c51b40e7a1a645ac07382450126109c2ea93db04e9008e10f90d322d6039c1228093084e17549ed82750045087e10f83588c2713bc087421f8c263cb410f877d0c832f945b643598e42087e5fd821f06de184c01183590e8a176433a87690c821c2435585750afe16640a58780843f087c3c4836f00460d642ec867517311e2601184290b32184c3a2814b0bb22fec10f857f0aea1aac3b48a590f031e347748809048e1f023becf2d15f51c867968a408e130dbc2ec8efd0cea2e52320cefd14a90d663208538843f087c1948c4911461fcc45087a90dde10441b780230b6e14ac30985d908462fec5e480ef06b20a2c2c0816b030a203c1c09503073e08ec33a81c904ea049c15a80b1060602cc18e8ac5143e165c1f781de843f3124453882111421ea42db861302960d64384821f15d11c2651b8c99169519d65e48185051603bc211831f2782256c0878107078e23148bc93068c271234011454ba82e2f0a29cc50b0a9513361f28538891b2f24100818502fe12ea011c02306b32fec5e480ef0aea16040c2817f05421334246802a83c3052c57740239aaa0d640a5842318520a2c5fd8bc901de3cb42dc858302d606140bf877d0b36008c3c0831f0e42043c08384ef0166178441387088047166c2dc814b00461c840f08b7117522c5c5c786750f1107862cd81d103c22e4c3098b8683c3166c0a58845108e178427781e10211211e425884d113a1ea4624950d15ee02ec5b4484596362dd45d684090f130e74641472196522d445a68b4708221bbc2798c1c8047166c2dc82990212041c277830f0bc2212c429889d101a1c841f4891500462d42390cb930e422d72011c24700462dd23beca3314a628f452783290dde4224a81839d073e08ec5218a2108330c7c4af435988321e245e4817f030a30a42dc8f2d01de0a2c0a5877d108a211c2a983591246510a1acc14b06b22bb2423c5950aa62ec45a48b6b027233f23bec5b90b2a052c14c87a10212041c277830f0bc21df4426951b0f5210342049443165d1e26614896c8c27052c5998aff017615645c0809d07de3cb45ae8c4911421ea43094539873a14e220cc41903a2052c3c448458aa6052c4238c2917122c0405d92590f5a207c422484798522cd23c4c28b17f62f24077831f0b0606140bf810703c307840e4478185162f24077831f030a05fc14c81068efb157c5c1472198922e5237dc0cf09fa025408444e18d3a29321ccc4e107311b364ac95331fce0372354c503252d0d5e425884d113a224462483568d3308044d280ed05324b3c01540c981922d920a5c08b127e052a131c88f11323e043c082628c1f50141888a2684c707cc08acf81039a07d41038114829f53f4435414b84c6053c045814b0b1e0e421dbc84d1122247c545414f8116052c0a7860f0332347434c84a7076e426c3da8553112215c45d543b78b7a0edc5d74699963a154c58c4199829e10040e78333083a066495c460f8116163c0a5443fa5863dca1c8ca8f0aa62a4a1bccc4914f507a62de859b0fba178420581e886b70de45c5414b82960d6c0a58a2f087e052c04583911632102c21485bd0bb2211c2af8b21161a316c37383ca887f052c21f8a2e8b631a0483e443f82960e4458c808b0996154c7b8816b087e2c721c8c14b1ef62c0a1afd2330e0a40dc35c86b704562384a0e87268297098c0a58a170296098c547826302960d7c2ec85530abe3dec3b48a93150e022c7bd8263072216e44238543150220fca028a9b08d64b2c342945086bf2a3c2a9855f15260d7c543414b811616c40a585990bb20fd47bd8769148e264c52c8a510aa629541c88a4126a254e43658c850e564e148e183a3144d16c60a5899314a20d7c2a98a548797027464288b12599052e2cc8f7b079616c45c8840b04ce2ef416b814b16e516c619f808b0aa6157c2d88333083a0e445ca8bc3081648d413345b18b7a150c265884717ca0fcc0e681ab0b62102c1338f71280a10cc0fa80590622)))) (q (q (ReplayFast.packedGroup 6 0x3fca0d4caeb002103663b1924a8183283ca408a8280b3345404e94d9038e046c0d4401180b20044581405980b2004401186c1150102be1f6821501b101660578b8b002301641db84410d861c2c260809d018243ac31b801115ed18de2cb86d30a3e129a260c70b0d86165c22080590c6e0edc05784c10f9a2c24369851f0fc62bca3e6c59707d616f427b85e11096214c7c0880d1ee24d5c0b583a911de157c550470b82960edc57746c3888201641db80af02962ba42cc86c3013a030458786d30a3e43ac57a46c3815e0edc02c84c1160e157c587444180b20edc36186f708822c7237bc1511a29110631b86c3013a02bc0e3816b1ee21ed42a988912aa61102361c059076e18dc36181e10b2e16f437b8b0b09ee17842af8853162e203408e824715f11bde02c83b70c6e07841f585bd043e1bdc08e855915e51bde2ac855316111b0e0a583eb0c6e16f41db80af00b22ba4588821f0aa62bd408e8b0e8183054463e90ff08aa030406b46378dee0ede1db80590c6e102c2de857115461c2c361888f061e13bc7c08f7103ea05ac06f81c7021a02242514637876e241c01189208983054428583d921fd0ede1db80af00b21de4057859900b2052c01183b70982075c4078bab08161b4c31b851f0622290456a818f11dd1306260877982a243fc02380c10f9a035c2f644c194d6166454484c1112a1fac41d877914bd20ee36983e7062208541d4835107721f5a3bcc09b21d607243bc8a74876f21141db8059107605443854845815e2ebc1db85bd00b220ec1f380af029604745b6821f16950ede01180af076e211a41dc79f0d8202bc5d780af0aa62eaa407c14b169520162a98a8e8f3f008c1c8479b87521e7a3c1c4092a891c2e2b8888f1f022662260c571126e1e6c53543e38b321cec3698b908683223c44c88210db617820f4c88f28aa129a08bc4250e0e4e1a06cc39f292502be02c8c35022e166401185b917e60f1c68e814101b2034c0a58b9115022ce4678888f11323e0441085e10abe13bc5c280af013a037c45a81f08323157c5c8411780b22fcc1e383e31a3a050406c80d3022e16f4205859906ba4504057802b09de0224260830f020d045e02c8c351a3a050406c80d300460d743d08a870abe2a3a057d141100a042202cc70b0b36072c1a0805901be052c2dc8117032223a43fe85e10f06104c207884b109a02bc41187a9101e07a457e8af1095220ec66b87e70a762c020c8c70b0682052c59c9481172221641a0870b02962ce4a408b91108a045c2cd805901be1ff4207819116c5216627a82d2908b045c1a085b90e16166c02c80df02962ce45cc841307821ff4a2184f505a62e4208bc341022d1df608d81668ea70c74a3086988e170d0452346f7804629921a0c6f700b20d042de80df081607d43da8f81100e1d4c0a5870b15dd1d4e20583e90b7a037c0fa8f81100e10d43a987b486831bdc1a08023108a29923b7c18112611d4e2cd896486831bdc0118a650682052c0118a6f0b361dbc404880b0f522084a2185b90ea617823b7c14b004629bc01182471e6a29ec1148a628683008c2dc814b14de166c1a0880910161ea441094430bc2008c3a9c4f5151e113454343419e6a091c2dc8a9b14f6298c1a081ad13111bde3c485bd00b2037c20581f50f76229c7c08807029628dc1f2824726ae0ea43be86f70e2708a452046f7881610d41878a4114b2190697d86b10b1910fe2f0884b109a3e043d4843f1ee1112e209859b039640f42f087fd1096213427188c70f190f063d387a90db654921a0c59b0396178442688530f5220347b983412a190d6e19483c1213502be05789271719061e3d3888f18d5036e0b5888a817b23f4404405981b616f405e8059030e166c581835b0b361454225844d170a13d42f089611099112e2ac82d3889a2e120f4cc991715064610088ba830f02f4523411780462a0206dc023150202f63a980590296061c0c880bd15de2c4c08b8b1d01b62c8466b801115f5036e0a58aef03d22bec0c780db154e0ea42259056822f052c57783e9081616f42ac8519161a2bec04e81ad154e0ea4445890d02d60c3c4c081c4817b102c16981170dee1c4c462876f0c8206b466b8adb017a2eba389c3e9081616f41ce888b190605ac6168bae8def045c42c87810e261bdc23e87e28e27102c5d7871317852166205839d03d2320c5da42d38816052c2ac82d30a321dbc32081ad131e0c445f28ad48edf2f945cd46f78dee1dba416c3e910b11bde3c0840b035a263c187831115aa1bdc571478196da249c48b476f88162e6c5d38b670e27535c18786f685a7102c5a58b431932535c3d382d31f0206b43b74191830e1d4c0a58a2f146e29343c08906830f1d4c2de805902961c4c2cd818715de113441583bd1619061e389875300b2061c41688e10c1e11340c848e1830e113428c855904022d9c45dc70708b21c82416c44d030e22ec46281868323166c2de8191105923162cd85bd10560ef245dc40b0b7a2e9c0f4947d010a2d9c376831115a1061e2cd85bd0296061c2f0844d09ea2d0a43dc44d16851c4e5178753029628dc3c085bd00b2113452584f50e252166445853712591d4e02c8023029629bc5328a170ea621165458c990f52209e42688468ea7166c2d7844d150e1564549850b0f1a22843a988268c1f) (ReplayFast.packedGroup 6 0x13bc263809b0112024c37f84bb02c2470406b9301078a0b7a263c201021603b425d816110e1130600883190b7a036c2cd85e10abe213225fc3310722176421f84ef0ed208bc670938501361a143c584a50a8e1ca2198c3910bb213043b4844d0bb207b42eb8011063210fc277896306d60cc404d80971b922e9c5d093cf16cd0cc60278011087e13bc06d86ff0dba0cc46e484bf16850cc606a95410b5e024c11b82e3098e0cc225fcdc9097e2b42260c39100220c6421f84ef19c208bc04e84c0887f16f406d859b087d08be06d8ce1013a102c008831900b2265425f83a309e62db41178b4a89831a141518fdd09490e46008831900220a0c54085270b2a004406a80db0506183c04e84fd021613041c88a6f037e46e41ae460f8b72036c00882830b3626242f0884d1f720ffc53780db00220a0ca408a8e8b2b004406d82830b3611344c48dd70abf16bc10080d51f724b6c3c682db0a1e3eac679901a8a4f036c00882830a4e211c4268fb907fe2a3ca408a6e8a4f149c4138011055e17643d488911f724b6c7b98f9505b20b6c09386cb2a32114c7d58685270a1c9c3b4820d0e921a42293c8270022142680792da89ef1a4c95344c1a9021134547419183222e1225fc40b07520162233c41d055e0c6404e876f08ce042c1818255014d119e3b7845506b9112e1f7884d228a214a220c749106d10662dd859b1bfd0ede27180e301c2200c301853d0d7e14220e2c10705c6026c049823682b321ac42140db802244ec0088321148e05641db8a170832036c52683e5120e214c4069357048e0ea43898a2681b716f41f28201088229443078a55043e290438987070e42289c04981550752036c0e24441802216642a986d30abe295428f8a4b206e1c145209379031e1db220cc3b7142e056452c85990b7a0f9400884190bc2264427a86db1496223c2268cf114a1106642580231ffa29021dbc283002105660088319083229341db8599146e16f41178a4108821cb421292c909e605642f08a2710a60e8c25f444180220c6451b822f1482106452683b707d62964011890688330edc2cc8a37002203541f583ff06320abc0ce86232a820b7c52c8693027e4ddc018935114810ede0088283142d0e1612e897886ab0fbc1aa4325883a4c52063c59f0709021e063808684730f943c14227986a1de203cc0ed00f107c618e852683c32f4c03f41bf819a27320cbc05d032d066e2de875881b3166403f40c18356089a02ec1ab00b902163ae808480b30fa448640238eba1f72008c0d9047216f402c8023013a004466980c1076e2c8423381bf145d008e00880c100b2334c0cd81f100460c9453285bd076e28bc58684f703c10ede060819b162507862f0884d112207847ca43258182008c008805919a6066c53285bd03e2176467085030bc2212c5908eb50e6a50ac58e87e30f0107c62cd85971455066e02c82390b7a066c2cd80c1029611345778b0d03e225c211cc023018229920f8ccc711fd066e060801100b2334c51740c18182036606c8010818308e40f88059033602740608413089a2f945da41f1802201640cd8cd3089a1aac0f8876315ce29320f8c1f107ea004402c819b013a071c226859902d608e4192869d0ae2375444786b11f0207dc06f833d882e0c7c7ff92f6864b004402c8cd3149907c602c801119a629620f0c6cb0ec600120cdc01103e207840cd41f183e200440cd814b17ee1d8c6678e8f064a15647e08ad0864b22ac5a941f180220164669819b17ee292c2ac8a5483370164008819b013617640a5832512be23bc039827525a605140aa81f0833708e402c833d03362b442de8ae317ca2b542d7838989ea112a0cdc14b04720cf40cd8b43042a333c73f839f174e2d9c47f83b711421ed43298ba083370cf411c83f30b3616f402c814b199e0e2410a8e7f1d1e0e7c2ac841908260304220871f1d160d2c0cd81da888343d47428e830502041473e441996fa0edc5e1438987e6166c2de851503562d6c5f284130ab22d2c1318b530b5e0f04635433d802201646698a4b144e333c0a5801100b2334c51b82150ab229543f18a41073e39fa11cc01100b2334c0118a1704722f942268a8a847308e404d8023002201646698a170296106447792d300e62f940b08201151508e60118a87029629bc531821514c629bc47385591cfe2a4c1cf83b714f507c61ae82010d5107863b1925283533ef411c405980b22c640d4805903c252045174183867a460a075c99f039101660088aeb00b103062de81c9038e049c0b595490d0501660c180c10b7a0164075801102962fdc1db8a51177a104c0f8823191de4b4c0b581272a9507c65b98ad7042a0e7c73f8231233a48c474c41838b2a0164075801102960edc220809d1a2a3404093818302ce01240f8948114820e245134441a902264a060c023151e008c075855f018202743c48139133a0164008814b076e34540e3818302ce01240f88a7b0712298a0f8c325139501663cf80eb07da008c0a5896d2902166402c8bb70ab22e7202cc09d0b7a016468a81c7024e05ac0c081670086076c3d387a91f0221340f885e101be240a075c0110046052c53780eb0b7a2fdc51b8b5b169e104c2af892f168503ae0a58023002229bc07580d9169e16f42af8553167e2d54209892e876f43ac61f9537013a)) (q (ReplayFast.packedGroup 6 0x52c0088a4681b3065c06d89c70b32065c06c85bd0216520441585e109ea02de0cb800b01b602da085c19701b600444e140b7816e27fa06cc14b05b900466aa8011032e002c06c801d134e156c00840d98022158420d80d9151e065c00885610836002c2d980d3176e1c141d5859907ca065c2de840b26ae222c09e880b02d61a4c41093290db2178206cc19703aa2012008cd55032e002c06d801101b2007450040d9802216640cb800b0b66034c06d841b0e5a080467283d9140216f420585d10e0a40dc4ff86b919e21b4c44788991f3a3e04410830f03e644342f0816b01be13bc994854f021620944a988568023065c00580db01b2065c2a9800b0b66036c20d89c519ca065c00881d513fd10f621089c88837065c005841b087a007638285d1039e1cb428590190a9212ac2568841003a02fc32f8755232110f60a5836505b9106e0a58b950296065c06d855b13e90b760cb82dc87f3294430d8a4c8663290452a85d1293907ae0f383b503d5052e7ec81970296036c19883f917ee10662ad8b5286630cc40cb800b17ee1c8a198cbf7032e036c5008763032e002c97080db0662270a1fcc1970296279218dc31b25ca49fa1f1c19725c2002a1ecc1970022271a09ac13514a10e1e299800686e3019c0d0435b839a0d6a1abc33f286d065e0cb821d8eae492a0cbc1970eae1764222932108e1065e3ab924b109e1d5c92581970eae0dc410e8357041310949c7903f181e18f4104437181160d5e3af8b388663355418f8331205e1c1c2ee843d078a0d5c37994590e110d5e02e89fb197a276a198c33106ae156c4f743578ab6536c4ff80d921361ed43d4925f11010cc62ad89c6832f1d5c9258d550eae065c1988863043b154c10e41979aaa266c0cb94db043a0d5c224844d0ebe15645c24357a1361edc3f987b90efe1ed43d487bd02f6103c19481cb0b6e13cc64c835709522414297852d070e139c11d86b106e108763af8b90832f065c3ab924b04390e464ac877c86af1d7c58143318bb21fe4222421d8ebe291a0dbc21d036e09a609781351485088e92384b8843f01c4083420d95e22ae410a8b22832f1d7c0cb41db8302454a0cbc7572766065c2ad89b0832f1d5c9d98197186a25d20cbc3210eae076c9d98703032e2a0410f88e90d56112429585d90a0611cc106421f991e2ce410f86f71721087e2cc8449039a12a4369859d1606223c674420d841a11a45c2420d9eb21a7458141e187b24c7a0edc7572766213a0cbc5d91aaa1d5c9d984448257154c00580db13fe03662ac80b7889a27da005c12b01b6017406c800b016e16f418f8763276607842f0884d0f52270c2fb88808257017406d8a0500162bac00580b700ba036c4fd841b28a6270a005c05d01b627d406d808b00ba279406d805d13f6036c005805d140202dc06d83e50b7a017410f81e10b2e02dc06d83e5081616f402e87fd0bc217e406f884b10a60c3c7c0880d1ee24d5c0b583a913de0396a3189d2816f036c095820d01b601744e380b717f615d467285b51aaa036c02e81e101b209a433d85e106ae039411140b781b6017405b89c6825701744e340b781b6022c02e89e501b601744fa80b700ba036c4fd80db12de01741fc40b787ca036c0cb800b00ba3c6c35889c30b7207842f0884b109a208c3d4889103b604ac4fd8a01119a12a42738f950d9e02da16ec0db13e90b6e66782dc845f2024437422380ba002c4ff85531401083657580db00ba355489d85f48323070c0e3808902c1036e008913b00b30834008831900b2036c1c8822301aa064404e84fd0216037c117819d050f150c5c8422f97324e542658b908323083402c819084470834008831900b20e442de80db0b3623a42f0884d11220fdc7dc83ff07c62ce2106c223089a088c04e8011055e0c6402c83910b7a036c2cd88e90bc221343d488911f724b6c9f08f9507860ffc16d81270d961064a8c8b9908a650dc3429469050e1c9c17f86910419088e008831900b20e442de80db0b36088c2af884d13661782111c011063201641c885bd01b6166c47685e10a12213208acb5b07522b8a02cc39101b6166c00880590446035418c819d087e13bc08a87b51f02201c82b855f289a22245a74115884a0abc18c840b0b7a3dc40fa816b01be045495e4225a6c21ed2111c011063208942778ce1013a08bc3428c9d28d2088c12684a508f61c1481b821b0e4d08960088425055e0c642de80db0b361764a7385e101be212c42692bd1f021ea47b8950d1ee605ac05981270bda140c08ac10b013602243b693be80b30e4420580db0b7a07b400881ab0bb20cc418c822501aa1da408a84ef0896027402c810b01be07d43da87a91ee6049c2f684bf099651345a744bf81aa0c6404e810b01da550410082af07fe06fc8dd82df0056035c09f81230bae1342225c011063206ac06d811509de0354225809b01263e3c37f444b881616f406d810b1162037c7ca81f50d96132c0028b9c822b16f42cd81150bc10896008831906620e442de80db0b36089404e844b0bc2088c117444b909621347c087a91ee23dcc0b581270bd908962ec850319c220ba08ac84d0f523dcc4258f811ee2224420583e90b7a166c2258f950a360452111c2251396088c2324331872200442ec833106320abc25f80d50f2a08043b4844d0982) (q (ReplayFast.packedGroup 6 0x16ac2bd813b16962eac40e8b6c8277006492b87610bde140496e85a902762a4c5438555151d04ee08a80190ec24b742d485ef0a02070c277857b03da0a1c0c584a90275062e5a98bb7103a2dda09dc5c703da0fa40e5818b02760d04a6d87f88277141c59687fb0275062e2058b4f173a2dcc234817b1ff606c41ad8e5501be0c3c15384252819045600c876125ba16a42f7850114aa292c2aa8a508133186c5a74019803202640c58bc3022a495c54d411596b60aec20585c304622b8c08a8215199e39fa0c5c0190132062c1199257152508ce5a9840d057617241188adb042a0ea46638e7e8317065c15d925714de1d6c119818b14f6133433a82dd08d5062e10084ff24ae1d4c0c58a63151e08541d4835484672f9454541ef90ca2d2a0cbc5c1081a072c2d3875b04ce3e0444e942d272a316c97d853d1305026652c8a550132495c50b4099881a28dc3ad84ed1482026427f82010ea6289c1d4818b06221f5c528418b8ede06440c584ba81331d6c0e685c1149a12a42d18571111e2274401852f18b500661198099163a2f0c206875b16a6171492b8a9304622b6c1d4819724ae2a4c18c8bc30eb600645bb83571341070e9168475229220c2095cecf021714d429993d12859006618c841d0ede3dfc0858255003204aa04cc233038613fc45785ef0eae02645908a9b01aa07bc20588d9022a1a4c43c409989fe17bc3ab88af01322bbc1298a64813313fc2f78757115e035446c869306ca0e241298a8f115a169c09c850701310e265379393279e223c7fe8b2c86cb035446c869309fe16ac2f481ef081a16d42f78757115e0fa40d5851508b20d941298a63115a169c1d4888f2562227418792cb189204343738a7b01d21c821b2c3e914de169c1319392868314645b9855516cd0a1e969839111dd070e92b823303862c8454d840b0b8608c408a8319050e1d5c2f78501174e0cc61b584691d650a1e08a9057101250dc96d41c384661d6c0e185c107d2072c1298a651516169c1438a7b073a0ca437784cd189219d405b94411142228c0b586cb151e1fa43f988ef0b520dfc531825f069e12a409387bf0fcd0a1e1988501150e15541438a8e86632a2c25485a70b82072c198888f113a200c29792ca86630c644568cf10d262a3c3b7846711ca042a129c5190b821034118825315f62b0c157831907521e3a129c40d28fa4bec35885c104621074129944d07521ed4553914301be3c2a129c5c11059070e5378aef0b4e1d6c9e78b2d063210747fe8f7f0f4e223ca8693e11f2a4e4c05981270d961a4c0e481c305c60e3c12987268467495c11942dd82d623ba119ca55142e08cc51b84ff0bde1d5c52c8a2f09da035452088d90d461a841058319083a0d1434c4233946e293411982d38eb62962119c5a3039a296451784ed148208cc143c76f0216006400b812b812609d2085c319055e0d7408580a7025600aa119ca5107f2339a109c07122e107be04d83b0832f29545db85a1106904f6004813c82fb171c886414b9192321c30640998da6026209ec75b153104de43f857f099e17a2095c41d01620c0c184868f209d042e20e825521f64f9a06dc1ef26920df206cc6d319e2223c7988c148183002458f40b7a7b21cea045c00916ad02160048ade80b31d6c54d402380122a5a008c009177500360048bc480172e5c004c009027a022a004c00900163bf420c819701b604ac4f1400b801229bc00880230b7600340cb800b001215845a785af089a0e245a140118012065c008400d8012003451b4023826e0026011859b032e002c02c855b0aca4cec09787a92262213436580850b5e11345d0850b0a52012c0be85b90bc226241e08009174d021602c80230b36065ca40933b016e02142dd8efd07822a3a042c19701b6021205bc55b032e52045db40598046065ca40859b0016036c06085af089a0364285878d109a02dc02c85bb077903660cb80db01b2156450040d9832e036c4fb40c18046065ca4080db13fd008e01185650ac200340608a4b032e113400540c1801a2942042c0091225017644e8f8108264e54a1692fb18b6081c1db4023832e036c4e1800d801a01740608023010a159443d408580460034060810a8047065c004800d004610a41d585d92771008e1f1800d00ba15941698365001b065c06d8213001a271c77e8a00801b1664119814b042603642dd819701b6022c00589e514020f94011844d010a129c4fb830f001a0f4a119c0d9032e036c1194023881a16ec0cb839d0046505c3e994e0846716642dd808b032e27944ff834119e1084e0cb812a8297065c06d83e313e904f60cb80da826f00245ad40d9832e036c02cc009140900763d483ef04662f6409b40098012065c045814b00b10026004801d1aaa29ba00ec009032e002c06d89e501b2130c2ad8a3716a60074085c561169d0366004814b1671004606d89e48013065c06c805d0216166c2ad933b0f62226c00883ab098630ec8f883b9061e4a8c109856127261a4c16482011316299458e80091631004606c810b025e065c2ad805d0356004419f814b22621b2c09e85af172a142c4468c2c827b065c143410b81b20174008810b04021584528883d00130364004805c8217004450b801102160f9406c83ab032e158452885bd03aa1ba4445816b066103666aa80d88217) (ReplayFast.packedGroup 6 0x2942e1909b2a96500c3fc409989424162047c4dd1d9100061ba86bd0eea1be400088870faa127a02bc08b00ae495c5374057835a28dc0478b390816052c02b8b5302ba2d3c0cd809913c9066e2e181730add0576045814b011e1d845ad81ad00ae2d4c2e187571672102c51b894d0a2a066c4f28173184a4dd43da87bb1122229c9c98f9525961a2435e862502b9088e3ad81868297022c0a589e504462d4c2f785010aba2d0a111c9e501164bac5a7808b0bde14042b18b428297088c577808f167206b451b81cd011602942e592eb2ab22d3c2f78b4b0b4213bc28085c709522d0c23680b3056a23d428b890510061ef440d84f70b8e023c59c81ad014a102c0fa80df02950ad62e384ef011e2ce40d680a508161e9c3d68f81103e07d495380df0d26052e18c814a8447023c59c81ad146e022c15a89e5014a172c9759559169e17bc5a58501017632641118b42856b06b451b808b03560ad45a985cb25d655645a78163169604c405d8dd918a6480215ac08f1672102c0d68a37011630943da87a919322d2c156c4ff0bdd023e91b808a80130024047407f801201fa14bc009293d0a2e00494b0850f0024a104283801226a2131c00909f1094e0048566847f00245cf423380122efa114c0091405086e0048bb2838b00245bd41c380122e8a0d6c00916ae06b459c8767035a4ecc59c41ad80122d5c2d68ce515de070c5ad81ad13ca0f9c0e28b2d0eb631b20e2c1c316b6086c1148b530eb60712114c00910a22d5a10dc00916ae16b467281c316b61d5c0e28b530b9642c427f8b4b12fa168c44781ef89521f420e2c00916ae16b46728aef07ce070c5ad8413035a27946128d6f0f760ebc4538ab5063a19020e1c00916ae1d9459c85cd035a27942d687612ab2495492d8b4b169e34f45a9412b8dce04aa0d6c00916ae06b4014c00916ae16b467280290bde48dc27f8b390d561f043ad8ee8835b2cf45ad4187882617240b288a10f6a316c0f986e70af9015e0048b570b9628dc3ab8b390ec22d6c02b8b4f0b52142c651818680af28dc1f4840b035a27946368c4f12362cb43d383af00ae092c55a41ad8a2a00242e48b57146e0fa420585cb257e08c45a58be515de0c640d690eb083a1c349cf8093068a059a0d6cab5165a0c2c1d18f24813300a40e181ac805300245ab802914de1d9c04c402980122d5c2d6819b169e261401495551685066e0cd874519a6026453741c380121d9c5ab419b80122d5c2d4819b14de261429c9237035b029459c419b80122d5c3b3800916ae16a42e38515146e06ac3ab8b39014a102c1f485cb0a161d845ad85a704c6328c3d38c6a813300245ab876116b61d5c2d68ce501322bbc08e8227186a2cb40f78b52813300245ab8b4f0b3e16b43b08b5b167207343ab8ce50336172c2f18b530132223c4be937701a60a5a04cc89d013231245a5861d1659066e0048b570b3e4afc2f48b4b12fa1f0427784a9112e207c25b41378b5223640b08136822f0d2c0dd89e0814f06b40539491062a05541e2819b1106045c7fa419b814e0c54471418b970a05f63ad8ba6814f127418a824b014e0b64079829a82d315046cd40a7862a524424e82af083a03b41b080a70672205c1f08fbd1072325a0aac2af294e3eb20a5c0e723760abc45c8107277e0714785814b1f7905162e5856c827b1cbc398806e8277470c3d9413987d242649f541198ec20464095c425243504663a1930c81cf0f0c8d140db8c6230da05cc4e51d6502de0bd8f810fde036a052c009015204540528a57177e2a5c0048b5701ce2dec05b80b881cf00242e1840b02f6146440e8bed2a961d5c5dd86e7024e1094aa18751043605a205bc0090b862d5c1f5808f0e0e108405b822910c62b7c3ab83a911161c3c3e240b980122d5c1f58b1f01722dec19482bf036102e60048b1f16ae023c11482db15bd02de00487070b86102c5ab8bbb02725204aa587570aaa05ac29f8725174610f433f86e4814b0024054811514ae2efc0048b5700123e445bd839d065202945d980b70b7e072c2838c090fda2412052c00921a605fc2ea842727b6023c14c80a51746155405bc0e7177502a60048005022a295c5ab844529022eea002c009022a00147968bbf16ae11145e28b7b0cea05ac5e4400580120454002808f152e2efc5d98769088a2f14226836b025500560048a56800b002408a813b000a3cb42d284b3011e005421180ef05160a0c21c8107056a24f200ac00907d24b4c04d88ef024e05140aa80f1048a041c05980c303be1ec444d8bc500121d6ca109392800b0024a6a85a507d2072c0028015152229b447c8a99027a29e42e084a90dde21941ce8329099a312433a80b71142228c452816b0d9e1b443f488910fce1dcc3f9877f11de4e4c29d837f14c21a5411f825f0bfe0d3c156812701520704274809d09e22a1200ac009033608c45608445001212a40cd85a507d2072c28a9057111654c440380b91006046402e85311781001600494d5152e06ac0cd8231125e00241f48515011e001400a8bc115b21d6c1d486a4802b002400a875b1a422e941d48330802b066c1f48be506d60054759888b08d2205200ac009289a0ea43da8aa5002a037c0be40058012066c2d283e90a2a2d641318b410eb63e543658769000904ee0048a57022b045400c92dd0b52))))) (q (q (q (ReplayFast.packedGroup 6 0x92c4858e871d5609cc75c42f98e6e3a148ac8e7e84d3107494c41b785f244da09ac1b704d228c2097c057025e04d2000c651000110660dd8eb287fb0ff473081b31b3d0ff60da81bd1af50fbe1f78e6f036636e21f7c1b5037a35fa1f1c3e70eb6324c21941fd87fe0b8c0fe82de848b08040778bc90df609120fcc0ef04fa00240fc43d3813a140408843bb82e64dd202ec5c900b90dfe73881b31b75045e6d286cb024e0da46cf851b022d0c8e191848b091211fc6e24323928e123c2428f56811f023c70b41ff83fe396a158c577236108be205822e835f25240dc81af1af108be1f5934e844f0294565421b80ae2a045cc8b6312ce2e520c4c57922a105963e790b081870ac406180b1095e22fa048c22f000b086c0c4821b012214045cd800500fe05942b18baa82cb004c5da821b02ca2ebc28585cb000a01fc20682270eae328c403822319ea0f4c526422780262ed410d816525d62eba0b2c00502ca01fa048c013176a001403f821b012216a48418a8b064617cc5268223044d0c8e10d800500fe172c113cbaf02cb54a43dd88a71f02201c002807f0b8a10343ad8cfb0c4233d49658b6d075e015c37383228123001403f821b175605942e5809082cb004c5da821b0be629340b28189a4ae2a2a0b2c00500fe171420693eb0f4e3e0482081f31c9a2db40b58baf0e1a46fc42e8056829f0594404401384361d340098bab000a01fc048c557175d004e63a821a800b086c1bf8b8b0026015c7cd8a4d029e2db4204800507462b54969815303122ed40488a8b0b8e08c20c4c21b0026015c7cd8a4d029e0dfc5b68b8b000a0e8c56a92d3024e4f843d3889d0eb650ac6248a8b03122eba0a7c01300ae0dfc10d8f9b029e089a1bfc0130776015a009c33f002608be10d92371715004e02b822f149a00141ce801316d908be214805703ae0294002839d029e2db2113ca4d1716086c2bd8bb524fa2a2c05288c106fe2eaa009c21b00263e6c5c5805707522b54a308f89054202820a7c21b031e1c34a9b87cf21d642c424c87e2800b086c91b822f00ae086c5c580050af62cf45b68a4d029e20745d54005971608bc02b83f1176a10343ad8433100e20244488cf1175600145268227023a2ebc1fe8b6c800b2e2c5da875b045e015c20683f1086620244488cf11756086c0eb8165000908be11783bb8776086a117c21b1f3629345c583e3176a1d6c43783f9045e2eac0a78b6d24fa032454543e39716086c7cd8a4d07ee15ec5b68409029e0f8c21788090f520fbc9f043f98b4e10343ad886f11f620243658891027508be10d87570ec222241178bb487df049c68a934287c7086c1878bab07c62b547b283ff24ae2a2c3e287570eb617bc5da85010e9a2e6c2aa8bae87c7086c1f492d3024e4f843d4880908661d5c2f781578a021dc20a7cb8b149a053c0ab83f8829f0e741d18057029e2b520abc3ef061e086c1f4886b0dc2055c2d38baf07fa1e9c1f143f9843616a420483e9085e201c1fe8baf0a16302c1f7c05706520fbc1fc8a8a87fb22747c0821b21362a2c2e78c8906ae1d5c6248bb487f3086c2d492dd176a31941118bae87df102410d85cf19120d5c3ab8bb528fa091c624880902ca2eba1f1c5011a2a0274935413b82761caa1eccf9b010201fa09ac13500ad0f4e66c80568783103432543bd900e0b3421b401387fa004a1ddc76707750ee6a259056876352043ab8429103a1d6c5be86570ff10e462d38c3a87171af433086f4871303bc45c92970532140a1bac0b113450dae99680a486cb419c419435b8b9e235a1abc76124a903261998807019220221a1c029035b0d5c5324029963a03040e685c3005228bc0d68b0307d2102c1b289db02e654a41ad87b500ae1ea49f58b190b4e552c2d486e1024e14a4282857f0fce0d0c57d86e90eae179c27f84a916250d0e060857b06662c841b4875b0686333a1b2c029145e06b458180c106d60d9457d857b16420dd45f88b1906ff1d6c199841d246a1e9c447887686eb2c0c08a80c086cb0dac55381ad160600a45178b1d01820e8c16a87570bde029449f850106c90dae0d68b03081600a45178b1d0b8608c20f0c16b237d06b691b80c080532c742e180c100522c0c3b383fd0eca07849158b2113b62bec2ab86ef1632105466c81ac805303042d68b1d25ba2c8401485ef03c214044ed855d161900a63ab93cf094e0fac01489db03aa35bc0d683af062e2a9a014d3cf094e03047cd8029023a2c6406cc59f01b107860608b1d0b5a17bc2f584ff0a0215fc0f08365961a155458c435b945e04bc1ab80c114ca0d6c2d492dd1642104c2e48365163a05ccaa543658b524b7459092eb0eae061a1adca2f01820d5c532812f067e06ac0b18b192886155c2b187a70f562c745868f810fd60d6c57d8329074230221adc57b0e1a2c84a16816b220625243e7849921610d5e92b80c086ab03cc0754341a77a250412d43319d0e3ae413d8ed8818f049c06343158ec60032185c1d3135e0e2c1a242dd8c0e2f2a16dcb210d3a2ed216cc66f15150afe2708a2e83373b1426e8e12807f0ffc1f0921f007e03340cd42b58046005411981c50016261c042419b878a4f4a04bc09700ae050c02280850746071204bc2470752071404b808482bb4f8400a414b802a4f843d38f810016102c22281ed0466) (ReplayFast.packedGroup 6 0x3c2c18187570d6e40fc990906b269a052a05bc031084a031c01c8097004600540298057001e071400584090136093c2d880b70eae40fc990822b07ba08ccaa1830502f6423437391d6818f00e404b8023002a014c02b800b0062003c0e283a3085a021404d85b1016f003c0e2814301820b347c0909b046640dc919822a812f014c02b8cd901024bd40658c8f08bd014e01c800b07d6003c0e2840900620ca41ce8053002a03643ab80c70182025c447889511361fac4068239084a355401181cd0ffe0a9c69d80b70d961b4c11992fd0021031e00781c501a2537420181e3018e004206cc0390062355401180d9001e071401c94730015036602980150016003c0e2839d06520cfc1f58409006203640bd9321046503661e28ca10f6a1dcc48c832480a7002c007833f0062075c0528d1f00460ec40088c2d02d6215400781c5073a0fac18d4039a5ce00c60298039063e00c201cc053007208cc00781c5001a104462488a10f5222447bd8aeb2276015c45b801501820ca467881cb0b4e4e4c7ca80110ee60a1c24682c50046077c1a5896680a7003401c82330b82111400781c50dde002c96588a100a600540528221088a003401c82330b82003c0e286ef00164b2c450889100a600549c9876901820a1c0cb8023179209140c2817f245a070c1c48469010a0e8c7a540538b82003c0e286ef2596228444883210182025c43280570102001201cc00f038a00342088c29004607342e4803900161da422283eb00a6163c190805700120304194839d1e76025c4478895113a1ffc3f592cb290634ea04bc57119e2001461a801080a7002c1f58c290046003c0e280150b4e4d4416b939307f20304349942b0632325c40380968073003461480230b92003c0e284111ef60c7c20b8aeb25ee44ec01883c70072223c7c0889d0e8e1ac4931830501be52e40fb816b11de064a01cc0150b4e015c45e8cf1050e0044100845901ae0642018c7570329003e00780570072002c1f2819900460574018822900a60eac0b5831a8063066401185c701b200c400a800f0012066401180390016102c0ae80570e0e116c08e801119e2223c44d8f81101a07cc0fa862102d6037c1d48397010a094404d82a1020d036601880150072002c0cc802302ba003c02b800d023a036400840318332008c01c800b08160574007805703ae0e44a40803104520044a9b8c3f0e1a335c7f985c7079506666aa800d083e003c0d481991e5a07e20ccc00b00ae005442e836b04510576007875700120574223819482bb003c3ab800902ba0656221844482bb003c3ab800908861d5c8218023001e00240058707205e4294018815d0452339431588f70c3a0a1a0aec7070466008c007805702e60eac0f881ea8063002c205823300ae005405285a72a8e08a2007c1a90016003c3ab8445088e40bc977872d084230bc38380230b0a16d481f816b081607cc3da87a9036e08ac018920d08025074093815c801f003c00a81990452065413e8022801f06a40058333001e008c2058195070a07841ca800d285a316c077c16b11a1003e2d381cb0352002c19981d11e5a08a49da823301de0844060829d081a00346178c9f0e0e1dac1428085001e0c441d785bf1e660ef471083991e710a760d4800b03a23cb41148333276a084406085a7067e0dbc0f0829d0e8230bc64f87070ed60a14042800f06220ebc7998f9d1556246c79c864f0c4a0e2a14ec0ef06664ed41198f2d0452107c005800d0ed217043a392cb0dda1b9c0429021075e3f7471341e19142227414e41958352002c199840b032a00541c283d32a520034119942d0e1a07820cacc73002206542ab823287a706a4005840b185e05ac1998385078b171c0f943958352002c19982291f2218a40cc8023046600542058c2f02d642341c2c7b51f020a76628826707fe0302029c1a9070a008c02b83f10012002c1d58395053a1d5c821870704660e5c0b98fdd00a50e56005840b0756003422286a4870b015c0d581a900160e140fc8014870b2174869800c86c706cc72943258642030218dc5c7111507ae04283eb081608cc2e181d50e22155c47587570622004400a90a503d60d0a14ec3eb1ade13ac1198c2d0021037622a844d01b90a5e85e81ae85170c0c439830683530c7c823803881170f4c04e8355021d00e689d8039010a087418f8bcd035200e404591c3052e0a2c114429791ce1cdc73f428b863e2f3404581a90072470c1c2838f0e6e39fc91c90a08073492c18d824b01162f3420b831f087644ec1e380388353022c5e68417063e110c21d913b078e0a2c125831b00734ba438e829d007206a2145c28b1e5a0c7c20b84430eae35dc04586e7179a1c1c02b800d0046316c450944d00290a2e5e6829684ab3d34051408b863e10746bb844301161d9c00a408b863e022c22182550ece0d8c0064255863e110c3b3831f0886022c97b83c71dfe10741e2839502d6498c06f828b0b8a1d5c1928255126a008c20981f711d61ed41148891068a33c44d1827500210a2e5e6805681170c7c221831f083a2f3497b83c507f60e4c1ca824b05fe242c20d82010ece109c042822901160eb41458e7e884f0cb41a289a3020d106e3b3841a8847024434e8aa68837107497b83c50726092c042831f25ee0fec3558287179a10741e2839305fe)) (q (ReplayFast.packedGroup 6 0x4c74004400580462a1c004802909fe001425480450b961d040be80c10b462c343e8929506321e9c403888f14964f8406193ab01920d2c9b08056808b01140118a86808b2e84004802909fe00143a0817d008a03049e789f7161a2d9c063949515a10116004802909fe00145d08741085205f4060804f279e2c345b392950632011405240298e8210a40c580d1001202dc5d0842900462a1c9e78b67016a001401d92bf149602942c28211032e00a205ac74101a202dc5d0800900462a1c9e78b67009e02e406080b50ba62c3205bc0090b96020c85992bf149602dc00240d193ee0fac0118a8718da2d9c06880c717422b440ea831700ad03461f58023150e31b45b3840d0012172c38685f31496061c1c88b9d00ae246c1d7890115a1032645087b510124bec62d9395285a21bc35880df06ee3c2c20e8b66818f03441d785c907d6030c3748d6f16ce08fc0638a4b10ba032459f40d18e8205f2063d295075e2c341f383110e222e82061c75b0c4103063ad840b0b461a742b886b51556223c7988b66817316b42d48a4b016f2f942598b0d173a52040ac8056816b10a4858811521624a541a18571111e2e9c39a8ba0812f06bc03f401d803a000a045c4e30ff5021e2e582b100a10216858800880a710341f1403f8562002201cc5e9001100c62e58008805f3e5c0044023a4ae002200ac501011500462e48216801f067421281bf0e5a4b241ae8f0b0d6e1e64157831906060ffc061800f049a09a40049237002a01cc5f586b9148e08ec5138a41142e0e8c2e380230f76410400840238fea1d3452a817b0ec204ac1c14015801206fc396842525920d741578319033a0ffc061800f04063c2c0aa80b3012e12a400a85a717f21eb440f86130979005634982e1045a0462008c34100fd003e1b0803e801b0a44183400b87860c22004c00f038a00c41148011004605c4207800b005e00242e388eb27660052004c757005e002406083ed001e071401882290022008c0b8840f039a002c1d08329063e105c3b1800d26ea50b435887b50f6e1fcc1be924d0ee50026004800b062a00c40048757001e07141148011004605c4207800b005e0e841949375285a1ac43db87f306fa08ec77a4009801e071401882290022008c0b8840f001600bc19f80090b8e23ac00a83cf1fb500466aa800b043a0034018802f0452003c01c81c4801700bc0188229001e07140058011001a111401cccdb1dfa08ca008cd55001700bc19f800900160f9400781c5081200c411483a10652008c0e68171007210942e38415111607cc47586e70eae21543da87b7002a550c3a8823303461dcc3f985750362155c153837d002208ec18183b503ce03048488cc7057a0b047314039805e002c1f280310452003c0e2800d088a31b2017c0571ef6015c00583eb005e08cc01c800f038a00c411483a50812021c042801500a6246c47d887900221b2c3498bfd050e11342ae81c2810f002c1f5802f046600e400781c5006208a40ba83a50eae021c19383cd066e02dc05a822b0dbe355401181a316c239d437387330c5639ca05ac0b5010d02de00781c5208a1d3c3238022816b002c0178233001e0714018822902ea0e9418c8335079a06fc1ae83d11ca5021e3ab800b07d600bc1198039084a40fc05a822b26b2021a05ac00b07d600bc1198039001e0714018822902ea0e948229428810f002c1f5802f046600e43ab8425207e003c0e28031045205d41d2822b0dbe021c609862b034639cc3998e74810f002c1f5802f046600e400781c5006208a40ba83a50e962feca14402f8016003c0e280310452021c017885519f500be00781c5006208a44038f81005e4a34011402f810e003c0e280310452002c1d2840902ee051c00a891b11f60044365850b0ba21c146168727005e1522043c00b07d6003c0e2803104520e940068769088a31b467d80231012051c44880151f2a169c365813a810b14ac1f5800f038a00c411483a519f635bc40480231122020404380910ae20302029c085001e0714018822902ea015c00583eb074a00542ab85a700721cb42958409050633ec43c88fb2a620ad440388090c4a1fbc3d493e1025a04a402986eb0de21b5443a85df0d2e1a540608097833a0242029c057001e07140188229074a10241418383070208f4193832f19ba1b540608875016a180201cc00f038a00c4114800b074a003422286ef0b820f02018c0390062025c18e800f1fae0bcc17880530016071404283a31c1a02e475d403180a6002c00781c500720c7404283a3006235540118409063203041fa8009061e03fc97a80b6812f014c005800f038a00e418e8085074600c46aa802308120c6406083f500120c3c04b80b7802a036421740978632002404092f5050e1aac6d191f504d9014e01c800925e200c201cc00f038a00e40058409016e014c02b803107d6025c06380150046036421a875704120044990823302f610bc1d18085013642343de85070396171c0688fdd120a00142aa81c309fa432206cc00f038a201c4048f810f52426c9f08233024e0d7a068c05300ae00c404d824f28d216c40e180d10dfa48cc9f882330aaa0042068c42504562572063cd55006102de0188d55018e00e404b8023002a014c02b800b00621cb421280b7010a0c4406081bf25920abc1ff835d0f8a) (q (ReplayFast.packedGroup 6 0x3a642118d9503ba3b62041c0090b9630c404187870a02041408180fd038e04ec917818d029a0f0c1e3802b042e161c257805104860c320cfc07f0012008c18c824d020603fc2f781c702761b340a884a300ea031c38f92010cfe067a126c07f0012093407c8105013a02241588189071a091a127c141113d093603f80090046071c09d895902360d740848501049a1d8412781af0e4e182c230424f8f1604ea126c00900fe008c0e389590276046c1ae81090a0204ec3c586fe848f05e40b08220848b129c02b8a6315962b6c2768ae282cb00240c480f901fe0274049838d01ae0592121c2f5088220dc12186ba8483071c09d811b17cd08fe3ad82da847b42c41a1423b8476287c1d38a3a84770ebc1d28a1c8473182422b84b08447003c18c81b796061a74048415983c2363a0a5d20102f20442094c0f302b1042e38687ce816f15d42bb80b681df3bdc82b40bb8b4a326492380ba803b007403f80e5915e002200ec10b138e039411c85c7001e120400485cb00fe13fc00e89db01de17cc4e140ef801e27d420580090446099c4ff8f81113a5204a1692cb01de015a085c9c701ca08e400485cb001e27d403f89ef090213fc2f9801d138606dc4ed40e5801201fc07284fb1402271c00789f5047215442f78757279e27bc20e810b029604a418793f90e6a201a094cfdd083a44dc094414b9fba1b9c33187a3223a0c3c145410b801201fc07284fb0bde1d5c11c8a01138e042c004807f01ca13ec2f78757047228044e385c7039a3b0c0a587f1000e05ac297942d26ea1ed426c87fb089a27fa0a5c239001201fc27d85ef001e27d43ab89c71d861b6c40393f90c421c7476280c70502027c4e940e59402271c00789f5023208e424093cf13de08ec7678735100e18849fc830f029639543f885370e3a348c76280df050203920a5c30f1402271c9e789ef02d64dd4358858d13a6052c13f8d8e847748b43564239940a0024aae807e82670f0c87c4003800604cc30141939fe2064a116c22d1c5a077c715422d83a20784714400180023ae20fad54d2a221f22056c0ad03e90896465834283eb13142584145828a00220dfc56d0011061e280800880ef005403b40e7a29215a408740e3aa660422070cb6302e22a02026c5cb0b5217ac285954d0c721c6409d8c3304590076026801d01c248dc4fa8ffd0f4e201c44783b927c1013618c929501c6013482389ba809b4a5407189b700fe035402694950181038e02b807f0826172406a84ff0632089499381f481830ccc1ff83192a820abc0df91bb083a016c16f401d8b921d041ef81ed00fe13fc94a80e7116626e4a4089eb246e03040c389f511421ed40d181f501c60072073c3f10b92073415d80e10b4e48dc4fa824726a20e7428f88072726505c49686cf0da23e0410383470d12192434f81f481c34a544e1404d80fe035427f8319252a27bc4e183eb26a24f3caa0807f0b564e4c3498241256e039c17187a50c7a03844f1834d0a9201347bf40e187d64d449c986931f2a1b2c1ff82e5054e0f541a387a727c2049c1b3401da5f6316c206807f09fe4a5400e8809048e27ba00ec649039a22446788239137e038435985a7003a3e5211cc6e700fe030430b87f684670d8c6c6422d88c2452c020813a84530fdc1fa8a2e817702ec34e84bc8443010422f821d8b52523a0b2c5cb0562190c0b2421786ba0e32108cf3d1e46097c7834209800a4a9a101c47d0cd907e623e826283ef11f412941f188fa11ba002c4f1000907ae2ae800483cf155400241e3890a00120f0c4830009077e23f800483bb123c00241d189120012094d001025104562148114838b48041b241c3885202920e0c319131502663178098819b03342fe41b78b4e0b5a0d8d3e114a906be317891082bf00840af41a9952601145bb81a9172904ae095837e80033a1c74d80011dc906a60048761074a05c41b781ab03da4c84a1441a18ac6001206ec6790cfe14042f7871d0e3e02740e38d150236005418c86ab0d0a067c1588c610d7601bc36482950a0217bc38f871d0cfe012c232835d06e6042484080dd05721f0a0cfc501056242b40a68464833b140404e81c71a2a031c3c5879c833328a46ea8a06832f18c491341958bde00220c5c5350a6639b20c2c4fb001105fe73485371e8505f608d819f0e1a425203bd00f26864e34371846100823e4a026c0090c7a013403b8ff30922199c23d85f1216105ee2d5800882ef00240aec66700ee172c23d41598692069a0aac3ab00ad052e0338254828f019c9e190610341050e1ae8306827707240d3807e812f070404b4135837a21f2095c1bd025503ae0758110825706d46c041299fba4474181411988d2001206cc1ab0269034662080d11bda0b246fc40d1858e0b2c78440c99f560b8a03ec07d0009031e2528323000903062d785a707ee1ea4448878d03ba4e4c2c3873c800b003c00240b980fe0a5c23040b78a9a1ca2009c767001100160028b84801f48dc00440058012001459e8a4b016e13bc0048005001e169c27f80130d3a326405d9248816f00bc00240458e9a0022007c005004601145438b0d084a00242e687570ea21b9c007874d0af62d0c5d08bed16cd01160048045252a2c32022c045149502d663a8008808b00242e68b0d001e2d0ca408357173900160028ba68053) (ReplayFast.packedGroup 6 0x640d583190d560b7402a8bf31a3a11347fa80f907860f1c0ad828d0619033e004852b0032008c72c955101fe33b444f40b780121a4c11180d311b1015600483190d560b7427f844d00a901461f58050810f021c05b40af863a0c3c18c800f003200cc11480af019e03642ab8a4281b3003c00c80d902e6170c004954b0826103c2ab8b930af62d72067d5290e221ed41d783ab0f52286c6278aae815f0c3c18c8019006608a4028831d003200cc0b985c3016a00640078319019e02bc5668b0514920eb410a85a711e223aa067c413148e23ac02b40b7801e2e42057c019001e0c640048a3115ca2cec1f9857b016a2c8c599904121b64fa2028c1550e2100ce0198023142e02bc00c802306320c3c02880b705b2033c206875b01af015c30a8090819f008c00c8a9b0aae02d454740b7801216b401184ff253a2a6c0048d1d024e0ab43ab80d3063201441f5852b0032008c187840d0686015c1d58431101223643ed87e90d261e6c06b40af8066008c50b80190046336406740338032008c0198051016e049c0988a8f0dc202bc00c83690526069a05bc0b70046035e18e8a62816f006401180b7019f155c54740b780320ebc011830f016a555c02c8436815f00640118319024e04c493d8a8e8067008c0198a8f010f155c00c40338a56006418e8087006607aa02ad11108e6031a019c1d708a60c6466780330dae015435387c3089a0c6401182d90662298a02ac0090a02113415b831900121aac02a403386320024280844d00661aac15b805583121a42019c3190d4e113466780b50046015403787c3015e082c12b86690d8e00ca057c7c305b2333c4b98715015d015618c80230012140422682d9199e00640d586110e0214340d187c902be11ec12d8055199602be1388a6280ab015409584db07dd021e05a8fbf1f7a00240eb802d0a02003c18e82f305da0bd417b8319199e16a429585e90312160c2c284051f920f84226808701fe023404a838d22e200ac090833927121fc2043c319004600ce16c8da314c500b60f58019803a002400c84ff0b560c64858955d0bde1d5c01683d9015e02dc0198087016603d4062831d199e071c0e4832d024e224c03a8073018e1c7c9349517061a1ac406b841325f6228445487a9101a033c1878a4101c6037451340e3801e291a06ec3eb0225035e0078bc317322df452c896b05a9033e1fb81d8810f02bc04380b7801203fc04e8093006d02be18c893e806700cc043c00909fe042410080ed11e500ce011800909fe17bc3ab955d0b5642c405980cf018a00cc02883eb152607240938a17153607643d3871d113a1c841bc40518046003c5404033818a008c00484ff0632031c02885ab216200cc5314051a5a64b044494033818e3f7412e8ccf1b4100b600c802d08a200cc68e80d302820d743d04033805a1134016809d08a2071c3be81c8805b0c7401680331b9a08040e4805100961c82028c00909fe17bc2d590b10076070c007955d0eae008c021cacb16c6015c1cf821a8067002427f85ef004603e407f8093011200dc38b871d0e3e1c840c8816103e900b600485ab09fe42c401d81c30bde1d5c158800f063200b404d80f901fe333c049808921b232ac01b87170d26268c0b0876f0f92083436588df0e7222543f58b03159602bc02b402d801216ac27f90b1018e48b40e34019801201fc016831d00a2021c00c80330a02041407e90eb0386010c11180d71fe602da06bd0cd010502de93b913f245a3eca021c04b027500ce00485ef0eae062400c8087001e0c64202841d0066010c07c80e901da09d41204043883a04241c6809d1346013c185403380120c6407a80ff2a66090406381c702760584357854502ba47f200cc0870012003c18c9231003217bc20e80b701fe1c748759457038e04ec1a284050d56070c021816704461abc65a85830066338c56540b78032107400481890bde1c74a2b8345016e042409d804b06b902de07c83748033021c004800f0632140408280fd1b9a10742bd90eb0032493c0e39457061a095c67f86870c5a1bfc3ab84050446013c65a8032810f002408e8087016e227c127814d06ba0424280851c816f021c21540b18a3a0022043c00901f203fc0828093011248bc127818900560f1c0584051805a01fc0288089020a03fc07c8009056206241c689a31126076a028c07f005a00241ec831d038e04ec7c9818f00a2021c7ee8153018e20043b840878276055c004405180123e4c02885012685014609d81531f260144063841d2042216c6e64051838e04ec0a9818f1f260c64028846480ab3d4c7888dd31ec601547b54083810607840ee8dc68107373c0f18f5e80a3181c23d911d01c500b618e800900fe008c18c830f033e01143558083005a14042f7809d1a0234540ce90b103121d5c0c68087032e164c06e82b70d221ac417b81090166338c2118091016e20fc1f580d6805b002401690b302ca014206bc407033102de011800f0632297456682291ba901463b8813a805b00242e58105038e04ec0c6802d06820bbc7eb819305d601443088607092e196c39385890b160964372402d801200b492d86ff016e1c6c10b402d820a071c0c6813b01fa040c18c821720161c740cb90fd071a035c0168ce3020a0c6435584231b2a3ae474d8cb91d8d085e08283190d56)))) (q (q (ReplayFast.packedGroup 6 0x48600481ab214204ec1b88f4d0a1e087208ec7a71f0254a45e1411380120fa420585a9009a21b409388f50f4e1ea47c08809129e07ca085c00909fe140491f813a81ef084c08740ed89ba49e2065c6591fe60db418340bf9896002201ec00909fe140401e80ed01ee03a444f80bf0a3900f600484ff0a02000c0658101113e48bc01e83c3078e0c2428e846118ea3ef2065c009252a2c0c27f80910a02000c08380cb0a3a4794876846118ea3ef434e83071fe6020a035c06b22e1042632f8103820611da082c12703f9040e001806b043d019e0338106804f009c73e810311b5009e4a5827f004d040e13082791b5103fe0018c0d053d03f6180810c81f35414069c0030082034a07ad1491d6501d603a8d7880930a6c15180492621038e03d81bd0465037631a88dc81b3077c75940d78ee2118411c852481a7011c088407d80fa361c6c982771b15033e08c8bd68187000c0a140bd9e6e044205bc369118604ea059c18b02fd022e0f181e11b16332c75440878caa249202ec4ff0011015666a826b0ced014e001811080a30f0c93640358eae17942c8402d9d4e077c752401994fe05c45af40118022008c54940118b5a339458e8b3d1786000c91b8b950022020404886050bf61ad40f44011802248dc5ca8b3d178600645db8c4500ad006666c80570b5a339458e8b3d178600440019237172a18141d58019245e07941e183c70292056c0168a9305d2030a016d22f078616b40f285cf01e219cc173401981a6014c0484011967a16b467283d914022c7402b8011023a30d498f81510e8a334c5bb809101662e54302839d0d3a15c4168831125a60912008ca01176e167c1ec80570da616b46728b1d07da2cf400190470c0a1cec44b881f002a167c01d80910d3a0822001c051016a021c00183eb004600640168035001e014428a830f0c9a0044217880710123e043d48a5517862a4c0e5942d02da18140d885a7025a0172008c08700320ebc01a802d063a2b6a001c035005a0c6458e808700a2336400c815500a200d4016800f00aa014405a805119b2015c01a8023010e00b4326801100062a4a008c035005a2f0a001c1cd061e021c21b88090fd2201c44e8f8107d600b400c85c900220f04a1692fb040e05b40b7864901161a2434d80030ffe0cac31d4003877e0aa4161835100060d3a045c891059e1ce415586bd0c31015605a860480a300b402a8023003200b401a800f001201442bd81a880a300b401a8bb7006a008c016864d00a20064007830f07d6181421a88090f524fa452a4087805a015600780351729014601a802d001e2e54004802d006a16b496e801900a214042f785f30eae16d418e808701fe3e6426983eb00aa1ac42a540878632008c0168035001216b496e8a9300a214042f985b50bde1d5c3268019061e021c0f98f81100e50141a1408782d601d60da823280ab002402885010be60c7402a80750b6a17bc3ab8035004600b400c84d307d62a4c445816b046501d6004850101f203fc91783c3078e0f5c0ae8e1100b3137c608405580a20c7400485010be616d42f78757005a00d42d692dd003224ac07f8f9909a60fac2a54051805a00d45db81a1003100d60048051006a16b44364035806a003c028875700662e440118a81008a2e6420985c90032002452381310ae6552c5b1816b021621b2028c045001e00d45cc83191606008c54080090b964afc04884a90b4615c43e8888e806b011400485cb0032008c18c830f006a16b42f992bf10da040c7cc805115360b6c20580d680a302442d1805707560fac206843101ae201c0f782d8806b011401a82d3008a008c01a805908161d5c019804500320c3c3ad8bbd02720ebc18e8ae2806b0fac011804500120c3c02880350b52015405e94f480ab2a6c0a793f8806b01441f58019004601141878035151e176c54d4035839653d440388091f0222743d493eb132e2ef42e49395285a4b2c97d85a7045e2fe40b68035076d01461f58023008a00242e5830f142e2964a7a88071012328c282850b14a2011452c889d25f63e049ca85c9039a022a019d2eb001100b60288009005a03fc7cc80b7005a0c6404386ab003200cc0b9852b004639646768eb9037638f2016c0190aae00240168501010e015402880330046003c18c8075016e3364aa940758d5605cc29580751b0606f4739407583563d34067807512aa4254091918106d21f248fd40cf8356068c1998f4d0d56031c3178685236a1194370841d06d2425403983931b461c743c994231ea902de04380330a56006418c8223057e54a41a187b50f52326404840af896a0242043c019010e11340f54087810e00642958051010211e47ee80af067e00cc0b981ab034e25140038e4f1af2357c72940af803206ac33181a7286211ea043c00900a2020427f852b003206ac01185ef010e3d3482481a701fe23645ef83690e32001c29984191c6d021e00484ff003200cc0b98087018e03e472a8e5709ba380a043c00909fe45ec3f84055801217343b095590a56008c00c81ab001215ec0d1803302e60c6435580550446396202ac31900a21aac043852b004600640d580090af6068c05a803302e6015472c4087801216b47cc810325390156a9487b50f520afc9f5955280a30c3c00c803300a205cc29580af010e02dc06780b5063a) (q (ReplayFast.packedGroup 6 0x20c02e80090006022400e900f05c60a9403e8422801b01740c3800c803701743cb800a802f00240c38108801b332c317803c8017003c00d800d00160124044801d030e005c3ab801f006607ac5ca401f80ba061c00181c502f2121c0db80828037003400580490112007402e8187002e1d5c00780090006006c0198045038a05e4243823f0105006e807801b038a121c112401b816a07ac3024017801a002c0248089003a01740c3900f0012000c00f804100fa008c00b801b0216232a00dc00f00062c0c5538a6507d60a7c12585c70dd22bea00bc041002e006c02e8187201e042c01a401f8012000c02e8187201e433417188cb035a000c02e8187201e002486682e31196117c006800b0092005c044801d003e056c3c283c31269007e0078b0300ba02440c38113145d005e044801d00ba061c004801708be007c28585210242005c01080030f2203c4033401f830e017400b845f0286007c23086390012000c29490cd201e013c026812301ae32c40f08ca8809b3b3c7708eb11bd63a3c3bd8ee8809300240c381028017012433281871fe60174303800d0016013422e891108c2057c020805e809b061c024800d00ba1994303845d030e3fcc02e800b02be00f409c805d030e03ec0fd814700361182024c05d1106003400481870006012407d900f053e0b8c6d088cb154d01260018306801b003432d8003009203ec1834049801a01743038187007900360b7800c807b244409d400d830e342c340800d0046017401e80a70092244405c404980ba061c028403d8012000c0c3803d1a161a0409e800d020e03a406580570fca008c007805d009a01fc05092d311de224c08d8049014a101417d824b006214440c1404d8d0206ac22e891108c2025c0268f4c801b000c07d800c80af000c036807880a306bc969403d830e003c5cc892500061a0401e873f056e1f6201ec00f030e00f40118a8108260174807800f148e2a042e3805d00a208c403f4051801e2d8c523805d012212a454085c7001213bc00180e1017624ecaa58b03020a015a004c18700ba000c004810100a204040c3805d23ca000c0048d9303c63b12004d1390c1202b430390ed201e480423b8671006200cc2858009039e0f241ed82e12a65022602e8187001501de0ba81711425017e7a6809680a307740ac404b8e3a153a021c05f0fbd00ee4678f46806f012c80a403580061eba005c0050006403c152800b000a403c09d81c70ee224448a5923f1f26181c0418035084620448428340806b00140e3813b0236000c1718051019a250c7da81c3068225da005c005016205440e44005813a022c2bf8005007602c40a88190800b010c0cb809d013600141aa8089011600c423a8037045a00d4358800300160cf456584df0a45002e00180350d62026c0028355060e002c0498237233a181c785841d0681002e00280350d62026c1aa809d01260224001800a808700d4358809b000a0d54044809d011600c404980030386002e6fe807701aa03149b8889324263edc0054037800a065c0ca809d0126022466590ed2a0a031438f8136806b00140cb8195011600c409c8141000600d40ab809b013a05543ab80930e3e457404d83550112027423a80d5018a333c86c8037131a070a01bc0030452291c5408b0317322e542d38dd502320b247a04035813600141aa819701120274045803108ea05040498003006a05247de8037281204cc021914720a6118414c8463282a089a021c003013600141aa8089006e5024099809d01aa0abc4694037811605047de800501120274049846112a2118a002c003032e04340748004806b00d40e881e11eb500d67b081df1ecd001600181571346065c0ca8757011600c409c81410aea15fc04e80930136022400280370ede058429486e1022a010a002c9a30006065c08680df011600c409c81410afe026c04e8093011200d40548893024a064c0b58181012200145bb8adb074603d2002c1e7151e001425480ce806b2e540ce81610069065e044809d011616042bf805d01f604041c68196833b064c01ac1e71721002601a8008833308f40044197848e0022008c011001101360268008832708740044191844200220c7d55d001101de03b8008828f051c0044037806e002200ac015001106362f9800883130624004418b86b6002209bc137001105fe95f800882df4c34004416da53a002201dc03b0011059e655800882cb0d4c004415f899200220aecc230011056e917800882af411c0044155a17e00220a9d13d0011053e8598008829b17c4004414b8d5e00220a4d08b0011050e2d480088283173400441398b9e0022098c761001104b62f380088247178c00440d18b5a0022045c009257e0274049812d0116048c759408b801204b495f809d0136000c098810101163a949aa8ccb201e3b1406882e305022a9a045c0090202024c04e809b0006022c0f093551996403c2308e8511960b8c31c807704e64e0476e41318012000c098412d80124afc04e8089000604b4098c6af029504b600180fb034903d607a812383c2457475b40d98012178c23a80d91d690456004809d012600ec95f8037181e045208ec11d1d860744762411d83be07847684113823a171c089411d801231d42148003024623d43d3811d1f0239349d8860528aa2dda091c1ed024e) (ReplayFast.packedGroup 6 0x4c0068d8b19da38cc0dd801c804b14d472d40058c22001444140218012000c05e401b8002002c00d8019028a00240a780dc803700040a2801300fe4284004814f001600dc0424011883a0e6a006c00d00f6004200cc0090006043c088834909aa04ea006c01301c60072005c00d0032038c005800d00ea0066005801180220032005c001094200ac0008027092a066c00c80270056000424a89570012006c0428029096600bc01180130c3e002c707864509b6080c70b886110ce3ef47c690552006237468394e30a2a380c70481f703460e3c1c3400b8032009c0158001092a255c004801b010a023410280290966004c00e8165013e06543ab802309ba015474a800b21b250dc8fd856b2049002e13b800b14c62b2c0ea8ada8037000424a802b005212cc00980090006009c08680d1028647ec00d80211ef20092010c013004e00040158495003600a425981430041006e0a180d102c6006c70084dd1c6d00ae000808d013e00aa014c001011a027c014802b805a003a014c00100060024013810d013e006404881f902f6051406a8ccf105212840cc90d910d20b2476c83b30d8e3b1a013c00901e6059c0488009005e00040798095013e000c24a800f004e136c0148fbd1f56053417188cb033100a677184b51bcd009e76384b51bc5006600180130012006408781111b1602ac023801d005206e41478e328033000c000809f011a00640168ea48033000c75580091d4e137470580f302ce02bc6ef40118012000c08781290221003e004800f1cae00340da8026801f0034004800f179e000404a8013001200440c58153209100460008095011a004c0049095006206340be8018801f003c008402780123ad200fc131002d00460048d90801f004c00e800f0012395c03d80090006043c08883491da5003e0d9800d80260072005c62705920c4c3f08218800b00040028027030a114406387c30e6212ac007800d030a05ec018800b104a01cc100802a801b007c0078005004e00040c2825d018e18bc33c800d199e004c00e80e50006113401981a7018e470ca9381690fe21c7c00881632862545c8e98294806700d4a938033026900d6442885f04fe09cc38f81171ae500ce13983fc801f00140138001030a0974063862f0cf200346678ce2801b035401e4005800600040a2800d04ba00240c480050402254c2278041004e00e400784d5021a0be401a801505f619a2007c25d001205ec26b80f301aa333c39b90d8801b0014009801d0402254c011800f0082097401c800900660c1c0798167032a1a4c3ab9053286e333c4248081066a03040d187c7024e09740068813047500ce0028013003a0974004808d0066113c226800f007215ac7f8866500de0acc01d8e7d1d5209ec006403b82f6066418887771729001604680330402254c227802702f600ec002803f04ba08044a9841d002a05ec013844f00120234019803b0072414c17f868d21b100fe100895304ba002404694090072414c667801501aa03f201dc0310a264cfc1a680be800b08044a980130046097401c8005034610744bd8015827e50dc9648cce800b0974004808d006608044a980410072001407982ff0602059c8299437066a016a002c023002600740078027007e02cc008844f0456113412e80390012011420e82fd009250dc66780d5237600f430286930c7e001401d801503e2137440c87d5009900ee0258f3c800b39ac01d8004809b0dec1248e1e80973c54734826f00090116013825d0012023410089530072011418182af199e012673e863311aa137410882651e290116a3b9408807f113c115825d001200e40bd865d00de3fd425584d701aa333c4bd403989420002005c04b0015009e00080270072000c0df817720a5009e00080390006009c0bb81be804f442c013403d82f601bc3e5890e80730004249825d199e000c000825d01aa03243e58667092a36b201ac06f056608d2019c1d305321f92016c4950082004c051402983663942010d1fb016d005603180611cc9004e001801500010036000844d000206fc09c81410b6a06140ae81451ca63ad4006855702e62a3a006c7570022004c0068a55172a193448d400d80222a3c5dc8a4f171e03bc26f800c803f00240144019803e02fa002c02100320cec43c8004804305d41078173141620fc48d8a8e803704bc00e400b806204b2000c00b003645240008009023900361f49416800b270403b8a3e8003002c665817b01320024019865502da3fd47df86c501e6002c0198ccb001205ec0b68fbf0042021c072801b19da126c001946327121fc4019800b199600848a58087001205ec0b68fbf00360394676800328c64e240028041001a195406d90d91fea070412e849b000e00b400082c9068500ce0058ccb01ca006c0108ced000a01040068003060e002c002801d0036126c04c800900ca06540a580d9036a395c0ef8e548043002c04c8ccb004215fc43f80090e3e0652010c00b02fe332a00fc50b023d006e0058031003605fc0bc401b8012053a005c0090006043c00480d300a6006c00580c722ba03e401f819500061c7c075887f003a0d241f781df0255006e0a1817b2401005e0048194801b01a48b0400b8012000c01c803101cd0026005805d030e0024020817908c202d47de4009801a002c00b801b030e))) (q (ReplayFast.packedGroup 3 0x1ac43ab809f0036008c7fa800515b6298c1dd8ae2803300240634015804e001c00d800b00460004009809f012a0064079835d004200946f18c2b1d0253dc94880150576030417d81a31d2a010c72a4025800e136c00740218002006404a835d01e6027c01380070036002c01180131d92379c6158e8929ee4a4400a80c105f6068c74e802503fe09ac4e74019800e003c02c808e800f006c00380118012000c03580f6800f006c7ee866b004e003400580010012000c183807101d20d6400380d3092a030c01080191b7a36241448d79002203fc8b740278006004c0138e51003a06d4751402780063a8c00180230036) (q (ReplayFast.packedGroup 2 0x3b12001c00300361b1a000c0010942000e0028007003600340048003021e36446cb8d9317c23002002c01b001600043458011000a027c00c90310cfa063c91e40058036004400786b1000e002c011801f20623b1400b87571fea001453180ed15c5001e004802f0026002c3358007003200540008017003a) (ReplayFast.packedGroup 0 0x24003800500023b4476d800309b6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35497 : (runProg 6 (evenMask 217) (s35497,get4 s35497 0) p35497).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2504 := (m.upC 48 0 [32, 16] (by decide))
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
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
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
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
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
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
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
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [12] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6337 := (m.poolC false [15, 57] [12] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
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
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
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
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  intro h16 h39 h44 h56 h62 h72 h80 h87 h92 h98 h103 h108 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u23 := (R u87 Z1148 87)
  have u29 := Z1466
  have u93 := Z1467
  have u34 := (R u98 Z1712 98)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s35497 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3591,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z776,(R (R Z5043 u56 56) u120 120),Z776,Z776⟩,⟨(R u93 Z1532 93),Z6024,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2502 49),(R (R Z7038 u16 16) u80 80),(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨(R Z164 u8 8),Z3853,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1007,(R (R Z5264 u56 56) u120 120),Z1007,Z1007⟩,⟨Z1824,Z6262,Z1824,Z1824⟩,⟨(R u124 Z2669 124),(R (R Z7402 u16 16) u80 80),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨(R u72 Z392 72),Z4251,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R u87 Z1194 87),Z5458,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R u72 Z2074 72),Z6444,(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨(R u124 Z3029 124),(R Z7516 u92 92),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z541,(R (R Z4575 u56 56) u120 120),Z541,Z541⟩,⟨Z1383,Z5710,Z1383,Z1383⟩,⟨(R u109 Z2319 109),Z6771,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3337⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3677,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z920,Z5081,Z920,Z920⟩,⟨(R u93 Z1592 93),Z6066,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2524 49),(R Z7107 u92 92),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z187,Z3882,Z187,Z187⟩,⟨(R Z1039 u92 92),Z5320,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R u98 Z1860 98),(R (R (R Z6305 u16 16) u80 80) u92 92),(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨Z2770,(R (R Z7422 u16 16) u80 80),Z2770,Z2770⟩⟩,⟨⟨(R u65 Z446 65),Z4330,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u72 Z1239 72),(R (R Z5505 u56 56) u120 120),(R u72 Z1239 72),(R u72 Z1239 72)⟩,⟨(R u98 Z2171 98),Z6490,(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨(R u124 (R Z3099 u108 108) 124),(R Z7587 u92 92),(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩,⟨⟨Z560,(R (R Z4678 u56 56) u120 120),Z560,Z560⟩,⟨Z1416,(R (R Z5775 u56 56) u120 120),Z1416,Z1416⟩,⟨(R u45 Z2336 45),Z6800,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3424⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3737,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R Z957 u23 23),(R (R Z5134 u56 56) u120 120),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨(R Z1656 u80 80),Z6118,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u49 Z2576 49),(R (R Z7200 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u72 Z275 72),Z4086,(R u72 Z275 72),(R u72 Z275 72)⟩,⟨Z1099,Z5358,Z1099,Z1099⟩,⟨(R Z1950 u34 34),(R (R Z6348 u16 16) u80 80),(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨(R u113 Z2921 113),(R (R (R Z7443 u16 16) u80 80) u92 92),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z486,Z4431,Z486,Z486⟩,⟨Z1310,Z5612,Z1310,Z1310⟩,⟨Z2215,Z6586,Z2215,Z2215⟩,⟨Z3211,Z7656,Z3211,Z3211⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4915,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R (R u29 Z1483 29) u61 61),Z5856,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u45 Z2394 45),(R Z6838 u92 92),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3793,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z991,Z5203,Z991,Z991⟩,⟨(R u98 (R Z1761 u97 97) 98),Z6188,(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,⟨(R u113 Z2614 113),(R Z7309 u92 92),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u39 Z315 39),(R (R Z4174 u56 56) u120 120),(R u39 Z315 39),(R u39 Z315 39)⟩,⟨Z1143,Z5411,Z1143,Z1143⟩,⟨(R u39 Z1990 39),Z6398,(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨(R u124 Z2988 124),(R (R Z7478 u16 16) u80 80),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z507,Z4491,Z507,Z507⟩,⟨Z1353,Z5658,Z1353,Z1353⟩,⟨(R u44 Z2255 44),Z6676,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R u124 Z3296 124),Z7783,(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨Z714,Z4984,Z714,Z714⟩,⟨(R u93 Z1499 93),Z5980,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R Z2459 u16 16),(R (R (R Z6935 u16 16) u80 80) u92 92),(R Z2459 u16 16),(R Z2459 u16 16)⟩,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3615,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z5060,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1554 29),Z6030,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2507 113),(R (R Z7069 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u72 Z172 72),Z3861,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1018,Z5278,Z1018,Z1018⟩,⟨(R u44 Z1835 44),Z6278,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u49 Z2682 49),(R (R Z7407 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),Z4263,(R (R u72 Z401 72) u80 80),(R (R u72 Z401 72) u80 80)⟩,⟨(R u87 Z1198 87),Z5466,(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2107,(R Z6452 u92 92),Z2107,Z2107⟩,⟨(R u124 Z3033 124),Z7534,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z545,Z4599,Z545,Z545⟩,⟨Z1400,Z5719,Z1400,Z1400⟩,⟨(R u109 Z2323 109),(R (R Z6780 u16 16) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3694,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z925,Z5087,Z925,Z925⟩,⟨Z1606,Z6080,Z1606,Z1606⟩,⟨(R u49 Z2531 49),Z7137,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3886,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u29 Z1050 29),Z5326,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u45 (R u39 Z1873 39) 45),(R (R Z6314 u16 16) u80 80),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R Z2783 u120 120),(R (R Z7428 u16 16) u80 80),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z460,Z4342,Z460,Z460⟩,⟨(R u29 Z1255 29),Z5591,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2185 u108 108),(R Z6510 u92 92),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u124 (R (R Z3103 u92 92) u108 108) 124),Z7611,(R u124 (R (R Z3103 u92 92) u108 108) 124),(R u124 (R (R Z3103 u92 92) u108 108) 124)⟩⟩,⟨⟨Z564,(R (R Z4693 u56 56) u120 120),Z564,Z564⟩,⟨Z1424,Z5796,Z1424,Z1424⟩,⟨(R u109 Z2356 109),Z6806,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3756,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z962 u23 23),Z5147,(R Z962 u23 23),(R Z962 u23 23)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6134,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2586 49),Z7264,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z282,Z4099,Z282,Z282⟩,⟨Z1108,Z5368,Z1108,Z1108⟩,⟨(R u98 Z1957 98),Z6356,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨Z2942,(R (R Z7457 u16 16) u80 80),Z2942,Z2942⟩⟩,⟨⟨Z492,Z4447,Z492,Z492⟩,⟨Z1322,Z5619,Z1322,Z1322⟩,⟨(R Z2236 u108 108),Z6600,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3242,Z7681,Z3242,Z3242⟩⟩,⟨⟨(R (R (R Z617 u80 80) u92 92) u108 108),Z4939,(R (R (R Z617 u80 80) u92 92) u108 108),(R (R (R Z617 u80 80) u92 92) u108 108)⟩,⟨(R u93 Z1487 93),Z5956,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2398 45),Z6855,(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3799,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z995,Z5236,Z995,Z995⟩,⟨(R u39 Z1770 39),Z6212,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨Z2626,Z7334,Z2626,Z2626⟩⟩,⟨⟨(R u87 (R u72 Z329 72) 87),Z4203,(R u87 (R u72 Z329 72) 87),(R u87 (R u72 Z329 72) 87)⟩,⟨Z1147,Z5434,Z1147,Z1147⟩,⟨(R u39 Z1999 39),(R Z6406 u92 92),(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨Z3012,(R (R Z7482 u16 16) u80 80),Z3012,Z3012⟩⟩,⟨⟨Z511,Z4511,Z511,Z511⟩,⟨(R Z1357 u92 92),Z5673,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R (R u44 Z2265 44) u60 60),Z6704,(R (R u44 Z2265 44) u60 60),(R (R u44 Z2265 44) u60 60)⟩,⟨(R (R Z3314 u120 120) u126 126),Z7816,(R (R Z3314 u120 120) u126 126),(R (R Z3314 u120 120) u126 126)⟩⟩,⟨⟨(R Z721 u80 80),Z4993,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1503 29),(R Z5988 u92 92),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R (R Z2483 u80 80) u108 108),(R (R Z6944 u16 16) u80 80),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3642,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z5066,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1566 29),(R (R Z6042 u16 16) u80 80),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2512 113),(R (R Z7074 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z176,Z3874,Z176,Z176⟩,⟨Z1025,Z5298,Z1025,Z1025⟩,⟨(R u98 Z1845 98),Z6290,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨Z2731,(R (R Z7411 u16 16) u80 80),Z2731,Z2731⟩⟩,⟨⟨(R (R u72 Z405 72) u80 80),Z4291,(R (R u72 Z405 72) u80 80),(R (R u72 Z405 72) u80 80)⟩,⟨Z1212,Z5475,Z1212,Z1212⟩,⟨(R u109 Z2121 109),Z6464,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3038,Z7557,Z3038,Z3038⟩⟩,⟨⟨Z550,Z4618,Z550,Z550⟩,⟨(R Z1407 u92 92),(R (R Z5734 u56 56) u120 120),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u109 Z2328 109),(R (R Z6785 u16 16) u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3373⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3710,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z930,Z5116,Z930,Z930⟩,⟨Z1628,Z6088,Z1628,Z1628⟩,⟨(R u113 Z2552 113),(R (R Z7188 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z244,Z4070,Z244,Z244⟩,⟨(R u93 Z1076 93),Z5346,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R (R Z1920 u97 97) u103 103),(R (R Z6326 u16 16) u80 80),(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,⟨Z2787,(R (R Z7433 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨Z472,(R (R Z4355 u56 56) u120 120),Z472,Z472⟩,⟨Z1278,Z5599,Z1278,Z1278⟩,⟨(R u44 Z2193 44),(R Z6520 u92 92),(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7631,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z573,(R (R Z4718 u56 56) u120 120),Z573,Z573⟩,⟨(R Z1437 u60 60),Z5806,(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u109 Z2362 109),Z6817,(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3458⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3763,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z970,(R (R Z5174 u56 56) u120 120),Z970,Z970⟩,⟨(R u98 Z1751 98),Z6154,(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨(R u49 Z2590 49),(R (R Z7295 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u72 Z287 72),(R (R Z4107 u56 56) u120 120),(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1119,(R (R Z5378 u56 56) u120 120),Z1119,Z1119⟩,⟨(R u98 Z1967 98),Z6368,(R u98 Z1967 98),(R u98 Z1967 98)⟩,⟨(R u62 Z2964 62),(R (R Z7462 u16 16) u80 80),(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨Z498,(R (R Z4455 u56 56) u120 120),Z498,Z498⟩,⟨Z1329,Z5637,Z1329,Z1329⟩,⟨(R Z2240 u108 108),Z6624,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3260,(R Z7718 u92 92),Z3260,Z3260⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4947,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1491 93),Z5964,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2420 109),Z6873,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3823,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z999,Z5246,Z999,Z999⟩,⟨Z1800,(R (R Z6236 u16 16) u80 80),Z1800,Z1800⟩,⟨(R Z2651 u56 56),(R Z7345 u92 92),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R u87 Z343 87),Z4226,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u87 Z1180 87),Z5443,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R u39 Z2031 39),Z6418,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨Z3019,(R (R Z7487 u16 16) u80 80),Z3019,Z3019⟩⟩,⟨⟨Z518,Z4531,Z518,Z518⟩,⟨Z1363,Z5687,Z1363,Z1363⟩,⟨(R u45 Z2299 45),(R (R Z6749 u16 16) u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3320⟩,⟨⟨(R Z746 u16 16),Z5001,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u62 (R u29 Z1507 29) 62),Z6000,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R (R Z2487 u80 80) u108 108),Z6970,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,Z3574⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3651,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z905,Z5073,Z905,Z905⟩,⟨(R u93 Z1582 93),Z6054,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2519 113),(R (R Z7080 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z182,Z3878,Z182,Z182⟩,⟨Z1034,Z5306,Z1034,Z1034⟩,⟨Z1851,(R (R Z6298 u16 16) u80 80),Z1851,Z1851⟩,⟨(R u62 Z2751 62),(R (R Z7417 u16 16) u80 80),(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨(R u1 Z421 1),Z4318,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u87 (R u72 Z1230 72) 87),(R (R Z5490 u56 56) u120 120),(R u87 (R u72 Z1230 72) 87),(R u87 (R u72 Z1230 72) 87)⟩,⟨(R u44 Z2149 44),Z6476,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u124 Z3079 124),Z7572,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z556,(R (R Z4658 u56 56) u120 120),Z556,Z556⟩,⟨(R Z1411 u92 92),(R (R Z5749 u56 56) u120 120),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u62 (R u45 Z2332 45) 62),(R (R Z6791 u16 16) u80 80),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,Z3385⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3729,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z934,Z5126,Z934,Z934⟩,⟨(R Z1632 u16 16),Z6098,(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨(R u113 (R u98 Z2556 98) 113),(R (R Z7194 u16 16) u80 80),(R u113 (R u98 Z2556 98) 113),(R u113 (R u98 Z2556 98) 113)⟩⟩,⟨⟨Z265,Z4077,Z265,Z265⟩,⟨(R u93 Z1088 93),Z5352,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R Z1946 u34 34),(R (R Z6340 u16 16) u80 80),(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨(R u87 Z2831 87),(R (R (R Z7439 u16 16) u80 80) u92 92),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨Z478,Z4426,Z478,Z478⟩,⟨(R u93 Z1292 93),(R (R Z5604 u56 56) u120 120),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2203,Z6572,Z2203,Z2203⟩,⟨(R u62 (R Z3180 u61 61) 62),(R Z7641 u92 92),(R u62 (R Z3180 u61 61) 62),(R u62 (R Z3180 u61 61) 62)⟩⟩,⟨⟨(R u44 Z580 44),Z4909,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u29 Z1473 29),Z5842,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 (R u39 Z2384 39) 45),(R Z6830 u92 92),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,Z3464⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3769,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u87 Z981 87),(R (R Z5189 u56 56) u120 120),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨(R u98 Z1756 98),(R (R Z6176 u16 16) u80 80),(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨(R u113 Z2604 113),(R (R Z7302 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z291,Z4130,Z291,Z291⟩,⟨Z1138,Z5403,Z1138,Z1138⟩,⟨(R u39 Z1980 39),Z6386,(R u39 Z1980 39),(R u39 Z1980 39)⟩,⟨(R u124 Z2976 124),(R (R Z7474 u16 16) u80 80),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z502,Z4475,Z502,Z502⟩,⟨Z1342,Z5646,Z1342,Z1342⟩,⟨(R u44 Z2247 44),Z6658,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R u62 Z3267 62),Z7771,(R u62 Z3267 62),(R u62 Z3267 62)⟩⟩,⟨⟨(R Z692 u16 16),Z4960,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1495 93),(R (R Z5972 u16 16) u80 80),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2435,(R (R Z6902 u16 16) u80 80),Z2435,Z2435⟩,Z3521⟩⟩,⟨⟨⟨Z139,Z3845,Z139,Z139⟩,⟨Z1003,Z5253,Z1003,Z1003⟩,⟨(R Z1815 u97 97),Z6244,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u124 Z2662 124),Z7376,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u72 Z385 72),Z4233,(R u72 Z385 72),(R u72 Z385 72)⟩,⟨(R u87 Z1187 87),Z5448,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R (R Z2056 u8 8) u56 56),Z6434,(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,⟨(R Z3023 u60 60),Z7496,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z525,Z4551,Z525,Z525⟩,⟨Z1376,Z5697,Z1376,Z1376⟩,⟨(R u109 Z2315 109),(R (R Z6764 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3327⟩,⟨⟨(R Z771 u80 80),Z5023,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1527 93),Z6014,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2496 49),Z7004,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3595,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z5047 u56 56) u120 120),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1534 93),Z6025,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2504 49),(R (R Z7053 u16 16) u80 80),(R u49 Z2504 49),(R u49 Z2504 49)⟩⟩,⟨⟨Z165,Z3854,Z165,Z165⟩,⟨Z1008,Z5270,Z1008,Z1008⟩,⟨(R u44 Z1826 44),Z6270,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2670,(R (R Z7403 u16 16) u80 80),Z2670,Z2670⟩⟩,⟨⟨(R u72 Z395 72),Z4254,(R u72 Z395 72),(R u72 Z395 72)⟩,⟨(R u87 Z1195 87),(R (R Z5460 u56 56) u120 120),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨(R (R Z2077 u103 103) u120 120),Z6446,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u124 Z3030 124),(R Z7517 u92 92),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z542,Z4587,Z542,Z542⟩,⟨Z1384,Z5711,Z1384,Z1384⟩,⟨(R u109 Z2320 109),Z6774,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3680,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z921,Z5082,Z921,Z921⟩,⟨(R u93 (R u87 Z1593 87) 93),Z6068,(R u93 (R u87 Z1593 87) 93),(R u93 (R u87 Z1593 87) 93)⟩,⟨(R u49 Z2526 49),Z7112,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z191,Z3883,Z191,Z191⟩,⟨(R Z1040 u92 92),Z5321,(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1863,(R (R (R Z6306 u16 16) u80 80) u92 92),Z1863,Z1863⟩,⟨Z2779,(R (R (R Z7423 u16 16) u80 80) u92 92),Z2779,Z2779⟩⟩,⟨⟨(R u65 Z447 65),Z4331,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u72 Z1241 72),Z5587,(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨(R u98 Z2179 98),(R Z6498 u92 92),(R u98 Z2179 98),(R u98 Z2179 98)⟩,⟨(R u124 (R Z3100 u92 92) 124),Z7599,(R u124 (R Z3100 u92 92) 124),(R u124 (R Z3100 u92 92) 124)⟩⟩,⟨⟨Z561,(R (R Z4679 u56 56) u120 120),Z561,Z561⟩,⟨Z1418,(R (R Z5779 u56 56) u120 120),Z1418,Z1418⟩,⟨(R u62 (R u45 Z2337 45) 62),Z6801,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,Z3427⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3738,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z958 u23 23),Z5141,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨(R (R Z1657 u80 80) u92 92),Z6122,(R (R Z1657 u80 80) u92 92),(R (R Z1657 u80 80) u92 92)⟩,⟨(R u49 Z2577 49),(R (R Z7201 u16 16) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u72 Z276 72),Z4087,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1102,(R (R Z5359 u56 56) u120 120),Z1102,Z1102⟩,⟨(R u98 Z1951 98),Z6350,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R u113 Z2927 113),(R (R Z7453 u16 16) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z488,Z4434,Z488,Z488⟩,⟨Z1316,(R (R Z5613 u56 56) u120 120),Z1316,Z1316⟩,⟨Z2232,Z6588,Z2232,Z2232⟩,⟨(R Z3232 u61 61),Z7658,(R Z3232 u61 61),(R Z3232 u61 61)⟩⟩,⟨⟨(R (R (R Z614 u80 80) u92 92) u108 108),(R (R Z4917 u56 56) u120 120),(R (R (R Z614 u80 80) u92 92) u108 108),(R (R (R Z614 u80 80) u92 92) u108 108)⟩,⟨(R u93 Z1484 93),(R (R Z5859 u56 56) u120 120),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2395 45),Z6848,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3491⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3794,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z992,(R (R Z5204 u56 56) u120 120),Z992,Z992⟩,⟨(R u98 (R Z1762 u97 97) 98),(R Z6192 u92 92),(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨(R u113 Z2615 113),Z7315,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u39 Z318 39),(R (R Z4175 u56 56) u120 120),(R u39 Z318 39),(R u39 Z318 39)⟩,⟨Z1144,(R (R Z5414 u56 56) u120 120),Z1144,Z1144⟩,⟨(R u39 Z1993 39),Z6400,(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨Z2992,(R (R Z7479 u16 16) u80 80),Z2992,Z2992⟩⟩,⟨⟨Z508,(R (R Z4498 u56 56) u120 120),Z508,Z508⟩,⟨(R Z1354 u92 92),(R (R Z5659 u56 56) u120 120),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u44 Z2257 44),Z6680,(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨(R u124 Z3297 124),Z7787,(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨(R Z718 u80 80),Z4985,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1500,Z5982,Z1500,Z1500⟩,⟨Z2469,(R (R Z6937 u16 16) u80 80),Z2469,Z2469⟩,Z3547⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3618,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z5061,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1556 29),Z6034,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2508 113),(R (R Z7070 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u72 Z173 72),Z3866,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z1019,(R (R Z5281 u56 56) u120 120),Z1019,Z1019⟩,⟨(R u44 Z1836 44),Z6280,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u113 Z2708 113),(R (R Z7408 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u72 Z402 72),Z4265,(R u72 Z402 72),(R u72 Z402 72)⟩,⟨(R u87 Z1199 87),Z5467,(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨(R u109 Z2110 109),Z6458,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 Z3034 124),Z7538,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z546,(R (R Z4605 u56 56) u120 120),Z546,Z546⟩,⟨Z1401,(R (R Z5721 u56 56) u120 120),Z1401,Z1401⟩,⟨(R u109 Z2324 109),(R (R Z6781 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3355⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3704,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨Z926,Z5093,Z926,Z926⟩,⟨Z1617,Z6082,Z1617,Z1617⟩,⟨(R u113 Z2549 113),Z7139,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4050,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u29 Z1051 29),Z5340,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R u109 Z1905 109),(R (R Z6316 u16 16) u80 80),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R (R Z2784 u120 120) u126 126),(R (R Z7429 u16 16) u80 80),(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨Z465,Z4347,Z465,Z465⟩,⟨(R u29 Z1261 29),Z5593,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2189,(R Z6512 u92 92),Z2189,Z2189⟩,⟨(R u124 (R (R Z3104 u92 92) u108 108) 124),Z7618,(R u124 (R (R Z3104 u92 92) u108 108) 124),(R u124 (R (R Z3104 u92 92) u108 108) 124)⟩⟩,⟨⟨Z565,(R (R Z4694 u56 56) u120 120),Z565,Z565⟩,⟨Z1425,(R (R Z5798 u56 56) u120 120),Z1425,Z1425⟩,⟨(R u109 Z2357 109),(R Z6807 u92 92),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3454⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3758,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨(R u87 Z967 87),(R (R Z5153 u56 56) u120 120),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6136,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2587 49),Z7271,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u72 Z284 72),Z4102,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨Z1111,(R (R Z5369 u56 56) u120 120),Z1111,Z1111⟩,⟨(R u98 Z1961 98),(R Z6358 u92 92),(R u98 Z1961 98),(R u98 Z1961 98)⟩,⟨Z2946,(R (R Z7458 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨Z495,Z4450,Z495,Z495⟩,⟨Z1323,(R (R Z5621 u56 56) u120 120),Z1323,Z1323⟩,⟨(R Z2237 u108 108),Z6612,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3254,(R Z7704 u92 92),Z3254,Z3254⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4941,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1488 93),Z5958,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2409 109),Z6857,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3800,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z996,Z5238,Z996,Z996⟩,⟨(R u39 Z1782 39),Z6220,(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨Z2628,Z7335,Z2628,Z2628⟩⟩,⟨⟨(R u72 Z331 72),Z4211,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R u87 Z1175 87),Z5436,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨(R u39 Z2001 39),(R Z6408 u92 92),(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨Z3015,(R (R Z7484 u16 16) u80 80),Z3015,Z3015⟩⟩,⟨⟨Z512,Z4515,Z512,Z512⟩,⟨Z1358,Z5674,Z1358,Z1358⟩,⟨(R (R u44 Z2266 44) u60 60),Z6706,(R (R u44 Z2266 44) u60 60),(R (R u44 Z2266 44) u60 60)⟩,⟨Z3317,Z7843,Z3317,Z3317⟩⟩,⟨⟨Z722,Z4995,Z722,Z722⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5994,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R (R Z2484 u80 80) u108 108),(R (R Z6945 u16 16) u80 80),(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3644,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z883,Z5067,Z883,Z883⟩,⟨(R u29 Z1569 29),Z6046,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2514 113),(R (R Z7076 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u72 Z178 72),Z3875,(R u72 Z178 72),(R u72 Z178 72)⟩,⟨Z1027,(R (R Z5299 u56 56) u120 120),Z1027,Z1027⟩,⟨(R u98 Z1847 98),Z6292,(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨Z2734,(R (R (R Z7412 u16 16) u80 80) u92 92),Z2734,Z2734⟩⟩,⟨⟨Z406,(R (R Z4298 u56 56) u120 120),Z406,Z406⟩,⟨(R (R (R Z1224 u8 8) u23 23) u56 56),(R (R Z5477 u56 56) u120 120),(R (R (R Z1224 u8 8) u23 23) u56 56),(R (R (R Z1224 u8 8) u23 23) u56 56)⟩,⟨(R u109 Z2122 109),Z6470,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3042,(R Z7567 u92 92),Z3042,Z3042⟩⟩,⟨⟨Z551,Z4619,Z551,Z551⟩,⟨(R Z1408 u92 92),Z5737,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨Z2329,(R (R Z6787 u16 16) u80 80),Z2329,Z2329⟩,Z3375⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3719,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z931,Z5120,Z931,Z931⟩,⟨(R Z1629 u16 16),Z6092,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u113 Z2553 113),(R (R Z7190 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z247,Z4073,Z247,Z247⟩,⟨(R u93 Z1077 93),Z5347,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1924,(R (R Z6328 u16 16) u80 80),Z1924,Z1924⟩,⟨(R u39 Z2801 39),(R (R (R Z7435 u16 16) u80 80) u92 92),(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨Z473,Z4366,Z473,Z473⟩,⟨(R u93 Z1281 93),Z5601,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u44 Z2197 44),(R Z6524 u92 92),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u62 Z3169 62),(R Z7634 u92 92),(R u62 Z3169 62),(R u62 Z3169 62)⟩⟩,⟨⟨(R u44 Z574 44),(R (R Z4719 u56 56) u120 120),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R Z1439 u60 60),(R (R Z5807 u56 56) u120 120),(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨(R u109 Z2364 109),(R Z6818 u92 92),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3460⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3764,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z971,Z5177,Z971,Z971⟩,⟨(R u98 Z1752 98),Z6156,(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨(R u49 Z2591 49),(R (R (R Z7296 u16 16) u80 80) u92 92),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u72 Z288 72),Z4118,(R u72 Z288 72),(R u72 Z288 72)⟩,⟨Z1128,Z5381,Z1128,Z1128⟩,⟨(R u98 Z1968 98),Z6378,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨(R u62 Z2965 62),(R (R Z7464 u16 16) u80 80),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z499,Z4467,Z499,Z499⟩,⟨Z1330,(R (R Z5639 u56 56) u120 120),Z1330,Z1330⟩,⟨(R u44 Z2243 44),Z6626,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3261,(R Z7723 u92 92),Z3261,Z3261⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4948 u56 56) u120 120),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1492 93),Z5966,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2421 109),Z6874,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3830,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1000,Z5247,Z1000,Z1000⟩,⟨(R (R Z1812 u97 97) u103 103),Z6238,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨(R Z2652 u60 60),(R Z7348 u92 92),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R u72 Z380 72),Z4227,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u87 Z1181 87),Z5444,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R u39 Z2032 39),Z6426,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R Z3020 u60 60),(R (R Z7488 u16 16) u80 80),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z519,Z4534,Z519,Z519⟩,⟨Z1368,(R (R Z5689 u56 56) u120 120),Z1368,Z1368⟩,⟨(R (R u45 Z2312 45) u61 61),Z6750,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,Z3323⟩,⟨⟨(R Z747 u16 16),Z5005,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1508 29),Z6006,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2490 49),Z6973,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3671,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z906,Z5075,Z906,Z906⟩,⟨(R u93 Z1583 93),Z6056,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 (R Z2521 u97 97) 113),(R (R Z7081 u16 16) u80 80),(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩⟩,⟨⟨(R u72 Z184 72),Z3879,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R Z1036 u92 92),(R (R Z5309 u56 56) u120 120),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1854,(R (R Z6300 u16 16) u80 80),Z1854,Z1854⟩,⟨(R u62 Z2752 62),(R (R Z7418 u16 16) u80 80),(R u62 Z2752 62),(R u62 Z2752 62)⟩⟩,⟨⟨(R u65 Z434 65),Z4322,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u87 Z1232 87),Z5493,(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨(R u44 Z2152 44),Z6478,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u124 Z3080 124),Z7577,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z557,(R (R Z4659 u56 56) u120 120),Z557,Z557⟩,⟨Z1412,(R (R Z5757 u56 56) u120 120),Z1412,Z1412⟩,⟨(R u45 Z2333 45),(R (R Z6792 u16 16) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3730,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z936,Z5127,Z936,Z936⟩,⟨(R (R Z1653 u80 80) u92 92),Z6100,(R (R Z1653 u80 80) u92 92),(R (R Z1653 u80 80) u92 92)⟩,⟨(R u113 Z2557 113),(R (R Z7196 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z267,Z4078,Z267,Z267⟩,⟨Z1095,Z5353,Z1095,Z1095⟩,⟨(R Z1947 u34 34),(R (R Z6342 u16 16) u80 80),(R Z1947 u34 34),(R Z1947 u34 34)⟩,⟨(R (R Z2834 u103 103) u120 120),(R (R (R Z7440 u16 16) u80 80) u92 92),(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨Z480,Z4427,Z480,Z480⟩,⟨(R u93 Z1293 93),Z5607,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2204,Z6578,Z2204,Z2204⟩,⟨(R u62 (R Z3181 u61 61) 62),(R Z7642 u92 92),(R u62 (R Z3181 u61 61) 62),(R u62 (R Z3181 u61 61) 62)⟩⟩,⟨⟨(R u44 Z581 44),Z4910,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u29 Z1474 29),(R (R Z5843 u56 56) u120 120),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2385 45),(R Z6831 u92 92),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3465⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3771,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z986,Z5193,Z986,Z986⟩,⟨(R u98 Z1757 98),Z6178,(R u98 Z1757 98),(R u98 Z1757 98)⟩,⟨(R u113 Z2605 113),(R (R Z7303 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z293,Z4142,Z293,Z293⟩,⟨Z1139,(R (R Z5404 u56 56) u120 120),Z1139,Z1139⟩,⟨(R u39 Z1983 39),Z6388,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨Z2982,(R (R Z7475 u16 16) u80 80),Z2982,Z2982⟩⟩,⟨⟨Z503,Z4479,Z503,Z503⟩,⟨Z1343,(R (R Z5649 u56 56) u120 120),Z1343,Z1343⟩,⟨(R u44 Z2249 44),Z6660,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u62 Z3268 62),Z7772,(R u62 Z3268 62),(R u62 Z3268 62)⟩⟩,⟨⟨(R Z694 u16 16),(R (R Z4962 u56 56) u120 120),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1496 93),Z5974,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u44 Z2440 44),Z6931,(R u44 Z2440 44),(R u44 Z2440 44)⟩,Z3528⟩⟩,⟨⟨⟨Z141,Z3847,Z141,Z141⟩,⟨Z1004,(R (R Z5254 u56 56) u120 120),Z1004,Z1004⟩,⟨(R (R Z1817 u97 97) u103 103),Z6246,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨(R u124 Z2663 124),(R (R Z7398 u16 16) u80 80),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨(R u72 Z386 72),(R (R Z4238 u56 56) u120 120),(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R u87 Z1191 87),(R (R Z5450 u56 56) u120 120),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2067,Z6436,Z2067,Z2067⟩,⟨(R Z3024 u60 60),Z7500,(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨Z531,Z4555,Z531,Z531⟩,⟨Z1380,(R (R Z5698 u56 56) u120 120),Z1380,Z1380⟩,⟨(R u109 Z2316 109),Z6765,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3328⟩,⟨⟨(R Z772 u80 80),(R (R Z5025 u56 56) u120 120),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1528 93),Z6016,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2497 49),Z7008,(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3613,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z5053 u56 56) u120 120),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1552 u126 126),Z6026,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u49 Z2505 49),Z7056,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R Z166 u8 8),Z3855,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1009,Z5272,Z1009,Z1009⟩,⟨(R u44 Z1827 44),Z6272,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u124 Z2674 124),(R (R Z7405 u16 16) u80 80),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨(R u72 Z398 72),Z4261,(R u72 Z398 72),(R u72 Z398 72)⟩,⟨(R u87 Z1196 87),Z5463,(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z2083,Z6448,Z2083,Z2083⟩,⟨(R u124 Z3031 124),(R Z7521 u92 92),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z543,Z4594,Z543,Z543⟩,⟨Z1385,(R (R Z5713 u56 56) u120 120),Z1385,Z1385⟩,⟨(R u109 Z2321 109),Z6778,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3682,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z922,Z5083,Z922,Z922⟩,⟨(R u93 (R u87 Z1594 87) 93),Z6070,(R u93 (R u87 Z1594 87) 93),(R u93 (R u87 Z1594 87) 93)⟩,⟨(R u49 Z2527 49),Z7116,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z194,Z3884,Z194,Z194⟩,⟨(R Z1041 u92 92),Z5322,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨(R Z1869 u108 108),(R (R (R Z6308 u16 16) u80 80) u92 92),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R (R Z2781 u120 120) u126 126),(R (R Z7425 u16 16) u80 80),(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨Z455,Z4334,Z455,Z455⟩,⟨(R u72 Z1244 72),Z5588,(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨(R u98 Z2180 98),(R Z6500 u92 92),(R u98 Z2180 98),(R u98 Z2180 98)⟩,⟨(R u124 (R (R Z3101 u92 92) u108 108) 124),Z7604,(R u124 (R (R Z3101 u92 92) u108 108) 124),(R u124 (R (R Z3101 u92 92) u108 108) 124)⟩⟩,⟨⟨Z562,Z4690,Z562,Z562⟩,⟨Z1419,Z5782,Z1419,Z1419⟩,⟨(R u45 Z2338 45),Z6803,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3430⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3739,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z959 u23 23),Z5142,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R (R Z1658 u80 80) u92 92),(R Z6126 u92 92),(R (R Z1658 u80 80) u92 92),(R (R Z1658 u80 80) u92 92)⟩,⟨(R u49 Z2578 49),(R Z7227 u92 92),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u72 Z277 72),Z4094,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1105,Z5364,Z1105,Z1105⟩,⟨Z1954,Z6352,Z1954,Z1954⟩,⟨(R u113 Z2928 113),(R (R Z7455 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z489,Z4443,Z489,Z489⟩,⟨Z1317,Z5616,Z1317,Z1317⟩,⟨Z2233,Z6592,Z2233,Z2233⟩,⟨(R Z3234 u61 61),Z7659,(R Z3234 u61 61),(R Z3234 u61 61)⟩⟩,⟨⟨(R (R Z615 u92 92) u108 108),Z4930,(R (R Z615 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,⟨(R u93 Z1485 93),(R (R Z5865 u56 56) u120 120),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z6850,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3795,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z993,(R (R Z5218 u56 56) u120 120),Z993,Z993⟩,⟨(R u98 (R Z1763 u97 97) 98),Z6200,(R u98 (R Z1763 u97 97) 98),(R u98 (R Z1763 u97 97) 98)⟩,⟨(R u113 Z2616 113),Z7320,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R (R Z321 u8 8) u23 23),Z4194,(R (R Z321 u8 8) u23 23),(R (R Z321 u8 8) u23 23)⟩,⟨Z1145,Z5432,Z1145,Z1145⟩,⟨(R u39 Z1996 39),Z6402,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R Z2997 u126 126),(R (R Z7480 u16 16) u80 80),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z509,(R (R Z4499 u56 56) u120 120),Z509,Z509⟩,⟨(R Z1355 u92 92),Z5666,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u44 Z2260 44),Z6692,(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨Z3300,Z7795,Z3300,Z3300⟩⟩,⟨⟨(R Z719 u80 80),(R (R Z4987 u56 56) u120 120),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1501 29),Z5984,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2475,(R (R Z6941 u16 16) u80 80),Z2475,Z2475⟩,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3619,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z5062,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1557 29),Z6036,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2510 113),(R (R (R Z7071 u16 16) u80 80) u92 92),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u72 Z174 72),Z3868,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1021,Z5284,Z1021,Z1021⟩,⟨Z1837,Z6284,Z1837,Z1837⟩,⟨(R u113 Z2713 113),(R (R Z7409 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R u72 Z403 72) u80 80),Z4266,(R (R u72 Z403 72) u80 80),(R (R u72 Z403 72) u80 80)⟩,⟨(R u87 Z1200 87),(R (R Z5469 u56 56) u120 120),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨(R u109 Z2115 109),Z6460,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u124 Z3035 124),Z7552,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z547,(R (R Z4606 u56 56) u120 120),Z547,Z547⟩,⟨Z1403,Z5724,Z1403,Z1403⟩,⟨(R u109 Z2325 109),(R (R (R Z6782 u16 16) u80 80) u92 92),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3357⟩⟩,⟨⟨⟨Z35,Z3706,Z35,Z35⟩,⟨Z927,Z5096,Z927,Z927⟩,⟨Z1624,Z6084,Z1624,Z1624⟩,⟨(R u113 Z2550 113),Z7146,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4055,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1065 u23 23),Z5342,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨(R u109 Z1906 109),(R (R Z6318 u16 16) u80 80),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R Z2785 u126 126),(R (R Z7431 u16 16) u80 80),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z470,Z4350,Z470,Z470⟩,⟨(R u29 Z1266 29),(R (R Z5594 u56 56) u120 120),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u44 Z2191 44),(R Z6516 u92 92),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7622,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z568,(R (R Z4695 u56 56) u120 120),Z568,Z568⟩,⟨Z1427,Z5801,Z1427,Z1427⟩,⟨(R u109 Z2359 109),Z6812,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3455⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3759,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R u87 Z968 87),(R (R Z5161 u56 56) u120 120),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨(R u98 Z1749 98),Z6138,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u49 Z2588 49),Z7291,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u72 Z285 72),(R (R Z4105 u56 56) u120 120),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1114,Z5372,Z1114,Z1114⟩,⟨(R u98 Z1962 98),(R Z6360 u92 92),(R u98 Z1962 98),(R u98 Z1962 98)⟩,⟨(R u62 Z2952 62),(R (R Z7459 u16 16) u80 80),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨Z496,(R (R Z4453 u56 56) u120 120),Z496,Z496⟩,⟨Z1327,Z5632,Z1327,Z1327⟩,⟨(R Z2238 u108 108),Z6614,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3258,(R Z7706 u92 92),Z3258,Z3258⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4942,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1489 93),Z5960,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2411 109),Z6862,(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3811,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z997,Z5242,Z997,Z997⟩,⟨(R u39 Z1783 39),Z6224,(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R (R Z2649 u56 56) u60 60),Z7341,(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨(R u87 (R u72 Z332 72) 87),Z4215,(R u87 (R u72 Z332 72) 87),(R u87 (R u72 Z332 72) 87)⟩,⟨(R u87 Z1178 87),Z5437,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R u39 Z2003 39),Z6414,(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨Z3016,(R (R Z7485 u16 16) u80 80),Z3016,Z3016⟩⟩,⟨⟨Z513,Z4519,Z513,Z513⟩,⟨(R Z1359 u92 92),(R (R Z5676 u56 56) u120 120),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R (R u44 Z2267 44) u60 60),Z6708,(R (R u44 Z2267 44) u60 60),(R (R u44 Z2267 44) u60 60)⟩,Z3318⟩,⟨⟨Z724,Z4996,Z724,Z724⟩,⟨(R u29 Z1505 29),Z5996,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R Z2485 u80 80),Z6950,(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3570⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3647,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z894,Z5068,Z894,Z894⟩,⟨(R u93 Z1580 93),Z6048,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2515 113),(R (R Z7077 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u72 Z180 72),Z3876,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1028,Z5302,Z1028,Z1028⟩,⟨(R u98 Z1848 98),(R (R Z6294 u16 16) u80 80),(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u62 Z2742 62),(R (R Z7414 u16 16) u80 80),(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨(R u1 Z408 1),Z4310,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u87 Z1228 87),Z5480,(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨Z2136,Z6472,Z2136,Z2136⟩,⟨Z3044,Z7569,Z3044,Z3044⟩⟩,⟨⟨Z554,Z4651,Z554,Z554⟩,⟨(R Z1409 u92 92),(R (R Z5739 u56 56) u120 120),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u45 Z2330 45),(R (R Z6788 u16 16) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3378⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3725,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z932,Z5121,Z932,Z932⟩,⟨(R Z1630 u16 16),Z6094,(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R u113 (R u98 Z2554 98) 113),(R (R (R Z7191 u16 16) u80 80) u92 92),(R u113 (R u98 Z2554 98) 113),(R u113 (R u98 Z2554 98) 113)⟩⟩,⟨⟨Z255,Z4074,Z255,Z255⟩,⟨(R u93 (R u87 Z1082 87) 93),(R (R Z5348 u56 56) u120 120),(R u93 (R u87 Z1082 87) 93),(R u93 (R u87 Z1082 87) 93)⟩,⟨Z1940,(R (R Z6330 u16 16) u80 80),Z1940,Z1940⟩,⟨(R u39 Z2804 39),(R (R (R Z7436 u16 16) u80 80) u92 92),(R u39 Z2804 39),(R u39 Z2804 39)⟩⟩,⟨⟨Z475,Z4367,Z475,Z475⟩,⟨(R u93 Z1286 93),Z5602,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u44 Z2198 44),(R Z6528 u92 92),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u62 Z3175 62),(R Z7635 u92 92),(R u62 Z3175 62),(R u62 Z3175 62)⟩⟩,⟨⟨(R u44 Z575 44),Z4905,(R u44 Z575 44),(R u44 Z575 44)⟩,⟨(R u29 Z1468 29),(R (R Z5813 u56 56) u120 120),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2382,Z6823,Z2382,Z2382⟩,Z3462⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3765,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u87 Z979 87),(R (R Z5179 u56 56) u120 120),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨(R u98 Z1753 98),Z6166,(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨(R u113 Z2602 113),(R (R Z7298 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u72 Z289 72),Z4119,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1133,(R (R Z5386 u56 56) u120 120),Z1133,Z1133⟩,⟨(R u98 Z1969 98),Z6382,(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨(R Z2970 u60 60),(R (R Z7466 u16 16) u80 80),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z500,Z4470,Z500,Z500⟩,⟨Z1333,Z5642,Z1333,Z1333⟩,⟨(R u44 Z2244 44),Z6628,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z3263,(R Z7726 u92 92),Z3263,Z3263⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4951,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1493 93),Z5968,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2424 109),Z6877,(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3842,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1001,Z5249,Z1001,Z1001⟩,⟨(R (R Z1813 u97 97) u103 103),Z6240,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨(R (R Z2653 u56 56) u60 60),(R Z7350 u92 92),(R (R Z2653 u56 56) u60 60),(R (R Z2653 u56 56) u60 60)⟩⟩,⟨⟨(R u72 Z382 72),Z4230,(R u72 Z382 72),(R u72 Z382 72)⟩,⟨(R u87 Z1183 87),Z5445,(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨(R u39 Z2035 39),Z6428,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R Z3021 u60 60),(R Z7490 u92 92),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨Z522,(R (R Z4538 u56 56) u120 120),Z522,Z522⟩,⟨Z1369,Z5692,Z1369,Z1369⟩,⟨(R u109 Z2313 109),Z6752,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3324⟩,⟨⟨(R Z748 u16 16),(R (R Z5008 u56 56) u120 120),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u62 (R u29 Z1509 29) 62),Z6008,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u49 Z2493 49),Z6981,(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3578⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3672,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z907,Z5076,Z907,Z907⟩,⟨(R u93 (R u87 Z1590 87) 93),(R Z6058 u92 92),(R u93 (R u87 Z1590 87) 93),(R u93 (R u87 Z1590 87) 93)⟩,⟨Z2522,Z7083,Z2522,Z2522⟩⟩,⟨⟨(R u72 Z185 72),Z3880,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R Z1037 u92 92),Z5314,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨(R u98 Z1856 98),(R (R Z6302 u16 16) u80 80),(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨(R u62 Z2754 62),(R (R Z7419 u16 16) u80 80),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨(R u65 Z440 65),Z4326,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u87 (R u72 Z1233 72) 87),(R (R Z5495 u56 56) u120 120),(R u87 (R u72 Z1233 72) 87),(R u87 (R u72 Z1233 72) 87)⟩,⟨(R Z2161 u34 34),Z6480,(R Z2161 u34 34),(R Z2161 u34 34)⟩,⟨(R u124 Z3083 124),(R Z7582 u92 92),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z558,Z4670,Z558,Z558⟩,⟨Z1414,(R (R Z5770 u56 56) u120 120),Z1414,Z1414⟩,⟨(R u45 Z2334 45),Z6793,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3733,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z944,Z5131,Z944,Z944⟩,⟨(R Z1654 u92 92),Z6114,(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨(R u113 (R u98 Z2558 98) 113),(R (R Z7197 u16 16) u80 80),(R u113 (R u98 Z2558 98) 113),(R u113 (R u98 Z2558 98) 113)⟩⟩,⟨⟨(R Z270 u8 8),Z4079,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1096,Z5354,Z1096,Z1096⟩,⟨Z1948,(R (R Z6344 u16 16) u80 80),Z1948,Z1948⟩,⟨(R u49 Z2895 49),(R (R (R Z7441 u16 16) u80 80) u92 92),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z481,Z4429,Z481,Z481⟩,⟨Z1304,Z5610,Z1304,Z1304⟩,⟨Z2205,Z6580,Z2205,Z2205⟩,⟨(R u62 (R Z3182 u61 61) 62),Z7654,(R u62 (R Z3182 u61 61) 62),(R u62 (R Z3182 u61 61) 62)⟩⟩,⟨⟨(R u44 Z585 44),Z4912,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u29 Z1475 29),(R (R Z5849 u56 56) u120 120),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2386 45),(R Z6833 u92 92),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3467⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3773,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z989,Z5197,Z989,Z989⟩,⟨(R u98 (R Z1759 u97 97) 98),Z6180,(R u98 (R Z1759 u97 97) 98),(R u98 (R Z1759 u97 97) 98)⟩,⟨(R u113 Z2612 113),(R (R Z7305 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z298,Z4155,Z298,Z298⟩,⟨Z1140,Z5407,Z1140,Z1140⟩,⟨(R u39 Z1984 39),Z6392,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u124 Z2986 124),(R (R Z7476 u16 16) u80 80),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z504,Z4486,Z504,Z504⟩,⟨Z1350,Z5656,Z1350,Z1350⟩,⟨(R u44 Z2251 44),Z6664,(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨Z3274,Z7775,Z3274,Z3274⟩⟩,⟨⟨(R Z695 u16 16),Z4965,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1497 93),Z5976,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u44 Z2441 44),(R (R Z6932 u16 16) u80 80),(R u44 Z2441 44),(R u44 Z2441 44)⟩,Z3531⟩⟩,⟨⟨⟨Z161,Z3850,Z161,Z161⟩,⟨Z1005,Z5257,Z1005,Z1005⟩,⟨Z1818,(R Z6252 u92 92),Z1818,Z1818⟩,⟨Z2664,(R (R Z7399 u16 16) u80 80),Z2664,Z2664⟩⟩,⟨⟨(R u72 Z389 72),(R (R Z4239 u56 56) u120 120),(R u72 Z389 72),(R u72 Z389 72)⟩,⟨(R u87 Z1192 87),Z5455,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R u72 Z2069 72),Z6440,(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨(R u124 Z3026 124),(R Z7501 u92 92),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z536,Z4567,Z536,Z536⟩,⟨Z1381,(R (R Z5704 u56 56) u120 120),Z1381,Z1381⟩,⟨(R u109 Z2317 109),Z6767,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3333⟩,⟨⟨(R Z773 u80 80),Z5028,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1529 93),Z6018,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2499 49),Z7030,(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3586⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3614,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z5057,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1553,Z6028,Z1553,Z1553⟩,⟨(R u113 Z2506 113),(R (R Z7068 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z167 u8 8),Z3857,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1016,(R (R Z5273 u56 56) u120 120),Z1016,Z1016⟩,⟨Z1828,Z6276,Z1828,Z1828⟩,⟨(R Z2677 u120 120),(R (R Z7406 u16 16) u80 80),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R (R u72 Z400 72) u80 80),Z4262,(R (R u72 Z400 72) u80 80),(R (R u72 Z400 72) u80 80)⟩,⟨(R u87 Z1197 87),Z5464,(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨(R u45 Z2084 45),(R Z6450 u92 92),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u124 Z3032 124),Z7533,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z544,Z4595,Z544,Z544⟩,⟨Z1386,Z5718,Z1386,Z1386⟩,⟨(R u109 Z2322 109),(R (R Z6779 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3684,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z924,(R (R Z5084 u56 56) u120 120),Z924,Z924⟩,⟨(R u93 Z1595 93),Z6078,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2529 49),(R Z7127 u92 92),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3885,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1042,(R (R Z5323 u56 56) u120 120),Z1042,Z1042⟩,⟨Z1871,(R (R Z6313 u16 16) u80 80),Z1871,Z1871⟩,⟨(R (R Z2782 u120 120) u126 126),(R (R Z7426 u16 16) u80 80),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨Z459,Z4335,Z459,Z459⟩,⟨Z1254,Z5589,Z1254,Z1254⟩,⟨(R u98 Z2182 98),(R Z6502 u92 92),(R u98 Z2182 98),(R u98 Z2182 98)⟩,⟨(R u124 (R (R Z3102 u92 92) u108 108) 124),Z7606,(R u124 (R (R Z3102 u92 92) u108 108) 124),(R u124 (R (R Z3102 u92 92) u108 108) 124)⟩⟩,⟨⟨Z563,Z4691,Z563,Z563⟩,⟨Z1421,(R (R Z5785 u56 56) u120 120),Z1421,Z1421⟩,⟨(R u62 (R u45 Z2339 45) 62),Z6805,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,Z3451⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3741,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z960,(R (R Z5144 u56 56) u120 120),Z960,Z960⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6128 u92 92),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2579 49),(R Z7247 u92 92),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z281,Z4095,Z281,Z281⟩,⟨Z1107,Z5367,Z1107,Z1107⟩,⟨(R u98 Z1956 98),Z6354,(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨(R u113 Z2933 113),(R (R Z7456 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z491,Z4445,Z491,Z491⟩,⟨Z1321,Z5618,Z1321,Z1321⟩,⟨Z2235,Z6596,Z2235,Z2235⟩,⟨(R Z3235 u61 61),Z7661,(R Z3235 u61 61),(R Z3235 u61 61)⟩⟩,⟨⟨(R (R (R Z616 u80 80) u92 92) u108 108),(R (R Z4933 u56 56) u120 120),(R (R (R Z616 u80 80) u92 92) u108 108),(R (R (R Z616 u80 80) u92 92) u108 108)⟩,⟨(R u93 Z1486 93),Z5954,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 (R u39 Z2397 39) 45),Z6851,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3797,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z994,Z5235,Z994,Z994⟩,⟨Z1765,Z6204,Z1765,Z1765⟩,⟨(R u113 Z2617 113),(R Z7332 u92 92),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u72 Z328 72),Z4195,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z1146,Z5433,Z1146,Z1146⟩,⟨(R u39 Z1998 39),Z6404,(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨Z2999,(R (R Z7481 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨Z510,Z4510,Z510,Z510⟩,⟨(R Z1356 u92 92),(R (R Z5668 u56 56) u120 120),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R (R u44 Z2263 44) u60 60),Z6696,(R (R u44 Z2263 44) u60 60),(R (R u44 Z2263 44) u60 60)⟩,⟨(R u124 Z3309 124),Z7804,(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨(R Z720 u80 80),Z4991,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1502 29),(R Z5986 u92 92),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R Z2482 u108 108),(R (R Z6942 u16 16) u80 80),(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3555⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3620,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z5063,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1565 29),Z6038,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2511 113),(R (R Z7073 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z175,Z3873,Z175,Z175⟩,⟨Z1022,(R (R Z5294 u56 56) u120 120),Z1022,Z1022⟩,⟨(R u44 Z1838 44),Z6288,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u113 Z2719 113),(R (R Z7410 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R u72 Z404 72) u80 80),Z4270,(R (R u72 Z404 72) u80 80),(R (R u72 Z404 72) u80 80)⟩,⟨Z1201,Z5474,Z1201,Z1201⟩,⟨(R u109 Z2116 109),Z6462,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z3037,Z7556,Z3037,Z3037⟩⟩,⟨⟨Z548,(R (R Z4607 u56 56) u120 120),Z548,Z548⟩,⟨Z1406,Z5732,Z1406,Z1406⟩,⟨(R u109 Z2326 109),(R (R Z6784 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3359⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3707,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z929,(R (R Z5098 u56 56) u120 120),Z929,Z929⟩,⟨(R Z1627 u16 16),Z6086,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 (R u98 Z2551 98) 113),(R (R Z7173 u16 16) u80 80),(R u113 (R u98 Z2551 98) 113),(R u113 (R u98 Z2551 98) 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4062,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 (R u87 Z1070 87) 93),Z5345,(R u93 (R u87 Z1070 87) 93),(R u93 (R u87 Z1070 87) 93)⟩,⟨(R u109 Z1917 109),(R (R Z6320 u16 16) u80 80),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R (R Z2786 u120 120) u126 126),(R (R Z7432 u16 16) u80 80),(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨Z471,(R (R Z4354 u56 56) u120 120),Z471,Z471⟩,⟨(R u29 Z1267 29),Z5597,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u44 Z2192 44),(R Z6518 u92 92),(R u44 Z2192 44),(R u44 Z2192 44)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7626,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u44 Z569 44),Z4706,(R u44 Z569 44),(R u44 Z569 44)⟩,⟨Z1430,(R (R Z5803 u56 56) u120 120),Z1430,Z1430⟩,⟨(R u109 Z2360 109),Z6813,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3456⟩⟩,⟨⟨⟨Z88,Z3762,Z88,Z88⟩,⟨(R u87 Z969 87),Z5172,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨(R u98 Z1750 98),Z6146,(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨(R u49 Z2589 49),(R (R Z7294 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u72 Z286 72),(R (R Z4106 u56 56) u120 120),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1117,Z5376,Z1117,Z1117⟩,⟨(R u98 Z1963 98),Z6366,(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R u62 Z2953 62),(R (R Z7460 u16 16) u80 80),(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨Z497,(R (R Z4454 u56 56) u120 120),Z497,Z497⟩,⟨Z1328,(R (R Z5634 u56 56) u120 120),Z1328,Z1328⟩,⟨(R Z2239 u108 108),Z6620,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3259,(R Z7711 u92 92),Z3259,Z3259⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4946,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1490 93),Z5962,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2412 109),Z6869,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3813,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z998,(R (R Z5243 u56 56) u120 120),Z998,Z998⟩,⟨Z1789,Z6228,Z1789,Z1789⟩,⟨(R (R Z2650 u56 56) u60 60),(R Z7344 u92 92),(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩⟩,⟨⟨(R u87 (R u72 Z334 72) 87),Z4219,(R u87 (R u72 Z334 72) 87),(R u87 (R u72 Z334 72) 87)⟩,⟨(R u87 Z1179 87),(R (R Z5439 u56 56) u120 120),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2030,Z6416,Z2030,Z2030⟩,⟨Z3018,(R (R Z7486 u16 16) u80 80),Z3018,Z3018⟩⟩,⟨⟨Z517,Z4527,Z517,Z517⟩,⟨Z1360,Z5679,Z1360,Z1360⟩,⟨(R (R u44 Z2268 44) u60 60),Z6730,(R (R u44 Z2268 44) u60 60),(R (R u44 Z2268 44) u60 60)⟩,Z3319⟩,⟨⟨(R Z745 u16 16),(R (R Z4998 u56 56) u120 120),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1506 29),Z5998,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R (R Z2486 u80 80) u108 108),Z6958,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3649,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z904,(R (R Z5069 u56 56) u120 120),Z904,Z904⟩,⟨(R u93 (R u87 Z1581 87) 93),Z6052,(R u93 (R u87 Z1581 87) 93),(R u93 (R u87 Z1581 87) 93)⟩,⟨(R u113 Z2517 113),(R (R Z7078 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z181,Z3877,Z181,Z181⟩,⟨Z1031,(R (R Z5303 u56 56) u120 120),Z1031,Z1031⟩,⟨Z1850,(R (R Z6296 u16 16) u80 80),Z1850,Z1850⟩,⟨(R u62 Z2743 62),(R (R Z7415 u16 16) u80 80),(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨(R u1 Z420 1),Z4311,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u87 Z1229 87),Z5488,(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨(R u44 Z2140 44),Z6474,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z3051,Z7570,Z3051,Z3051⟩⟩,⟨⟨Z555,(R (R Z4657 u56 56) u120 120),Z555,Z555⟩,⟨(R Z1410 u92 92),(R (R Z5743 u56 56) u120 120),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u45 Z2331 45),(R (R Z6789 u16 16) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3382⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3726,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z933,(R (R Z5123 u56 56) u120 120),Z933,Z933⟩,⟨(R Z1631 u16 16),Z6096,(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R u113 Z2555 113),(R (R Z7193 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z256,Z4075,Z256,Z256⟩,⟨(R u93 (R u87 Z1083 87) 93),Z5351,(R u93 (R u87 Z1083 87) 93),(R u93 (R u87 Z1083 87) 93)⟩,⟨(R Z1945 u34 34),(R (R Z6337 u16 16) u80 80),(R Z1945 u34 34),(R Z1945 u34 34)⟩,⟨(R u87 Z2828 87),(R (R (R Z7438 u16 16) u80 80) u92 92),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨Z476,Z4422,Z476,Z476⟩,⟨(R u93 Z1287 93),Z5603,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u44 Z2199 44),Z6570,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R u62 (R Z3179 u61 61) 62),(R Z7637 u92 92),(R u62 (R Z3179 u61 61) 62),(R u62 (R Z3179 u61 61) 62)⟩⟩,⟨⟨Z579,Z4908,Z579,Z579⟩,⟨(R u29 Z1471 29),(R (R Z5839 u56 56) u120 120),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2383 45),Z6828,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3463⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3767,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u87 Z980 87),(R (R Z5183 u56 56) u120 120),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨(R u98 Z1755 98),(R (R Z6173 u16 16) u80 80),(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨(R u113 Z2603 113),(R (R Z7299 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z290,Z4126,Z290,Z290⟩,⟨Z1134,(R (R Z5399 u56 56) u120 120),Z1134,Z1134⟩,⟨Z1974,Z6384,Z1974,Z1974⟩,⟨(R u124 Z2975 124),(R (R Z7467 u16 16) u80 80),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z501,Z4474,Z501,Z501⟩,⟨Z1341,(R (R Z5643 u56 56) u120 120),Z1341,Z1341⟩,⟨(R u44 Z2246 44),Z6656,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3264,Z7770,Z3264,Z3264⟩⟩,⟨⟨Z671,Z4954,Z671,Z671⟩,⟨(R u93 Z1494 93),(R (R Z5970 u16 16) u80 80),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R Z2433 u103 103),Z6882,(R Z2433 u103 103),(R Z2433 u103 103)⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3843,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1002,Z5252,Z1002,Z1002⟩,⟨(R (R Z1814 u97 97) u103 103),Z6242,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨(R (R Z2654 u56 56) u60 60),(R Z7351 u92 92),(R (R Z2654 u56 56) u60 60),(R (R Z2654 u56 56) u60 60)⟩⟩,⟨⟨(R u72 Z383 72),Z4231,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨(R u87 Z1184 87),Z5447,(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2041,Z6432,Z2041,Z2041⟩,⟨(R Z3022 u60 60),Z7495,(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨Z524,(R (R Z4539 u56 56) u120 120),Z524,Z524⟩,⟨Z1370,(R (R Z5694 u56 56) u120 120),Z1370,Z1370⟩,⟨(R u109 Z2314 109),Z6763,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3325⟩,⟨⟨Z750,(R (R Z5017 u56 56) u120 120),Z750,Z750⟩,⟨(R u62 (R u29 Z1510 29) 62),Z6012,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u49 Z2494 49),(R Z6987 u92 92),(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3581⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3675,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z908,Z5077,Z908,Z908⟩,⟨(R u93 Z1591 93),(R Z6060 u92 92),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2523 49),Z7095,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u72 Z186 72),Z3881,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1038,Z5315,Z1038,Z1038⟩,⟨(R u98 Z1857 98),(R (R Z6304 u16 16) u80 80),(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R Z2757 u56 56),(R (R Z7421 u16 16) u80 80),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u65 Z441 65),Z4327,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u87 (R u72 Z1235 72) 87),(R (R Z5499 u56 56) u120 120),(R u87 (R u72 Z1235 72) 87),(R u87 (R u72 Z1235 72) 87)⟩,⟨(R u98 Z2170 98),Z6488,(R u98 Z2170 98),(R u98 Z2170 98)⟩,⟨(R u124 Z3089 124),(R Z7583 u92 92),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z559,Z4671,Z559,Z559⟩,⟨Z1415,Z5774,Z1415,Z1415⟩,⟨(R u62 (R u45 Z2335 45) 62),(R Z6795 u92 92),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3735,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z945,Z5132,Z945,Z945⟩,⟨(R (R Z1655 u80 80) u92 92),Z6116,(R (R Z1655 u80 80) u92 92),(R (R Z1655 u80 80) u92 92)⟩,⟨Z2575,(R (R Z7199 u16 16) u80 80),Z2575,Z2575⟩⟩,⟨⟨(R Z273 u8 8),Z4083,(R Z273 u8 8),(R Z273 u8 8)⟩,⟨Z1098,Z5357,Z1098,Z1098⟩,⟨(R Z1949 u34 34),(R (R Z6345 u16 16) u80 80),(R Z1949 u34 34),(R Z1949 u34 34)⟩,⟨(R u49 Z2907 49),(R (R (R Z7442 u16 16) u80 80) u92 92),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z483,Z4430,Z483,Z483⟩,⟨Z1307,Z5611,Z1307,Z1307⟩,⟨Z2209,Z6584,Z2209,Z2209⟩,⟨(R u62 (R Z3183 u61 61) 62),Z7655,(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨Z593,Z4914,Z593,Z593⟩,⟨(R u29 Z1477 29),(R (R Z5853 u56 56) u120 120),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 (R u39 Z2393 39) 45),(R Z6834 u92 92),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,Z3488⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3774,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z990,Z5199,Z990,Z990⟩,⟨(R u98 (R Z1760 u97 97) 98),Z6184,(R u98 (R Z1760 u97 97) 98),(R u98 (R Z1760 u97 97) 98)⟩,⟨(R u113 Z2613 113),(R (R Z7306 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z300,Z4162,Z300,Z300⟩,⟨Z1142,(R (R Z5408 u56 56) u120 120),Z1142,Z1142⟩,⟨(R u39 Z1987 39),Z6396,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u124 Z2987 124),(R (R Z7477 u16 16) u80 80),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z506,Z4490,Z506,Z506⟩,⟨Z1352,Z5657,Z1352,Z1352⟩,⟨(R u44 Z2253 44),Z6668,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨(R u62 Z3280 62),Z7782,(R u62 Z3280 62),(R u62 Z3280 62)⟩⟩,⟨⟨Z696,Z4980,Z696,Z696⟩,⟨(R u93 Z1498 93),Z5978,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u44 Z2452 44),(R (R Z6934 u16 16) u80 80),(R u44 Z2452 44),(R u44 Z2452 44)⟩,Z3545⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3852,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1006,Z5262,Z1006,Z1006⟩,⟨(R u44 Z1823 44),Z6260,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u124 Z2668 124),(R (R (R Z7400 u16 16) u80 80) u92 92),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R u72 Z391 72),Z4250,(R u72 Z391 72),(R u72 Z391 72)⟩,⟨(R u87 Z1193 87),Z5457,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u72 Z2071 72),Z6442,(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨(R u124 Z3028 124),Z7503,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z539,(R (R Z4574 u56 56) u120 120),Z539,Z539⟩,⟨Z1382,Z5708,Z1382,Z1382⟩,⟨(R u109 Z2318 109),Z6770,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3335⟩,⟨⟨(R Z774 u80 80),(R (R Z5038 u56 56) u120 120),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1531 93),Z6020,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2500 49),Z7035,(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3589⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35497 ok35497)
