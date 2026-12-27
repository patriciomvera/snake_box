import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1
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
private def s28253 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 954846689523949592) (lf 57349) (lf 57349)) (node (lf 157232243359758) (lf 7084333437505344225310) (lf 157232243359758) (lf 157232243359758)) (node (lf 14027366541) (lf 13959299099) (lf 14027366541) (lf 14027366541)) (lf 140753462198480)) (node (node (lf 1188963496839159814) (lf 954858784151855150) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 90068884478223274941366282) (lf 98967723868206) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 48934106587207) (lf 138001997414448) (lf 48934106587207) (lf 48934106587207)) (lf 3129454)) (node (node (lf 783713206245908614) (lf 1008898685172187152) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 31339638464533) (lf 1130537656016338952) (lf 31339638464533) (lf 31339638464533)) (node (lf 1843421) (lf 1130534362850115672) (lf 1843421) (lf 1843421)) (lf 3424565)) (node (node (lf 2080579607) (lf 7822284261949826400280) (lf 2080579607) (lf 2080579607)) (node (lf 2056347) (lf 1130538755930636302) (lf 2056347) (lf 2056347)) (node (lf 7047274535) (lf 828744798566744086) (lf 7047274535) (lf 7047274535)) (lf 3228009))) (node (node (node (lf 872488965) (lf 963856087936163868) (lf 872488965) (lf 872488965)) (node (lf 1351717) (lf 7896161313535881281566) (lf 1351717) (lf 1351717)) (node (lf 7449698375) (lf 2097403) (lf 7449698375) (lf 7449698375)) (lf 16443662549)) (node (node (lf 2885787659) (lf 954868679756505152) (lf 2885787659) (lf 2885787659)) (node (lf 59926403915789) (lf 8265006135112823734324) (lf 59926403915789) (lf 59926403915789)) (node (lf 8191327264458147414166) (lf 882806692436803640) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3449251)) (node (node (lf 114908697059465) (lf 105562780467216) (lf 114908697059465) (lf 114908697059465)) (node (lf 9002857885867424759972) (lf 85221546786828) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9445746397716005191888) (lf 140754334629998) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3547567)) (node (node (lf 7895918115861830975622) (lf 774711505353801756) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12685058221) (lf 936833944576983060) (lf 12685058221) (lf 12685058221)) (node (lf 1908841) (lf 13959299120) (lf 1908841) (lf 1908841)) (lf 3252619))) (node (node (node (lf 13221601413) (lf 107213927809068) (lf 13221601413) (lf 13221601413)) (node (lf 1368103) (lf 963869287578779700) (lf 1368103) (lf 1368103)) (node (lf 14430150867) (lf 1130534359360454692) (lf 14430150867) (lf 14430150867)) (lf 16577896633)) (node (node (lf 10537246859) (lf 963886881576763476) (lf 10537246859) (lf 10537246859)) (node (lf 61026184060943) (lf 137997836312584) (lf 61026184060943) (lf 61026184060943)) (node (lf 14564384921) (lf 1130531062973005892) (lf 14564384921) (lf 14564384921)) (lf 3375389)) (node (node (lf 15944596496403) (lf 756691609017630744) (lf 15944596496403) (lf 15944596496403)) (node (lf 1396180759026647062) (lf 1071941932861472780) (lf 1396180759026647062) (lf 1396180759026647062)) (node (lf 1876131) (lf 114358605185036) (lf 1876131) (lf 1876131)) (lf 3342675)) (node (node (lf 84122774184073) (lf 7084333436405832597532) (lf 84122774184073) (lf 84122774184073)) (node (lf 140750441906360) (lf 1130504671606538262) (lf 140750441906360) (lf 140750441906360)) (node (lf 16040960235) (lf 17181491270) (lf 16040960235) (lf 16040960235)) (lf 3539327))) (node (node (node (lf 9597689991) (lf 783720904101576748) (lf 9597689991) (lf 9597689991)) (node (lf 128105521160359) (lf 8264925065921484406828) (lf 128105521160359) (lf 128105521160359)) (node (lf 119311307530437) (lf 1044926383417786406) (lf 119311307530437) (lf 119311307530437)) (lf 1153056760913527000)) (node (node (lf 3154255887) (lf 85771570872336) (lf 3154255887) (lf 3154255887)) (node (lf 26941189365777) (lf 828747552714588168) (lf 26941189365777) (lf 26941189365777)) (node (lf 2056415) (lf 1130533262130511942) (lf 2056415) (lf 2056415)) (lf 3326245)) (node (node (lf 99516339658901) (lf 6420241640352802766872) (lf 99516339658901) (lf 99516339658901)) (node (lf 499739) (lf 85221681004558) (lf 499739) (lf 499739)) (node (lf 6778560549) (lf 17181032462) (lf 6778560549) (lf 6778560549)) (lf 3490139)) (node (node (lf 253979) (lf 7896161312436369653788) (lf 253979) (lf 253979)) (node (lf 1630279) (lf 11006148635) (lf 1630279) (lf 1630279)) (node (lf 909359) (lf 135256305746036) (lf 909359) (lf 909359)) (lf 92369916723224)))) (node (node (node (node (lf 1138821) (lf 711654507528044572) (lf 1138821) (lf 1138821)) (node (lf 999886538786652302) (lf 8264925058224903012382) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1062970472298791108) (lf 16846094424) (lf 1062970472298791108) (lf 1062970472298791108)) (lf 7852679219)) (node (node (lf 92919001325703) (lf 12080021539) (lf 92919001325703) (lf 92919001325703)) (node (lf 11745452171) (lf 7822284274044454305838) (lf 11745452171) (lf 11745452171)) (node (lf 65426781003799) (lf 127553751547952) (lf 65426781003799) (lf 65426781003799)) (lf 17248821441)) (node (node (lf 26939175854093) (lf 94567664025616) (lf 26939175854093) (lf 26939175854093)) (node (lf 93091568025198314593337380) (lf 698136016963354636) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1810589) (lf 1130533264412213352) (lf 1810589) (lf 1810589)) (lf 3359035)) (node (node (lf 47830836371475) (lf 117657945423896) (lf 47830836371475) (lf 47830836371475)) (node (lf 4362575917) (lf 9932333076) (lf 4362575917) (lf 4362575917)) (node (lf 7986798663) (lf 108862657576996) (lf 7986798663) (lf 7986798663)) (lf 3457387))) (node (node (node (lf 1409392645) (lf 783715955963707422) (lf 1409392645) (lf 1409392645)) (node (lf 10773348927598900822020) (lf 810742502201393196) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1504246260973486094) (lf 137999715532836) (lf 1504246260973486094) (lf 1504246260973486094)) (lf 16443416757)) (node (node (lf 11476787339) (lf 1008911880586788928) (lf 11476787339) (lf 11476787339)) (node (lf 130303739076749) (lf 7896161325630509187124) (lf 130303739076749) (lf 130303739076749)) (node (lf 9076798001593970114710) (lf 1130517868027969592) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3178761)) (node (node (lf 936828446616682632) (lf 117657408552976) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 9002857885867424645268) (lf 882790748511567884) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1153045214564909264) (lf 9127198728) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3260741)) (node (node (lf 963857191810515078) (lf 11275567132) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12953575583) (lf 1130531059751780372) (lf 12953575583) (lf 12953575583)) (node (lf 197919140266084) (lf 114361557975096) (lf 197919140266084) (lf 197919140266084)) (lf 3375485))) (node (node (node (lf 7231862348606289805445) (lf 105564391891008) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 96218610196615) (lf 963875884648546368) (lf 96218610196615) (lf 96218610196615)) (node (lf 14430134419) (lf 91262686642203) (lf 14430134419) (lf 14430134419)) (lf 16577798329)) (node (node (lf 9731940485) (lf 756688309945827344) (lf 9731940485) (lf 9731940485)) (node (lf 11142049619144025096206) (lf 1130480481410842632) (lf 11142049619144025096206) (lf 11142049619144025096206)) (node (lf 15101272217) (lf 1130534361507938372) (lf 15101272217) (lf 15101272217)) (lf 3522845)) (node (node (lf 46731190542357) (lf 7084261376612771282968) (lf 46731190542357) (lf 46731190542357)) (node (lf 4362543129) (lf 1107970729880502284) (lf 4362543129) (lf 4362543129)) (node (lf 1990819) (lf 7969732107153134878732) (lf 1990819) (lf 1990819)) (lf 3359063)) (node (node (lf 119307280507017) (lf 8264925057125391384604) (lf 119307280507017) (lf 119307280507017)) (node (lf 680003) (lf 1130512368188047382) (lf 680003) (lf 680003)) (node (lf 1941613) (lf 17181573200) (lf 1941613) (lf 1941613)) (lf 92369916657680))) (node (node (node (lf 10134610055) (lf 864785697394393132) (lf 10134610055) (lf 10134610055)) (node (lf 128104447385737) (lf 7896017206044386557996) (lf 128104447385737) (lf 128104447385737)) (node (lf 119311307415701) (lf 1071947981182058534) (lf 119311307415701) (lf 119311307415701)) (lf 1153055660596461752)) (node (node (lf 81604190059559036492267526) (lf 6420178585559972954128) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 1369129474381414416) (lf 891797947497889800) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 1728667) (lf 1130538759688732742) (lf 1728667) (lf 1728667)) (lf 3309863)) (node (node (lf 117110136316053) (lf 7822194189957278826520) (lf 117110136316053) (lf 117110136316053)) (node (lf 1548467) (lf 1130512367651176462) (lf 1548467) (lf 1548467)) (node (lf 15638241445) (lf 107762072190996) (lf 15638241445) (lf 15638241445)) (lf 3408225)) (node (node (lf 1269907) (lf 864783498035593246) (lf 1269907) (lf 1269907)) (node (lf 126457193447558) (lf 16845684774) (lf 126457193447558) (lf 126457193447558)) (node (lf 16040960233) (lf 972867685371478052) (lf 16040960233) (lf 16040960233)) (lf 878296495538143256)))) (node (node (node (node (lf 1204359) (lf 810737553593761820) (lf 1204359) (lf 1204359)) (node (lf 303139) (lf 8264952079822667284510) (lf 303139) (lf 303139)) (node (lf 1062970471896088716) (lf 15973179502) (lf 1062970471896088716) (lf 1062970471896088716)) (lf 16577880275)) (node (node (lf 92919001391241) (lf 954862087988478004) (lf 92919001391241) (lf 92919001391241)) (node (lf 26941055131661) (lf 117659421818926) (lf 26941055131661) (lf 26941055131661)) (node (lf 12618104419557713788950) (lf 130852286480432) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 3195139)) (node (node (lf 44533509398543) (lf 7084333429808762830864) (lf 44533509398543) (lf 44533509398543)) (node (lf 103916265447589) (lf 698140415009931276) (lf 103916265447589) (lf 103916265447589)) (node (lf 1843297) (lf 1108013062084804712) (lf 1843297) (lf 1843297)) (lf 3522875)) (node (node (lf 87421443301523) (lf 756691609286066204) (lf 87421443301523) (lf 87421443301523)) (node (lf 4094074909) (lf 747682760227078164) (lf 4094074909) (lf 4094074909)) (node (lf 15638257831) (lf 135250937036836) (lf 15638257831) (lf 15638257831)) (lf 3309933))) (node (node (node (lf 4630683653) (lf 10603749406) (lf 4630683653) (lf 4630683653)) (node (lf 125906229469349) (lf 1008900885806055468) (lf 125906229469349) (lf 125906229469349)) (node (lf 184724396580880) (lf 1130512369127571492) (lf 184724396580880) (lf 184724396580880)) (lf 974963)) (node (node (lf 15944059559947) (lf 14228676692) (lf 15944059559947) (lf 15944059559947)) (node (lf 1062952877763674252) (lf 123158187999296) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 53332287348761) (lf 1130534360702631992) (lf 53332287348761) (lf 53332287348761)) (lf 3457291)) (node (node (lf 1204243) (lf 756690509505986584) (lf 1204243) (lf 1204243)) (node (lf 7986421799) (lf 936833944040112140) (lf 7986421799) (lf 7986421799)) (node (lf 942183) (lf 135249057988616) (lf 942183) (lf 942183)) (lf 3211591)) (node (node (lf 48929945346069) (lf 6420241642551826022428) (lf 48929945346069) (lf 48929945346069)) (node (lf 1441187618913452080) (lf 1130537656821645332) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 15638257833) (lf 135252279214136) (lf 15638257833) (lf 15638257833)) (lf 3506557))) (node (node (node (lf 2617319431) (lf 1597608) (lf 2617319431) (lf 2617319431)) (node (lf 1035923583082487970) (lf 15033761888) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 64327135158293) (lf 882796796832153638) (lf 64327135158293) (lf 64327135158293)) (lf 17248985273)) (node (node (lf 95118293049477) (lf 7084234350616960499728) (lf 95118293049477) (lf 95118293049477)) (node (lf 131403384938639) (lf 1130484879457419272) (lf 131403384938639) (lf 131403384938639)) (node (lf 1558296054108602394) (lf 1130538759554515012) (lf 1558296054108602394) (lf 1558296054108602394)) (lf 3473695)) (node (node (lf 83418980840614172431630340) (lf 8264852997332330070040) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12953526453) (lf 698140415144149006) (lf 12953526453) (lf 12953526453)) (node (lf 7852597349) (lf 8707836057283482812428) (lf 7852597349) (lf 7852597349)) (lf 3539287)) (node (node (lf 119309428007049) (lf 7896017197248293535772) (lf 119309428007049) (lf 119309428007049)) (node (lf 1728707) (lf 1044920335768289302) (lf 1728707) (lf 1728707)) (node (lf 15906726061) (lf 135254426697816) (lf 15906726061) (lf 15906726061)) (lf 9663963152))) (node (node (node (lf 13355901063) (lf 963864884028997667) (lf 13355901063) (lf 13355901063)) (node (lf 1044928033423917192) (lf 7896071249239915102252) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 134704470204565) (lf 1107976778201088038) (lf 134704470204565) (lf 134704470204565)) (lf 7852630077)) (node (node (lf 96216999387271) (lf 7822131135164449013776) (lf 96216999387271) (lf 96216999387271)) (node (lf 12148170899) (lf 1130522262853320712) (lf 12148170899) (lf 12148170899)) (node (lf 1810525) (lf 1130533262801600592) (lf 1810525) (lf 1810525)) (lf 3359023)) (node (node (lf 117110136283269) (lf 7084333434206809341976) (lf 117110136283269) (lf 117110136283269)) (node (lf 1564851) (lf 1044920335231418382) (lf 1564851) (lf 1564851)) (node (lf 16443547845) (lf 134150351650836) (lf 16443547845) (lf 16443547845)) (lf 3162467)) (node (node (lf 10478164998020038606860) (lf 6420241643651337650206) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 614411) (lf 12349300792) (lf 614411) (lf 614411)) (node (lf 16040927441) (lf 140750776483888) (lf 16040927441) (lf 16040927441)) (lf 810731500307120152)))) (node (node (node (node (lf 1335435) (lf 13087506460) (lf 1335435) (lf 1335435)) (node (lf 1351843) (lf 8265006123018195828766) (lf 1351843) (lf 1351843)) (node (lf 5436432399) (lf 16510050422) (lf 5436432399) (lf 5436432399)) (lf 7852679221)) (node (node (lf 756688309476966532) (lf 1008905283517022260) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 33538393350181) (lf 8265105211006091182126) (lf 33538393350181) (lf 33538393350181)) (node (lf 118211661586583) (lf 135250333057072) (lf 118211661586583) (lf 118211661586583)) (lf 3293443)) (node (node (lf 44533509398537) (lf 7084360451406527102992) (lf 44533509398537) (lf 44533509398537)) (node (lf 103915996881045) (lf 738675560435449868) (lf 103915996881045) (lf 103915996881045)) (node (lf 193520556769360) (lf 1130537662727225452) (lf 193520556769360) (lf 193520556769360)) (lf 3440961)) (node (node (lf 118207768879239) (lf 86871887822876) (lf 118207768879239) (lf 118207768879239)) (node (lf 499741) (lf 882790749048438804) (lf 499741) (lf 499741)) (node (lf 16577781959) (lf 135251071254566) (lf 16577781959) (lf 16577781959)) (lf 3178869))) (node (node (node (lf 11074084997) (lf 1008893184392323102) (lf 11074084997) (lf 11074084997)) (node (lf 8412526040113757855906) (lf 963865989043896366) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 15101206673) (lf 1130531060825522212) (lf 15101206673) (lf 15101206673)) (lf 16577781975)) (node (node (lf 9887652990688889487364) (lf 15033172003) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 26941189349415) (lf 117661971955796) (lf 26941189349415) (lf 26941189349415)) (node (lf 123709622509781) (lf 1130512371275055172) (lf 123709622509781) (lf 123709622509781)) (lf 3162383)) (node (node (lf 12013723795) (lf 7084252369413516525592) (lf 12013723795) (lf 12013723795)) (node (lf 7986274327) (lf 1044920335097200652) (lf 7986274327) (lf 7986274327)) (node (lf 1892581) (lf 81373255860236) (lf 1892581) (lf 1892581)) (lf 3359055)) (node (node (lf 31337759285257) (lf 7822194192156302082076) (lf 31337759285257) (lf 31337759285257)) (node (lf 106115624304824) (lf 738675561106538518) (lf 106115624304824) (lf 106115624304824)) (node (lf 1908905) (lf 135253084520516) (lf 1908905) (lf 1908905)) (lf 3408255))) (node (node (node (lf 4764852231) (lf 117660831776854) (lf 4764852231) (lf 4764852231)) (node (lf 101716168335525) (lf 6641611587432091074604) (lf 101716168335525) (lf 101716168335525)) (node (lf 64327135043605) (lf 936839992360697894) (lf 64327135043605) (lf 64327135043605)) (lf 17248887001)) (node (node (lf 6346382602072256233604) (lf 6346382602065745772560) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1071952929991475342) (lf 1130493675550572552) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 2056413) (lf 1130522267014070342) (lf 2056413) (lf 2056413)) (lf 3195173)) (node (node (lf 99516339626131) (lf 11275534360) (lf 99516339626131) (lf 99516339626131)) (node (lf 106115288604825) (lf 738675560569667598) (lf 106115288604825) (lf 106115288604825)) (node (lf 7315693637) (lf 114358739402766) (lf 7315693637) (lf 7315693637)) (lf 3359067)) (node (node (lf 7969822186296669536392) (lf 8265006121918684200988) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 11953940565910645915652) (lf 1098963531296833558) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1941677) (lf 134156257230956) (lf 1941677) (lf 1941677)) (lf 963849490866397200))) (node (node (node (lf 9739988966106397196292) (lf 1008913530458210348) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1400875) (lf 7896161321232462676012) (lf 1400875) (lf 1400875)) (node (lf 9002984002601856041108) (lf 138001057775664) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 1711431637323710524)) (node (node (lf 6420178585566483398790) (lf 810740301567524880) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1482805) (lf 1130533257969762312) (lf 1482805) (lf 1482805)) (node (lf 761941) (lf 1130538760359821392) (lf 761941) (lf 761941)) (lf 3211569)) (node (node (lf 7822230218758660702340) (lf 7084360455804573614104) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1466539) (lf 1071941932995690510) (lf 1466539) (lf 1466539)) (node (lf 1892455) (lf 108861718052886) (lf 1892455) (lf 1892455)) (lf 3309923)) (node (node (lf 990895282651873420) (lf 7822194193255813709854) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 15906463941) (lf 16845930564) (lf 15906463941) (lf 15906463941)) (node (lf 17248919761) (lf 140753058463792) (lf 17248919761) (lf 17248919761)) (lf 10939990040))))) (node (node (node (node (node (lf 90119) (lf 963853888912908312) (lf 90119) (lf 90119)) (node (lf 105014031999119) (lf 95668115193886) (lf 105014031999119) (lf 105014031999119)) (node (lf 15906513037) (lf 13959913552) (lf 15906513037) (lf 15906513037)) (lf 140753462165712)) (node (node (lf 1188963496839159812) (lf 963865983540813870) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 11745468587) (lf 7896017207143898185774) (lf 11745468587) (lf 11745468587)) (node (lf 65426915254343) (lf 114359611818032) (lf 65426915254343) (lf 65426915254343)) (lf 25636552814)) (node (node (lf 783713206178758790) (lf 6420241635954756255760) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 64325255864357) (lf 1107970729612066824) (lf 64325255864357) (lf 64325255864357)) (node (lf 15101304989) (lf 1130537661385048152) (lf 15101304989) (lf 15101304989)) (lf 3359031)) (node (node (lf 47830836387863) (lf 7896071238244798824472) (lf 47830836387863) (lf 47830836387863)) (node (lf 9224227824150015983770) (lf 140754333843470) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 7986864231) (lf 140747555078166) (lf 7986864231) (lf 7986864231)) (lf 3260777))) (node (node (node (lf 1409359877) (lf 963877533110681628) (lf 1409359877) (lf 1409359877)) (node (lf 10773132750418740527108) (lf 8265096195010743402526) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 7449698319) (lf 747687708499165220) (lf 7449698319) (lf 7449698319)) (lf 16443662517)) (node (node (lf 80396297311661228071944203) (lf 954870336271843392) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 90671650296583557193433100) (lf 116560312827956) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 9076798002144061571222) (lf 1130511270958104632) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3482023)) (node (node (lf 114908697043081) (lf 7822284257551779889168) (lf 114908697043081) (lf 114908697043081)) (node (lf 9002857885867424759956) (lf 137998104920076) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1013431976714764496) (lf 76974940848136) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3178821)) (node (node (lf 963857191877664914) (lf 783718704608559132) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 12685058205) (lf 1130517865612050452) (lf 12685058205) (lf 12685058205)) (node (lf 197919140266084) (lf 15838576688) (lf 197919140266084) (lf 197919140266084)) (lf 3449251))) (node (node (node (lf 11074183301) (lf 95668787241006) (lf 11074183301) (lf 11074183301)) (node (lf 3154436103) (lf 1008905283852566580) (lf 3154436103) (lf 3154436103)) (node (lf 16309199059) (lf 1130537657895387172) (lf 16309199059) (lf 16309199059)) (lf 17249001705)) (node (node (lf 11610988683) (lf 1008923970718318627) (lf 11610988683) (lf 11610988683)) (node (lf 61026049810471) (lf 137999715434523) (lf 61026049810471) (lf 61026049810471)) (node (lf 15101272277) (lf 1062957274601717828) (lf 15101272277) (lf 15101272277)) (lf 3391773)) (node (node (lf 29139004465171) (lf 6346391613663047041048) (lf 29139004465171) (lf 29139004465171)) (node (lf 1515577) (lf 1130534357749841932) (lf 1515577) (lf 1515577)) (node (lf 1892547) (lf 129751768203276) (lf 1892547) (lf 1892547)) (lf 3375445)) (node (node (lf 101715094462613) (lf 95667980976156) (lf 101715094462613) (lf 101715094462613)) (node (lf 565315) (lf 882790749182656534) (lf 565315) (lf 565315)) (node (lf 16040943819) (lf 118761215164496) (lf 16040943819) (lf 16040943819)) (lf 684626312694005776))) (node (node (node (lf 10134560903) (lf 783720897659125804) (lf 10134560903) (lf 10134560903)) (node (lf 128104447402121) (lf 7084360466799689891884) (lf 128104447402121) (lf 128104447402121)) (node (lf 134704470319301) (lf 1130531060959739942) (lf 134704470319301) (lf 134704470319301)) (lf 1153056760913395896)) (node (node (lf 2080497675) (lf 7822122127965194256400) (lf 2080497675) (lf 2080497675)) (node (lf 35737416622097) (lf 1130504670667014152) (lf 35737416622097) (lf 35737416622097)) (node (lf 1826971) (lf 1071965573368102982) (lf 1826971) (lf 1826971)) (lf 3162407)) (node (node (lf 117108525703317) (lf 6641602569237720039448) (lf 117108525703317) (lf 117108525703317)) (node (lf 417835) (lf 882790748645785614) (lf 417835) (lf 417835)) (node (lf 15906709733) (lf 90169885884436) (lf 15906709733) (lf 15906709733)) (lf 3539291)) (node (node (lf 221195) (lf 8265096193911231774748) (lf 221195) (lf 221195)) (node (lf 12027736550504384708614) (lf 11007123492) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16040943791) (lf 17181868148) (lf 16040943791) (lf 16040943791)) (lf 107213659242520)))) (node (node (node (node (lf 1204357) (lf 878288799225069596) (lf 1204357) (lf 1204357)) (node (lf 999903581552459926) (lf 7084360459103108497438) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 990906280788394124) (lf 15570526312) (lf 990906280788394124) (lf 990906280788394124)) (lf 7986896979)) (node (node (lf 84122371432581) (lf 12080930868) (lf 84122371432581) (lf 84122371432581)) (node (lf 15772016811) (lf 7896071250339426730030) (lf 15772016811) (lf 15772016811)) (node (lf 65426780905495) (lf 138004279394352) (lf 65426780905495) (lf 65426780905495)) (lf 17248821441)) (node (node (lf 44531361898509) (lf 7822194185559232315408) (lf 44531361898509) (lf 44531361898509)) (node (lf 93091568025198314593337364) (lf 1130481581190922252) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 15101321431) (lf 1071984265065775208) (lf 15101321431) (lf 15101321431)) (lf 3391803)) (node (node (lf 5838659603) (lf 123155503644696) (lf 5838659603) (lf 5838659603)) (node (lf 4362575901) (lf 16845537300) (lf 4362575901) (lf 4362575901)) (node (lf 6912794663) (lf 114360215797796) (lf 6912794663) (lf 6912794663)) (lf 3178861))) (node (node (node (lf 2483134469) (lf 810737553727979550) (lf 2483134469) (lf 2483134469)) (node (lf 99517413531813) (lf 864785697729937452) (lf 99517413531813) (lf 99517413531813)) (node (lf 1504262754050588686) (lf 1130504672546062372) (lf 1504262754050588686) (lf 1504262754050588686)) (lf 1103514964915290292)) (node (node (lf 13624270987) (lf 1008913531800387648) (lf 13624270987) (lf 13624270987)) (node (lf 846771849111306380) (lf 8265105214304626065460) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1777753) (lf 1130522266074546232) (lf 1777753) (lf 1777753)) (lf 3211529)) (node (node (lf 114358941237388) (lf 123154966773776) (lf 114358941237388) (lf 114358941237388)) (node (lf 3825623063) (lf 1130511268005314572) (lf 3825623063) (lf 3825623063)) (node (lf 1153045214430691536) (lf 101164197019656) (lf 1153045214430691536) (lf 1153045214430691536)) (lf 3293509)) (node (node (lf 1253401) (lf 954855490448949276) (lf 1253401) (lf 1253401)) (node (lf 12819226783) (lf 1130533258775068692) (lf 12819226783) (lf 12819226783)) (node (lf 24160051302) (lf 118759604551736) (lf 24160051302) (lf 24160051302)) (lf 3391869))) (node (node (node (lf 1105927) (lf 1376291) (lf 1105927) (lf 1105927)) (node (lf 127005338443943) (lf 1008911880922333248) (lf 127005338443943) (lf 127005338443943)) (node (lf 16309182611) (lf 91269867372582) (lf 16309182611) (lf 16309182611)) (lf 16577667257)) (node (node (lf 95118293082253) (lf 6346364587667236257808) (lf 95118293082253) (lf 95118293082253)) (node (lf 11142328842871013457958) (lf 698136016694919176) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 1008925627905638552) (lf 1098986071620747332) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 3359007)) (node (node (lf 46732801155093) (lf 86871619387416) (lf 46732801155093) (lf 46732801155093)) (node (lf 35737953542169) (lf 1130538755796418572) (lf 35737953542169) (lf 35737953542169)) (node (lf 8929278100447367282850) (lf 936825693676109836) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3408215)) (node (node (lf 119309428007063) (lf 7084360458003596869660) (lf 119309428007063) (lf 119309428007063)) (node (lf 1614019) (lf 936833944711200790) (lf 1614019) (lf 1614019)) (node (lf 7315742765) (lf 127557845188696) (lf 7315742765) (lf 7315742765)) (lf 774708755769425936))) (node (node (node (lf 11208351879) (lf 11544059948) (lf 11208351879) (lf 11208351879)) (node (lf 128105521160329) (lf 8264952087519248678956) (lf 128105521160329) (lf 128105521160329)) (node (lf 134704738771093) (lf 1130534359494672422) (lf 134704738771093) (lf 134704738771093)) (lf 2056435)) (node (node (lf 87420906365067) (lf 6641539514444890226704) (lf 87420906365067) (lf 87420906365067)) (node (lf 1466419) (lf 1130512367248523272) (lf 1466419) (lf 1466419)) (node (lf 2056395) (lf 140754334302278) (lf 2056395) (lf 2056395)) (lf 3326247)) (node (node (lf 99516339626117) (lf 7895981166252251250712) (lf 99516339626117) (lf 99516339626117)) (node (lf 1548459) (lf 936833944174329870) (lf 1548459) (lf 1548459)) (node (lf 16443613413) (lf 114359142055956) (lf 16443613413) (lf 16443613413)) (lf 3490145)) (node (node (lf 1269899) (lf 11275583518) (lf 1269899) (lf 1269899)) (node (lf 1035945575395639430) (lf 393243) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 17248936173) (lf 140748494602276) (lf 17248936173) (lf 17248936173)) (lf 783715955561054232)))) (node (node (node (node (lf 1335431) (lf 878307490923020316) (lf 1335431) (lf 1335431)) (node (lf 319523) (lf 105563719991326) (lf 319523) (lf 319523)) (node (lf 1062970472298741900) (lf 16846274670) (lf 1062970472298741900) (lf 1062970472298741900)) (lf 16309182643)) (node (node (lf 6198790635083801870468) (lf 954862082686738484) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 59926672416811) (lf 123156980039726) (lf 59926672416811) (lf 59926672416811)) (node (lf 12618104419007622332438) (lf 138004682096688) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3219847)) (node (node (lf 26939175837705) (lf 95667175669776) (lf 26939175837705) (lf 26939175837705)) (node (lf 101716973625493) (lf 1130485979237498892) (lf 101716973625493) (lf 101716973625493)) (node (lf 1585320401323098192) (lf 1130538761970434152) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3350935)) (node (node (lf 118207768879251) (lf 6346391615862070296604) (lf 118207768879251) (lf 118207768879251)) (node (lf 499765) (lf 1130494775867523092) (lf 499765) (lf 499765)) (node (lf 16577847527) (lf 17181212708) (lf 16577847527) (lf 16577847527)) (lf 3342701))) (node (node (node (lf 4630814725) (lf 13087522846) (lf 4630814725) (lf 4630814725)) (node (lf 99517413499013) (lf 810743601713020974) (lf 99517413499013) (lf 99517413499013)) (node (lf 1843409) (lf 972867689868099620) (lf 1843409) (lf 1843409)) (lf 974951)) (node (node (lf 24740957888523) (lf 14362632278) (lf 24740957888523) (lf 24740957888523)) (node (lf 8707709974640019669132) (lf 7896161332227578953792) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 53332287332377) (lf 1130537659237564472) (lf 53332287332377) (lf 53332287332377)) (lf 3178765)) (node (node (lf 1543675923) (lf 6346382606463792283672) (lf 1543675923) (lf 1543675923)) (node (lf 7986421783) (lf 1130517865075179532) (lf 7986421783) (lf 7986421783)) (node (lf 843843) (lf 17180983304) (lf 843843) (lf 843843)) (lf 3260743)) (node (node (lf 31337759301641) (lf 6641602571436743295004) (lf 31337759301641) (lf 31337759301641)) (node (lf 175926223011896) (lf 1130538756333289492) (lf 175926223011896) (lf 175926223011896)) (node (lf 15638257833) (lf 17181376568) (lf 15638257833) (lf 15638257833)) (lf 3539325))) (node (node (node (lf 4764803079) (lf 116559508168788) (lf 4764803079) (lf 4764803079)) (node (lf 8486285992611741450374) (lf 963886879764824148) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 64327403610181) (lf 1130511269750145062) (lf 64327403610181) (lf 64327403610181)) (lf 16443580633)) (node (node (lf 10537246853) (lf 83572547584016) (lf 10537246853) (lf 10537246853)) (node (lf 131404458745999) (lf 10402988040) (lf 131404458745999) (lf 131404458745999)) (node (lf 1827037) (lf 140754334285892) (lf 1827037) (lf 1827037)) (lf 3490079)) (node (node (lf 86321931657363) (lf 774711505085366296) (lf 86321931657363) (lf 86321931657363)) (node (lf 101716973658265) (lf 1130485979371716622) (lf 101716973658265) (lf 101716973658265)) (node (lf 7047258181) (lf 82472901722126) (lf 7047258181) (lf 7047258181)) (lf 3178841)) (node (node (lf 828746454143238280) (lf 105563585773596) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1613893) (lf 1130531059885998102) (lf 1613893) (lf 1613893)) (node (lf 15906726061) (lf 17181638744) (lf 15906726061) (lf 15906726061)) (lf 10939924496))) (node (node (node (lf 13356032135) (lf 1008900880973791267) (lf 13356032135) (lf 13356032135)) (node (lf 8560118005452542083208) (lf 8265006130714777223212) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 9003002018649834406084) (lf 1130538757541249062) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 208914994790460)) (node (node (lf 96217938927759) (lf 8264852992934283558928) (lf 96217938927759) (lf 96217938927759)) (node (lf 16308936883) (lf 1044920334828765192) (lf 16308936883) (lf 16308936883)) (node (lf 6510321749) (lf 1071971070926241872) (lf 6510321749) (lf 6510321749)) (lf 3457327)) (node (node (lf 6641530511650192507012) (lf 95667712540696) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1564843) (lf 1130531059349127182) (lf 1564843) (lf 1564843)) (node (lf 16443547813) (lf 135249863294996) (lf 16443547813) (lf 16443547813)) (lf 3195235)) (node (node (lf 846763051944411276) (lf 6641602572536254922782) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1925323) (lf 16845832248) (lf 1925323) (lf 1925323)) (node (lf 17248936145) (lf 1062963868517138480) (lf 17248936145) (lf 17248936145)) (lf 878300893584719896)))) (node (node (node (node (lf 1335443) (lf 954852741669879836) (lf 1335443) (lf 1335443)) (node (lf 1368227) (lf 116558836432926) (lf 1368227) (lf 1368227)) (node (lf 7449747527) (lf 16846340214) (lf 7449747527) (lf 7449747527)) (lf 7852564533)) (node (node (lf 756688309946753158) (lf 12886237248) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 26941055082509) (lf 105565196386356) (lf 26941055082509) (lf 26941055082509)) (node (lf 122609976533143) (lf 138005219033136) (lf 122609976533143) (lf 122609976533143)) (lf 3326211)) (node (node (lf 10035389090457605750792) (lf 98965710602256) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 134702859460773) (lf 1130493675819008012) (lf 134702859460773) (lf 134702859460773)) (node (lf 123710025179345) (lf 1130537662861443182) (lf 123710025179345) (lf 123710025179345)) (lf 3473729)) (node (node (lf 118208171532435) (lf 7822131141761518780444) (lf 118208171532435) (lf 118208171532435)) (node (lf 12953559221) (lf 1130511268542185492) (lf 12953559221) (lf 12953559221)) (node (lf 16577781927) (lf 17181229094) (lf 16577781927) (lf 16577781927)) (lf 3195253))) (node (node (node (lf 13221568645) (lf 1008895937332641822) (lf 13221568645) (lf 13221568645)) (node (lf 8412490009117514285188) (lf 1008901985317683246) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1728595) (lf 1062939682415673380) (lf 1728595) (lf 1728595)) (lf 135805928259798)) (node (node (lf 86321394720907) (lf 15033172035) (lf 86321394720907) (lf 86321394720907)) (node (lf 61026184060971) (lf 123159530176596) (lf 61026184060971) (lf 61026184060971)) (node (lf 14564384981) (lf 936856485035114564) (lf 14564384981) (lf 14564384981)) (lf 3457297)) (node (node (lf 14161207443) (lf 85772107743256) (lf 14161207443) (lf 14161207443)) (node (lf 1396146674166186006) (lf 1130531059214909452) (lf 1396146674166186006) (lf 1396146674166186006)) (node (lf 1925349) (lf 90169349013516) (lf 1925349) (lf 1925349)) (lf 3408207)) (node (node (lf 48929945329673) (lf 7895981168451274506268) (lf 48929945329673) (lf 48929945329673)) (node (lf 1153027620231151800) (lf 1130493676490096662) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7449976939) (lf 17181474884) (lf 7449976939) (lf 7449976939)) (lf 3441023))) (node (node (node (lf 2617434119) (lf 123156577386531) (lf 2617434119) (lf 2617434119)) (node (lf 92919941079177) (lf 95669054717996) (lf 92919941079177) (lf 92919941079177)) (node (lf 102762974726248130400632900) (lf 1130517866820010022) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 17248886969)) (node (node (lf 1171471) (lf 6420169578360718196752) (lf 1171471) (lf 1171471)) (node (lf 1071961176664260750) (lf 747682759421771784) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1810587) (lf 1044943975603830854) (lf 1810587) (lf 1810587)) (lf 3227941)) (node (node (lf 117108525670547) (lf 954855490180513816) (lf 117108525670547) (lf 117108525670547)) (node (lf 12953526441) (lf 1130493675953225742) (lf 12953526441) (lf 12953526441)) (node (lf 7315693605) (lf 118756785979406) (lf 7315693605) (lf 7315693605)) (lf 3391835)) (node (node (lf 972878684850667656) (lf 116558702215196) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 15369674949) (lf 1130537656955863062) (lf 15369674949) (lf 15369674949)) (node (lf 1957999) (lf 135255768875116) (lf 1957999) (lf 1957999)) (lf 734172511369134104))) (node (node (node (lf 9739988966106397196292) (lf 810743593928343587) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 3154485291) (lf 8265096202707324796972) (lf 3154485291) (lf 3154485291)) (node (lf 9003002017000365523092) (lf 107762541953072) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 25636552814)) (node (node (lf 711647915559436422) (lf 864783497096069136) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 31339638579221) (lf 1071941932593037320) (lf 31339638579221) (lf 31339638579221)) (node (lf 6241820701) (lf 1130531064315183192) (lf 6241820701) (lf 6241820701)) (lf 3244337)) (node (node (lf 7822230220957683957892) (lf 98966247473176) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 2056371) (lf 1130534357884059662) (lf 2056371) (lf 2056371)) (node (lf 7449944167) (lf 135249997512726) (lf 7449944167) (lf 7449944167)) (lf 3342691)) (node (node (lf 8117414155484147122316) (lf 7895981169550786134046) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 13624713357) (lf 13288128539) (lf 13624713357) (lf 13624713357)) (node (lf 17248886993) (lf 1108016358136594480) (lf 17248886993) (lf 17248886993)) (lf 10201096216))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1008895936929988632) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 122606218043535) (lf 7822203200455068467230) (lf 122606218043535) (lf 122606218043535)) (node (lf 15906611397) (lf 16846028880) (lf 15906611397) (lf 15906611397)) (lf 140753327947984)) (node (node (lf 84122371432583) (lf 1008901984982138926) (lf 84122371432583) (lf 84122371432583)) (node (lf 11611234443) (lf 8264952088618760306734) (lf 11611234443) (lf 11611234443)) (node (lf 48934106488855) (lf 138002668585008) (lf 48934106488855) (lf 48934106488855)) (lf 2105569)) (node (node (lf 1187857) (lf 6641602564839673528336) (lf 1187857) (lf 1187857)) (node (lf 64325255864341) (lf 1130538755527983112) (lf 64325255864341) (lf 64325255864341)) (node (lf 1810645) (lf 1130538760896692312) (lf 1810645) (lf 1810645)) (lf 3424567)) (node (node (lf 5838675991) (lf 8265006119719660945432) (lf 5838675991) (lf 5838675991)) (node (lf 1548349) (lf 698140415546802196) (lf 1548349) (lf 1548349)) (node (lf 7449927751) (lf 11006246948) (lf 7449927751) (lf 7449927751)) (lf 3309929))) (node (node (node (lf 2483101701) (lf 92369916772382) (lf 2483101701) (lf 2483101701)) (node (lf 10773348927599370608674) (lf 8265105202209998159902) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 7449665551) (lf 1130494776941264932) (lf 7449665551) (lf 7449665551)) (lf 16443547861)) (node (node (lf 9597722763) (lf 963875879145463872) (lf 9597722763) (lf 9597722763)) (node (lf 95119232770189) (lf 117659824472116) (lf 95119232770189) (lf 95119232770189)) (node (lf 9076770979996205891734) (lf 1130512370469748792) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3514795)) (node (node (lf 79724123619464) (lf 8265006115321614434320) (lf 79724123619464) (lf 79724123619464)) (node (lf 9002839869819446395028) (lf 828747552983023628) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1153045214564942040) (lf 78074452492296) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3195205)) (node (node (lf 963853893275631750) (lf 810740302372831260) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 12684992669) (lf 1130522263658627092) (lf 12684992669) (lf 12684992669)) (node (lf 197919140266084) (lf 16509747248) (lf 197919140266084) (lf 197919140266084)) (lf 3187075))) (node (node (node (lf 13221666949) (lf 95668786454574) (lf 13221666949) (lf 13221666949)) (node (lf 6912598055) (lf 12886278208) (lf 6912598055) (lf 6912598055)) (node (lf 14295916691) (lf 1130538757407031332) (lf 14295916691) (lf 14295916691)) (lf 17249001689)) (node (node (lf 86321394720901) (lf 5756068777307456864272) (lf 86321394720901) (lf 86321394720901)) (node (lf 61026049810447) (lf 138001863180315) (lf 61026049810447) (lf 61026049810447)) (node (lf 123709622493337) (lf 1130533261996294212) (lf 123709622493337) (lf 123709622493337)) (lf 3440925)) (node (node (lf 15944596496389) (lf 6420178589958019465240) (lf 15944596496389) (lf 15944596496389)) (node (lf 4362543157) (lf 1098963530625744908) (lf 4362543157) (lf 4362543157)) (node (lf 1892515) (lf 135249326424076) (lf 1892515) (lf 1892515)) (lf 3391829)) (node (node (lf 119307280507029) (lf 7822203199355556839452) (lf 119307280507029) (lf 119307280507029)) (node (lf 581699) (lf 1130511268676403222) (lf 581699) (lf 581699)) (node (lf 16040943787) (lf 134154378182736) (lf 16040943787) (lf 16040943787)) (lf 878285499884830736))) (node (node (node (lf 11208302727) (lf 878297596391964716) (lf 11208302727) (lf 11208302727)) (node (lf 101716168319113) (lf 98967589650476) (lf 101716168319113) (lf 101716168319113)) (node (lf 117112149942421) (lf 1062940781927301158) (lf 117112149942421) (lf 117112149942421)) (lf 1108019664322756792)) (node (node (lf 2080497671) (lf 756691608480759824) (lf 2080497671) (lf 2080497671)) (node (lf 35737416605713) (lf 882790748243132424) (lf 35737416605713) (lf 35737416605713)) (node (lf 1728715) (lf 1130534361642156102) (lf 1728715) (lf 1728715)) (lf 3211559)) (node (node (lf 99516071190661) (lf 7084324427007554584600) (lf 99516071190661) (lf 99516071190661)) (node (lf 1414163271698956314) (lf 1130511268139532302) (lf 1414163271698956314) (lf 1414163271698956314)) (node (lf 16443580645) (lf 9932505108) (lf 16443580645) (lf 16443580645)) (lf 3318163)) (node (node (lf 1286299) (lf 8265105201110486532124) (lf 1286299) (lf 1286299)) (node (lf 126458200121538) (lf 16845668388) (lf 126458200121538) (lf 126458200121538)) (node (lf 16040911023) (lf 17181884534) (lf 16040911023) (lf 16040911023)) (lf 774708756306296856)))) (node (node (node (node (lf 1335429) (lf 92369916755996) (lf 1335429) (lf 1335429)) (node (lf 999903581552459918) (lf 98966650126366) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1062963874826322060) (lf 16846225512) (lf 1062963874826322060) (lf 1062963874826322060)) (lf 16577896691)) (node (node (lf 92918464454789) (lf 12080144436) (lf 92918464454789) (lf 92918464454789)) (node (lf 1417261) (lf 8265006131814288850990) (lf 1417261) (lf 1417261)) (node (lf 12618104419557713788998) (lf 129752774836272) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 3162371)) (node (node (lf 26939175854089) (lf 8264916043329066860560) (lf 26939175854089) (lf 26939175854089)) (node (lf 99517816152213) (lf 698139315498287116) (lf 99517816152213) (lf 99517816152213)) (node (lf 15101321375) (lf 1130534363923857512) (lf 15101321375) (lf 15101321375)) (lf 3473723)) (node (node (lf 47830836371463) (lf 7896161310237346398232) (lf 47830836371463) (lf 47830836371463)) (node (lf 532541) (lf 738675560972320788) (lf 532541) (lf 532541)) (node (lf 16040927463) (lf 118758262374436) (lf 16040927463) (lf 16040927463)) (lf 3195245))) (node (node (node (lf 4630618117) (lf 864777994370547742) (lf 4630618117) (lf 4630618117)) (node (lf 95119098552453) (lf 11544100908) (lf 95119098552453) (lf 95119098552453)) (node (lf 1712209) (lf 882795697320525860) (lf 1712209) (lf 1712209)) (lf 2023543)) (node (node (lf 7453250302387237781643) (lf 14228414548) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1062952877763674276) (lf 116561118134336) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 53332287348821) (lf 1130531062167699512) (lf 53332287348821) (lf 53332287348821)) (lf 3293449)) (node (node (lf 114358941237384) (lf 8265096187314162008080) (lf 114358941237384) (lf 114358941237384)) (node (lf 7986421811) (lf 891797947766325260) (lf 7986421811) (lf 7986421811)) (node (lf 843877) (lf 114358336749576) (lf 843877) (lf 843877)) (lf 3342661)) (node (node (lf 13745439023113) (lf 963862689703706652) (lf 13745439023113) (lf 13745439023113)) (node (lf 1581121) (lf 1071941933398343700) (lf 1581121) (lf 1581121)) (node (lf 24160051300) (lf 127555697705016) (lf 24160051300) (lf 24160051300)) (lf 3416479))) (node (node (node (lf 1006706695) (lf 1376419) (lf 1006706695) (lf 1006706695)) (node (lf 127004935774343) (lf 14228455508) (lf 127004935774343) (lf 127004935774343)) (node (lf 1744981) (lf 137999849750566) (lf 1744981) (lf 1744981)) (lf 17248985321)) (node (node (lf 10537279629) (lf 6420151563962208682000) (lf 10537279629) (lf 10537279629)) (node (lf 11142328842871013457934) (lf 1130481580922486792) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 761931) (lf 1130537660042870852) (lf 761931) (lf 761931)) (lf 3408159)) (node (node (lf 29139004465157) (lf 7822131139562495524888) (lf 29139004465157) (lf 29139004465157)) (node (lf 106115288703145) (lf 698139315632504846) (lf 106115288703145) (lf 106115288703145)) (node (lf 1876069) (lf 972854491231944716) (lf 1876069) (lf 1876069)) (lf 3424599)) (node (node (lf 101715094446217) (lf 98966515908636) (lf 101715094446217) (lf 101715094446217)) (node (lf 1630403) (lf 1130517865746268182) (lf 1630403) (lf 1630403)) (node (lf 1639370194860933164) (lf 129756868477016) (lf 1639370194860933164) (lf 1639370194860933164)) (lf 810727102260609040))) (node (node (node (lf 13355835527) (lf 11543273516) (lf 13355835527) (lf 13355835527)) (node (lf 828755251310133384) (lf 105564659515436) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 134705007206597) (lf 1098969578946330662) (lf 134705007206597) (lf 134705007206597)) (lf 2056427)) (node (node (lf 96216999387275) (lf 7084261372214724771856) (lf 96216999387275) (lf 96216999387275)) (node (lf 434227) (lf 936833943771676680) (lf 434227) (lf 434227)) (node (lf 1663131) (lf 1044949473161969744) (lf 1663131) (lf 1663131)) (lf 3326251)) (node (node (lf 117108525670533) (lf 8264916047727113371672) (lf 117108525670533) (lf 117108525670533)) (node (lf 1548443) (lf 972862741193359374) (lf 1548443) (lf 1548443)) (node (lf 15906676933) (lf 118757188632596) (lf 15906676933) (lf 15906676933)) (lf 3514795)) (node (node (lf 1286173) (lf 963862689837924382) (lf 1286173) (lf 1286173)) (node (lf 1035945575395639430) (lf 1269808) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040960209) (lf 8707836070477622345764) (lf 16040960209) (lf 16040960209)) (lf 783709902542848024)))) (node (node (node (node (lf 1597575) (lf 10940022812) (lf 1597575) (lf 1597575)) (node (lf 352291) (lf 7822284265248361283614) (lf 352291) (lf 352291)) (node (lf 5436432455) (lf 16846323828) (lf 5436432455) (lf 5436432455)) (lf 9224480056519836713138)) (node (node (lf 684626317392527492) (lf 963869282075574307) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 59926403964965) (lf 7896161322331974303790) (lf 59926403964965) (lf 59926403964965)) (node (lf 135804250415303) (lf 134150821412912) (lf 135804250415303) (lf 135804250415303)) (lf 3260675)) (node (node (lf 44531361882121) (lf 7822203192758487072784) (lf 44531361882121) (lf 44531361882121)) (node (lf 134702591025317) (lf 10403020812) (lf 134702591025317) (lf 134702591025317)) (node (lf 193520556802136) (lf 140754334580840) (lf 193520556802136) (lf 193520556802136)) (lf 3375425)) (node (node (lf 87421443301511) (lf 6420178592157042720796) (lf 87421443301511) (lf 87421443301511)) (node (lf 4094009373) (lf 137998641790996) (lf 4094009373) (lf 4094009373)) (node (lf 16040911047) (lf 11140464678) (lf 16040911047) (lf 16040911047)) (lf 3285391))) (node (node (node (lf 9463472261) (lf 954849988058832926) (lf 9463472261) (lf 9463472261)) (node (lf 125906229502117) (lf 864786797241565230) (lf 125906229502117) (lf 125906229502117)) (node (lf 15101206673) (lf 1130522264732368932) (lf 15101206673) (lf 15101206673)) (lf 974935)) (node (node (lf 24740957921293) (lf 14362001475) (lf 24740957921293) (lf 24740957921293)) (node (lf 1062952877763625100) (lf 8265096213702441074752) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1549291054346977364) (lf 1130538758749208632) (lf 1549291054346977364) (lf 1549291054346977364)) (lf 3195149)) (node (node (lf 3422724115) (lf 6420169582758764707864) (lf 3422724115) (lf 3422724115)) (node (lf 3422871575) (lf 972862741059141644) (lf 3422871575) (lf 3422871575)) (node (lf 942187) (lf 140746615554056) (lf 942187) (lf 942187)) (lf 3293511)) (node (node (lf 48929945346057) (lf 7084324429206577840156) (lf 48929945346057) (lf 48929945346057)) (node (lf 175926223011888) (lf 10066550806) (lf 175926223011888) (lf 175926223011888)) (node (lf 1908965) (lf 108864805060676) (lf 1908965) (lf 1908965)) (lf 3359103))) (node (node (node (lf 1543626759) (lf 117659019165731) (lf 1543626759) (lf 1543626759)) (node (lf 1035920284480454790) (lf 1008922876038611028) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 48933972254741) (lf 891803996086911014) (lf 48933972254741) (lf 48933972254741)) (lf 16443580601)) (node (node (lf 11610988677) (lf 7822104113566684741648) (lf 11610988677) (lf 11610988677)) (node (lf 855780147877691534) (lf 16845438984) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1810643) (lf 936857584546742342) (lf 1810643) (lf 1810643)) (lf 3522847)) (node (node (lf 99516071190675) (lf 783718704340123672) (lf 99516071190675) (lf 99516071190675)) (node (lf 12416622761) (lf 10403037198) (lf 12416622761) (lf 12416622761)) (node (lf 7047258149) (lf 90169483231246) (lf 7047258149) (lf 7047258149)) (lf 3211609)) (node (node (lf 972861642219094152) (lf 7822284264148849655836) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1459221260487139394) (lf 1130533258909286422) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 1941733) (lf 135255500439656) (lf 1941733) (lf 1941733)) (lf 9664225296))) (node (node (node (lf 7305658333200028598407) (lf 1008900885470511148) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1044936279962468488) (lf 116559775957036) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 8117540287063797563540) (lf 140748628738075) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 208914994659388)) (node (node (lf 96217938911371) (lf 774711504548495376) (lf 96217938911371) (lf 96217938911371)) (node (lf 16308920467) (lf 1130531058946473992) (lf 16308920467) (lf 16308920467)) (node (lf 794717) (lf 1130534362313244752) (lf 794717) (lf 794717)) (lf 3506479)) (node (node (lf 7822122132367603810436) (lf 7895990173451506008088) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1564827) (lf 1062934733740933134) (lf 1564827) (lf 1564827)) (node (lf 15369543845) (lf 17181081620) (lf 15369543845) (lf 15369543845)) (lf 3228003)) (node (node (lf 990878240020267148) (lf 7084324430306089467934) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1663115) (lf 13153894427) (lf 1663115) (lf 1663115)) (node (lf 17248919785) (lf 1062968266563715120) (lf 17248919785) (lf 17248919785)) (lf 864774695835664408)))) (node (node (node (node (lf 7158066364012550996100) (lf 954848888547205148) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1400995) (lf 117658348077086) (lf 1400995) (lf 1400995)) (node (lf 5436399631) (lf 2097179) (lf 5436399631) (lf 5436399631)) (lf 7852433461)) (node (node (lf 756688309946753156) (lf 12885450816) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 59926672416805) (lf 7822284277342989189172) (lf 59926672416805) (lf 59926672416805)) (node (lf 135804116066455) (lf 17180262427) (lf 135804116066455) (lf 135804116066455)) (lf 3350935)) (node (node (lf 79724190736521) (lf 7822230214356251344912) (lf 79724190736521) (lf 79724190736521)) (node (lf 134702322458773) (lf 747682759690207244) (lf 134702322458773) (lf 134702322458773)) (node (lf 123709890961617) (lf 1108016360619688046) (lf 123709890961617) (lf 123709890961617)) (lf 3506497)) (node (node (lf 118208171532423) (lf 7895918118056491204636) (lf 118208171532423) (lf 118208171532423)) (node (lf 12953559213) (lf 891797948303196180) (lf 12953559213) (lf 12953559213)) (node (lf 15503777959) (lf 12348489776) (lf 15503777959) (lf 15503777959)) (lf 3228021))) (node (node (node (lf 10000375941) (lf 1008893184392585246) (lf 10000375941) (lf 10000375941)) (node (lf 8412526037914533249156) (lf 864790095776448564) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 5839167571) (lf 1130533259848810532) (lf 5839167571) (lf 5839167571)) (lf 17249001717)) (node (node (lf 9731940491) (lf 15033983072) (lf 9731940491) (lf 9731940491)) (node (lf 26941189316623) (lf 123159664394326) (lf 26941189316623) (lf 26941189316623)) (node (lf 119311441764505) (lf 1130522266879852612) (lf 119311441764505) (lf 119311441764505)) (lf 3195157)) (node (node (lf 7748434236364146507923) (lf 7895909108658213191704) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1396180759429398566) (lf 1062934733606715404) (lf 1396180759429398566) (lf 1396180759429398566)) (node (lf 1990885) (lf 9395634188) (lf 1990885) (lf 1990885)) (lf 3457359)) (node (node (lf 48932092846101) (lf 8264916049926136627228) (lf 48932092846101) (lf 48932092846101)) (node (lf 140750441922748) (lf 747682760361295894) (lf 140750441922748) (lf 140750441922748)) (node (lf 7315742763) (lf 118760544075846) (lf 7315742763) (lf 7315742763)) (lf 3473791))) (node (node (node (lf 4764917767) (lf 123156577935456) (lf 4764917767) (lf 4764917767)) (node (lf 128104447402149) (lf 7822203208151649861676) (lf 128104447402149) (lf 128104447402149)) (node (lf 102762089264516544363790356) (lf 972868789379727398) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 17248755897)) (node (node (lf 25840603766799) (lf 6641530507245635469328) (lf 25840603766799) (lf 25840603766799)) (node (lf 1071961176664227982) (lf 1130494775062216712) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1827027) (lf 1130531063107223622) (lf 1827027) (lf 1827027)) (lf 3260709)) (node (node (lf 117110136283283) (lf 963862689435271192) (lf 117110136283283) (lf 117110136283283)) (node (lf 12953526425) (lf 747682759824424974) (lf 12953526425) (lf 12953526425)) (node (lf 7852564549) (lf 129751902421006) (lf 7852564549) (lf 7852564549)) (lf 3440987)) (node (node (lf 972878684850651272) (lf 117658213859356) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 14295801989) (lf 1130538756467507222) (lf 14295801989) (lf 14295801989)) (node (lf 909419) (lf 17181802604) (lf 909419) (lf 909419)) (lf 702645109250031640))) (node (node (node (lf 1188959098322862084) (lf 810743601377476654) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 7181017131) (lf 8265105209906579554348) (lf 7181017131) (lf 7181017131)) (node (lf 9003002018649834291348) (lf 138001863180336) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 25636552814)) (node (node (lf 783705509597364358) (lf 11275468816) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 64325255864371) (lf 1130534357481406472) (lf 64325255864371) (lf 64325255864371)) (node (lf 761885) (lf 1130533263338471512) (lf 761885) (lf 761885)) (lf 3309873)) (node (node (lf 7822230220957885309060) (lf 7896017195049270280216) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1400987) (lf 1098963530759962638) (lf 1400987) (lf 1400987)) (node (lf 7986815079) (lf 17181098006) (lf 7986815079) (lf 7986815079)) (lf 3178857)) (node (node (lf 1288046537603203086) (lf 8264916051025648255006) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 14832771269) (lf 13288824902) (lf 14832771269) (lf 14832771269)) (node (lf 140753462198504) (lf 140753998102576) (lf 140753462198504) (lf 140753462198504)) (lf 13087473688))))) (node (node (node (node (node (lf 1106053) (lf 1008913529116033048) (lf 1106053) (lf 1106053)) (node (lf 855771350710796430) (lf 7895990176750040891422) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 15906414733) (lf 14496235547) (lf 15906414733) (lf 15906414733)) (lf 7986913395)) (node (node (lf 92918464454791) (lf 878307492533633076) (lf 92918464454791) (lf 92918464454791)) (node (lf 15772000427) (lf 105564793733166) (lf 15772000427) (lf 15772000427)) (node (lf 65426915254295) (lf 138003205521456) (lf 65426915254295) (lf 65426915254295)) (lf 2105537)) (node (node (lf 9346855575561) (lf 7084324422609508073488) (lf 9346855575561) (lf 9346855575561)) (node (lf 64324987297813) (lf 140754333794312) (lf 64324987297813) (lf 64324987297813)) (node (lf 14832803997) (lf 1062977065811017832) (lf 14832803997) (lf 14832803997)) (lf 3522871)) (node (node (lf 2080563219) (lf 116558433779736) (lf 2080563219) (lf 2080563219)) (node (lf 4362575925) (lf 1130485979774369812) (lf 4362575925) (lf 4362575925)) (node (lf 7449927719) (lf 101166076067876) (lf 7449927719) (lf 7449927719)) (lf 3342697))) (node (node (node (lf 4630585349) (lf 774708756708950046) (lf 4630585349) (lf 4630585349)) (node (lf 10773348923200854310916) (lf 783720904437121068) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1504262754050588742) (lf 90170355744804) (lf 1504262754050588742) (lf 1504262754050588742)) (lf 16443547829)) (node (node (lf 13624254603) (lf 963877535526600768) (lf 13624254603) (lf 13624254603)) (node (lf 103915460010125) (lf 123157382692916) (lf 103915460010125) (lf 103915460010125)) (node (lf 9076798002144061472918) (lf 936849887965347896) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3547567)) (node (node (lf 936828446616682632) (lf 116557896908816) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 9002857884217955877012) (lf 1130504670935449612) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1153045214564942032) (lf 81372987424776) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3227973)) (node (node (lf 963857191877664902) (lf 864783497901375516) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 12953575599) (lf 1044920335634071572) (lf 12953575599) (lf 12953575599)) (node (lf 197919140266084) (lf 2097200) (lf 197919140266084) (lf 197919140266084)) (lf 3219847))) (node (node (node (lf 13221798021) (lf 98967322124340) (lf 13221798021) (lf 13221798021)) (node (lf 10847144907794593103878) (lf 954868685393788992) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 16309215443) (lf 140748494503963) (lf 16309215443) (lf 16309215443)) (lf 17249001657)) (node (node (lf 95117487743109) (lf 5829855753602429288464) (lf 95117487743109) (lf 95117487743109)) (node (lf 61026049777679) (lf 698134917183275016) (lf 61026049777679) (lf 61026049777679)) (node (lf 14564368537) (lf 1071964473856475204) (lf 14564368537) (lf 14564368537)) (lf 3490077)) (node (node (lf 29139004497941) (lf 6641539518842936737816) (lf 29139004497941) (lf 29139004497941)) (node (lf 3825639449) (lf 1130537656284774412) (lf 3825639449) (lf 3825639449)) (node (lf 1990891) (lf 17181016076) (lf 1990891) (lf 1990891)) (lf 3424597)) (node (node (lf 101715094462601) (lf 7895990175650529263644) (lf 101715094462601) (lf 101715094462601)) (node (lf 614467) (lf 891797948437413910) (lf 614467) (lf 614467)) (node (lf 9224444023324234301610) (lf 135253889826896) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 711647910458277904))) (node (node (node (lf 13355786375) (lf 810742501865848876) (lf 13355786375) (lf 13355786375)) (node (lf 128105521160357) (lf 7822230229749414133804) (lf 128105521160357) (lf 128105521160357)) (node (lf 134704738771141) (lf 1130533259983028262) (lf 134704738771141) (lf 134704738771141)) (lf 1153056760108089528)) (node (node (lf 3154370575) (lf 6346391609265000529936) (lf 3154370575) (lf 3154370575)) (node (lf 1369121227842879504) (lf 1130511267736879112) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 2056403) (lf 1130537660177088582) (lf 2056403) (lf 2056403)) (lf 3227943)) (node (node (lf 117108257235077) (lf 94568200896536) (lf 117108257235077) (lf 117108257235077)) (node (lf 1564861) (lf 891797947900542990) (lf 1564861) (lf 1564861)) (node (lf 15638241477) (lf 101165002326036) (lf 15638241477) (lf 15638241477)) (lf 3375457)) (node (node (lf 1302683) (lf 783718704742776862) (lf 1302683) (lf 1302683)) (node (lf 117661100425350) (lf 11141341222) (lf 117661100425350) (lf 117661100425350)) (node (lf 131407344877742) (lf 1153012775078117412) (lf 131407344877742) (lf 131407344877742)) (lf 774702703288090648)))) (node (node (node (node (lf 1138823) (lf 774708756574732316) (lf 1138823) (lf 1138823)) (node (lf 8191210140077751713934) (lf 7896017198347805163550) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1062970472298791052) (lf 15838961772) (lf 1062970472298791052) (lf 1062970472298791052)) (lf 16443662515)) (node (node (lf 92919001325701) (lf 13087703092) (lf 92919001325701) (lf 92919001325701)) (node (lf 26941055131685) (lf 116559910174766) (lf 26941055131685) (lf 26941055131685)) (node (lf 12617969311018801217558) (lf 138004547862576) (lf 12617969311018801217558) (lf 12617969311018801217558)) (lf 3187075)) (node (node (lf 44531361898505) (lf 6641611572038928285712) (lf 44531361898505) (lf 44531361898505)) (node (lf 134702322573477) (lf 1130484879725854732) (lf 134702322573477) (lf 134702322573477)) (node (lf 14967038111) (lf 1130537662458789992) (lf 14967038111) (lf 14967038111)) (lf 3506491)) (node (node (lf 5838725143) (lf 8265105198911463276568) (lf 5838725143) (lf 5838725143)) (node (lf 4094074925) (lf 1130493676355878932) (lf 4094074925) (lf 4094074925)) (node (lf 15638257863) (lf 129753378816036) (lf 15638257863) (lf 15638257863)) (lf 3244397))) (node (node (node (lf 2483200005) (lf 10603487262) (lf 2483200005) (lf 2483200005)) (node (lf 99517145063557) (lf 963864889532268588) (lf 99517145063557) (lf 99517145063557)) (node (lf 6510223377) (lf 891802896575283236) (lf 6510223377) (lf 6510223377)) (lf 7986896983)) (node (node (lf 1155085) (lf 14227767363) (lf 1155085) (lf 1155085)) (node (lf 1062944631225090188) (lf 117660629778496) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 48934106603545) (lf 1130533261190987832) (lf 48934106603545) (lf 48934106603545)) (lf 3326217)) (node (node (lf 114358941221000) (lf 5829873772398985314328) (lf 114358941221000) (lf 114358941221000)) (node (lf 3825524759) (lf 1130512367516958732) (lf 3825524759) (lf 3825524759)) (node (lf 876647) (lf 118756383326216) (lf 876647) (lf 876647)) (lf 3162439)) (node (node (lf 31337759301653) (lf 1008898685977493532) (lf 31337759301653) (lf 31337759301653)) (node (lf 1441187618913452080) (lf 1130534358286712852) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 1908967) (lf 129754720993336) (lf 1908967) (lf 1908967)) (lf 3441021))) (node (node (node (lf 1543577607) (lf 1376323) (lf 1543577607) (lf 1543577607)) (node (lf 783718705347707014) (lf 14362673238) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 64327403610195) (lf 1130504672680280102) (lf 64327403610195) (lf 64327403610195)) (lf 17248985305)) (node (node (lf 11611021453) (lf 6641512492847125954576) (lf 11611021453) (lf 11611021453)) (node (lf 96218744414351) (lf 698139315229851656) (lf 96218744414351) (lf 96218744414351)) (node (lf 761883) (lf 1107993270875504708) (lf 761883) (lf 761883)) (lf 3440927)) (node (node (lf 46732801187861) (lf 7895918115857467949080) (lf 46732801187861) (lf 46732801187861)) (node (lf 106115288703129) (lf 1130484879860072462) (lf 106115288703129) (lf 106115288703129)) (node (lf 7315726437) (lf 8707800028486463782924) (lf 7315726437) (lf 7315726437)) (lf 3490135)) (node (node (lf 119307280490633) (lf 7822230220953321111580) (lf 119307280490633) (lf 119307280490633)) (node (lf 1663171) (lf 1130522263792844822) (lf 1663171) (lf 1663171)) (node (lf 1941739) (lf 130856380121176) (lf 1941739) (lf 1941739)) (lf 878307490117713936))) (node (node (node (lf 11208417415) (lf 13087637548) (lf 11208417415) (lf 11208417415)) (node (lf 1044936279962468516) (lf 7822284272944942678060) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 121510330671253) (lf 1130537658029604902) (lf 121510330671253) (lf 121510330671253)) (lf 7852630109)) (node (node (lf 87420906365063) (lf 86871082516496) (lf 87420906365063) (lf 87420906365063)) (node (lf 942131) (lf 1130517864806744072) (lf 942131) (lf 942131)) (node (lf 9224371956932425629850) (lf 1130531063778312272) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3457325)) (node (node (lf 117110136348821) (lf 6641611576436974796824) (lf 117110136348821) (lf 117110136348821)) (node (lf 2056381) (lf 1130522263255973902) (lf 2056381) (lf 2056381)) (node (lf 15906676901) (lf 129752305074196) (lf 15906676901) (lf 15906676901)) (lf 3539297)) (node (node (lf 10478164998020038606868) (lf 1008898686111711262) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 876619) (lf 2056240) (lf 876619) (lf 876619)) (node (lf 17248936169) (lf 140748628820006) (lf 17248936169) (lf 17248936169)) (lf 810737553325326360)))) (node (node (node (node (lf 1204363) (lf 10469531676) (lf 1204363) (lf 1204363)) (node (lf 417827) (lf 7896071241543333707806) (lf 417827) (lf 417827)) (node (lf 7449747531) (lf 16509747227) (lf 7449747531) (lf 7449747531)) (lf 2007157)) (node (node (lf 756683911430455428) (lf 963877534721294388) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 59926403964941) (lf 8265096203806836424750) (lf 59926403964941) (lf 59926403964941)) (node (lf 119311441649815) (lf 138005084799024) (lf 119311441649815) (lf 119311441649815)) (lf 3285391)) (node (node (lf 44533509398541) (lf 8264925050528321617936) (lf 44533509398541) (lf 44533509398541)) (node (lf 134702591025301) (lf 16845471756) (lf 134702591025301) (lf 134702591025301)) (node (lf 193520556802128) (lf 1130534364192292972) (lf 193520556802128) (lf 193520556802128)) (lf 3408193)) (node (node (lf 118208171548823) (lf 7084261378811794538524) (lf 118208171548823) (lf 118208171548823)) (node (lf 499757) (lf 1130504671472320532) (lf 499757) (lf 499757)) (node (lf 16040911015) (lf 129753513033766) (lf 16040911015) (lf 16040911015)) (lf 3482023))) (node (node (node (lf 10000343173) (lf 963857187447791646) (lf 10000343173) (lf 10000343173)) (node (lf 6641602578041397330052) (lf 11678318638) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1712273) (lf 1044925283906158628) (lf 1712273) (lf 1712273)) (lf 16577880279)) (node (node (lf 80999653353768227677749252) (lf 14362894422) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1433647) (lf 8265105220901695832128) (lf 1433647) (lf 1433647)) (node (lf 1549287205854937112) (lf 891820488761327684) (lf 1549287205854937112) (lf 1549287205854937112)) (lf 3244301)) (node (node (lf 10134659219) (lf 6641530511643681980440) (lf 10134659219) (lf 10134659219)) (node (lf 7986372631) (lf 1130522263121756172) (lf 7986372631) (lf 7986372631)) (node (lf 106994141370981130044981282) (lf 78074720927756) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3342663)) (node (node (lf 48932092846103) (lf 94568469331996) (lf 48932092846103) (lf 48932092846103)) (node (lf 175926222979120) (lf 16845553686) (lf 175926222979120) (lf 175926222979120)) (node (lf 15638241449) (lf 118760409858116) (lf 15638241449) (lf 15638241449)) (lf 3383707))) (node (node (node (lf 2617368583) (lf 117659019796566) (lf 2617368583) (lf 2617368583)) (node (lf 1035923583015338118) (lf 1008923975550238806) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 64327403610133) (lf 1130512369261789222) (lf 64327403610133) (lf 64327403610133)) (lf 16443449529)) (node (node (lf 11611119757) (lf 5829873768000938803216) (lf 11611119757) (lf 11611119757)) (node (lf 1071961176664260774) (lf 738675560167014408) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1810635) (lf 1130517868967493702) (lf 1810635) (lf 1810635)) (lf 3178789)) (node (node (lf 117108257235091) (lf 810740302104395800) (lf 117108257235091) (lf 117108257235091)) (node (lf 12416622745) (lf 16845488142) (lf 12416622745) (lf 12416622745)) (node (lf 7852630117) (lf 9529851918) (lf 7852630117) (lf 7852630117)) (lf 3277145)) (node (node (lf 972878684850667668) (lf 7896071240443822080028) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1459221259480481796) (lf 1130534358420930582) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 15906676909) (lf 17181769832) (lf 15906676909) (lf 15906676909)) (lf 13087408144))) (node (node (node (lf 1122313) (lf 1008900880973979692) (lf 1122313) (lf 1122313)) (node (lf 1044936279962452104) (lf 123156845821996) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 9003002018649834406036) (lf 140754334040102) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 208914457788476)) (node (node (lf 96217938911367) (lf 783718703803252752) (lf 96217938911367) (lf 96217938911367)) (node (lf 1089970077883973778) (lf 1062934733338279944) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 6510321693) (lf 1107999867945271376) (lf 6510321693) (lf 6510321693)) (lf 3178801)) (node (node (lf 7822230220957885309074) (lf 8264925054926368129048) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 2056383) (lf 1130533258372415502) (lf 2056383) (lf 2056383)) (node (lf 9003074085041038983332) (lf 10066722838) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3260771)) (node (node (lf 990895282651873428) (lf 94568603549726) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 14027415749) (lf 13154607172) (lf 14027415749) (lf 14027415749)) (node (lf 15906709713) (lf 140751984590896) (lf 15906709713) (lf 15906709713)) (lf 878307490654584856)))) (node (node (node (node (lf 1089541) (lf 954870333855924252) (lf 1089541) (lf 1089541)) (node (lf 1466531) (lf 123155906297886) (lf 1466531) (lf 1466531)) (node (lf 7449747471) (lf 2097307) (lf 7449747471) (lf 7449747471)) (lf 13724904574675183108148)) (node (node (lf 1006739467) (lf 13087801408) (lf 1006739467) (lf 1006739467)) (node (lf 59926672416781) (lf 7896071253637961613364) (lf 59926672416781) (lf 59926672416781)) (node (lf 9076798002144061571270) (lf 17181925424) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3416479)) (node (node (lf 114908697059469) (lf 8264952072126085890064) (lf 114908697059469) (lf 114908697059469)) (node (lf 6936804533563976614036) (lf 1130494775330652172) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 141302345441489) (lf 1130538762373087342) (lf 141302345441489) (lf 141302345441489)) (lf 3522881)) (node (node (lf 711652314142883974) (lf 8264852999531353325596) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 12953559197) (lf 1130512368053829652) (lf 12953559197) (lf 12953559197)) (node (lf 9076870068535266164902) (lf 13288128560) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3277173))) (node (node (node (lf 11074117765) (lf 94569275613228) (lf 11074117765) (lf 11074117765)) (node (lf 8412526040113556504708) (lf 12080971828) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 102158438002440724053245970) (lf 1071946881670430756) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 16577896665)) (node (node (lf 95118293049483) (lf 963886874261880899) (lf 95118293049483) (lf 95118293049483)) (node (lf 61026184060967) (lf 8265105231896812109908) (lf 61026184060967) (lf 61026184060967)) (node (lf 15101272279) (lf 1044942876092203076) (lf 15101272279) (lf 15101272279)) (lf 3277077)) (node (node (lf 1220629) (lf 8264843990133075312664) (lf 1220629) (lf 1220629)) (node (lf 1396180759429398550) (lf 1130533258238197772) (lf 1396180759429398550) (lf 1396180759429398550)) (node (lf 1876163) (lf 101164465455116) (lf 1876163) (lf 1876163)) (lf 3293521)) (node (node (lf 48932092846089) (lf 6641611578635998052380) (lf 48932092846089) (lf 48932092846089)) (node (lf 140750441922744) (lf 85222217875478) (lf 140750441922744) (lf 140750441922744)) (node (lf 13355938164705535279146) (lf 135253218738246) (lf 13355938164705535279146) (lf 13355938164705535279146)) (lf 3506559))) (node (node (node (lf 4765048839) (lf 123158389915744) (lf 4765048839) (lf 4765048839)) (node (lf 101716168335497) (lf 7895990184446622285868) (lf 101716168335497) (lf 101716168335497)) (node (lf 102762974726248130400632852) (lf 1130522264866586662) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 15638143161)) (node (node (lf 2080514063) (lf 7084252365015470014480) (lf 2080514063) (lf 2080514063)) (node (lf 35737416622125) (lf 137997836484616) (lf 35737416622125) (lf 35737416622125)) (node (lf 1827019) (lf 1062958374113345606) (lf 1827019) (lf 1827019)) (lf 3309861)) (node (node (lf 86321931657349) (lf 1008898685709058072) (lf 86321931657349) (lf 86321931657349)) (node (lf 12416524441) (lf 1130494775464869902) (lf 12416524441) (lf 12416524441)) (node (lf 7852564517) (lf 135249460641806) (lf 7852564517) (lf 7852564517)) (lf 3473755)) (node (node (lf 237595) (lf 123155772080156) (lf 237595) (lf 237595)) (node (lf 1026937276495052932) (lf 140754333909014) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 909415) (lf 135255903092846) (lf 909415) (lf 909415)) (lf 711652308504789016))) (node (node (node (lf 1188963496369373188) (lf 11677319203) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 7181033515) (lf 7084360467899201519662) (lf 7181033515) (lf 7181033515)) (node (lf 1761367) (lf 108862053597232) (lf 1761367) (lf 1761367)) (lf 3129462)) (node (node (lf 783713206245908618) (lf 954855489643642896) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 64324987412501) (lf 1098963530357309448) (lf 64324987412501) (lf 64324987412501)) (node (lf 15101305045) (lf 1071975468972752984) (lf 15101305045) (lf 15101305045)) (lf 3391797)) (node (node (lf 1237015) (lf 105563317338136) (lf 1237015) (lf 1237015)) (node (lf 2056363) (lf 1107970730014720014) (lf 2056363) (lf 2056363)) (node (lf 7047274567) (lf 1153012774138593302) (lf 7047274567) (lf 7047274567)) (lf 3211625)) (node (node (lf 157232243359766) (lf 6641611579735509680158) (lf 157232243359766) (lf 157232243359766)) (node (lf 15906513093) (lf 16845946950) (lf 15906513093) (lf 15906513093)) (lf 130857723298000) (lf 954852741401444376))))))
set_option maxRecDepth 524288 in
private def p28253 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xf7e1e583de9ecf141c0fa4ee789ca137c24f46e39dce1b8a7b2c5bb0b993d8e18b81769ec3163c74c45438a86151400e4f5f856e03f27aec0531ea11dce3d387730a6d020e10d82548103020400080829eb70f0c01383d89eb3070c7544f5787963d5a777c6c30d991c9677787249eaf01141ef4eb18b223ac27aac2bd048d3d4e15b81029ea30f142c4848307c53d3e3be85a68dd71e1c3754f4d89be10222a3c5930c76151c2f34f4b9db21df27a4c2bf048d3b861e1855d08a60f62253c3cd1dc1129625284dd094d3a2e0398e8a9e8f11042514f458c1a15c42a54f4388aa0f627a0c57108ce3b8a3b8c3cb0ee11e1e38987870b493cfe2c4848b07c53cf679480530f0a3cee03f86ad8eca1ab279cc1c900c602621f5c59900ce0faa765c2111d953cde0058007033d0f961e683e49e6b09ac04d4f3380da0fa2194c22f02e20c96194836906493cc627f850b0a4539b60398e6c9e5f065c28784a29b57058c28384769acf0e341cb8a62834f069c6b381bb1b55069e0dc81bf1ad9068e0d3801103453cb610c803f046d3cae09b81729c5f005c0608e2e8ddf1e5c3774f298afe16a2793c27b05993c962ba823e9e4711942774f21814a036278fc1370341389671282cc9e3b1c4c3c34227842200ac15082269e370d6c78cc68701393c5e0b783229e2b029407e4f13814a03e23d5c3650f561ea2721c1e71c8613ba12bc21b0b36095a788c6890a513c3e1ad809c8a570dcc1de45298a56134c2944f0d8f821c461b287210e213c2e19f8f098f761c163d1870483f307940fc4f0786b60ee2782c4430c291e6e3d3879a9e07029407d4f01843a0a1400e4eff869a0d640b94efd874e0ee277dc0130a951e7e1e2805f07c51e563ca879e9df3086c2cb854a9def04043544ef584be165c03282529de711847714ef180fa1b6636c8eef8f4e1aaa3d0c7810df71e8437d4eed8b4e3bae1238ee982021df239fc7650e7d3b9e3d286f68e5f1cbc3d286a89dcb32cc1808bb088b7116c3d787478f461d1a771c3cb1dc300ec1ef46118a9619ac30884ee8f571edc384469f8f561a7c76fc7690a293b761c583b287af0f0c1eb4edb8dae3b663d2872e9daf000c05c4ed58422089a769c06301293b46137827704920252767c3c30aa60f5a766c6b70db53b2e1808555005e08a2764c5530b513b1e09b81749d8b065c287820e9d7b3af428a41ff83c206040ff4ec383c2039c1004ec1871a13d475fc5171d7b0ed475dc76b0eda1c72105c1e704150f0635086ce82fb077c28a845703dd05de0bb800b02f90efe10c80390ae60c54132823c813b0f041b383be81370274003809a8d271aac348c0050d261a421f6c07107d93ae628b8eb78d023ad63da876687db0f3424e859907d93ac610d826104a9367e02981131d62367a759c555044d3a661e68e989d63044c028804b1d163652236c46308da13ba757c57b0b553ab6282840e9d5718a43324757871a0ed234bc6970eae12da754c13703490f9e1e683e69d4f0f2c10c804700393a9622084ee9d2b3a5425b4ea39d3e16a235ec7a70d793a865bd8b7909dd3a7e74e877e8e571d943954e9d8f4e1b621f3c49707cd3a6e2c78e8e9d33125c1f54e97826e1b86021831d02f11a7634e86e0815b07ac0564e958f063a4e3ca87569d230f341f34e8f879a0fa2745c3cd1d153a3672f8b608c1f0c3c2b9860f0c553a061b582da8d973a043654e298bb60b6a368c4290d461b4239ece290e793a2e2ce83e89d13166c12a4e878436095a742c137033d381e2818e069d070e940fb4e818f6e1d9a73fc16d02b600720b3c15702ce007273ec28305b507de28381f69cf7141423a4e79879a0fb273bc3cd0b3a0fb2734c1e51cd139d610d859d04ad39ce1cf83bc9ce3110423d47278e4e1ade3d086b68e731edc39c472982a21ca435fc7950d7d1e3e3d0878e9cdf1e9c3924e6d8b3a09523a4c7b70e9139ae36187688d471a8c39e474f9c3a1da23a6c76d0e9d1a86350874c9cd314241cf81f89ccf1cac3b286de9ccb0e747264e098a123822731c7010f461b12730c7250f4e1dfa72fc1e703d603ea707c5371c1e1e2a72ec7010f461eba72dc28305ad396635287b09caf02bc2e48e4c9cab05c41ee847c9ca71ed43d44e13873a0ee21a7c34f1c25394606981f89c9f087410f83829c9b0a0c1584e4b9c6a0eca724c7170d871eb43614e479c6a0ec2722c22b07420aaa106c0f70419390e09d820a9c831c5c37fc7ad0dfd38fe1e783d109dd1f5e3eb87d3003938f621e84908567035411982b29c7704fc30b84769c730a0c1d083829c6f077c27e81ee9c6b387438b4e33874605847024e3181ce23ba717c1f903ea0e8c0bc4e2d89fa19d2715c16903b91dc62b883de82031e9437140ff81fe003c080471f8f820ec4353c6a70e3d1a3e34787710a6d389671286809c531e5c3de4e27859a38963de86f38f2e1bca378c7b70de1388e09b801c9c43079c1064e1f888211da70ec7ad0f55386e38a8e198f6e1b2a70bc7bf0da71db436947b58f6e1ed270ac0af05610d361a68e1387360ee2708c3a10559383e3d287709c1b0ed4705c7b50f6e1c52704c1e501ae381e1d281f88d8f0e2c0ef82df076a02d438e81f10d4b1a9436341f783ca058c0fb4e0583ca07da701c1df09ee0e2c0f74e0183c207fa6ffc3f30811) (q (ReplayFast.packedGroup 6 0x1ac3d150678b0216a27ffc0231ffd419601f823aa0c70c0411150438aea410a830c55f060e01e482fc6d9045140ee021903a9f1715847c5505d8a1e388282dc06f010541660218573063a08f282bc74b091941562aa901ea0a73efc04050519f7e01f2827c717076541362bf8025209715548204fbf8d5a3efa824c5550af63a8c80f47878f0e3e3e010804d1f1d411e09b831302f1411612c8e6ca087011c1ef50418f0e01f281fc6ad0f0a3aba238c04508e140f612e8ffa9e93161c7a4503b84ce15a481cc313047940de0398e9aa06b161c3b5502f860640ba819c0711d3540c62c78f32a053161c0108107205140be2af8228a05b15841eb45c787e6171a815c58700a2043c814c2c7204f01f477b8246a04b01bc7fd50238b3a094a769c1c91da54086030811d014a3d7a80fc02b05363b5280ec031060208a280dc03904d23ce280cc4971f4d405e2b9823c9d3f3a7c2d550058066401411447a185ce1e842d5501587423932809c0cf081940460c9813ca01f3e742ff500d857a28da805c063038e0262804c0651ff5401e2b4823aa00b3a743bf8f28a00700cc2b08fff06024006396869d04513ffe22a83d89ffb3a8c3b04ffb8b22020a7fcc57504793fde16f88ca9feb0e741dc837305611cce2ba823a8d2f3c8c24286970e653fce03181c701253fc62aa8ea29fdf00ec04b4fed88d605e27f5c1611fd30e8c2848e049fcf00cc2aa8fe58b4e1dfc7f1ce6f07ad3e5e2aa85a89f1700cc1ec8229089a3e5a774c5811dd1104e0288f8a881b103426b84129fc33d7c7efc01703493d7e2c5805f02023d7c1234fdd8bb217fa7edc2d11e3f165c74342b5826e0ad478f47a385a21e8a79fcf3f1f713f663bf8e6f1d9d3c8e02e8f229faf145437687689fab0a2c2a54fd3827a00727e8c3a907793f3e31484728e4f156404f802d053e02e439383d69f9b11cc0bc4fcb8d86380a7e4c36b03f13f1e1d383ba9dd33ba47754fc59cde3f0e3bf85aa9f831df47944fbf8f0a16aa39fc73f0b553ef60ae813c9f7715442d44fb9805a3b3a7dbc55d07b13ed60c283e29f67154c3c44fb1873e38127d7c3a9040d3eb6178813c9f5714240fa4fa98a0a355623a84e508151dc626f85228b5b1dc46aa45ab8b5a14b42d54d898a1a08223b8cfa71b12362a238c4710ee13e9e0338e908f2f019c3cb4f8787ea02b27a2cc2f186213ba79fce611d913ba67748ec89ddb3b242a980310efe39bc1ec4eeb80ae3e1a759c581048d1cfe39f87849cab19a430686669b1310746c44e518aa216b23dbc0bb00391eb62868e208f4f1a2404e47a589ba11da3d1c59704a51afe2a98f28800b1afc00247978b1e39e20bec4f702f91e262c08eec8ef7153c2d347798b023baa3bbc5810b551dd60378ea88edb01347c3476b80a23d523b2c3cb1e891d8e1e28f3e8ec30844759475f8a0a39520f7c1df03dd08060f082008e431424728422584220892111c211044508a6108822883e3077c0f843d587860f520fec1e103f90f8e1e283e2848f084c123420d87560832383c7210e0d1b5639086d48d931c84364470b8eda1c2a389c76d0ed50a0638982808d371c4c34d46af8e261aba34cc7650d311cd63b287348b7f1e5c2df40a38f2e028a35dc7970d751c063d187008ddb1eb437646958f5a1a52386c7b70e191c0e3db87028d6b1e9c35a468d8f4a1a322dfc7890b7d14de3bd85368ebb1de429b475b8eee14da3acc7750a6d13463b184d08e831d74268470f8ebe1342386c75909a11c2e3b084d08ddb1d6c268443f8e8210fa1b2c70f06c91ac638683648d2b1c2c1b242818dda0a02051c6b10145001634a80048d1b1a3400246998d32001234dc69b00093d9e0f28f669e6312e47984f3583a23cd2799c3cd1e653c9610c8f249deb086c77a4f058cd63c12113c55b044d3b160f38ec49c270e9c70943e780e20f9a74cc0711d31381e0f28e06827b07a409e46158cd61852129c21b04a5094610d825083e707940f941f583ca07d20fdc1e503f508fe10c823e847b086411e4239843208e211dc2190475093e10d824e8b8f19b42e342f7843e0bda11bc219046d08260f38208841f079c107420783ce081a716c3991c593e960378e889d6301bc7584fa380e639d27d0c19100390ad6075801c855f0abc1b582b49f3713441b28f9b0ec13d0e0188f429f3f019c7cec5951d1d0fae1e6849507d53e6e3b6870e9f33019412ac21b0b2e09527cbc2f902f13e56032825f1d113bae1098eaf057e3baa776c213057e3bb27c9c03b1e713e460188ec91cc23d0a717c5091c5d3a2610d8e888e8b1da43d687449f130be40a84f438786154c7a14f23878a3e2273bc0731ced11be2378f2287b30f0c1ec4f8f820e01f27c6c06f04ad3e2e01181bb00fd3e2624283e29e93084c7a44f878b023d52053c0a709dd3e162a98f838af6169a7c0c11300f93dfe2a88f289efb398479447878f0e1aba78ecf1d0d5d3db6392807e839b07347b64f6180e23d827bdc50508ed3de62c783e9879a019c1f4478d8f4e1e327bbc03b0ace3b8c26380988d731e9435c4f75853e15647b24f738dc60b9a7b8c01702053dbe0e78f6d806e02627abc56708d23d5a384c7b70e120d927b5c1330362115401881509eab084c7aa4f69839e00dc04a4e6d843639b223ec1c1013111e623c84d508f9) (ReplayFast.packedGroup 6 0x13a44328b19187e044c7c182e70df21bf43c686ad1eea30b40228b8d229201e40299040a29307a40f381ab035a450e0cf8bb896eb337c5ba8be2a0833ccc7a24f838af216742c88c2f186e014c2a7904098773c7403e4b7596ea337c6088865044e1b6c37d82c103d6079c0818b5496eb2dd429f8cdf1822219400f8b19158e156c76a86d7020230ec58e8c8d80a23d2261dcb190ab6007c76a8e9d0efe3e0c59c85911d0d2dd626d84ed0a7e2cf601d841085830b0408482e68dc70afc2c3805105ce1b8c123453f99be14fa432cc3b22862cf229fcc8d0a7e0db41be82b109da07a41ba84db03d610441e5801d04360b5c89b914510ca30ec5ba8b3c98770a6c14f8c3aa28b451416082bd18d1451627684e309b613a45ae82bf1d4144de0f581e70205323629f836d06fa0ac427681e906ea136c0f581e7191a2c846488c27054210441e5801d04360b5c6258865058e040c5b0453f86da0df415884ed03d2136c0f581e70a7e32345908cdf184e0a8420883cb003a086c2a2882718963a3c1138c7f0dae162c02f8101048e0adc08180e716c1337e27681e909b607ac66f4d0798a20af45b14b75963a2c2458c82bd053a219229fc53f09da07a426d81eb16ea0a7414f8b1919bf3a9c2084cc383d6079c0818e5f056e04148134c659dee01f25bac4ed09b610441b6837d056207ac0f483cb003a3a9c29f914909da0dd426d840f198620fc5ba8b1d0be209c457b913718ca2c22661c1eb03d23a9c5f14c65857a21925bac1eb03d20f2c00e883f03ce209c75383750ab6089c36d8e9d0f1e1dfc2f8827115ee44dc43280e70b9a2dc4297c52f0b492bde0908e5e8a7f452427681e909b607ac59e8c650a7e007410c854518763a3c66f840f15ee1b9474e905522892bde0f581e70b16017c5ba453f86da0df4158914918ca2cf40f581e707960f346618cdf005a162c02f853f18760a6c2b08ed5229e1b5a29fcc65079a337c02f858b0796330c016853f03d6079c11d914b1a0e09a457b811300fa1aa48a7c10116eb3d541238f5316e9452e63283cd19be0f2c661802d0aa6452c8a6c72b07ad452e2c587850b4d452627681e909b607ac10d801d079610428a3c553208145162f88d0690cb07a40f5886510c200728a1c29d163145060828e5ea27f07ac0f380810d22041407d8b08a27b05a41a981d88bab0d7c2dc81d9008609da2e7c5cf0baa152a89dc4f51c9619da89cc33b07661c6638287188b8719b42e184eea26f087410d82d4a26b141c05580a509de0dbc0fc513389ee3972898c19b033a0072897c1df09ee1bb2896c28905b544ae1e583cf0811449613d80e1224944a628781970411449e28781970415449617091238bc23892890c4f7222239ac28a511f885e447627b91111cd6145a88dc0df085e08043658518a233034c0fd511789ca137c25151158402444e3658514a20f12f48835111872a02d40f8510f89be103c205804521b5443628584bf0a45117e21e84af08bd442e2618528a213024409742dd8ae608fa16cc2dd06e60b627b3c1631ecd43d61d190f4a20f058c23a51058a0638ca881c7bb0cfd0b362f082cca203382c33f50ff819a07d287ec6850a49389e2f08e270d0543ee0a990f9889204f287bc06b049d1d763ae87aea1eb05840f950f38ade08ea85fc13f217d43c61d3834ea1df01bc7424e2981b638a2847c351077508e62b782389cd313fc8474363819a39a2147c363051e0c22876c5730cc943ae048835f21d316e413b50e78bb61a023aec74708bd1a6634c875c8ba3175c2e8854aa1cb130c86850a38d0e428a3a6c3930c3a19d2248c74d0921431e1d280cb03e6054c0af808501223c0486350e389924342870c4df081d437e1fa840f21bb102c86dc56d07bd43667238674a1af38d433b50d588ee434e272840e9e133c2433f50d18d0a42ea867c0cf025d43360b484768e7b0e4c39e8674a1971c1436750c9888a04f2863c0cb03e60ac4155815f0ade08f2862c22b0641430e1ce909ca183110425050bf8c2e0c8a85ec68721651e9e1ae87a6a17710e429447718ee2103a85cc169064542de035801ca16b022413b50b386ba0272858c687077942be3d887130a2542b62ec80cf05613c3631a82ed1e19424e1d59092a15719fc70b8200a15317843404e5d828e07ba39ece5d061510ae340873d0855429e1bc82aca14b05bc70250a386a20272850c70b0f7d427e28584bf0a493c367868682a13b0e9c1de509b874e0b6a84cc5031f61425e31a867ea12b1a24848508f8a16423a848c4c32121424e07987aca12313fc292508f89721492846c6891e1d422e07982da8e9b1d343df50898c5a19fa843c0cb03f108de02182368d471a8c214508580e23a42397c0510b1601fc39783e2a107158480f4fed8ad21ac601c823a8d230134086807887e306e480e86d901010cd609b81c5007a3fb214cc033205e399c770418b84220f1435586a91d3a3b6476a83e305320a3c19a818b0d621a441f880a29c4701a47115081826e3a9a83fc58b048d41f680f81131de141ee3568080a0f301ac7ed46e188d61b827b8c0691ee206a283bc02502263bc482a50758a1e082a6cfc07f1b3e0202839c2cd0de61ac2838c5811f2d41be03e86ad0f0a3ca2836c06d1f393db67b68ee09f6f11647db506b9cde41a60138ece8f47))) (q (q (ReplayFast.packedGroup 6 0x17a474c47cb978639d41e5836d06fa08841558bed17e22b940f481eb173a007409787ca973b0db41be822105562fb40108bf115ca34740f2804507ba24244db8a7502523a7c5ce8149029e020436c82229d3f0084029841b20fa01f429686ab1d3a088c661814f17223f6c5d64e7597da2fc40bd8d1d15e614fc27684e309b613a474f8f45083639d274fcbf117713a6620d8cc697872fb414d8bf10a7e05ec68e8af31786106c5dc8e758bd230fa5e1c29b09da07a426d81eb178630ba61bc4ed09b6102a579c4ed03d2136c0f58b3915e60a6c61b4af396722bcc6768cdb15ca13b40f484db03d639d461bcbc3186d39d6029802103d6079c20d807d20fa342c355852d0d6a1be45b88cc302060b446304d1d82f63a6c6054c339866420a67fc5e91681328603e8ef71e9130ee0228ba09867399c8164bf182f63c7c6054bd985ae44da594c021004e2ca25b6c56120f92c3676680b895af00940108b18892b01340278b6d1d322d420bdcbed15a605ec29f81eb03ce2b5c5728b0d004212545dc8bd90afe014c5818d8b0836107461f8b591986040c1688c2297b313b427184db09d23d1483b904900a201346718c551fb62d9a5dcc4ed03d2136c0f58bc2892b2b4c29f8bed02f62b5c58684ed03d2136c0f58495177230cc5e1cea708152ee683b904900a2013467f8c5d16ea2db224ac53f17da05ec5698ad7161a2b945ec8be315ae14fc5f68ad302f62c345e18ae517b20f340f481eb04323a9c00e8043092a331c5cc8eaf00421dfc3c28e6f0d5a367c37e81ab22962ee224ac4950efe39bc7dc44959f0a3b242bc857d092a34725e1cae51f7e2fc25dcc1e903d62ee47538fb917852fc60108d9f1f1e01f40d58051009e452c5de8b7516a12f66010829b20aa41dc36d86df009a013c37d86ad05ce367c15b81ab229644dc5a84b0d95ca2cd45ec8b0d163200947df913f00fa06ac0278c3a961b2f641e681e903d608642b78ea7003a2ca400f8043161a2fc489f86fd035630ee8a58b1097e31aac3568e6f0f0a3edc7c28ec9168a2d042be85810b822d2458e860d1df12f660f481eb165a2f642bf80531d4e2ca4013914695cb04640898b3095af2b4c5f68ad715ca044c58a4ae58a7e17b45f684ed09c6136c2748ae517b22fc47a2904919c52fc60108053160601f481f8c3e97b32c645968b0380a64132572c53f0bda07a40f58ea715ca2ca45a08b2d004e3e140298c3a95cb07ac0f48ea71606331c671857f15c92c0e0f581e91d4e15ec5fb8ae580423b243c286ad15b701f40298bfc95af2b4c29f85ed086e397c5f6837d06ea0b6c56b89131cea451256bc10d02262c22565c12f1cbd2b1e02f8788892b125473c417b97da07a40f5817b15b62b1c5728ea715962b5a56dcbed15b62ca42d5811300421dfc3c28e9d0d5a41546cf807d185a06fc0298051194232dc8228c5095b72fb40f481e503d63a9c56d8b190aaa00942d5877f0f0a3a743568229227e0be40d581b503762c445868ae1808a3caa56dcacb03d607a47538fbf004207a40f38d9f035606d48a14acb9d3e41520bdc17b17d90c5e02983e282f73efc0bd8fc31f8a009c2a983d31e860f64770844d17e20c5c0898d9f00fa06ac565805103ca31b47b18b9095970c5c089807d00a6367c0da81ab03d207ac10d8acb04b22b6c5ce804922a12b6e0f281e715b50c5e0f28b0d168a0c5c0bb81ab038601fc0278b10959707940f381131b3e01f40d581b500a62b2c56dd0ef02ee0c5c5ec4acb9cda2e720bdcfc3158e2b840bd85790af615f42c08afb16062b6c7448e8720f2096415b8acb15ae2bfe0848acf85361e820bdc02d0aa607a40f285a91f221dfc5678e6f1d3a0f647709083089a2bfc56b8317008605ea7e1c55303d207947e185a91f221dfc3c28e6f1d3a1ab48a78ac7159e00b484183d91dc22b5c2268aff00860c740bd4fc39f8616042bf81e903d639bc74e8f430b561e14356914f158e2ba456d8acf2106086c56b804322a30f3400e514f804e06fc6cf913ea29b170477c514b83d2079c24b81a0a28315f42d4506f80a641060df807e8a8707a40f58542967b2cf463f4f1f8bee14fa65fc69d0a6d2e9e63f841b19052cf6641841d16c1219636c80788e4f4104113453f97da14fc60746fd809e06b403c46f9813e042405c453f8a7e1be456984db09da2cf237ccb150dfa14fc00f811310ca1be402987270f0e2dc489b82d118c2162c661478780a6153c837472780a60f14089829f003e027c3c38727197e011c0228c37174e084411386d70db61b7c34686b70d5a02dc0a080788e4f044c39347878a9e15fc3c346f9803e3e74089829f19b6450437286f905ce0adc89b8b671dd63c7c62a51418a9e13b40f484e309b613a40f58e6f1d3a089c7a28ea707ae32da820c6df0d5a367a66fc3d70e4a01f25bac1eb03ce0b4408148658dfa17c427684db081d1e468a687908dfb0df41ba8b7505b60adc29f81eb03ce1bf4820801f19be4504563803b00722ca44328b190ab20b9c76a8e9d0df1450614f82e70df21e3474e8f75044e4504023803b15ad450657280391859337e27684db167a2bea37ec37d06ea2dd416b82db056e14fc00f8cdf10ca1bf42ad8ed50db61bec173837d06ea450416d5041820a03ea7c1cf3717852e362ce8f328dfb007c27684e309b6) (ReplayFast.packedGroup 6 0xa341548c7b1d9e309c396869d8d3a1d82579c04118f61f2e2bf87ca8e5703a4607872b15e632442018ba695e7303c08c8af3080633ca579cc0f1622009c7ec8f8495af303c2018cd48e5703a40f481e70e562c2456b8ce315e63e143c286ad00fa0204025804f0356067c5e34af395e6303a56bcc0f00a601f435586ad1cde1e1458a8ecf15ad2c56607841b1f0a2c46201840719752c2610d8c0f03d207ac00f802715ae2bcc2128ac700d600741e58403083632ea579c407196d2b5e2038cc6958f101c5b14865823e397a395c0e906fa0dd416b872b18fe3244212886516c121be013840718f521960f38ba7023e03fa395c86501d230440288c0f0f12154c20184070e5632ea432c0e9181e3154634840308363162074cc0f02f60d3402580e910ca01ac4378ac7163a31546348021083601f462c86ad0f0a0ffc5764ac782f62194035886f01d22b5c0348b0900422c845968b1115e62d04563832f0aa22c943208b44961316040bd804b069a303c03e86a90d5a04043c28eb316120afc5d383ff1d9231ea584c17b00960d3403e86ab06fa0dd403582d700ee303c0f380ff025e0ffc8358cc695af05ec025834d19122ce46308d0b00423282437c17b10ca01a4035804b069a2c2458a8ad7056e0d340bd804b01d22194035806910de2cc459c8b1d15e615fc759860d02022d143be8fba966305ec025834d004201f4354810102f62194035804b18163acc5f34b1582f6004c00a85cf181d2c262c98af3004241446308bd106723442579cb11163a0ce45a44ad790ca303c2f6807703ce2bca437ccdb165a0084828486581d2219466d8b67165a3efc7c7486590ca303c43780211612109420e8b410bda2cc2437c17b00960d34828476b8b161daa432cb711786303a163c5ed181d03a61a6817b00ee303c039806d01d209c4163812910de2192163c17b00e603a4036804b181e17b41638c611846312c83b8b1c858f05ec02582c71922342c61f907716810b1e56b817b00960d3463285871e92091c1638b6081d305ec03680730096303c07485ed07fe2c546488c4b16c240a45904b15962a2de45b88b5d1f662d8a58acb150d521ab4080878515da1db481a8d0a95db31846348f8518a103a603b817b00e60dd4036837d05aa0d340948bbf00da01c4039804b16fa2ce45e88b7118c22bb40744b7d80e601b45be914512252df60098c0f0b8215bc00a85950a9601b4038807300962f2c5ae8b5116121604010807d0d5a1e1419c85a716fe15443068b7c979701cc58a86a902023bac5f34b159f1e2c525dfc17b00da01cc0388013181e312c5b08c8916422efc6418581004240ac7c78c910d561ab42e085951cde1e147dc833918f632643b28fbb19292f0e212841d1a1617b46764bb98bda320a5cec03f0ade0aa411d4b6d9cbe04740bd4b59800e00d40bd40e980423e3c04f80e90d511ae60918035012d14ce0f481eb043601cc00e41879de23b52074c2130d72040412380e90a66061c3464b298b02412a58cd14719752bee27e83990ced2bde70d83b295e704bc07f40e7946e039c4f54ae980e6408a572c717075d1bbe377871a90df17ac60f486583ce2394276837d09c60dd426d84e905b623dc0738b6116d63a848a2841b00e62d9a3ebc2bd144d14fe15f8f731e910016002815089171c243b3436d836a1214397434d82f62fb458a810902262d540308ad282f714fc2ec853f02f6122c1b68bed03d20dd40f58865043215bc01c823f003a1f5c1a6889f05ca21ba3ebc1e903d610dc3eb48658a7e122c1ff8bf717da05ec2458b15005a2f8c14d90830db61adc37c8864959700cc619486595ee2d521b6c84d06da0df40bd886500720aac5f68acb162a0a6c5164acb80722f8a432c1eb03d2214400e48619fe24152245c17b0916086c572472b9d3232da245c72b15961cac245906d17f91cae2458bb902f62fb429f886510c245142f48ae900560a6c57690550db61b7c35b872b15e63ee46834af38df22d9c01d854295db2dc415e8c6095d3308c15e8b5890c32fb4432837506fa0b54245836d17720aac574854510c20a6c7478c2e95d305ec572cc3703d207ac1e5803b00392196245817b165a21942a1c5431d1d219627684db0076102a245c48b180610745aa448b89160db41be8bb90556300c0bd8bed0a7e13b426d8865081607a40f5803b003a21ac14d8be295970df41ba8bd890cb0f8458e8b1910ca2ce42f48afa90cb162c02f81eb03ce41c43be81011ea6091a3e5cfd91d91122e27684db0796102a0bdc37d06ea07ac0f38bf11a3a1f2c66a8b9d19e605ec16b8103084a2daa0bdcbf10f962bb468e8cd500a62ba45f68ae5166205ec579837d03d20db40f5821b15960aac6c5848b04c2329c432801d07962db465d486580a62ca2420c86520c5122e6c5829b19aa086c0f484e309d207ac420801d17863ac474484a9179633dc2458a2e9787362c66a8053194e2ca614d807d20fa1aac2b08e9d1976418c61d4acb97da2fc40bd8d1d15e616445ce837d06ea09741298acb05b52bee5e18b2c95d307a40f58ad71d4e2ca23e5c7cb1a3a2ba45ce841b15f52e765f6853f02f62fc468e85e915e51f2e5f68bf102f6347457987cb173a2cb25e1c41b16812e7629f841b19fd1f2e5f6817b17e23474579853f004239d461987cb196e)) (q (ReplayFast.packedGroup 6 0xed25fec22b10de0c7a5a8c3a316a12fde0c78e0097e305a423c4bed869236725f3c23104ed2f8e27e911097b314e431d4bd1977e17f25e5c3a31c092f1e1d0823517870a0c1564bbf8bc617942a54bbd9632431a5dcc02f20c12eb62c0877a974f079489a4ba1871a44ea5ccc05120811c9e0158726851f0e3c1474b918ac240125c2c25d20492dfe0048e2e96fb15448a04b798882441a37ec0230df92dd61c88e5c96e300846cf4b6d805e418a5b5c02b205910fe02b8f5483c70f2421f40a383c6028a140c215050118361cc860c96cf019c35c4b63806640b25b0c05f20fd1d3627c874c96bb00c47db4b59838643ba5aac3a5210d2d4628390a48ec701743b1472183ca1c82106c1e704192d361cf81f6847f15bc11f4733808e1cca5a4c2691fd92d160238f24968338643da8b38967b0ea48934b398cfe3804316817f0945131628684c50a492cde70281f9014a39fa59ac39909fa1b0c70e81ef217e38b2598c4f902920e640f74b2d8a0210cc2904b2987120b941d74b259c321ed4590ce01163b0ccc33f4b19819643d258ac0cd1ecd2c4627b851496132cdc59a84ee800b027c014800495db060c7004adb8a1a1a2c2934ad78a2a2b4e75a867e958f18a4866486f86f20da411582ac90cb0b5c16d80a5216d1db61d090a706411cae1d083550456429c862460d89fa07c22e0c50903f11016032809485531784548423f807e0aa411f43f987f210142774543804e154c79e857f0aa63ca4013877f0efa39bc76c83d9095e0c5a299c0250aaa3cf224ac0511d65100e7378e9d1f150fc603282631eed0dd60318137038206921a6c6eb048d07ae03481a882f70d6413640e78ac200cc2e040738a6601cc0338b590a8501ce0398ad302f6039c5fe8c03083a2db45aa40e780c22d5424a817b08060dd4032837d00c20b545ac8c0f03ca07ac0f380e70e56021c1a68111080e03643068cbb051a362c2a983f08e57039c04384e39c62244a201c061167905ee607837d06ea100c271817b00ca018416a876d0e562fb23b6c06116a91cae0328be7201a0af40438912892b1254605460d83ca07ac15480d887e300cc1f845c19f6e0c1c800453380e62b4a274c0330ac23b52271c403069901ce0398495981e17d460f4015802a3bea1f8c3d71cce3b521e9c1a103723cec36f42c78ac20fc20d0c561203903a607488cf02922372074c14f02962312039cc0b01d2303c2e08073004e2c42039c0e90b8201cc5888c0e80e717040d080e9181e01cc163804b00da100c64184e318b10b1e03985c1181e0f4c2f68c5900a212542c082c71986138e5b5810d18ca1db224acbb9181d0f4e039855307a6170407484951906100c6074495892a4514271804d09d213b6086807c89d31aa435681010f0a3acc57644e396ba138c0288788892b036c72f84e3020a047c2bd8c5900a22c62039c5c103420f3407480730a6600f4276810517da043424a8e5f1699125634e8105079a14cc01f859d00e6154c08684e309d215ec3bf87851dda3a7435684550c1a01fc72f84948d3b01cc7ce44ed81d206841e68533007e00f42a985c1181e2b6c2768ba11f0a17b45d644ed834203a42e08c0f16420f34299803d007e154c56d859d00e601f4040804d037612545ba84e99f0a138e27684e309b613a4750886519e517060d080e90d3a1cac0038041007a00fc4378ac70b822dd456b85530b562b6e00381e70efe1e147378e9d0d5a0f6403e8081009e06ac3068f3717091836306914895af079c6168b990aaa331c2bd85a70f0a1ab404086fd03563e0a2e0c00700822b1c01f803d079a303c56b8c2d17322d8c2aa804d00fa1aac3568e9d0f0a08a42d383070afa15ec6658ccf0b82331a56bc007158e3b3c0f3872d0d5e01f4040804d009e06ac79b8b508c1b052c11445c18b8218342b58ef8958f079c0828119021e3c0c5b0486f8e56001c43781050232043c746486f81d21cac01e80070d3a0684437807d0102014402781ab17222ef48a581bb18b921be074872b007e00f4020800d0d3a0684356878510de2b1c0288b28958f1ab43c286ab1cde0f346078c5115da2e442e085951f6e3b24636857d0ad631c4306854a90df30b4611855320cd1cae34e81a1079a03a460781e903d614cc2038ad70e5621bc03e86ab0d5239bc0808b151d9e30b462882190eda00740368ac690df07a40f5804b00a2007410c8c228e5703a434e8ad703420f34299886f0e552b5e60781e503d6041408c80d91612399c58a486f981e101c35586ad1cde1e14767907118a11cae03e805117cd1a760d083cd01d201dc607801f004e00940118533080e30b45cc856f173a0aa411f831304e906860748c0f0e5621bc0d08027080e2fda0d0cc0f03ca07ac0d08adb15ae041420180d9163a0a34154872d0d3a362a56bcadb181e2b5c029807d16431aac7378b1d9d9e2c4256dc119163a1aac56d4b1d9cde2c747678bf6963b101c60741a1981e001c020803d007e03240d08e6f1d9e32dc5888c2d15e7046458141a195e607a40f386ab0e6201f403f810d03562ff42bf83e308fe397c0d08b4d035a2d42579c1eb03ce014c028804d18aa2d9c16880f890df303c63f805315e621bc03e86ab1cde2c562038ecf18f52c26607828d05521d846134af3981e21bc0828c0f03ca07ac57980d9080e) (ReplayFast.packedGroup 6 0xedc115837310710ede1db90a3149540361cc8e36a00b111c31b86231995087e10f86809fdb13042524fb3876e3fb452583551f65400670c81fe9fe31ecc33c4fed86a23eca7edc20b00d238827eac7a91f8b1ed484b4fc389ba082a7dccf15040d3ede2d8854a9f670edc1d083b915613e8601a80949f3b425c0c7821e861b0c341c14e0f8c2e383a7ccc13f03b13e3e03181a4978f2f1c1004f8b87520ee27c1c2db1f320b527bbc06501053dce86583409da309dc137806504ad391601b8324978f385c34045bd8bae2f1a1dbc5bd05060edc050810514a208ac72280d106aa16e47684f63885a3f7271ec4af1c7916f62de822b076e0e84050810506aa16e474c827700ca025406880371c8a0de418f4f53871a3a82619c50718653a861da8c898e2a30fe3da90a88b7b0e3405085bc8d7718c4319868f1e9d16f661f8f3d075e1c543da90a914750ede2de8283076e0e84050838d0bb20ab411586bb1e7a413a4e4c349076516f61db82e3014230fc4bb8349071a08ac4e483a107661c5c3618e1d0b7a38dc716813f19110ede6d38ea101420d5432e8651076e1c5c36187150f6a0e347a9895e9eab141486a4f53935e38dc5989097027e295452b85051c3d3a8605083b70e2e3874361838d1ea63a846ce813f1c6e24fa7a9cd9d1e7b0d244af43b7876e0ed41c5893f869224fa79dc38d0ce93c962ed8fdc9e3f13040cb81d69e2f18a40b483249df7189c11883249ddb17641574ecd9dde3042759c22f064902861ab80a08d770e3463d86bb135d3a36030806903a939d661387c081433fac0504e5f9cda1292714c5b90c0532de38a82c59c32304210fce171c010286050821f058a0b941c68e5f0d821b243da87b3212e32dc7148a7c9cbf02847594e5d89aa139420842c5871a0ed438b8e1d196e0e341da87170d861c543da9097058a38a633f862d0b72383e2608664843f028410f4d0b8d860b946054a098b7217f2162ceed13c9087e63d82c48237342c4d740d7843e329a050c11b01ae02824dec6811c520802050c2830742028411588398bb20ab2050c2b7071a26bc05086bb07661ee4366909714ae20e459089ee907313041d581970cfe1a0431685db094a39b472d40d782c20e8406b471b9cb2183235dce1d0d8613f43068677015e172480a467d89a643820e7c66d050e0e0a08dc1cf18d20e341da87170d86046c5308be31fd6272208dcfeb039e31a41c683b50e2e1b0c38a8e1902363164766411b81c220e40e78c69071a0ed438b86c3023604fc71b867c82370e341da87171c3a32dc38a87b5212e1c6c35d86c3023619f689289bc823716e427e8be30cee29f42e481970982076433280770c5a046c33e842d133f176c2ff4839839e31a4162c38d076a1c5c3618a3117c626ba0e7cefb058a282441c81ce90df1ea43d9883d964a309a41cc16118220e343668e191c3a1c547508c3f0769073e1c689c9039e028410083b50d9a30fc361886f027e38da162c3a1058a058406b42c585c61d5c38b8e1d0e2a1ed477d83a1051a0e3472f80dd133e20e441e84fd1cba38b433b827f058a155c33e85cd0c6218cc7074e5f85c61d5c38b86c30e2a38641c68e75027e38dc72f4e7585c61d5c38b8e1d071a1c5470c8e750cea185c7188ea10f6a041478b84c11d193a7e0ca8fa0839f0e344e480a1076a30fc084822b10de3a7c2dc860d04ee1b240e787b3196e199277dcfeb071a3bec4e480a1076a30fc1158e9f0b7209dc437813f039e38dc33286c90f6632da437c22b07420c7c2dec5d910dd028627e83a1051a1c5c72e86c31c3a183471686770142155c2de4efb871a0b8c3ab87170d86387477d813f02d238dc4f184f9196e19dc2e4872b135d3bee17187570e2e387438a87b507420e340828ea1196e38c419183711df63c5e84b8a569df73b140cb84c103b23bc603080969d430e841158ea081af035c0f9499f933e03744e44eed97c629f2766c9fd17c6267a75ac19121913ace4ef8be314ed3a8618f832510de185c2e486729d3f16e41158e99216a095a74cc5b9045609ba746c1dd03ae018c04b4e89897a11046d54e7589fa397e100899e8f2713f433b45bd8b7a0a043c985cc9cbb1c5c38a81df166a0bac3844e399c3a19da0f4c1e905e238e2721c4fd0732367c0f74cdb81ee336a718c23302ca0c92717c16b2231367e72c8e2c9a3b38840528c5084a701bc1294d1182b205ac00e4d0b981e2f8a683ce1b076933fe1d18f1699ef386c1004cf3a262082a1bec37906d60df46364ced931e063c4a84ce386f20dac1904cdb81ea007266ac1550039333e1058e430349332e1798614998f008c0dc8f3c99870c841918043047532ee1a4896c996f185c31486751c5a13e44f14ca785e20072650c3a11c72393c179854a99231b3464889d899330e5c27e8be31cb219da64ac71719231b0c5f14c898c2e0c9a641c24901ee0b6263fc159003931ee1728a3098e30b5c63282da98db393c7ea838298d30b8c1728a6098cb01ac0414c61822a34f262ec2f30705316606e8200846b08d41574c5595ee07fa628c20b1c4201a407e4c4b9c360eba61fc2e3147530ee032824e986f08cc1574c3382de07ea617c2e30ead2cde2838b36985b0a1c2e34c278d4e0eca611c3a501ae0ac2608c0df0401303e3618c0b8e2e0ed2601c7b30d4e)))) (q (q (q (ReplayFast.packedGroup 6 0x3f7e17182e512c1003e0078fde91eb0b7c47a51538a0e2d52454c62111513cb6048812c8f271ccc11c8f2d0819184e1cc86c31c3a18343c980af0c25394e7298676a20f0bb488842379e5a08dc0f94e679cce06825bcc50716f10f4e01383d28db301fc36c8ed483d701bc74340f981f207aa676d10719d93bee1aa8efaa2a3141c23a514f81a2057c0f950879a7a34a40838d5680130024843514b838e082a049c039012503e600b801101f145261af81daa27714240af913a8e3f1c7c84b5147871a0d14723ce470e9942e631490b89aef063c6bb5145833201840ed4cf38a1e33ca4dec39d074e26f28a1c50f1e8d22ae17688aaa27f010c155513b81a607d289cc38d0ced44d631b86390b9d0cee15c833a8c231664308511184f60e3c34a4fd1873e3f4271bc5d9184519e61c9867886170d1c185471985da0ecc38c833c98970d146254b29965238da7dbc5b71f6d439e1af90bf8b7209d2455c3911156292a852c017002203f219fc347067d184e2e482ae85ef184c22482f686130bb4184444b8896185280bc645202d3cf61768f3ca02f193c30a4ff1984e1a0279ec34522711cf630e84f902961cf2648cc91215502a605482b09b0f38dc716813f1b0d3c2e5258e590e99309e1cc8c269e0b0d2c8158b74984f1ee43e08c65184d3c0e10c821b04dd22ae0a788aa845b08b406a82ae9d9b0e747834e7b830a35da731c7a90d820e4471b82ff1c59395e1d4839d077936b626381d89b3b0a5c38442dd84de0b7413a458f8b1e152a6cac0df2155361e30b906298cb0e6463242dd80720b726bbc6351e16425a69fc2ad007f00fc65fc569047932ee3108f04992b386410049bd850627bc3dc86cd13793246316866698f717242064c658d86387471b83051c592fb62c88c6496530c1c7164a4b872213ec0a781ee93df0e6427e86c31c3a183472b867693b31ed484449778d8607ba4b6c0471ff124fe03080fc9157398c18547ab8f5638b2454c6250a9521e627e83991fe2183243bc2b1055a00fc80b487387a20f2c239480780863b1a1dbc4df1c410d3e0878d2882eb001c0ba420d85b60b5c0358f0282370f740b88e7a814321e408d8877072e0edc43980a106aa31ec1da87150f6a0d3c84b820d0a1e295a106c0a106aa0d3c4bb820d10ba201a43cc0a106aa21cc525411b90e602841aa8a4b076e21cc050835518f621dc1cb811a90ef0edc0508355146121ce1a880a090bf141420884e508f5201e42f872081433b341a78977076e02844b6887310ee201c07b85b910f1201e76688071b3a0b944544807874625dc1a783ab03ce22a41728bef1c9e0d244038720915322ac454872090f30e8c1d58e21040e134c2878e0506ea056413a8249034921de76680a112ee25b41db834f10e63b3443b8ecd12ee0d3c1d583b7020a367417289d9016a2f8c6cf8d3f0d82185c85287b501b23c8485f868090ef0e5c55882e5076a325449f4873875621e443b887310ea29cc65d90e7071a0ecc2ee85df0e2a16e43da8dad212e19fc53e86310a1e388410580f52262007c1178d870ec2155465f496d81423b341db8c7b1e79028676680a112da3fac4ec496d92ee3b341db80a114e60d3c1d59127156e2f8c7e286c092a303dc0318206875f420c01c831e869f0d3c1a18951076e0d5463d83af13de0d0c5258cb716510ebe1db8a7313fa0e3465b83ae92a30d441a7c3b7069e3b344b689fd14322fb44a8496d869e3b3489a83b712da0e5c4bb8c91074644440c081ff0da61efc33f913b1b3a35dc1988d950a1209247428e04a2770b945585111930a44446ce83b5226f2c9438a4c9192da44dc6ce911105ca32440ff5137964a1b045f1893f13b12fb61728bec92db29cc65d896d071a315270dce1b03fd44d61db8ecd18f60d3c79ecd9d1e7a292a766c97707363bf21a7cfeb076e3b341a78977076e0e9c766c0a114e6286476689d8a25b13741074673851203047c34295852a19ca88cc733081944464c282e512d931ee63d8a4aa20f06140c08a24a1df176c06d82d8a1cf29cc65d838d21c339d434050d5843a086c16b50cd874630cc0b79064a1070c7c841823aa197092c16c50c98c6a1a0a766cecd17c5431e3da90e703c238643da8201214e036c384827905b5431612a806f05a942fe2ed912ca16f141483150a78cfe0cdc7004c5d8cd63172852c03d007e0c9212ac2db04aa0b524bbc97706aa2942752c5051d49421e00380fc9c5f14241d18e2e997732ec539506b9c1631fe1c483b48e432d441d181e50a123fac3908b7f18fe2f2a4bbc977224a41aa83fc6290a0e41fa832d08320ca0c7a835c977076e41ac3438c691ea629ca4bbc3b720d61a1c6348a8d01422fb44bb5083863e15cc191506b876e02746d38c6998d241ac546507f82de418a1b2c6d306c941c6190856f198541ae17182e114e53ace3da867e9d430594759469987163a82121c24504861a62151c27b0545418e25d8e1ea0c3143c107504d9c6a38b2166c0e10599412e2828408a0831a943df46938d2601fa6cfcd9f17c540fe2dc8604a06b0ea41a74ff18d923fc2195c32b0e1140b627384d908e940ae72483b2a04713ec81150298f1e1e02812c4fb0716408e0a481eea03b018403282d4861f0de418782ac9f67052422f43bb87520eea41cc4df017e02b21dbc3a11f66) (ReplayFast.packedGroup 6 0x100415883551689104e3cf847f0b023c8c2098f5d17ba2ecc5c080691eb143b62008b42a17f16ac80c50858cda0dfc1bb859520da0b542f350198b32099c6064fcd8cba1812689c28d23ba014464585951a1a344c59d840119de046429f4d13a3ba1654686828d00a2322c089853e8b1f19b433583cd0b1d32b609b81c503492f4e0108023161d1bde010811500f9166611890be893b2fcc5db832f17d110fe31c849e87db0ffc20082b087d70b9c37b86fb02021e045b085a50aa231ba118c26904620fb41f58cdc87db08c413491e10202096c6318c8b1db2017c5b0879f1e920adc8f2847f0a8e34321f5c23104d247840808265195a096c6318c8b065e2f4c33583eb16e610fc1988579093a344a1f5c26904b6099411883cd195a318c1978bd3007219b41bf84eb070213841bb84d904320fac16b908507da0cc43088d1287db15bc2ff43eb87da4062118d1e11db20404132866d17de08c47e685811dd60fac876866b09c2139c5e08b5306622f742cc8bc90942017c31d8f490b262f5a2ccc5991e650fae8f38bc107d60cc45ee43eb87d62f2402f8b610f3e3d2415b847f0a8e2f5a8f3c5810cda43b602d832f0672091c7a48cb1196a0adc8ef423184b616ac3bf8e6f21da15e42c0823123b143b68f08bef0cd643b47e691e523ce166424ec49d0c75479e76c81011e92091c15b866b23ce18ec2c98c12a3cf19b423f83e323d1479613291e49f9b096c5f4423184b60f3401c866d0cd61364273821923ba152c6298573046231bc5ae8b9306ea070409b84971f9943b687683ed23cd47a68ef8ce4a3cf096c5ff805f17d143b612d826523ca2fa280cc26520320f34134866d0cd608642ca90ed0a9547965f9833118354216031812101fe02548939084a3c716542f351e184d21df42d58c0ca3bf164c2f351dd8cda19ac10c83cb0aea152a728c3cd0cda19ac10c8e510a9615e42ca8ec91d5e33228edcd171f0a3312728c56f0ae6476c2c08e5118dd476e3bd8fbb1a3147662bf858118ad475e62f8c871dd62dba8eac5530aa233328e9c06504be025a8e8c05f0699473e14e8ed48dd71bac77551cd80ae0af41a64d49853a35227e3c68706a23f1a8e5c39f03e50d362c0834ca393145475d83b2a38f10dc2ec8600a38b0e744f751c381be10bc36551c18e2e1c748dfc6c31c3a1c4c8dec17d1c591d5628683a904151b6614e86d88a631a5c2428531096e187c3cd875488fb018c01b847ca37714c430f46f9887e1be435b86e69daf3b5c03c51b980d640f28dbc0cd081946d64248345108d3e060108f80a367009403e51b180a201f23cfc58b0f3d3dd632186491b651e4601687911ee946be80689d2a35b0d244ac51ab981e380a8d4c6a51c05469e8808756a34b139426b8472a34714142394175802205d28d0c5011e9a1482679c3a919e5467e0c091129c3f13fc25c8e1e8e9f13f4289874f1c593c462648f1098f71da43618e1d0c1a2bec0578c7a9ddf40347778e009cf70bb473d5133871a145c3b387690ede1ed470e86a70cfe19d41d9862d0c2e0d0c332475d8e9a18743ae506f872207ba74cc3551d313ad6012906e96ff07945bf4ea186a63a821ddc39f0775055e0ab8eb4898b13fc262444b872244ca17ac2f50895062e02f818a9fc301a47f04865a1aa219215ac0690569175604785d4a33b2ab4259897ea31b0e2c8c64eb79d6e14528cdc4b109662ae28ccc959096629328bbc3cd043645da8cbc471063d46561cb8674a3270e540f85191a082380a8c7c8b7095a22c271cc38d1c713c5e1ab8f16a31b40ac0f8501182aa404270acb350c1a0de470a50879f3a2a2a6acc7690a2d34de2ce854a9a4b1b043618e190ed2080408885169a47421c6918d25022634da696c8d3096224a21a7c34f1a5a349408c8d58a02f0bcc80b518b87163afa8c4c4e509ae11da8c3c39503dd460e5698516a2ab08648c14c33874630ca178c44505e138c68aa88d2861f0e841198e31061e0c7a8c2c38b03e1460e10e82aca303410c206517f91a212cc491517d82fe1292808c449202145ee8bd89b505c626c28bdc2e505c227028bcd043064945de2ce85ce9a9f0a7414d8d4e8acb15942b483209e13159c1ef43419e120d028bad175130212c45595175896612b44c1430f87420c3a694c8c7096623c2630cd2918c10c9e3288326a2e70e8c06b83230642086468851718a1210228b7c38d0765459610c91649f7b032400e42f185e23ef28b6c56f0d6140461789010875f0de41b583aea2d71ccc23d4d2d869e04340888d2ca2d323f451b82e31489210e42182df107d335601e8cd4a2cb086c1364d57806e335404c4d41806e0c9a691c10d0212348a083cd5722ca041c6a05167831e444a083c1071a594596085810f1a4536860338039012d355e6ac8d37022a34921a7cd57069e3682889d1131c01458e01c8ef0a2c3075418981daa2b737a48b04d299a5235040898d2c9a53045c08c8d2298c336846308d28994f0b8454548f591ea456a1c1ce4f194e0e0a8b0c9f514020b84476515b946a456c51548f5a2ae23d2601c38d18063cea2e0c0cd0b8137a66f489f105c6239a6f4c2df05ca23a26a6cd4d054237a2365c5170d9608028afc02102261e1a8aecaf70401456e17088faa2b3135409e48f591ea23da8abc2e505c6289a8aac4b3124d)) (q (ReplayFast.packedGroup 6 0x13ac1c084e109b208642a38d17173a15bc5a183350c2200b46358d1f06722f5c1f38d011e863b8458745478a8e15ce1188e6c8a8f0dfc1bb82d704621f2a02ec05d0c7d122e20d8d168127106c5a1405d846219ac02e84ab091615fc049857320b240b4315831517f2154c7648f910efa2e5c0808ed91e462e1c2c48bb31f4a2e4c02f82470f3e0adc23f85470bc22eba2c4c4ab07c20f14336866b09c2139c31684830662127c42c885517263be45d785dd0d75024e245857f00ba12ac118866b09b2139c10c847323aa2c1c66685a90efa3b647918bc515a6115c5cd809315ce3d7418b8cd108fe2f642c44b07891601742a184ab09ce1364239857f160e114c22a8b011762024c7648bdb0efa3b647914b0780ba2b4e25584e709b211cc1188a4c8127018c01c823106de13640e080931d8e048c0fc4ac580ca3fcc090825518751a5e0db869680bb0174604485b88fe0dd202ec05d085a08c4610851f14a213d4289cad30a25168e3438a448b33014c01181b900fd1626080866d0cd621442a5859b0b26314c66485e116c10f56526861d147d072e00580070349017602e885b17f2195c56a8ac503960f542268599182a11645c543d5960e16242a985a30efe39bc1ea4b0795aa2b140e582311626195c2c483c509b2139c6878af50aba181c5838723169e293423d86710a7215bc82d8d0918c6084c34785bb1a1a2d4e2f98d14969f113422c859917512c1e2ae8b5d1eb62ea42268598958b30342c485530b461df476c8763176d216e11884e107c218b4273849f0c6a293a02ecc0900ba122e56a8c0c80bb216c2c482311d921dfc3be8e6f1db21d8c02e8bc1162641a4571405d9842162476487850d5a1df476c876306620174583842d078a17e428f8ac509152c1e1188b13176d122e764877f0aa608c45608af90916193c5804ac58b122dec764405d80ba17cc609405d846234845ef8c7716261e8c64f8b071706017401384ec90b7334c56a8cc1197a2b142c4842d078a08c42fc85f30a3e3314664854f0ef61dfc245864f1999122e2dd86070ee6085410b848b10b50176118805300ba01645b78acd16262d4a595c12122c52c4e01c8f388ce3010c81c466f86de0ddc1dc448b8cde19c42458512961f346c82c8bae95ab08c42b4866d0cd60864428859e8f972fa439bc2bf146d1cd6609842516ad18fe11884eb09b2102c5ce84088b3f16bc2a543ed84620fb4399458f8d720484056446b862608642ba833518c608c4689873280af084c17c809903560f0c1bf84eb06f6139c090812316e62cec0568057003a355c098813d1752001479c845519f50c4e10c85690b1d08c61898e8b04622ffa19ac66d0cd60f3469b424d89ea44ca118c231049a2b5218ec41b15fa165c336841d0bce0b44566424d849a0c4c12e8c0c849b16ac19a8313063a47742cd824d049619b4335857507963be45f7857f0efa3b6418b847f0f0a1ab42cf846b1eba306a2cfc41b182511ae02987350042008c31f817f0b3e02040d581a508d604dc2008ba28b3f0414086859f162e302420081c5174518fe31f8b4b0ec62c4a31fc63f0ec6100467c473580fe01f40d581b903660414089810d08d6167c31fc4011799167e00781a501fa04dc5a7446b961e3aa4589433586260c74336866b0aea0f2c77c825918f232c420d8ca908020ffc593915f195d0c761898259063a0cd4651431d863a0cd601387ca863b167c666831d035606fc0dc81b3197a2e6c5e2846b1d2d0c762cf8ccd0afe014c18e8335062d0c7639b87350d5e1e1403f8b710ef6008c5958cc517360c7411f433588fe167c666831300a618fc5e28b6519a23d7465e8cd7165616ac3c286ad00fe008c5cd831d0669335e7df8b7096cb19ac3bbc59b0c7518fe2428763197a18fc668459f97f241a42a88f7c8b33010c823431397d208c456a831302021df43bb90188827154c7ad43ed86fe0dbc1f64313a0321664189841316ca1dda209c02708250c4e80c83130b3e335c5b2c0510b3240641898bef0f0a1ab47c0877d1db23d247758495056e33245b28b2b014a398419c8bc500d23a9c65c879f1ebe11fc0828f5900fa008c5cd4ea78cda478a730ccc90cda477c6684cd7a0320c4c2cf8b7b804e3f622cfd1d520cd104e2a9866b062a15cc315844d07b23984833431397de014480c85810b32099c7a490bf082633d408c859f062a0c4c68d8baf0aa2008c585c5a71e3a46c22cfc0511e923bac5bd8575079619b4275838109c2136410c859f1a3e18446728fbf1f0202045a1823f1a2e2eb43be8ed90f3e06145eb80691615167e0288f491dd62dec8ee862d0672167c5eb806d16162d0c7df8f809617014411f80a51a2e3a9c5d681370f0a2ebc356802300f9104e80c85ab203216640288eeb217e47742c98cd7092a0adc7df908106723e043be8ed90f3e104c23f83552032166413391e121da2c2c7e691d6a3c32f3c7e68b12a1db099c11884e106ee01a47b88f5921da041468e8c60a1db01f40118bd3174a3f3611f8fcca10301447c08b8119f22d2c08c807d0102008c0d58bb3062608fc6ed8bad0efa3b643cf847f030a2f740348ea899af47742c985951dd62da46748cd7067204645e48fbf00d201447c0807d165e008c0529081173d42fe0288f49217e1e143568f8121da16641bf836f0bda) (ReplayFast.packedGroup 6 0x146e0f2881889b7085410b869488f30e6c7e344598d8a1d1c22e44578a3a22f426d84fd08b222c428d84570ed2145c21684788a3f396457d451b8a3e1da4282851a8a3f147458888bc88b3147445e84db09fa0f2c28f8db71dbe1b0c70e900d08b238b228fc51d117a136c1e683cb08ae115439487b91b6a106c340451d8a0210cc38d451b87960f443618e1d201a38b409f861708f5136e25584fd0f3610b430884db0a3622f428a874f0f421da428286c311621164806451b8a3e146c28e8c211c7d136e21684db0f4222f428f8c1e8f4313f41e583d10a2a1d3c3b486170d86403409f845908f622c2308c6110f3713f41e5871b0a0222f463d85148c231e6c45e851f0c211e6e1cc842d0a321da4361874f0c2e403409f83cb1c3a2bec2e4860d015e217c45890230ffa130445b87819f8a1d9a394c4f508ae356238dc3cf079644ac20585c9015e1b6638d8afa88ab114c22a8e428c230f2c6dd4479879e0f2c1e8850508e6412c20586170b9202bc43c44579c3a1b0c1e58e2d201a185c09f845708f222c22dfc55b0db114fe01885611cce0f6229ac551053e16943bf878d0f36173429a861e839b01940e64485809e1212245ced91f69061e0298025030d121601281b300fd11ae8b2884888a311645ae83050e510fb61cf909c87d7143429242e9823a071c0e881231d163e5425282e90703293c19ac3351af2121c6df4335890a120c6bd4315883a357a189c55b239d0ba66de8d5b083a370a160c03307b108c64b68629208504562cd866481273c8c5e040038006024c602400387da000a05bc3991c962bea049c093000608c44b68733208604541bf836f058205a405b42c186de0dec3148322822b000c8218093046215d4399837f06de139c1df86711ef6074405bd0ad0135024e3e580030aea08c404982e90ce20c4c08a846b000647742bc823119c233745cf8b9d0b1a16440118b2f1902339405b8c56822b0c4c11880030aea0ba4338896d062a024c3e591dd0af21ccc14683cb0cda19ac19a8ce119ce2e7c5ce855100462cbc08a8c810a8e169462b87811df21bec67282e705820adc87b8b68866b08640018575066a2fa40018313043215d419a811509c20f2c26c866d09d60e0430887cb00a216fc82843138462000c04987cb0e660a348ee8af915d62e74189859515922b7c57a8afd022e00b43d042e98126000c2ba83cb0cda13ac1c084e109b208641748aeb15c60cd43088add06622c12174c09300064774174859d17fd0ba608a80930462000c399828d23ba0ba42358cdd1902315c2c680510a7e3392174c11501261f2c00191dd0af208c41f58b9d05d22cbc6408ca518ae008439b8331057e33a42c98ce485d3045400191dd0af208c4399828d0aea0f2c33684eb0702138426c82190c221654403845105d231e465880b7189d0ba62458c4d0b561e043c286fb0d5a0ba41a48b70891701441988c9b0a7e347a1f5c23100061ccc14691dd19c2323c633859500a214fc68b4093800647742ba83cb0cda19ac04985911df208c40018f630e65024e00191dd01261f2c118873307d616342ec8d0887d71f2c00182310e66106c2ec8d1681270fac42a87cb0462014c7df811500fa00840498b9d091504563e58231023204546478b9d16450fae3e5800323ba08c42c983eb00a621646338c4d173a0464228905090b3000c8ee85930f9616fc5f781191f7e46c22dfc0030aea08c40118451173a376c5d583310ce232ba228c0030aea08c40108bd30ce2201a1f5c00323ba164c2ed83c50f9615e4118896d05f21ccc146857515f22b0456f8add160a2e741098ac90662045c57183150ce22c04568860716fa15441f5877f05721e6c3b9861f09f2114420a85bf0e1d215620d8afc8f9717243e54807963e2d2c1988b268f97000c8ee85af0462000c399837f06de0ac4057842d23ba17fc2f28c23135228dc27e839903e218fe82090a88b1319c47bd457399ba106c686456f8836324a2a3c58102322c2a05bc2bf0e6d01767458c668007000c216863e80af0ce460d401fa0523d92001c00300ba007c56a8cdc803f000c1898c8b003e3434118837f06ee15cc2c48c62803f000c1898b531809000e602800300ba19b42a7801f016e32e466485470b2a2b9c2f382b700ae15cc62940b7803e02dc02e8bff0a8e1aec57e45479f3e304a05bc01f180a02dc02e8ce50be633aa05bc01f180a000c2a78231016e009c7368c6b1fb22eb205bc66d0b2a179c15b857317d2015e028834c805b0adc15f8ae915b9007e118801f06fe0ddc2ed85e11d160b5c51b401f80ba2ffa001c05d00ae32e46708231173a2cbc2fb8cdd190217b4672800315d645b41468f850f021bec1608b2b16d1000e1188b9d165e17dc66e8c810226000c7c285ed19c9000e2a98231173a2cbc016877f0f0a39bc35a86ad003e0f645b8807d051a11340d58003009e02dc5e481ed0292201c5cf4057846219b43358219079a0c4c2a38cc11a122e742b78b3b066a152c645802d18c615e42ca8d0d057e1cdc57a803900ce368402b823c8e6f044c02890268a8f151c35dce8b2109151e2a386ba803f08c4879801f1d9d1aee118837f06ee08646628cc918fa15bc19a8c530b130b5c39b45478432151c8ed856f066a39422a3c547191e17e464f45478efe39bc1e682310cda))) (q (q (ReplayFast.packedGroup 6 0xddc08e88a280bb227c45e888f1842000c02e87d70ae60c746c58c31145a17fc138841d0dc62d6a18ec003110e28b413885ab0efe3a743b0802515de0c74575488799de342457a8cdd0232156c0c345738fae22f420385eb110e15cc67748878796221c001866b10d628b42e782710af2092c7cb8a5b0efe178474e90551685221e00188a68faf000c3eb84070bd6221c453cd8b1862106c620488785362cec5998ac915e62cba3ebc003114e22c408c87d7187a34245818ce08faf0f2c458811910e60104001829d187230c42a78f290afe014c3c3877d0f0a106c01186ad110e10745c7808116b602943718271109a122c7118bba8dc719b42cb82d10bcd017644f888f1842000c37187d71162017461c829d1a1122c60018ad9053a2be202ecc21111e227c37187d7114e000c4588c3d0aaa00942a3805c9163000c2a7829d1d1630948e685ff20da2d6a453cbf119e11f5e00188a70fae362c5778555004a1d8474e877f0b4a15f445847d78dc61f5c83685fe8faf22f437188c11d162b34001837f06ee09c416a87d715b9230608c89090bfe41b409648a78dc6000c3368c3919de342457a855b0232009476a86db0f1e1bec17382b71eca478c68648738006229c4398c3c914f0a7414d8b3e8dc722f4001866b080e17ac8bb82710dc6229c6c58aef166633d462d8113057e2b3a453c8a7000630946359049163d229e0018581145a229c56c8c4116360afc0108736914f155414d88a715911b8e0018c3919de2bd459d8d0d18c6046414d86e2917b000c1bf836f0556101c5c9489f911e227c60648b18c8e33e244fc89f18422fe42f58c13116222de0018be4916315ec7f348a7804a151a451c09522963c4a44fc4d909d6102244bc55900660a747fe488f8cb63082439c29f1635015e02b8bd710e62f522b7c56f1909221e0018c41053a345a439c2bf053a289a428c0331cde3a74160861d045120ce0918fa0904728dc1e689ea903f0e2c27b81f10d863494605481986962dea409c37906d60c7a405c0470e6640547fc47e3879602f47de47b7879603143db451b817605ca22bc4570a3629542588a528a3712cc2578a5688af256c4af84ad12b9102e8ba8ab5156e12bc4c243d18be604a21e6d0a91c2e3b0a1e5c3cd0ece146c45e87e30796115c40c840b116213cc28a8ad50956202a1e6c457079a0f2c28d88bd0f6a19fc3168e1907a238040bf8fed0402078434088b71032121c244840b116213cc2118fd687a30f4441948078ece1dbc353838d164a0eca3fec2e518fd0f461e887e3100e0f2a3fbc42f1d7d0f461e587f707a2146c45e881f15aa1d9c3da845710451fde1e5888f09560f2c28d88bd07a213d428a87670ed21ed470e87f711821d3484b88968fef3fac1e547e989e61f3e2568c928a2713cc28947c58a2e0b143b343cb979a115c40c87c509560f2c4398baf0f890f2e30b87fd079613d479d8b530f650f2e3e284ab08ae21443fb8813096212cc45388a320fe21cc4438617072613d433a87b10e26145c1e588510f9d1f163e287e390a2227a3e2c3cb0fc61fcc3e247e38fc61fa41728b7c8fd31fa43f9c4f515a11f8e668876f0d4e1fcc58387e28fe71da43b78e1d0d4e2dbc27a838d1e7619dc1d986170b920d1439587f299a313d428a4b7d89ea2df2666cc3f0ecd332627b85151d763b72660cfcb0ed132e607983ab1cf932c61c3834b0765328e2f08eb6993f0eac8454c9b8a1e1842568cb6f0a290f2e1e58ad0992718d456b48518d0e3c3c42843bb8d0e0eea460d0971181322e34f867698f713d463bc42f0a2d314e150829b1be51e462ac8790989b1a1c30047358e6a2ffa61dc6871fa1308e2f080e108552fc60018d8b053a32125c9c37f17252f7e342852697a7080408883b4979b146c45e4bc589862b025e0c4c915812ebe45884b30ff92eb634383ec975302448734ba3847a0ab2308c0f30c212e767298680973702bc0954b9380060ab25c3c395053e07c25c1c00306fe0dbc15648738a0e21ca5bec38d1d792dee57b8aec96e313dc8c5481f89ee13cc40f4b6f8ede2d4e3538b06965713d479d47cf885e1f3a42ac629098e2fc2205c163098e2caa1e8c3cd07a213042878854879f18746b843cb879e0f2c2848437019a102a403c4c7100d2d3e1cd83511f152cae1e583d122a12c9e28490fe96270e3486c4b0f8726391a585ce4903dd2c1e1c689c895bf0ea4847488f900e42f444f4823a12e208a403cadf111e2b041e583d1117a115c4058819100e13d456a88b115d31da4573ce1d0e992b7e7f58ad095ab463c28a480b90162b0445e480b90162b541a2888e95ab0e341e683d115a9202e1c683cd07a2202c56ac3b30e2a38643da867f0c5a3cbc252817f1c0220ca405c4f5071a115c40586770b920d5c1e783cb1032058478f8833164a1d9c28b842d22e1202e3d487b30d4e0ecc3da83cd07a22c9433f862d093e3cbc2698e3310152b4e134823c95a3115c40c4ac18d0a21e6219852890b30ea482e4855832e1282403c16322a11f2e1af80948a4b143428185248f430a74274479b8756449a3a7c4d31c091d1614d8d508e531d1422e471b89823cba308c3ab1c41147620d8dde8a37115c28d85031031146e21986851b920f346e0851d08ae146c1e783d109de1434419841d08362f1a28ec6851841) (ReplayFast.packedGroup 6 0x114c215857f1e5201143bf877d0f0a3a7476c86ad044e3c8c5f983cb04360c0c75a8b4717b62c0403781370382007428d809484e7000c1bd836f005a0c8400a85a10cca18b41398b9314c909ce610829d0d0e2a6c835867e812700cc00a802d000613ac27084d909ce30d4655855507723364794877f1d3a3b2c5d284711a0611ac817822500562c2420380928067015c00a802d006632f47458003186a15543358cd917223ca417c846b0efe39bc74e82c109d21134315856b012733f414e8c86806700540168c21077222dc5fc8033194a15fc2aa85431e523e44571877f0efa2e5c1ea8ed9012500ce2aa829904fa163c2a18ce7080600cc2aa866b1cde3a7416084e90452113417c862b0ad609cc670458f8aaa2bac794849d8efe39bc5b1427d84fa2ffa201c77f228218f4674427da0060a642aa866b0afe2e4479482f90efe1df47378ed905823c8c2268403176218f4315856b04f9100e5db83d5826e070401b840287733a2c02b427d97562e545d9857d112d09ce14e8c8080af00542d0802d00060ee4139836f09b20dec273884b109e127419085730cca28fc31680570726163c1ea861908e622f4516827d000630ac5718c4f004a0a742a38caf07fe32a213ec00306060bf45618ad9184a160402890670ef21dfc33d87730f8209f4388458f8ae6000c6598b011886340c637802520ce3c745cc449d802a16840168003077209cc24e8a45005a00542d08003077209cc30b8bf3235a0d140ee8a3f027e058472189a8893b00b433743b986ee00b41b783b9000600542d0826f148a163c23e849c8b1f0e34016800306de13641bd831f1c0a28fc4d4842b09fa185c79d87b30ac71a9c271c345076511ae65583031a05114e6738303194900566068c21002a19643358c21005a138c32680030cda0dfc1b784d909ce163c23585670ac611cc156859f190e325c02b8c7d08a62a8a2cfc4e709b211cc00185a30b3e0f5462145a389ce136423983d51965167e516829d19fa331414c8d1888d719ac336858f09c6000c1bf836f06ee17bc2cf90d50bea1a1c15685a3108611aa2d1d1b518f1167e1e5866b0cda167a2c7c3cb22ca3eda271c00306de0dec2714015981a00b4610800306de0dec00a84e38c9a0c8200acc21181a005432c80630c9a0dbc26c84e70b1e159c01d83df09c611da2c7c4eb09b217d42fd8408802b3084016858f0c8600522c7c659184115be1a48c5489c7070479585c10129015e0018c7918520c0c64b40158796139c27084a30f2e0ddc105836f0772000c336837f0cd617bc2fa85fb0b6a16e42d78c71055a3ddc2a580150032040c2d680570ade320202bc057236a313a215c003085630ac6218305171d10ae7728303060e2e5a1f7c00310e630a459182a1191d0b5e03282631edd08462c882631eed07460018c4506022eca02ecb6b0e4a1bda016c02d111e3032016cc2103a22fbc001888f005a01dc138805d0be60dfc1bb82d7146e08442d1434d80a246ca108c36f05be28b42fc8b92805b07445f7805d111e308410886bb000619443238573005a138c1f78b4b18e60d3462243ef8d7615cc1bf837705ae000c2be85a50efe10ac74e83ef184910ae2be837f06de000c15580670ae61aec3bf877d1d3a040419c85f910e610ac2c790551daa2d0c0008f488b1f084c0018c4118860afc2dd860710c61dca271c06716ce0d7c419442b80062f5461e81c720aa20cc59f402d8ae60dfc1bb82d700062b741388b0515fa2c041098581005a181c2d288450efe1dcc2fc85bb15f108465f781d100ba223c61091d9000613841bb84e70ca2191c32e8573093e138c3bf877d1d3a040476c8211160a31cc6228d0519d23bac5b090551e462e0415b8b4b17ba048468e80f88423139c270849f0422139c270849f0006138c3bf877d1d3a04042158c3118ae41547758339165e2da45e48123006a01840e3809488573b6408087630856317c8eb8bcf0242071c7f0442b8006120c7a88a4f0f3e012c1af8c2510660fbe82a8b1e8423000c1388aeb15e2120c52741d197de0174216888f1842000c32381d11d16163c56c8b0515d608442aa857d078a194432e8f2916022bc43bf877d0c0e120c76c877307c601642ee83ef0855163e7458c210c8e19740018be518362ffc60485551eba3d2c8a041d18c8e097c0e6858f0d72026c0e88c1b18122e2c5fc857d1f211ae612f80650d720dfc1bb81210dc63bd417446e38be60b6a2c7c3cb04be0734032821b06fe13ac1bb837b09ce00ec7f78ac50b1e3f4a2d5d1110e2d15ce00185550aa2310a271d0670b5215f4639405d80ba2fba1a6d0550b023a8a02ec88f113e01742038c210bd60ba218ec4fd23190ba645b8c13181a412458b405d913e017401d84eb09b2138c1a6831d04be474c04c82e9081d0d3601d84e106ee452c04a8e2109d6136408e840e863b223c44f88b7117a0dfc1bb831d056e0b5c16a85db01b641b41a6829d1a123384633855523a10d365e389f6863b223c44f805d116e138c01d88bd063a0d342b9900f0b560af420e8a5b053a33822d5c41d18ad0d36807834c863b13ac26c831d081d0d365b98b5f16ee2da42aa829d00be0d341e689f689c7223c02e88b706fe13841bb806500c6018410782d51046021c5ab85730222138a2b9ccef18b615548e6431d89c2)) (q (ReplayFast.packedGroup 6 0x4c04b862b073e003400c810501b20e6c1358725813a17d410c8d431b5e02746c788430c9a219c1818dd886b30e7c1cd800d003608641ac8eff1a8635bc421880e8c570d6c78145498fde053c3ed4545873a17648aa4541828e206a07dc0fb1582130c1e7c00d003605e42a085490c561fe444588ad02960f3a262c5010ee103ee45387d30432211c07d880d0d0a13144518d931b660c0443944c589921a1427e85450026374c7858853098a39a441288570e4a19fc73c84831b8103ee45387d30d0a13242818105002600641f5882501f6037c6b048a9868a223a453c35f10c5228e1af835d109115ce1af85728fa7438c3e9489f8686218a447c613209d0cfe31a833e9113025413848878e9a38d465848738606390a290c4ff098614823ebc61d0fad20460a4814b1021219614d880e90c716e478148518d2a2b92427c3911e09212e74784a4901f219c3f28147101d21160a38d3890870a846c7829b1b450a86150829f1b0920ce0068013012a4592411c83f016a203219fc2ed067d1f5e1a288aa86430b6c19082d48f5b028449547a5814224023b9c2db21aa100a3b2caf71c011d8e12d8f768ec313e4376475d85c6341c62c473587561eb2392c38b0f721efc3e086c30da61a9c0f8820102120ed2390c1830962444a37bc3ab01e6081a2bec3ab0af91b8e16f83b086f738847ed837a8d7711240cd84a28d73005c00884b48d3f12c4588467b882a106c37687b90cf519be7c7800b1da519b61c690d7076919ae1c580b51a16464a31ec4f308db1a7c3a6445f88be11b457645f986ae075a2e8c9d90e29173e1c58b0b1db916b63618e1d1b0d169623b8ae108e5168e2f08eb88b3f0b8c7a9459b9c3238022c7c38709fa3c122bec50d0f5a0f2c10545778d8638748068e3b0ce915ce04881dc88db1d1c36740f981f2081423683f501f915b62b68ef307f115c6013805119bd15ae14f80b8807b029401e83ca8a9b3884276c36703f1013602684ec8a9701b474845439dd63bdc348451b9b8e357c0878d3089d713cc28a40058f721efc36186d304024034002860c89d31a1471444e78a0210d429344e1a122130c3d243cb8796388a26cc3cb19e512d61e5917281af0f2c06b438387960e0a24dc3cb19a912661e58d1088d70f2c454445387963a7a215c3cb2269104e1e5872088070f2c66d43ef879632821dcc3cb18d90df61e5837c86f70f2c59b434187962192190c3cb22990c5e1e585d085d30f2c5df42c187962f4215ac3cb2261059e1e5816685530f2c2e74299879639fa13ec3cb177909ce1e582b484a70f2c78041158796152a00ec3cb0039024e748849b09320fe202cc1211de1015e2a891bb1f7500ce08c9052805b00e45694015805a00540198c2117d22fcc19886451835012e27a8c8a802b00542d0802d0006015c13b804b00b2094c2cb8a370bc2304a02cc0150b4200b4001805704ee012c2708377049e01ac107882280af012c00a8e8b0b42019408a805900ae024c78a8734822b019400a8e8b0b42015c049883317fe304c20d8c0481270ba45f7405980ca0244127404b879600cc610864f002a3a2c336866b00b204540258ef901262fba114c43d03a313e43ae404b802a30840198645009600b41b7864f0ae6000c1bd83210b4a1dfc73781d1147e30545fc861d0826214456c41d1984200b41bb836f00060dec019864f06420dfc51f842b08d201141ef853918e1045602c80331842193c1b7806500663dbc016842b00060dec1908a3e81271684001837f06de17ac2f982ad0aee1f5c516405987963084016801500660924335866d0436092c2a5864500ae012c1bf837705b601641e580150cd6086c2d085cf0bfd01662d0800304ee193c2b9836f09b204847b4842b1c0a17e42d2857717861dfc01d8e9d1e420fbc1128be480af3a2c83c8c210be62ffc602841d16ad012e2be857b1a3d00ce02b8e8b0796024c0198057043600542d0802d000619b4275866b09c2136427381151e8a15fc0e8822904e6166c2a587650a9a10ac79480450efa3b64791831707c62eec56c804b00b23e3409b81c116b6336c74242738796139c275800309c213647a281d1043619b4335849f149e19942b88ef90a96310412582a88453015c049811509ce13ac00184e109b23d140e8802d002a00cc2d0836f06f608a4316849f154a465c33242298796015c049811509ce13ac00184e109b23d140e880150afe0f14016803304360904336866b06de0dec622859b0a961d942a6856d06423ca461e8889154a1df4250817f1f1a2f0c53283410b960bbc34741d1800611fc2418b65188904561e5802d002a015c019821b000619b4335836f09c20dec2738555022a15c4238854b063e15e42cd85a9093e1dfc74e81d1154a08a40178635176507461e580150aaa00b402b866b0cda086c01981150ae2152c2bc85a90f063a4c3be8ed90efe3a74001837b06de11c418f862b089a139c270859b093e185c04981d104e63d442418001149e12d43b0824b09ea46545488c3f0f5109ce6528301173d07460e88cb4822b0f2c00a802d00ae00cc10d85a10cda19ac139856d022a152a139c02d002a155402b85a104e632bc6708d190afe3ca4181877f0efa3a7476c8665045200041f1847f16c909ce001837b06de00b419080150aaa015c049803304e6) (ReplayFast.packedGroup 6 0x62c69885871596351401a811d1fce20946ea452d831634c40738dbf048f019c7748e9b1ba9062e1238dd5004a039c6df818b092b40c46af418b821a062a123c2471b72158401280510b02225c3c485471bb6377c2f68dc6848f01440738dbf048e375424a8f491dd6377c8368d5e892b00943728e9d09174154189834d9a8a101c6ed4247804a01441a68d5f057a013435586a91d3a040418982471bb614b4203901f1a890d36073826ba06236fa113c32f0cbe36c20c5c2bd03160c4c6ed82271baa17a44118dde844f160424a8101108d071e32f8dd083171b7c356804c824717c46e3411f8ca63782073c11f00be0d34698883b1b8e039c6dc83ff0802376c6a2822703161b5a073c11f069a34c441d8dc702460f8441580e71b6209ac0e3809a869b0d342458dc6869b009408f841b0232377c1a686ab1d3a1be2245c025023e122c36b8849862621162fb8dda8917017c0c5c1011e9217c46ef411f80be37542aa818b1a6200942a387e5023e371a0c5cdd50b1620ec6e388611baa047e6a285550b16017c60b88451a62009442381010ed612546af82b7023e029407e80691af6122c0c5807e908f15547a748458aaa3f04421c10120423bac6af483b8b1610746af883b1baa155479488610efa40846a2483f88e2378241dc41b1bbe17bc6f246f9862617a46ed41238b16048c0908d451abe0a6c01586f89067106c2128dc70242357a073c8331ae6039c8018de10ca63742419c3d50e62216c3cf48259ef220ac0318ed3012e02546e8826b038220946d8482b905209ac79a8dd1070312941c048299af6209e1978db0904b400c6b9405b80ce08841208f791baa025c04a85550f1209bc0e3805b1af5208e1a68ef7191913b676c879e87a73c8c6bd405d80ba0f4c6a2803d1ae511860dd81b51ae600f46bd43fd8412081c26984ec87ef0f7c1fe83f708c213ba2c4c0271ed90efe1df82650b11206e157881992da1032114c14f0451205609f91a90f6120464378f3a83630e2c38a87171c321b0c70081b103dd203e6298d4a901b10dc8db4719870e1c62402c38710310e6e1cd8ade8ef7153c7b246bb80a23e0235cc3471cf515ee2bd877a8ad3143c35d400b80161ae20e6c25f03990df61b9837c805b15a401645d38ba630b23ffc3991b0d090e10982428ff33f6c6674719868a1c623f7c39116510c3e0b2830e8fd70e1c79e47e5805641f23e4c4c7158d0dfe1ab90b886fb0dfc1be4771850638da2d5cf170e6621522a2c68b1fa115060678eec843b16ac2a285ab043a08643b891551c220e943f287eb10921f242a047eb8432033c15747e59116205410c862a8f93228c43147718bb216aa392ce390e2d18ae1c588a88b5720fc039800d10d115c60158b0d1da9042e1c58b71076a042c67b453f871646aa29bc61b0c3214da262c6170ee10f6630986cc879f10d4262401380260eca15dc4f505760eca150c50b04db1a1459640fba2020ec200dc34500330e34725867480273f1438a400d914e086c00680130432006407d826d106603641aa82a1003600340b982191b26369c6ba88651a8d09b607d821b001a006c10c81050b5605cc1e78d931b36369c6ba880f04da00bc14d829d089a351c6ee84071b7615842b8853f07b234cc6d9872304d604740808dd71dd635821e7c0fb0b56006c00681730c5616e47818343079e141483188b30ff239ec445462b8c9a194478140fb81f616ae1aa886281f703ec2a042a18cb622220bdc4f5057503ee15080fb113220141a588750e4a18ac176817b0f9222141d98beb0b550a8639284f511161fac3f282a122721ecc353889f07651fae1a58ba110d60a8610c80cd054234ec14e8d3c8e7b0bb439e47e1a09a0eca3edc38b205640923e9c20121de1a023e4c87505be22123b8c13f1c3d05ee10d821d075605ea392c3870712219a315c899100a20ec1c38c548beb16e42ff45498b922e822a0c21b001a004c10c85b911110d6625984ea867313d460142bb8e3a1c4c63b426d84da15243ff426d902215044484073a14601ca0cfc4f5232901ce2fa868700e609b485983a70752004c00d819f0fd609c60c08d7c84db0d642fa868709ea01cc1d48013003609b433f8681111642cc0cf839304360bb41388def0672360a138c1e10436086415f82bb1bce35fc38881810f661f9414e867684db17d434387bf0da609c43df86d30f720784176911104d917d6343835909ea01cc1d383a904360864413882b10520e5c176827b0bea1ea433b85e10d021ee48888c47053a32722fac7b50e121a0464e82bf18e9147e888836f8f7242a21acc0fb0d0e3c3c42e4271a16607fc3f7426d83fe42cc3f2407380e60dbc858407380e61a1c858809d073e0e6c1ad90b3107e006c00681730432203442387e1028e359414e8d6282f703cc16a407380e6393c0bd826d04e2003400990bd013109c61cf839b06b6086c006821d04320064781809d0e4a19342fa80d9023a368c6d78d8f1b2e376416a8d5d06060af443e426d84360864138835b04d909c61cf83850f92203428f84fd03e202bc21b812e82f701cc727839f0736003400d8019020a0364315817b02e609c4411880d108e21143f042718c560e7c0068019020a036410d821904da09c41ac85f718c105ee3b8821b043205ea3b8c80d193220fa315c105001a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e3c3bf852f0b99017e02d825f1a6200946d280231ba2017c6bd804f036a41dc2df834c80bf086c022813716b2070c03781a5003a143c02f84651d16127a02fc04516fe3b1a02dc0e71b32016c698808100be19746f2405f804601146e8805f1af639b45ac905b00de14e47ac83df0a1e119421f4081835614cc7368dbe80bf06d44ac405b8046073402cc0e71b31011e2ba86708047008c6d240339d163662017c77f0af5008e0198dbf00b2020c6e8805f08fe008c0178d910aea011c6b9904300b611341df8db1037a020425b825b0ea613b46cc408380be11fc0198dbf0106357c0118061005e36442ba804700b237547a08ee3097a378404c855104b636647948f4b0f3d017e02c8dd50046017c7a08de10aa200cc6df857f0b4e00bc6c885750046017c771844d0106357c03080471ae61dfc3be86bd014608f404c80971f260be40d5811d1af63514099802902a1028e02c8dd50046017c7a08de1005e36442ba8ee3089a00cc6df857f0106357c6b98c191836099412d8db11b320c1419788431af635140e485350346376c102856c80bf00cc6df80591baa37442bf8023005e36442ba80470432020c6af8d73182e306460d9043089a141402d8477077e185c6d881bd0d2e35ec040825b1b32017c3bc8ddf01462d14704811301f225cc4bd893b05720e4417d87aa81f3018404880f88227188417440a39d56410a040ceab0479016e0178d91208611340198dbf00b237546e880831abe008c0308575008e118c6f085510cca0994805823d013235ec17c81ab0a6100ce011802f1b2215d40418d5f00b237546b9906d094e377c0198fa71ba2113423f8441077e36c40de8e951d5d00ce2ba83e90b3a36642538061008e016c2a58099092e099441440238106357c02c8d731a62008c01980a31b7e36646988dd51e6602042ca8dde814734c40198d9900a201646ea8d730046028c6e3811920a1028e02c8dd51ae6008c1ff8ddb0f0e044c05140818b02014415f87890e6e153c1a6403380b237546b980230066376c0408dbf0f0e04640898dc7014710046a2408181062e346af4033805e36440418d5f00b237546b980811bbe1e8c12c8db1037217b40198dc6810301646ea8fbf005e36446b981230232106c0408dbf037241146d8402f8106357c02c8d73005e00d46cc8dd509163a743bf8b8d026236fa041c0831b2200d46cc8d73005e028c6ed83131d3a1dfc02c8dd5012604c62aa8f288147020c6c880591baa15542038d450212027c14d857081273a2c6df408380b237546b980a30052008c6a28d310106366477581010efa024c6df841d0802371a051c0a31a6204c4041c25b00ca39b40414131814634c402c8dd51b323bac37281010d6a1df40498dbf083a371c1ff84011bb63514084809f0ad5024e02c8dd50aea011c60c8c1b094e0fa403385951bbe04c40c3857b0126376a0c3cdb11b320cbc6bd413180ce0994805823b047a36841788253062242b2051c0591baa35cc0868131037206b46d88d7b0146366477586e90d5a46c2051c259208a01bc041c0831b7e165c05141318a8636640868e8b1b7e1e1c20e8ddb02470ffc6e340599ae601646af8da5024636fc7bc8d310046043481b8d99006a36440238e9b208601c42268d7b035a04cc19786fd1b621aac13386bd1f1232fa091c0591abe048c0548dc68247016418a41218f1e1e72054c5f1014710946ef40599ae60164034806100da01ac6bd8d311b7e3664011836d044e374202cc05900f3374432c8de480b33a6c6df8da500b2364403c8d31183240f46cc8d730376008c02884ab182e306c1b6872f1af611fc240807f0d5204046468ddf0246014403f86a902022d8415b8f71040a080c2f482b9078a084c02380db085a1054054826703ba06947f08131025e1a4c05783fb01461fe4278870e815304045b082b7200e32fc1d081211ebe34740544121874204bc07582a5070501e6255804704d202640168ef120860d5c7bc8dbf1066377c2f786290cc501666b980e71b3236940c38dc7080240c46a28dbf0242374403c8d3104c600ec02c4079853600bc08981bb00a62ee403c8de10d563a745b686551b61048614d802f07e234c408980531ff609846d881211081061e6b980e71b3236940178567030e071c6e883f11a6204647fd82611b62048418082bd08ce0f7c0208d450536088c36d86df0d6e1ab476b42bd9ae636c41808d31044237841928bb9119e014c0e98f611b7d071e6b980e71b32061c6d281c71a62098c7f741c7895601dc08c81bb11fa234c13081dc830f061c6e88da5038e34c41318f790f4614746df41c7820a10b40178077037604bc04084070d56376c74e8312830f04142168da507e234c40978407206e376c6df855b053a061a0c5c1c71b6104860df81b91ba23d5c6b940e7806a369202dc4bd0a9500d60738dbf031634c47bc8dd50242357c8368ddf057e00d4082811d159e351201ac0351b72062c69880e71b7e04846af906d1bbe00ec02d4121831634c40738dbf006a36e47bc8dd50242371c15e8eeb15fe04443738d450df6101c173852d853a376a090c18b1a62039c6df8f791baa16042aa81210dd6357a090c18b1a62039c6df80351b723de401d80670442090402c81210f9609ba01ac52d1abe039c6df803520da377a01ac52d1abe) (ReplayFast.packedGroup 6 0x1662e4899e80af07cc0fa836709a6082a029c4831be101461c38ebe809f17dc156400d809e226c426821d051a0032027c073051a0872026c3a30b81011e28584bf04d900d627a90af0e9900ce286843317bd00c627a866c805b110425c84a280570e342b740278a0e0a64831402384ea00e413740218e9e082a000c0211b7200046988027004637547ec80211b72008c6ea85531e5216a46df80231baa16040194001805a00046cc806500623dbc6b9802b1b7e008c6ea80211b721afc3bf8e6f16ba37843278de4806300ac6df80011b32096c6c880231baa00846dc849d0d7d00b60118dd5005636fc2bf80011b3200846dc8dd1005a096c12f8d911b62400c35f8d730efe1df41ea8ed907a500b66e880231baa00ac6df857f004236e41c0847d1f2235ca015c033000336940008dbf004637542c080211b72154c794877d1e7e210c6a240019b4a00ac0008d5e805700841238db8800336940118dd50b0200846dc855320da377c3c480011fc900960e4866e8047008c6cc805f004a374432f802b1a6200946e8901b1af600b46b98133004236e40188db1035e114408f402d805634c40128dd1203635ec01180691b3100960118d99005634c47bc8dbf0b1600b417c80211b7200940318d7b1e461cc435e8f6b00d235ca012c02b1a6200b45a48039004a00846dc8097013209f442a89a908aa2932012c02b1a62008c0128d98805700ac6d880211b72008c6cc8035008e35cc0dd80510b12020a023c02b1b62008c6cc903b00bd00d60c5802b8046366402880211b72009c0158d91006a1b943748e6f0d5a2e6403f8dd1035606e40d98d731af604dc3708de10aba0f5a01ac0231b3201440108db9004e00d4391872d1db21abc5cc807f00fa37440d581b3020a011c6bd8f611b7e1e7c23f8fe0808f357c0868da4806b008c6cc80351bb617a46ef8c8d1b4900d60108db9004e15641eb402b80b2008e0158d73004236e4011825d1b2215841318d31004e09846d88da5043600d46df80530fca351402686ab1d3a0c4c0238ddb1b8e17a428e404d804236e4013804d090a015a023c0211b72008c12e8d911b4a098c6988027109100d602386ab1cde008c12e80351b21011e0108db90046098c69880271b4a013424a402b804236e401182631a62009c1308db11b4a09746c881b903421b7c35686911abe166413540238056402469880211b72008c6b980311b4a2fb46af80470e5a1abc3484047808e21148048d31004635cc0108db90ab23ffc6e8865316ba3782023d0091a6200846dc80231ae6013c0238db1058e36448dc90090101013e6e38d3102323692023d0091a623ac46bd804f004236e401580231ae600c403d86ab1cde2d74041402ba01234c40118d73037206b46d88eb11af5008e2c880231eee34c2011c02b004236e403b8027004635ec02780471b2240ec81e90591b6201ac6f081b30a36157403d8fe30d55011e0118d7b008e016c6d84047890a1aac737803580422d8c6dc4023804611fc2c8806f006a39e46df403580de40f46c88eb11b6200846dc802b1b8e086c029805d006a357a015c079012634c4011847f1cee17dc6ed821b066a3ac40378db1207a00ac0df8d911abe1c9c0234093804611fc16b87971ba211f419a40838caa378202dc65b1bc900d66e3810f01b601dc02d4023a012008c01a80818a36016e09688fc806b008c6af802b8152024a011d0091a6200846dc806b0f4640f46d28ddf1b22008c6e390310bee36fc6ed80530b0a1e8476d83e280471e8c6ef841b012500860108d310056375401182111b31008e6d28023005637540108d3100b611f46bd80351b2201a681d882680b700ac6ea80211a620096134805e804300ac6ea805b1af600848198dbe8043008c0158dd5004a364481d8db11832011402d8d7b170a366409b8f571ba206fc10c8c1b0102357c034803d0796351405580210e5e11fc0d4820508de410a040c0251b2200ac6ea802300b635ec5c28d991eae374481d8db1037e36943b5810d20f61ba202dc023005637547ab8dd1004a364481d8db1037e01dc0bf81db00b6129419a832f1b3209744ae405b804600ac6ea80251b2240ec6d89037065e3662012c02b1baa00946df903700b10096011802b1baa3d5c6e88053004a016c6bd81b500fe1aac3548e9d1db23c8c2c28ddf0df2369202dc0e71b32008c0158dd51eae37447588db1107e157c0128eb50606417a02bcd7b007a357a023c03d1a8900ae011804508e237842a8804700b600ac69880811b2200948178e9d0efe015c86d8ddb0af6377c794869d1b7d015e0408d91008e008c2388de1005634c4012902f1d3a1dfc36e87950606113402b4081804611c402383430b42410c23486648057016c011804500ca00ac6c885752086096c11e8169013100ae02d8047004611c46f085510102008c2388de1060640bc112802b1a8a101c2968da481033a743bf8f7f0125016e6cc802300b611a4821805f81ce364202dc0470686168401184710cc9011e01184711bc215446d8805b1b2208648218047089a11a413282591ba236946988d9900a2419c3c4877d0f061e146ef81011d261ab477586bb1abe3514836803d08c20cd425b405b9b62008c2388de10aa2011402d80e71b32097c6d28d31004a017c23490db1bb60c4c14e86db1d3a)) (q (ReplayFast.packedGroup 6 0xd9c1d582a5039a01b407e80a503f21354797862d0cfe1ee43df8e1d0e261d3463d87cc839b0f241e283c7094a18b433f87b917f61d820afc4ab02be38cc26984d5106213d41e483c703c21bb43dc86cd1671057e0af81e11061057e27a83c9078e1c343d4874d111904360b0901121ea04040cc808503a9015e02b912902be054c13540ab8bc24382032c0810956019405584b3115d02ae27a83c9078e02ac0f0870d0dda1d9c3dc86cd04be145a055c0ab053a20c2055c4410a0e13d41e483c701561c5438b87b50e1a387433f83610cea18b430b847702da20c4220850f2286029c5d3807681572d444468cb11139029e28784410a0e07941048e210a9a01dc1bb80a680cb020405587c31c1217041b187e706ce0e141d187f50fe204343ef850f19363f6c71087ed00ca0d1416f8b0f1001043627a83c9078e078438687150f5245bc3ab819f0cee0bf41498f9a815712ac27a83c9078e10bc28b87670e1a307460085fb0d0e09343fa4081839a205c15a84f5116a02ac15c808103ea1f7a040c2b909ea143c16087f5075204347ed8801040602043f842c187920f141e38fd715ae07246038bfb0666125c5da42b989ea0f241e38fd70982301a02bc197224e44a402b837106ce03bc7029159020102ae45a84f507920f1c0fa82c11fae0ae40558830857304fc15c83c317ea301c23488ae85831fcc44e42bd886e04a215cc3c3079213cc39484ea856b068445d40ab8a1e0f0c1e288590752472c052820b015601046db84971b690aa601e820a854b065c26081610bf10a76287810c853711240cd81591f5909ce13583fc839b18d40e6418783f20d9c13582070a9a06540c3809284d703bc075801c848f0b9465b8c7e84473a341034213875601fc103420389f2091a0fac3c9078e07847eb41cd87920f1413941c9871a47220e3c387069647220c3c4df030d070e0778064821b0e7c1d4810c8343070c10181c703be13ec0e681a10e960724418875502fe07d20e6c2030386071c27d81df034209aa0e3c8170392151441881c906c6088c0e681e1038e1f52101c1c3008e084c41084f9008e07242a2883703c2140c7d8813f0406070c1e183c9078e1d043a3845d095621e2109c203039a07240e18047078a0f1c0ef84fb03421cec214842701b6176c2f08883074e3a0484e42038d1207220e6c1c309f20724344842d0a02149c28681cd0a4e143429484ab0392070c1e183c9078a3c4410182131f6204fc22e87430e920a6a109c8090fba0784109420383be080a0e6c42d0392011c41b81cd0539080e31a8202853b3c4440141c983922272139c48d0d42440a111c4f90385084e0c1821284070f241e28222838707240e18bc51141070e1398689038614342a290911039070e41887a70866080c14e81830d1214a425584c303861d4435086350e0e1eec341833f0bc2224c23c8880853b1a24885880084071a241398047104222fc2a284c3106e14a4216820321761f62139c29d0f4e09ca14ec273115e1a2426190910a1a42ec27e81df1062011c1e483c70dda1b3460887d915da1f0a139c1c904e6228214dc63509190a66342811884e70724130882d008e072445281df07920f1c27e86ed04d71b345fb4261898609820e6c1810399071e1e483c5078e037c0e3425f8d02107c10042258a0643f2109c3c9078a084a10ecfeb16a22002032c0eb00ca2c9a10dce1d0d8640342628e2c805b142c016421980e600741ee84748393086c87181c880b744ec02d41c9843610e410e8501221a084412f81c9044a113410c4225842210e4280910d043a072487288348393089427e81c884bf12ac868421da1ca140c21c80cd164e1a1488784e6843714040198ac1097e2b0425584c9043a1f0c3e3821b0fb1087656084c3099222d425583c9078e087441881e104361d84366825e84cf0734131c4870cfd0986286826c84bf30443ef425d8d4e3b72087c3a51c0e02fc70280d1021d091e1e183c90e9a187422d42279e5e128431c8f328407037c10142259042086c3ee42238342415a10cc80904321f7a10ec835095608742648800843b086c25f88be8437070c1e08aec843320d41e183c909f6052422c9024842706843a5848e842314040194203878a0f1c368820083eb0f241e28635092507360f083c9078e134436a8e0083930e340f083c9078e1bb43dc86cd0e2e19fc70083330765071e351870e83870f241e28183091d06fe3d288fb09ea04dc51a41bb80fe083a0dccc3302de0e8c86682a5063d06d613d838910a106ce09b84cd184506b61158ed083430f1c1e486ec83171d343d8871306b1061e0808fc90159059e6a7880e82a31544663414b852e0a4c60781f0826f10bc2d14133a38a1da2098c5d91cc9048e1c48ebe823f1eb4553411989920faa08ac115023224ec0a789868233051c0a589da822b27344bd81491545044e30a802789aa434a006c00d004d00f6006803c821f00342be410d801a0dea080c00d0f6d03e600687e281cf00341e540ab801a1362054c00d0935028e0068498812f00342354093801a114a041c00d08550206006841280ff0034201407d801a0c5a03dc00d05d101e600682c080ef003415a4073801a059a034c00d05510196006829880bf0034139405d801a045200ec00d0039016e280852309be2c5406690dd079d) (ReplayFast.packedGroup 6 0x54c010428180ca24a415a828105c6382452f42819252019415a8e0914e1042e085881e84db172472e406580ca2f0401940b18a1a09b2032c929059a0f5c0328a2501422aac1c68c4b182101961eb82cd07c600cc49488c3071a0adc050875715561c5438b87b50d863874340874d0bbe177455f830313ca077c27e866b0c1a403471680b105fe01941408708860707dc7b3836902ae44ec18143e387ae0b347a98a9887af0b341e5892887ab0e948a743d3885a103a083c1071ec90f3e507861d14410f2e1c6817b07690eee1ae83ba859b00cc85e82cc878f0e7c1e343c9873a0f1e1ae8efc859b2adc1668033125206841bdc361142d068627a83ab085e31dc3b48e1d06f629c488e919513ae185c7f58a9f0e9a2acc26381631ece36ac22281a086f7387436183ab0ee217640c089d70c2627bc54f900d1c5a0a9c1b48f0b027e185c55984c710be055c7bd83db07ba01fc221807b1cf90db63618e14866f42f4019431186da2ada166c033217a0dec55b42b98bb20946342903e806726241288033059a0ae449482e518fe1c5470c8c1114390ae61c682b8859b084409942b98ade27ea128c2510bb600cc1c6831084a304cc21985d90d0a1802121c55701bb187c3ca80dc821f140c08741078f1e041a032c0650a6d0016032800483fb019412141a380ca1a6a098c0650d19041e032875881bb01943ad403f80ca1a3a019c133125200cc4c1803f05720bec49e894f18221b34361860d17c602bc098896a807f00cc4c1813312ea24a417d894f01ba041c49e82010d9a1b0c5f1803f12d5041e2a2894f03c203742f08e0912d60e5c13d82e11c4e41cc16686f50da60cdc0fe403380662abc099868b020e10cc1e182fb1252277423c81a30d823864608908d13d9068e27e8b7517c629a2083c13313ba0bec49484fd007e287406f82010d9a1b0c5ba8be3166240345348a79027e18a418384c309ba3dea01fc43305f61a2c28080ff073a17643008605034616342dc85e707ca094404d85c51bfe01d408382ad01aa030c01f904305e200721e2c4f90c3a19e21e1c479074e0e742ec828302623b3469f860483d3192c04e41818756079c2ec83a1050616f480a8c5d1706035403d81e90ee500ce099892900662abc15c80ff143a037c0d181811aa509a61348604806700cc09943c189fa2dd2099c13315790efe1a58a4087071dc4538438180fe19ca1bdc36d1251048e1728122866739ac63d4133931204cc4948333155d0dde2dc8eaa86db13d409b8a8a86672dbc63d413382661a1c199809c862b27bc138c76918f504ce18a827112520ddc1b6911f18f604cc4b54377862a09c461d8929085e11e427a85170ed21b0c1bb911d08964714534437789ea145c3b48e1d08f227441c986770b921a1c75c85db0bfa16e44d6431584e224a418a81b312e90db661d893c862b0c541d48ecd149d0c563438fd112522d3c217892909ea145c3b486c3062a2f8c2258a68862b13d44948137138d0b763bb82dc836710bc0d9427184e20c544c78a2500562ada090cf650242187a18ac92904e20c541b0c42f069b13d43e24315942e253c1a689ed09ea0c54704899c862b0e344278a0f04560c521a6c4f513f60cee172842f02450c7e0bd8c2e8213042408b86ca856b0b946534271925209c415a831f175a279218fca25131e0284555814719da3bba15ac929153228940508aab07260c7c62c4271943a24a419d8271056a2eb449e42b589ea26f44b58be31a4a0ad219dc33b069a0f344ba434d867609c634381a304e10cee343809d06b627b218fca2503c2263c0d18ced068e0bb418f8d8106670d6c52b424fa1ee093c0378fae865f0eac39a820b032201fa18fc6cd0d9e1a54382833a835b16e40d68666862f140c14c40338a0600ca18ac349111d09b6264826c86271784188c34921c10c1e261826c85f714042198ada827304e417d4303842603040494301871242a416f8e0c85fb13d402580591d6d0bee03781a485b701ec16d42e98c2e3dea173ce6322210a760f0829c85af185c33242c789fa1b043d48b8715f50b061c383b50e2a1ed43408e190402107c76042b98d160fb215ac6871b4d0aa670c87b504bd0a7670c87b5214e1c22133c50501f20f746aa422381b644a20f7c22b21d501960f78065056a13dc1e483c703be1c2c3d882230d9244bc3b488af073246f20f7c2b500ca13dc1e483c7225e1da428b842d03be3f5c255870b0f62088c364829d03de07c409f80af04cd0a761cc806484cf38b433b86170b923d52111c065056a13dc0ef83c9078e134210ec6390c6e0172107c3a90a1e0aa442c41a1a27603040698093044501960d080651175080e2878077041d07d670d8cb0839b1c94658415f8f02145a032c065102d034e06080d30039020627a838d17a6145a032c08100ca22d425684b102be07d43fd415f916a12c42568203039a087427a815f115e1fec70483c317ea2d145f0816317121f54436888d06020c1c1728b1282bf057c3ea420389ea22d441883c9078e0784850826683eb22bc5a6889c839b1fec0c3cb27019a142489d8153030d057e27a83c9078e1c34052c76718f5019603284f507920f1c05281f71ece3a241b383850c2e449c33a87a90f621c3438981e1019a31ec3e340a580ca020425588af02be065c893912900ae))) (q (q (ReplayFast.packedGroup 6 0x1941eb800881130194004822d06ae02240d688fc81130024116806500860d5c80882ab01fe0e0c0cc81db011223f2021c5d906ae40441d08197225205e48a28165003a030c021422d801201942ec88fd06aa08ac74c85b9045a101413b436d86aa0dda188cdcb1b6e2e446de42ab874208cc06a816505550b4e1d08bfc8263369c60f85bd0c0237242f185e502220fbc1698d6080e3110424f80711e8d042603d85d92346174c80a805d080216bc2ff40b98012143c0f384bb0c5211047bd850523461d7c00a846f079e0422032c06509ee31dc3b4876f0d4e0e2c00483a10766027e1a180818bb20db2032c0091c12019404083a10bb20a0c156822b09ea470c4c8408189ea31dc8e18081132901960048e09030210bc27a8c770ede1a9c0d9806481031dbc3538c2e80cb0ffc58384c1126901560328c76801300244908e090012238448d84f5010223bc181828d0e2a1c5c70c86c31c0208048c28e0300aa027c0a6814301721f4409886b28103002448d8e0901021c5c181408192362384361844b0a1e079c1f488d30882065c28283cf012d002621780811c1200241f5850509ea470c28b87691c3a1b0c25d87ff06210fae27a85170ed2470c70e86c3132e14143ff4311849a16e44c840819c120024040414998ca0eca040c08107f904261fa8077012f12ec02891428013002422084bb0a1e079c04b83ab1c420c4424f8505079e014204bc4bb0882143c0f380150a0a0f3c27783f518a20d9c1b98051228601dc1ee80d5227e11d2028c4bb0c72025a004c42f1c1200241fe84c10bb2014415c80d5055e410c0bb84f5022a35bc6b28d691a721e4475c405189820422004ce09001201441fe400980121764704828d029246746e9802f9b9a17ec2f98dcb1b9e1dec3c6802e829305dc20185fb0499042627a838d02110026704800907d613040bb84071ad6193c32e8dc51b520c1454e89cb029225e21f5c4131c12002489383ea882713d475c85db082a3f721f5d19d07d5002670484f50012130420386591e4a3ae2004ce09082644a43cd82270012139426a85d9049a3c2420444158bb20dcc1b385b90b6a0fc45d14051832e13d41c680511d72145c17185db0ece1dbc3da86a70cfe0ecc31684a51d1610541d58e5a882b0d14540441382ee04546b54227832e143c11340519d7e01441c589cc880f05dc201c1151ae90ffe1268c2f021716e44d141098a2e3afc3b482e30d8625cc4e18b75150102061c6810b01023c2c8e08a0d02120ed2040c9cd01022662085c9db1436042408543fd955a274c1fdcf0b15350fc606a822d10350fb650d84b312950fae0bb81151ad90fa647089271e16246a1c1c38301860072074c0e911c623540a3891c80870ac4157804304a50f8e1158e1087c32c1c1a288ce87af13d425584c10a2a1dbc35387691c3a0e3479d91390766185c2e4872b07ad0f6620f851687af0d24464438387060072193c64f0cba0c8a186c00306190aae1558379064e204a1bdc0bf06f506ee1d581ba879f170c2e940978882025c10e83db23450e0e1298f8686f7034403b433789ae02b2188ce8b20da396a040c74d0f521ec43d98e190e261a9c0404303870e138a0c9c19903250b761f084a4859b0d248e44137826e2a1a15cc50f07563884105819b00fd0ad61a2861d00310a9e22085050f91064e0c9801c84b3064c0a981d682f313042fc4139868e1cf2083c011000e05e2058c13905a901f627b91c280cb1dbc1c38562806701940198929020e01f43d380b1054e132434285b906be096472a86690c4e01ec2198602854f28bc1728a4884b316e41af8e550cd20b7433340b1856a0c4203ec10700661e9c03e8107006624a426486850162382412c828113da304436683d913de10cc2ec82a710164682140c433057109664ce89ad01be16e41af8c908343092404490e680fb24a40328033020e06841af84c90d0a16e43338e5504b2164c03e82518866094212cc43309d1068652482e31471042627a8d2502121832083c33700ca24a4083828104b2068417289bb13f60b3453e4259820e0a04032803312520c0c12c837b13ca28940508aab18221b3470c871507a90dee27a91c3133a27b42178c7b0ed238744f78b2b07420f3c26385b904990c0e4948aaf05c6271c54c8a07059b13f4084881e8503041c03289290502096417289fb06c229f2140c77105010ade3b3883d0edd09661bd8ab6820f01940198929056e0c0c08381a105ca26ec53e887109fa0b320d0cab714e2447c4eb41078756068408389e514ae02845558c271e161a0455f85db1cb6320c73e824101ea01cc3f5862b02fe096c12c8dac820f041c1c1431598f609763b4876f18ca0972083c31509ea0e34146842f18f61d9c3b4876f0f6a38743538b2b2272155c1d98c65112a3ae433f86310bbe177408343d598ca3b7218ac3a106290e0e27a838d135a31ec3b4876f1c3a1a9c59591390766185c2e483450e562742181c2b506060c4652f82e314e10c0e18882e3138e2a6451c84fd18ee1da43b786130d4e08ac76e8c6515050ade032803312520a0415b82e50343068455b42b780660a0415b8929070629f443884f5059b10bc63b87670ed21ed470e8b2b2272155c75c867f0bbe17743038106856f0eac14183a507aa0084109807f012620e471040218322) (ReplayFast.packedGroup 6 0x134c0498209127e074a090c557234e1a04317812085770c7c7a982df1211019631490b6800f001c03288cd05760e343b3876f0f6a1a9c84b83b5069e3f7a15dcc7b119904ce1c682ba80cb0e3427a8349160e2e8400c87150e3a155c3da871321c219fc1ac85830b76181c30f879910fe00fa003c007092a125c1a1833107c20ce45be86170956019409943e185c63fda198c4f5069e425c31a87b90f82469c70e86a705c60f8446441339196254c61785b90e2a2764332406586860e3428882ab05be09ec38a87b5212e19fc099862d06620cb433286630e1201946244497871a13d42888ba1076600642e487150e3a185c3da87130d02425c28b85db02660d3c21690050bfe16d42d785b900ba171c300837906d6196c661449599122c1a248c505067d001e2888495069225bc4678c2f0e2a1ed484b8491000e04ca24ac38d07661c5438e87b50e2613d48548c77121d12461808962891710dc06785d9103215021c7c43702590c2621b80cd02550a56176838f0e2e0a5437f8308890f141c83183d70ce60032242c437019a4422241c4fd036202dc6ce918c8433141410c440787521a1c1de836b080d0a5638a87170e12387414a4481886e1e4a23ec1e10d022e743dc82930d29029e0e180a684670da409e40c7818e30da05cc2af056208cc1b982850126082c10384dd01de116c05c4475a252404413540a981261354269820b04120dc4077826b015204f2235c38f04f611aa238c18f1ee62fda11ccb4504721042113c227225111be0c78abc88d71784786446985da0d146bb446782aa074a232c1970982076a1f4c9d907d1118e1a2830888c3021400e445d8122049222dc15502ca00721a9c17f1f31085e1a9876c842b085410b870888b30e641cb893288ab09ec16f9122851f0a3c38842738a1e09ca229c115201911462869094889b1b34590441b88362fda1f2c3990aed0f861c686770cea0ecc2e486170e560f8216cc2d907c9111e61390a8836b0b7c1a282ed036910fe73a867e813f438404f87b885b3152c2ca8e8b05b110ae0bf802c882713d489c4185a12e061420940dd8c6218cc06e44278a2a012c3b486c3170d1096144801c87ff13d41ff441d830a18d471e441b8da61efc86442cd89620b3220ac37906d60c8a209c6350921101e07990c50ded101626e8614880712c465143ff8962324a0a5c1b1071a21bc14e814b15f506c638a82c718fd06be1c584f7036214548e481af22250ff61c4838712090fbe117827687d7179486543e98f6a386470087d302fe397a1ebc16d02b606de07680f1003906c61c583d703620ecc36081b70b350f5e701838b036206f41d9423f847e17fa1e7ce8b22f908d62eb8234878725cc2598a8e835f06bc66042cb8b720b2a1c1c687078506c627b81b080870e44021430d86320c321bbc4ad09d506e61bc81b8869f00240194007820a001a19fc3990b590cde1c587e0864f12b4289430b8732470217ec185067d0bde1d5877285df13fc27041c989ea0722137c34b04de0732165c38d05f907f62e5869505960bbc0fe42c983fa0b2c20f82c8855b0d2c1c390e085570b7c63f427380ee082a0f9c3890dc5029e283850f014e03142a6416b8a1e0a6c0b580c5017609ac03b820882d7143c14d816b04e601dc13582aa82d70e8c0b581f2855738841b983370a9909be02c90e0847b4014313805c841b0e4c6b341eb873207c20d6c6470cba12920d3c26f04ea00e404a4009801206b40d390c2835b00240f581a7000e3c3c0d641eb834e395c00441ad91ee0f3447241098b6e017207fc4f5233d03562698f4c81730de409e8252813741e413a4037807600dc23a404f80c6019c86040078012069c8618007097612ac0d38009013a0d441ad8108800f00240d3809d00120d741ad8351034e0e7404d80d50b6a16bc32480b9077a001c07f8373197e013c1a740b9873a079c28783a9017206b425140d586b60d441ce80d50c7219842ec852b10ed03562ec85fd0bce14ec14382b1055a035411e41cf9a7e0ac2070c0e11c4d06b6819849e834f1a1c0044179834e349c69581bd1a5d04de3668e190d8638743b391bc82633e8c12b84a4821328fc31e8a4c8173111c17b81cf00b9001e0038f37109501967d186590c8616440f584a480870bb40a3830a805f0d540d6400980ca2484084802f00ca00241d085d90a0a308405c804302623934200844109763f3a05cc0b9021300bc004900502f20194704813711be244449180c3a15202261cc8376808703fc1558d60805f010c00485bd005e1104802862909760422017c065124201940048043030238242ec8283202a16f41d0900500f613d41068371085e145c3b486c3005e0c9c09f91ae805f019402180090b7a401403d85d3085e08742ec901501860a0c708808907c60a34017819322c23684252402fa33a00ba0dfc50f032e06ea021c1bf00ca0024260813712220f3402188ec86ef1ee48df87be837f00241bb851100ca176431481be86ef019409b84f5122245fc65142b386b239ac598413789ea019409b41bf8e5606fa017c02f1b850aae06f80e1140108b621686ca82f316f403d85d90ba617f42d7805c81130e841594065811200242de8e0900ca13d4802807b0bb206042e9901500ba02bc2d78fdd085a145c3b486c3230a201c46b40898112)) (q (ReplayFast.packedGroup 6 0x26540ef8089061606c433f8edd18fe0cb41324273940223a48ad83ca84db12b48b342658e120a4c14886d884c71304086420f88b607720abc4f709e6271204fca812146027a054c3d90401027e00380a912e2055c04f8934838738643da82631c01027e27b894500fa233404f814b12c1055e00380a912e2055c5a883c282af0e344a280d7856e3342054c007140600ac543405f885e2442003c007169e017c540400780be001c543405f81ae017c05481f100be42f40ab4185810a03bc1c7415780be02a40038a630152001c06b81c3153e061c4e5839504f6077c21b85e10d021ee434a82eb0f761a8431a8185147a2a7418784c702ad070e0cb84c1225203bc0988ba9147903ae21b848b0a820994867405f81ae017c1d480a90d0e3c6c73980eb1482269485487bf0e261a7c4ab40eb886e0ea41de83851ce6143c42c820b1fb603ac0cd807701f204bc01d840d0b92269427b8e532151017e054800712f2017c70489cb09ee178475b84b1153e38244e590a905661ee42488a9c80bf035c054800700bd067e0e1815b040e3e3c093405f886e25e4854819f0f721efc54f8e1d0e261a7c4e585c1164e03342848367070a13d433b85c90cfa20342a6820b008a017a0cfd0a90bc21ee43618e1d14c610dc4bc8d6709ea067c33b86170b92083c4e5902323263adc8068a9d015e12ac09f8f54841f1704593880d014e2dfc1b3804504e507f613a80231da504761888d8c81af001c05480d703fa0d6c08e41fd8152001c78c80d6827b10bc48d411d836623e206bc1b3123102e606b90828167183457d80af04d902a600380b3027a40d408e80a901720d5c16490a90f761a843dc8e1d0c6a06145238afb03fa38b20c2c4f703be10f42568185064d047605490a90f72387457d8e2d0b92185c05c813506ae292408e830e815302a409a89d70bc243243dc8e1d06ae02e427a80a9136a0e5c0cf89a70cee07f630b830f0b9204720c2c67b091905162568aac8167001c059813d169e01344e94141887a0612063c5091f62083c0fc40b3800e04f40598b4f12fd02ce27b81df0a222d3c2f090a91d6e1ee43de87b5096612c43618e1d0de6099c20583990c1a403433b8675028a05042e48557018e29bc13d82c7016607f2133c505067e2aba09ec00703662d3c490402989ee324a003c00700522a02003c007027a061c01481f104ce26cc16f827b0bc2389406d830f1349099e0148007027a07c421b869905be28a411fc09121d60c3c87391090b7241e411f41f1886e033c884848a82af03bc075815700e6099c135413d827a00a400381f1060242a43df87c10e261a9c14383ad050a38246b389c8850b27442588cd083e307c418090a90f7e1c4c1428359050f24dc7048962850b273c7048a6683e3029c1c685e121c20d2449b413d80520e2c2f081bd12f5019606785d92302150202cc6c31c3a0a92014c029000e0164032813506ae0e2c27b80b9086e0b241428b110ed21b0c0f88e03015e04fc884812b025e03ac077808b003a035c0499083027a0d9c7e14285952212b452e8235a12e1ed40d84059800e00a402c8065809a270a02cc029000e019421b838b050a2c4411a80590ecd0a164b984b1152104ee178815d02763dea11ac4f71dbd01960038029086e0a145888235027e01941e1428587161d9c3b480598ede1ed470e86a700b108d61c58e030d821b0c36487b50e2e1ecc02cc3b30692255420986810b720162089c38905be0a8a05cc0cf0742176405c40c7a00a033c1d090ad046a0de41438285043a017408985950a1e0e8415880c706e6080c03b84a9089209aa014c029000e033c1c684f5074242b411a8379050e044c2ed85e70d023adc87085930b1a1ee425583431c3a0b5c595409f819e0e2c1d090ad046a0de414381130bb6027c3404113819e10dc2ec91c71fba16bc321864d0226017208ec0eb01de116c19282bb01f204740c881d2861f10dc79642c986ae215478b84c71c5602443994135898204d2014c00700520b24054ce3321ea031405d80a88593001c0148301071a26dc27b90a90bc21ee487086c31c3a0d0c701918508262cac09f80af0b92185c15d8324826b11d40b28134857710dc8849118826b11d40cb808b03a900a6003804d00520c044db4029871a00a44b385e1037900a616f827b055614fc38a813505560b7c29f84f70e2e1b0c8c280b300521c54378827b03be300c33687090aae18242e582c91d7d06f627b8eb721c21a040de9190826b077c09a8708854b2e1c209412189ee19aa068c089212d001e003812101a20a9452c834f00620aec70489be8577243c1a784f5022f425c31a87b923061b0c08b9184854b048400380d109ea0cec48740d1854a0d5c068834f06ae270c1d082ba85a71ee484b42bba12e02043dc42a58576240c1528033212e1ed40d88feb11b50a9627a8903075a130415288db03be06c43da82a70d0219fc48a862d06163cbc3ab843b11ea1c342dc841704990aee1e582e514b5082626083cb22ae16e4217824c82430aec1a7812112360b8c146803189ea0e3475e84ad0061048618f82bb09ea0d3c3e7800706ae13d41a7828d075a17640188121061e23fc2dc822b07c60b4c85a815504a504862ec835702d20b4c8b44031871a0ed460180310e2a1ed409040d182c243d45e580d1017e) (ReplayFast.packedGroup 6 0x14141ee81711ce2008a007c2f902c2002c31480a30652035400780f305b2009417880b9010e092403a402581e616e431483ab0162009416a806f034a0574192825b071d0096314836b06460dd4095400f85f20584005862901460ca406a85b90a0a079c00780f501ee01fc25a82f1088a057409d82051df611ec01281fd002a0fdc04a82a500c9003e17c81610756081c17c8161001618a4051832901aa16e41d5800f016233fc06c8e2109ba046c09d8f7b1f1e04ae3ba8274823700cc0128d2305d5028e17c81610016028c0ba817881cf110c03440a38a0a18a41d580e702de38bc0dc80a3064a431439981a681cf141431483ab0236039c178820b031a084a073c5050756072c007812b01b20de41b58ce3210641c439980e7076e104208dc4bb02360ae20ecc9770ed1069e896847a82f3099452740b9817200720bac4bb02360672095c22d00fe11140ae81d881ab18a41d581e70a1e12ec09d801500fe094c75240c98956324a04cc7630251025612585b304e9023627a815e80470eac0e5820680170be40b083ab0a22002c0798437004616e41aa83eb011a067426580950cd21994104863b07be0bcc04c8c9f0bd6035204cc08d009a0dac1918ec70ded0256313862306fa01ec64f40238016013421b82f902c203cc0c083ab0046026404a8f8306f20dac101900b0ded0266064809902ea0ebc80e40c9886e032409540958c4e188c328865500f6180a011c2f902c2002c079838e80170be40b083ab043e16e400a80231c5e002c4a88094801738bc1aa83ab03ce2f9c13b82750496092414d800a80470be40b0821f06aa14440bc80230066132c16c81a70576025400880630425069e1aa85b905f2189c311807b1906069c04a824b0ec6072c01d863b066a0472011c3550b720eac28790050572388401182bb05a20b3c125823d00d2171a0bcc2f902c211e42888015043e0d542dc83ab03ce2f9c13b8275045e092c15c803309960bac14d86650c5a18ec179842f0a22132c27a8517058e1da43b781790d4e0c6416b429b8c460c6c14d400b80160e0425a42a58302191432782a500fe0b4417a80690bfd0a961d582071c42003c15281a501b20dac17a83210cf90bae1ff88d284cb0ffc4ac421f85f20584132821f05d5035606a8e2085d700cc27a851108ae324a132c2f902c211e413191990a321da43618264845b0eac8628206840700e46a0419d81e60eac830819d0336080c05cc0f90459023604683ee81470e8c07a80f7014602e2164c37906d60b2216bcb35160e274a164c56519850b1e4c48327130d0aee1178e44854b02c465683228537183c1dc4255884a095213ec37920c909ce217892080a737dc0298dfc84cb25645228a4d204a26a2058c3790161098e21788fc84a70fd4101422d85123e1a08dc4410235087e1d5829b1c5e01fc3398202841314f45ec41fb9f3a25320ecd16b0649063626e817107ba11ea0b0c0091f3a05840c4c007129505860048005026f13d4201410197ee2522062c363006502ee808816121ea02ec0628101032602140e941118b8e0172004d0a30011030e1cc827281370e6409b40658136180a004c005079a0022027c3cd000900260038a1d000e0014004862909761d7c09d804f0a0a41fc5098c8900c9013e1d0834f0bb242b40678253086e19f4027812e80cb0aac8548993067e1ee2004c007000a030c0888009086e322403282ab2152264c04489f8801300246f48f5282230134088417d886e0192088ce2f0a120e8c06184f5001237a43ab87150e3a1ed4389811120220d5c260816103f60304069819303b2019c8448fec8223145463b8d288187030c50a40cba2f21032061c0cb0222030c4cb411184c625246668358819706cc47640a989ee13cc4cd409f8f521ec470c86a51c020d4c8064005810205f405480cb137e044400389ff10f6027c0d58437091616e47ee85db043e1a040c68189011200120bec007010227fc1b0890e82230204054809f03e20d3a065c0a9000e02044ff809f16aa032c13e84f1024a04bc06d822c815302040548a7f217a027a054c007010227fc52c80a9137e043627a814a8153020404f80a9121e121451940a989ea001c04091c313fd020604f90bd000e027c08680a902fa082458c811106ae02047ce8265138d02061d08081050b1ee4366871704db380458e916e84cb2c6415389c484133e741a7411182222c644e183a106ae0224185916f010211320bec007140502a650080a915120a9c84340a982fa2c644e080890d020e8427a835701021b343b480a882fb0024843411182fa0d3a086c09f04ca043478b84c710aa1ccc1b68285098e215478b8733150e0db431685b9049a42ac8d3811112250436132809f150e0824086826d1f3a2a52136ca9102fb13d4136410d89ea1304086817d14ba052c4e2417d871a0a944d882b710de0c2c76e8b2b164a1b040be42a589ea052c4e14209813e099454381e109ea0aec10482a500650aee52e82b11229082654382bb0412240a15dc91305630b941e540d7871a035a152c4ad06ee10f475b91150ece0a8e211870c84e713d402585150ece1da414e86c3052e1832132c007013e28044f8827304ca2814148cf17098e2154399828786da0a165d480911f1a44f2132c00709ea027c13287cf140d09961c684c1021a)))) (q (q (q (ReplayFast.packedGroup 6 0x3bc0cb8009000e13cc2608131175200a44d8802501b900a6004800709e600a416f80dd8c3a300a06bc9d7138e0c044dd40d58012001c065cae906ed032689289c4818726d489289c081730b7c058c3450e3d028e85e8922813f10bc46e409b895a00ca018c03106dd02562358ab281130d140f94029886e001c4e2874d0f521ed40148185134603e48844081895a00d2018d10714dd00a684b867f138e18b4224871a804b0b7c4d0400980761bdc0798195032203e415e400389ea00940448031012a0be403780030012001c04080290956026c2568a1a805301bc28a876f0d4e0aac0148feb132d009617c8003000e0254044803100de0024040809f0f020ddc50d8f171866088405780251425027e17c8003000e0254044915b00620024040806f013e12ac25680a30b560db431691a71425028e50a88f10d8e266a04fc5150ede1a9c1558029132d00c6018809505f2000c0048007010201bc04f829113f1027e666837680630be40018095000e02244fa915b0062002204dc2870b55025617c80031f3a0022044d0bd00dd009615586ef0225000e03780250b56131c314835702d2000c15381a103ae04ec0d4402580de3fac012407b89ee0adc03ac2a90a2d0096001802513ee00944db802514ea009403a808901360c2c136407580de43c45378089013619fc3e98e010c5a05fc5fb80b114e1009604a800300de01ec04f802511ae43c44cb807513210096012806f072a027c03d84f5000610dc1ab804b0a2a17243b486c31c3a464c8c38039015e04fc30b80ca804b0e5404f807b012a13d40018479004a23b204fc07b09ea01bc0f085150ece1da470c8e1d01460e5c33b90f1013e14543b387b51c322b5c70091670fa618b40bf89d701633a2c7f640a380f6030a04fcebd0392028c700407b80f602540018a1b00de12b44778a1d2022019405889ea80f7027c4ed839700de0d5c04f81e1095613d425680b913ba401415b886f0a2e465433b8617089e172403d80c90cc901ee2dc85b50b5e0b2403d8110819318b4855867f0832428205cc47913a5027e04a809e81630684875822f0039027e27a809f029611e4556409f80de0d5c1ca81e1095612b4044809b061602e406481b11c0231fc1d980b1013e02441f48a4e819311e455780bd8cfe38043e9862d079d02e6185809b08f201bc1ab839503c224840d88e0118fe0ecc0bf80b1102a075a058c39515f6028e149832a812b0d8404a8003223e266204ac00313ed00e671691951325000e001803900de1bdc0ca819101e603e422e403980de000c01d83570dee06540c883ab01e600e40ee816504a900e6037800300760d5c37b83ab01e60714862836b007100ee37b8195032203cc1d5808b0122095201cd0c504fa0492011c0f501ee083a001c06f1fd60eac03783570006008c04a81d7032200e4047809300fe0a2477d82d505b6096c3118324807301bc001809500460eac893803306ae16ac27a80390076374c25680b0812b05540b280a280770be403783ab224e00cc2d580230006185c313864d0d6200ec04a815501470704109409585f201bc1d5912700660d5c00180230b56185c32686270d6200ec311807b03ae204c0c882f6807700ec7d380a30239008e03783ab224e008c019400380de0eac1ab81e7017a000c0ee81db02ca024c144830d21d1000e05e806f06ae000c75080b9038a0f9c04a8de31b6634cc6ba8dc10b7205446eb4095838a3bec04a40b988ce084a04acea106ae0eac0c881c500fe105405c8e20800701bc05e83570c4e188c001865300f2025403440bd80de0eac893803306ae13d406481dd03b605540b2819500fe0952051c4ad0145000e31486270756079c326809504ee000c14d40b985b6137480b4039864a00e411d900704121992058c8ff015b1e0463b40a3924e276c6cf8a7480a70b64029406f801601bc1d082f902c20a0c856400b801601bc1a7801901462d4427a87cf03f5028e00c806f05f20584005828d069e0e8423c80a31f3a13d4463892f022e00c2051c101127227bc366406f8032002c17c816108f201bc5a884f5129602b44bf406f85f2058423c806f016246747f481591c5e028c00c84f5071a259c43782b70cee145c2e4842d0172234c03291b7019a00741ef856701e218142ff83d1010e256205cc7fd226e04ca058c0a305f20584037801909ea11e48ce80ad92ce052c49d40a380de002c1f6406f803213d417c816108f2002c03780a30a2a1da470e91150ece3adc4038965072e0a748e1841f0cee0a4c14b88d1086e03346a540a3928625241cb8b7d00960b942e48eb7118e25042ed84370be901be27a806f01ae2594061893880df11644a18949125e00962138b7c80330094037838d0ade002c259882f09ea0be41a48b0700322e8487087150aae16ec3da80dd0cfd0096037802501462d448ce40a3804a01bc258800b142607fc366919d04ce274a037c0ff00dd01d621b82ca80df009400587f31425019614480ed07ea02f4056402585f211e40b0400b85f205840c0800a804713d4064400f8a0a468c8d280e70811002e007800b0a0a0be40b086290756079c011802500fe0bc4222815d0276081423d865d0cbe00541ed83f707f21812012c50507ba05c4738847b03963f0a011c2f902c2002c314800f06aa008c06a81788047) (ReplayFast.packedGroup 6 0x18202cc7671c32018402c800f1822000c3b786a700e90186014890900b301641238059071200a40128061006601cc744861709ea2042039c9270712000c068891a80c33e7402cc0290562003c4774029804a2c5402c800f0b820dac5938153227603340018437090a00a406d81b700c227a403983cd151101ce3a68c950f5101860278a0a80b300942e0836b164e054c89d80cd162a1424007805909ea018406d81b70d9610b4097808521be040a030cf87003a02140924059804a2c54007800309ea01644f982b513f1016600780250b820dac59381532276033421b84850052036c0db845513cd00a67c38461024d0096012802900b2030c04540258052022c030802500b2022c03d8505086e13dc06d80ed01e201cc10091150d9a12ac36181eb015e3ea41ee801d088a0f92045c0290125016601489d2807302448a440298052009401c80db04021b3470c871500b20f5405140598716036c1008e190e2a0ed402c86cc807300a4007803913ed01d618189f28073022c00783030e2e1b0c7018e1d071613dc0ef8c6501ae00e202cc4f700b100a6012808d01b6080470c8715000600a418189b28053080470c871518fe0e241d986cd1c3a0784855832d0d2a0a4c2094025801e009401480750162030e03e800f016213dc00189190152292c4918505098e09cc27b80c280eb237c1b089968053003c01280c909ee00a403a807d121101d600189f300aa239a014c0c900520094001807500fa246a014c0c9223e003c0648025000600a447540d785fe120a064c00f004a032446c83611325032601280c9048e009447040d190de1d32064c00f0562235a058c9f5223e23b204ac2ed06ca2fda030c3cd150d0096012807b012a02c40308a6c8187145c3658eb90ed2108c1f2843b225d018621b80611f3a099c3dc86cd04bd018627b85170ed21b0c03040b1804a274a04ac0250127003c509407589ee01d2012c093012a13dc21b802501531b0c3b4851705521b0204ac003012608340f08003136e2734160830305da0d1438b869505262e82049c437001e000c04680250d861c5c1818a0c811b003c4cc407b80f62ab403d808d00060fea046c9d300f70234049809500f6028e0018a6480eb06c412e807480f70e2c181807b0e290256086809389ea276c15a800313990236007808b011a3c2c50d408d81520ad44cd408b801e000c50640619736464a012c4f717364612007c02500c2003c024803280c3022c85e800f12420234007800301aa04f2024c4bd012900fe854803583be1ee43da82e6801f00fc0c38003004a00ec003800f098e025485e80351376111c538403585da00d40ef851e806b035c4eb80350f8100fe01284c7012a003c001803b1521003e00180250076001c0c38049086e42f4263839309ea000c1768635212e1ee43dd8e1d0e0a19dc33a86170c36186403089b703be136c34a827f0b9a1e2c01f8579048a003c19e8b45068a43ac5154061a12e1ee488381df0172274a024c025000600ec00390bd01aa2a1a01dc5050c221bdc079803b00ca018426f81950322024c0e280f907ba012422e8238812b1104113408983be11aa030c6110dee019426e81950322086201ac6a70111009604a802500c200d41dd80a3085e030c04dc4f5024502560128061000e00d404d890b122a42a42f087bd0de60eec49182df012a3c9c111803281472a248928a6e80c300840124035813600940018509004200d48949127214a0d9c0fc80d300c201b48938367032e2cf40d584651fda0d7c0d6864911ea08dc6fc8deb1a6a14cc6f84035804a026c019843d095a00840038035014604fc0e840a3804244ec2848fab1c0a03041b38093040e3ee403081d306be098a010d13b004206441c0809280430eac109820b02a6008426e82328137061c012409585be00c61c380b0804b026c59e80950062009405184f70006048402a8a66804b026c59e8025012a00c4001890b123a248c014c39503be0bb4014409b812a00c404d84f7223e31dc3c08a788147447c537409b813600c401280a28137009404d8032818706cc52e409b812a00c4001809b02420354533409b8062009400180d51239025601880251372238c04a8b3d13aa1ff438a871d0f6a1ce4389867f0c5a03240cb88e307563b1406d842f18ee146426684ab05ba10a204ac03113c20094471808b8f0231ea018c0250062022c785809500062cf448c911f14c50256001809501a2447c534409581a224a2045c03103be13cc012808b000e292c36086c30f6a1da41bb80330cfe145428b86810c5a12ac797843b082e1c32045c031004a1fa40198f0b032e13cc00180950cd610bc8c1862d098215a40458a28812b000c48d408b8baa06fa018c08b0062001c2798025012a030c59e809b08d9035e8549097138d025627988df11b6178459e809b1d6d022e0188007070e0eb42798025011645ec3fb408b91b20c0446d4031804a1e6c01984f30f36009404d8c9280530d142414025804a002404590bd03be001c04a802900622a22014c007068a449c1b88197225213dc2e78cc9027e12ac87c802903a9025600381df01ae2a2404a8a6e81af077c06a8a79036a2a5206ad0971c160c0a045c025001227144dc8301217a2752012c009004a3c2c0034029811609aa012d0bd0012035406b89d32252)) (q (ReplayFast.packedGroup 6 0x20c037805309ea01544bc87710676258a02ac035085e020c029806f006a0d3461d894680a700d402984f500a901de06a803280a700d4217839309ea020c01a8105000a145c3b48e1d0cea1d3430b878100660d8402983a7073e0234783894080a714240f289811292418c287801502b605b475281bb07ea01da027c07f0ce601da01ac4f5000a039c064803500a6013c284806f019a10dc0758947129e021430b861d129a418c24383d70252021c4a0408581d6006c4a3405389ea039c064806f009e0e344bd8345056e43841ec915c809f039c1b180c912fd00d601f80e6801f3e740404005800a003c3438f0f146d001e30b85a4800b014c0078005000e00d40428cb10e2e1b0c22589c2806b014c0d58005010a024c0658437009e014c0d5800f078600d2049c053000a001c0bd8cb0810b003c543403580a606ac0078005000e00d407b405380a60204007897281030094064834e80a7003c01f8053010242f449a805f119902060028c3b00a7001401f800f000e02040298935119a13dc0688c7680a7014c0408005007e001c04280cb062a003c263842f0125032e00789128127042c1264085810200fc00789c11222017e27b80ac80a70204002803f001e001c0ab80530196017c12e8c768103001423f800f000e020407680d6810300fc0078005000e035402fc05f01022a22029c00f000a001c01f88db00a62452007c1b3001d018e30b800c806f1da43b786c30d4e112c658818b13a9003e0078005000e021406780e3007e10dc03180f10a0a333485487b90d86112c27a851509562774049844110b2066c13580f9006e04ba078cccd06b242a43dc86c30896276a071d0a90f721b0c22588e0819f003c0428005011a0d8c09b8928810b003c0028007010a040c85487b90d86112c4e94085801e06ac00280cf010a003c002800721521f043538cb11241033e00781ab000a001c6668cd121521f043538cb12339029e0d580e5006b13d40e3400f8366003c0538005000e0be406788d301c63c6c343824f1b4e366c4a982bf126200d434040cfa17a003e0d980a7000a001c0808111001e04340678447060224ca067c005000e00fc27a80d10a2e10b417c81e7019e1764245867d1d5a2e0c1f985b90bfe176c2f38ff10b2603c449e410d888e2312007c0a7000a001c0808111001e05f4086400f814e001400381010222003c462805311a9044600280070192111c470410192fe032449040a78366029c1b180e6814f001400380e7019200fc704843702020434027c0a7009d043685483010f722b9c4b44101930642a405387b915ce2602073c08311a5003e1a7800f11960c0446840ab8666112a042c0a7086e013a002c0051406001408080c9010a2834073810d015600144cc40ab800a04040648085141a04041b180e7000a0e4c509834b0155043631f83c08207178415640ef807e253a073c1010192252c002c101079a001427a80e702060f344e18101079a043428280e7000a0d8c0668111150e32c42e880ee822304041e684f501ce1c84548410d89ea039c002818b072602a45ba89c506c615bc5444101821a0404501410d8366040447741038152112a080c3cd06c2244a07bc00512e2062c54440cb800a032c4e240f19d4a12ec1f991e31dcd03be1a584f5070e0ecc3b281cd03921c740bf85c909561c4c88b83d30a2d03b6741802481cb23440c5892281073824012400b8016233a03cc4bb06b616e433486671caa1894041807881bb0b0c06e409583c2025206ec2ed08e1024e1d49074803b064c87d801c80a712b4114403f87fe00fa027c5c106ce2c9c066819e807f032401f806f12f500fe01f8393086e013c1b1809307061a1c06484f508fe03b407784ab03861b043d48e6320de19dc33a85c9060a180430285db1eea259c23e805281270324027894b01133c6c203403f807e03240378437009e0d8c34380dd072613d404480ef03861b043d4867701da1fbc2e48b87207e024c6f5408981920f344b0403f819201bc02783630d0e0374044892f128a00fc4a14089809e0d8c064806f01c60222027c0c900de0394078804f01d603da027c0c9009d03c6064806f01ca03c407bcf9d128d03c606480e500de25e449b80f1013208d44b140f181920394027c04f031103be27a9166813303cc1d5843719720a0c06785410bca026416a40ed819224ea075c0f30611039e064897281cb032406a897e81133c6c203895512a6022449840e3819e17640758ff481bb10dc06785d90a82122c134812e81af25d406a897081a31d9c3da90a90ede1a9c3b4839312e2052449a406381de3ebc031812c8193009406483a1215a0de41bf817c819307c401240c788460394071870d0346122430581e2818717642a0809302fa033c21b90131d5a08c40b484c7231102c61158216814b0e1c23140a389f63eca049c48b090102361cf80c681170014542401983560062042c2f902c1016e21a805a80f7059c6c540759332447c477403da21200f47964073872213cc0a7802880b30164030cd4d053e352202ccded0e8a37d2012d0bd004900a60ec8514804b01640148025120e029402c800f004a27d401482c5120d009601280590006003c014892118f624843b38e1918221da470e87670f6a282c27a874d232a285430b8e89212e285a02cc05918f6) (ReplayFast.packedGroup 6 0x1c54f8a69155206f40d885db0f6a327c33f8379051618b465d80250b5e0fac2ff83bf0a910096034805d0b6a17fa008c00b000a007c01f80c9000e004200fc017000e005400f81af1419007e0038a9a802b002c00380c912f5004664d897c8017001c00b8015001604f488e400b8016001c532400b802e0d3c02f834f0022001c1ff800a802f001c00c89cc802300440278015800e246a008c007003213d404f815f0101001e00c8005000e12ac00a80c9002e13dc21b801f0a0a009422581470b1e1b0436186c91c8638643da87690f66185c28b8afb0b9200a422080bd08ee11cc2d28045033a05cc50980110d0e18143008e9b0bc601442524029807e001455782a901122872012c4ab0a0a001427b80c9004a11041f287b90d9a02f464d894a804b00fc0648988803f005400280171e1613dc0648007004a00a422580a9003d00a600a80171e1603244c34025807e03248cd898c803f326c1f64017802a001c00c800509ea005c258802913ba007c4e9868700f226a200fc437003e0092014c4b3006d00961c9826e802f0054064804a802b001c0128015002e00a401980350a0a0cfc138403580520d3c78580ab006900a62588029223e259a01ad11f12d100a62588c7b072200143b4876f18ca27bc35383b3073a25fa00bc015000e009427b84ab0032001400b803311a6112c0a3858f0d861b2472187690f66185c28b8afb085a172471889210a0a110434385a50c0202a42f1809711dd005e23f8d2c802b009400384ab003213d41c98017005200cc00a804b0966276c282844118f6470c3b480351331012e00c893a806b38740f3850f0cea3a9430b83f30b4a025a014c019096224ea012c02500520d7401a40298052015427b8005004a0a0c2ec804b1fe2309c12e867f0bb6145c31685d3085a18041f88fdd0b7216bc2da864d039e32fc02e8367055e0bd41a0404b804a001400384f7050612ac02c850500fa012c5094059828a020202ac025000a0f2404080d51241013e27b80ad0101012e1d58c770ed21b0c70e83e50166111422183dd07b601fc16d4029800e009425580050792006400b89d3085e00a201bc01913b500a6126801f8b7226a200bc01911c1001e0028017003e001c0ef84f7072214543b387690d86112c52582ed1d6e1c242ed8279193e013a003c017000e13d4014400789ea005c064801f00960d1c02c800507560ffc02a80f320c200641c985150ed200dc70e8505088212ec003867480b300640e4899680ab00640e489d68097006449c83450391007e00b80ff003d00a675b85db0726012c2e484371899007e00f80c90032001427a85151d6e44541c98767056e176c06d829d127209e484d401f83c213dc1c88073005214540a68143003e1d9a027c4f70a2a1da470e86c30192253428287ff01dd007e3da8e1904023804340867f042a031a00bc01f002e13dc28a87670ed21ed484b84910065005e00f804f003213d41c9804b0a2a17243b48e1d0cea185c03d834f0066110428284bb20c6468c2d28b45008a05cc00b80d900aa446c56b862d228601d44db40558032016446c404f80f6020201ace130009007e27a85150ece1ed401a9097003d00d600c84f50a2a1dbc35387670f6a0c0c84b8eb70102176c01a863d0726012c2e48687141226aa01ac019006e24e200fc34f0102006427b85150ed21b0c225906f149603a489089688033001401a8019003e013c02a838d01d615bc5064055809e0d8c00f803500322a6a027c01f006a00640028771009e246c09e809b14c9013e0278035003e006402a8033011a2a6a027c0350032007c0278a0c80ab0ffc01a404f86c2001401a8771003e0064475804f12320ff42b7404f806a006400f80050ee224141d384f5072e431c3b3813d0a2d007e0028035009e014c0758055003e0e1c0f284f500c200cc28784bb002a3a944e483f30e2e014470e807100c63cea030c4f5070e0b32027c055009e007c1c3803506960184066803f086e32c487087150bb61ed433f862d03922e8425585c91d5a19f42ff8a1d1dce01c474d4061803e00d4658871d0e2631ec02788ee80ab001401a801f00aa03ac658871d0e2631ec1d681ab1c62029a02ac04f003e0e1c01a834b035613d41f691c880a703d4339404f806a07d400fc005003e0e9c1cf804f00c203140468f0713d5013e27a91c3000a00d400f84f50e4203141cf8363074e013c78384bb07d21d9c1318516809f13d40d58e31233d007e01a8509000a13d41c98053020a007c25584b1006601542208c7b23861da470e86750c2e468c23b8a1307ba056c287804f0375018635c8034803f00d4002877100a601941c9804b09ea14543b48e1d0cea185c30d8105003201ec01984bb088210bc6e98dc3234617cc2fd8b450802373c6e58061003e15ea03dc4f5192501960c58aac80a70e4c01a84f5000a014c25584b112420194075807b155e284c04185c90cee40043d44083888210dc0668509101a103c33e83db07e62d0410e87a900e2018c33a407b806a01560d5919c80a7001401a8771072613d400c851500961d9c2e48e1900a62484066803f01d620345a28055142e27d425d805880ab07fc01a40538726012c2e484f50a2a1d9c00280350ee2062c00c81ab01ca29bc066843701d6203450a8b45055201ea01ac005006a))) (q (q (ReplayFast.packedGroup 6 0x23ba007c00f0042001c0018b0706921c5c10d807c801f001c1c68003021e0c4c489400d800e246c00180330d0a00ac477800d004214945a884ab0282249a006c0070fa201b2004c4fd00061a1427f8521098613741f28284800f000c21c81050d0a001c2dc8dc9003a375a003c007000608444f540078056256487180038012000c02a83ad0076005c003801f008a32c438a87b500ca0e1c06a804f0a1e42a48708063006e19fc2ed84bb08820eac3168071093e3a2c72d80190c2e014c0064009800601541d6803b002e001c00f804519621c5470c8c110095001e010800300aa001c2c78044800f008400180550fae014426380070066000c06a8054800f000c02a87d700a20d1427e84410b9e006c09f82e880070024025801300060d5c1c68007009e02ec01084fd10de3cec89c814b0c2e172401a80b1007d001e0038009802600240018013026a013c31a8037007e07bc5d4806b006a3a1c12b82df0b2e17846fd40038026000c0128187001d009602b80490049000e01f804b0072004c1d685b917520d7c8758241044201ec38c8073000618b47074013808a00f402f8013069201b40108c9b02d600dc01c90a902721f0402886a722a607cc01a406d86920e3403c4013871a013c00983490089017e022838d0ade012a016c17f0c5a00b40194041827e426408a40218042274c0208083133201b401089d30082020c4cc805f13ba425c3dc8e1d0e9a0202041c05f1f3a277202fc041097e00844e980410a16017a040c45113b501b602e89cc8043010402389dd00423e744cc402180821434040808311c20eb42ec84330b3e270c0c089cd07e2008449d830700d9020604188e1136e0b9463f87151c3201042808685010a24ec08c808113310216020808311c227744db82e518fe1c5470c8aed04222662041c041071a020c4cc909313860214189893a810b438c0204083871a01042b790e31275020660888e080ff07b4229407d924e1f6c470406380220144031888700a9018e008805100c605ac3ed804080f700443f5803880f3163c19b87db21c210fc05b86070b7618cc1214075949639641e24073814a3904181406b812201ac1c7406f8d1201a604e83a7077a0da421c90d10c96197c32b86030c0a1794273840500d101b64e9888713b5019e2d8810880cb011401c834b0021018e01c8011110e0142030c62905dd008e0108735011e008a02fc68916590176344839a804b009401c4059874a043c7038e0506f602fc08380fd1b11000e001846e80ab000c08f405180062aea027c0031579012e0018a1e808b000c4c540418006277a01fc00314a100f600188b88077000c495403980062a9a01bc003152500d60018a768063086c3dc86cd0cfe3804316842a8053140c719801e803b000c39f8430802b18d404a80dd0835003e007802921c6005400e87d70006295200ec003003a12ac55e82291575005600190e313c613e400a40298006438c5218437047d0056001838d13ca278c30e8014804b000c4ef8f0b1575003e8718025001e000c1c6802914ae000c01880c3007628ea018c0030172030c51840298006290a007d0e30052009400780d50006295a007c00315562844061800f14d500a600189af004b131c00ec4370ae600f401c400f83be13f40d88e190f6a3804100867f0d021224151400b801600cc26080290006007c704800b0066007400787a90f6a42a448b879b0006247c496861d068a00fa00fc00b0066130400e8029003d0076260801c803f000c00f8e0914e6002c01980250f36449454640258096007e0058033098200a400580330982382400f9129224e1e6c8528367006a14240fc80d3228a00941a1862d0061007e704800b0066130400f801d82c63a240fb8f6716f20da402080c1008a00740c98067006e19047f6404b80062ad450c8aa118222b9c366401f8006007c4fe8a1114460b948a3401f8006007c6088e190e2a1ff4535874d14f5011689d81d51f5603040c9403f8006247c49283fd121a23cc007892d03c21ebc3d98b0f05da1c04147403782c63d9c25e825903ae06640694019800629dc00c8aa6806b00d40018c68806b000c492890d05be245a018c38d01f500a62858224804b06640368fec801f000c007891e80173fac5e0800a80431434197401985ca0062005c003004a002c0108f9d1421009600583c7000600441c9800b004a00843b8802913fa0d14172871e805311a400840258006004400582ed068a00846bb88f2803f0b143d4401987260ec458984cf052900460018ab080172f04001800b0022022c48b801780060282008cfeb002100567ea86748023000c005891f1c124494535400b80160c5c0018011122e00545468031212e0b943dc8a611c3a3a0c3a68a96802b0eec0054011802200541718030802b000c00883930c6a02e4759890d0f523a0c00740118006002c1dd89250c6a382453982e104f60382007c74d1259002e5e0800780063e7450f40058d4210842494003800a001c0018181000e01bc0408003000a0e8400589ef05a5002e00580191331002e003800f00dd001e002800b002202240038a0d002e007c00a8505000a12ec19f87b90d9a02f200ac017002a0acc0038aa2803f002c01f8007154900460058005003e326c00b801105660e640058005003e02640798437007e) (ReplayFast.packedGroup 5 0x5c5fb8013141a114402081771ae9004e00686c11c32005c5fb874900ba004c261841d1435004e362874700ba004c1a886890cd201742dc89ea8027000401086170c52004a00bc017008e003200bc00d0d123c3c52740138146286a007c00f12963044469400f801a42f40348ec312e5001e006868b0d8a1c043608e19217a003c0038451098642ec3818e19008e00cc5fb82fd1295003e00690bd0002008430e8075008617241288958800f003417d804714362fdc55c4001800e0004006c6871e1e00fa000c0070a121a2484f80c50c6a000421981e90a51001e001800700262ab2003c003001a284c0088007086a14248868aaf164e04fc0268a9b09f2187422f800f00b625fa009c00300224394003400f8006004426184c9155a25fc27c845e801b000c005c2110021001e00180110422000c49080070d9e1a843668a13002200a44bf800b0066060c06f81e1178e2f1455684af087a1d84210848e8017000c004c0470021001e0018c111425000e0038003001a002410888ee8013003400380091212003c33f87b5036200841c680030016246c882856f11a500360078d95001a003c00489f722021ff2007c009000e000c0068013002e27dc00787fc802f004c1238013075a000c0038017004200a4004838d0ade259a00bc013001a18b4004800309fa19ac4fb80df18222f1c3668e190bb61b0c70e87150a0210cc0f58afb1c5a0f5405785c90c2e29942078027199617fc51683f300cd004e0068009000e24244778013004213f40a54013800e000c477800b1236441401588d28017001c1c68003075a0be400588d3110e005c493400d8422000a004c0091c120082004c0030502002451f838d000e000c1d683a100260ed476e9169235a27bc26487b9212e0032009c003000e003e38a87b5212e011c01940098012000c264800700060354006c2a1006500261c3800f00120084009800d0032006c2cf8a02803700243b88020803332c438a8e1918220032009c00d12961dc43ae89728013003c001858f0026252c2198008801f001c03b82f9000e000c00780130042140c02c401389fa213c7858986801f0984001400d800e000c1c6800d001e234c2c788871962008449387150f6a005c477810f0025005e65887150f6a0d2c402867f005a1d92007c00d000e000c70480211e16249c27f829911de00c403b400d800e000c48d800d001e23bc00b834311fa1a142648023005d005e00380031236003488280211dba0c7405b8715015e17243da9015002742a4489400f8006001c48d800d220a00841c6886f15f638b42e486170e5623f2006c007071a234c006800f0ade)) (q (ReplayFast.packedGroup 3 0xc00380088003001c0018aad087a000401084fb03be18d45fb818f08361b3436780050dd9001e00682fb2146001c00690bd00020084344800f00fe130c30680af0026299400a84330019004e0068001004202d485d891a801f003c003800107820082007d0a3001e42f44bd90bd0026234c0008021000e292c4c3800d0d1610cc3068be3015e259c00ac5d90cfa1482009d0bd000200840038a4b130e0e44006806f086a25cc79880151311003e003800d217a0004010894b078240345988a0d027e286c3448060800f001c3608e19217a004c4bd90bd001a1a2402e800f1295004e0068689000e1b0470c90bd0002) (ReplayFast.packedGroup 0 0x3000e00445e28007000600040058a128003001c0018001155e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28253 : (runProg 6 (evenMask 217) (s28253,get4 s28253 0) p28253).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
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
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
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
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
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
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4289 := (m.poolC true [19, 42] [16] 0 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [42, 47] [16] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [12, 60] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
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
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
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
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6233 := (m.poolC false [10, 15] [12] 0 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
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
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [12] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6397 := (m.poolC false [17, 63] [12] 0 0 (by decide))
  have Z6401 := (m.poolC false [18, 23] [12] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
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
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 63] [12] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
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
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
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
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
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
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  intro h16 h20 h27 h36 h39 h62 h63 h64 h80 h88 h91 h100 h102 h103 h120 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u31 := (R u63 (R u29 (R u27 Z1566 27) 29) 63)
  have u38 := (R u102 Z1924 102)
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u39 Z2396 39) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u126 := (R u62 Z3158 62)
  have u127 := (R u63 Z3211 63)
  have good : Claims4 f s28253 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4095,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R (R Z748 u16 16) u31 31) u47 47),Z5224,(R (R (R Z748 u16 16) u31 31) u47 47),(R (R (R Z748 u16 16) u31 31) u47 47)⟩,⟨(R u102 Z1963 102),(R (R Z6317 u16 16) u80 80),(R u102 Z1963 102),(R u102 Z1963 102)⟩,(R u120 (R Z2890 u88 88) 120)⟩,⟨⟨(R (R Z166 u20 20) u36 36),Z4395,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨Z1065,(R (R Z5511 u36 36) u100 100),Z1065,Z1065⟩,⟨Z2191,(R Z6460 u88 88),Z2191,Z2191⟩,(R (R u63 (R (R (R Z3235 u31 31) u47 47) u61 61) 63) u64 64)⟩,⟨⟨(R Z351 u103 103),(R Z4794 u20 20),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1321,Z6020,Z1321,Z1321⟩,⟨(R u109 (R u102 Z2357 102) 109),Z6640,(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,Z3566⟩,⟨⟨(R u27 Z518 27),Z5005,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u93 Z1498 93),Z6164,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2579 49),(R Z7332 u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3795⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4167,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z883,Z5292,Z883,Z883⟩,⟨(R u39 Z1989 39),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u39 Z1989 39),(R u39 Z1989 39)⟩,(R u124 Z2975 124)⟩,⟨⟨(R u1 Z200 1),Z4527,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1114,Z5603,Z1114,Z1114⟩,⟨Z2237,Z6494,Z2237,Z2237⟩,Z3333⟩,⟨⟨Z386,(R (R Z4849 u36 36) u100 100),Z386,Z386⟩,⟨Z1355,(R Z6054 u88 88),Z1355,Z1355⟩,⟨Z2482,(R Z6700 u64 64),Z2482,Z2482⟩,Z3620⟩,⟨⟨Z560,(R Z5073 u20 20),Z560,Z560⟩,⟨(R u93 Z1531 93),Z6202,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2628,(R (R (R Z7426 u16 16) u80 80) u88 88),Z2628,Z2628⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4256 u20 20),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z936,(R Z5346 u20 20),Z936,Z936⟩,⟨(R u109 Z2110 109),Z6388,(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u124 Z3082 124)⟩,⟨⟨(R u102 Z282 102),Z4652,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1158,Z5874,Z1158,Z1158⟩,⟨(R u124 Z2278 124),Z6548,(R u124 Z2278 124),(R u124 Z2278 124)⟩,Z3451⟩,⟨⟨Z460,(R Z4921 u20 20),Z460,Z460⟩,⟨(R (R u27 Z1386 27) u31 31),Z6086,(R (R u27 Z1386 27) u31 31),(R (R u27 Z1386 27) u31 31)⟩,⟨(R u113 Z2510 113),(R (R Z6938 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3706⟩,⟨⟨Z593,Z5104,Z593,Z593⟩,⟨(R (R Z1658 u80 80) u88 88),Z6252,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2708 113),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4314,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1024,Z5426,Z1024,Z1024⟩,⟨Z2164,Z6426,Z2164,Z2164⟩,(R u124 Z3099 124)⟩,⟨⟨(R u39 Z310 39),(R (R Z4758 u36 36) u100 100),(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1204,Z5986,Z1204,Z1204⟩,⟨(R u109 Z2320 109),Z6584,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3496⟩,⟨⟨Z497,Z4952,Z497,Z497⟩,⟨(R u29 Z1471 29),(R Z6122 u88 88),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u49 Z2532 49),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3739⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5172,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1765,(R (R Z6293 u16 16) u80 80),Z1765,Z1765⟩,⟨(R u63 (R u39 Z2807 39) 63),(R (R Z7486 u16 16) u80 80),(R u63 (R u39 Z2807 39) 63),(R u63 (R u39 Z2807 39) 63)⟩,(R Z4058 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4123,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z772 u80 80),Z5230,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u102 Z1971 102),(R (R Z6324 u16 16) u80 80),(R u102 Z1971 102),(R u102 Z1971 102)⟩,(R u49 Z2902 49)⟩,⟨⟨Z175,(R (R Z4429 u36 36) u100 100),Z175,Z175⟩,⟨(R u93 Z1082 93),Z5535,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2205,(R Z6470 u88 88),Z2205,Z2205⟩,(R u124 Z3309 124)⟩,⟨⟨Z356,(R (R Z4803 u36 36) u100 100),Z356,Z356⟩,⟨Z1329,Z6030,Z1329,Z1329⟩,⟨(R u109 (R u102 Z2364 102) 109),Z6656,(R u109 (R u102 Z2364 102) 109),(R u109 (R u102 Z2364 102) 109)⟩,Z3589⟩,⟨⟨Z525,(R (R Z5015 u36 36) u100 100),Z525,Z525⟩,⟨(R u29 Z1502 29),(R (R Z6173 u16 16) u80 80),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2589 49),(R (R Z7402 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3806⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4198,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z907 u20 20),(R Z5314 u20 20),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R (R u39 Z1999 39) u47 47),(R Z6356 u88 88),(R (R u39 Z1999 39) u47 47),(R (R u39 Z1999 39) u47 47)⟩,(R u124 Z2988 124)⟩,⟨⟨(R u65 Z232 65),Z4534,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1140,Z5632,Z1140,Z1140⟩,⟨Z2241,Z6504,Z2241,Z2241⟩,Z3351⟩,⟨⟨(R Z402 u88 88),(R (R Z4862 u36 36) u100 100),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1359,Z6062,Z1359,Z1359⟩,⟨(R Z2486 u80 80),(R (R (R Z6781 u16 16) u80 80) u88 88),(R Z2486 u80 80),(R Z2486 u80 80)⟩,Z3637⟩,⟨⟨(R Z564 u91 91),(R (R (R Z5078 u20 20) u36 36) u100 100),(R Z564 u91 91),(R Z564 u91 91)⟩,⟨(R u93 Z1582 93),Z6212,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R (R (R Z2652 u20 20) u36 36) u60 60),(R (R Z7436 u16 16) u80 80),(R (R (R Z2652 u20 20) u36 36) u60 60),(R (R (R Z2652 u20 20) u36 36) u60 60)⟩,Z3873⟩⟩,⟨⟨⟨Z87,(R Z4270 u20 20),Z87,Z87⟩,⟨Z968,(R Z5367 u20 20),Z968,Z968⟩,⟨(R u109 Z2122 109),(R Z6401 u88 88),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u124 Z3087 124)⟩,⟨⟨(R u102 Z286 102),(R Z4735 u20 20),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R Z1169 u31 31),Z5956,(R Z1169 u31 31),(R Z1169 u31 31)⟩,⟨(R u124 Z2287 124),Z6556,(R u124 Z2287 124),(R u124 Z2287 124)⟩,Z3458⟩,⟨⟨Z472,Z4926,Z472,Z472⟩,⟨(R u27 Z1419 27),Z6094,(R u27 Z1419 27),(R u27 Z1419 27)⟩,⟨(R u113 Z2519 113),Z6952,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3716⟩,⟨⟨Z600,Z5110,Z600,Z600⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6260,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2734,(R (R (R Z7467 u16 16) u64 64) u80 80),Z2734,Z2734⟩,(R Z3986 u20 20)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4326,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1031,Z5437,Z1031,Z1031⟩,⟨Z2177,Z6434,Z2177,Z2177⟩,(R u124 Z3104 124)⟩,⟨⟨Z321,Z4770,Z321,Z321⟩,⟨(R (R Z1227 u20 20) u56 56),Z5994,(R (R Z1227 u20 20) u56 56),(R (R Z1227 u20 20) u56 56)⟩,⟨(R u109 Z2324 109),Z6596,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3505⟩,⟨⟨Z501,Z4959,Z501,Z501⟩,⟨(R u93 Z1485 93),Z6136,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2552 113),(R (R Z7192 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3759⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5197 u20 20),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R Z1814 u100 100) u103 103),(R (R Z6300 u16 16) u80 80),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u120 Z2867 120),(R Z7505 u88 88),(R u120 Z2867 120),(R u120 Z2867 120)⟩,Z4064⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4138,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z5242,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u102 Z1975 102),(R (R Z6334 u16 16) u80 80),(R u102 Z1975 102),(R u102 Z1975 102)⟩,(R u113 Z2933 113)⟩,⟨⟨Z184,Z4442,Z184,Z184⟩,⟨Z1098,(R (R Z5545 u36 36) u100 100),Z1098,Z1098⟩,⟨(R Z2212 u47 47),(R Z6478 u88 88),(R Z2212 u47 47),(R Z2212 u47 47)⟩,Z3319⟩,⟨⟨Z363,Z4815,Z363,Z363⟩,⟨Z1344,Z6038,Z1344,Z1344⟩,⟨Z2435,Z6666,Z2435,Z2435⟩,Z3596⟩,⟨⟨Z539,(R Z5057 u20 20),Z539,Z539⟩,⟨(R u29 Z1506 29),Z6182,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2605 113),(R (R Z7409 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3816⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4215 u36 36) u100 100),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z924,(R Z5322 u20 20),Z924,Z924⟩,⟨(R (R (R Z2056 u36 36) u38 38) u56 56),Z6368,(R (R (R Z2056 u36 36) u38 38) u56 56),(R (R (R Z2056 u36 36) u38 38) u56 56)⟩,(R u63 (R u27 Z3012 27) 63)⟩,⟨⟨Z249,(R (R Z4564 u36 36) u100 100),Z249,Z249⟩,⟨(R Z1145 u88 88),(R (R Z5712 u36 36) u100 100),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2249,Z6520,Z2249,Z2249⟩,Z3366⟩,⟨⟨Z406,(R Z4905 u20 20),Z406,Z406⟩,⟨(R u27 Z1369 27),Z6070,(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R u49 Z2496 49),(R (R Z6791 u16 16) u80 80),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3644⟩,⟨⟨Z569,Z5088,Z569,Z569⟩,⟨(R (R Z1628 u31 31) u64 64),Z6224,(R (R Z1628 u31 31) u64 64),(R (R Z1628 u31 31) u64 64)⟩,⟨(R u120 Z2661 120),(R (R Z7442 u16 16) u80 80),(R u120 Z2661 120),(R u120 Z2661 120)⟩,Z3878⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z4276 u20 20) u36 36) u100 100),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z984 u91 91),(R (R (R Z5377 u20 20) u36 36) u100 100),(R Z984 u91 91),(R Z984 u91 91)⟩,⟨Z2146,Z6410,Z2146,Z2146⟩,(R u124 Z3091 124)⟩,⟨⟨Z290,Z4740,Z290,Z290⟩,⟨Z1193,Z5964,Z1193,Z1193⟩,⟨(R (R (R u45 Z2312 45) u47 47) u61 61),Z6564,(R (R (R u45 Z2312 45) u47 47) u61 61),(R (R (R u45 Z2312 45) u47 47) u61 61)⟩,Z3464⟩,⟨⟨Z483,Z4932,Z483,Z483⟩,⟨(R u124 Z1452 124),Z6106,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u49 Z2524 49),Z7017,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3724⟩,⟨⟨Z611,Z5121,Z611,Z611⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6270,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u120 Z2764 120),(R (R Z7472 u16 16) u80 80),(R u120 Z2764 120),(R u120 Z2764 120)⟩,(R (R Z4009 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4345,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1038 u88 88),Z5458,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z2182,Z6442,Z2182,Z2182⟩,(R u62 Z3176 62)⟩,⟨⟨Z332,Z4777,Z332,Z332⟩,⟨(R u93 Z1286 93),Z6004,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2329,Z6612,Z2329,Z2329⟩,Z3536⟩,⟨⟨Z505,Z4968,Z505,Z505⟩,⟨(R u93 Z1489 93),Z6146,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2556 113),(R (R Z7199 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3765⟩,⟨⟨(R Z695 u16 16),Z5208,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u45 (R u39 Z1886 39) 45),(R (R Z6306 u16 16) u80 80),(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨(R u120 Z2872 120),(R (R Z7659 u64 64) u88 88),(R u120 Z2872 120),(R u120 Z2872 120)⟩,Z4071⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4152 u36 36) u100 100),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z5263,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u39 Z1981 39),(R (R Z6342 u16 16) u80 80),(R u39 Z1981 39),(R u39 Z1981 39)⟩,(R u62 Z2953 62)⟩,⟨⟨(R Z191 u100 100),Z4450,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨Z1106,Z5572,Z1106,Z1106⟩,⟨Z2230,(R Z6486 u88 88),Z2230,Z2230⟩,Z3325⟩,⟨⟨Z372,Z4827,Z372,Z372⟩,⟨Z1350,Z6046,Z1350,Z1350⟩,⟨(R (R (R Z2460 u16 16) u47 47) u64 64),Z6680,(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64)⟩,Z3616⟩,⟨⟨Z547,(R (R Z5063 u36 36) u100 100),Z547,Z547⟩,⟨(R u62 (R u29 Z1510 29) 62),Z6194,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u113 Z2615 113),(R (R Z7421 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3842⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4233,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z931,(R Z5334 u20 20),Z931,Z931⟩,⟨(R u120 Z2076 120),Z6380,(R u120 Z2076 120),(R u120 Z2076 120)⟩,(R u124 Z3033 124)⟩,⟨⟨(R Z270 u38 38),(R (R Z4569 u36 36) u100 100),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1149,(R (R Z5768 u36 36) u100 100),Z1149,Z1149⟩,⟨Z2269,Z6536,Z2269,Z2269⟩,Z3382⟩,⟨⟨(R u65 Z446 65),Z4910,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u27 Z1380 27),Z6078,(R u27 Z1380 27),(R u27 Z1380 27)⟩,⟨(R u113 Z2506 113),(R (R Z6902 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3680⟩,⟨⟨Z579,Z5095,Z579,Z579⟩,⟨(R (R Z1653 u80 80) u88 88),Z6238,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u124 (R u120 Z2672 120) 124),(R (R Z7451 u16 16) u80 80),(R u124 (R u120 Z2672 120) 124),(R u124 (R u120 Z2672 120) 124)⟩,Z3882⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4292 u20 20),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1017,Z5418,Z1017,Z1017⟩,⟨Z2156,Z6418,Z2156,Z2156⟩,(R u124 Z3095 124)⟩,⟨⟨Z294,Z4753,Z294,Z294⟩,⟨(R Z1197 u88 88),Z5976,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u109 Z2316 109),Z6576,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3489⟩,⟨⟨Z491,(R (R (R Z4942 u20 20) u36 36) u100 100),Z491,Z491⟩,⟨Z1456,Z6114,Z1456,Z1456⟩,⟨(R u49 Z2528 49),(R (R Z7074 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3733⟩,⟨⟨Z615,Z5143,Z615,Z615⟩,⟨(R Z1736 u36 36),Z6282,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u120 (R u102 Z2776 102) 120),(R (R Z7480 u16 16) u80 80),(R u120 (R u102 Z2776 102) 120),(R u120 (R u102 Z2776 102) 120)⟩,Z4027⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4352,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1042,Z5488,Z1042,Z1042⟩,⟨Z2186,(R Z6452 u88 88),Z2186,Z2186⟩,(R u62 (R Z3183 u61 61) 62)⟩,⟨⟨Z347,(R Z4786 u20 20),Z347,Z347⟩,⟨Z1307,Z6012,Z1307,Z1307⟩,⟨(R u62 (R u45 Z2335 45) 62),Z6624,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,Z3546⟩,⟨⟨Z509,Z4980,Z509,Z509⟩,⟨(R u93 Z1493 93),Z6154,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2575,(R (R Z7298 u16 16) u80 80),Z2575,Z2575⟩,Z3773⟩,⟨⟨(R Z721 u80 80),Z5215,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u102 Z1956 102),(R (R Z6312 u16 16) u80 80),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u120 Z2880 120),(R (R Z7677 u64 64) u88 88),(R u120 Z2880 120),(R u120 Z2880 120)⟩,(R (R Z4082 u36 36) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4099,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z767,(R (R Z5225 u36 36) u100 100),Z767,Z767⟩,⟨(R u102 Z1966 102),(R (R Z6318 u16 16) u80 80),(R u102 Z1966 102),(R u102 Z1966 102)⟩,(R u120 (R Z2891 u88 88) 120)⟩,⟨⟨(R (R Z167 u20 20) u36 36),Z4399,(R (R Z167 u20 20) u36 36),(R (R Z167 u20 20) u36 36)⟩,⟨(R u93 Z1070 93),Z5515,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2197,(R Z6462 u88 88),Z2197,Z2197⟩,(R u63 (R (R (R Z3237 u31 31) u47 47) u61 61) 63)⟩,⟨⟨(R Z352 u103 103),Z4799,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1322,Z6022,Z1322,Z1322⟩,⟨(R u109 Z2359 109),Z6644,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3572⟩,⟨⟨Z519,Z5006,Z519,Z519⟩,⟨(R u93 Z1499 93),(R Z6168 u64 64),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2586 49),(R (R Z7342 u64 64) u88 88),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3797⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4168,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z904 u20 20),Z5293,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u39 Z1993 39),Z6350,(R u39 Z1993 39),(R u39 Z1993 39)⟩,(R u124 Z2976 124)⟩,⟨⟨Z218,Z4528,Z218,Z218⟩,⟨Z1116,(R (R Z5610 u36 36) u100 100),Z1116,Z1116⟩,⟨Z2238,Z6496,Z2238,Z2238⟩,Z3335⟩,⟨⟨Z392,Z4852,Z392,Z392⟩,⟨Z1356,(R Z6056 u88 88),Z1356,Z1356⟩,⟨(R Z2483 u80 80),(R (R Z6716 u16 16) u80 80),(R Z2483 u80 80),(R Z2483 u80 80)⟩,Z3632⟩,⟨⟨(R Z561 u91 91),(R Z5074 u20 20),(R Z561 u91 91),(R Z561 u91 91)⟩,⟨(R u93 Z1532 93),Z6204,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R (R (R Z2649 u36 36) u56 56) u60 60),(R (R (R Z7429 u16 16) u80 80) u88 88),(R (R (R Z2649 u36 36) u56 56) u60 60),(R (R (R Z2649 u36 36) u56 56) u60 60)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4258 u20 20),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u27 Z953 27),(R Z5347 u20 20),(R u27 Z953 27),(R u27 Z953 27)⟩,⟨(R u109 Z2115 109),Z6392,(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R u124 Z3083 124)⟩,⟨⟨(R u102 Z283 102),Z4673,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1161,Z5898,Z1161,Z1161⟩,⟨(R u124 Z2280 124),Z6550,(R u124 Z2280 124),(R u124 Z2280 124)⟩,Z3452⟩,⟨⟨Z465,Z4922,Z465,Z465⟩,⟨Z1413,Z6088,Z1413,Z1413⟩,⟨(R u113 Z2513 113),(R (R Z6941 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3707⟩,⟨⟨Z594,(R (R Z5105 u36 36) u100 100),Z594,Z594⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6254,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2719 113),(R (R Z7461 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3975⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4315,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1025,Z5432,Z1025,Z1025⟩,⟨Z2170,Z6428,Z2170,Z2170⟩,(R u124 Z3101 124)⟩,⟨⟨(R u39 Z315 39),Z4761,(R u39 Z315 39),(R u39 Z315 39)⟩,⟨Z1209,Z5988,Z1209,Z1209⟩,⟨(R u109 Z2321 109),Z6586,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3498⟩,⟨⟨Z498,Z4953,Z498,Z498⟩,⟨(R u29 Z1477 29),Z6130,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2549 113),(R (R Z7188 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3741⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z5173,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R Z1789 u36 36),(R (R Z6294 u16 16) u80 80),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u120 Z2817 120),(R (R (R Z7487 u16 16) u64 64) u80 80),(R u120 Z2817 120),(R u120 Z2817 120)⟩,(R Z4060 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4124,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z773 u80 80),Z5236,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u102 Z1972 102),(R (R Z6326 u16 16) u80 80),(R u102 Z1972 102),(R u102 Z1972 102)⟩,(R u49 Z2907 49)⟩,⟨⟨Z178,(R (R Z4430 u36 36) u100 100),Z178,Z178⟩,⟨(R u93 Z1083 93),Z5536,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2209,(R Z6472 u88 88),Z2209,Z2209⟩,(R u120 Z3310 120)⟩,⟨⟨Z357,Z4806,Z357,Z357⟩,⟨Z1330,Z6032,Z1330,Z1330⟩,⟨(R u109 Z2409 109),Z6658,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3591⟩,⟨⟨(R u27 Z528 27),(R (R Z5016 u36 36) u100 100),(R u27 Z528 27),(R u27 Z528 27)⟩,⟨(R u29 Z1503 29),(R (R Z6176 u16 16) u80 80),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2591 49),(R (R Z7403 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3810⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4202,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z920,(R Z5316 u20 20),Z920,Z920⟩,⟨(R (R u39 Z2001 39) u47 47),Z6360,(R (R u39 Z2001 39) u47 47),(R (R u39 Z2001 39) u47 47)⟩,(R Z2997 u126 126)⟩,⟨⟨(R u65 Z233 65),Z4536,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1142 u88 88),Z5638,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2242,Z6508,Z2242,Z2242⟩,Z3352⟩,⟨⟨(R (R Z403 u80 80) u88 88),(R (R Z4863 u36 36) u100 100),(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨(R u27 Z1363 27),Z6064,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R Z2487 u80 80),(R (R Z6782 u16 16) u80 80),(R Z2487 u80 80),(R Z2487 u80 80)⟩,Z3639⟩,⟨⟨Z565,(R Z5081 u20 20),Z565,Z565⟩,⟨(R u93 Z1593 93),Z6216,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R (R (R (R Z2653 u20 20) u36 36) u56 56) u60 60),(R (R Z7437 u16 16) u80 80),(R (R (R (R Z2653 u20 20) u36 36) u56 56) u60 60),(R (R (R (R Z2653 u20 20) u36 36) u56 56) u60 60)⟩,Z3874⟩⟩,⟨⟨⟨Z88,(R (R (R Z4273 u20 20) u36 36) u100 100),Z88,Z88⟩,⟨Z969,(R Z5368 u20 20),Z969,Z969⟩,⟨(R u109 Z2128 109),(R Z6402 u88 88),(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R u124 Z3088 124)⟩,⟨⟨Z287,Z4736,Z287,Z287⟩,⟨(R Z1170 u31 31),Z5958,(R Z1170 u31 31),(R Z1170 u31 31)⟩,⟨(R Z2290 u100 100),Z6558,(R Z2290 u100 100),(R Z2290 u100 100)⟩,Z3460⟩,⟨⟨Z475,(R (R Z4927 u36 36) u100 100),Z475,Z475⟩,⟨Z1425,Z6096,Z1425,Z1425⟩,⟨(R u113 Z2521 113),(R Z6974 u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3718⟩,⟨⟨Z601,Z5116,Z601,Z601⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6262,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u62 Z2743 62),(R (R Z7468 u16 16) u80 80),(R u62 Z2743 62),(R u62 Z2743 62)⟩,Z3990⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4330 u36 36) u100 100),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1035,Z5438,Z1035,Z1035⟩,⟨Z2178,Z6436,Z2178,Z2178⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z328,Z4771,Z328,Z328⟩,⟨Z1254,Z5996,Z1254,Z1254⟩,⟨(R u109 Z2325 109),(R Z6600 u64 64),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3506⟩,⟨⟨Z502,Z4960,Z502,Z502⟩,⟨(R u93 Z1486 93),Z6138,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2553 113),(R (R Z7194 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3762⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R (R Z5198 u20 20) u36 36) u100 100),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1815 u100 100),(R (R (R Z6301 u16 16) u80 80) u88 88),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u120 Z2868 120),(R (R Z7511 u64 64) u88 88),(R u120 Z2868 120),(R u120 Z2868 120)⟩,Z4066⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4148,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z5258 u36 36) u100 100),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u102 Z1976 102),(R (R Z6336 u16 16) u80 80),(R u102 Z1976 102),(R u102 Z1976 102)⟩,(R u113 Z2939 113)⟩,⟨⟨Z188,Z4443,Z188,Z188⟩,⟨Z1099,(R (R Z5546 u36 36) u100 100),Z1099,Z1099⟩,⟨(R Z2215 u47 47),(R Z6480 u88 88),(R Z2215 u47 47),(R Z2215 u47 47)⟩,Z3320⟩,⟨⟨Z365,(R (R Z4816 u36 36) u100 100),Z365,Z365⟩,⟨Z1347,Z6040,Z1347,Z1347⟩,⟨(R (R Z2456 u47 47) u64 64),Z6668,(R (R Z2456 u47 47) u64 64),(R (R Z2456 u47 47) u64 64)⟩,Z3613⟩,⟨⟨Z542,Z5058,Z542,Z542⟩,⟨(R u62 (R u29 Z1507 29) 62),Z6184,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u113 Z2612 113),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3817⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4216 u36 36) u100 100),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z926,(R Z5327 u20 20),Z926,Z926⟩,⟨(R u120 (R u102 Z2070 102) 120),Z6374,(R u120 (R u102 Z2070 102) 120),(R u120 (R u102 Z2070 102) 120)⟩,(R u63 (R u27 Z3017 27) 63)⟩,⟨⟨Z255,(R (R Z4566 u36 36) u100 100),Z255,Z255⟩,⟨Z1146,Z5732,Z1146,Z1146⟩,⟨Z2255,Z6524,Z2255,Z2255⟩,Z3372⟩,⟨⟨(R u1 Z408 1),Z4906,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u27 Z1370 27),Z6072,(R u27 Z1370 27),(R u27 Z1370 27)⟩,⟨(R u49 Z2497 49),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3647⟩,⟨⟨Z573,Z5089,Z573,Z573⟩,⟨(R (R (R Z1629 u16 16) u31 31) u64 64),Z6228,(R (R (R Z1629 u16 16) u31 31) u64 64),(R (R (R Z1629 u16 16) u31 31) u64 64)⟩,⟨(R u124 Z2663 124),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u124 Z2663 124),(R u124 Z2663 124)⟩,Z3879⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4286 u20 20),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z985,(R Z5397 u20 20),Z985,Z985⟩,⟨Z2150,Z6412,Z2150,Z2150⟩,(R u124 Z3092 124)⟩,⟨⟨(R u102 Z291 102),(R (R Z4741 u36 36) u100 100),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1194,(R (R Z5970 u16 16) u80 80),Z1194,Z1194⟩,⟨(R u109 Z2313 109),(R Z6568 u64 64),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3465⟩,⟨⟨Z486,(R Z4937 u20 20),Z486,Z486⟩,⟨Z1453,Z6108,Z1453,Z1453⟩,⟨(R u49 Z2525 49),(R (R Z7053 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3725⟩,⟨⟨(R Z612 u80 80),(R (R Z5138 u36 36) u100 100),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1712,Z6272,Z1712,Z1712⟩,⟨(R u102 Z2770 102),(R (R (R Z7473 u16 16) u64 64) u80 80),(R u102 Z2770 102),(R u102 Z2770 102)⟩,(R (R Z4010 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4349,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1039,Z5459,Z1039,Z1039⟩,⟨Z2183,Z6444,Z2183,Z2183⟩,(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩,⟨⟨Z334,Z4779,Z334,Z334⟩,⟨(R u93 Z1287 93),Z6006,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u45 Z2330 45),Z6614,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3540⟩,⟨⟨Z506,(R (R Z4969 u36 36) u100 100),Z506,Z506⟩,⟨(R u93 Z1490 93),Z6148,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2557 113),(R (R Z7200 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3767⟩,⟨⟨(R Z718 u80 80),Z5209,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u109 (R u102 Z1905 102) 109),(R (R Z6308 u16 16) u80 80),(R u109 (R u102 Z1905 102) 109),(R u109 (R u102 Z1905 102) 109)⟩,⟨(R u120 Z2874 120),(R Z7662 u88 88),(R u120 Z2874 120),(R u120 Z2874 120)⟩,Z4072⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4162,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z5270 u36 36) u100 100),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u39 Z1983 39),(R (R Z6344 u16 16) u80 80),(R u39 Z1983 39),(R u39 Z1983 39)⟩,(R u62 Z2964 62)⟩,⟨⟨(R Z192 u100 100),(R (R Z4514 u36 36) u100 100),(R Z192 u100 100),(R Z192 u100 100)⟩,⟨Z1107,(R (R Z5598 u36 36) u100 100),Z1107,Z1107⟩,⟨Z2233,(R Z6488 u88 88),Z2233,Z2233⟩,Z3327⟩,⟨⟨(R Z378 u16 16),(R (R Z4828 u36 36) u100 100),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1351,Z6048,Z1351,Z1351⟩,⟨Z2466,Z6692,Z2466,Z2466⟩,Z3617⟩,⟨⟨Z551,Z5066,Z551,Z551⟩,⟨(R u93 Z1527 93),Z6196,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2616 113),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3843⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4234,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z932,(R Z5335 u20 20),Z932,Z932⟩,⟨Z2083,Z6382,Z2083,Z2083⟩,(R (R Z3051 u91 91) u127 127)⟩,⟨⟨Z275,(R (R Z4571 u36 36) u100 100),Z275,Z275⟩,⟨Z1152,(R (R Z5769 u36 36) u100 100),Z1152,Z1152⟩,⟨(R u124 Z2271 124),Z6538,(R u124 Z2271 124),(R u124 Z2271 124)⟩,Z3395⟩,⟨⟨(R u65 Z447 65),(R (R Z4911 u36 36) u100 100),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R u27 Z1381 27) u31 31),Z6080,(R (R u27 Z1381 27) u31 31),(R (R u27 Z1381 27) u31 31)⟩,⟨(R u113 Z2507 113),(R (R Z6932 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3682⟩,⟨⟨Z580,Z5096,Z580,Z580⟩,⟨(R Z1655 u80 80),Z6240,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2682 49),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3883⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4293 u20 20),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1018,(R (R Z5421 u36 36) u100 100),Z1018,Z1018⟩,⟨Z2157,Z6420,Z2157,Z2157⟩,(R u124 Z3096 124)⟩,⟨⟨Z300,Z4754,Z300,Z300⟩,⟨(R Z1198 u88 88),Z5978,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u109 Z2317 109),Z6578,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3491⟩,⟨⟨Z492,(R Z4945 u20 20),Z492,Z492⟩,⟨(R u124 Z1457 124),Z6116,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u49 Z2529 49),(R (R Z7075 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3735⟩,⟨⟨(R Z616 u80 80),(R (R Z5150 u36 36) u100 100),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u102 Z1755 102),Z6284,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z2787,(R (R Z7481 u16 16) u80 80),Z2787,Z2787⟩,Z4050⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4369,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u29 Z1044 29),Z5489,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z2187,(R Z6454 u88 88),Z2187,Z2187⟩,(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64)⟩,⟨⟨(R Z348 u103 103),(R Z4788 u20 20),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1310,Z6014,Z1310,Z1310⟩,⟨(R u45 Z2336 45),Z6632,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3547⟩,⟨⟨Z510,(R (R Z4981 u36 36) u100 100),Z510,Z510⟩,⟨(R u93 Z1495 93),Z6156,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2576 49),(R (R Z7305 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3774⟩,⟨⟨Z722,Z5216,Z722,Z722⟩,⟨(R u102 Z1957 102),(R (R Z6313 u16 16) u80 80),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u120 Z2883 120),(R Z7683 u88 88),(R u120 Z2883 120),(R u120 Z2883 120)⟩,(R (R Z4083 u36 36) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4102,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z768,Z5228,Z768,Z768⟩,⟨(R u102 Z1967 102),(R (R Z6320 u16 16) u80 80),(R u102 Z1967 102),(R u102 Z1967 102)⟩,(R u120 (R Z2892 u88 88) 120)⟩,⟨⟨Z172,Z4402,Z172,Z172⟩,⟨(R u93 Z1076 93),Z5516,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2198,(R Z6464 u88 88),Z2198,Z2198⟩,(R u124 (R u120 Z3307 120) 124)⟩,⟨⟨Z353,Z4800,Z353,Z353⟩,⟨Z1323,Z6024,Z1323,Z1323⟩,⟨(R u109 (R u102 Z2360 102) 109),Z6648,(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,Z3575⟩,⟨⟨(R u27 Z522 27),Z5007,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1500,Z6170,Z1500,Z1500⟩,⟨(R u49 Z2587 49),(R (R (R Z7399 u16 16) u80 80) u88 88),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3799⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4190 u20 20),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z905 u20 20),Z5298,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u39 Z1996 39),Z6352,(R u39 Z1996 39),(R u39 Z1996 39)⟩,(R u124 Z2986 124)⟩,⟨⟨(R u65 Z221 65),Z4531,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1127,(R (R Z5611 u36 36) u100 100),Z1127,Z1127⟩,⟨Z2239,Z6500,Z2239,Z2239⟩,Z3337⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4854,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1357,Z6058,Z1357,Z1357⟩,⟨(R Z2484 u80 80),(R (R Z6733 u16 16) u80 80),(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3633⟩,⟨⟨(R Z562 u91 91),(R Z5075 u20 20),(R Z562 u91 91),(R Z562 u91 91)⟩,⟨(R u93 Z1534 93),Z6208,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z7432 u16 16) u80 80) u88 88),(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4259 u20 20),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u27 Z954 27),(R (R (R Z5363 u20 20) u36 36) u100 100),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u109 Z2116 109),Z6396,(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R u124 Z3084 124)⟩,⟨⟨Z284,Z4733,Z284,Z284⟩,⟨Z1164,Z5914,Z1164,Z1164⟩,⟨Z2281,Z6552,Z2281,Z2281⟩,Z3454⟩,⟨⟨Z470,Z4923,Z470,Z470⟩,⟨(R u27 Z1414 27),Z6090,(R u27 Z1414 27),(R u27 Z1414 27)⟩,⟨(R u113 Z2514 113),(R (R Z6944 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3708⟩,⟨⟨Z595,Z5108,Z595,Z595⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6256,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2720 113),(R (R Z7465 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3976⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4316,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1029,(R (R Z5433 u36 36) u100 100),Z1029,Z1029⟩,⟨Z2171,Z6430,Z2171,Z2171⟩,(R u124 Z3102 124)⟩,⟨⟨(R u39 Z318 39),(R Z4768 u20 20),(R u39 Z318 39),(R u39 Z318 39)⟩,⟨Z1215,Z5990,Z1215,Z1215⟩,⟨(R u109 Z2322 109),Z6588,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3500⟩,⟨⟨Z499,Z4955,Z499,Z499⟩,⟨(R (R (R u29 Z1483 29) u31 31) u61 61),Z6132,(R (R (R u29 Z1483 29) u31 31) u61 61),(R (R (R u29 Z1483 29) u31 31) u61 61)⟩,⟨(R u113 Z2550 113),(R (R (R Z7190 u16 16) u80 80) u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3756⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5178,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R (R Z1812 u100 100) u103 103),(R (R Z6296 u16 16) u80 80),(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u120 Z2820 120),(R (R (R Z7488 u16 16) u64 64) u80 80),(R u120 Z2820 120),(R u120 Z2820 120)⟩,Z4062⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4126 u20 20),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z774 u80 80),(R (R Z5237 u36 36) u100 100),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u102 Z1973 102),(R (R Z6328 u16 16) u80 80),(R u102 Z1973 102),(R u102 Z1973 102)⟩,(R u113 Z2921 113)⟩,⟨⟨Z179,(R (R Z4431 u36 36) u100 100),Z179,Z179⟩,⟨Z1095,Z5537,Z1095,Z1095⟩,⟨(R Z2210 u47 47),(R Z6474 u88 88),(R Z2210 u47 47),(R Z2210 u47 47)⟩,Z3317⟩,⟨⟨Z359,Z4808,Z359,Z359⟩,⟨Z1341,Z6034,Z1341,Z1341⟩,⟨(R u109 Z2412 109),Z6660,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3594⟩,⟨⟨Z530,Z5036,Z530,Z530⟩,⟨(R u62 (R u29 Z1504 29) 62),Z6178,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u113 Z2602 113),(R (R Z7404 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3811⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4211,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z921,(R (R (R Z5317 u20 20) u36 36) u100 100),Z921,Z921⟩,⟨Z2030,Z6362,Z2030,Z2030⟩,Z2999⟩,⟨⟨Z244,(R (R Z4562 u36 36) u100 100),Z244,Z244⟩,⟨(R Z1143 u88 88),(R (R Z5710 u36 36) u100 100),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2243,Z6512,Z2243,Z2243⟩,Z3357⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z4884,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨(R u27 Z1364 27),Z6066,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u49 Z2490 49),(R (R Z6785 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3641⟩,⟨⟨Z567,(R Z5082 u20 20),Z567,Z567⟩,⟨Z1606,Z6218,Z1606,Z1606⟩,⟨(R (R (R (R Z2654 u20 20) u36 36) u56 56) u60 60),(R (R Z7438 u16 16) u80 80),(R (R (R (R Z2654 u20 20) u36 36) u56 56) u60 60),(R (R (R (R Z2654 u20 20) u36 36) u56 56) u60 60)⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R (R Z4274 u20 20) u36 36) u100 100),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z972,(R (R (R Z5375 u20 20) u36 36) u100 100),Z972,Z972⟩,⟨Z2136,(R Z6404 u88 88),Z2136,Z2136⟩,(R u124 Z3089 124)⟩,⟨⟨(R u102 Z288 102),Z4737,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R Z1172 u31 31),Z5960,(R Z1172 u31 31),(R Z1172 u31 31)⟩,⟨(R u45 Z2299 45),Z6560,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3462⟩,⟨⟨Z476,Z4930,Z476,Z476⟩,⟨Z1450,Z6102,Z1450,Z1450⟩,⟨Z2522,(R Z6975 u88 88),Z2522,Z2522⟩,Z3719⟩,⟨⟨Z605,(R (R Z5117 u36 36) u100 100),Z605,Z605⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6264,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2757 u38 38) u56 56),(R (R Z7469 u16 16) u80 80),(R (R Z2757 u38 38) u56 56),(R (R Z2757 u38 38) u56 56)⟩,Z3999⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4331 u36 36) u100 100),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1036 u88 88),(R (R Z5454 u36 36) u100 100),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z2179,Z6438,Z2179,Z2179⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z329,Z4773,Z329,Z329⟩,⟨(R u29 (R u27 Z1255 27) 29),Z5998,(R u29 (R u27 Z1255 27) 29),(R u29 (R u27 Z1255 27) 29)⟩,⟨(R u109 Z2326 109),Z6606,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3525⟩,⟨⟨Z503,Z4961,Z503,Z503⟩,⟨(R u93 Z1487 93),Z6142,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2554 113),(R (R Z7195 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3763⟩,⟨⟨Z671,(R Z5202 u20 20),Z671,Z671⟩,⟨(R Z1817 u103 103),(R (R (R Z6302 u16 16) u80 80) u88 88),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u120 Z2869 120),Z7547,(R u120 Z2869 120),(R u120 Z2869 120)⟩,Z4067⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4150 u36 36) u100 100),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z5261,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u39 Z1978 39),(R (R Z6340 u16 16) u80 80),(R u39 Z1978 39),(R u39 Z1978 39)⟩,Z2942⟩,⟨⟨(R Z189 u100 100),Z4445,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1102,Z5566,Z1102,Z1102⟩,⟨Z2223,(R Z6482 u88 88),Z2223,Z2223⟩,Z3323⟩,⟨⟨Z366,Z4819,Z366,Z366⟩,⟨Z1348,(R (R Z6042 u16 16) u80 80),Z1348,Z1348⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),(R Z6672 u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩,Z3614⟩,⟨⟨Z543,Z5059,Z543,Z543⟩,⟨(R u29 Z1508 29),(R Z6188 u88 88),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2613 113),(R (R (R Z7411 u16 16) u80 80) u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4227,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z927,(R Z5329 u20 20),Z927,Z927⟩,⟨(R u102 Z2071 102),Z6376,(R u102 Z2071 102),(R u102 Z2071 102)⟩,(R u63 (R u27 Z3018 27) 63)⟩,⟨⟨Z261,(R (R Z4567 u36 36) u100 100),Z261,Z261⟩,⟨(R Z1147 u88 88),Z5733,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R (R Z2263 u36 36) u60 60),Z6528,(R (R Z2263 u36 36) u60 60),(R (R Z2263 u36 36) u60 60)⟩,Z3373⟩,⟨⟨(R u1 Z414 1),Z4907,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u27 Z1374 27),Z6074,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R u49 Z2499 49),(R (R Z6828 u64 64) u88 88),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3649⟩,⟨⟨Z574,Z5091,Z574,Z574⟩,⟨(R (R (R Z1630 u16 16) u31 31) u64 64),(R (R Z6233 u16 16) u80 80),(R (R (R Z1630 u16 16) u31 31) u64 64),(R (R (R Z1630 u16 16) u31 31) u64 64)⟩,⟨(R u124 (R u120 Z2665 120) 124),(R (R Z7444 u16 16) u80 80),(R u124 (R u120 Z2665 120) 124),(R u124 (R u120 Z2665 120) 124)⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4289 u20 20),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z986 u91 91),(R Z5398 u20 20),(R Z986 u91 91),(R Z986 u91 91)⟩,⟨Z2151,Z6414,Z2151,Z2151⟩,(R u124 Z3093 124)⟩,⟨⟨(R u102 Z292 102),Z4744,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R Z1195 u88 88),(R (R Z5972 u16 16) u80 80),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u109 Z2314 109),Z6570,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3467⟩,⟨⟨Z488,(R Z4938 u20 20),Z488,Z488⟩,⟨(R u124 Z1454 124),(R (R Z6110 u16 16) u80 80),(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R u49 Z2526 49),(R (R Z7068 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3726⟩,⟨⟨(R Z613 u80 80),Z5141,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R (R Z1733 u36 36) u38 38),Z6276,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u120 (R u102 Z2772 102) 120),(R (R Z7477 u16 16) u80 80),(R u120 (R u102 Z2772 102) 120),(R u120 (R u102 Z2772 102) 120)⟩,(R (R Z4011 u36 36) u100 100)⟩⟩,⟨⟨⟨Z139,Z4350,Z139,Z139⟩,⟨(R Z1040 u88 88),(R (R Z5466 u36 36) u100 100),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z2184,(R Z6445 u64 64),Z2184,Z2184⟩,(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩,⟨⟨Z340,(R Z4784 u20 20),Z340,Z340⟩,⟨(R u93 Z1299 93),Z6008,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u62 (R u45 Z2332 45) 62),Z6616,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,Z3542⟩,⟨⟨Z507,Z4973,Z507,Z507⟩,⟨(R u93 Z1491 93),Z6150,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2558 113),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3769⟩,⟨⟨(R Z719 u80 80),Z5211,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u109 (R u102 Z1906 102) 109),(R (R Z6309 u16 16) u80 80),(R u109 (R u102 Z1906 102) 109),(R u109 (R u102 Z1906 102) 109)⟩,⟨(R u120 Z2877 120),(R Z7668 u88 88),(R u120 Z2877 120),(R u120 Z2877 120)⟩,Z4079⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z4163,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z5271 u36 36) u100 100),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u39 Z1984 39),(R (R (R Z6345 u16 16) u64 64) u80 80),(R u39 Z1984 39),(R u39 Z1984 39)⟩,(R u62 Z2965 62)⟩,⟨⟨(R Z193 u100 100),(R (R Z4515 u36 36) u100 100),(R Z193 u100 100),(R Z193 u100 100)⟩,⟨Z1108,Z5601,Z1108,Z1108⟩,⟨Z2235,(R (R Z6489 u64 64) u88 88),Z2235,Z2235⟩,Z3328⟩,⟨⟨Z380,Z4831,Z380,Z380⟩,⟨Z1353,Z6050,Z1353,Z1353⟩,⟨Z2472,Z6694,Z2472,Z2472⟩,Z3618⟩,⟨⟨Z556,Z5067,Z556,Z556⟩,⟨(R u93 Z1528 93),Z6198,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2617 113),(R (R (R Z7423 u16 16) u80 80) u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3845⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4235,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z933,(R Z5341 u20 20),Z933,Z933⟩,⟨(R u45 Z2084 45),Z6384,(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u124 Z3079 124)⟩,⟨⟨(R u102 Z277 102),(R (R Z4572 u36 36) u100 100),(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1154,(R (R Z5774 u36 36) u100 100),Z1154,Z1154⟩,⟨Z2272,Z6544,Z2272,Z2272⟩,Z3413⟩,⟨⟨Z455,Z4915,Z455,Z455⟩,⟨(R (R u27 Z1382 27) u31 31),Z6082,(R (R u27 Z1382 27) u31 31),(R (R u27 Z1382 27) u31 31)⟩,⟨(R u113 Z2508 113),(R (R (R Z6934 u16 16) u80 80) u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3684⟩,⟨⟨Z581,Z5097,Z581,Z581⟩,⟨(R (R Z1656 u80 80) u88 88),Z6242,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u49 Z2688 49),(R (R Z7454 u16 16) u80 80),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3884⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4294 u20 20),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1019,Z5424,Z1019,Z1019⟩,⟨Z2158,Z6422,Z2158,Z2158⟩,(R u124 Z3097 124)⟩,⟨⟨Z308,Z4755,Z308,Z308⟩,⟨(R Z1199 u88 88),Z5980,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u109 Z2318 109),Z6580,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3493⟩,⟨⟨Z495,(R Z4946 u20 20),Z495,Z495⟩,⟨(R u124 Z1458 124),Z6118,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u49 Z2530 49),(R (R Z7077 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3737⟩,⟨⟨(R Z617 u80 80),(R (R Z5151 u36 36) u100 100),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u102 Z1756 102),Z6288,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u63 (R u39 Z2801 39) 63),(R (R (R Z7482 u16 16) u64 64) u80 80),(R u63 (R u39 Z2801 39) 63),(R u63 (R u39 Z2801 39) 63)⟩,Z4051⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4370,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u29 Z1051 29),Z5494,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z2188,(R Z6456 u88 88),Z2188,Z2188⟩,(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64)⟩,⟨⟨(R Z349 u103 103),(R (R (R Z4789 u20 20) u36 36) u100 100),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1311,Z6016,Z1311,Z1311⟩,⟨(R u62 (R u45 Z2339 45) 62),Z6636,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,Z3550⟩,⟨⟨Z511,Z4985,Z511,Z511⟩,⟨(R u93 Z1496 93),Z6158,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2577 49),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3793⟩,⟨⟨(R (R Z746 u16 16) u47 47),Z5217,(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨(R u102 Z1961 102),(R (R Z6314 u16 16) u80 80),(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R u120 (R Z2888 u88 88) 120),(R (R Z7687 u64 64) u88 88),(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩,(R (R Z4084 u36 36) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4104,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z771 u80 80),Z5229,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u102 Z1969 102),(R (R Z6321 u16 16) u80 80),(R u102 Z1969 102),(R u102 Z1969 102)⟩,(R u49 Z2895 49)⟩,⟨⟨Z173,Z4428,Z173,Z173⟩,⟨(R u93 Z1077 93),(R (R Z5532 u36 36) u100 100),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2199,(R Z6468 u88 88),Z2199,Z2199⟩,(R u124 (R u120 Z3308 120) 124)⟩,⟨⟨Z354,Z4802,Z354,Z354⟩,⟨Z1327,(R Z6028 u64 64),Z1327,Z1327⟩,⟨(R u109 Z2362 109),Z6654,(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3579⟩,⟨⟨(R u27 Z524 27),(R (R Z5014 u36 36) u100 100),(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R u29 Z1501 29),Z6172,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2588 49),(R (R Z7400 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3800⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4194,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z906 u20 20),(R Z5313 u20 20),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R (R u39 Z1998 39) u47 47),(R Z6354 u88 88),(R (R u39 Z1998 39) u47 47),(R (R u39 Z1998 39) u47 47)⟩,(R u124 Z2987 124)⟩,⟨⟨(R u65 Z227 65),Z4532,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1138,(R (R Z5612 u36 36) u100 100),Z1138,Z1138⟩,⟨Z2240,Z6502,Z2240,Z2240⟩,Z3339⟩,⟨⟨(R Z401 u80 80),(R (R Z4861 u36 36) u100 100),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1358,Z6060,Z1358,Z1358⟩,⟨(R Z2485 u80 80),(R (R Z6749 u16 16) u80 80),(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3635⟩,⟨⟨(R Z563 u91 91),(R Z5077 u20 20),(R Z563 u91 91),(R Z563 u91 91)⟩,⟨(R u93 Z1581 93),Z6210,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R (R Z2651 u20 20) u36 36) u56 56),(R (R (R (R Z7433 u16 16) u64 64) u80 80) u88 88),(R (R (R Z2651 u20 20) u36 36) u56 56),(R (R (R Z2651 u20 20) u36 36) u56 56)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4262 u20 20),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z959 u20 20),(R Z5366 u20 20),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u109 Z2121 109),(R Z6397 u64 64),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u124 Z3085 124)⟩,⟨⟨Z285,Z4734,Z285,Z285⟩,⟨Z1167,Z5954,Z1167,Z1167⟩,⟨(R u124 Z2284 124),Z6554,(R u124 Z2284 124),(R u124 Z2284 124)⟩,Z3456⟩,⟨⟨Z471,Z4924,Z471,Z471⟩,⟨(R u27 Z1416 27),Z6092,(R u27 Z1416 27),(R u27 Z1416 27)⟩,⟨(R u113 Z2515 113),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3710⟩,⟨⟨Z599,Z5109,Z599,Z599⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6258,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2731,(R (R Z7466 u16 16) u80 80),Z2731,Z2731⟩,Z3983⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4318,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1030,Z5436,Z1030,Z1030⟩,⟨Z2176,Z6432,Z2176,Z2176⟩,(R u124 Z3103 124)⟩,⟨⟨(R u39 Z320 39),Z4769,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨(R (R Z1224 u20 20) u56 56),Z5992,(R (R Z1224 u20 20) u56 56),(R (R Z1224 u20 20) u56 56)⟩,⟨(R u109 Z2323 109),Z6592,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3501⟩,⟨⟨Z500,(R (R Z4956 u36 36) u100 100),Z500,Z500⟩,⟨(R u93 Z1484 93),Z6134,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2551 113),(R (R Z7191 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3758⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z5194 u20 20),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R (R Z1813 u100 100) u103 103),(R (R Z6298 u16 16) u80 80),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R (R Z2839 u103 103) u127 127),(R Z7500 u64 64),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩,Z4063⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4130,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z776,Z5241,Z776,Z776⟩,⟨(R u102 Z1974 102),(R (R Z6330 u16 16) u80 80),(R u102 Z1974 102),(R u102 Z1974 102)⟩,(R u113 Z2928 113)⟩,⟨⟨Z181,(R (R Z4432 u36 36) u100 100),Z181,Z181⟩,⟨Z1096,(R (R Z5544 u36 36) u100 100),Z1096,Z1096⟩,⟨(R Z2211 u47 47),(R Z6476 u88 88),(R Z2211 u47 47),(R Z2211 u47 47)⟩,Z3318⟩,⟨⟨Z360,Z4813,Z360,Z360⟩,⟨Z1342,Z6036,Z1342,Z1342⟩,⟨(R u109 Z2421 109),Z6664,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3595⟩,⟨⟨(R u27 Z531 27),Z5042,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u29 Z1505 29),Z6180,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2604 113),(R (R Z7406 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3813⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4213 u36 36) u100 100),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z923,(R Z5321 u20 20),Z923,Z923⟩,⟨(R u39 Z2039 39),Z6366,(R u39 Z2039 39),(R u39 Z2039 39)⟩,(R u63 Z3011 63)⟩,⟨⟨Z247,(R (R Z4563 u36 36) u100 100),Z247,Z247⟩,⟨(R Z1144 u88 88),(R (R Z5711 u36 36) u100 100),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2246,Z6516,Z2246,Z2246⟩,Z3359⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z4904,(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨(R u27 Z1368 27),Z6068,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u49 Z2495 49),(R (R Z6786 u16 16) u80 80),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3642⟩,⟨⟨Z568,(R Z5083 u20 20),Z568,Z568⟩,⟨(R (R Z1627 u16 16) u31 31),Z6220,(R (R Z1627 u16 16) u31 31),(R (R Z1627 u16 16) u31 31)⟩,⟨(R u124 (R u120 Z2659 120) 124),(R (R Z7439 u16 16) u80 80),(R u124 (R u120 Z2659 120) 124),(R u124 (R u120 Z2659 120) 124)⟩,Z3876⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R (R Z4275 u20 20) u36 36) u100 100),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z983 u91 91),(R (R (R Z5376 u20 20) u36 36) u100 100),(R Z983 u91 91),(R Z983 u91 91)⟩,⟨Z2139,Z6408,Z2139,Z2139⟩,(R u124 Z3090 124)⟩,⟨⟨(R u102 Z289 102),Z4738,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1186,Z5962,Z1186,Z1186⟩,⟨(R u45 Z2301 45),Z6562,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3463⟩,⟨⟨Z478,Z4931,Z478,Z478⟩,⟨Z1451,Z6104,Z1451,Z1451⟩,⟨(R u49 Z2523 49),Z7011,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3722⟩,⟨⟨Z606,Z5120,Z606,Z606⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6268,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u120 (R u102 Z2763 102) 120),(R (R Z7470 u16 16) u80 80),(R u120 (R u102 Z2763 102) 120),(R u120 (R u102 Z2763 102) 120)⟩,Z4008⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4332 u36 36) u100 100),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1037 u88 88),Z5457,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z2180,Z6440,Z2180,Z2180⟩,(R u62 Z3175 62)⟩,⟨⟨Z331,(R (R Z4774 u36 36) u100 100),Z331,Z331⟩,⟨(R u29 (R u27 Z1267 27) 29),Z6000,(R u29 (R u27 Z1267 27) 29),(R u29 (R u27 Z1267 27) 29)⟩,⟨(R u109 Z2328 109),Z6608,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3531⟩,⟨⟨Z504,Z4966,Z504,Z504⟩,⟨(R u93 Z1488 93),Z6144,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2555 113),(R (R Z7197 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3764⟩,⟨⟨(R Z694 u16 16),(R Z5203 u20 20),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u45 (R u39 Z1885 39) 45),(R (R (R Z6304 u16 16) u80 80) u88 88),(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨(R u120 Z2871 120),(R (R Z7577 u64 64) u88 88),(R u120 Z2871 120),(R u120 Z2871 120)⟩,Z4070⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4151 u36 36) u100 100),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z5262,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u39 Z1980 39),(R (R Z6341 u16 16) u80 80),(R u39 Z1980 39),(R u39 Z1980 39)⟩,Z2946⟩,⟨⟨(R Z190 u100 100),Z4448,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1105,Z5567,Z1105,Z1105⟩,⟨Z2224,(R Z6484 u88 88),Z2224,Z2224⟩,Z3324⟩,⟨⟨Z369,Z4821,Z369,Z369⟩,⟨Z1349,(R (R Z6044 u16 16) u80 80),Z1349,Z1349⟩,⟨(R (R (R Z2459 u16 16) u47 47) u64 64),Z6676,(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64)⟩,Z3615⟩,⟨⟨Z545,Z5062,Z545,Z545⟩,⟨(R u62 (R u29 Z1509 29) 62),Z6192,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u113 Z2614 113),(R (R Z7418 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4231,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z930,(R (R (R Z5330 u20 20) u36 36) u100 100),Z930,Z930⟩,⟨(R u120 (R u102 Z2072 102) 120),Z6378,(R u120 (R u102 Z2072 102) 120),(R u120 (R u102 Z2072 102) 120)⟩,(R u124 Z3028 124)⟩,⟨⟨Z268,(R (R Z4568 u36 36) u100 100),Z268,Z268⟩,⟨Z1148,Z5738,Z1148,Z1148⟩,⟨(R (R Z2266 u36 36) u60 60),Z6534,(R (R Z2266 u36 36) u60 60),(R (R Z2266 u36 36) u60 60)⟩,Z3375⟩,⟨⟨(R u65 Z434 65),Z4908,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u27 Z1376 27),Z6076,(R u27 Z1376 27),(R u27 Z1376 27)⟩,⟨(R u49 Z2505 49),(R (R Z6886 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3651⟩,⟨⟨Z575,(R (R Z5092 u36 36) u100 100),Z575,Z575⟩,⟨(R (R (R Z1631 u16 16) u31 31) u64 64),(R (R Z6236 u16 16) u80 80),(R (R (R Z1631 u16 16) u31 31) u64 64),(R (R (R Z1631 u16 16) u31 31) u64 64)⟩,⟨(R u120 Z2667 120),(R (R Z7446 u16 16) u80 80),(R u120 Z2667 120),(R u120 Z2667 120)⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4290 u20 20),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z988 u91 91),(R Z5403 u20 20),(R Z988 u91 91),(R Z988 u91 91)⟩,⟨Z2152,Z6416,Z2152,Z2152⟩,(R u124 Z3094 124)⟩,⟨⟨(R u102 Z293 102),Z4751,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R Z1196 u88 88),Z5974,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u109 Z2315 109),Z6572,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3488⟩,⟨⟨Z489,(R Z4939 u20 20),Z489,Z489⟩,⟨(R u124 Z1455 124),(R (R Z6112 u16 16) u80 80),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u49 Z2527 49),(R (R (R Z7070 u16 16) u80 80) u88 88),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3729⟩,⟨⟨(R Z614 u80 80),Z5142,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R (R Z1735 u36 36) u38 38),Z6280,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u120 Z2773 120),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u120 Z2773 120),(R u120 Z2773 120)⟩,(R (R Z4012 u36 36) u100 100)⟩⟩,⟨⟨⟨Z141,Z4351,Z141,Z141⟩,⟨(R Z1041 u88 88),(R (R Z5468 u36 36) u100 100),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z2185,(R Z6448 u64 64),Z2185,Z2185⟩,(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩,⟨⟨Z343,(R Z4785 u20 20),Z343,Z343⟩,⟨(R Z1304 u91 91),Z6010,(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R u45 Z2333 45),Z6622,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3545⟩,⟨⟨Z508,Z4974,Z508,Z508⟩,⟨(R u93 Z1492 93),Z6152,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2574,(R (R (R Z7295 u16 16) u80 80) u88 88),Z2574,Z2574⟩,Z3771⟩,⟨⟨(R Z720 u80 80),(R (R Z5212 u36 36) u100 100),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u102 Z1951 102),(R (R Z6310 u16 16) u80 80),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u120 Z2878 120),(R (R Z7672 u64 64) u88 88),(R u120 Z2878 120),(R u120 Z2878 120)⟩,Z4080⟩⟩⟩,⟨⟨⟨⟨Z35,Z4164,Z35,Z35⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z5272 u36 36) u100 100),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u39 Z1987 39),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u39 Z1987 39),(R u39 Z1987 39)⟩,(R Z2970 u60 60)⟩,⟨⟨(R u1 Z195 1),(R (R Z4516 u36 36) u100 100),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1111,Z5602,Z1111,Z1111⟩,⟨Z2236,(R (R Z6492 u64 64) u88 88),Z2236,Z2236⟩,Z3331⟩,⟨⟨Z383,Z4833,Z383,Z383⟩,⟨Z1354,Z6052,Z1354,Z1354⟩,⟨Z2478,Z6696,Z2478,Z2478⟩,Z3619⟩,⟨⟨(R Z559 u91 91),Z5068,(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R u93 Z1529 93),Z6200,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨Z2626,(R (R (R Z7425 u16 16) u80 80) u88 88),Z2626,Z2626⟩,Z3847⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4254 u20 20),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z934,(R (R (R Z5342 u20 20) u36 36) u100 100),Z934,Z934⟩,⟨Z2107,Z6386,Z2107,Z2107⟩,(R u124 Z3081 124)⟩,⟨⟨Z281,Z4651,Z281,Z281⟩,⟨Z1155,Z5838,Z1155,Z1155⟩,⟨(R u124 Z2274 124),Z6546,(R u124 Z2274 124),(R u124 Z2274 124)⟩,Z3417⟩,⟨⟨Z459,Z4916,Z459,Z459⟩,⟨(R (R u27 Z1383 27) u31 31),Z6084,(R (R u27 Z1383 27) u31 31),(R (R u27 Z1383 27) u31 31)⟩,⟨(R u113 Z2509 113),(R (R Z6935 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3694⟩,⟨⟨Z585,Z5102,Z585,Z585⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z6246 u88 88),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R Z2705 u61 61),(R (R Z7459 u16 16) u80 80),(R Z2705 u61 61),(R Z2705 u61 61)⟩,Z3885⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4296 u20 20),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1023,Z5425,Z1023,Z1023⟩,⟨Z2159,Z6424,Z2159,Z2159⟩,(R u124 Z3098 124)⟩,⟨⟨(R u39 Z309 39),Z4757,(R u39 Z309 39),(R u39 Z309 39)⟩,⟨Z1203,(R Z5984 u88 88),Z1203,Z1203⟩,⟨(R u109 Z2319 109),Z6582,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3495⟩,⟨⟨Z496,(R Z4947 u20 20),Z496,Z496⟩,⟨(R u124 Z1459 124),Z6120,(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R u49 Z2531 49),(R (R Z7080 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3738⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z5152 u36 36) u100 100),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R Z1762 u100 100),(R Z6292 u64 64),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u63 (R u39 Z2804 39) 63),(R (R Z7484 u16 16) u80 80),(R u63 (R u39 Z2804 39) 63),(R u63 (R u39 Z2804 39) 63)⟩,Z4055⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R (R Z4381 u36 36) u100 100),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R u29 Z1057 29),Z5510,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z2189,(R Z6458 u88 88),Z2189,Z2189⟩,(R (R u63 (R (R (R Z3234 u31 31) u47 47) u61 61) 63) u64 64)⟩,⟨⟨(R Z350 u103 103),(R Z4792 u20 20),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1317,Z6018,Z1317,Z1317⟩,⟨(R u109 Z2356 109),Z6638,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3564⟩,⟨⟨Z512,(R (R Z5002 u36 36) u100 100),Z512,Z512⟩,⟨(R u93 Z1497 93),Z6162,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2578 49),(R Z7331 u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3794⟩,⟨⟨(R (R (R Z747 u16 16) u31 31) u47 47),Z5222,(R (R (R Z747 u16 16) u31 31) u47 47),(R (R (R Z747 u16 16) u31 31) u47 47)⟩,⟨(R u102 Z1962 102),(R (R Z6316 u16 16) u80 80),(R u102 Z1962 102),(R u102 Z1962 102)⟩,(R u120 (R Z2889 u88 88) 120),Z4094⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28253 ok28253)
