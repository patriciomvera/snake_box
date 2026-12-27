import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s11389 : Store4 := (node (node (node (node (node (lf 9518673074317735018500) (lf 1679437) (lf 138549404860480) (lf 7969669061156398088212)) (node (lf 95117487743109) (lf 14765670602) (lf 954848888547180572) (lf 95117487743109)) (node (lf 153937533648916) (lf 1024123) (lf 9298113870836938735660) (lf 153937533648916)) (node (lf 35737416605737) (lf 3514795) (lf 9298167937122211463254) (lf 35737416605737))) (node (node (lf 2483134469) (lf 16309199059) (lf 8264898028930557345808) (lf 101165136478230)) (node (lf 9346855575561) (lf 16980353181) (lf 1135006070465789982) (lf 9346855575561)) (node (lf 15100780689) (lf 3375385) (lf 900818886352961588) (lf 15100780689)) (node (lf 1396146124410372118) (lf 774708756574732316) (lf 7305586267904576503816) (lf 1396146124410372118))) (node (node (lf 4765048839) (lf 1761367) (lf 918813493921579024) (lf 101166076002340)) (node (lf 115458788458643) (lf 827429) (lf 1008922871206674462) (lf 115458788458643)) (node (lf 11275657378) (lf 3309863) (lf 918844280247222326) (lf 11275657378)) (node (lf 8389107757) (lf 92369915854888) (lf 891813890416492552) (lf 8389107757))) (node (node (lf 110512261177481) (lf 729173) (lf 963856087935860764) (lf 118753162035248)) (node (lf 954862087519248530) (lf 1990867) (lf 94562295332908) (lf 954862087519248530)) (node (lf 26941055082509) (lf 3440961) (lf 1135019264605519936) (lf 26941055082509)) (node (lf 1646665) (lf 116559171977262) (lf 101164465389580) (lf 1646665)))) (node (node (node (lf 1335429) (lf 120960038027404) (lf 1135023665269669972) (lf 101165002522644)) (node (lf 112711552868493) (lf 8389369941) (lf 9298059818845317169180) (lf 112711552868493)) (node (lf 253979) (lf 1024097) (lf 109955995140142) (lf 253979)) (node (lf 11215841098488869093392) (lf 3449251) (lf 828739306377019400) (lf 11215841098488869093392))) (node (node (lf 11074084997) (lf 1744981) (lf 7527046280379342618640) (lf 891813891356016662)) (node (lf 26939175837705) (lf 1843297) (lf 123151745204254) (lf 26939175837705)) (node (lf 303139) (lf 3375389) (lf 1135006070465888308) (lf 303139)) (node (lf 1515700) (lf 89620667170844) (lf 7969732104954111623176) (lf 1515700))) (node (node (lf 10134610055) (lf 119311441748167) (lf 9298059812248247402512) (lf 891802891542118436)) (node (lf 3557007381) (lf 1646761) (lf 1135030259721961502) (lf 3557007381)) (node (lf 26940786663461) (lf 3178801) (lf 963882476215304246) (lf 26940786663461)) (node (lf 1663171) (lf 1134999476013858856) (lf 891787498379329544) (lf 1663171))) (node (node (lf 900812294115631236) (lf 123709622509769) (lf 7379472334386467536924) (lf 134152767570000)) (node (lf 5838725143) (lf 7852433461) (lf 7527082324569524437036) (lf 5838725143)) (node (lf 11611177100) (lf 3195205) (lf 1008923970718318656) (lf 11611177100)) (node (lf 5973352521) (lf 1135006073083625524) (lf 6124994650483552600078) (lf 5973352521)))) (node (node (node (lf 1597575) (lf 1654926) (lf 79168461324304) (lf 972858889278717972)) (node (lf 7527046286980775231620) (lf 15101305045) (lf 900814488306286622) (lf 7527046286980775231620)) (node (lf 10478164998020038606868) (lf 3219847) (lf 954873077803057198) (lf 10478164998020038606868)) (node (lf 11363716799950764785684) (lf 3416479) (lf 7305550239107557474312) (lf 11363716799950764785684))) (node (node (lf 738671712145571973) (lf 134704738771155) (lf 918813493921431568) (lf 1098979474215436310)) (node (lf 79724190736521) (lf 843877) (lf 117653516058654) (lf 79724190736521)) (node (lf 88255274378863047984037892) (lf 3522845) (lf 8265096207105371308084) (lf 88255274378863047984037892)) (node (lf 11585104750432842235930) (lf 1134996726765027356) (lf 747672310303211528) (lf 11585104750432842235930))) (node (node (lf 13356032135) (lf 14564384919) (lf 8265105194513416765456) (lf 101166210220070)) (node (lf 99516339626131) (lf 1925325) (lf 1008898681950552104) (lf 99516339626131)) (node (lf 12416524455) (lf 3359031) (lf 1135030259721961526) (lf 12416524455)) (node (lf 1459221260487163908) (lf 900814494413422636) (lf 74774173319176) (lf 1459221260487163908))) (node (node (lf 111060205011083) (lf 123159866687688) (lf 8264916049926136627228) (lf 1098987168514834502)) (node (lf 117657878806662) (lf 139104664330421) (lf 1135001672419377196) (lf 117657878806662)) (node (lf 25841409253391) (lf 3457357) (lf 9298113886230101524552) (lf 25841409253391)) (node (lf 119310502125705) (lf 138549404860470) (lf 675618016813301774) (lf 119310502125705)))) (node (node (node (lf 1335443) (lf 1513262256791027728) (lf 1134986279256309776) (lf 828753600967917590)) (node (lf 9731956875) (lf 14832804045) (lf 109955994992670) (lf 9731956875)) (node (lf 1288046537603203086) (lf 3293449) (lf 1135019264605519918) (lf 1288046537603203086)) (node (lf 134152768102564) (lf 89619861864464) (lf 666607517010395144) (lf 134152768102564))) (node (node (lf 4764803079) (lf 134704738771093) (lf 7822230214356251344912) (lf 972859990266806294)) (node (lf 79724123619464) (lf 1990819) (lf 1135017065582231582) (lf 79724123619464)) (node (lf 810740302977712260) (lf 3195173) (lf 116553870213174) (lf 810740302977712260)) (node (lf 8389140541) (lf 116559171977246) (lf 891787497708060680) (lf 8389140541))) (node (node (lf 4899086345) (lf 5973401685) (lf 85764994220060) (lf 118759604551728)) (node (lf 117110136348821) (lf 2072749) (lf 9298059825442386935848) (lf 117110136348821)) (node (lf 828755251310133384) (lf 3391803) (lf 1008916274136809536) (lf 828755251310133384)) (node (lf 1468229558448218118) (lf 1135001675037114412) (lf 828743704692031500) (lf 1468229558448218118))) (node (node (lf 42334217707533) (lf 1007711) (lf 900805692213346332) (lf 42334217707533)) (node (lf 1543675913) (lf 138554908508340) (lf 7822338316140471222316) (lf 1543675913)) (node (lf 26941189365777) (lf 3539287) (lf 9298113888429124780108) (lf 26941189365777)) (node (lf 1663051) (lf 112161125400640) (lf 972878684111962126) (lf 1663051))))) (node (node (node (node (lf 1106053) (lf 5436448843) (lf 954875282128011340) (lf 738671708118220820)) (node (lf 112709673787525) (lf 1810525) (lf 1008892084880932892) (lf 112709673787525)) (node (lf 153937533648904) (lf 2072701) (lf 9298167914032467279916) (lf 153937533648904)) (node (lf 26941055115281) (lf 3482023) (lf 972858891627593748) (lf 26941055115281))) (node (node (lf 303109) (lf 14295916691) (lf 774698303832293392) (lf 82468741185558)) (node (lf 26939175854089) (lf 6510338135) (lf 4295409694) (lf 26939175854089)) (node (lf 1278096) (lf 3408153) (lf 954862082686713908) (lf 1278096)) (node (lf 170427993702422) (lf 89620667023388) (lf 675614716265152520) (lf 170427993702422))) (node (node (lf 9597689991) (lf 12617996333166656897046) (lf 963849490866372624) (lf 90165322580004)) (node (lf 1220629) (lf 7449927751) (lf 1135023662652096542) (lf 1220629)) (node (lf 92370185240710) (lf 3326247) (lf 963880277192015926) (lf 92370185240710)) (node (lf 8389107741) (lf 92369916002344) (lf 101164197216264) (lf 8389107741))) (node (node (lf 756683911430455428) (lf 794713) (lf 6641584557038233780252) (lf 108863999836230)) (node (lf 954862087049461892) (lf 2007157) (lf 900814488306303020) (lf 954862087049461892)) (node (lf 11068316686594672508964) (lf 3473729) (lf 963886874261880896) (lf 11068316686594672508964)) (node (lf 5436416071) (lf 123156241842222) (lf 101164465651724) (lf 5436416071)))) (node (node (node (lf 1138823) (lf 13624729743) (lf 1135024764781297750) (lf 972878684514615316)) (node (lf 95118293049477) (lf 6241820701) (lf 9298077833243826683932) (lf 95118293049477)) (node (lf 1286173) (lf 1024065) (lf 117653516058670) (lf 1286173)) (node (lf 3691421747) (lf 3187075) (lf 630578719991365640) (lf 3691421747))) (node (node (lf 10000375941) (lf 7852466261) (lf 7895981161854204739600) (lf 101165136740374)) (node (lf 44531361882121) (lf 12986944728738600517712) (lf 138546787041310) (lf 44531361882121)) (node (lf 319523) (lf 3391773) (lf 7527172400960118521908) (lf 319523)) (node (lf 1515688) (lf 918823944650850332) (lf 9002749773083725561864) (lf 1515688))) (node (node (lf 11208351879) (lf 14564384979) (lf 7896125277042280857616) (lf 972867685371740196)) (node (lf 5704491029) (lf 1638568) (lf 774711497971826728) (lf 5704491029)) (node (lf 22542605918217) (lf 3211569) (lf 1135019264605519926) (lf 22542605918217)) (node (lf 1728707) (lf 94568939110444) (lf 7969885227341442498568) (lf 1728707))) (node (node (lf 1006739467) (lf 123709622493385) (lf 7527046286976412385308) (lf 1098997068683182168)) (node (lf 5838921751) (lf 139104664576213) (lf 900814488306368556) (lf 5838921751)) (node (lf 26941189316623) (lf 3162439) (lf 1135024762163740736) (lf 26941189316623)) (node (lf 5436416009) (lf 10939269174) (lf 675618012652552206) (lf 5436416009)))) (node (node (node (lf 1204363) (lf 1622158) (lf 79169132412944) (lf 828752501456273430)) (node (lf 1171471) (lf 15101305037) (lf 918828887084204062) (lf 1171471)) (node (lf 10478164998020038606860) (lf 3449251) (lf 963880277192015918) (lf 10478164998020038606860)) (node (lf 101716973625493) (lf 3539325) (lf 639585919246123016) (lf 101716973625493))) (node (node (lf 1105927) (lf 119311307530389) (lf 963849490866225168) (lf 891795194960723990)) (node (lf 9731956877) (lf 827427) (lf 123151745286174) (lf 9731956877)) (node (lf 99517413531813) (lf 3359007) (lf 9298167918430513791028) (lf 99517413531813)) (node (lf 4362575925) (lf 94568939094046) (lf 7969741112153366380552) (lf 4362575925))) (node (node (lf 7305658333200028598407) (lf 14430036119) (lf 9298122862643030704144) (lf 1098969576328527910)) (node (lf 117110136283283) (lf 1925293) (lf 7822230227550390878248) (lf 117110136283283)) (node (lf 12416524453) (lf 3424567) (lf 918844280247222336) (lf 12416524453)) (node (lf 1459221260487196676) (lf 954857689941966892) (lf 1098953083654373384) (lf 1459221260487196676))) (node (node (lf 1155085) (lf 123159866671304) (lf 9297933718055750565916) (lf 1098997064119550032)) (node (lf 14362534034) (lf 138554908754132) (lf 7822320301741961707564) (lf 14362534034)) (node (lf 61026049777679) (lf 3178833) (lf 8265105225299742343240) (lf 61026049777679)) (node (lf 13490512009) (lf 109955995140131) (lf 738668409583337486) (lf 13490512009)))) (node (node (node (lf 7158066364012550996100) (lf 5839167571) (lf 6346436645261274316816) (lf 7305658333195195957270)) (node (lf 9731956871) (lf 16980353237) (lf 112155286683678) (lf 9731956871)) (node (lf 10551960965571011592206) (lf 3326217) (lf 1135023662652096558) (lf 10551960965571011592206)) (node (lf 134152768102548) (lf 1134996725959720976) (lf 6124994647185017716744) (lf 134152768102548))) (node (node (lf 2617368583) (lf 1098999269854716114) (lf 9297969740255699828752) (lf 828753601907441700)) (node (lf 10134659219) (lf 133056612024482) (lf 954875276826345502) (lf 10134659219)) (node (lf 30239724216359) (lf 3162407) (lf 117653516058678) (lf 30239724216359)) (node (lf 4094074925) (lf 123156241842206) (lf 74772159791112) (lf 4094074925))) (node (node (lf 79791760605864921497911300) (lf 5973401685) (lf 85765531090972) (lf 12348932144)) (node (lf 117110136283269) (lf 1679533) (lf 9298077839840896450600) (lf 117110136283269)) (node (lf 3154485291) (lf 3350935) (lf 1135017065582231616) (lf 3154485291)) (node (lf 12027736550504451858438) (lf 10939187246) (lf 675616913140924428) (lf 12027736550504451858438))) (node (node (lf 42334217805837) (lf 104576584825608356753915930) (lf 963856087936057372) (lf 42334217805837)) (node (lf 5972877333) (lf 1990871) (lf 7896125292435443646508) (lf 5972877333)) (node (lf 35737416622121) (lf 3359067) (lf 9298122895628379537484) (lf 35737416622121)) (node (lf 1679563) (lf 116559171977280) (lf 891790796914212878) (lf 1679563))))) (node (node (node (node (lf 1138821) (lf 5436448781) (lf 1135019267223158860) (lf 972858889278455828)) (node (lf 95118293082253) (lf 6510321741) (lf 1134992876326354972) (lf 95118293082253)) (node (lf 153937533632520) (lf 14020088513050675216444) (lf 900818886352863278) (lf 153937533632520)) (node (lf 35737416605713) (lf 3252619) (lf 101165137092630) (lf 35737416605713))) (node (node (lf 9463472261) (lf 16309215443) (lf 774698305040252944) (lf 972859988790083606)) (node (lf 44531361898505) (lf 6510338079) (lf 109955995058206) (lf 44531361898505)) (node (lf 1835164) (lf 3424537) (lf 963869282075672628) (lf 1835164)) (node (lf 170427993604118) (lf 810737553593761820) (lf 828752500516749320) (lf 170427993604118))) (node (node (lf 10134560903) (lf 12617969311018801217558) (lf 1008885487811166224) (lf 1098968476816900132)) (node (lf 1946329107) (lf 7449927719) (lf 1008923970718318622) (lf 1946329107)) (node (lf 11208507526) (lf 3391789) (lf 1008916274136809526) (lf 11208507526)) (node (lf 175926223011888) (lf 918826693899681832) (lf 972878683709308936) (lf 175926223011888))) (node (node (lf 900799099506311300) (lf 729161) (lf 7822176177757792567324) (lf 1098987173078532166)) (node (lf 954862087519248516) (lf 8389566549) (lf 918828887084220460) (lf 954862087519248516)) (node (lf 11068316686594672508940) (lf 3547567) (lf 1008922871206674496) (lf 11068316686594672508940)) (node (lf 5973286983) (lf 138549404860462) (lf 972878683977744396) (lf 5973286983)))) (node (node (node (lf 1204359) (lf 1654982) (lf 1135030262339436640) (lf 101165002768404)) (node (lf 7526974222789667537028) (lf 6241755165) (lf 9298122869240100470812) (lf 7526974222789667537028)) (node (lf 10478020865789331144716) (lf 794689) (lf 123151745286190) (lf 10478020865789331144716)) (node (lf 64324987412517) (lf 3219847) (lf 5534662808028219293704) (lf 64324987412517))) (node (node (lf 11074117765) (lf 5973385237) (lf 79169132544016) (lf 972878684648833046)) (node (lf 44533509398541) (lf 15101305049) (lf 109955995140126) (lf 44533509398541)) (node (lf 1351843) (lf 3440925) (lf 9298059832039456702516) (lf 1351843)) (node (lf 12416614568) (lf 954852741669879836) (lf 828753600028393480) (lf 12416614568))) (node (node (lf 13355835527) (lf 14564384967) (lf 9298077826646756917264) (lf 90167336108068)) (node (lf 5704687637) (lf 1925323) (lf 774711499179786280) (lf 5704687637)) (node (lf 26940786663433) (lf 3244337) (lf 1008923970718318646) (lf 26940786663433)) (node (lf 5704884297) (lf 94568939175980) (lf 9002902895471056437256) (lf 5704884297))) (node (node (lf 9597722763) (lf 123159866687700) (lf 7822194192156302082076) (lf 134152767570030)) (node (lf 47832447049751) (lf 139104664576181) (lf 918828887084285996) (lf 47832447049751)) (node (lf 61026184060967) (lf 3211591) (lf 1135030259721961536) (lf 61026184060967)) (node (lf 5973286921) (lf 116559171977270) (lf 828744804337893390) (lf 5973286921)))) (node (node (node (lf 1335435) (lf 53331750395977) (lf 900799095143383056) (lf 738672807629848598)) (node (lf 25840603766799) (lf 16980386013) (lf 954857684640038942) (lf 25840603766799)) (node (lf 10537312397) (lf 3178761) (lf 1135017065582231598) (lf 10537312397)) (node (lf 134702591025301) (lf 3383707) (lf 7969633025762309292040) (lf 134702591025301))) (node (node (lf 1543577607) (lf 134705007239381) (lf 1008885487811018768) (lf 972859988790345750)) (node (lf 9731956873) (lf 1990891) (lf 138546787123230) (lf 9731956873)) (node (lf 810742502202319010) (lf 3408159) (lf 109955995140150) (lf 810742502202319010)) (node (lf 4362575917) (lf 10939121694) (lf 9002758780282980319240) (lf 4362575917))) (node (node (lf 1122313) (lf 1777753) (lf 9298167898639304491024) (lf 891803991053746214)) (node (lf 99516339626117) (lf 16980467917) (lf 9297969753449839362088) (lf 99516339626117)) (node (lf 11342749833) (lf 3506487) (lf 954873077803057216) (lf 11342749833)) (node (lf 1630279) (lf 1008900885470511148) (lf 9002983960264349253640) (lf 1630279))) (node (node (lf 42333143932939) (lf 1007709) (lf 900805692213280796) (lf 42333143932939)) (node (lf 14362534022) (lf 138554908754100) (lf 7896107278036934131756) (lf 14362534022)) (node (lf 26941189365801) (lf 3424599) (lf 9298122893429356281928) (lf 26941189365801)) (node (lf 14564270217) (lf 109962102112320) (lf 101164599607310) (lf 14564270217)))) (node (node (node (lf 1409359877) (lf 5839151123) (lf 756683905322778640) (lf 747680006884605974)) (node (lf 79174434898054) (lf 14832803997) (lf 116553870065694) (lf 79174434898054)) (node (lf 1288081172555055126) (lf 3244303) (lf 1135024762163740718) (lf 1288081172555055126)) (node (lf 134152566636692) (lf 89620666892316) (lf 675614714117668872) (lf 134152566636692))) (node (node (lf 2617434119) (lf 9003002018649834406036) (lf 900799095143579664) (lf 747687703466000420)) (node (lf 14161191059) (lf 958565) (lf 963882476215304222) (lf 14161191059)) (node (lf 88859811084653856798556166) (lf 3211559) (lf 123151745286198) (lf 88859811084653856798556166)) (node (lf 4094074909) (lf 138549404860446) (lf 972852292208689160) (lf 4094074909))) (node (node (lf 92918464454791) (lf 6510288983) (lf 900805692213149724) (lf 134152767569968)) (node (lf 810733704834072708) (lf 138554170245292) (lf 9298113868637915480104) (lf 810733704834072708)) (node (lf 1417261) (lf 3375425) (lf 963882476215304256) (lf 1417261)) (node (lf 14430052551) (lf 10939269166) (lf 828744804203675660) (lf 14430052551))) (node (node (lf 95117487743115) (lf 1810635) (lf 900805692213428252) (lf 95117487743115)) (node (lf 5972877321) (lf 1982678) (lf 8265060173910305767468) (lf 5972877321)) (node (lf 26941189333009) (lf 3318163) (lf 8265105231896812109908) (lf 26941189333009)) (node (lf 1925323) (lf 117658683621440) (lf 828744804740546580) (lf 1925323))))) (node (node (node (node (lf 1204357) (lf 12249052440094493458444) (lf 1008922875703066708) (lf 891813891221798932)) (node (lf 112710479126669) (lf 8389402717) (lf 7896107269240841109532) (lf 112710479126669)) (node (lf 237595) (lf 16980541660) (lf 109955995058222) (lf 237595)) (node (lf 35737416572945) (lf 3375481) (lf 972859991139221526) (lf 35737416572945))) (node (node (lf 10000343173) (lf 14430134419) (lf 7379472327789397770256) (lf 82470754451478)) (node (lf 44533509398543) (lf 6376054815) (lf 112155286749214) (lf 44533509398543)) (node (lf 1835152) (lf 3522841) (lf 1008905279020466228) (lf 1835152)) (node (lf 12416614568) (lf 89620667088924) (lf 738665111048454152) (lf 12416614568))) (node (node (lf 13355786375) (lf 12617996333166656798742) (lf 7822320286348798918672) (lf 101166076264484)) (node (lf 1946329093) (lf 6912794663) (lf 1135024762163740702) (lf 1946329093)) (node (lf 1384489) (lf 3457325) (lf 1135017065582231606) (lf 1384489)) (node (lf 1630403) (lf 1008898686447255592) (lf 101164197462024) (lf 1630403))) (node (node (lf 900812294115631238) (lf 123709622509781) (lf 774704902110019612) (lf 118759604551760)) (node (lf 3691241495) (lf 8389566517) (lf 7379508371979579588652) (lf 3691241495)) (node (lf 11611185293) (lf 3178821) (lf 1135023662652096576) (lf 11611185293)) (node (lf 4899528713) (lf 954862087988478004) (lf 828743704826249230) (lf 4899528713)))) (node (node (node (lf 1335431) (lf 13557612686) (lf 7895909104260166680592) (lf 1098979474081218580)) (node (lf 7527046280383705464964) (lf 8389369885) (lf 9298167905236374257692) (lf 7527046280383705464964)) (node (lf 10478164980977407000588) (lf 3195139) (lf 138546787123246) (lf 10478164980977407000588)) (node (lf 11363464594523139899412) (lf 3391869) (lf 828740405888663560) (lf 11363464594523139899412))) (node (node (lf 11074183301) (lf 7852433429) (lf 900799095143514128) (lf 101165136986134)) (node (lf 44533509398537) (lf 15101296856) (lf 116553870213150) (lf 44533509398537)) (node (lf 1368227) (lf 3473693) (lf 9298077846437966217268) (lf 1368227)) (node (lf 499763) (lf 963859940924637212) (lf 7305658325498614562824) (lf 499763))) (node (node (lf 13355901063) (lf 119311441649815) (lf 9298113855443775946768) (lf 1098968476817162276)) (node (lf 83418980840616371454885892) (lf 2072811) (lf 92363272077352) (lf 83418980840616371454885892)) (node (lf 26940786647049) (lf 3391797) (lf 1135024762163740726) (lf 26940786647049)) (node (lf 1459221259950292996) (lf 94568939257900) (lf 972852292208951304) (lf 1459221259950292996))) (node (node (lf 13624254603) (lf 119311374647496) (lf 7895981168451274506268) (lf 972886377069412422)) (node (lf 10134634630) (lf 134706483601589) (lf 1008900880973955116) (lf 10134634630)) (node (lf 61026184060943) (lf 3342663) (lf 8265096218100487585864) (lf 61026184060943)) (node (lf 14564270279) (lf 123156241842230) (lf 675618014800035854) (lf 14564270279)))) (node (node (node (lf 1597579) (lf 44535388905489) (lf 918813493921300496) (lf 747680004737122326)) (node (lf 9961448974183116652550) (lf 15101304989) (lf 4295344158) (lf 9961448974183116652550)) (node (lf 120956816359564) (lf 3211529) (lf 963882476215304238) (lf 120956816359564)) (node (lf 101167217803412) (lf 756694357259911184) (lf 828743704423596040) (lf 101167217803412))) (node (node (lf 2617319431) (lf 121510599237781) (lf 7379508356586416799760) (lf 82470754713622)) (node (lf 9731940489) (lf 1925283) (lf 918844280247222302) (lf 9731940489)) (node (lf 774711505958748292) (lf 3440927) (lf 112155286831158) (lf 774711505958748292)) (node (lf 4362575901) (lf 10939269150) (lf 101164196954120) (lf 4362575901))) (node (node (lf 2751602697) (lf 48934106603593) (lf 774704900767727644) (lf 12348686384)) (node (lf 117108525670533) (lf 2072781) (lf 1008898681950699560) (lf 117108525670533)) (node (lf 12416524425) (lf 3359035) (lf 963880277192015936) (lf 12416524425)) (node (lf 1468229559387750471) (lf 1008913530458210348) (lf 828740406157099020) (lf 1468229559387750471))) (node (node (lf 42333143965709) (lf 778323) (lf 810733699129049116) (lf 42333143965709)) (node (lf 117657878806662) (lf 134706416484532) (lf 9298059827641410191404) (lf 117657878806662)) (node (lf 35737416622125) (lf 3490135) (lf 9298167929425630068808) (lf 35737416622125)) (node (lf 118760746303624) (lf 109964249595968) (lf 101164599869454) (lf 118760746303624)))) (node (node (node (lf 73733) (lf 14430150867) (lf 756683906530738192) (lf 747680008897871894)) (node (lf 1187857) (lf 14832738461) (lf 954862082686615582) (lf 1187857)) (node (lf 1288081172555055118) (lf 3178773) (lf 1135030259721961518) (lf 1288081172555055118)) (node (lf 1098979476296204436) (lf 756694358065217564) (lf 828744803935240200) (lf 1098979476296204436))) (node (node (lf 4764917767) (lf 1098999269653364884) (lf 900799095143661584) (lf 9002758795676143108132)) (node (lf 14161207443) (lf 7852564517) (lf 1135019264605519902) (lf 14161207443)) (node (lf 88859811120682653817520134) (lf 3227943) (lf 138546787123254) (lf 88859811120682653817520134)) (node (lf 4094009373) (lf 774711505823563816) (lf 1098953083654111240) (lf 4094009373))) (node (node (lf 92918464454789) (lf 729175) (lf 954848888546902044) (lf 108857020432432)) (node (lf 954848892909928580) (lf 2007283) (lf 9298167911833444024360) (lf 954848892909928580)) (node (lf 24741897609229) (lf 3408193) (lf 1008918473160097856) (lf 24741897609229)) (node (lf 963880284776317062) (lf 109962102112302) (lf 738667310071709708) (lf 963880284776317062))) (node (node (lf 112709673787531) (lf 1728715) (lf 918820090991345692) (lf 112709673787531)) (node (lf 5972860937) (lf 25233883224) (lf 9298077842039919706156) (lf 5972860937)) (node (lf 35737416622097) (lf 3375457) (lf 9298167936022699835476) (lf 35737416622097)) (node (lf 1663115) (lf 123156241842240) (lf 675621313334919188) (lf 1663115))))))
set_option maxRecDepth 524288 in
private def p11389 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xdc42ac8509095a10fc04a85350aae0a9c076811f066e0c941a98313055e09541218247043a086c091810b0236040408181a503160074067831902620c7a025c04b02890dee1b8855906d307ec149837f06d208421b8c2a9024d0dae03b811286d301b4026820c86c70c242ad42c581661a7a160c26504c6097c2b9416782aa05a2094c023058204a2008c011089d00b60168167026d019e04f8066812f05cc1628096868f0d1c1b1412b825606221b3c09b01710d2e0e3820c867307d4165422b856a0b72095c339069500de0b682c5006e0624115812a86230a6c188407b80f6044a168c2d10575089e16782ba83ff078c0f585c08183089c06041438096050a038c1ff00e10d9612681de81030b4c15d407d810201f400d435b852a0c1a08dc2a701da046c0d1835986a60cda1abc13902d108c60648110807f08c4140403d86560c8a01ac035007a010401f859a807b00d42d7803d0b4100d601a80370072186a18dc1f3063509260168136832700bc0c9423784920a0202bc2c500ad064e0a98193027100860108161025108be11b822e86a309fc1084349855204921a1c293055d0d060228062860b0c1415740d381a60302127c16b0255025e04b824f02550c1613e820e860301243454111820e044208cc1090231047e084811e827b0c041824113820e044a086c1070219043e083810e823b042408e411b8212046a095c12b02790cc61b28330864f0d94193433b87060dc20d8c391036109ee1ca827a863b0e541a8427b86f609ea0d8c35903610c6e0e3869a8633010421d4141825e050209cc12d027104d60968134826f04b409b41df838e077a159c05102890ac613e821084a307c40e3824d0d35076e05a821283a30d6c1a141cf83f6083207ac6830389015e09586a280670a4c09f401f8c8e007c0e785a6803f074435280570066007c30a804f01ea076a00fc69103a200dc0958057071201342f98643003e19340b582c5027908ce02780f4845f08cc14041db83da192a00fc33f070a0c7419d838b06920cf41c6836903a200dc02b803303c20e2400f824d0016000c027804d0c2a17cc051816b012e0624035815d01f2177c1378603022a08a412881d3812208040e941d18d0a18f202bc6490c8e015c0e7c15700660784165405780ae169a09fc1fb0501015e0f38032808f0e541ab81b08067074402b804d0be6011c2d380510c7a00cc321814d01461a9c18c837d068204fc162864c80af191c15881d10c921a1431e82c70b4e015c32180490be600cc0a680a3056604fe095814d0d55015e32186850c7a00cc30a86490b4e0c6c02b80fd0c96007c07c8603058e191c001800d0152177c117811501be193c1b381cf071604fc1b580eb03b50c6e2d38615003e1a14324863d00661a9402d82c706360c641ad837d06de0d040ed80eb027d1a5e34782af024d1a1632381510355193e12886ae86db009c0324315804e018a0e8c1d10b4e191c158c157035508ae34b833a83a30744115425184720ac20e8c1d10c9603fc07e86030d0a18520e8c1d10c8e08be15e864f05be08bc30180f90c2a0944079422f832a08e417b422d85220aba0e8c05703a103d60e381ef01e907460e886490712192c07e861504a603ca0e8c6ad0c7a190c05485df014617cc01b809f08760dac1c5831506d9073e05485df067a0d0c1c6835b06d20dbc0e781d103b60804120822d0d1208ba1b6c0370d16185421d80f906da180c1c6802b06d21a82116c02b013e028c34e85f2845708ac359822c85671aa419d42b1857a193a116c2b105661ab431e80370d4e0c641be8341045908ae11586b3828e190c0a6863d028704bc0a146a5829a190a348c0fd0c9508ae35283890c961ab431e80370d4e0c5c1c683690456191a1c4c1c703de1a42116c13d0c9a05b4321422b803e0744115822d0712193c0ca86028d630cac19a4389803e074411582290712193a352c6a50c9104fe09582c7027d1abe11481d08d4b1a9431e86ad825e050c0a886468d4b00e400f86a500b51aae0b5813c8d530e2c18a86a7803e016a352c31b06b60dbc21d422f8c9e08bc30146a382da04f2115c2bd04560742350c035003e073c02d820101f2027c05180a90c0617cc34e85de8d3f00ac34ec11501191a6e02381de849f0cfc1c2831c81eb093c0ef4007800e000c07740f381ea0034079434787060d1a34cc2e705d2159a05dc0bb01e101b6036809c87130b7c17b435387120d4a046c06d0119113e00782ba88770b1c0ec4439889e10ec1728438889f0b9c174844e869b0e141a6469787160d2234ac13106e51a4e15d82e1050104c61c5836a825304a4098431185e20c1a187c10901ce0472175c2eb057503961218313066d038618382df057501a6070800701c9019e034800300cd00060008311061d0c961c483248d2309340ef468f824e0a5c091468d843e0a02345c0ef0026027219cc38d06711a2616f82fc8d0f0a4c1bfc1fb04110cce1bf83328d0b02ec077438183f608421bfc39506fd0516097814486ef0b7c1794375871a0da21a2c39106890c4e189837486ab0ddc1c083548d070d7c195c39106551a060998168869f0e441a741cb8392072c140467f837206dc244467d820e0a3c088423d843e08f21c7c391071d19ee1ae8679872a0cca33bc109054a047233ac1fd0419) (ReplayFast.packedGroup 6 0xf540bb83e2830f048c0478399073600ec0c3806b032a0a842668116877305dc03d43b582ee0ed2155c267045901ae03582aa87370c2c1cd406b80d6023c1dc806b050605821dcc12106160a0c1cd42ab824a061c155836185220ae41ef82ae8557002400c812d021f037c0ce40cf81ce0aaa035c08f00760f3c1cc806b07fe04841d481bf076e0fac0d480e7019e0aac1fd40cf8522033c061810f07d60ff414384d10491033e096819c80d70aa40358124811f027c01d8187011a023c0ca8123019e0c2c14183d8819f027c09180d9032a030c1e8821106ba0d8433c832505060fb41dc80cf07c10fb618582610202039c1de43d186160a0c1f8408f813e0f44004801507ce0a84047811687cf027c09143df84ce0bf21e8c08d07a20fc41ec821106ba19e41de80cf07c90f46185808c87630c2c1d843a584c20f4a04ec255055d02361f583cf013e003c00c801501de0edc07383dd013a02320c3c1a900750586186830b081901ae1418422807b0e9426783e6807700f401d806185920fd201dc03d02c2061c0a383d1013e018405b80b5007605dc1ef403b825e19442f085f500d600ec32d43d1830e002400782c900c9058616483d0807b061c02a8009001e078403280b5007a0f3c13283b302c2039c1e64161801e040c19086790cee0f5418583d904260e24212403d807a003c00c80ee807b061c004800f03c2019405b8055057204b417e803d07d60edc0738160807b06d40968265061a0c2c1dd812102c20fbc07383f1074e109401e826707d90fbe1ce83bd007a109413383b882c3188430981610bb90eee1f783bb07c6039c0bb862087d3118c1f482e90811118e17382e507cd052e23184e10ca6052c2df4573843614c62db814b0ca113860a781490b69133e06483ac874b032c06683a4899b002400a82d9011f0b5c0474287850e0faa211c30d061210021a3c62b0c1203e42e142eb827210ea168c2fb043d0aae130841c823b0d1c08e41c981d203920c0c2a503020aaa0ccc1c903310a6e0e4829a81a30724068408183920202113c1c9044d0aee0e482d080fb072403e423b83920baa10fc1c90575006e0e4801a821f087c133823a8107032c087407f839201fc04142bf88460afa18fc679023509ee0428168843718ec320814d0b49080e10d820304f505e618f811a811b02540bc85ea807b0234065803c8997021c11844c5853e021c08b44658bba081431544638c8a18fc0a685aa885b0a5c1574425852a0aba211c0cd0192119215fc4d30196118a010c2bf02c204ac010441f84d60aba058c0b10049071e0e38692808f06cc0c581c5008e0d7220ec0cb027202321e5c00d0ae508f614882670479090e153824280f706fc03d400b8016000c048438d809e077a069c22301a50cce2c485b7015a170a0ccc19b033204b40684187825a061a177c18502fe0f2a143c09707f9020e041801a846b0bbc0ce403f846a00fa0bac3cf02ea0f720c3c12f02b10606199811c82fb06040be4183850e0a142b0417d830605f41c684cc830713842678183085906060c38180883709f4106438d82ea05e420f40d583360b7c06a436b8c4a16f407c860483030dac21181810839061e0c2817f030e132a1b5c17702f6106a0bec17d02ea1092183c6b1012d011e084804685370a6c1758306864704041908323063a0cac0d181af01190d6612f834581d20d1c08d41718cf20c3a023c679063a011c08c8171034104de262813683970a8407041b183620dac29941b185ce06c2008c57d00220aea002c043000a0192009c013001a027200bc1cb0d25004600880170139035e0c5835881170a7404580d683630b94298418d866e0d4c0c5838c82c70d140d8818d02c515f600a800f01390dae174857e8493097c1b5413984920cb2014c169005204e21acc0ed054e068c1ac811c87af0a3c0e183d700ed02862f080a10be915ce00180de8adf0994130856e898b03ac07384c48a9b0ad417e44d1864a0cda0cbc23101b2065a254c2610af910fe2c281b0868f0cdc124c3250201065e124819682cb0d1c0b240e5854e096c0724049809203ba12cc04300c5090e10d825901da090a1ebc33107ad00f601e8104811b0a2c21f406d80da000c046444f851606dc21fc0cb0221028605085b686330c6426b817d0a1905160e1814487ef0fdc19b443b838619f2072c21b01c90fde192810287af0e4c09e4025804a018a1cac1dd04190e460218063000b001404e434181860672003c00706810e3607381a284630a74118438b813e049a1c2c09302310e0e0ee81f681c3072c070437d83ba084a1bdc67b02390356179819a81a3034406a801a86e30bcc0cf436b81d6040209bc54d01d212a2017c199033600bc09b434b87aa0f5c15d427f84fe08320e4c1c906950c7e33d81c48633061c0bf84d08463036408b40cf812a033a04bc0ed054e047201dc03b012d06f60de8230849f00ec1274077838601da141c2a1060d014602881de80f70a3407a807a81af035c08b421d8512032c0e18110842306d40c281c4828b0a341b540e581ca047208fc21104fa0aba08dc2a701d2047203bc28f022500761b885590a1212b421f80950a6a0dec2a9801d05060a5c14a847d0ab601dc0e18113065219e4067c0e70231007600e83710ab20fdc1fa82af049a0bec33a82ba803b)) (q (ReplayFast.packedGroup 6 0xf617d803c83230b5c0c0c30d0301063e15481250996049a0bac30d02e9057e18484f0810f0a7c043412d86a2067a06ec125026609ea001c00301b9043612f812c820f06d40e2835f020e03240c5810c821f026c0de410d869e0cac088810d031e064413a815f021d06f603f837e810f021c1bf417186ba09e40b841b381da090c1aa80d0830f05ec0e2406185da018206dc269070500c606d803081bf037c0de413981d603a425340ef8366071204ec1b5013901de1868076810703bc102808281df061c19440df819204e203bc2a9024e0d2407b80ef0692037c101825d05460604074811b066e0c4c12381d50426106c04c809b00ed080e18480f70ad5037e0778349040603dc15181690396037c0c042038962149415280df0a75068e07580e90945061e0838202830703ac25540b181d603a42084053836a06dc235403b8172014c01d4043808602c2077c30d01dd045e0dc81b7091503be0d1818701de045c0d1821506c5045e0ee8675001101de03b80b3022d03be18681a30306060407781cb861214fa077c26301dd071e042823083470aa4035c2cf00d604920d0c0cb0a45067e158823e83330ba426140a38bee195c05185c2832b04541a3418d8c22173c07c8634830f0c242b04181861212d20bac3090a1d05a6184852882c714e429b81cd0a69058617d806282b31a6429482e50a4504ee209830b083104be09d81a081c7003400180e2825b098c254404b8246012c07bc2cf00d5012e02580e10ad603dc0bf851c81ef012c28e804b098e03842b580950a9e02860738119066e19e41a9835d0141012e185812706d2038409384b10aba012c10b85570296158c172837701e614ec0738631059206aa025c0e10962142c04a80f30a76039c31b85ef009618740b6862281df039c0c040e188660384215844306160b6422940e181c203bc207829708860c2c2298019859e0062077c4430616114c16b83b908950386228830d0885037e0c6830e80370a0c167801a814302840d140d182760692048c2cf0011023e222830b08a9022602681de81030b3400a400980120b4203fc00900fd005e004801680fb002414d407780120342035c0090395019600481c680c7002404040618012089a01ec009057500ee004807c8037002411d40198012038200ac009043d0046004801a801f02dc0b44009801e00ec00a80090022051c1ff826300790026004803b0849005600482d90076109400a400f8022051c186800900760b6415b800f00320ae4212834b00c2069c07783ba80c3002401d8011028e109416c80150622037c130803d8356196201dc03b0022051c19c403b8022051c0d58186802b00440cc830d02e9002600a806502c200242008011028e0b2c0b1803b01220fec17282610cd5002600881470012003c01e808f0242018a00ac011028e06ac044806102c20aac0048019002a038a030c011028e058403280610076058c1f4865c80cb00440a381aa80c304b40cf803b8022051c15c816102c60bca008c06500760b640b08011080201841d48065007604b40b483b700e60f5c03b82e3065203dc035406180220f74032803b025a048414b8399076e05a41578095022a0fac12a812f01ce01541fb81188023019401d82b7057204b401e8195052e00440b482af022a0184097c12f057204b40ac81a9033a0f7c179419987360ffa06fc30d080d01961e1819900ca0e7c16c83c1077e05dc03d82d7078901960cc80df00ca04841cb419987920c2c1e14195824200f207ac1b701ea113a06fc30d078d005600782b9002a0bcc0cc80de82c3108c0b083fe830f04bc096821b011e14c20b1c291083e0b2a0a7c60b01f21712041c28b0105052e148841e821f06ec0b140a1835e0712048c3fb080204bc15c812d03ea0bcc172814a811f04bc096808d843605240a785ac80cb0e2c1f3809f052a0b642668117011a0bbc2be809f001e023c18a8064811b027c266812d02d20232032c1ab01410186004800f00ca07c4109403d80c2024401e82ab01bf002400c82b9025a037c1b8403d81220184004801905720bd406e823d07d200f2048c1a900c2002400c812d01220aac087409185720aac179408985720bf2030c30b00c101ae00c800901be04b40ce81a908c600f601e860e80c3102c1d88061077a01ac044831f06510226202828d036e04b4089807302d101ae030812d024602240b4406187b2018420583b1036e07141ae867902360ef2030c17707c900ee01d81a9030e0244090806b00760654262828707d60ffc1db83f904c6039c1428181042a0182143c187012204840b08187007601ac04881950542045c05b82f102420b241398019001e03bc0df836b061a0e6a0dfc2630add02760bb81c4812301ac048809d024903de33c82ab050d027615c836105e5024617b809d00d600ec0d482f101220e741d383ad075e039607380e48123006400780f7012206fc1d942f7813a01ac0078019024a0bdc17880ef01220ecc1ce81bf876a06fa048c009002a0e941d083a701ce0b5c1d18091075605dc2ed82050c450e960db83a507aa0f3a1d2c3cd07a60e941e843d582ee06fa1e7c3db019e0f820dfc1b700f607141af832b089e0b5c201409d80d600ec1e78125052a02741d481bf076e06a417883eb07f60f46073841c85ef0ae415582f68737) (q (ReplayFast.packedGroup 6 0x42062c23d029e03ec07e85968153063405480fb01fe168a05ec5c70c5e03e430640a98c2217fc07e859880eb01d4000409785f20afc0b4860e8127170431480f90c0d023e05780a90bc501d60ff81c880cb029c05685d680b70e2c00e4047839a000201cc24704ee091200ec06b011d0006023819f0002155c15580470aaa007406580650ab6070c04980cf09590006049804704be12b4023801d019601942ad828f01d60bac06280c7017a08040e183f3054e025c08c8335066e0cac19283530626044c081824700ea00e40008509062e034402d40bd808e154c05e8047065219e408d84ac817b011c0cf801d019601942ad828f038606c40894065803a032c02380650aa60a340cf80c90622148405e825504ce155c06f80928193011c2aa8047012612b407280910aad0196023819f052a07ec0e782d500c902f60238425033d01e60648358803b01e4023801c80f304840cf8047820204741b480bd008e12dc03c830b097101e624c817f05b212440da815b00f2059404e40bd808e0404083804b0616046c33c835d042202f40874107812202f40c24047820210bc20a8107028a10dc0238092828b040420a830b08920c440488447009603940494107820210bc0bb842705b20c2c2244101820205e408e8425012209ba080c17902e2047409080cb06220b6416b8093028a041c080850482f305c408e817b024219fc155830b097205e42ba417b82f60c2c2b8417b823a048407a80ca82e305c40bd8185861614520bdc17702f60c2c27b84d905a6024c00a800905be15d425c809701ae0cdc296832502660d041244171812604740a281b502ee126409080cb019e144418882ab0a0a035c2894145823a0b642488121019606dc06784f306220aac27380d709e9049e0738384823b0c2c03f41198aa60514256410f89c60b6428a410189ce0ee429540cb819612240808091090d040604980cb091211f416c80bb08ea02741ae8679012e1172065c30b08f902f602780938a6a02f404982d70a81024e10a85070a6a0b6427581770126048403d8478812714d404980bd8616151a049c43d05b213ac0da8185012212940bc8542810706e40e080ca80ff01ac0418127023a01ac019820b043e024c1ae809d00fe043c0db821b010a08c40e580e502c206ea03fc06b0066082c10f809306ba02740738187017a08ec0998387064201ac164807f04ca0404061819d05c60bfa049c0e700d619e418e811b023206ec049837d0426069403f8253049a05cc1328638823b049c03580330416047406b81bb043e011c0bb8161047504e60b881390a9103de14a806a819b03dc06684768393198c0f385c2837f09cc0df866a836707f4004409b844e0864111817b013505c609c80e7097903be04a8203037a069c0d9820e817702ec22b404781ce03bc0b880468177072423380bb061611ca05dc4250175072605d8255039211b4155826b08de11a415380e902360cdc19283130206079c12341c984860724237424388ce0c2c0488472847b167c31680ff0bf908ee087830b019508de05e830b017d028618580a0836301cc343403d807a06c209bc03d026d089e01e8318844700f421a421f807a147a10dc03d091d086601e8444842f00f410c4215807a1512107c03d0a79082e01e8550841300f42604203807a15920e5c03d0afd06f601e8568837700f42c041a7807a12ca0d0c03d0abd067e01e8558833300f4293411d807a14ca087c03d0a0503c601e84fc819700f427740bf807a135a05ec03d09bd02ee01e8470814300f4241409b807a108204ac03d0a19020e01e84c880ff00f42bb404f82fe02540504033807a15b4019804f0ad6099c2b382550332121425a853f01ce0682027c4b500660a9c074811b066e0c4c02783250066095408e855b03ce040a027c255048d00ce03f804f034e15ac08e8567021e00ca03fc03d045a15b2027c1a70ad603a425a40338452066424281a70ad612d4065819f00660f2c027858303f6020c2b04033807a069c2b6822903321214065819f096a15ac01985870c02020c2b0829303f6082414080bd00fd00ce01e80cb096a15b42b580bb01e2160c05f808300661582027c3cb01361804027820e833f18d40cf8610834f00f42b681a7023a156c0dd8293007a0abc2b641bb8ace07342b041a7807a0aac2b641a181960c8a041c28b054e020a0cfc3cb0175047601e856d033e0a442b38199090a12d4065811d0ad6077420d411d807a15b41488567054e03a412d811c833f00f42b684b5055e052c13485670ad6039429f4199807a04842b6414d8c3218840a6859e828b0c1c0a2418f841608da0c5c18b093e0b94250418b85ce06620c0c157034d02ae2db865701561782052c0a50be905d605180a7015e163a0b4c16909ba0b9c269416985ca0ba426a408f807a023a0afc03d0616147a09fc03d06161322087c55b04ae159a084c03d0a7a035c2594077827e043c1c0403d80ee00f207bc1a1019b0324066848080ef01dc1a440df81d6037a03bc0f700ee05d40c782db061a060408d833501d209040b4815f02b606ec0b48181021203cc0e581a9031610fa09fc299027d06462a682dc827f088c09f410f8532043a0c7c03d061a06440c780768323064403b830905ae07242b34191832201da01ec077061a00f418482d70ad5) (ReplayFast.packedGroup 6 0x92013c0bf005e023416481ad003201a4013827d012a0e540798191018a02dc01440278592050401781ad017e0234034809f007a022c07981f503de02f41a38093006a009a00cc0f7003100be05080a301e6023c04f80870592050434481f503560034017815d010600da047c2c901ae06ac05080a3009602fc091800d01aa030c08a8359011e04ea043c0a101460b2434481ab001a066c0618086814302fc05680bb011609f4048841b02460e5415883770566027c079854d016a0b2416e81ab02ba066c06180370106021a01bc6190c5e167c310814d006d021e04383590a760c2c2a74087810e128a041c0eb01ce019418584c680f71a3c01e4041808202cc1c0406780d2038c046836c80c3019c03085a280cf03e4041406380b609ba029c05300cd016e05382ca80af02d418d821280a7032c07c85b8809f03a40c54047837206dc246404581e6034c0d44033813611ea000c001016e011c0294001815a00cc02b808d013e01b402280b9009e02bc00081df071a014400583cb02ba031407c85950b6605ac165814702a616a4095812880af02b40298047016e0294027405380f201b2027c06d011a02bc00081df071a0f2c0544047815a00cc05c8001063500ce05a806d0112000616580fd015e00cc04680bb00020c2c28c804f0616014c0bb8062800302ec0008157008a032400a82d3008e015c0bb830b0a01015e185851a800300043338205016e1792019c0af019e02ec019808d01fe058c03d80a100b6060402b40a1833a054c06a407b81fa030c175843b01ce0cc403d83930141033e05d80af06ed026e07580e708c100860b6802080f302d4067406d8136029404d806d0196172a036c0f90135000600080f9021d016e17c815900da01e407c85d4803b016c00e403d807a007206bc113003903461b4801c818f031c00e40cf860a0072066c2ab003902fe0a5801c8177109400e40af845a0072056c343003902ae133801c814f09ac00e40a384d2007204ec29100390256156801c81230a5c00e408d82420072045c2af0039021e18584aa810b0be40798439016218c2035c42d00390106343801c805b02342b9401d823a0e2c00e802d00d60104092829d012a06f407684cb032101061c5801d010a0b2408e8041005a0b4c00480f30122021c0d4408583560e2c00e802d023a049414e8085011606f404ac1b30d19022e0cb80ec810b0e2c00e802d010a071c045835681230b04138862c810f071c09240418082083a041c0cb0b4101fe055859c80f3029403640438882105c021830b0899010e2188043023619e41ae809d009e10a202dc29303ea0aba021c09101c1010607381a6807b09a4157402d80fe0c0c01e802d0a9a0b741c081cf01120b24077403d805a04dc136810d01e618b40d480dd035500b603f830b007a016c0418041005a0214101809505ca0a240d3804300f20cdc1a98335071e04f40d7820f0d02039c09780be80870b6c02140838406010401681a700b6020c04380428107020c172828900f20cd41c7813c80f30df4093820e8083070c03c80a30082033c1074041843a0cac1af81c3060607140b0804081470c0c09f81a681430b9414781c3027901e61858202807b0c0c01e82f9071606a40df866904820774083866d0cca0dcc16180788003199c00085c2812f025c2d8409b8136000406f866e8137172406885ce812f037c32a406d8ba6000433940678b76037c32f40658962039c29d4063891603d42bc406181be18ca02fc05f0ce2037c2e940238046007a02fc0f900c1015e066806902b2183a022c0d70cc203e42de40438406011c0d0404182be05dc11d402d814201fa013c2c3017500960348096800f027c11380e5004a028c0d582db0602023c003819500d90096033809f0225001e04f809b00ce052c0788067005a095400380a3011e0b14062838b01b603ca003c0a7015a027c012806504b2009c2ec80fb000e1772012c043004a0114031805e805b029c0568067005a07d42fc80430bc900b605785c5015e023c051806703de17040a185ad058e0104080836f03a200b42d285c70292015a033c06700b2028c11381ab0b86029406585c50b820ab4084c18f011103fe240804708fd03c616d80e4815702ac2d140a38356028a030c5cd0196174a006c061001903b6084819881cb027c0be40d7814a00042dd40bb82021a540834079826203fa031c1150795013e185807f06160b6425f804f05b20c2c09081170a3205842bd854b01ca035c15380ed0af214bc26d835900c604cc0618234809f0c2c16c84bf06161464226804f0a95014e029842909ca124c02784ec80a703c4090805301760c2c27f849300f213e406784ec80f303c4155831109f601e427441198232047c0b7816b0c3d047e2f4816d0be1046630b862702e617aa089c391042607c408f410f814a171203dc4af00f6125416c810e80f70824090845f093a05dc087807b05ae12ea087c30b098503b6076837b030d03be11b830b01dd041e0f08216820307840ec40ff83c2075a000c1ed000103f6132800081f307ac00040df83ce0002068c1e50001032e0f1800081930ad4004400d86b601aa001c00d000502960f4800080b3016400040a382ea028c05285b68157029c2c6408f8156023c19940c7855a063a02fc5e701f617b202ec05f00ba)))) (q (q (ReplayFast.packedGroup 4 0x8413f823e80430064000803f05be020200fc02f0196075400080190472017c15e805b045e014c0a38229013e023400f80b9004a00ac0378021012e0b1c127816b067a0cfc1ba834d00ea06240c9815d0046074a010c019000200d402d401f805e075400c80010472016c0658147016600d40ea8053013e008400f819300e900d60a88074804317442e985b10042162a017c1d503b50076009808d0136116a009c007003201dc00940178616060c2634013836e00bc001c00700c6025400c810b04aa153417e801700fa007411582df03f2004c11f828d01860444197832d06760c94001868100e6081c07c81048007030c0d48003020a077c02a8074805f001c000402d83460192014c1f700d9004e003801300520004004c00904960b3404a82808053004c00380010032025402d80f302720bf42a682dd05c20b7c11f802900c202dc0b3402981860144044811909360d6428b40138052084c003800500260124030820d036604e2014c0430d2e00a40268388805308cc003805904a2093409c807e804f02340254025804a03e406f85fa804b164c0658590803b0894110826e803309bc0004007805e06a4164802f003a02fc03d8019009603cc17c8085000e1884027865c803b00bc05f808d059206b40a08019004e0b6c09a801d005a) (ReplayFast.packedGroup 3 0x222005c2d90015003600781610019003e00780750352006400f800f00ea05440a9804501e60044059803b0029004600c80b906ce02640188010803f0004031824d001e06ac03a400d801e01d40e7867505ba00340d440158166002e000800f017202341c0821300160d92007c0070596003c0038015001a007c13780b7016a019c1098233018201c402e401f819a015a007c007003e0b2c0aa8021001e0642010c0090029007e05a8380802b00040f98078800b005400f81d5000a084a00ac1d504fe0754014826f013a0a040fe801505be0754014826f013a007c11f812301b206a403a401f81be075400c801f013a)) (q (ReplayFast.packedGroup 2 0x2441198109025a036408a80b103521192005c00100b2038402a80f301620182001c1230003001c046800d0002002c020824d001a0004159823304aa00640448689025a030c007811900060d1400e81a2800700cc03280470005003e12a800f068a142c185851c801f125c009845880170004006800b018e) (q (ReplayFast.packedGroup 1 0x9ba002c06b0156001401382550016006c006803906f20c9c081400d81d2005c016400b819a0244045800b00020342005c05900161a24000804301c2) (ReplayFast.packedGroup 0 0x10d2e001c00180050012)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok11389 : (runProg 5 (evenMask 217) (s11389,get4 s11389 0) p11389).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z6207 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6251 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6267 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  intro h12 h28 h34 h56 h60 h64 h76 h80 h88 h98 h103 h104 h120 h124 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u103 Z2422 103) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u119 := (R u127 (R u120 (R u103 Z2821 103) 120) 127)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u128 := (R u64 Z3264 64)
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have u118 := (R (R u120 (R (R (R Z2890 u88 88) u104 104) u119 119) 120) u128 128)
  have u116 := (R (R u120 (R (R (R Z2891 u88 88) u104 104) u119 119) 120) u128 128)
  have u123 := (R (R u127 (R (R (R Z3258 u111 111) u119 119) u125 125) 127) u128 128)
  have u95 := (R (R u127 (R (R (R Z3261 u111 111) u119 119) u125 125) 127) u128 128)
  have u94 := (R u95 (R u93 Z1484 93) 95)
  have u89 := (R u95 (R u93 Z1489 93) 95)
  have u85 := (R u95 (R u93 Z1490 93) 95)
  have u77 := (R u95 (R u93 Z1491 93) 95)
  have u31 := (R u95 Z1553 95)
  have u96 := (R u127 (R u95 (R u93 Z1583 93) 95) 127)
  have u91 := (R u127 (R u95 (R u93 Z1592 93) 95) 127)
  have u87 := (R u127 (R u95 (R u93 Z1594 93) 95) 127)
  have u79 := (R u127 (R u95 (R u93 Z1595 93) 95) 127)
  have u114 := (R u118 (R u116 (R u113 Z2549 113) 116) 118)
  have u115 := (R u123 (R u116 (R u113 Z2603 113) 116) 123)
  have u52 := (R u116 Z2628 116)
  have u54 := (R u118 Z2734 118)
  have u59 := (R u123 Z2999 123)
  have good : Claims4 f s11389 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z1924,(R Z4546 u96 96),Z7181⟩,⟨Z285,(R (R (R u109 (R Z2328 u77 77) 109) u111 111) u125 125),(R Z5141 u96 96),Z285⟩,⟨(R (R (R u12 Z588 12) u16 16) u28 28),(R u45 (R u29 Z3115 29) 45),Z5492,(R (R (R u12 Z588 12) u16 16) u28 28)⟩,⟨Z1212,Z3763,Z5855,Z1212⟩⟩,⟨⟨(R u1 Z41 1),(R u109 Z2115 109),Z4794,(R (R Z7332 u28 28) u88 88)⟩,⟨Z354,(R u109 Z2365 109),(R Z5245 u79 79),Z354⟩,⟨(R u80 Z818 80),Z3432,(R Z5598 u96 96),(R u80 Z818 80)⟩,⟨(R (R Z1381 u28 28) u31 31),Z4130,Z6770,(R (R Z1381 u28 28) u31 31)⟩⟩,⟨⟨(R u1 Z104 1),Z2189,(R Z4850 u96 96),(R (R Z7501 u28 28) u88 88)⟩,⟨(R (R Z455 u77 77) u89 89),(R u49 (R u34 Z2532 34) 49),(R Z5293 u79 79),(R (R Z455 u77 77) u89 89)⟩,⟨(R (R (R Z984 u87 87) u91 91) u115 115),Z3505,(R Z5663 u91 91),(R (R (R Z984 u87 87) u91 91) u115 115)⟩,⟨(R u29 Z1509 29),(R Z4258 u87 87),(R Z6830 u28 28),(R u29 Z1509 29)⟩⟩,⟨⟨Z186,(R u60 (R u12 Z2258 12) 60),(R Z5067 u79 79),(R (R Z7660 u88 88) u104 104)⟩,⟨(R Z508 u76 76),(R u123 (R u113 Z2933 113) 123),(R (R Z5420 u87 87) u96 96),(R Z508 u76 76)⟩,⟨Z1107,Z3616,(R Z5723 u96 96),Z1107⟩,⟨Z1818,(R Z4394 u87 87),(R (R Z6971 u28 28) u88 88),Z1818⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R (R Z1972 u98 98) u104 104),Z4666,(R (R Z7240 u28 28) u104 104)⟩,⟨Z289,(R u45 Z2335 45),Z5155,Z289⟩,⟨(R u45 (R u29 Z634 29) 45),(R u64 (R u60 Z3276 60) 64),(R (R Z5532 u87 87) u96 96),(R u45 (R u29 Z634 29) 45)⟩,⟨(R Z1224 u56 56),Z3861,(R Z6720 u28 28),(R Z1224 u56 56)⟩⟩,⟨⟨(R u65 Z64 65),Z2136,Z4804,(R Z7344 u28 28)⟩,⟨Z365,Z2435,(R (R Z5253 u79 79) u91 91),Z365⟩,⟨(R u49 (R u1 Z840 1) 49),Z3451,(R Z5606 u96 96),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R (R (R Z1462 u76 76) u91 91) u96 96) u124 124),(R Z4146 u96 96),Z6799,(R (R (R (R Z1462 u76 76) u91 91) u96 96) u124 124)⟩⟩,⟨⟨(R u65 Z125 65),Z2217,Z4866,(R Z7531 u104 104)⟩,⟨(R u12 Z471 12),(R u120 (R u116 Z2673 116) 120),(R Z5305 u79 79),(R u12 Z471 12)⟩,⟨Z990,Z3545,(R Z5674 u91 91),Z990⟩,⟨(R u113 (R u65 Z1704 65) 113),Z4306,(R Z6848 u104 104),(R u113 (R u65 Z1704 65) 113)⟩⟩,⟨⟨(R Z193 u76 76),Z2273,Z5092,(R (R Z7709 u28 28) u104 104)⟩,⟨(R u12 Z519 12),(R u60 Z2962 60),Z5434,(R u12 Z519 12)⟩,⟨(R (R (R Z1142 u85 85) u88 88) u94 94),Z3633,(R Z5738 u96 96),(R (R (R Z1142 u85 85) u88 88) u94 94)⟩,⟨(R u34 Z1829 34),Z4462,Z7055,(R u34 Z1829 34)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R (R u103 Z2027 103) u104 104) u111 111) u119 119),(R (R Z4772 u79 79) u91 91),(R Z7265 u104 104)⟩,⟨Z298,(R u109 Z2356 109),(R Z5212 u79 79),Z298⟩,⟨(R Z694 u16 16),Z3320,(R Z5544 u87 87),(R Z694 u16 16)⟩,⟨(R Z1330 u28 28),Z3875,Z6739,(R Z1330 u28 28)⟩⟩,⟨⟨(R Z87 u98 98),Z2165,(R Z4817 u87 87),(R Z7350 u28 28)⟩,⟨Z380,(R u49 Z2490 49),(R (R Z5262 u79 79) u96 96),Z380⟩,⟨Z906,Z3458,Z5633,Z906⟩,⟨(R (R u29 Z1483 29) u31 31),Z4182,(R Z6810 u104 104),(R (R u29 Z1483 29) u31 31)⟩⟩,⟨⟨(R u65 Z130 65),(R u123 Z2225 123),Z4889,(R (R Z7567 u28 28) u88 88)⟩,⟨Z491,(R u120 (R u118 Z2763 118) 120),(R Z5335 u87 87),Z491⟩,⟨(R u116 Z1024 116),Z3572,(R Z5700 u91 91),(R u116 Z1024 116)⟩,⟨(R u34 (R Z1736 u33 33) 34),Z4330,(R (R Z6859 u104 104) u119 119),(R u34 (R Z1736 u33 33) 34)⟩⟩,⟨⟨(R (R Z244 u77 77) u85 85),(R (R Z2293 u76 76) u124 124),Z5097,(R Z7773 u104 104)⟩,⟨(R (R Z560 u76 76) u79 79),Z2991,(R Z5462 u96 96),(R (R Z560 u76 76) u79 79)⟩,⟨Z1160,Z3675,Z5772,Z1160⟩,⟨Z1853,(R Z4506 u91 91),(R Z7064 u119 119),Z1853⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z2055 u39 39) u56 56),(R Z4782 u79 79),(R Z7321 u28 28)⟩,⟨(R u103 Z330 103),(R u109 Z2360 109),(R (R Z5225 u79 79) u87 87),(R u103 Z330 103)⟩,⟨(R (R Z745 u16 16) u31 31),Z3357,(R Z5557 u87 87),(R (R Z745 u16 16) u31 31)⟩,⟨(R (R Z1355 u89 89) u94 94),(R Z4006 u96 96),(R Z6756 u104 104),(R (R Z1355 u89 89) u94 94)⟩⟩,⟨⟨(R u1 Z92 1),Z2178,Z4831,(R Z7379 u119 119)⟩,⟨(R (R Z402 u88 88) u104 104),(R u113 Z2519 113),(R Z5275 u79 79),(R (R Z402 u88 88) u104 104)⟩,⟨(R Z933 u114 114),Z3489,(R (R Z5656 u91 91) u96 96),(R Z933 u114 114)⟩,⟨(R u29 Z1504 29),(R Z4226 u79 79),(R Z6820 u88 88),(R u29 Z1504 29)⟩⟩,⟨⟨(R u12 Z159 12),(R u60 Z2245 60),(R (R Z5059 u79 79) u87 87),(R (R Z7636 u28 28) u88 88)⟩,⟨Z504,(R u120 (R u118 Z2775 118) 120),Z5380,Z504⟩,⟨(R Z1036 u88 88),Z3591,(R Z5712 u96 96),(R Z1036 u88 88)⟩,⟨(R (R Z1788 u33 33) u39 39),Z4362,(R Z6906 u28 28),(R (R Z1788 u33 33) u39 39)⟩⟩,⟨⟨Z263,(R u45 Z2304 45),(R Z5128 u91 91),Z263⟩,⟨(R u12 Z567 12),(R (R Z2998 u114 114) u124 124),Z5474,(R u12 Z567 12)⟩,⟨Z1204,Z3724,Z5800,Z1204⟩,⟨Z1871,(R Z4518 u96 96),(R Z7121 u28 28),Z1871⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u34 Z1925 34),Z4594,(R Z7207 u104 104)⟩,⟨Z286,Z2329,(R Z5143 u96 96),Z286⟩,⟨(R (R (R u12 Z590 12) u16 16) u28 28),Z3158,Z5501,(R (R (R u12 Z590 12) u16 16) u28 28)⟩,⟨Z1213,Z3830,Z6207,Z1213⟩⟩,⟨⟨(R u34 (R u1 Z45 1) 34),(R u109 Z2116 109),(R Z4799 u87 87),(R (R Z7335 u88 88) u104 104)⟩,⟨Z359,(R u45 Z2383 45),(R (R (R Z5247 u79 79) u91 91) u96 96),Z359⟩,⟨(R (R u80 (R (R Z824 u76 76) u79 79) 80) u96 96),Z3433,(R Z5601 u96 96),(R (R u80 (R (R Z824 u76 76) u79 79) 80) u96 96)⟩,⟨(R (R (R Z1383 u28 28) u31 31) u59 59),(R Z4134 u87 87),(R Z6771 u104 104),(R (R (R Z1383 u28 28) u31 31) u59 59)⟩⟩,⟨⟨(R u65 Z115 65),(R Z2212 u59 59),(R Z4853 u96 96),(R (R Z7504 u88 88) u104 104)⟩,⟨Z459,(R u49 Z2587 49),(R Z5296 u79 79),Z459⟩,⟨(R (R Z986 u91 91) u115 115),Z3506,(R Z5666 u91 91),(R (R Z986 u91 91) u115 115)⟩,⟨(R u29 Z1510 29),(R Z4270 u96 96),(R (R Z6831 u28 28) u104 104),(R u29 Z1510 29)⟩⟩,⟨⟨(R Z188 u76 76),(R u60 (R u12 Z2261 12) 60),Z5075,(R (R Z7697 u28 28) u104 104)⟩,⟨(R Z509 u76 76),Z2946,(R Z5421 u87 87),(R Z509 u76 76)⟩,⟨(R Z1117 u54 54),Z3617,(R Z5732 u96 96),(R Z1117 u54 54)⟩,⟨(R u34 Z1819 34),(R Z4402 u87 87),(R (R Z6984 u28 28) u104 104),(R u34 Z1819 34)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R u103 Z2016 103),Z4686,(R Z7241 u28 28)⟩,⟨Z290,(R u45 Z2336 45),Z5163,Z290⟩,⟨Z671,(R u64 (R u60 Z3277 60) 64),(R (R Z5536 u87 87) u96 96),Z671⟩,⟨(R u29 Z1255 29),Z3866,(R Z6723 u104 104),(R u29 Z1255 29)⟩⟩,⟨⟨(R u65 Z66 65),(R u34 Z2150 34),Z4807,(R (R Z7345 u28 28) u104 104)⟩,⟨Z366,(R Z2457 u16 16),(R (R Z5256 u79 79) u91 91),Z366⟩,⟨(R u49 (R u1 Z846 1) 49),Z3452,Z5608,(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R (R (R Z1464 u76 76) u91 91) u96 96) u124 124),Z4154,Z6803,(R (R (R (R Z1464 u76 76) u91 91) u96 96) u124 124)⟩⟩,⟨⟨(R u65 Z126 65),(R u123 Z2218 123),Z4870,(R Z7539 u104 104)⟩,⟨(R u12 Z472 12),(R (R u116 (R (R Z2678 u114 114) u115 115) 116) u124 124),(R Z5313 u87 87),(R u12 Z472 12)⟩,⟨Z992,Z3546,(R Z5678 u91 91),Z992⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z4314 u87 87),Z6849,(R u113 (R u65 Z1705 65) 113)⟩⟩,⟨⟨(R u1 Z195 1),Z2279,Z5093,(R Z7715 u28 28)⟩,⟨(R u12 Z522 12),Z2978,(R Z5444 u91 91),(R u12 Z522 12)⟩,⟨Z1154,Z3642,(R Z5741 u96 96),Z1154⟩,⟨(R u34 Z1831 34),(R (R Z4470 u91 91) u96 96),(R Z7056 u88 88),(R u34 Z1831 34)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R (R u103 Z2028 103) u104 104) u111 111) u119 119),(R (R Z4773 u79 79) u96 96),(R Z7309 u28 28)⟩,⟨Z300,(R u109 Z2357 109),(R Z5213 u79 79),Z300⟩,⟨(R Z695 u16 16),Z3333,(R Z5545 u87 87),(R Z695 u16 16)⟩,⟨Z1347,Z3879,(R Z6740 u104 104),Z1347⟩⟩,⟨⟨Z88,Z2166,(R Z4820 u87 87),(R Z7362 u104 104)⟩,⟨(R u80 Z381 80),(R u49 Z2494 49),(R (R Z5263 u79 79) u96 96),(R u80 Z381 80)⟩,⟨Z920,Z3460,Z5645,Z920⟩,⟨(R u29 Z1501 29),(R Z4194 u79 79),Z6811,(R u29 Z1501 29)⟩⟩,⟨⟨Z139,(R u123 Z2235 123),Z4892,(R Z7575 u88 88)⟩,⟨Z495,(R u120 (R u118 Z2764 118) 120),Z5345,Z495⟩,⟨(R u116 Z1030 116),Z3575,(R Z5708 u96 96),(R u116 Z1030 116)⟩,⟨(R u34 (R Z1737 u33 33) 34),Z4342,(R Z6860 u104 104),(R u34 (R Z1737 u33 33) 34)⟩⟩,⟨⟨Z247,(R (R Z2294 u76 76) u124 124),Z5100,(R Z7800 u104 104)⟩,⟨(R (R (R Z561 u76 76) u79 79) u91 91),(R (R Z2993 u114 114) u124 124),Z5466,(R (R (R Z561 u76 76) u79 79) u91 91)⟩,⟨Z1167,Z3689,Z5774,Z1167⟩,⟨(R u116 Z1854 116),(R Z4513 u96 96),(R Z7087 u104 104),(R u116 Z1854 116)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u45 Z2084 45),Z4784,Z7323⟩,⟨(R u103 Z333 103),(R u109 Z2361 109),(R (R Z5226 u79 79) u87 87),(R u103 Z333 103)⟩,⟨(R Z746 u16 16),Z3359,(R Z5570 u87 87),(R Z746 u16 16)⟩,⟨(R (R Z1356 u89 89) u94 94),Z4042,Z6766,(R (R Z1356 u89 89) u94 94)⟩⟩,⟨⟨(R u1 Z100 1),(R Z2183 u98 98),Z4836,(R Z7490 u28 28)⟩,⟨(R u65 Z434 65),(R (R (R u113 Z2521 113) u114 114) u115 115),(R Z5278 u79 79),(R u65 Z434 65)⟩,⟨Z941,Z3498,(R (R Z5657 u91 91) u96 96),Z941⟩,⟨(R u29 Z1505 29),(R Z4234 u79 79),(R (R Z6821 u88 88) u104 104),(R u29 Z1505 29)⟩⟩,⟨⟨Z164,(R u12 Z2246 12),(R (R Z5061 u79 79) u91 91),(R (R (R Z7639 u28 28) u88 88) u119 119)⟩,⟨Z505,(R u120 (R u118 Z2776 118) 120),Z5388,Z505⟩,⟨(R u29 Z1044 29),Z3613,(R Z5715 u96 96),(R u29 Z1044 29)⟩,⟨(R Z1789 u33 33),(R (R Z4374 u87 87) u91 91),(R Z6920 u88 88),(R Z1789 u33 33)⟩⟩,⟨⟨Z267,(R u45 Z2312 45),(R Z5132 u91 91),Z267⟩,⟨(R u12 Z569 12),(R u127 (R u123 Z3037 123) 127),Z5475,(R u12 Z569 12)⟩,⟨Z1206,Z3733,Z5805,Z1206⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z4526 u96 96),(R Z7137 u104 104),(R u109 (R u103 Z1899 103) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u34 Z1937 34),Z4614,(R Z7231 u88 88)⟩,⟨Z287,(R u45 Z2331 45),(R Z5146 u96 96),Z287⟩,⟨(R (R (R u12 Z591 12) u16 16) u28 28),(R Z3183 u54 54),(R Z5511 u87 87),(R (R (R u12 Z591 12) u16 16) u28 28)⟩,⟨Z1215,Z3854,(R Z6251 u28 28),Z1215⟩⟩,⟨⟨(R u65 Z62 65),(R u109 Z2121 109),(R Z4802 u96 96),(R Z7336 u88 88)⟩,⟨Z360,(R u45 Z2386 45),(R (R Z5248 u79 79) u91 91),Z360⟩,⟨(R (R u80 (R (R Z826 u76 76) u79 79) 80) u96 96),Z3434,(R Z5602 u96 96),(R (R u80 (R (R Z826 u76 76) u79 79) 80) u96 96)⟩,⟨(R (R (R Z1385 u28 28) u31 31) u59 59),Z4138,(R Z6795 u28 28),(R (R (R Z1385 u28 28) u31 31) u59 59)⟩⟩,⟨⟨(R u65 Z116 65),(R Z2213 u59 59),(R Z4854 u96 96),(R Z7509 u88 88)⟩,⟨(R u12 Z460 12),(R u49 Z2588 49),(R Z5298 u79 79),(R u12 Z460 12)⟩,⟨(R (R (R Z988 u87 87) u91 91) u115 115),Z3528,(R Z5667 u91 91),(R (R (R Z988 u87 87) u91 91) u115 115)⟩,⟨(R (R (R Z1627 u16 16) u28 28) u31 31),Z4278,(R Z6832 u28 28),(R (R (R Z1627 u16 16) u28 28) u31 31)⟩⟩,⟨⟨(R Z189 u76 76),(R u60 (R u12 Z2262 12) 60),Z5081,(R Z7702 u28 28)⟩,⟨(R Z511 u76 76),(R u60 Z2958 60),(R Z5422 u87 87),(R Z511 u76 76)⟩,⟨(R Z1119 u54 54),Z3620,(R Z5733 u96 96),(R Z1119 u54 54)⟩,⟨(R u34 Z1820 34),(R Z4414 u87 87),(R Z6985 u28 28),(R u34 Z1820 34)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R (R (R u103 Z2024 103) u104 104) u111 111) u119 119),Z4702,(R (R Z7244 u28 28) u119 119)⟩,⟨Z295,(R u45 Z2338 45),Z5181,Z295⟩,⟨(R Z692 u16 16),(R u64 (R u60 Z3283 60) 64),(R (R Z5537 u87 87) u96 96),(R Z692 u16 16)⟩,⟨Z1316,Z3868,Z6732,Z1316⟩⟩,⟨⟨(R u65 Z67 65),(R u34 Z2151 34),(R (R Z4815 u87 87) u96 96),(R Z7346 u28 28)⟩,⟨Z369,(R u80 Z2474 80),(R (R Z5258 u79 79) u96 96),Z369⟩,⟨(R u113 (R u65 Z866 65) 113),Z3454,Z5615,(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R (R Z1465 u76 76) u96 96) u124 124),Z4162,(R Z6807 u28 28),(R (R (R Z1465 u76 76) u96 96) u124 124)⟩⟩,⟨⟨(R u65 Z127 65),(R u123 Z2223 123),Z4874,(R (R Z7542 u104 104) u119 119)⟩,⟨(R u12 Z475 12),(R u118 (R u113 Z2713 113) 118),(R Z5316 u96 96),(R u12 Z475 12)⟩,⟨Z995,Z3547,(R Z5693 u91 91),Z995⟩,⟨(R u34 Z1723 34),(R Z4322 u91 91),Z6853,(R u34 Z1723 34)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z2291 u76 76) u124 124),Z5095,(R (R Z7727 u28 28) u119 119)⟩,⟨Z531,Z2979,(R Z5445 u91 91),Z531⟩,⟨Z1155,Z3644,(R Z5745 u96 96),Z1155⟩,⟨(R u34 Z1833 34),(R Z4486 u91 91),(R Z7057 u28 28),(R u34 Z1833 34)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z2041,(R Z4774 u79 79),(R Z7312 u104 104)⟩,⟨Z308,(R u109 Z2358 109),(R Z5215 u79 79),Z308⟩,⟨(R u80 Z708 80),Z3351,(R Z5549 u87 87),(R u80 Z708 80)⟩,⟨Z1349,Z3881,Z6741,Z1349⟩⟩,⟨⟨(R u1 Z90 1),Z2174,(R Z4821 u87 87),(R Z7370 u104 104)⟩,⟨(R u80 Z384 80),(R u113 Z2515 113),(R (R Z5266 u79 79) u96 96),(R u80 Z384 80)⟩,⟨(R Z931 u114 114),Z3462,(R (R Z5653 u91 91) u96 96),(R Z931 u114 114)⟩,⟨(R u29 Z1502 29),(R (R Z4198 u79 79) u87 87),Z6815,(R u29 Z1502 29)⟩⟩,⟨⟨Z141,Z2242,Z4896,(R Z7597 u104 104)⟩,⟨Z502,(R u118 Z2768 118),Z5350,Z502⟩,⟨(R u116 Z1031 116),Z3578,(R Z5710 u96 96),(R u116 Z1031 116)⟩,⟨Z1765,Z4350,Z6866,Z1765⟩⟩,⟨⟨Z256,(R u45 Z2300 45),(R Z5105 u87 87),Z256⟩,⟨(R (R (R Z563 u76 76) u79 79) u91 91),(R (R Z2994 u114 114) u124 124),Z5467,(R (R (R Z563 u76 76) u79 79) u91 91)⟩,⟨Z1202,Z3719,Z5777,Z1202⟩,⟨(R u116 Z1864 116),(R Z4514 u96 96),(R (R Z7107 u28 28) u88 88),(R u116 Z1864 116)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u45 Z2096 45),(R Z4785 u87 87),(R Z7324 u104 104)⟩,⟨(R (R Z347 u79 79) u87 87),(R u109 Z2362 109),(R (R Z5228 u79 79) u87 87),(R (R Z347 u79 79) u87 87)⟩,⟨(R (R Z747 u16 16) u31 31),Z3385,(R Z5575 u87 87),(R (R Z747 u16 16) u31 31)⟩,⟨(R (R Z1358 u89 89) u94 94),(R Z4122 u79 79),(R Z6767 u88 88),(R (R Z1358 u89 89) u94 94)⟩⟩,⟨⟨(R u1 Z102 1),Z2185,(R Z4839 u91 91),(R Z7493 u104 104)⟩,⟨(R u65 Z441 65),(R u49 (R u34 Z2530 34) 49),(R Z5279 u79 79),(R u65 Z441 65)⟩,⟨Z959,Z3500,(R (R Z5658 u91 91) u96 96),Z959⟩,⟨(R u29 Z1506 29),(R Z4246 u79 79),(R Z6822 u88 88),(R u29 Z1506 29)⟩⟩,⟨⟨Z173,(R u12 Z2249 12),(R Z5063 u79 79),(R (R Z7640 u28 28) u88 88)⟩,⟨(R Z506 u76 76),(R u118 (R Z2785 u114 114) 118),Z5401,(R Z506 u76 76)⟩,⟨Z1095,Z3614,(R Z5719 u96 96),Z1095⟩,⟨(R u103 Z1796 103),(R (R Z4378 u87 87) u96 96),(R Z6921 u28 28),(R u103 Z1796 103)⟩⟩,⟨⟨Z276,(R u109 Z2315 109),(R Z5138 u96 96),Z276⟩,⟨(R u12 Z574 12),(R (R u123 (R (R Z3049 u91 91) u115 115) 123) u124 124),Z5476,(R u12 Z574 12)⟩,⟨Z1207,Z3756,Z5838,Z1207⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z4530 u96 96),(R Z7177 u28 28),(R u109 (R u103 Z1911 103) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z1948 u54 54),Z4654,(R Z7239 u28 28)⟩,⟨Z288,(R u45 Z2332 45),Z5151,Z288⟩,⟨(R u45 (R u29 Z628 29) 45),(R (R (R Z3207 u94 94) u125 125) u128 128),(R (R Z5522 u87 87) u91 91),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1218,Z3858,Z6267,Z1218⟩⟩,⟨⟨(R u65 Z63 65),(R u109 Z2122 109),Z4803,(R (R Z7339 u88 88) u119 119)⟩,⟨Z363,(R u45 Z2395 45),(R (R Z5249 u79 79) u91 91),Z363⟩,⟨(R (R u80 (R (R Z828 u76 76) u79 79) 80) u96 96),Z3439,(R Z5603 u96 96),(R (R u80 (R (R Z828 u76 76) u79 79) 80) u96 96)⟩,⟨(R (R (R Z1461 u91 91) u96 96) u124 124),(R Z4142 u91 91),(R Z6798 u104 104),(R (R (R Z1461 u91 91) u96 96) u124 124)⟩⟩,⟨⟨(R u65 Z118 65),(R Z2214 u59 59),Z4861,(R (R Z7514 u28 28) u104 104)⟩,⟨(R u12 Z470 12),(R u49 Z2591 49),(R Z5301 u79 79),(R u12 Z470 12)⟩,⟨Z989,Z3531,(R Z5670 u91 91),Z989⟩,⟨(R u113 (R u65 Z1701 65) 113),Z4294,(R (R Z6835 u28 28) u119 119),(R u113 (R u65 Z1701 65) 113)⟩⟩,⟨⟨(R Z192 u76 76),Z2269,(R Z5091 u96 96),(R (R Z7705 u28 28) u104 104)⟩,⟨(R u12 Z518 12),(R u60 Z2959 60),Z5433,(R u12 Z518 12)⟩,⟨(R u118 Z1140 118),Z3632,(R Z5736 u96 96),(R u118 Z1140 118)⟩,⟨(R u34 Z1822 34),Z4442,(R Z7042 u28 28),(R u34 Z1822 34)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R u103 Z2025 103) u104 104) u111 111),Z4762,(R Z7245 u28 28)⟩,⟨Z296,(R u45 Z2339 45),Z5185,Z296⟩,⟨(R Z693 u16 16),Z3319,(R (R Z5540 u87 87) u96 96),(R Z693 u16 16)⟩,⟨(R Z1328 u28 28),Z3874,(R Z6737 u28 28),(R Z1328 u28 28)⟩⟩,⟨⟨(R u65 Z69 65),(R u34 Z2156 34),(R Z4816 u87 87),(R (R Z7349 u28 28) u119 119)⟩,⟨Z372,(R (R (R Z2482 u104 104) u111 111) u128 128),(R (R Z5261 u79 79) u96 96),Z372⟩,⟨(R u113 (R u65 Z872 65) 113),Z3455,Z5623,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1469 29),Z4166,Z6809,(R u29 Z1469 29)⟩⟩,⟨⟨(R u65 Z129 65),Z2224,Z4887,(R Z7543 u104 104)⟩,⟨Z484,(R u120 (R u118 Z2762 118) 120),(R (R Z5329 u87 87) u96 96),Z484⟩,⟨Z1001,Z3564,(R Z5696 u91 91),Z1001⟩,⟨(R u34 (R Z1735 u33 33) 34),(R Z4326 u96 96),(R Z6856 u104 104),(R u34 (R Z1735 u33 33) 34)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z2292 u76 76) u124 124),Z5096,(R Z7769 u104 104)⟩,⟨(R (R (R Z559 u76 76) u79 79) u91 91),Z2982,(R Z5459 u96 96),(R (R (R Z559 u76 76) u79 79) u91 91)⟩,⟨Z1158,Z3651,Z5769,Z1158⟩,⟨(R u116 Z1852 116),(R Z4494 u91 91),(R Z7060 u104 104),(R u116 Z1852 116)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z2043,(R Z4775 u79 79),(R Z7320 u88 88)⟩,⟨(R Z323 u39 39),(R u109 Z2359 109),(R (R (R Z5224 u79 79) u87 87) u96 96),(R Z323 u39 39)⟩,⟨(R (R Z722 u77 77) u94 94),Z3352,(R Z5553 u87 87),(R (R Z722 u77 77) u94 94)⟩,⟨(R (R Z1354 u89 89) u94 94),Z3986,(R Z6753 u28 28),(R (R Z1354 u89 89) u94 94)⟩⟩,⟨⟨(R u1 Z91 1),Z2175,Z4828,(R (R Z7373 u104 104) u119 119)⟩,⟨(R u80 Z390 80),(R u113 Z2517 113),(R Z5268 u79 79),(R u80 Z390 80)⟩,⟨(R Z932 u114 114),Z3463,(R (R Z5654 u91 91) u96 96),(R Z932 u114 114)⟩,⟨(R u29 Z1503 29),(R (R Z4210 u79 79) u96 96),(R (R Z6818 u28 28) u88 88),(R u29 Z1503 29)⟩⟩,⟨⟨(R u12 Z158 12),Z2244,(R Z5058 u79 79),(R (R (R Z7635 u28 28) u88 88) u104 104)⟩,⟨Z503,(R u120 (R u118 Z2774 118) 120),(R Z5368 u96 96),Z503⟩,⟨(R u116 Z1035 116),Z3589,(R Z5711 u96 96),(R u116 Z1035 116)⟩,⟨(R (R Z1786 u33 33) u39 39),Z4352,(R Z6890 u28 28),(R (R Z1786 u33 33) u39 39)⟩⟩,⟨⟨Z262,(R u45 Z2302 45),(R Z5116 u96 96),Z262⟩,⟨(R (R Z564 u79 79) u91 91),(R (R Z2996 u114 114) u124 124),Z5471,(R (R Z564 u79 79) u91 91)⟩,⟨Z1203,Z3722,Z5781,Z1203⟩,⟨(R (R Z1866 u98 98) u104 104),(R Z4516 u96 96),(R (R Z7120 u28 28) u104 104),(R (R Z1866 u98 98) u104 104)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),(R u109 Z2110 109),(R Z4788 u96 96),(R Z7328 u119 119)⟩,⟨Z353,(R u109 Z2364 109),(R Z5240 u79 79),Z353⟩,⟨(R (R Z748 u16 16) u31 31),Z3412,(R Z5579 u87 87),(R (R Z748 u16 16) u31 31)⟩,⟨(R Z1359 u94 94),Z4126,(R Z6768 u28 28),(R Z1359 u94 94)⟩⟩,⟨⟨(R u1 Z103 1),(R Z2187 u98 98),(R Z4849 u96 96),Z7498⟩,⟨(R u65 Z447 65),(R u49 Z2531 49),(R Z5283 u79 79),(R u65 Z447 65)⟩,⟨Z960,Z3501,(R (R Z5661 u91 91) u96 96),Z960⟩,⟨(R u29 Z1508 29),Z4254,(R Z6826 u88 88),(R u29 Z1508 29)⟩⟩,⟨⟨Z179,(R u60 (R u12 Z2252 12) 60),(R Z5066 u79 79),(R (R Z7652 u88 88) u104 104)⟩,⟨(R Z507 u76 76),(R u123 (R u113 Z2921 113) 123),Z5410,(R Z507 u76 76)⟩,⟨Z1101,Z3615,(R Z5720 u96 96),Z1101⟩,⟨(R Z1815 u115 115),(R Z4382 u87 87),(R Z6951 u104 104),(R Z1815 u115 115)⟩⟩,⟨⟨Z277,(R u109 Z2322 109),(R Z5139 u96 96),Z277⟩,⟨(R u12 Z580 12),(R u60 (R (R (R Z3076 u28 28) u52 52) u59 59) 60),Z5479,(R u12 Z580 12)⟩,⟨Z1209,Z3758,Z5845,Z1209⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z4534 u96 96),(R Z7180 u104 104),(R u109 (R u103 Z1912 103) 109)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p11389 ok11389)
