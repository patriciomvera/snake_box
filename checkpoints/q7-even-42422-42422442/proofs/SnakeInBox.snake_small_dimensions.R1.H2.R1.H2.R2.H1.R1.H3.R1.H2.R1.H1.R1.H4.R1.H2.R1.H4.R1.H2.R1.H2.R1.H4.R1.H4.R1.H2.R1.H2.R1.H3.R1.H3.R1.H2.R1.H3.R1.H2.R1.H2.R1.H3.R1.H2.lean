import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1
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
private def s29043 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391869) (lf 936857579513495600) (lf 57349)) (node (lf 1062952877763674252) (lf 7379481342685233922078) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 990906280788394124) (lf 85221278351368) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 131957436268718) (lf 1107960283043069960) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 109960357789828) (lf 819749701120606252) (lf 109960357789828) (lf 109960357789828)) (node (lf 9002857885867424759956) (lf 8855301941074556616748) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 999917328870719638) (lf 1130534357884059662) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 8121147447) (lf 7305793435686459179020) (lf 8121147447) (lf 8121147447))) (node (node (lf 2080563219) (lf 1135012667535679552) (lf 2080563219) (lf 2080563219)) (node (lf 1400987) (lf 7379562419573154644020) (lf 1400987) (lf 1400987)) (node (lf 794705) (lf 108862053597232) (lf 794705) (lf 794705)) (node (lf 1024097) (lf 7674521155976508391444) (lf 1024097) (lf 1024097))) (node (node (lf 10773348927599370608674) (lf 1080950779503951900) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 98531217821735768226848834) (lf 8855392024062220468288) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 15503777959) (lf 1130538762775740532) (lf 15503777959) (lf 15503777959)) (node (lf 3375413) (lf 7674737329858134196246) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1597587) (lf 100066497314844) (lf 8707746009480191049784) (lf 1597587)) (node (lf 1071952929991475342) (lf 8855256897381701435422) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1712209) (lf 1098963530357309448) (lf 1712209) (lf 1712209)) (node (lf 7584161841) (lf 7674737322161552801800) (lf 7584161841) (lf 7584161841))) (node (node (lf 94567463469188) (lf 900827139535339566) (lf 94567463469188) (lf 94567463469188)) (node (lf 135802102669479) (lf 9298122878036193493036) (lf 135802102669479) (lf 135802102669479)) (node (lf 991329) (lf 738675561106538518) (lf 991329) (lf 991329)) (node (lf 2039929) (lf 8781316789903305113614) (lf 2039929) (lf 2039929))) (node (node (lf 963870386419851398) (lf 1135017065582231619) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 16980123837) (lf 1116991671688085556) (lf 16980123837) (lf 16980123837)) (node (lf 1892547) (lf 1130511270958104632) (lf 1892547) (lf 1892547)) (node (lf 8120967233) (lf 8560117993903508357140) (lf 8120967233) (lf 8120967233))) (node (node (lf 12282355879) (lf 1008901980485435420) (lf 12282355879) (lf 12282355879)) (node (lf 5436416071) (lf 8855392028460266979400) (lf 5436416071) (lf 5436416071)) (node (lf 132506789388489) (lf 7305550239107557474312) (lf 132506789388489) (lf 132506789388489)) (node (lf 3408193) (lf 936838887815643172) (lf 3408193) (lf 3408193)))) (node (node (node (lf 11074117765) (lf 131948912074780) (lf 8707755023276515573828) (lf 11074117765)) (node (lf 7717969971) (lf 7896161313535881281566) (lf 7717969971) (lf 7717969971)) (node (lf 7852433477) (lf 891797947766325260) (lf 7852433477) (lf 7852433477)) (node (lf 16443662515) (lf 5534662810227242549260) (lf 16443662515) (lf 16443662515))) (node (node (lf 5435940877) (lf 1008905283517022260) (lf 5435940877) (lf 5435940877)) (node (lf 4362543157) (lf 9150404811357684154414) (lf 4362543157) (lf 4362543157)) (node (lf 1827019) (lf 1107970730551590934) (lf 1827019) (lf 1827019)) (node (lf 8121131065) (lf 7674584203072756809742) (lf 8121131065) (lf 8121131065))) (node (node (lf 1302683) (lf 1080980471888609364) (lf 1302683) (lf 1302683)) (node (lf 12953575607) (lf 8855301946572114755638) (lf 12953575607) (lf 12953575607)) (node (lf 7852564517) (lf 1071964473856475204) (lf 7852564517) (lf 7852564517)) (node (lf 3490073) (lf 8781695095570539806740) (lf 3490073) (lf 3490073))) (node (node (lf 127555698213028) (lf 1135012667535654940) (lf 127555698213028) (lf 127555698213028)) (node (lf 114912455614661) (lf 1080987063388209230) (lf 114912455614661) (lf 114912455614661)) (node (lf 68727060930605) (lf 9076464691784659927048) (lf 68727060930605) (lf 68727060930605)) (node (lf 3539279) (lf 9002947946860493013028) (lf 3539279) (lf 3539279)))) (node (node (node (lf 4765048839) (lf 89620801503262) (lf 9076734941847163109446) (lf 4765048839)) (node (lf 33538661720085) (lf 9150368781461153497132) (lf 33538661720085) (lf 33538661720085)) (node (lf 9003002017000365523092) (lf 738675560569667598) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 139104664576213) (lf 9002686724887965515788) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 14161207443) (lf 900825489529700416) (lf 14161207443) (lf 14161207443)) (node (lf 516147) (lf 8855392014166615818286) (lf 516147) (lf 516147)) (node (lf 16980386013) (lf 891803996086911014) (lf 16980386013) (lf 16980386013)) (node (lf 2056435) (lf 9002839848374808018958) (lf 2056435) (lf 2056435))) (node (node (lf 12819095695) (lf 1135030262339436640) (lf 12819095695) (lf 12819095695)) (node (lf 1614019) (lf 9150593966940080570422) (lf 1614019) (lf 1614019)) (node (lf 7047274567) (lf 1130533262801600592) (lf 7047274567) (lf 7047274567)) (node (lf 3260709) (lf 936831191234248726) (lf 3260709) (lf 3260709))) (node (node (lf 26941055082509) (lf 1080980466318344220) (lf 26941055082509) (lf 26941055082509)) (node (lf 1663051) (lf 9298276023513268551766) (lf 1663051) (lf 1663051)) (node (lf 16980484325) (lf 9002749773083725561864) (lf 16980484325) (lf 16980484325)) (node (lf 3309929) (lf 8707755006783841157158) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 1138821) (lf 3539325) (lf 1098987168514752560) (lf 1138821)) (node (lf 26941189316623) (lf 9150368773764572102686) (lf 26941189316623) (lf 26941189316623)) (node (lf 1062970472298741900) (lf 882790748243132424) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 62129856946281) (lf 8560117987306438590472) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 9597722763) (lf 900814488306475052) (lf 9597722763) (lf 9597722763)) (node (lf 1499191) (lf 7896107278036934131756) (lf 1499191) (lf 1499191)) (node (lf 9076798001593970114710) (lf 1130485979774369812) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905775538391) (lf 8560181039900245147660) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 5838921751) (lf 109964249645128) (lf 5838921751) (lf 5838921751)) (node (lf 1548349) (lf 8855301945472603127860) (lf 1548349) (lf 1548349)) (node (lf 843877) (lf 127553751547952) (lf 843877) (lf 843877)) (node (lf 991297) (lf 7674584206371291693076) (lf 991297) (lf 991297))) (node (node (lf 12148121765) (lf 819749693805658140) (lf 12148121765) (lf 12148121765)) (node (lf 127008023060679) (lf 8855401031261475225664) (lf 127008023060679) (lf 127008023060679)) (node (lf 13282196226605860044900) (lf 630578717843881992) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3359031) (lf 9002947939163911618582) (lf 3359031) (lf 3359031)))) (node (node (node (lf 2483101701) (lf 109962102112284) (lf 8560181064089500958776) (lf 2483101701)) (node (lf 3288719405) (lf 8855301933377975222302) (lf 3288719405) (lf 3288719405)) (node (lf 6510223433) (lf 698136016963354636) (lf 6510223433) (lf 6510223433)) (node (lf 132507192107241) (lf 9002902895471056437256) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 5301985295) (lf 1080971124630487086) (lf 5301985295) (lf 5301985295)) (node (lf 7010591510958326464662) (lf 9150666019036560490540) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 761939) (lf 137998776008726) (lf 761939) (lf 761939)) (node (lf 66528440393785) (lf 6789077437138304417806) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 188437) (lf 117653516173379) (lf 188437) (lf 188437)) (node (lf 1135012671898681516) (lf 9150539922645040398388) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 1925283) (lf 1062950677531951160) (lf 1925283) (lf 1925283)) (node (lf 3195139) (lf 8560172037099036901396) (lf 3195139) (lf 3195139))) (node (node (lf 8486322024707295297670) (lf 1008905279020367900) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 4899528713) (lf 9298122893429356281928) (lf 4899528713) (lf 4899528713)) (node (lf 15638241481) (lf 9002650693891923230728) (lf 15638241481) (lf 15638241481)) (node (lf 3178821) (lf 1107975676205858852) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13221798021) (lf 138546787147804) (lf 8560226106682844512324) (lf 13221798021)) (node (lf 16308953267) (lf 9298113863140357341214) (lf 16308953267) (lf 16308953267)) (node (lf 102762974726246480931749908) (lf 1044920335097200652) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 9224480056519836713138) (lf 7674485122781442850828) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 3288440841) (lf 1135006073083625524) (lf 3288440841) (lf 3288440841)) (node (lf 106115288719541) (lf 9150449847353957941294) (lf 106115288719541) (lf 106115288719541)) (node (lf 2056403) (lf 90170355744804) (lf 2056403) (lf 2056403)) (node (lf 8121032761) (lf 9076536752677232869390) (lf 8121032761) (lf 8121032761))) (node (node (lf 10478164998020038606868) (lf 1135023665269669972) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12819292319) (lf 8265042165009354391606) (lf 12819292319) (lf 12819292319)) (node (lf 15638241477) (lf 936857584546742342) (lf 15638241477) (lf 15638241477)) (node (lf 3473693) (lf 738672805482364950) (lf 3473693) (lf 3473693))) (node (node (lf 127555698196616) (lf 1008916274136809500) (lf 127555698196616) (lf 127555698196616)) (node (lf 114912455614601) (lf 1135043453861691470) (lf 114912455614601) (lf 114912455614601)) (node (lf 13429788193594314407980) (lf 7305586267904576503816) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3277145) (lf 828753594659766310) (lf 3277145) (lf 3277145)))) (node (node (node (lf 13355786375) (lf 963857187447791646) (lf 9076861042636729712710) (lf 13355786375)) (node (lf 93091568025198314593337364) (lf 7896017206044386557996) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5839052823) (lf 137998239137806) (lf 5839052823) (lf 5839052823)) (node (lf 139104933028021) (lf 7305649320498383061004) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 3556941829) (lf 954868685058244672) (lf 3556941829) (lf 3556941829)) (node (lf 1564861) (lf 8855401021365870575662) (lf 1564861) (lf 1564861)) (node (lf 1826911) (lf 1130531060959739942) (lf 1826911) (lf 1826911)) (node (lf 14020088509751603462204) (lf 8707745986390446866446) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 15101075615) (lf 1117024657037197379) (lf 15101075615) (lf 15101075615)) (node (lf 1613893) (lf 9298276005921082507318) (lf 1613893) (lf 1613893)) (node (lf 7986798663) (lf 1130538760359821392) (lf 7986798663) (lf 7986798663)) (node (lf 3211559) (lf 1107967979624464406) (lf 3211559) (lf 3211559))) (node (node (lf 90671650296583557193433100) (lf 1117010363385823260) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 15906513099) (lf 9298276037806919712880) (lf 15906513099) (lf 15906513099)) (node (lf 9298240007368016167084) (lf 7231871349203642138632) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3457393) (lf 882806686598234160) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 1138823) (lf 3506559) (lf 1071984262045827120) (lf 1138823)) (node (lf 61026049810471) (lf 7896017198347805163550) (lf 61026049810471) (lf 61026049810471)) (node (lf 61028331806735) (lf 936833943771676680) (lf 61028331806735) (lf 61028331806735)) (node (lf 62129856913489) (lf 9076626821371245559816) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 7453250302387237781643) (lf 1008900885470511148) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 65424633159703) (lf 954857684640317484) (lf 65424633159703) (lf 65424633159703)) (node (lf 794711) (lf 137998641790996) (lf 794711) (lf 794711)) (node (lf 136905775308983) (lf 8707800028486463782924) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 118208171532435) (lf 963880284506996808) (lf 118208171532435) (lf 118208171532435)) (node (lf 4094074925) (lf 8265042163909842763828) (lf 4094074925) (lf 4094074925)) (node (lf 106994141370981130044981282) (lf 130852286480432) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8389599345) (lf 882786895388868628) (lf 8389599345) (lf 8389599345))) (node (node (lf 8412526040113556504708) (lf 954857684640038940) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1035937878814244998) (lf 9150593972437638709312) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 13282196226605860028488) (lf 8559919828922833928200) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3178809) (lf 9076861016248450646038) (lf 3178809) (lf 3178809)))) (node (node (node (lf 2483200005) (lf 116553870237724) (lf 8781587028970692018232) (lf 2483200005)) (node (lf 4362477613) (lf 8265042151815214858270) (lf 4362477613) (lf 4362477613)) (node (lf 16175079633) (lf 738675560435449868) (lf 16175079633) (lf 16175079633)) (node (lf 132507124990184) (lf 9002947931467330224136) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 783713206178758790) (lf 819754099167117364) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 9076653869361651826838) (lf 8264952088618760306734) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 680011) (lf 891797948437413910) (lf 680011) (lf 680011)) (node (lf 8121147497) (lf 8559964868217642598414) (lf 8121147497) (lf 8121147497))) (node (node (lf 3825377289) (lf 138546787237955) (lf 3825377289) (lf 3825377289)) (node (lf 4362592287) (lf 9298122882434240004148) (lf 4362592287) (lf 4362592287)) (node (lf 1876069) (lf 1130538758749208632) (lf 1876069) (lf 1876069)) (node (lf 3449251) (lf 7674737328758622568468) (lf 3449251) (lf 3449251))) (node (node (lf 12416508041) (lf 963870381587218460) (lf 12416508041) (lf 12416508041)) (node (lf 44535120437257) (lf 9298239987019668127816) (lf 44535120437257) (lf 44535120437257)) (node (lf 16712016073) (lf 6789068426640514777096) (lf 16712016073) (lf 16712016073)) (node (lf 3342661) (lf 7674728330355460833316) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1543577607) (lf 810734798842003486) (lf 9076734940747651481668) (lf 1543577607)) (node (lf 31339638579237) (lf 9150593953745941037086) (lf 31339638579237) (lf 31339638579237)) (node (lf 134705007206597) (lf 1071941932861472780) (lf 134705007206597) (lf 134705007206597)) (node (lf 66528305913909) (lf 7305577262904345001996) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1225005487863463944) (lf 954863187500105782) (lf 1225005487863463944) (lf 1225005487863463944)) (node (lf 136902151184567) (lf 8855337970971087274030) (lf 136902151184567) (lf 136902151184567)) (node (lf 9224371956932425629850) (lf 1130517866685792292) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 136905641238713) (lf 891790796242944014) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10551816850382935736334) (lf 1135024764781297750) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 11806208975238779568176) (lf 963870381587415094) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15906676901) (lf 1062958374113345606) (lf 15906676901) (lf 15906676901)) (node (lf 3408159) (lf 8560027923010472411158) (lf 3408159) (lf 3408159))) (node (node (lf 11611234443) (lf 116553870327836) (lf 11611234443) (lf 11611234443)) (node (lf 128106595131529) (lf 9150593983432754987092) (lf 128106595131529) (lf 128106595131529)) (node (lf 16980484331) (lf 8781325793804024987656) (lf 16980484331) (lf 16980484331)) (node (lf 3318163) (lf 1107976775717486630) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11208417415) (lf 1116982328389730334) (lf 9076870055333542608976) (lf 11208417415)) (node (lf 101716973740181) (lf 7379517379178834346028) (lf 101716973740181) (lf 101716973740181)) (node (lf 135804116164807) (lf 1130511268139532302) (lf 135804116164807) (lf 135804116164807)) (node (lf 139104664330421) (lf 828739301008605196) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 117110136283269) (lf 1008911880586788928) (lf 117110136283269) (lf 117110136283269)) (node (lf 2056381) (lf 9150593962542034059310) (lf 2056381) (lf 2056381)) (node (lf 6376054815) (lf 1130534359494672422) (lf 6376054815) (lf 6376054815)) (node (lf 1139548161054572732) (lf 9076689875064563744782) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 1835200) (lf 1135039060579942512) (lf 1835200) (lf 1835200)) (node (lf 11953940565910645915652) (lf 8265042170506912530496) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16577798375) (lf 1130537662458789992) (lf 16577798375) (lf 16577798375)) (node (lf 3375405) (lf 8560117995003019984918) (lf 3375405) (lf 3375405))) (node (node (lf 90673421238057828838834188) (lf 1135030259721961500) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 15906513093) (lf 698139315229851656) (lf 15906513093) (lf 15906513093)) (node (lf 62129856700463) (lf 828737101985349640) (lf 62129856700463) (lf 62129856700463)) (node (lf 3162487) (lf 1062950674377408560) (lf 3162487) (lf 3162487))))) (node (node (node (node (lf 1204363) (lf 86865915133980) (lf 1108016358136594480) (lf 1204363)) (node (lf 91277957943850287122169870) (lf 7379517371482252951582) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 100949364581849158054887438) (lf 1062934733338279944) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 7584194665) (lf 8707745983091911983112) (lf 7584194665) (lf 7584194665))) (node (node (lf 1946263557) (lf 810743601377476654) (lf 1946263557) (lf 1946263557)) (node (lf 93696104703966975552176150) (lf 9150539918246993887276) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 794709) (lf 936833944576983060) (lf 794709) (lf 794709)) (node (lf 1117028513516011702) (lf 6051198666989325418510) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 819742003734659206) (lf 1117002669690388552) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 8389107757) (lf 954862082686828596) (lf 8389107757) (lf 8389107757)) (node (lf 1876163) (lf 138005084799024) (lf 1876163) (lf 1876163)) (node (lf 8389533761) (lf 1062930883168043028) (lf 8389533761) (lf 8389533761))) (node (node (lf 10847144912193109418018) (lf 1116987273641295900) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 44535120453701) (lf 9298276011418640646208) (lf 44535120453701) (lf 44535120453701)) (node (lf 136904835915977) (lf 5534662808028219293704) (lf 136904835915977) (lf 136904835915977)) (node (lf 3506491) (lf 7674593222366639472676) (lf 3506491) (lf 3506491)))) (node (node (node (lf 10000343173) (lf 123156241842204) (lf 9076861034940148318264) (lf 10000343173)) (node (lf 1466419) (lf 963857187447881758) (lf 1466419) (lf 1466419)) (node (lf 16309199059) (lf 137998104920076) (lf 16309199059) (lf 16309199059)) (node (lf 1990771) (lf 9076842994153359736840) (lf 1990771) (lf 1990771))) (node (node (lf 95668115988614) (lf 900827139937992756) (lf 95668115988614) (lf 95668115988614)) (node (lf 3825655861) (lf 7379517380278345973806) (lf 3825655861) (lf 3825655861)) (node (lf 1810635) (lf 1130533258909286422) (lf 1810635) (lf 1810635)) (node (lf 991349) (lf 738668407435853838) (lf 991349) (lf 991349))) (node (node (lf 1261038683465875464) (lf 1008922871206674499) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 516151) (lf 9150666023434607001652) (lf 516151) (lf 516151)) (node (lf 7047258149) (lf 1044942876092203076) (lf 7047258149) (lf 7047258149)) (node (lf 3408145) (lf 8781587009179482718228) (lf 3408145) (lf 3408145))) (node (node (lf 15637880997) (lf 954868679756480540) (lf 15637880997) (lf 15637880997)) (node (lf 7047094345) (lf 1135023662652096590) (lf 7047094345) (lf 7047094345)) (node (lf 16040943819) (lf 8559955857719852957704) (lf 16040943819) (lf 16040943819)) (node (lf 3293511) (lf 8560181053094384680996) (lf 3293511) (lf 3293511)))) (node (node (node (lf 2617368583) (lf 864777994370547742) (lf 9076861041537218084932) (lf 2617368583)) (node (lf 64324987412501) (lf 7084333445201925619756) (lf 64324987412501) (lf 64324987412501)) (node (lf 1098999269653364932) (lf 1130538755796418572) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 112434528969722038816768052) (lf 6051207673089068548108) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1225023082331209736) (lf 1116992774085738550) (lf 1225023082331209736) (lf 1225023082331209736)) (node (lf 16711622837) (lf 1080959575597367342) (lf 16711622837) (lf 16711622837)) (node (lf 6241820701) (lf 137999849750566) (lf 6241820701) (lf 6241820701)) (node (lf 1121531563521933496) (lf 7231952417295469838350) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 86441664369572064459407374) (lf 1080987068958376032) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 565315) (lf 8855401025763917086774) (lf 565315) (lf 565315)) (node (lf 9003074085041038983332) (lf 1130537660177088582) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3522847) (lf 9076545764274534137878) (lf 3522847) (lf 3522847))) (node (node (lf 26941055131685) (lf 136347495546908) (lf 26941055131685) (lf 26941055131685)) (node (lf 8560226109437932765320) (lf 9150593984532266614870) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16175177957) (lf 7305649318299359805448) (lf 16175177957) (lf 16175177957)) (node (lf 3342691) (lf 7674728331454972461094) (lf 3342691) (lf 3342691)))) (node (node (node (lf 73735) (lf 1135014319085289502) (lf 9076897090125446414440) (lf 73735)) (node (lf 134702591025301) (lf 9150404810258172526636) (lf 134702591025301) (lf 134702591025301)) (node (lf 122609976533143) (lf 1044920335231418382) (lf 122609976533143) (lf 122609976533143)) (node (lf 9150688575524852891828) (lf 1062926485121531916) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 954862087049461892) (lf 1116998271643877440) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 2056383) (lf 9298276001523035996206) (lf 2056383) (lf 2056383)) (node (lf 15101321431) (lf 101165472088112) (lf 15101321431) (lf 15101321431)) (node (lf 974911) (lf 6124994653782087483412) (lf 974911) (lf 974911))) (node (node (lf 1368227) (lf 774706000279355420) (lf 1368227) (lf 1368227)) (node (lf 14295801989) (lf 963875879145553984) (lf 14295801989) (lf 14295801989)) (node (lf 16040911047) (lf 1130537662727225452) (lf 16040911047) (lf 16040911047)) (node (lf 3359023) (lf 8560172038198548529174) (lf 3359023) (lf 3359023))) (node (node (lf 130303739076749) (lf 7379472335485979164702) (lf 130303739076749) (lf 130303739076749)) (node (lf 15906611397) (lf 738675560167014408) (lf 15906611397) (lf 15906611397)) (node (lf 132507192058031) (lf 1044909887320358920) (lf 132507192058031) (lf 132507192058031)) (node (lf 3342711) (lf 936856480001851440) (lf 3342711) (lf 3342711)))))) (node (node (node (node (node (lf 548871) (lf 3416479) (lf 1044943972181000240) (lf 548871)) (node (lf 1062952877763625100) (lf 7822203200455068467230) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1062963874826322060) (lf 137997836484616) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 131957436235950) (lf 7231952413996934955016) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 1138699) (lf 864785697394393132) (lf 1138699) (lf 1138699)) (node (lf 9002839869819446395028) (lf 9150449846254446313516) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1108007568553951382) (lf 1130537656418992142) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 66528440148023) (lf 8707745985290935238668) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 5838659603) (lf 1135014321366990912) (lf 5838659603) (lf 5838659603)) (node (lf 2056363) (lf 864790089736650804) (lf 2056363) (lf 2056363)) (node (lf 15101321425) (lf 138001997414448) (lf 15101321425) (lf 15101321425)) (node (lf 1024065) (lf 6125057704176870785044) (lf 1024065) (lf 1024065))) (node (node (lf 10773348923200854310916) (lf 1116979577059786780) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 98531217785703672605851654) (lf 9150539929242110165056) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9076870068535266164902) (lf 5239505895649074839560) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3391797) (lf 8560181045397803286550) (lf 3391797) (lf 3391797)))) (node (node (node (lf 7158066364012550996100) (lf 100060054863900) (lf 8781532985775163473976) (lf 7158066364012550996100)) (node (lf 1071961176664260750) (lf 9150404802561591132190) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 5436465225) (lf 1130537656016338952) (lf 5436465225) (lf 5436465225)) (node (lf 62129454063665) (lf 8560181037701221892104) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1171471) (lf 95668451000366) (lf 1171471) (lf 1171471)) (node (lf 135802102669463) (lf 8855446056262632734764) (lf 135802102669463) (lf 135802102669463)) (node (lf 991305) (lf 747682760361295894) (lf 991305) (lf 991305)) (node (lf 8121147509) (lf 6051207674188580175886) (lf 8121147509) (lf 8121147509))) (node (node (lf 7896026205551422750854) (lf 1135017070347386952) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12685058221) (lf 1135006070466002996) (lf 12685058221) (lf 12685058221)) (node (lf 1892515) (lf 1130512370469748792) (lf 1892515) (lf 1892515)) (node (lf 7584096321) (lf 8781478922788425629716) (lf 7584096321) (lf 7584096321))) (node (node (lf 11745419399) (lf 864790088797028380) (lf 11745419399) (lf 11745419399)) (node (lf 57729796874311) (lf 9150539933640156676168) (lf 57729796874311) (lf 57729796874311)) (node (lf 16175145189) (lf 7674485120582419595272) (lf 16175145189) (lf 16175145189)) (node (lf 3440961) (lf 1044925280483147812) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13221601413) (lf 136350381572124) (lf 8781541999571487998020) (lf 13221601413)) (node (lf 12282405043) (lf 8265096195010743402526) (lf 12282405043) (lf 12282405043)) (node (lf 5704818709) (lf 1130512367516958732) (lf 5704818709) (lf 5704818709)) (node (lf 16577880275) (lf 6051171644292049518604) (lf 16577880275) (lf 16577880275))) (node (node (lf 3288457225) (lf 1008905279020490804) (lf 3288457225) (lf 3288457225)) (node (lf 8120639541) (lf 7379562416274619760686) (lf 8120639541) (lf 8120639541)) (node (lf 2056415) (lf 1130538756467507222) (lf 2056415) (lf 2056415)) (node (lf 991337) (lf 8560027918612425900046) (lf 991337) (lf 991337))) (node (node (lf 1269907) (lf 1117009266760155220) (lf 1269907) (lf 1269907)) (node (lf 12953575599) (lf 900819986267308086) (lf 12953575599) (lf 12953575599)) (node (lf 6778560549) (lf 1130534361507938372) (lf 6778560549) (lf 6778560549)) (node (lf 3375389) (lf 9076843000750429503508) (lf 3375389) (lf 3375389))) (node (node (lf 127554490237064) (lf 109956397858844) (lf 127554490237064) (lf 127554490237064)) (node (lf 128106595147973) (lf 1117015860944044110) (lf 128106595147973) (lf 128106595147973)) (node (lf 68726792429613) (lf 675614714117668872) (lf 68726792429613) (lf 68726792429613)) (node (lf 3375445) (lf 9076734923155465437220) (lf 3375445) (lf 3375445)))) (node (node (node (lf 9597689991) (lf 86866653634590) (lf 8707908146763358076998) (lf 9597689991)) (node (lf 64324987297813) (lf 7084360466799689891884) (lf 64324987297813) (lf 64324987297813)) (node (lf 1098999269653250196) (lf 747682759824424974) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 134706483601589) (lf 9076473701182937939980) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1220629) (lf 900825483422752832) (lf 1220629) (lf 1220629)) (node (lf 516139) (lf 9150539919346505515054) (lf 516139) (lf 516139)) (node (lf 1810645) (lf 1130512369261789222) (lf 1810645) (lf 1810645)) (node (lf 2056427) (lf 7305793436785970806798) (lf 2056427) (lf 2056427))) (node (node (lf 14966579343) (lf 1135030259721961539) (lf 14966579343) (lf 14966579343)) (node (lf 1630403) (lf 9298167919530025418806) (lf 1630403) (lf 1630403)) (node (lf 7047274535) (lf 1071971070926241872) (lf 7047274535) (lf 7047274535)) (node (lf 3309861) (lf 1062931982679670806) (lf 3309861) (lf 3309861))) (node (node (lf 59926672416805) (lf 1117009263874179100) (lf 59926672416805) (lf 59926672416805)) (node (lf 1925323) (lf 9150666047623862812768) (lf 1925323) (lf 1925323)) (node (lf 139104127590573) (lf 9076536749378697986056) (lf 139104127590573) (lf 139104127590573)) (node (lf 3342697) (lf 9002902911963730853926) (lf 3342697) (lf 3342697))))) (node (node (node (node (lf 1204357) (lf 3359103) (lf 1107994367903711280) (lf 1204357)) (node (lf 61026184060967) (lf 9297942726354516951070) (lf 61026184060967) (lf 61026184060967)) (node (lf 61028331806795) (lf 1130511267736879112) (lf 61028331806795) (lf 61028331806795)) (node (lf 7584211053) (lf 8707691939896383438856) (lf 7584211053) (lf 7584211053))) (node (node (lf 11476770955) (lf 900827139401121836) (lf 11476770955) (lf 11476770955)) (node (lf 31339772698647) (lf 8855337969871575646252) (lf 31339772698647) (lf 31339772698647)) (node (lf 6510272597) (lf 747682760227078164) (lf 6510272597) (lf 6510272597)) (node (lf 136905775538359) (lf 8707754992490189996044) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 47832446984211) (lf 954873077803057219) (lf 47832446984211) (lf 47832446984211)) (node (lf 4362575925) (lf 9150449850652492824628) (lf 4362575925) (lf 4362575925)) (node (lf 876645) (lf 138004279394352) (lf 876645) (lf 876645)) (node (lf 925793) (lf 9002749779680795328532) (lf 925793) (lf 925793))) (node (node (lf 11611185285) (lf 864785690750451740) (lf 11611185285) (lf 11611185285)) (node (lf 127008023044231) (lf 9150548936441364922432) (lf 127008023044231) (lf 127008023044231)) (node (lf 13282160193960349040712) (lf 7231754255613330292744) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3408183) (lf 9076734915458884042774) (lf 3408183) (lf 3408183)))) (node (node (node (lf 4630585349) (lf 109955995164700) (lf 8707755016679445807160) (lf 4630585349)) (node (lf 62125695688749) (lf 9150449838557864919070) (lf 62125695688749) (lf 62125695688749)) (node (lf 7583965257) (lf 698139315498287116) (lf 7583965257) (lf 7583965257)) (node (lf 132507192107217) (lf 9076689871766028861448) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 43433863667727) (lf 1116988376039227438) (lf 43433863667727) (lf 43433863667727)) (node (lf 9076653869361651925158) (lf 9298239971626505338924) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 761931) (lf 828747553654112278) (lf 761931) (lf 761931)) (node (lf 8121147497) (lf 7231799294908138962958) (lf 8121147497) (lf 8121147497))) (node (node (lf 3825393673) (lf 123151745400899) (lf 3825393673) (lf 3825393673)) (node (lf 1564735) (lf 9298113875234985246772) (lf 1564735) (lf 1564735)) (node (lf 1990851) (lf 1130533261190987832) (lf 1990851) (lf 1990851)) (node (lf 3219847) (lf 8781532965983954173972) (lf 3219847) (lf 3219847))) (node (node (lf 12416508069) (lf 1080962874132037660) (lf 12416508069) (lf 12416508069)) (node (lf 57729259986953) (lf 9150593976835685220424) (lf 57729259986953) (lf 57729259986953)) (node (lf 136905372803273) (lf 5534689829625983565832) (lf 136905372803273) (lf 136905372803273)) (node (lf 3195205) (lf 7305739405685070168100) (lf 3195205) (lf 3195205)))) (node (node (node (lf 7231862348606289805445) (lf 774708756708950046) (lf 8707800059272789360708) (lf 7231862348606289805445)) (node (lf 16308920467) (lf 8855401012569777553438) (lf 16308920467) (lf 16308920467)) (node (lf 134704470319301) (lf 1130531059214909452) (lf 134704470319301) (lf 134704470319301)) (node (lf 2007157) (lf 5534689831825006821388) (lf 2007157) (lf 2007157))) (node (node (lf 5435924489) (lf 1135006070465912884) (lf 5435924489) (lf 5435924489)) (node (lf 12416639157) (lf 9298023799943902789678) (lf 12416639157) (lf 12416639157)) (node (lf 1728667) (lf 137999715532836) (lf 1728667) (lf 1728667)) (node (lf 136905775554793) (lf 747675606690611214) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10478164998020038606860) (lf 1080981565829988419) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12819226783) (lf 8855337975369133785142) (lf 12819226783) (lf 12819226783)) (node (lf 15638241445) (lf 1130517868967493702) (lf 15638241445) (lf 15638241445)) (node (lf 3490077) (lf 6789140491931134230550) (lf 3490077) (lf 3490077))) (node (node (lf 1400875) (lf 1080973869248479260) (lf 1400875) (lf 1400875)) (node (lf 128106595147913) (lf 8265105231896812109908) (lf 128106595147913) (lf 128106595147913)) (node (lf 13429788193594314358828) (lf 7674521149379438624776) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3359067) (lf 882796790993518630) (lf 3359067) (lf 3359067)))) (node (node (node (lf 10134610055) (lf 1008895937332641822) (lf 8707908152260916215888) (lf 10134610055)) (node (lf 93091568025196665124454420) (lf 8264952087519248678956) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 7986667543) (lf 828747553117241358) (lf 7986667543) (lf 7986667543)) (node (lf 136905641205973) (lf 7674584201973245181964) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 5704687637) (lf 954868679756505152) (lf 5704687637) (lf 5704687637)) (node (lf 1548467) (lf 9150548926545760272430) (lf 1548467) (lf 1548467)) (node (lf 794719) (lf 1062940781927301158) (lf 794719) (lf 794719)) (node (lf 139104664527037) (lf 9002893891570336563214) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1573022) (lf 1117024662070427760) (lf 1573022) (lf 1573022)) (node (lf 11953940565910847266882) (lf 900825483825446976) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 7986798631) (lf 1062977065811017832) (lf 7986798631) (lf 7986798631)) (node (lf 3260711) (lf 7231952421693516349462) (lf 3260711) (lf 3260711))) (node (node (lf 90673421238059478307651620) (lf 1135024762163740700) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14027415693) (lf 698134917183275016) (lf 14027415693) (lf 14027415693)) (node (lf 1957999) (lf 8707610875103090622472) (lf 1957999) (lf 1957999)) (node (lf 3482023) (lf 891813885987192880) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1204359) (lf 3539327) (lf 1071986461069115440) (lf 1204359)) (node (lf 61026049777679) (lf 8855247890182446678046) (lf 61026049777679) (lf 61026049777679)) (node (lf 61028197523471) (lf 1130517864806744072) (lf 61028197523471) (lf 61028197523471)) (node (lf 62129856913457) (lf 7305793433487435923464) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1155085) (lf 1080958479508570156) (lf 1155085) (lf 1155085)) (node (lf 93694038668630720082395158) (lf 1116987273641574444) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 712777) (lf 828747553519894548) (lf 712777) (lf 712777)) (node (lf 135805995245751) (lf 9076842996352382992396) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 100615985488007) (lf 1080973872671359048) (lf 100615985488007) (lf 100615985488007)) (node (lf 4094074909) (lf 8855337974269622157364) (lf 4094074909) (lf 4094074909)) (node (lf 1892581) (lf 138004682096688) (lf 1892581) (lf 1892581)) (node (lf 8389599329) (lf 891794094777827348) (lf 8389599329) (lf 8389599329))) (node (node (lf 1368103) (lf 963864884028997660) (lf 1368103) (lf 1368103)) (node (lf 8486466154191170060422) (lf 9298167925027583557696) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 136905372803303) (lf 8707493781512778776584) (lf 136905372803303) (lf 136905372803303)) (node (lf 3359035) (lf 747687701318516772) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4630683653) (lf 117658683621404) (lf 9076734934150581715000) (lf 4630683653)) (node (lf 62126769446957) (lf 8855337962174994251806) (lf 62126769446957) (lf 62126769446957)) (node (lf 132506252353737) (lf 1130493675819008012) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507124990160) (lf 9076734907762302648328) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 86871016292486) (lf 864790095440904244) (lf 86871016292486) (lf 86871016292486)) (node (lf 9076653868811560468630) (lf 8855247898978539700270) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12765570287955020955674) (lf 1130512368188047382) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 66528440295481) (lf 8781325797102559870990) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 172041) (lf 138551552344142) (lf 172041) (lf 172041)) (node (lf 532543) (lf 8855446060660679245876) (lf 532543) (lf 532543)) (node (lf 7315726437) (lf 891820488761327684) (lf 7315726437) (lf 7315726437)) (node (lf 3482023) (lf 8560181044298291658772) (lf 3482023) (lf 3482023))) (node (node (lf 15637880999) (lf 1008906378532012060) (lf 15637880999) (lf 15637880999)) (node (lf 7047028805) (lf 9298276015816687157320) (lf 7047028805) (lf 7047028805)) (node (lf 9150666052579048063176) (lf 7231790284410349322248) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3162439) (lf 8560172045895129923620) (lf 3162439) (lf 3162439)))) (node (node (node (lf 2617319431) (lf 819744752982736926) (lf 8707908145663846449220) (lf 2617319431)) (node (lf 31339638579221) (lf 9150666011339979096094) (lf 31339638579221) (lf 31339638579221)) (node (lf 121510330671253) (lf 1130534357749841932) (lf 121510330671253) (lf 121510330671253)) (node (lf 68727329169461) (lf 8559955859918876213260) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1225023080049508360) (lf 954863182198366262) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 16711622839) (lf 9150485876150976970798) (lf 16711622839) (lf 16711622839)) (node (lf 1810525) (lf 1062939682415673380) (lf 1810525) (lf 1810525)) (node (lf 136905708437736) (lf 936826793187737614) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 10551960965571011592206) (lf 1135024762163740739) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12953575609) (lf 1008906378532208694) (lf 12953575609) (lf 12953575609)) (node (lf 16443547845) (lf 1130533262130511942) (lf 16443547845) (lf 16443547845)) (node (lf 3440927) (lf 747680004737122326) (lf 3440927) (lf 3440927))) (node (node (lf 15772000427) (lf 117653516173340) (lf 15772000427) (lf 15772000427)) (node (lf 128107132035209) (lf 9150666041026793046100) (lf 128107132035209) (lf 128107132035209)) (node (lf 139104127639725) (lf 9076473698983914684424) (lf 139104127639725) (lf 139104127639725)) (node (lf 3514795) (lf 7231952430489609371686) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13355901063) (lf 1116979577060089886) (lf 8781713156148537688168) (lf 13355901063)) (node (lf 103916265447573) (lf 7896026213243641315372) (lf 103916265447573) (lf 103916265447573)) (node (lf 118211661586583) (lf 891797947900542990) (lf 118211661586583) (lf 118211661586583)) (node (lf 134705544077493) (lf 882782497342357516) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 98966046916740) (lf 1008911876090257472) (lf 98966046916740) (lf 98966046916740)) (node (lf 1564851) (lf 9298167915131978907694) (lf 1564851) (lf 1564851)) (node (lf 778319) (lf 1130537658029604902) (lf 778319) (lf 778319)) (node (lf 1139548160517701820) (lf 8781587005880947834894) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 303139) (lf 1135043456478969976) (lf 303139) (lf 303139)) (node (lf 14295834821) (lf 8855337980866691924032) (lf 14295834821) (lf 14295834821)) (node (lf 15638257863) (lf 1130538761970434152) (lf 15638257863) (lf 15638257863)) (node (lf 3391789) (lf 9076626829067826954262) (lf 3391789) (lf 3391789))) (node (node (lf 90673421238059478307602444) (lf 1117024657037197340) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14027366541) (lf 1130484879457419272) (lf 14027366541) (lf 14027366541)) (node (lf 61030076637231) (lf 882780298319101960) (lf 61030076637231) (lf 61030076637231)) (node (lf 3211639) (lf 1098979471933243440) (lf 3211639) (lf 3211639))))) (node (node (node (node (lf 1335435) (lf 94568939094044) (lf 7305793459875714990136) (lf 1335435)) (node (lf 131403384938639) (lf 819741998834958366) (lf 131403384938639) (lf 131403384938639)) (node (lf 100949364644900102929465358) (lf 1130533257969762312) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 62129722695729) (lf 8781532959386884407304) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 3020136461) (lf 819750800632234030) (lf 3020136461) (lf 3020136461)) (node (lf 93696104730989123407757334) (lf 8265105209906579554348) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 696393) (lf 1130531059751780372) (lf 696393) (lf 696393)) (node (lf 9150697582724241866934) (lf 666610813397794830) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 963857191810515078) (lf 1117002666804314179) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 8389107741) (lf 963869282075787316) (lf 8389107741) (lf 8389107741)) (node (lf 1876131) (lf 135250333057072) (lf 1876131) (lf 1876131)) (node (lf 8389402689) (lf 1071938082557001748) (lf 8389402689) (lf 8389402689))) (node (node (lf 10847144907794593103878) (lf 1135001672419213340) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 4899528773) (lf 1080973869248528456) (lf 4899528773) (lf 4899528773)) (node (lf 16712016103) (lf 639585917098639368) (lf 16712016103) (lf 16712016103)) (node (lf 3522875) (lf 828752495148138532) (lf 3522875) (lf 3522875)))) (node (node (node (lf 11074084997) (lf 123151745310748) (lf 9076897063737167347768) (lf 11074084997)) (node (lf 3691421747) (lf 1080950779504345118) (lf 3691421747) (lf 3691421747)) (node (lf 16309215443) (lf 828747552983023628) (lf 16309215443) (lf 16309215443)) (node (lf 7986913395) (lf 8781713103371979554824) (lf 7986913395) (lf 7986913395))) (node (node (lf 783713206178758790) (lf 954862087988478004) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 66524279136309) (lf 7896026214343152943150) (lf 66524279136309) (lf 66524279136309)) (node (lf 2056413) (lf 1071941933532561430) (lf 2056413) (lf 2056413)) (node (lf 8121131065) (lf 6789140487533087719438) (lf 8121131065) (lf 8121131065))) (node (node (lf 237595) (lf 1008922877850550356) (lf 237595) (lf 237595)) (node (lf 4228243487) (lf 9298239976024551850036) (lf 4228243487) (lf 4228243487)) (node (lf 7852630117) (lf 1130531062973005892) (lf 7852630117) (lf 7852630117)) (node (lf 3457297) (lf 9002947938064399990804) (lf 3457297) (lf 3457297))) (node (node (lf 15637717129) (lf 963875879145439260) (lf 15637717129) (lf 15637717129)) (node (lf 5436416009) (lf 1080981565829988430) (lf 5436416009) (lf 5436416009)) (node (lf 16040943787) (lf 8707529810309797806088) (lf 16040943787) (lf 16040943787)) (node (lf 3342663) (lf 8707755005684329529380) (lf 3342663) (lf 3342663)))) (node (node (node (lf 4764852231) (lf 900809546275553310) (lf 8560226107782356140102) (lf 4764852231)) (node (lf 31339638464533) (lf 7895990184446622285868) (lf 31339638464533) (lf 31339638464533)) (node (lf 990909030104334484) (lf 698139315632504846) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 112434676557187076642734132) (lf 675616913140924428) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 10134659219) (lf 1116999922186387510) (lf 10134659219) (lf 10134659219)) (node (lf 16711688377) (lf 1116988373153202222) (lf 16711688377) (lf 16711688377)) (node (lf 8389369885) (lf 1130504672680280102) (lf 8389369885) (lf 8389369885)) (node (lf 136905708339384) (lf 7305739393590442262542) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 10671546511) (lf 1117015863829921888) (lf 10671546511) (lf 10671546511)) (node (lf 581699) (lf 9150548930943806783542) (lf 581699) (lf 581699)) (node (lf 1892455) (lf 1130538759688732742) (lf 1892455) (lf 1892455)) (node (lf 3178789) (lf 828744798566744086) (lf 3178789) (lf 3178789))) (node (node (lf 26941055131661) (lf 138546787237916) (lf 26941055131661) (lf 26941055131661)) (node (lf 1044945627757707400) (lf 9298167937122211463254) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16980517101) (lf 7674584199774221926408) (lf 16980517101) (lf 16980517101)) (node (lf 3178857) (lf 8707745999584586399782) (lf 3178857) (lf 3178857)))) (node (node (node (lf 598025) (lf 783720904101576748) (lf 9076870070726705397868) (lf 598025)) (node (lf 134702322458773) (lf 7379562415175108132908) (lf 134702322458773) (lf 134702322458773)) (node (lf 135804653068439) (lf 1130531059349127182) (lf 135804653068439) (lf 135804653068439)) (node (lf 9298262528114529304756) (lf 1098955282677366796) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 954862087049461892) (lf 1116998268757762112) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1466539) (lf 7379517383576880857140) (lf 1466539) (lf 1466539)) (node (lf 15101321375) (lf 138001057775664) (lf 15101321375) (lf 15101321375)) (node (lf 1720439936224313406) (lf 675621311187435540) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 1400995) (lf 900806791724777500) (lf 1400995) (lf 1400995)) (node (lf 8412670170696942895236) (lf 1080969471202017344) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16040911015) (lf 1108015261108060268) (lf 16040911015) (lf 16040911015)) (node (lf 3408175) (lf 8707745990788493377558) (lf 3408175) (lf 3408175))) (node (node (lf 846771849111306380) (lf 7822194193255813709854) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 15906414733) (lf 747682759421771784) (lf 15906414733) (lf 15906414733)) (node (lf 131957436268774) (lf 1062924286098276360) (lf 131957436268774) (lf 131957436268774)) (node (lf 3449251) (lf 1044942872669356080) (lf 3449251) (lf 3449251)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3441021) (lf 1062958370958917680) (lf 77978150488493595035746308)) (node (lf 1433647) (lf 7895990176750040891422) (lf 1433647) (lf 1433647)) (node (lf 1062970472298791052) (lf 828747552714588168) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 131407344877742) (lf 7305739390291907379208) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1006739467) (lf 864785690951942188) (lf 1006739467) (lf 1006739467)) (node (lf 9002857884217955877012) (lf 9298023798844391161900) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1108003719927611542) (lf 1130538755930636302) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 7986667575) (lf 9076680866765797359628) (lf 7986667575) (lf 7986667575))) (node (node (lf 3691241495) (lf 109962102161480) (lf 3691241495) (lf 3691241495)) (node (lf 2056347) (lf 7822284277342989189172) (lf 2056347) (lf 2056347)) (node (lf 15101305041) (lf 114359611818032) (lf 15101305041) (lf 15101305041)) (node (lf 991345) (lf 738671705970737172) (lf 991345) (lf 991345))) (node (node (lf 10773348927598900822020) (lf 783720896249823260) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 98531217821732469624815622) (lf 9298113881832055013440) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1908841) (lf 5460866824533992112136) (lf 1908841) (lf 1908841)) (node (lf 3424565) (lf 8560226081394077073430) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1089541) (lf 105564055535644) (lf 9076680890955053170744) (lf 1089541)) (node (lf 1071961176664227982) (lf 7379562407478526738462) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 6510223439) (lf 1107970729612066824) (lf 6510223439) (lf 6510223439)) (node (lf 7583965233) (lf 8707754990291166740488) (lf 7583965233) (lf 7583965233))) (node (node (lf 3154370575) (lf 1008901984982138926) (lf 3154370575) (lf 3154370575)) (node (lf 135801968418967) (lf 9150593961442522431532) (lf 135801968418967) (lf 135801968418967)) (node (lf 12691900407449786155080) (lf 1130494776001740822) (lf 12691900407449786155080) (lf 12691900407449786155080)) (node (lf 66528440393833) (lf 6124994650483552600078) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1543675913) (lf 116553870327875) (lf 1543675913) (lf 1543675913)) (node (lf 16980091061) (lf 7896161325630509187124) (lf 16980091061) (lf 16980091061)) (node (lf 1990891) (lf 1130517868027969592) (lf 1990891) (lf 1990891)) (node (lf 3162371) (lf 9002839851673342902292) (lf 3162371) (lf 3162371))) (node (node (lf 15503581351) (lf 900818886352863260) (lf 15503581351) (lf 15503581351)) (node (lf 44535120453641) (lf 9298113886230101524552) (lf 44535120453641) (lf 44535120453641)) (node (lf 136904835899593) (lf 8707502788712033533960) (lf 136904835899593) (lf 136904835899593)) (node (lf 3473729) (lf 1071946878650023972) (lf 3473729) (lf 3473729)))) (node (node (node (lf 11074183301) (lf 136347495456796) (lf 9002902928456405270596) (lf 11074183301)) (node (lf 12148170899) (lf 8855392005370522796062) (lf 12148170899) (lf 12148170899)) (node (lf 7852433429) (lf 936833944040112140) (lf 7852433429) (lf 7852433429)) (node (lf 16577880243) (lf 639588116121894924) (lf 16577880243) (lf 16577880243))) (node (node (lf 5435940873) (lf 1080962877555081268) (lf 5435940873) (lf 5435940873)) (node (lf 8120705081) (lf 864786791201767470) (lf 8120705081) (lf 8120705081)) (node (lf 1826971) (lf 747687708499165220) (lf 1826971) (lf 1826971)) (node (lf 8121032761) (lf 8781388847497343172622) (lf 8121032761) (lf 8121032761))) (node (node (lf 1269899) (lf 1117009263874179139) (lf 1269899) (lf 1269899)) (node (lf 12953575583) (lf 7822320307239519846454) (lf 12953575583) (lf 12953575583)) (node (lf 15906709733) (lf 1130537660042870852) (lf 15906709733) (lf 15906709733)) (node (lf 3391773) (lf 9076861015148939018260) (lf 3391773) (lf 3391773))) (node (node (lf 1044936279761125512) (lf 954873077803057180) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 110514274869385) (lf 1117024657037197390) (lf 110514274869385) (lf 110514274869385)) (node (lf 110016824881924623630630956) (lf 6789077433839769534472) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3424599) (lf 8781695104366632828964) (lf 3424599) (lf 3424599)))) (node (node (node (lf 10134560903) (lf 954852741804097566) (lf 9076843028238220197958) (lf 10134560903)) (node (lf 93089501971846011145191444) (lf 7379508371979579588652) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1761367) (lf 1130494775464869902) (lf 1761367) (lf 1761367)) (node (lf 139104933028069) (lf 738667307924226060) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 3557007381) (lf 900827140743299136) (lf 3557007381) (lf 3557007381)) (node (lf 417835) (lf 9298113871936450363438) (lf 417835) (lf 417835)) (node (lf 16980353237) (lf 936839992360697894) (lf 16980353237) (lf 16980353237)) (node (lf 2072701) (lf 7674728318260832927758) (lf 2072701) (lf 2072701))) (node (node (lf 14966841503) (lf 1135030264486920288) (lf 14966841503) (lf 14966841503)) (node (lf 1663171) (lf 9150666024534118629430) (lf 1663171) (lf 1663171)) (node (lf 7449927751) (lf 1130534362313244752) (lf 7449927751) (lf 7449927751)) (node (lf 3326245) (lf 1071939182068629526) (lf 3326245) (lf 3326245))) (node (node (lf 59926672416781) (lf 1135023662652096540) (lf 59926672416781) (lf 59926672416781)) (node (lf 1663115) (lf 9298240000213807661152) (lf 1663115) (lf 1663115)) (node (lf 15906676909) (lf 747672308155727880) (lf 15906676909) (lf 15906676909)) (node (lf 3244397) (lf 8707908129171172032550) (lf 3244397) (lf 3244397))))) (node (node (node (node (lf 1335429) (lf 3383707) (lf 1062963868517138480) (lf 1335429)) (node (lf 61026184060943) (lf 7379508364282998194206) (lf 61026184060943) (lf 61026184060943)) (node (lf 61028331806791) (lf 891797947497889800) (lf 61028331806791) (lf 61028331806791)) (node (lf 62129856946225) (lf 8781478916191355863048) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 13624254603) (lf 94568939372588) (lf 13624254603) (lf 13624254603)) (node (lf 65424767508519) (lf 9150485875051465343020) (lf 65424767508519) (lf 65424767508519)) (node (lf 712789) (lf 1130494775867523092) (lf 712789) (lf 712789)) (node (lf 136905775440087) (lf 9002902897670079692812) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 47832447049751) (lf 954873085252239432) (lf 47832447049751) (lf 47832447049751)) (node (lf 4362575917) (lf 9298023803242437673012) (lf 4362575917) (lf 4362575917)) (node (lf 942181) (lf 129752774836272) (lf 942181) (lf 942181)) (node (lf 925761) (lf 6789149498030877360148) (lf 925761) (lf 925761))) (node (node (lf 15369347237) (lf 900814488306286620) (lf 15369347237) (lf 15369347237)) (node (lf 1035945575462789314) (lf 9298122889031309770816) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 13282196222757368004680) (lf 7305541231908302716936) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3424567) (lf 8707908120375079010326) (lf 3424567) (lf 3424567)))) (node (node (node (lf 2483134469) (lf 109964249595932) (lf 8781541992974418231352) (lf 2483134469)) (node (lf 4362477615) (lf 7822320294045380313118) (lf 4362477615) (lf 4362477615)) (node (lf 15101206729) (lf 1130484879725854732) (lf 15101206729) (lf 15101206729)) (node (lf 132507192074449) (lf 8560226073697495678984) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 96217938911371) (lf 1135002774548742190) (lf 96217938911371) (lf 96217938911371)) (node (lf 9076653869361651925142) (lf 9298276000423524368428) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 761883) (lf 1130504671606538262) (lf 761883) (lf 761883)) (node (lf 991351) (lf 7305586271203111387150) (lf 991351) (lf 991351))) (node (node (lf 188425) (lf 131948912164931) (lf 188425) (lf 188425)) (node (lf 4362592311) (lf 8855401024664405458996) (lf 4362592311) (lf 4362592311)) (node (lf 1990819) (lf 1130534360702631992) (lf 1990819) (lf 1990819)) (node (lf 3293443) (lf 9002893894868871446548) (lf 3293443) (lf 3293443))) (node (node (lf 11208532105) (lf 1135006070465789980) (lf 11208532105) (lf 11208532105)) (node (lf 5436416069) (lf 9298167929425630068808) (lf 5436416069) (lf 5436416069)) (node (lf 16712081641) (lf 6124985639985762959368) (lf 16712081641) (lf 16712081641)) (node (lf 3260741) (lf 7674674287159932289060) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1105927) (lf 783715955963707422) (lf 8781587035567761784900) (lf 1105927)) (node (lf 8929043885775664726162) (lf 9150548917749667250206) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 117112149942421) (lf 1062934733606715404) (lf 117112149942421) (lf 117112149942421)) (node (lf 68727597867093) (lf 6051198665889813790732) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 5436219405) (lf 864791194952532022) (lf 5436219405) (lf 5436219405)) (node (lf 136901614297269) (lf 7896107279136445759534) (lf 136901614297269) (lf 136901614297269)) (node (lf 2056395) (lf 882795697320525860) (lf 2056395) (lf 2056395)) (node (lf 136905775554745) (lf 828740400520232974) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 85837127663780156267462668) (lf 1117010366271782998) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1581121) (lf 9150485880549023481910) (lf 1581121) (lf 1581121)) (node (lf 16443613413) (lf 1044943975603830854) (lf 16443613413) (lf 16443613413)) (node (lf 3522845) (lf 7305649325995941199894) (lf 3522845) (lf 3522845))) (node (node (lf 3154485291) (lf 1117002666804314140) (lf 3154485291) (lf 3154485291)) (node (lf 128107132035269) (lf 9150548947436481200212) (lf 128107132035269) (lf 128107132035269)) (node (lf 139104396091627) (lf 8559964864919107715080) (lf 139104396091627) (lf 139104396091627)) (node (lf 3391835) (lf 891803990382477350) (lf 3391835) (lf 3391835)))) (node (node (node (lf 11208351879) (lf 1080953531370700830) (lf 9076843033735778336848) (lf 11208351879)) (node (lf 93091568025198314593222676) (lf 8855247897879028072492) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 65426780905495) (lf 1130504671069667342) (lf 65426780905495) (lf 65426780905495)) (node (lf 136905641074869) (lf 8707601870102859120652) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 46732801187861) (lf 963875884313002048) (lf 46732801187861) (lf 46732801187861)) (node (lf 1548459) (lf 9298122879135705120814) (lf 1548459) (lf 1548459)) (node (lf 6376054863) (lf 1130533259983028262) (lf 6376054863) (lf 6376054863)) (node (lf 1139548161054703836) (lf 7674737325460087685134) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1835166) (lf 1135039058432458864) (lf 1835166) (lf 1835166)) (node (lf 11953940559313576148996) (lf 7822320312737077985344) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 6912794663) (lf 1130533264412213352) (lf 6912794663) (lf 6912794663)) (node (lf 3309863) (lf 7305739397988488773654) (lf 3309863) (lf 3309863))) (node (node (lf 90673421184014633310388236) (lf 1080987063388209180) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 15906463941) (lf 698136016694919176) (lf 15906463941) (lf 15906463941)) (node (lf 7584211023) (lf 9002758780282980319240) (lf 7584211023) (lf 7584211023)) (node (lf 3195253) (lf 936849882931986480) (lf 3195253) (lf 3195253))))) (node (node (node (node (lf 1335431) (lf 109962102112323) (lf 1099008059235991600) (lf 1335431)) (node (lf 91276186993368266130636814) (lf 9150395795362336374814) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 100949364644900102929465414) (lf 1044920334828765192) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7584210993) (lf 7674728314962298044424) (lf 7584210993) (lf 7584210993))) (node (node (lf 3020005387) (lf 1116987276527599660) (lf 3020005387) (lf 3020005387)) (node (lf 93696104730989123407855654) (lf 7896161321232462676012) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 991319) (lf 1130504671472320532) (lf 991319) (lf 991319)) (node (lf 1117028513516142806) (lf 9076861010750892507148) (lf 1117028513516142806) (lf 1117028513516142806))) (node (node (lf 118208171532423) (lf 1080973869248479299) (lf 118208171532423) (lf 118208171532423)) (node (lf 8389107765) (lf 9150485879449511854132) (lf 8389107765) (lf 8389107765)) (node (lf 1925349) (lf 134148203610139) (lf 1925349) (lf 1925349)) (node (lf 8389599297) (lf 936830091722620948) (lf 8389599297) (lf 8389599297))) (node (node (lf 30239724199943) (lf 1008900880973791260) (lf 30239724199943) (lf 30239724199943)) (node (lf 1035945575395639430) (lf 9150666030031676768320) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 132506789404873) (lf 9076428662987640897544) (lf 132506789404873) (lf 132506789404873)) (node (lf 3391803) (lf 6789149506826970382372) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4630814725) (lf 117653516083228) (lf 9003056044246666379320) (lf 4630814725)) (node (lf 7583703085) (lf 9150485867354883948574) (lf 7583703085) (lf 7583703085)) (node (lf 131956429430984) (lf 747682759690207244) (lf 131956429430984) (lf 131956429430984)) (node (lf 132507124957392) (lf 8707908112678497615880) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 95667109314694) (lf 864790088998453300) (lf 95667109314694) (lf 95667109314694)) (node (lf 1515577) (lf 9297969756748374245422) (lf 1515577) (lf 1515577)) (node (lf 1827037) (lf 1130531059885998102) (lf 1827037) (lf 1827037)) (node (lf 8121147449) (lf 9076473702282449567758) (lf 8121147449) (lf 8121147449))) (node (node (lf 466965) (lf 963886874261880899) (lf 466965) (lf 466965)) (node (lf 4228309039) (lf 9150593965840568942644) (lf 4228309039) (lf 4228309039)) (node (lf 7852597349) (lf 1130512371275055172) (lf 7852597349) (lf 7852597349)) (node (lf 3514795) (lf 8707754996888236507156) (lf 3514795) (lf 3514795))) (node (node (lf 15637733513) (lf 1116992771199516700) (lf 15637733513) (lf 15637733513)) (node (lf 4899512329) (lf 1080980466318344270) (lf 4899512329) (lf 4899512329)) (node (lf 7449976939) (lf 7305577260705321746440) (lf 7449976939) (lf 7449976939)) (node (lf 3211591) (lf 8707745998485074772004) (lf 3211591) (lf 3211591)))) (node (node (node (lf 4764803079) (lf 819741998096760862) (lf 9076843027138708570180) (lf 4764803079)) (node (lf 29140480991253) (lf 9298239963929923944478) (lf 29140480991253) (lf 29140480991253)) (node (lf 134705007206549) (lf 1098963530625744908) (lf 134705007206549) (lf 134705007206549)) (node (lf 112434676557187077582389332) (lf 8707529812508821061644) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 1225023082331226124) (lf 1008906383028650038) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 12953526453) (lf 9298059828740921819182) (lf 12953526453) (lf 12953526453)) (node (lf 6510321693) (lf 1130533259848810532) (lf 6510321693) (lf 6510321693)) (node (lf 1121531563521933496) (lf 1062927584633159694) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 10551960982613777399830) (lf 1080987066810892384) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12953559225) (lf 1116992771199713334) (lf 12953559225) (lf 12953559225)) (node (lf 16443547813) (lf 1071965573368102982) (lf 16443547813) (lf 16443547813)) (node (lf 3473695) (lf 6789149499130388987926) (lf 3473695) (lf 3473695))) (node (node (lf 11745452171) (lf 123151745400860) (lf 11745452171) (lf 11745452171)) (node (lf 1044949476249747652) (lf 9298239993616737894484) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 15906726061) (lf 6125057697579801018376) (lf 15906726061) (lf 15906726061)) (node (lf 3162467) (lf 7305739406784581795878) (lf 3162467) (lf 3162467)))) (node (node (node (lf 13356032135) (lf 1134996726899245086) (lf 9003074085033454960744) (lf 13356032135)) (node (lf 101716973625493) (lf 8264961094718503436332) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804116164759) (lf 1130512367651176462) (lf 135804116164759) (lf 135804116164759)) (node (lf 9298276040563618513108) (lf 891789696731316236) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 116558232961156) (lf 1080969474624847936) (lf 116558232961156) (lf 116558232961156)) (node (lf 1564843) (lf 9150666020136072118318) (lf 1564843) (lf 1564843)) (node (lf 6375989279) (lf 1130538757541249062) (lf 6375989279) (lf 6375989279)) (node (lf 9335178535360133824700) (lf 9076734911060837531662) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 319523) (lf 1135043453861691459) (lf 319523) (lf 319523)) (node (lf 13490495621) (lf 9150485886046581620800) (lf 13490495621) (lf 13490495621)) (node (lf 15638257831) (lf 1130534364192292972) (lf 15638257831) (lf 15638257831)) (node (lf 3457325) (lf 7305793441184017317910) (lf 3457325) (lf 3457325))) (node (node (lf 130303739125925) (lf 1135039055815114780) (lf 130303739125925) (lf 130303739125925)) (node (lf 14832771213) (lf 698140414741495816) (lf 14832771213) (lf 14832771213)) (node (lf 7449731119) (lf 891787497708060680) (lf 7449731119) (lf 7449731119)) (node (lf 3252619) (lf 1107986671322202160) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1597579) (lf 95668450738204) (lf 7674728341350577111096) (lf 1597579)) (node (lf 855780147877691534) (lf 7822239229252087496734) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 100949364644900102929432590) (lf 1071941932593037320) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7584194609) (lf 9002893888271801679880) (lf 7584194609) (lf 7584194609))) (node (node (lf 11610988683) (lf 864786796906020910) (lf 11610988683) (lf 11610988683)) (node (lf 105015777091735) (lf 8855401020266358947884) (lf 105015777091735) (lf 105015777091735)) (node (lf 991317) (lf 1062934734143586324) (lf 991317) (lf 991317)) (node (lf 1117028512710705334) (lf 6789068429939049660430) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 963870386419851410) (lf 1117002671837872200) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 12953559221) (lf 1008905279020580916) (lf 12953559221) (lf 12953559221)) (node (lf 1925351) (lf 138005219033136) (lf 1925351) (lf 1925351)) (node (lf 8121098337) (lf 7231952420594004721684) (lf 8121098337) (lf 8121098337))) (node (node (lf 10847144912192639614982) (lf 900815587817930780) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 57729259987013) (lf 1117002666804363336) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638257865) (lf 6789041405042750504968) (lf 15638257865) (lf 15638257865)) (node (lf 3350935) (lf 882795691481890852) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221568645) (lf 123158389325852) (lf 7674737355146901635140) (lf 13221568645)) (node (lf 3557187603) (lf 1116979577060179998) (lf 3557187603) (lf 3557187603)) (node (lf 14430134419) (lf 882790748511567884) (lf 14430134419) (lf 14430134419)) (node (lf 16577896691) (lf 9003074032256896827400) (lf 16577896691) (lf 16577896691))) (node (node (lf 1006739465) (lf 963869287243235380) (lf 1006739465) (lf 1006739465)) (node (lf 4362543159) (lf 8264961095818015064110) (lf 4362543159) (lf 4362543159)) (node (lf 1810587) (lf 1130534358420930582) (lf 1810587) (lf 1810587)) (node (lf 8121131113) (lf 7231862345302922264590) (lf 8121131113) (lf 8121131113))) (node (node (lf 253979) (lf 1080980469741125716) (lf 253979) (lf 253979)) (node (lf 516143) (lf 9298276004821570879540) (lf 516143) (lf 516143)) (node (lf 7315693605) (lf 1062957274601717828) (lf 7315693605) (lf 7315693605)) (node (lf 3490065) (lf 9076734914359372414996) (lf 3490065) (lf 3490065))) (node (node (lf 15637880969) (lf 1080969471201902620) (lf 15637880969) (lf 15637880969)) (node (lf 57729796874249) (lf 1117010363385823310) (lf 57729796874249) (lf 57729796874249)) (node (lf 9224444023324234301610) (lf 8781316786604770230280) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3408207) (lf 8560226089090658467876) (lf 3408207) (lf 3408207)))) (node (node (node (lf 2617434119) (lf 900806791725080606) (lf 8707800060372300988486) (lf 2617434119)) (node (lf 64325255864357) (lf 8264925065921484406828) (lf 64325255864357) (lf 64325255864357)) (node (lf 1098999269653364884) (lf 698140415144149006) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 139104933028083) (lf 7305586270103599759372) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 14161191059) (lf 1135007172595253302) (lf 14161191059) (lf 14161191059)) (node (lf 1116998273120780468) (lf 1135002771931119662) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 15101305045) (lf 882796796832153638) (lf 15101305045) (lf 15101305045)) (node (lf 136905574121656) (lf 7674674275065304383502) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 12819095703) (lf 1117015860944044099) (lf 12819095703) (lf 12819095703)) (node (lf 614467) (lf 9298122883533751631926) (lf 614467) (lf 614467)) (node (lf 7449944167) (lf 1044949473161969744) (lf 7449944167) (lf 7449944167)) (node (lf 3195173) (lf 882787994900496406) (lf 3195173) (lf 3195173))) (node (node (lf 24741897609229) (lf 963886874261880860) (lf 24741897609229) (lf 24741897609229)) (node (lf 1044949476249747592) (lf 9150666042126304673878) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 139104396091565) (lf 8560027915313891016712) (lf 139104396091565) (lf 139104396091565)) (node (lf 3211625) (lf 9002893904764476096550) (lf 3211625) (lf 3211625)))) (node (node (node (lf 13490004103) (lf 878297596391964716) (lf 9076897092324469669996) (lf 13490004103)) (node (lf 6936804533563976614036) (lf 7822284272944942678060) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 135804116066455) (lf 1062934733740933134) (lf 135804116066455) (lf 135804116066455)) (node (lf 2023543) (lf 8707691942095406694412) (lf 2023543) (lf 2023543))) (node (node (lf 116560313360516) (lf 1116999922857476160) (lf 116560313360516) (lf 116560313360516)) (node (lf 1466523) (lf 8264961099116549947444) (lf 1466523) (lf 1466523)) (node (lf 14967038111) (lf 107762541953072) (lf 14967038111) (lf 14967038111)) (node (lf 1024121) (lf 6789077440436839301140) (lf 1024121) (lf 1024121))) (node (node (lf 1466531) (lf 954849988058529820) (lf 1466531) (lf 1466531)) (node (lf 1630279) (lf 1116998268757852224) (lf 1630279) (lf 1630279)) (node (lf 16577781959) (lf 1130537662861443182) (lf 16577781959) (lf 16577781959)) (node (lf 3457327) (lf 8781532967083465801750) (lf 3457327) (lf 3457327))) (node (node (lf 1062952877763674276) (lf 7895981169550786134046) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 15906611341) (lf 1130494775062216712) (lf 15906611341) (lf 15906611341)) (node (lf 1080995317913796782) (lf 1071931485487235080) (lf 1080995317913796782) (lf 1080995317913796782)) (node (lf 3187075) (lf 1071964470836232240) (lf 3187075) (lf 3187075)))))) (node (node (node (node (node (lf 1106053) (lf 3506557) (lf 1071965570347876400) (lf 1106053)) (node (lf 26941189349415) (lf 8855220868584682405918) (lf 26941189349415) (lf 26941189349415)) (node (lf 1062970471896088716) (lf 1130504670667014152) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 1974385) (lf 7674674271766769500168) (lf 1974385) (lf 1974385))) (node (node (lf 80396297311661228071944203) (lf 900814494413422636) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 9002857885867424645268) (lf 7822320301741961707564) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1108007568553853078) (lf 698140415546802196) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 113038991888536552793096246) (lf 7674737324360576057356) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 5838725143) (lf 109956397858883) (lf 5838725143) (lf 5838725143)) (node (lf 9224227824150015983770) (lf 7896071253637961613364) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 123709958095056) (lf 138002668585008) (lf 123709958095056) (lf 123709958095056)) (node (lf 991329) (lf 6789140490831622602772) (lf 991329) (lf 991329))) (node (node (lf 88255274414894044026257412) (lf 810742494416699420) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 98531217821735768159698950) (lf 8265105220901695832128) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 108807751488355205487820872) (lf 6051162634893771505672) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3506485) (lf 8781587010278994346006) (lf 3506485) (lf 3506485)))) (node (node (node (lf 872488965) (lf 105557613084700) (lf 7674737348549831868472) (lf 872488965)) (node (lf 8781505959233624260750) (lf 7822284265248361283614) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 7583965263) (lf 1130538755527983112) (lf 7583965263) (lf 7583965263)) (node (lf 111225344864161882050265136) (lf 8781541966586139164680) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 5301854223) (lf 1080959579020197934) (lf 5301854223) (lf 5301854223)) (node (lf 135801968320663) (lf 9298167914032467279916) (lf 135801968320663) (lf 135801968320663)) (node (lf 778333) (lf 85222217875478) (lf 778333) (lf 778333)) (node (lf 8121147509) (lf 675618012652552206) (lf 8121147509) (lf 8121147509))) (node (node (lf 3825393685) (lf 117658683621454) (lf 3825393685) (lf 3825393685)) (node (lf 16980091053) (lf 8855392017465150701620) (lf 16980091053) (lf 16980091053)) (node (lf 1925315) (lf 1130531062167699512) (lf 1925315) (lf 1925315)) (node (lf 3187075) (lf 7305793440084505690132) (lf 3187075) (lf 3187075))) (node (node (lf 15503646887) (lf 963869282075574300) (lf 15503646887) (lf 15503646887)) (node (lf 7047028807) (lf 8265105225299742343240) (lf 7047028807) (lf 7047028807)) (node (lf 16712016101) (lf 8781289765007005958152) (lf 16712016101) (lf 16712016101)) (node (lf 3547567) (lf 1098968476816900132) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221666949) (lf 138549404860444) (lf 9076689904751377694788) (lf 13221666949)) (node (lf 12282388627) (lf 9150539910550412492830) (lf 12282388627) (lf 12282388627)) (node (lf 64327135043605) (lf 1130517865075179532) (lf 64327135043605) (lf 64327135043605)) (node (lf 16309182643) (lf 7305550241306580729868) (lf 16309182643) (lf 16309182643))) (node (node (lf 5436219407) (lf 1116991674574110772) (lf 5436219407) (lf 5436219407)) (node (lf 11511308769138242404404) (lf 8855301942174068244526) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 1728715) (lf 90163174998043) (lf 1728715) (lf 1728715)) (node (lf 991289) (lf 9002749776382260445198) (lf 991289) (lf 991289))) (node (node (lf 10478020865789331144716) (lf 1117009268907638868) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 12819292335) (lf 7896107283534492270646) (lf 12819292335) (lf 12819292335)) (node (lf 16443580645) (lf 1130538759554515012) (lf 16443580645) (lf 16443580645)) (node (lf 3440925) (lf 6125057705276382412822) (lf 3440925) (lf 3440925))) (node (node (lf 127555698213000) (lf 963880277192015900) (lf 127555698213000) (lf 127555698213000)) (node (lf 128107132035271) (lf 1135039055815114830) (lf 128107132035271) (lf 128107132035271)) (node (lf 13429734148749317144620) (lf 7231799291609604079624) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3211609) (lf 9076861023945032040484) (lf 3211609) (lf 3211609)))) (node (node (node (lf 11208302727) (lf 954849988058832926) (lf 9003074066341757288518) (lf 11208302727)) (node (lf 93091568025198314593337380) (lf 7822230229749414133804) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 7986667591) (lf 85221681004558) (lf 7986667591) (lf 7986667591)) (node (lf 139104933028053) (lf 6789140486433576091660) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 5704491029) (lf 105558351306816) (lf 5704491029) (lf 5704491029)) (node (lf 11584834534455200006170) (lf 8265105211006091182126) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 2072797) (lf 1130517866820010022) (lf 2072797) (lf 2072797)) (node (lf 8389566573) (lf 8560172033800502018062) (lf 8389566573) (lf 8389566573))) (node (node (lf 8191210140077751713934) (lf 1117024659922944112) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1728707) (lf 9298239977124063477814) (lf 1728707) (lf 1728707)) (node (lf 7449927719) (lf 1130537660848177232) (lf 7449927719) (lf 7449927719)) (node (lf 3162407) (lf 1098960780235505686) (lf 3162407) (lf 3162407))) (node (node (lf 59926403915789) (lf 1080981565829988380) (lf 59926403915789) (lf 59926403915789)) (node (lf 14027415749) (lf 9298276029010826690656) (lf 14027415749) (lf 14027415749)) (node (lf 16980484269) (lf 6789149491433807593480) (lf 16980484269) (lf 16980484269)) (node (lf 3285391) (lf 9076861025044543668262) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1597573) (lf 3441023) (lf 1062977062656868400) (lf 1597573)) (node (lf 25841409253391) (lf 7822230222052832739358) (lf 25841409253391) (lf 25841409253391)) (node (lf 44535523106831) (lf 1130512367248523272) (lf 44535523106831) (lf 44535523106831)) (node (lf 7584211049) (lf 9002839845076273135624) (lf 7584211049) (lf 7584211049))) (node (node (lf 13624270987) (lf 954857689941966892) (lf 13624270987) (lf 13624270987)) (node (lf 30239992635415) (lf 9298059827641410191404) (lf 30239992635415) (lf 30239992635415)) (node (lf 6510272585) (lf 85222083657748) (lf 6510272585) (lf 6510272585)) (node (lf 136905775440055) (lf 9076689873965052117004) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 100615985488019) (lf 963880277192015939) (lf 100615985488019) (lf 100615985488019)) (node (lf 4362575901) (lf 7822320306140008218676) (lf 4362575901) (lf 4362575901)) (node (lf 876647) (lf 138004547862576) (lf 876647) (lf 876647)) (node (lf 794689) (lf 828743699055116308) (lf 794689) (lf 794689))) (node (node (lf 15369412773) (lf 94563234840604) (lf 15369412773) (lf 15369412773)) (node (lf 963880284776317062) (lf 8855446067257749012544) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 13282196226605860044872) (lf 7674476113383164837896) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3506487) (lf 9076843001849941131286) (lf 3506487) (lf 3506487)))) (node (node (node (lf 4630618117) (lf 116559171977244) (lf 9076689898154307928120) (lf 4630618117)) (node (lf 7583703087) (lf 7896107270340352737310) (lf 7583703087) (lf 7583703087)) (node (lf 16174948553) (lf 698140415009931276) (lf 16174948553) (lf 16174948553)) (node (lf 132507057856721) (lf 8707800026287440527368) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 96217938911367) (lf 1135014320159031342) (lf 96217938911367) (lf 96217938911367)) (node (lf 9076626847213796245654) (lf 7084360467899201519662) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 778315) (lf 1130511268676403222) (lf 778315) (lf 778315)) (node (lf 8121147449) (lf 7674521152677973508110) (lf 8121147449) (lf 8121147449))) (node (node (lf 466967) (lf 136350381572174) (lf 466967) (lf 466967)) (node (lf 4362592303) (lf 9150548929844295155764) (lf 4362592303) (lf 4362592303)) (node (lf 8929278100447367282850) (lf 1130537659237564472) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3350935) (lf 9076680871163843870740) (lf 3350935) (lf 3350935))) (node (node (lf 15637733541) (lf 900819985864507420) (lf 15637733541) (lf 15637733541)) (node (lf 57729796874309) (lf 9150666034429723279432) (lf 57729796874309) (lf 57729796874309)) (node (lf 16175145161) (lf 666607514862911496) (lf 16175145161) (lf 16175145161)) (node (lf 3293509) (lf 7305793448880598712356) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1006706695) (lf 810737553727979550) (lf 9002947964452679057476) (lf 1006706695)) (node (lf 1482805) (lf 9298122870339612098590) (lf 1482805) (lf 1482805)) (node (lf 134704470319253) (lf 1130533258238197772) (lf 134704470319253) (lf 134704470319253)) (node (lf 68727597867061) (lf 666609713886167052) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 5436219401) (lf 100060793167926) (lf 5436219401) (lf 5436219401)) (node (lf 12953526455) (lf 8265042160611307880494) (lf 12953526455) (lf 12953526455)) (node (lf 1663131) (lf 936838892849070116) (lf 1663131) (lf 1663131)) (node (lf 136905775456441) (lf 882783596853985294) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1302559) (lf 1117010363385823299) (lf 1302559) (lf 1302559)) (node (lf 4362543153) (lf 9298059833138968330294) (lf 4362543153) (lf 4362543153)) (node (lf 15906676933) (lf 1130531063107223622) (lf 15906676933) (lf 15906676933)) (node (lf 3359007) (lf 7674584207470803320854) (lf 3359007) (lf 3359007))) (node (node (lf 11745468587) (lf 1135017065582231580) (lf 11745468587) (lf 11745468587)) (node (lf 114912455598217) (lf 9298122900026426048596) (lf 114912455598217) (lf 114912455598217)) (node (lf 16175177963) (lf 8707538817509052563464) (lf 16175177963) (lf 16175177963)) (node (lf 3539291) (lf 936839987327270950) (lf 3539291) (lf 3539291)))) (node (node (node (lf 13355835527) (lf 1080950779504255006) (lf 9076861048134287851600) (lf 13355835527)) (node (lf 101716973740197) (lf 9297969755648862617644) (lf 101716973740197) (lf 101716973740197)) (node (lf 103367511432038389123694614) (lf 882790748645785614) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 139104664461525) (lf 9002749775282748817420) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 117110136283283) (lf 963875879145463872) (lf 117110136283283) (lf 117110136283283)) (node (lf 1548443) (lf 8855446057362144362542) (lf 1548443) (lf 1548443)) (node (lf 778327) (lf 1071947981182058534) (lf 778327) (lf 778327)) (node (lf 1139548161054703804) (lf 8560181040999756775438) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 15033958558) (lf 1135039055815114819) (lf 15033958558) (lf 15033958558)) (node (lf 97926681115941660810297348) (lf 7896107289032050409536) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040927463) (lf 1130534363923857512) (lf 16040927463) (lf 16040927463)) (node (lf 3326247) (lf 7674674279463350894614) (lf 3326247) (lf 3326247))) (node (node (lf 90673421238059478307651596) (lf 1117015860944044060) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 15906463885) (lf 1130481580922486792) (lf 15906463885) (lf 15906463885)) (node (lf 7584210991) (lf 9076545756577952743432) (lf 7584210991) (lf 7584210991)) (node (lf 3277173) (lf 1044936275599491120) (lf 3277173) (lf 3277173))))) (node (node (node (node (lf 1597575) (lf 89620801110044) (lf 1108015258624950320) (lf 1597575)) (node (lf 91277957943850287122169894) (lf 9297969747952281223198) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 100948774286038799349235726) (lf 1130531058946473992) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 62129856716849) (lf 8560172030501967134728) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 24740957888523) (lf 1135001675037114412) (lf 24740957888523) (lf 24740957888523)) (node (lf 93696104730989123407855638) (lf 8855392013067104190508) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510256201) (lf 1130512368053829652) (lf 6510256201) (lf 6510256201)) (node (lf 1117028513516142774) (lf 5534689832924518449166) (lf 1117028513516142774) (lf 1117028513516142774))) (node (node (lf 118209782210711) (lf 1080973874818842696) (lf 118209782210711) (lf 118209782210711)) (node (lf 4094009373) (lf 9298059832039456702516) (lf 4094009373) (lf 4094009373)) (node (lf 1990885) (lf 134150821412912) (lf 1990885) (lf 1990885)) (node (lf 8389533793) (lf 1044916484390125588) (lf 8389533793) (lf 8389533793))) (node (node (lf 10846928735012479320070) (lf 1080958476085461020) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1646665) (lf 9298239982621621616704) (lf 1646665) (lf 1646665)) (node (lf 16175145191) (lf 5460875831733246869512) (lf 16175145191) (lf 16175145191)) (node (lf 3473723) (lf 7305658340891777351716) (lf 3473723) (lf 3473723)))) (node (node (node (lf 9463472261) (lf 123151745048604) (lf 9076843020541638803512) (lf 9463472261)) (node (lf 7583834161) (lf 9298059819944828796958) (lf 7583834161) (lf 7583834161)) (node (lf 14430150867) (lf 85221546786828) (lf 14430150867) (lf 14430150867)) (node (lf 132506990739664) (lf 8781695088973470040072) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 95668115988618) (lf 900818892459933748) (lf 95668115988618) (lf 95668115988618)) (node (lf 35737953558581) (lf 7084369475098456277038) (lf 35737953558581) (lf 35737953558581)) (node (lf 1810643) (lf 1062934734277804054) (lf 1810643) (lf 1810643)) (node (lf 8121131113) (lf 6125057700878335901710) (lf 8121131113) (lf 8121131113))) (node (node (lf 466953) (lf 1008922875703066708) (lf 466953) (lf 466953)) (node (lf 4228309023) (lf 9298167918430513791028) (lf 4228309023) (lf 4228309023)) (node (lf 7047258181) (lf 936856485035114564) (lf 7047258181) (lf 7047258181)) (node (lf 3358987) (lf 9076689878363098628116) (lf 3358987) (lf 3358987))) (node (node (lf 12416491657) (lf 900825483422728220) (lf 12416491657) (lf 12416491657)) (node (lf 57729259970569) (lf 1117009263874179150) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040960235) (lf 7674512142180183867400) (lf 16040960235) (lf 16040960235)) (node (lf 3260743) (lf 7674737337554715590692) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1543626759) (lf 864780749256523806) (lf 9003074065242245660740) (lf 1543626759)) (node (lf 64324987412517) (lf 9298275992726942973982) (lf 64324987412517) (lf 64324987412517)) (node (lf 134704470204565) (lf 1130537656284774412) (lf 134704470204565) (lf 134704470204565)) (node (lf 112434676557187077582258228) (lf 9002677717688710758412) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 1225023082331226120) (lf 1080971125167358006) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 136902151184565) (lf 963865983540903982) (lf 136902151184565) (lf 136902151184565)) (node (lf 8389369941) (lf 91269867372582) (lf 8389369941) (lf 8389369941)) (node (lf 136905708437688) (lf 1107963581577953294) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 10551960982613777399822) (lf 1080987063388209219) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 106115624304824) (lf 9150539923744552026166) (lf 106115624304824) (lf 106115624304824)) (node (lf 15369543845) (lf 1130534361642156102) (lf 15369543845) (lf 15369543845)) (node (lf 3490079) (lf 8781397859094644441110) (lf 3490079) (lf 3490079))) (node (node (lf 1417261) (lf 131948912164892) (lf 1417261) (lf 1417261)) (node (lf 936859236700815496) (lf 9298276022413756923988) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 139104396091621) (lf 738665108900970504) (lf 139104396091621) (lf 139104396091621)) (node (lf 3309923) (lf 7305793449980110340134) (lf 3309923) (lf 3309923)))) (node (node (node (lf 1122313) (lf 1134993975838007326) (lf 9076861061328427384936) (lf 1122313)) (node (lf 134702591025317) (lf 8855256905078282829868) (lf 134702591025317) (lf 134702591025317)) (node (lf 135804653068487) (lf 936833944174329870) (lf 135804653068487) (lf 135804653068487)) (node (lf 9298276040563618513076) (lf 936825693676109836) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 116560313360530) (lf 1080969471201927232) (lf 116560313360530) (lf 116560313360530)) (node (lf 1564827) (lf 9298239972726016966702) (lf 1564827) (lf 1564827)) (node (lf 778271) (lf 101158828245019) (lf 778271) (lf 778271)) (node (lf 974959) (lf 9076861011850404134926) (lf 974959) (lf 974959))) (node (node (lf 1351843) (lf 1135043458626453624) (lf 1351843) (lf 1351843)) (node (lf 15369674949) (lf 9298059838636526469184) (lf 15369674949) (lf 15369674949)) (node (lf 16577847527) (lf 1099008061853302892) (lf 16577847527) (lf 16577847527)) (node (lf 3506477) (lf 7674728322658879438870) (lf 3506477) (lf 3506477))) (node (node (lf 130304812884133) (lf 1135043453861691420) (lf 130304812884133) (lf 130304812884133)) (node (lf 15906513037) (lf 1130485978969063432) (lf 15906513037) (lf 15906513037)) (node (lf 132507192090799) (lf 936823494652854280) (lf 132507192090799) (lf 132507192090799)) (node (lf 3277175) (lf 891820483057057840) (lf 3277175) (lf 3277175))))) (node (node (node (node (lf 1335443) (lf 98966985670684) (lf 8560172056890246201400) (lf 1335443)) (node (lf 1071961176664260774) (lf 7896026205547059920926) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 100949364644899552838074382) (lf 1130534357481406472) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7584161873) (lf 9076680864566774104072) (lf 7584161873) (lf 7584161873))) (node (node (lf 11610988677) (lf 878307492130979886) (lf 11610988677) (lf 11610988677)) (node (lf 101717107859607) (lf 9150548925446248644652) (lf 101717107859607) (lf 101717107859607)) (node (lf 794697) (lf 1130538756333289492) (lf 794697) (lf 794697)) (node (lf 1112522164304265398) (lf 7674512145478718750734) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 963870385950048390) (lf 1135017068199903304) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12953559213) (lf 1080962874132250676) (lf 12953559213) (lf 12953559213)) (node (lf 1990887) (lf 882806692436803640) (lf 1990887) (lf 1990887)) (node (lf 8121098305) (lf 7305739396888977145876) (lf 8121098305) (lf 8121098305))) (node (node (lf 88859811120685952352403462) (lf 963865983540641820) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 40136939708425) (lf 1135017065582280776) (lf 40136939708425) (lf 40136939708425)) (node (lf 136905372803301) (lf 7231763262812585050120) (lf 136905372803301) (lf 136905372803301)) (node (lf 3375425) (lf 891802890870849572) (lf 3375425) (lf 3375425)))) (node (node (node (lf 10000375941) (lf 131952334995484) (lf 8560181070686570725444) (lf 10000375941)) (node (lf 3691405331) (lf 1134993975838097438) (lf 3691405331) (lf 3691405331)) (node (lf 1744981) (lf 1130511268005314572) (lf 1744981) (lf 1744981)) (node (lf 16443662547) (lf 9076861008551869251592) (lf 16443662547) (lf 16443662547))) (node (node (lf 3288457229) (lf 1008905279020367907) (lf 3288457229) (lf 3288457229)) (node (lf 8120639543) (lf 8855256906177794457646) (lf 8120639543) (lf 8120639543)) (node (lf 1827027) (lf 1130537656955863062) (lf 1827027) (lf 1827027)) (node (lf 66528306077753) (lf 7305649321597894688782) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 221195) (lf 1080980466318344259) (lf 221195) (lf 221195)) (node (lf 516127) (lf 7379562420672666271798) (lf 516127) (lf 516127)) (node (lf 7852564549) (lf 1130533261996294212) (lf 7852564549) (lf 7852564549)) (node (lf 3424537) (lf 8707908119275567382548) (lf 3424537) (lf 3424537))) (node (node (lf 101166211170440) (lf 1116998268757737500) (lf 101166211170440) (lf 101166211170440)) (node (lf 7047028745) (lf 1135024762163740750) (lf 7047028745) (lf 7047028745)) (node (lf 1941613) (lf 9002677715489687502856) (lf 1941613) (lf 1941613)) (node (lf 3457359) (lf 8781587017975575740452) (lf 3457359) (lf 3457359)))) (node (node (node (lf 4764917767) (lf 900827138461597726) (lf 9002947965552190685254) (lf 4764917767)) (node (lf 64325255864341) (lf 8855220876281263800364) (lf 64325255864341) (lf 64325255864341)) (node (lf 1098995421161226388) (lf 1130485979371716622) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 136905641320661) (lf 7674521151578461880332) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 12013723795) (lf 1135014320695902262) (lf 12013723795) (lf 12013723795)) (node (lf 499755) (lf 7896161322331974303790) (lf 499755) (lf 499755)) (node (lf 1843421) (lf 1130511269750145062) (lf 1843421) (lf 1843421)) (node (lf 2072827) (lf 8781478919489890746382) (lf 2072827) (lf 2072827))) (node (node (lf 14966579351) (lf 1117015865977405536) (lf 14966579351) (lf 14966579351)) (node (lf 680003) (lf 8855446061760190873654) (lf 680003) (lf 680003)) (node (lf 7986815079) (lf 1062963871671484496) (lf 7986815079) (lf 7986815079)) (node (lf 3227941) (lf 891795194289455126) (lf 3227941) (lf 3227941))) (node (node (lf 59926403964965) (lf 1008922871206674460) (lf 59926403964965) (lf 59926403964965)) (node (lf 1044949476249731208) (lf 9298239994716249522262) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 16175177901) (lf 8707601867903835865096) (lf 16175177901) (lf 16175177901)) (node (lf 3260777) (lf 7674737338654227218470) (lf 3260777) (lf 3260777)))) (node (node (node (lf 13490004101) (lf 810742501865848876) (lf 13490004101) (lf 13490004101)) (node (lf 9002857885867424759972) (lf 7896071249239915102252) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1108007568553951430) (lf 1071941932995690510) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8121147479) (lf 9076626823570268815372) (lf 8121147479) (lf 8121147479))) (node (node (lf 1237015) (lf 1135012670153392192) (lf 1237015) (lf 1237015)) (node (lf 2056371) (lf 8855256909476329340980) (lf 2056371) (lf 2056371)) (node (lf 1843297) (lf 138001863180336) (lf 1843297) (lf 1843297)) (node (lf 1024113) (lf 7231799298206673846292) (lf 1024113) (lf 1024113))) (node (node (lf 1351717) (lf 963857187447488540) (lf 1351717) (lf 1351717)) (node (lf 47834058006599) (lf 1135012667535769664) (lf 47834058006599) (lf 47834058006599)) (node (lf 16577781927) (lf 1130538762373087342) (lf 16577781927) (lf 16577781927)) (node (lf 3506479) (lf 9076680872263355498518) (lf 3506479) (lf 3506479))) (node (node (lf 1062944631225090188) (lf 8855211861385427648542) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1062970472298791108) (lf 74770012135432) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 1080995317913796782) (lf 1098953083654111240) (lf 1080995317913796782) (lf 1080995317913796782)) (node (lf 3219847) (lf 1107993268392067120) (lf 3219847) (lf 3219847)))))))
set_option maxRecDepth 524288 in
private def p29043 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x15cc1e58390a3ab1a1c8ea876e88c71a44157445f88be12dc23151f9826a3c248fbc039010147ae03091eaa3eb0c7c0fd437b86c20dea8f9c56d00c20d6c15f8495237e47841c251a3a346067a8f8c4c7098211fa8f7c2ed043947b601b8080a1d743ac058427385160672138c27304e20c1a8f5c56923c245960ba9164a3d309e407b51e788ca1a628efd1df1cd603247d051dfa3be3b040618fa0a3bf477c8d951e582b602ca8f1c5210a46008a88dc35b070a119488d518b86b60a448c591bf23c3468c3dc51df82b645a28e8c54923a1477623884d0a3b7081405a51d982c602ca8ebc0550ad147563ce87f8a3a7115c13c8678a2cb15ac8b251d1878616ca8e7c35900560dba8e6c6290ade17fa8e5c46523930a2408f51c78c7a1a5a8e2c73d0ea1470e0159194a38305d42b58291033946fe0ba856d033946f60ad8ec0a37708240cd51b986b605d42b6819d070a0a24232869aa36f081405d51b58f72468c0cd51b3825a3d3a8d8c03f226915a61ad856908ce0e128d7c6c30b1946b63dc87d10fc21b0c2c351ab82663c228d4c1090709469e3df87b4a34b09e407c51a38fa21db28d0c4c107fd467e299858ca33b15dc34f919b8a4a18128ccd1490fb5465e105819aa32b0d6429f844106dd464e760848782b60472242c485097e121a86fc07521bd464621b8482a31f18f42a9852ea31b110c1b747d586c21f528c4c2912311462e2b4846d0709057e0af9170856315f40348392855f0abc17982b0a27705cc89d518982ea46028c3c175051a06748a8858ea30b002c0038118a307001c08d51818ac601740ce517f8c7a1b3434d438d86c60e32143c06f07210a0e14382eb050507561a3810f00460754056821c82430f342a485b2823b0484009811ca2fb036c07947758fd61dd28bdc5610b1945e62ab8190a2ef0a9c15181c0889b11342685175811202828b9c347055145c606d811aa2df144c28a85fc9de7109c05485f11de53f7e2b085631fbd060e0b9802d03ce060a8b6c0db01f11a7606d808900451a6634c851f0d3906a60bc857f035145ae1a190d68f370b9c3d3879a8f1b1fec3c64649887219228b4c0890165459e0bd81d100454596146819ca2c7005429751618ada0e0e1ad8382a0771af4364903aa2bf0d6c0308384a2bb1d843f7c7e70fdd456e02380f4a2b305e42bd852ea2af0bbc26851558b16454e0cd91518c021f6a87cc01321f1453e0e7821c8c8714bc370864309a1061e0b9802d0a72061a8a6c1730ec6061a8a5c35906d90e061ad8380a2931ff43d95147897a133c200514582e6060a8a1c0650101450610e85fea27f15bc2d9463f8dc218fa89ec3590a6e0ebc1b6463f8c7e134289dc25b0a7200c40c251398a6e0ecc2c651378ce21bc289ac0db01e944ce2718373080144c609e8337020a0552897c13d067602ac0ab512d8b5610bc31b512b8dfe1bf45f15129a2522e3c37f8b92a2531c343818be48de7139c37940fd8dbe1bc4379863d0a9a14ba07bc0f7001603f2395c43d0042004c24184810afa0e42394c0050e561ca2893c073224d1cfe3fd873ea24f0d8c23e857d07294496309855d0b1d114629c81828897112c22884d0a24715fc36d51218aba183c2c7511f8d0e14342c6511d82b6446e08d90f9803202ca001c003000243e288cc249060d445e1b183c70ae60e4a88ac243055544460ad91110161444e02380f8a223006408d510f8ffa1f6a886c0db023d442e1b081770092008a884c43709a1441e6408c7f09a144163ae87dc8f5f1f443d7510382b6046400c80b08f8f1f1c3aec7ff0eb944060ad80b6a1ff0f1c87ec57321e943ee06d90e3808a09ec07c476582b6438a397c72f0ec902460a28090a1f314dc2c690c306dd1f263f387c8a1ef023c059438f86c60e3a87ac363072143ce2bc90f18b02087a86fc36321bd43be3858701155543b68608c66a1d7006409150e986860d5a873c41721cb1ccc3aa50e38166006408c50e18b6e17ea86fc581072143760bc81a8a1b70c741ab50d981b6046286bc1cf04454356271845aa1a70d8c1ca50d186c616041ca50cf82f216040d447f589be10b420047e58fea1f92866c4e121970c943e2c6df0de51efe3ff87aa8e671ccc3df477390061dca398c7310f891d8e3d787d10ec5432618f90a8a18f1e143fd8746a18b0b6c2d886daa1871eac3ff87dca18305040a280b2a17f16dc2f448058f0a1fec40250bd87d2134285dc1cf043d42e62b885b2a16f073c2f2818d03f942d624e8ba0a167147c29285faa163144c28a85faa15f15dc34b50ad867e28623f4c7330fd142ae0bd817d060d42a60e78200a14f1d9c3fe87a8a14b08dc1188a8aa1470bb410f50a18dbe0c9c2f386f4a13f0cb4847509d8e661cec06a47458f421cf640187448e6b1cd439e509b8646073c0c4909907ee07f284cc189064607ea3c1c8030f05424e1f584d084df09bc849509780e60e4284ac5c103dd424e0e78323060d424609d84db0291423e11d82968fab154c1bd46038eb618063fe87668173180428e8602816f02dc00880b88e4f1c9c3ea85108efb1fac3be4779901a1de2846c0db0045422e21b845c9003200c400474f901a1d3a844c8110eaf1f4c3ab480b901a202a843c32303f9421639a874aa10704ec04d814b01aa42063a288030e7141fe2de830109a1) (q (ReplayFast.packedGroup 6 0x1bd636f86f48ecf15f4904439580ea433a1b7c4e721410db602d80611d6d080e17d82f5055502360468fb7232601847cc805b1d82376c101806506da1d9408b81a1016d0db66ed808d1f6e464c02d8ec1223a080a0eac43708fd02368c08ddb040601941b781b11f5a48f409a8f09007207548938fc30abe16041b1839508f211cc23280db02f2008c1e28fb10a6e0e5c2c687dd0fb61ffc3fe87ab0fda1fc41b6868705120ae404687651cd63e8405f8ec088ab181c2fd408d8406333c66891b1011a10fc268865908aa3f021b6c20306de16041b18ddb00ca0e5423c8473224e3f0c0d88fad247a04d478480db02f200e401181d5078a3ec429b8359072e333c668863b1f821d9c268808d1cd600bc1b6476788aa44d21c8c24f22f90dbe0ea8ddb07220f147d883971f32158c0ba820300ca488489c8f090fba1f6c3ff87fd0f561d9c3b78fad06de00040cd82051f4208249248ec08edf07546ed83c51f6214dc1cb856302ea080c8938fc3051a487c0cc8059040a440476043919f320d8c6ed820300ca0e4429185791f7e1f8c7d681d50ac60d8c6ed820300ca1dbc76092291f620ecc89c92210fba3c243ff803901b61eac92380228fc7376c101806523f11e7603291b28edf376c10181d50ac605d403280590426066c3b7879d0fc644e48e8520b876648828c0c20303aa1b2435886bd1f5a3f0c7e0847d0afa3d3e151917e86df080c06d8ddb0072075429b835906dd06762b18175243a0672158c0db2349080e158923e83ff07fc17682028563376c0d88f4f1bb607547cc81750ac601748c98069247e04a47848fa1241646043b7879d0fc61fe490c82b1248548660ea91930ac6376c1cb83c51f6214dc90d520b83aa376c02e919300d23e842b1817505223f0c2be920b1d8208240cd876f0f3a1f8c87a8ddb03aa0f1490c91391f61482e8c98ddb007201a40ea856302ea3e840408397078a3ec429b920b0b161f743ed87ff0ffa1eac3b3819b040a492605a92479bb600e40ea853706b200640448e6b005e0dbe1b79195087e46947e052458afa43d2921d0f503aa15f42bc8fc31f7e1ac430986870a1a1622158c3630562376a920c069010148fe7a7812f1f590ac6232846b05623f0a91ec5811bb648ee03490f4a31b00cc8c6523781e60064050523180d248be2bc90f4a45b157c90e9188a32748648c951a982ba0462887c5612462443c8bd519383aa3edc1d385611f4248bc91681d51f4246a47a78fb7074e05d42b0835b232548be3fe87db241d46a60ea8fb7074e48b4094812f0f66462c7848fad0a6a14dc7e18fc123a63ec23d9c1750ac20d6c8bd87db0ffa1d9c3d991a9033948b60ea8fb71bb63e64033922d072e0e748e8474b8e960b9c3e98798a45b3e6491b922d0362376a916cf091f6e3eb40978f4f01b648b43dc87d10fc23e8491781d4854f036c1535239849e03e291bcddb1f3206c409a8faca46b056c05852338f3a1dba918c17506b61d9c3d9819d23960e12917c561241d48b66ed806703aa0e9c2b0835b070a15a42328fc3054f0a9c08f522b8072450a8a9c175224a082c8a952299bb600f4913c0630101489600480b4a2ab05d4105861322a9464e3b387b3033a066c1c28289041211948c952238c7a1a7a910c0332272430c8c6521f8d66459490ed1510b194476032911ca437482c2c551fd87be43d28e9c6cd23a546361ac853723191d163a2835088a70d6c8fe444d88a6113288dc55f2235485e0ba82130335477e1ac836ea36b05d40ce427382ea158c13951ab864a0c1a6edcddb1f41447e0ba8791042646d288dc7e30ff2447a6edd11b1bb646ac23292171f6e07542c281c300ea04b47a7829f02663c2486c815b23bd486636181d4a42f07541df835b0ac201541c287b90fa204dc09681330fc23eb47a78f0901b648347e08279019239ac01f80f2a35707546ed85852236070c8d5812d1e9e01c414f910ca32f05d48cb52158ac646ea909c06f21a5484629b855d0c26162a907c6210b1d483629a86b722f5474e31e855323a5482e31081d4a40301d4868517185aa05c284bc6e717d13ef6299861b0b1507567de91710ae60d8c0ea8397212e48046ed51dd88ee47723ecc76f0a221e743ec50979f7a45c42b9836303aa0e5c09690971e9d48261b1807308fa0e4a902c4e308b948060348390a2e33ef49028ddb037a48146ed8fad22e24802903c34d02d548167db83a903a948069008fb6a4070e5c040520183aa0e5c1cd8fb1075246cc6ed51ff82b6046a8e8cfb1236700f40404793901a1e4c17351a38ae647420eac1d51f7a468c0de81d51bb646cc7d0806b23bf030c76051bb82ea46ea8d9d1b31bb546f631e8694a347446c7d6917180ca04bc7a7511b9f5a04dc6ed47918aca104c1c142c7851646fa0eacfbd23be376c8fd91df1bb63ef40de8fb71f5a47fc7a7835b036a3e647d0817500c215b488d80810b6216bc8d181d5070a1ee43e8876d237e066c1448209237a43620eac4651f32018406d811f051246fc3b7879d0f7645843b387fd0f2245c47d086c702b63b04054917d049e0b1c11b896712d6075457a51a39f5a04d4784511b8ada01840ba8009001600dc73580bf1d82056c05881192236081414491a30f7147fe02f835b036a3e642b6828b237e1dbc3ce87bb23fb11a41c251fb86c6) (ReplayFast.packedGroup 6 0x163c2d883cb0b5e06f40af836d0d8e3e521b6c36d0d8e3aea1b6c08d06da20343638faa86db1b1c7cd415f811a057c9078eb682bf02346678ebb1d7e0db40af812f1d45057e2b68eb9011a3ee414491b5227e1db43dc83850c4a109409a848d17c63a645e9815f1d8f138c2834ccf818e3e7c7cd840f232644fc7a48289023e036c09a8f028b1f02342c78cce9d8b0b3c0b54ebd89ba116a667cec3018e3e8a406c0592141163e0468591038246f436183970b1e203475b8eb91d7e01742b186230a121f6c8a4918d0f65203602b8ccf1f263e5c311840f23e5163e1cb83c50b1e3adc75c8ebd00ba158c406853722723b14916819d0fbe15e476482890f9245fc9048ec68b1f483c02b85630b1e3e7429b9139245a06743ef8fa905121f242be917f1f4e48262208501021212928dec08d0b221b0c8de511fa2aa188c88f51bd83820e5c8de92091d6e3ae475f85630c460db4284880d0fb618048a487f1033608141448ec50ad246747645209999e3e4c7cb8623081e016c8f9c56123e5333e2c78ccf1f3d46f603e807f072e0f148de8ea31d6e3af42b1853724163a6406d910d05120b2c0ce80f9087e000a8ded20f0b1e46f47ce458fa2aa188c300858ea37b158c02c85372272482c0ce87db051218048aa8f49221a3c128c9c40f237946361cb85371d7a0f142298ebe9f73047c06d8f4d826a3a62667cccf1e8f45243ed918c8b2302347dc85911e8e3d3475180671f623afc02f81b503623b0c75d8eb90ac2188c8fc87db2292114a7a6cf47036a02347dc85911e8e3d340d880c7231f04bc7cd4fbf8a6a1afc2c64f51805e44f27a6c0671f623d3402d840f03623d427a3c5911f723efc7a391931d7e3adc2b68ea300ba06f475d918f058d3d1e7df85911f723d1c04651118a7e477a7a3c1bd2412103c7a39111241f031c7c9511180b644448de8f9aa413464c8c54b47a41228bc0828b46a41304240838a189f7f3efc7dc8ea31d6e16447618eb9011a46e475f856300ba07040668e43006e0204009846902520e1474c914901e61f6c13c9208a3c346d48f08384a4131f4c76351d782120e128c7c76d0f72114a7dfd1b90b223ee4046918f081e3efc8c3518fa31e015c0e080c71f463e7c7c985610ffa44fc66787cf1f4a0a248a48fa90fb615dc8bf8fa70a6a187c2c5518f9e9a103c8eb518d8c3e14227dbc46b1f5116460468591237206f47db4591811a3ee42c8918d025e463a2c8c59123a300f49204f4780b647447a351f98d9214227a8cf4b1ea23d242b086c90c4647ce1c191990a11475e7a380591e9a47468888f48a37b0a2c89f4fc1897e141a7d9c5710d9646f27d6d1a7070916467e080691f5a3eca2c7c7db0a131644284858ea37f115c3ea51b980d20e3a784c6b31e11464e0348faca31f0e847d5518d87423d32048c3e50121460617d82b2a2f346d4396876c9f7301948a191791f723eb401c808d036a06f48c0918d081e3c0c09a8ebaa31b3afc8c5c0c71f3d46067dc81b522860194005811f051245e47d68037011a460489f91871d6d46068c08ebea2f301947dc8fad228600dc01e808d230e3afc1cc8ebc9f73450c01e802500ca02347dc917923163b0c75f8ebd0ac244f43df87dd1f8a188c75c518b811a450c01b9187818e03047325181818239a28bcc065071d45868618fc4a23f45447e24fb9871e447c7dc83af1f5d3ece1dc83ad1f653efe7dc8ebf1f2e3e7c7df856322aa18043ed858b1f8a14cc7d783fb1f75455602c9214a2a7158c0cd4fc58a6e162a30bc6230c2e3f1289fc7ab226f47843f8512f8dba18f436d511f87460e647d951118ada08247e1cfc30f55440e29a86bf0b21433e2b086230b1e1f6c8a483830702016c2338ec89e070db47828e991e064286667856d213f08247e15095a1661a52841d0b1227d41fe2b790e09f871eec919819a9f830eb41d08fae9f7f3e7c3118fb89f6f0ee41d08fb89f6316041c94fad8ae60e4a7d0c06123713e662bb92229e13158c8c34ec1862e420a735c03f246d33462b19154901b158c8a948038ac6483a3fec565223d1fee25191f28fef01ac88147eb80d644423b2c06b0ec91f9e371907e8faf0c6484a42a780e20a9a3e9c3a724191f461b0918e8f9f01848c542c780c20b1a228c17308a11f3636f9136829304ec0a44151827a05420abc13d02ad06060b98180830b05cc0c2414b8276052a0a6c13b0299051e09d814686d70d641b5437186b20dc23e5c2b7213d056609e815882ab04f40aa4153827a054a0cfc175033d065e0ba8196870b0d6c1c2419b82ea066a0ccc17503310e1e1ad83868f4f0ecc8c647598f4e1d623a6c7a70e991d063e987408e5b1f4439647b98fa21ee239dc7eb0e751e163fd87848f2b200c3ca472590061c923cbc80d0f2d021e40680868f1320343c447998fce1fda002c7fd000914463eb851089671f3c25947978f9612ca3cac7cd09650b9e3cc82e68e6f1e5c17347258f2a0b9a043c737010d001639280048e5b1cb40024ccf8ada018420783828fff15e41c6479180b61e423f8c061237d1fb61d491d6850f0d8c14347e382ee45e2324c6e10c91060e29e81828f5701848b046f38dbe1bca3b7c4f5225d06460bb81908b7b1b8c2de46f18dbe1bc2377c6df0ddd1bb636f86ec87270d8c1c9424d82fa09320b3c14102cd))) (q (q (ReplayFast.packedGroup 6 0x469e037922ea333056c0915111888e44428cbc4650512478289dc5630d9244e23d5d14b234e1eaa081c557020504863168120a23f18847e2510f8c42142286ec47921a5424e29c8ebaa02f181c8fc42b18a72157430982b11d75040e024837a80a30d6c0b98051004e1f743ed875d229211441c28103012a1ca2041c03f236245f421f824f0106477a7c8c3f521253bde10991529d93036c13a80f29d2b14dc8a54e3f8aba18442068ec880af015c71f90171dee032474a8089025a3e44867c06b23c9427e02391bea0f7159c8cb4ef7a0f63bda83ec46521a541ee02b8e3f0186405a834c25d20d141de03990fca0df150c8a54fe78ae63f9a834c541030916f61f185bca0b301ac91a503982b601ac8b44fe7878e0a1a7e3c4ff02e13d1e91280809e8b0e644064ec9a35a0e0a75dc02d03c24512721c03304b606122c8c05d051646d225cc6210b11102625a848285631d743ee858a821700d42a1869d04b6020e3d8872f0309015e80b808320d2390c7e38057004a00f401c803720b23d1474a839b0886078490c405780ae01949018057010641a472182b120ee3f1c032810b0a861022085c2b120ee3f1c08584b90b22416406d80351e8a1a743d8872f030a096c8ed410b856241dc7e3824f02151a7622191de8217019480b8081036a0f4c1e88fe720de4164030856d101a00d477b818502161d6a2c8c0650b221da43da81b51fce01842b687f123960e122c8c0650f7e1644204c40920b1164601a91df087e110c07c8f4489730194204c3d101010ac67e38065202e16142b083a70a72102415890390d9216340e087dd0fb605e43df875d229244ec7a280db010212e482c8361079e008c8378591049e097407c845720f916460c0818503c2000474a83830112103c77b4409a02e009401e8039006e41647a28e95088607842c842b18a720e9c2b08065202e02040d88fe700c21a7435e907d056241641e7906f0c462034204858a85633aec21f844305623d1275dc0350a7216448ef87a90f7e18043ee819b0456162a34ec061074e1584032869d221e416406d90ce9c87020c8348057037641dc72181b72071390e72181ad1fcd390e01d86c9074e01940308e431e8a036c040910f0d3a14dc82c4e438076158436483a700ca482c82c80810d3b01842b08065202e0f3c8378623101a1424204cef70fb6042e8a4810b08ca0e12041c05700ca405c0418025007a00ec01c803720b23f1c7a28e950886078420481e10b2243f483b459187664862204c3972431020e02b80831dee0d8c032901708123f9c8a18397078a0f2c1e4905920ee41bc29b85630c46162c72187dd1d2a1efc04490dd0f4e3f1c7a28177211910260328081036240e40bc836300ca405c1cb83c507960f2482c907720de1b2431185090fba1efc3d38f511e8a1a7474a408380ae405c0519143072e0f141e583c920b241dc83785370812188c7f381b120721b2428487dd0f7e1d743d38f4501b606b4764405781063a5401b805720d201a42c89077079602022c8c05720d201a42c880831d2a00dc75d8fe7010210261cb84089d7747ec7c840579f22164477b805701063a542348ebb1fce06d483b81b1035a15841d390391f8e0e1436485391e8d3aee02b90170ada427c234838523920e6c83783f320b116460418e951f22447c7e39215072e3aec7f381b1036a40e483b86c90a721644834805f08d215841c28f47a33245ea2c8c179072e0224031803706c60f147a3905921ba157483d8ea30436164275dc397223e3f1c75d9069078a0f2c82c90771e8e158c86e4ebb80ba022403184690ada0e143dd92331d7548560418e9500c647b28e4c46907420e1288fc1b7223d020e7c892151dee020c8e4521d807602028e4c0632391486e01d81fea433150c8a2876323bd020e90a8ef7072e018c7c8901723f63f9c0979039036e06f47e39077005a078429c856308a21d6c3ae80830fba41a42c583c90c4641ba90ac0bf202d47ee0d8911ea3b706f481c51c9810200e40948f44a37b0bd4100516180d247ea204c3c50792102288fc12f2071437601a85390b1643463ee87bf2295433e9058f449e8f0f248378623202d102683790591dee102480b4ec99f8e12e601a91df030a10fc91c44098ac6447a201c40309721022085c6011d7e1fc400c91c8810715b4030817506b618048a48ebf0fe20e14041810b00093b0e2b68061041610347e14ebf8ada01843008ebba3b6066a751c21b1d3315ec86e4e43a2c23d422c8c0230162091c1a482ac854f1f743df913c82bf057c0338f47054e434475f42a79e8e057c2c88397011a06d40d88ec31d763ae42b0862323f21f6c3ef91490f92114c1538ea288a7017c22942a79d761b240668e43072e0a9c76490cf08ce1094252843f026a3a627a6c65d0a5d3a668d88e98854f3aec1538f4c9e8f057c0da8f46a3170d041ab47378eea1cda7a3d18b00b60234207815f0b220e5c0638fa3237a15847a38382a3e7188c3088fa4a31702348f9918aa41f430c284520988d61a1a8f9c15f00ce43428dec6c903623e6a8c9d0c30b0d42562bb9094a31b19b422c50a188b203e27dcc4fb0a0d3eae26f8506833f04140cf4f9589fe05b2781ca39020a2d4275bd0b30d3d333e27086ec8b1f15e4869427380ba09ca1b6c27908b1057e2c8839700fa) (ReplayFast.packedGroup 6 0x1f7460087bf0cd10db626584c508fe0d8c68d86b10ac611940a1814502824a8c0118177199214e40ce911b00b248cc63391b7033100b60a18145194e478c1b68361005a008c0bc8cd686db451c04bc143097a132c07a836d01e500b6653805d004a34242b187af23c64a8c61b830102860bbc0a283612216008c0fd8cc9005a14e49168d1b012e04b40948c01191e0f148e98d011a2e1af43d9409780ba05d40a088151052221c42d8097020204148bc52a387660ee4950ccfd07e2341294fc3bf0766300401e8cfca45b1ac491651e3994e390c01c91478252323a721ce43194d3e862af86b10b19390e0968c008cd300f401c8cfd0f4e323a295c5370a7233f40248cc8804b133c0a184bd028a0094334802306c2100461b814502860094334802306c233f401783631a0214ac446830105de0e6c72181fb1992150c8a587a90c0245248a38c010fda04dc68d8cf90d9e06cc7d08cd6a28f0f4c416809b1115390e0dc81bb19f204dc6004669986e05dc664802d004a22343d786691c8634148a383d101963002721c39702ee33241e683c719fa34042a18e430f52452a334c17919ae05dc66482ef060207ec294854502860bdc25e82fd23c618bc2f485b30de21b4436586670cd233e41558d1b01f60a34647825b1161478e0bb82ef060207ec2948545097a478c2f485b3228e0dec944c6670de1478e68284c5097a16b4283850112b61bf42ed89609c8705e466b80610ada050c0a086012292114c1c28ca708ca048c14487f0911b050c0a291e2804b4a7c67e8025111a300401d80391992323c2a1844306e21ec439781bd1c8633e2446cc37251204cc4468c8ea51330dc0658d04911b050c26284cb028202f46338137025a3f9c67c8ca723fe4364151847e8f5f1ebc446928919fa4a7e01e8c01008e4a760998c8ea53704c467c5299808a4a560998c9c911b1ebc26784bd111a1ebc941929521824a5e05f8beca52b133c25e888d17d54a4e06480cf18894a0e06490c1018630a2670cc7325063382948caab0e062a02947c34f15014a2e0a281412507086c05d527d80a641ea61ac1371875223601e84068f5f49f43d7487da51e4a0c62647af911a1ebc17783010402133c0a182f7097a05142038361004605e410f9287251621f49478c3518994a3e0f081e519a54a2e945820d041233ba945c4cf098a12f42658c630416441a943c145028202ea446c7af05de0c0410084cf02860bdc25e81450282343461b8d111992079c2038361004605e410f8cd710fa084c05d8c668f5f0bbc1808201099e050c25e814502821ebc6868c3724fa33240f3840706c2008c0bc85231096335c94581831a021d6c2b680610c02066c10280bb111a02ac633527d899e050c25e81452216101a61acc35185230c410481e310f91ebe3d7927d03ca05140a181e31862442c943527da4fa4a1e25e84cf080d49f61778301040205140a1836100461ebc94384cf05ee12f42029293251e30d4860927d252230a2949c1450286442c66290c1028a050c1b0802322160bdc93e8c612523082443e528f828a050c1b080230282212c44685290a460bdc29e81830ebe1d743f287dd251e430493e85ff10fa181c21880ab0b96171c4488c790a1e1c4c2c4528f8a52148c18082f70c5a4a362ff9285a18208723d7d287099e050c25e8145189a33ac3d7802302ee148c2948cd3251234f49458d51080a4a143b4875d212635ac31685faa51743d41e1c3c50786070a944c4cf097a0da42035285828a05042b6806125111ebe9438ceb189a05140a0836106c634f46a8802f0ada01843d78cd303c2150c8a2928b0eb51ebe3d78d6b03764a12945c601251346ec94447af99d60d8c6a883611a7a00bc1ce853725161ebc8a5528b80c215b40a281410eda4554944c19b236e31f2943c4cf028612f40a2817900460d8420352858192306243ec143028a21f443d8022a507078c6185281820e054a3e6c4e5064a1f3293fc5cf0bb214ba3d1c78d0f4516e637185b909a149f60bd8179043949ee26a9236a4f3044408a8022a4ef09ec933527586c20d941ff52738bae1734297527187be0f5c2b990d2a4df176c203526d89aa49aa0f9c4c70982120a0f6c1f305be07b2935c3170136052a934d0491c5a0e7c82d426d83c609b2933c555032108962d686da8443089417a8220a4cb176c1ff526383420aba930c5f50431497e27087c4a4bb194c134525b86421f12844c4b70905056627b833f0d0a05627d8c7671f620aaa0acc10d0df642240ac525984321d5c3bf422b839a08ac0f7525785ca076413352558b5a0722396c6690de114463968510a4830c9c920525386fa11fa926c667249949462608404a49f131c202524d864e1384378524b83260a52924c78d0ea549062709240a48f062413f5243886e1202920c5dd0f894396872841a9d6f15dc75b523f8aee1a5291ec57d071948e6340868517b948de0728148a46b47140a44805900a09a2914c2f503f942d685a8baf09362f4a912c3430445488e0848296a44308ec3c9425784ae07c290fc57d247542d625190b4a42b068410e51fb80e60e3a8f0c73b0ea93aee2a18ebaa35b01b48d6508d80d642328edc56d033546ae33c8675048646aa8e5c46521d546fe35085089d4701b475150eb82b601ac87551ad843602d23d5c4270f55)) (q (ReplayFast.packedGroup 6 0x4bc6b581bd1a5131061f98c4c959b35441d48c18833f067c60c8c49159a31f40358c3c959b067c60c8acd1a7a0a846af83f32399067e0a08c49009a1314265819e959b31245668067183234340368c40959b31245668d0d183204b465b806b18812b366758d0d18f2312418084c505ee132c031806900ca31f410e8d51196e120410484691599067e031806700d2019463e8ceb1aa232dc240856d08d2114c51787bb014a48cc0cf5147826e34a263ccc7918320e7c6a88c491c8701bc7214c79989201a41cd8d50989331e425e84cf1892101a63ccc791832451c04051cd817a31328a3c03d183231e66248c78a217180c8a250f1806a3aee83787b10e5e4512624cd0d189247b460c4e4398fa030c6864c79989a430405e8c7c98934304620c0c318f930a60a1814502f201d401142a1854230a4626842106020bbc0fe84cf097a0514050804307fd0a8621084cf028612f40a28c49188232dc1508d0c9883310463e80c71a19310603183a3825a3062150cc411aa20e8c1508ceb00d6203463e4c4180d201bc60c80c518f90e8e6208c7900d235441d181bb1ad531e66148c4d008205dc0a181452216008c1b18d3d07323542150cc7900ce01c460c8cb703560a8263cc145084212f426781431893442c1ff4c299852032c60c4c4187763062614c0c1185231f261ec12d196d30c627b815690fb21f40f38cc8985f14cc2c54c2980c643025f5cd051ac641ec67247af9a0a103468044118822103c6aa4729828205aa158c14102d90a860958d2882030fc4100409988262b5a042c0850132040405f80c317d5040604c802502022fac614806b025a30ba080c099010a009402682ef05ee050406680c918222fb4037806d00d630345fd8bf50ada05ac1ab846905421eec919810085432fec2b6830105ee05041c28397074e0e6c05b8c151812087c2a4862d0ade0b6c2d941018282066c10280b681330214012806500d2018c0808099188202fc6394101985e02fc62e4099828205ac17b82ef08d20d5c012814102d6019c0038101013204a46454099804a001c0a0816b098a0404042806300ca132c034848105ee0c04033821d013204a462d410182860b5407940998286050405f8209140a04a40828c2b15760b240794085804a013418084c505ee132c0a08c370542319c05e8c0100ca019c0348ca719ae0874680848102ea15b42348085140a02a451c408586b6021405380a5070e267c3da810101321ca2150c06300d6390a016c12d194d009687880250f5e0fc426781410fea05b2012c02d243a30c43d790f107e2009405f8c3d05620a8401a8543228e3aea61ecc31004a02fc3d790f107e2430463783b3073631e487f8c7298631ebc01690f107e2009461e8c31189230f401a854322961ec43979145046a020461e84cb028200e461590d502da110c2188ba098930ecc1cd8c4921fe31028dbd1cd076646da8e6cd33074e34e28dbc39b1a9945e61a788e4a28f1d8c8a5511b878a469a887c5b7239943c626284bd0282141c0b64bf986020bdc5fc4c4585de12f42d98c45037d345e860910698a30ed41dd8d3698770bbc17b8357097a1314283814102dd00b661d8beb004a00b40668c109877009401692928f671974378419d8266322a016c02d004a30ec3d980250f5e0c0417782f70c5e06740fd8c51183a06bc5fd821f041606e468b4bf9843e4a1a0cec025028a05040ce8bf8a1c70bbc17b8356a1270b5407b4bf9804a1ecc3d78beb183a0c0417b8bf9035e087c0dc862f035e2fec1058d17980a0bbc17b83570c2a0d3c5634bf9983a18bc68b862f17f207840d98c0505de0bdc1ab8615251d345e5fc81e1183a0c0417b8bfb043e082c30a8a5e988b1b4437847b3804a1ebc2db862b188a1ecc6288beb017e4a2c5f64c558052009c6184c51a50600920cec0b3033931160168025187731240648c1490b7011493b48158aee17ea3d9c56f06020bdc94640bb876a0ea4699402d8f5e00b405d87b307e20e5c91783bf181a0e7460447b3805a0efc1dc8c10817700b41df802d072e00945f580bf17da02ec1d38c0c81770c0417b8145028202ec87882868cd315e42fd42b1a1823182150d0c118dd067606180c9185100b60128143028a00b41508beb1812442c5fc909305621d7460e87dd0d8605140a1910b17f214e4284917b0c4630340ce8c108543009436182a1019230f2150c0250286051488580c9186214e401482a10fba1d740c2824f025a04cc6178c2b06db011c8be42a1828a050c8858c310a721424892917b0c4631446208c45033b0f04917402d804a1b0c016402f80aa0e12016c02f005a0a843df819c854300ac29b81450f4e477c8ca843f054230ec05e812d18d6479465542a1819230ac8f48c5481f7050c02280f4805f00b45f58c05005e15742af8563183a30945fd82a11d464a5a017c02f0a6e050c2c6920b0fba2fc43df875d23be465475d843f18422fe413c804501f500b629b8143005a163490587dd0f7e1d7409b8beb17e200bc75d91df232a2fe421f90e3184100b6016819d8fba443a016c5630ac2050c0a287bf0eba1e9c09b8beb181a2fec5f88ebb02f22fe402283630045009601282ef05ee05041ab816a804b009468487af02860504016811b02320a2414f82a319ae346c1b6929f0a561ac40ce8fa100a6) (ReplayFast.packedGroup 6 0xe52267c4cf098a12f42658cef1a82358c6aa8f45220d0e561538383009e1d6c300907b17d6031c63143839a6e031c63742a7811a031c630404f806a150c8a24043828a177c050402d810a00b402883fb18523142016c097008600b402780cf1a91067e18082f72281013e042804f054e0e54016404f805a01bc1ca4043809e067c013804318aa06e461a404380a2067c014802b00860fec666404380a2010c150c1450e5d067e028808507ee067c042802d05420e540a0806d22d10a8618082f70282087c05b8394833f02140168051009e15142db8629033e17a41fb81f9054201441fb856f0c5216dc2ff82050706086c1cac0cf0f610e0e02883f700aa033c672869d23b6429c83742a180ee033c6ed419f80a202140218145033b179c0504083802e458a016c04f00a200b46808083012e34140ce83831a220a840128395033d0a8602882a1008600b4680808307f633f4228c051028a02840eb81f91992150c75d438380a20a8404b8d05008600b4680808300aa05142b287af01960e0c61b87b507f602843df8cfd03f241bc66443958ae2005400b8d050a8a0bbc26282f7097a16dc31485b301fa141c367850106ae44a2150c0270c5630da0cfcd1b018a319c036806b19ae1f3c653419d812e3414016807707ae06740658c36833b0fec028409780a20fdc0424083873e0e94950402d810601cc016408386c6010c0288143028a0094011862b07f633f41da802d19fa05dc6648543004a025c67c810b0106323a04bc0972539010e00380250086067467e83b5000e009401f819d191e013c0cf81b32535067e0ce82a11a02001c012804f00ee01440cf8d05018a0a9c63342a1800e009401f819d191e01440278055026233e40d9845119ae34445fc87fd18cd0676027819d08da06cc1508131000e009401f852a8543030c635419d833a01440278451000e2fe40618c62833b001c0278051032606741508bf9000e009401f8c18854318bc83f419d800e0094021819d0176064c0208051009e151403b839507ae16dc314856f188a0a82228c62920fd0f662b68fc2872b064c0038bf9018631cc63b8ec318fd06760038025009e01dc028819d0326067c01f8133019e3262150c09f0bd10676099804f000e00940ce803f026e06cc649419d800e009401f819c833f15cc0038025008215140a184c50996050431783c7222e16cc0df86cf05a60464241404f809e0efc0cf404f809e067e0428d0900a2033c1fb8d5c809f02140cf83d9033e013c0428051054201bc1fb87b11a090a861ca819f009e114461e82a121821ec2150c05106020bdc1504c3d80a20c0417b8d0505434a141504451872a14dc0cf808508a23414614c3f700a1114686080c318c611440298cd0872b013c1b180851852010461e807500ee0c0417b81412182088c1ca8ec5039130f61b18c29007e01d49458c19826614aa3d8c0c318ed14ae64780c318b5114626784c5097a132c68b42a7828245a20cfc19f000e033c06290ec833f067c0428051028a033c05084510ec614aa0cfc08500a2033c315404f810a067c153804f0056033c1ecc69d00a1013e03b8051028a013c06783f7014230640eb81f90f620f646ed4c199d2a1a72397c1f90141013e0288007007e013c3df8e95019e1a72027c04f028605043da80c30e5e15841c284652182046c62d812518b91cbe8608c72809f05140a0805500a6013c67042a7854e3402295c3f707f6341489e8cfc88a301440eb81f908a23322153c05500a218ac0288145054e0fdc05083fb1a0a075c0fc8cfd227a33243d883d98e5e1142153c04319fa14ac2b0805107ee452c68287a9054e45247e284270705067e042807700a230646808d1100aa30f4688814507ee02841fd87af1a0a0f642ef819e987b01442958e3f07ee341260cc051019e30641fb8d629833014434e802b24222b363ee87bf1d291a761fb83fb1a6d18ae01583fb19f911b600390c0882318048a491d70fe10e461028604854316dc2bc862b0bfd067e3088b9a8133131418082f7044e132c2408c5d194632c465d8cc108ce084c04c40fb898a03fc265848905ee0c0410e8d0518ce340466b8d111a361044109846d15ad01460cf82a11abe0e4460c83c91aa20f4c6b5856100a234f407d8cd30a860e5c0a181410d3a1ea43df91490fba114c7d0917b196e35ec36480651a520a8c08c469d833e0e4460c80511a7a03ec6698543006a0e5c0a191df0d3a10fc64e83a3807203d21c8cc3d072231f403590c0872302f462680511a7a03ec6698543006a067c1cb8083252903ee07d803b2532306207dc19f0542357c07d8d6b07a630640dc914681f7014425e84cb0746116407d82a11abe067c1c88c19074635dc35e80511a7a0f246a88561241632721d1c391183206dc69483a3026a32721d1c14304f603ca1c8c177028605141c88d5106c6390c0114391833e01dc2c2805106fa0f6a028c2a11abe31041508d5f033e0f3c60c929500a2334c02482a11abe067c1e78c19028604dc07982751a5101461d18c9d008e0a846af819f079e306401383a3193a0f346b58539078235442b08397159a35dc3e987dd00a21d7465b839103092b361d18c9d0286115c07a43a38542357c0cf83cf026630620cfc19f18920e8c65b806500e62b321d1c19f18920e8c0348d51074e)))) (q (q (q (ReplayFast.packedGroup 6 0x43a263bc33916c12e4e192872c832b31dc0ca8b929a1b138c8844b91972234326a0cd411c7e02f40628e76979712745e54d0d9a1a2e4a86dd17121b54a1637e8b62a50710f426842158e9e1de40a8821501fe064c15452818b6202026a8c3491aa149de553822915e53a6674c8af2a4df192c36e526180e6047a5c8c7031721454e0e69152a4bf2a8c92cc705154934a619e80a51a5217ca5e0d1cd1781495e3ee8588a49316b436e473f8ea61cfc09c524790221bea76aced503ce3ae291bc631245b17ac37d92298cfa1b6a90cc74f242b0cfc63c4ceb99d607ba8ffd1cd13a947a615e835097cb2f9c3828be4a3c72a9c0e691e2a3cb13f40b351e3866a1e4a8edc5ab0db9475e55386fd1549436e86d8170a39b0cf40549260a3931c144f651bb89c60ffa8dbc42b01b145fe88b89f0a2e71bf44f7516389fa045c0b351578afa1a5a86dc16d068a436a8a9c5f11975451e4f691418e0a27ba894c57f0d2d445e37f89eca2231bfc551510d8b5a18da721c74d1c8535ee6bd8af281a3026c06850f1954e026c4f850ed82761d2a86ec7490eea07b2869d08101b142b626c90aca183136418790ad81ce0522853c32321470b546af509da4520d5a848c5210a4e17ea837c34506ad40ee27e811502cd3f0e3828af09e8b17743184ef786364242769c5930db53b161ce8e209d770b541ab4e998dfa2bc2722cf670dce3d8a721c8090dd138fe6cd8e4501963b4a6a0cd9b1b1203046fb403783120c8c01c80371a81376e00480b081a3140484080d09af71bfc5774d778dfe2d7a6b5cda90dce36925c8c6fd1721358e032811e9abf0d5c1a2816c9abb17c41c341a98392070403381a89aab07240e080671d311eae2a180350f5535463488117055935260828296975b01dc03d81c30b5e2eb26a0d09905f609f269ec4f72261340605480d78846035a2e5c0e30b9531de63b8d009a6f457432c4245848a09fa694c5ef24b1346e1928ce48b97024c0a345c98e8a051a285c5cb0a1617225f1c7090e1a2f8a68bc5770d3d344633e85eb0df534363848be69a130624682c5df03fd170e2138c79014e170a680cbe70e3e2f9267ec4370b7133e621380d499cb176c3794c8f8b621b725c7c4b7098e101a4acc4b524a11dde179827c8c4f1b8c0e983068be713dc64745c3a13a1d52258c7350eed102e205837f096211ba288cce514e9102e211837f082d084617282110529090619d8156847f16143134219815e25620cacb8f0e222e42043c0a9066a073411483190276136c04d8ec118d61d0c3a487790f261cec3ba8215043208fc12080d103de07a42b381950be6102c2e18029010e1442677c06d016933ae3ba874899cb31ac4d94ce19fe21b9c7f94cdd8ef21d0a66bc4f52261180e271860299a716dc0fe4ccd807e03d2660c0930a012566056802292ab25544ac852e99771dbc19d9258996f028c0684cb1834602bc1104ca7a4920a62651c5af0c6d32762d5863499330d841b183d4991f02940ab4c7f821a054263ec3df07aa01a4869426f839e0c8c016826f03f5180e1b983fe8303180c0c04c79814e13d40ab4c778e2a1c645f14c7383a616f2637c10d09e20552635c4db24d5319e1b9845e8d171a2c347852e98c7108403b80d898c317dc3184c5d8b561b6a62ac189039131460e781fc8bef17dc2fc852e8f5710ac3d54bf589ce2fd22ffc3430bfd0a6e1ce829a985f158c6174c4d8622495a03ec53500f931262789280988b139c9374c41862648da61ec323248d30ee02f91c8986b01ac8ff4c2980a63bda610c035243104fe02c91ba810f04fc04345018636140260ec06123b530661da91c2806700cc8884c118af243725fdc6b120750e562a8839497f30c8492f47e380921f8a5fac6df07e20f9c8ab87c497d7135c073831b02912e9e0d09172911b1a2c347927e901b137c21885068ffb0c3411883508f9f136493547b18cda11723d7c15723c2035a397c4f1020e055234ec2351d8117fe85183568bcf0ce4856452b868e4852280c4db029511462f386f287f317ac3194395808207e40c8438387da0fe4268429b8ac200ac29b829b22f6127424a8fad23bd0a6e01587dd0fb61efc8a491df091a00ba14cc29b05c20a620a9c4f521ce054a153c05322a50a8601a854323bd03ee032910c8133041c0848a22812f16dc334407d8abe1a942c6404d90be029c48440438d7a1632016c02d0086025c6088c01009a031c5f6404d810a01441fb802d008643040378c0d00d62fd4234806d17f615b426284cb0902013460084bd18220e8476191c90f9e30743dd87b9184a48cc3f085770fe20b1c1448c0522fe141c61085010fa61ae45d38c150b622f62021c07d004a05048b4807d004a17fc02882a100860e5c1fd8451028a02840eb83f70706067c153407d80fa010e04285ff00a21314265814507ee028415083fb03ae010c446804d00d2019c03180650902057c29591b70ade15c41ca80fb013114ae0a280a103ae01441508451033e14aa021c0510bfe0fec34e80430101067e2a190f0808717fc0288145014217540eb82a100860fdc026806900ce018c8db819f072a114234ec05107ee06f461d462b8aee18122ffc007006e0092295cd331a6e33744068c6e87b301841ec4451999233f401a8450899f01843fe4395899e01440a280a103f2) (ReplayFast.packedGroup 6 0x5fc10b8af30d020ce414a87930326072c0ec821d175a32da10bd0db166e08ec8f141f1812a2f9c86d89f121e20b3c59b825724ee039416187ca82c72f9404ac9f121e202545b190db166e08ec16d831302762a9c15c80e5028e1f2c3a187470f0a0ce413281d90f2504c615c80e50f9503a63a58146812b27c487882db21b62cdc189813b154e095c5799277039a0cf407287cb028e021e3a187490f261dd44074005810e00148b9816318d61d1c3c2809b2446436c12b912b012a2bc4558864f0586039413687ca812b31ac3a487750e76026c18c90db04521f5c2d78095162201ec6808b1c812b07341148c6b0e921dd404d831921b603943e5880f067a0fba002c08702c60c6491190db04ae07c44d089a922fe08a40e6833d000a0254074825f0262096c8ff877b0e4a34546638bff03d700ec93340e98b5a0254937833d0b5a073411490db13520c648ff877b0efe1dcc3c188010e4a1cd43eb826b095a079c3744095839a08a486d89a9063209448ff877b0efe1dcc39a81eb0b7e44b44e489d500f6340203cc2ab0326085a002c33d0b5a073411490db135220e441d8837107a0c647f78cf704ce2bf407480eb047a095412c8f9b1fe61f8c9338fe90076010429b83711be239c43d48079012a0012133c7cb1e1e024c1338ce1111a1b52133c85b25864a3212bc34504cd07c6043816318d61d243ba873b01360c6491190db0a2216b43eb8ab101ca22fc0f882e305c22f4463587490eea026c18c92d104ba4a6a0f8c319013631ac3a4873b0eea16b43eb80e5068a0d5c1758d5115ce1d1c3c287430276095c0f8879303b249bc13541f198d61d243ba809b06320b9412881f10b7e18dc2178493159d095e0728c6b0e8e1e143a487750136095c4ef48bf98d61d243ba809b06321f2c86e880f85ca09440f447d7845207340f48c6303dd1446043816318d61d243ba87430ef2026c6bd8229039a1f5c5e04163a446475c1a2816314ba099e1ab82eb05da2e9c0ad852a82c7436c53589950626136c1a2833d222216b41ab82eb257235443a1874d1536202c404926f09de1ba42df9236810f488c0b1808704ce265488890db14d629d411d83130b5a4ae415c80e50e8e1e1413482650c9605fc0d486d484cf099c043c16321b6021c4078163244622fc18c8abd1366144411481cd01361d243ba87d703de07a45af85bf02fe16b46aa8630917f0c640b19223047622fc4d08229039a0ae419a8cf715fb1c943bd91fe917f08ec4078163244622fc15c8d7b13bf16b45e8480f82c6203c55e89b3039a0cf4964480f8476058c74c833d039a45cc1f7c31902761d2c6354163a446058c53a826721b629ac11d899506264ae415c80e50e861d1c3c4878504d20994325817f222216b436a81c1067219f49254267a1b629ac53a8aa5057631da0b1d22321b60fbc0b18afd068a0d5c17690db135231ac3a4873b0e86202c04d92ab067216b458e84f3245a436c11186350146108421780d300f62c420b1c3ef24462d4c4d991170b5a49bc914834506ae0bb44ea84f305e20ae419c823b107220f418c8141259a1e04134826701d605fc4ef81c109c6064c0d282950f1a203c37d85eb044618c431a816324fe0fa49514b5387de488c9578b53057235da5a9c2b918d62d4c27980e50b5a1d0c405809b259e390c2df92d10c620b8491652d18136390c63587470f0a0c6486e81e304d54b3e2d6926ea1bb31ac3a387850e921cec04d831921ba390c1358c638b7e05fc31b8c630391437612e90dca55f0fbc91192cf18d6421404d813b0632436c07287cb046a2d7c11d8339255e076417352cf98d61d1c3c287490eea026c86d85ad01ca2f443e5825784ae09b618c826d1c85095e17283190dce095a966c3390f12202c14a86fb032617ac2ff4bd198d61d1c3c2831901ca49bc13443efa1b62f441f792cb85720b0c5b052c9863204ec63587430f2608ec37e8b60a4470ad416d82cf07de31de86d899514ea29ac55283132572039411d864f25590fbe86d83ef17a31bf459a43ef87de45ca32bc0e504d10fbe63587470f0a1d0c3c4809b02760c640a090db0dfa2d8463b823b0f26039492e92af04d207640ef92c917a2192c271865709fa10dc26883ef1cf20e0c22c43ef9cd60fbc78c465797b2195c91152c9987239ac64852c78c961b52962c2490cbe1922961c88d0db54b062a581fea57f03940a342158676085295ec1d90f9739c47358f0e8f471e8c3e5525d81da497295dc5470cf54ae626d8c408f471e8c1a852b78cd61b7295ac31309b203b40a452b3807203ca637c33718dd4ac62898676a55f0c549578c6aa1bb026c63586e721b94abe07290ed8e8e1e1413248bf839a0c64635833521d9021e59b88bf118626a457e8ab114d6021c58e52ada18e09a2403c807210a3102955d0db0dfe2cca954c66b0a5d390e26d831b1c86140232dc4f702a9195e340868517b1143632d850d0cad4a9e2db857b0bf54a9600380f4a54710e426852a1803a003c050529f89ee0cfc0aa46f5864a19c427286f498630cfc61840f186f203c486a529da30a020294dc6e703e14a668c29142a52f44ac5f25295886e4a4e1b990d4a51f1c0c478528d9fe23e6c0f38e70a517018c8b452878aa217a28b8c6850df5442621b811389c60dcc22c410f8226043c0114e3f863a)) (q (ReplayFast.packedGroup 6 0x45760f19144a2a704b472d514d85ae43a232cc537073a45ea29fc4410a7e19628a3c5630b19450627b833d0ede17d43ab9246a25702ac8a9472d864a138439650c78a86431a23bc4772479445e2b6915e8a1b00d4220825d0a1a41a2888d01b076a3812878c6e71bc143b627c924285e70c741798356a1bb138c22c50c7a29a0dc2854c0132549427618f909ca0df136c18d92349fdf00d483487638ec60dc2286d15d0a193f0e26f91a10a0d1bbe19086ee9f6313748454f4d9dee47140aa4ee1988247143974ec18bb6097a74cc32119c93a462b9838c9ce30c4c0a44be38e1e2f8a14dc055053534161878d048bc70c9c2f14c7f866e31fa6edc31324f530460398c109b1f0c0401685bf05de08026c1c029011935ee0398fb08263050c0984d77862e052a6aac32b060d341618b8d04848302941204d499a82030c05f80c71b1d34a606780cd1b05345603983928023004400380a09a23160429742f385e60ba413f40dd81ba03d267bc17719ed341618d8a849a0313547604cf782f607f2670c5bf0059331e0f181e11d2132de2a4837a98ef1a044d84c6382ee318a637c009000e02c2631c179037d31262a98674979b12442508499179931166f881331e1d2ffe95a91c518dd2f9e32f92a884bf139412f4be58ca21dfa5e8c23b13dd27c619b89f09783155433b4bad8d8e1ae477040838ee6020c2974b6380c6376c0404b5f8aaa19ea5a9c55103212cde2348ed087ff1f8c0c8855107fd037e15280de856f0cb415b42578012095a332c009000e02ca041c083003a02c22f1c5e30cca1bba322c6c31f45037e06f864504992cd6272845884a7153433d414d8b6e1dea043c13b010e094c0a64151820a0542277c33909dd2c7605287ae8be70cf42f94afd89fa4642579c33909ee041439fc73f02a92bbe348811a95cf0c84407c341101d2b3e19087d68fb30c2c13444b1848e12c20bac1750fb20662402c80513bd2a6e3448a9a95631a2421d847e95371a3493f46438afa190a53ac03b228529ae0d3860480f31bec33e807894bb34f434089f18ea61e344f649ef839a0c4439249ed84760ae46a449df862a1ba24eac51f233512c61698ba683df12c40f749b3857209a24d4c59b0db51ece31f867a85cb062c17247a3864e1eca15bc2b70f451f2e10787928eff0c4c3bf92b48ee7006c00a80b0816b006400980b4852f0ae414b4335866a4882323d0c71881190618980e521da3102172c09f03f50b8618992b5218e4972125c647087a0932124c2490555085e94081be800b00140b841318dc2092c18340e98316070a002c16d000a0c7c0988343039e436c0a080e9134227bc37e89f10dbe0c1c10b91c881d3001409887cb01d1085e18f83430632177462886ef0f8a0634320821681d30c7c1a190db0ee60c7c07482e1012642a42ef89a885c30c4c95f40e9863e0d0c3a3878513520c642ef90a918a2024c0bf825125960c4c072826505ca0b8411d928501d126a694b89a1863e0fba45fc2b904c9216e1178d2889df13bc8b8421184221bea098c13102d911461938450826304c40b8483d82ee05e40e04837a51e2582407c2d106ad1f5e272928880f30b9411c8078826304c400287cb863e11423bfc0ed25591dee0c5809f03fd113e22780f68263001418f834521b604c43b9cb370dfa0d5c16d8b3484a30c7c0f84131800a0d1418f835705b604c48b989f08263001418f81f104a20d141ab82db056a4a5c098831302762f9c5b084db0476039462087430e8e1e4c3c281cb04ca08f60bf85df03f904c618982511d324a14072823b02621d0c3c0814704ca024c0bf8d0482631e24405823b01ca0c4c09d86810f26084437d84a718821d1c3c286b904d100160b8823d000a04c419083ef19ca497a39bc32103e11cd621384148caf0d841b292a1188917c600d800d01410a56273829483d707040f581c6847b05c40988005064208f41f78ce5228d08f6002832119ca08f212cc4e50de108f6098800506860c8404d831721b6139c378864b04b208d40f8835716662d7c15a8339047a03946268511a18e051a12cc32121b6144459983ef04b1144604d8317257e0c8427386f10c961bcc2df809b062e1d243a387750f0a07bc172834306ae0ad432b44ad86420fbe1a1831985b60d5a17dc3210de10a562f086650dd909b627386f30de217442f08f4c826304c40b641f1868207c2135c5730a5d099e2f8841a84bf199c3764257800e02d2098c13102e109561a4916284a7096c129873703d1021e188808682630014190813119ca2a8c12a82db24b104c6002832119ca04c210bc4e50cf104c6002813113da095416d91408263026c00290db042e095c55e8aef046a04c416d8fc2826304c4558425784a2026c86d825505b6095c59982598e0a2cd212bc1cd062e08f438280e9827603a45b04255864241ba128c33d06722af211ec13b16be03a6072823b01d1085e0028321068a07c6167835682c70cfc27b834303420b3c0b1875710220d5c17582ed0556344410f4163859e0cfc27b8c3102aa028c07f81630a55054619b87890e9e0a4c0a88193014608720ecc0a71891058e17d8ba6800b05b40028170812b0cb43fe4005800a43c44f8809517ce07c45b1816321b62cdc15d823b062604ec553834501ca051c3a187490e8e1e2439d878504ca) (ReplayFast.packedGroup 6 0x19f414691eb09060664659820b0b1e32f20c7c05d0b2246240cd907b1a5a34c4102862a806700040d68ca5036e04bc66d4001835a06dc0ba827308aa1f743df80010ab6158c0199016800306b40db817504e618043708001031e45540cd91b5040a0a2413d86110fd715f4354c47d0d3d18468a4860120f646d4144819b040a455426686e1098612ec26486110d3e15dc3fb91068c2311941c287f718e909ee14481b704f61fdc636427b82ea18048b287f71909063e00081ad036e05d41399149031e338c1c284650c2209ec371830305f215dc69286048c2345c488e8c6484f706b46718175229215a467a418f835a06dc66d817504e611543ee87bf00760be417f827b055600cc0c781351919063e03280fb07120202019c1ad06c600ec37186e1097613240bb85fd0a5e337c2aa818f19e600cc3548c8c84f70d8c37184cd060a130c25d81770afa190c2fe85510aaa337c676853b19e500060d681b702ea09cc22a87dd0f7e180437184cd0dc20c1426184bb02ee000413d861106c615f423e86430bfa1a7c2aa82890fd6337c8ca8cf28fd745540cc82050fd631c48ca8c828c2309ec00081ad036e05d413984550fba1efc30086e30c22018444f8c811936082c3158d569937066414487f699030c0c17c821f0aee17f469a853723be10fc3d39195192e43ec6ac4611835a06dc13d800102ea09cc22a87dd0f7e0c0c17c8611043e15dc2fe8e9519bd1846671805b2202319213dc1ad036e05d4139860104f6184444f8ce300b6319244fd15500c231d2308c2ff05f218423e8cd2300c2336a13dc27b0d670bfc17c81ad036e1846155876484f709ec0d681b702ea09cc300803b0c224554642828d18d9184663280c719ce0f248a1427b85fe0be40d681b7055600040ba82730c021b8c181827b043a184435991550416133c64046b38dc6319410684cf19e118460cc8ab918ca0f240638ce684f70bfc17c81ad036e0aac0ba827308aa1f743df8601060609ec0cc87f7043e469c88d83c919be44f467344cf8af2181213dc20505fe0be40d681b705561fda139c60105f20bfc66c8cfb0ac609cc65486110fba1efc26782ab1a3a0a348b287f1033201646818c6919f63474359827b19fe0f1488d8d130bea2d0a13dc0010076482c0019195192210fc68c827b22d9133e3008cfb0c221f743df91490dc6133418284c3097605dc2678d0306c615f432185fd0aa2155467f8d0f0a763462267ccfb04e632a460e87f1222e08141448465233a344c267911d18d118460bb861082eb06dc0d681bb02ee1f6c0ba8d0b19b233ec308c89f1a3a158c7df8d190dc644ec3648cff0a12467c3e88d0f0aee0fc468986111a0d227e2b186b30a1216348cf85371a1e33fc2fe83f11a0e47ac334c6111a0615e468941758fb61ea40db81ad037611546938ce902ea353c8f581bb035a06dc3ed845519d21ea40ba8d4f0ada01840bb8d730cd2066c3b687b9222e119469585770bfa326c44f4d2b99d215b4030819b0eda1ee488b830305f2087c6b784cf18f602dc0ad84691969227e37186e105f20bfc34f852f0552349c18182f105f20d5c1a7889f1a4b447410e4c9b837606b40db87db08aa34ec67487a902ea353c2b680610cd2066c3b687b9222e11946b9803b0dc20be425d82ff0992144c2aa818f0d3e35c4154803319361aa606d90a08cd306ec6b981ad19d21b8c102820b0c5635ba2fec6e30dc205dc1b085570a5d14ee29d836a82eb06ec0d681b70dc6133418284c3097605dc1b185fd1a7605d46b986430a6215546b8836b88820daa0bac1bb035a06dc2fe8d3b06b20d8c6748d270dc61b8417c82ff02ee19f42b5828d055619a429785310aa215546b68d710d5218ec0ba8d6f072233a4146856b00d206643b5879920fa1a1a0bac20b0b6a05d2334cce9051a0c0c17c8579043e35bc1058ab907122aec2358135196a03ec64d45fd86c633a469386e306061334370830509860be425d82ff02ee155c1e286430a5e35cc1558579051a087c6b7820b1571115637184cd0dc20c1426184bb02ee11541b185fd0aae190c297855b0af234947de86c90a1244943118d7507e235922fec6e30bfa336c690856324223f1469686070cd117f61b186e3099a1b8418284c3097605dc2fe86430a5e156c2bc8d2b1a86351c35991249a5714dc908858d0d6635fa362cd75242234fa2fec5510aaa17f42b18ced19e6186c88145fd9f7a3efc6bc44558dc61b1469590170bfa08148b98f0919be3b0c7e2857708a93c26784911f1a693c263708061183a1db43dc911708ca447c31085091e121a8491f8d46a2e7405c88f8d208bfb405c2fe8d2122e63f1280bc5610ac6338a2fec6e322fe15dc80b85fca2ff45fc88f8d46a2ff1acc28491738c0e02e2761cce319be33d435986589a571b8c370817706c2155c297855b0aee34ac66d8cf51f7a1acc676850907e2188c6734d2b9a4a3ef436485090c4634ac8f58d5307e2352a695c05707e235a2692cd311f421ac429985090c463492362c6c51a46355c36491248d8b15846958d2d1f7a35d43628d4307e2359431191f88d8b1b1432c4d2b8ac2449430992110b1614cc69586c51a4134ae8b98ec30d92349669583f11a4945ce3648cda87b3082c1ec5171a29218048aa8cf10f22338a8b1c5370a6a35128afc42d0205))) (q (q (ReplayFast.packedGroup 6 0x160c3e98c570b220e546bc41978dc21b7c13b8bc1099e1a844014043805e18043ed87690f7e123c2b181270dc21b7c0cb862b008609dc5e084cf0d420f02021c5fd0aae0d8437184cd060a130c25d8177036e14d40218d191ab20ef431186430a121ac46c04197832e18ae30891630c5619a401583b7093a477a334c6bd1a8918ae1df91468c231b8436f82770aaa19ec5e0843f0d4214ec1e08cfe8a7714dc1db91ce87830efc401419788421b8436f8197008609dc5e084cf0d4218841df8508832f158c37086df078209dc5e08197099d0f061f884550a760f04681453b88aa0e5c1e085831aa5115618182f10976132408183f308ba080429d41b7836e0ef42c586230cd106de37184cd060a130c25d8d071a96359c32185791ad2359435286130b1100be24783bf005d010e29985351af20fc46b3402f891e049c37086df005e010c0db827717821a84153862b10050a9e0158454836f014c093848f005e010c83d91550ac646d414482a7040a184431586a91afa320c0c78d590fee06dc65f462b80a6049c247802f008603243ed907b22aa0a9c1028d4318e230fc044862b231232bc035818f1d7e34d2315cd430dc618ac6a346a9891e00bc30887dd0f7e470a308d1630ac646ba021c56319fe00ac29b84551a32010c2cec02b1599115629b86e10dbe09dc2aa867b178210fc35091df2186451a017c48f024e1b8c26686e1060a130c25d86df02ee0d842ab85fd08aa00bc2ce85790c86344c68e807d1a3209dc5e086a1224116760178d03241a3464267c5570dc21b7c13b867b08ae04cc648402f8bfa1f6c8a4802f1a2615e42bb8d030fda3472017cc2918d21f6c8a4855706c2158c02991b505120a9c10286e3099a0c1426184bb02ee1fdc65491890212347401786431a051156029907b08aa133c0678d64899f115424785fd024e1b8436f857701921674267858300fa16443548395188e184462b46a98dc21b7c6b08d790c23188c8df8bc08b2309dc6bc83fb18ad133e247856300a646d422a85fd0aee16442ce87db2292133a2cec0cf1ad116462fe8579019e352a2adc27717811156029907b091e45542fe82a7040a03242c885790aee115463a8d5b188646240449059196511562fe848f0ac64554029907b0ab61f6c06485910aee45248da8289222e11942b1845302661fb46618c9f08aa32122c8c3f318a5156e029907b0bfa123c09381b90b06156c2bb85908ab7160c029907b0bfa16442bc855b07e2015a2c8c3f11ae9160e30d8c2e8ab717f415382050b0602e430386ab0a11123e09381b90002305c685848f024e06e40008c171a16156c06490391895156e09381b90002305c0968cb48a7709d43f144cf8d0a445a25cc6e306060be42bc91a7043a1812247c0c318f5115603580db2331104637086950d2e11941448272872343e461a42ff8dfe2da2093c391024d09ee37f892284e744dc88b412784f609cc0008177182e152c1358c0f024e17f4208412797fa15b40308c0306060be417f859b0b2e15c42b782ab184e087c60f9165051a082c3b68abf024e1ee423285ed070d10461358c0f17fa1b8c370852f0822309c019856d00c21b8422a8695232e1a5a22acc0305e20be42d8835722f110465fe82f905fe19f414682ab08221abc46d44118dbe237c2d686ff11ad09ae37186e106c609aa1ecc3630c850e4609b827380020e4469085fd04e6348c2b981c684e70e4469085fd0002301c1be827b1a4e15c42b78cfb1a6209cc3b687b90fd90e4600081c70002301c1c88d23073e336c18182f902ee152c67d84110b2e16742b7821f1a5a082c1ec85ed15a1104667d8cdb0dc60c0c37082f90a5e104410f8d2d04160f6445085ed0b5e22a2208c6df212216bc2d689230dfa24721c8c6e30dc205dc1b1827b1a4e152c135427b800216140e341b78ac6014c20887da835b1a8489c4175874e305a093cac10cfe2aea019c03318160ea469a403387360ed46074001835a06dc0008397006605d4093921f05fe0be415483030dc2130c26484810d3e15dc10f827b074e340c6718cb31aae0a2c309820b07722afc55d8d4b0862123c55e427b874e348a139ccdb1a5a1f4483d41978d4212e2093c175006600040db81ad0376065c26184c909120bfc17c82a9072e09cc1d381031a46338c6598d5b04f60a2c235812716b6325c22b86d884f71ac43648d3084e70e9c1d98d348067000401981bb1a1606dc693834f037606b467481b71a4e32d414582f9060600ec000839705fe0aa4913821d1a1631ec10482f106ae2ada0cbc00100d20e5c90e418f8dc6133a0bac00100670e5c53a400183760004019818f1a9d00ce00081bb02ea18040db8d27035a33a46858033196a4524030856d183a1fc488b907b027e0814144827b08ca46746b7418f800206ec0ba8601036e349c0d68ce91a1600cc65a86e1031e31ec1048059027e065c8b2855b05121aa46b9418f837606b40db80011a1605d43008d2719d200cc65a91270d6500ce371805d0b220a2c83d855b032e0e446b7400182ea18040db81ad0dc60be417f827308aa1f743df8001055200cc2b19155031e1b8426184c9195a317c0318611198614ec659848100c21a7c83d8577197914ee37184cd060a130c25d817706c615f432185fd0aa215546578cb90a7632fa308c4c30992) (ReplayFast.packedGroup 6 0xa9c0ba862f0c5a41047fb9043006644441b18361036606e47eb8faf00a600a429e81e3221641ea019c0330d8e0ef424f895e877b0d8c1b082770b5a0a9e1d483bf076a40fa13bc2a702ea00cc1de841104ee18bc251895f092e251c272925b0e1e23f2208c2a70b5a09de1b1836104ee0f061cd83a71c2d0c163338304877b00cc24f83bd12be25941b082a702ea0f041cd83a71c2e18bc3168e191c361b9c37b8e1d0d96387a1e0c36306c2384c1d98e230c5e18b47128e270dce1bdc71486cb1c550ef6019849f0dfa25921dbc707075f1c044bb4389806a431a1b5c70b0e0225c2182c36106ce2cd217dc9410e1624ea153c397017705d421a803386c20d8c019817501760e6c1d48c09035d09de70982758766388a05dc17506c20d8c01980bb181a06ba05dc17506c20d8c01980bb035f0d941b381ae83f3137c93a41af8a0a140c268417582ea0d8c1b081ae836f0edc76241af835e384c1d08e14835f0eb41cd8e2082eb0ed40ba41ad802e003c0404199863a45320c7c36306c210cc2d783d482eb0d8c1b083bb075240f2095cf51075e464a093c03d0fa9040629e915c80fb00d48ef407589c20bea024cbd50e062e02021c68d08fd01063808bb2805f16ac64c40038b6a18242e34001800601041cb90df008200bc00181af0002303c1df8d4e808301d401780431a96000c68181af1a9e01240648c430082186c1fb8d528083010c01780031a0601240648c43035e353c0d58d230202000437086df00fa010462a81270a121f743df853b025610fc659867b236235642238c96824f1b8436f86a10d7e2f046ac4041808600bc0248d030192310c02080c322ea31d203ec043005e01240018101035e353c29b81ab1a4600ac2aa8d590d7e4344284404382ee000c03e85550aa216040808049035606bc0218d0b1a1e049c37186070c1217ec6894043800606bc0d5804902ee01f42a88555020216043718043024e181c30d86130bf635d2093c02b026e34bc35e920f232904060808049000606ac09b8d20820301240178003035605dc0934075800606bc00081010b0217f4210858100ea47f2080c049005e000c0d58100824f155c03e8101826e348a03ec6e30dc20d8c6884049805e000c0d581af00021b8c3708177182e303c1b185810bfa14bc29885510aaa306c6038c230d7e300c30d85090fba1efc13b402f800606ac0d780010dc61b8426184c906fa00bc60b8c071806158402486c900fa1f6c8a4845317ee049c60583610aae17f48ac81a5034e15fc60f847f0201049e0018001005e01240d78c170356301c364837d097613241b483db024e1554611845908821b745d14127800200bc00181af03560df41b483db009205dc6038c170d92300c37186e105e20be41ab834f11ca2dd4891852e80fb1964284807d181504063c890eb17dd012600181af000205d4017c02f000606bc0d58043826e349a017c137000600bc2fe857f0dc61b842ab836122b20eac0d58cfb1a5a34c430986b10a121f6c8a487ec805f0eac2b08003035604dc67d8d210b3a447a001c001024e123c0018cd917fa00bc66f80430536338a021c363076e1b8c2668305098612ec0bb804319ea190c2a8855519da33cc30d8c190d7a483a021c3b70a6e00ac37086df0abe1ac47d0920b0fba32343df82750a76465421f8b5f19e500be000800317fa049c024812d026632947648c8c8007123c000802f0006303c1d3802f0002123c02187db0c02300c0018c0f00c241ec60f8c1d040a04042bb8c2723122fdc2b1915517de066414491492396445a080c6e30c09000e0d6802f0002123c02187db0c02158c37186e102ee0d8c08081b70af2063c2fe852f040a302c2aa819b0006110461141b78002123c2b1802f1806010c3ed860103320a243708c1f20f601745fb81b70fd6309a0dbc02f0002065e37b8c1e820300bc0008127091e065c16c830305e20ecc1dc8c0b18260fcc08087e2832f00042478563005e049c60180430fb618040cc8289035a45243ee8197184614d40fc8c0f036e0e5c1d983b91816304c1f88454836f308c3df81b70bfa09de1b58c0a836f0a2413b8c2718060c0c17c8579043e307c0db820b07122b4a13bc6e122ad07e603083a70ad2445c8f38c26836f300c18182f9043e307c105868515d506660cc87f1040a082c607818f183d06b60008127005e06b424740438002049c017848f008606b635081970d6e308a0cbc6e10dbe156a021c02f0002010c6058c03091e158c0cb919f0a12306c31183f11825065e01780010086302c601848f0ac601f42c4853318360fc41dc8c1280fb188c30d8c1307e2306a021c001005e300c24785630a6e010c61186b70cb216342c48c0f072e184c25c8c1e8087123c2b181270dc21b7c13b81ad178100be2478127005e1da430087bf0fb6065c308848f005e18043ed80430756049c0cb81b70b0603242b186e30dbe458c2c58607054e01f462b81f91af10a9e247802f0c021f6c02183ab0ac6162c303917b0d42014c0938197036e33442c1876d01921ee488b8465054e0ef434c857705961b141ca8c52877b1b8c36f805718b207e60fc9286854f1b8c2fd84111afd06de1d58cff054e0ef20cbc48f00860eac01786010fb6049c0cb81b7077b483468c41b7824e123c01786010fb6010c1d581970192)) (q (ReplayFast.packedGroup 6 0x84619581791e1a005400f811910ae21ac77e834309d60a44108884c83bb0c4c072823b04d21dfc3c088e90e9e0d1469e886482df005400f88ff068a046413d887482cb0cac18980e5047605ec0bb87030e1e1c340b287430f021e7c62081470fb20d4426980930c96078437881fb112d0596381834d06560c4c072813b04761d3c3c98d3d02ca1d1c39e87850f421f641a8864b040e077437884e102de0d2c45241dd90ea0d2c45641658626039462092b5028e134c0ee81650fae1f1444785df1279059643a896112da0594406428b803e190c12d801505160464146834521561b7c14682b9055323240b4870111810a3615c82bd11650a2e00f800d0c8603cc12d817902f605f409a828b060e0cac15c82bd11660d0c1a28899109e041427b8d3d1df21d5c14688111df6082c37d428b991a0a2c644425b801a005400f81410c8603cc15481190cae096c4278105195604d4643425b803e00540a082a90232096c65581291925096e0bc81770cb2096c650828b19891966645828b190d195e00f801502820aa408c800d0c8603cc41088b101ca324c0978c8685530bdc0a08179002a007c0be82a88c87003400f817d02ee09fc13e866d01e918ae44a862390fe193c44b461b90fe039440d42a985522bbc155461391920b0447f46119086026c44a429784760a5a304cd411a9234a46d180c91c9117f601685bf10f917de1e08e128bc710042b4856f07a9174e08682bb0d060cdc847459d89ba0dcc3fa84c708b5164626b879486ff13b4211837f0839163677d84691e25162e21e81110905160e6b1800b22850db604d8ceb24d907de22e836d08b1014e27084f90a0e097c33383f105f500a60148053221646d20fac1f503ee0c1a007c089007e003a2c0c3270f46178c3e285d308010e3e037838e8ad316dc2bc8400889718fc225867a8ab716b431a41d589f20752007c00f2119155e0078be6821f003c0874555801e2a6a136c00f04d9086600782188aa3003c446452f801e17da293c00f18c11486007868a8a33003c93c44cf801e49ca25dc00f24fd114e00791668823003c8ac40fd801e03f2200c00f0a5d008e0078022876f0c7422943af808e32da1b5c00106d6332c61c81e71a1d0eae1318c2c86d700041d5836b19a90eae0f181e1189d07e6000830305e207ec1fd81f886d70794619436586ca17d42f68ae886cb2b5c2f78bba85f710dc22c40178016460a007c017001e05c20d6c691075504ae29b812a801f003c00b800506d60bec0d642c985924452019c343217500be76b8fd104264062007c017000a00bc18f800f06ca0ebc16d85ad06323d141a280330cfa1c044578879228224ca1d7c9a1005d0d9600b80051d320eda017c02f1d32005c00281ad002e001401782fb959e126417d402f802e00141b5802f002e00141b2849f085e248a1b2c0170e0200121b0c33f0e5d06de16d9254806700cc1b58c5d0aa906b6383870b12d500be00b800506c24a840db83650802139c01781ad075d06de1b283610802133c20141ad882206b400b800508523a641db85ad036d104600b80051d3215521d7c017000a00cc25d436783ce078480641f986061542007c00f002e00120c8c321068a0c62010c2db1abd007618e81f8801f42442938521003a18b4217860506ce104438383af0a32003c16d83ef063e0c740d6819103910076848801d0e0e0ebc01085ad005e15540d681b68aab1c04491402f8e0e00bc1d74021a122108400e8701004110463878410899f149c28c84ce8aa300040fe453b80020c0c17881fc899f139c2f444bb8e16245a1d5c2d324c50d8e18e84ba836f0d8c1b081b724d20e741d58e14836f0d8c1b0903d036e416a266c5af010112ee16b835689730cdc52e449786762c72229c77706ad0d9e2288656803b139c00e4305839a02ac65d429b8bba496a140c0f308bd09ee0828efc83f30b248c5418f863a063a0d7c4e717250676272845a831f090c16482808177090c1648341055101362d58636804310944994017802e063c026401d86ca0d849324017809a10c401984df06c6008400b801d0a0e13a427c84fb122202cc42f8909014e0cfc61887571022046c0838eaf1d5a103423386fa809b067421680bb009a00cc2908519122e16cc228888b046a242438688e506420fbc45081692256217a0cec0bb09c2003c1b28361003a07e40ce8400817700cc05d827b0176013437f87050b6225da05dc033009a245c4b886fd0b6225aa026c36106c6013421683d4809b06bc7d5804d00660c14472816910be003c00b808106c600841b084f90176244408d81071b323ac4756829b1d5506be0268033060a2394416816910be114c0d786df124630c418d84db0ea21cf41b3445380660c1447282ef05ee114c1ab404d80660c14472816900990c160198305092e0d343944497835e1b7c381892286cf00cc0a490ad01c60d9a182c033060a2422247c4f908fd0c1601983330e061c24491891d09c21cb418285071172243427d885f105a4ad43a1874f18f1115627c848086cf0d9c48644538066008400782db05aa24740798367093a2432223d0051f3e079c73a44118e02240a1dec343229d0d9e1b083671d7909de270817589f2141a027c1e3009d02ee00b801d23b100ce0198397035900ce1cb80bb04ee0ed41d4836106c6) (ReplayFast.packedGroup 6 0xd561aa865b0dfe1c144b94355868a0d041a1832b06aa0eac380865887f3236432788b0875714a429184310c0a18ca1b5c8710c9e213a1aac97306aa10c4383865886ab25cc464887511ba22b4188813d09ee08ec34081cd0f36204c1fc86fa85c325cc383896082170d542f8810b0c46003400d82e101420dac2df86a907561bf446343ab82ee1aac04d8e43075630ca355c6fd10851aa636f88c9108e1a2e04d80e518590d5608586df06aa188e16d810b0c370bc41ab45f182160bc475d442985aa20f21aac8970dfa2252085c17b02fa042c1908307005a16fc379410b821605ec00a817d06aa10a2085c68b0216186c4498897063a17c444a80b30e2e22422f8c31d0a3614b435086230cee17c230dc83d063a146c29685ad0cee225431585f1863a21fc170861b05863c92085c10b0d1510a618385f10049042e18e86a900ee042c2f886ab016620f42d685b10d5e211c4b0896d123e026c9368429046a434a357c5290a46146c29685c112aa127c48946ab8a3614b40bb86770d561acc35f81e30d5e399a35fc5bf02ee1abc94646b382ee079c0f28f9b0d5f1b9c35d89728d571aac0f381e51f4d1aae73781e31cf51aa6357868b82f605f434183068c9b19344b988c90ca22522326c68b11761934463468b8c9e194c4a1410b805a42ac357810b06aa20f2085c1bd0d161aa418e81770216033404681e10a36003400f852d042e03cc30d86770c22188c79d410b837a003400d80a10a52146c00a801f02ee020407983970b5e0f442f48e831cda39f40858e548d17003400a83550d1620f2354c6a90d561abe1aa8c628d570d54294851b0bd2003400a84cd10791aa6006801b01420c7428d852d1cf20d547f882170cee184435d90148d170f4c0404683801a005400d80a1004919a60bd817d063e33dc67083068cb723144b3864f12d919664ad88c10c9e258232bc2db191d190e18f85df19ed184e072882e841f1c0c1074463908e1bfc41f416f82de23fa22fc231046e224a170c00d003e03ca159c0a719f10aa60a7816a816702cc146c2db042f05e4006801502ee085c41e428b8866327213dcefd026637120eec685052d0586325826881670584059816b09f6077447f894909ba141c0bc800d002a05dc386896d086616b404081c2841f1c344b641dd8e0605ac27d880d02df1bfc47a4161816605ac0b781dd02c21c0c246895083bb02cc0b5816f0e0602cc0b5816f09f62324309884711ba0c4c860832d0e7a1e841a88237101a25b20b7c8b3104a23fc24688ed02c22334146823b05c105860bc817d0692045c34882b282bb039c075881e81670774006801f01e6083c0a7816102de02cc07286df02f605f4108827b185605ac190830706820d4c0ae88d084f7026c228888e81670c4c076814f09c21b7c856849b091a1d0c3a7816b06420a2c27c8507085a053c00a801b016624140bd817d04f50a2e0a7817b002a05f400d80b3124e09ee0538c7918b635520b7c20f029e1384130882f09361234414816f10650986567816a841f007c00680f309c2083c40b84fb0a0e09ec41784e109f605a44128507093620a4219870d107d083e00f800d01e6077410884e1001a0054228820f04c213ec2838169085a020413d828b01ca0a3c6c2807b214a2382147c0e51c9d0a2e04d88870936223a13dc25f0cce0fc422f4261909621b4072809b046a393a108c00d00361144050420f89c2203421885db24a1081e07f929e83bb077410382b502f205f4108869105563544107884e84230ad4458815d06420a32107c1dd040e0ad4174832b041e1d0c3a7827b02f2118c07f865a840f22f41038210841f207c130820f117509ee0ae88b0841f1f3c1074261801a007c079816084230984333848d11750776108800d003e09840ee866701f1098603a816a84231384006801f040e03cc10888bb04b7199c845421182d222cc40f90c10e7a1e8419987fd0e1a21fc92088c4840f22f427084fb02d222cc2838207092622da103c433040d083e228887e840f1c3446241dd89c2058445d848d093622f445b816f89f20596216850682c3138412f866708be11741f88fc082bb096c321816502de22cc0ae90ab0dbe081a0aec1dd02ca190c0b788b3103e0a2c00f800d01e60d2c44c832d061e04ec0bc815d02c2083c45d80e721823c3477e8e9d0e860a3c3e5420f8fae081e38188c883bb05ac0b7c64302ca207c145801f001a03cc12d817b002a05f40b78307068a046442781051dfa039c45d87d7107a23242d686ff118905be0b786df055105be00a801f0232213c0828cac82cb0a2c00f800d0c8603cc12d816502de20940ee90ab0dbe211c380883902d243a43b98817103a029463641dd847605e400a801f02ee0cac1a283430232205c40e813d020a34f477e8f551e961d441308725040e3d6a0b7c1650e1a1c0c41f8ce5108d0596072801f001a190c079828b02f6096c0be8c95060e0cac0bc8f0d02ee3c1c189813b0476148c296816503ba05bc1708ef70e021d0c3a3874f0f261e1469e82690c96083c432886b1f621a7c36b420f82f2083c78641dd8516007c006864301e603940bb8f0702f23c340bd825b02fa3254183816506560c4c09d823b0fae077432586f109a6138462087430e9e202c3c487931a7a0844107c3450696058444e820f1d39))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18a418f835319ee0d241fd84c908c20572058c07d02f602c484c827e810705f4291851b02f205dc0e085b307a205f4291851b02f205dc0e085b3072e020c28d852d0cee01f40eb800d003e0a040ae408382fa148c28d817902ee07042d9839702de01f40eb85290a5a18a40b48e3f01060b1475c819f1d9d05f603e817b003e05f4139416f80fa05ec00f817d02de083c139c0b3051e30f413e90990cda3332107c01b012a0a340b7c07d02de02c418f8cf702460ff41fb820f0692130c283420f80fa05bc18f8cf70162048c108864307ee0ff42df846302d2024c0f8817706860d4c10783551c861404283864b0e8613a4179874f06d5048e00d812305c105be03e810b065605bc139427f816609fa0aec51b0a5a19dc006801f01e605dc0ae864d1e16067c79640b182f605dc8fa80b085430c9433c410b8c46042c47f416f869a0a8417b82cb02dd0bde29485230a3614b417b88f10e1a25521fcc4f910190dae1b5913107f118a600d816e84ff09fc47a88ff0e2223e204ac095106d048e37e81228c47042c37e88f8812b1c3c04a4613831a3142308c32104d912c631a85b70c6d043e05780ad0046043c25845fd838e00ec0e041218ade04822e5c4c1097e44cc2e592928be31394333825f0bae173437886d305d6164c32484008bd3169c95b45dd901a14ce27d816a884b10b48dd411f8016001c08f436786ce39da194c425065107d600081f487830ea41e040038a66000a0bac4dd02e9162e04985fc84b7139412d44ed89fa162a266c31f21d10b261a082c885f7137417d445f807e45f2214c5d518e5102e1e49230878700046654087862e021a1d5c4ed08150ade18582b687070cdc4f6432b864e0caa1aac643045e25b2107c8ad0dfe229a0b7c20f02dd0d2633480b08657177467b42c5858a02a4053884c858b228c052886080370b1400d4329845202a4680401b803605c217bc70f0e1623d2139c27311f1006e17b82cb058a23e400d8272858b0844162432389c2141a17bc2f700374904165801a85ef0a84165c72d01650b160bd8177064207ec05842a18e121c344b3427d82fa05dc191827c851f0b640594217a112141a085c7090e0625ca03ec07d0162006c16c80b302e1025638088fe803701f400d821702160ad43848094850b026c0a3409581c6225446c830d012a1e8439e8611028e210a085c21700fa042c00d82b502fa05dc1478325050a19c4150889511b2250c04a87a10e7a430442142a18e12085a147c217051e1c244b9428f80fa0ad400d8217051e225446c80950f421cf46358842851f1c5410b427f84fe25cc38f896c84ff1c5438c896684b30f5c0de83d4802b148c28d8179001a00540bb80810b66070a10bc07d0216006c05888f9042e23c424e8495094623a447688e1086e4a4c21b84dd0a4605e4296817704f211641e1869703a9085e38388f88217006c03e80b105b9006e03e80b10596085c47c80b11166220c3418179001a05ec00f817d02ee006c050882502d603cc04d80e50d160d247268e4f060e078c08582290652395444e86eb043e395c31486b71ca505760ae86131175085e384807d0596225411888c7001a007c00d80a10c22210c079828e80fb085c41e80b104b201f447c88e10b5e09ce38288f480fb096410b8c63107a02c40bc817700fa0af416289190b5e0f441e583d312ce042c150827304fe3f3a150d00104ff109c4974273a27e1fc413984270ed202347fc87bf091a0a8203ec21704b2318c41e80b102f2003400a8177010201f42d783d107960f4c4b3810b04fd01f6631883d016205e4006801502ee02042d783d10796042c7f48feb1f363f242a1856d00c2127424a8fad00f909fe7f48feb1f363f243d58fec84b3318c00680152405042e22f88f5046a220a058c28d01620b54058800d002a10a463184cd0215048e4b9870112b5042e08582e9016205f40bb827f04fa146c29681230cea115c63184290a52148c006801b0bd216cc1e980a10805048e058817702160ba40be827d04fe003400f867101e902c6085834501620d0c426884b0246213c1a0801f002a046411483450682214c15c817906a63f24291883d1eb63fcc1488ff50d96471a058c12302160d0c05882f710f502c6146801f02160d0400a834502320d0c00d80b10656148c296869704b2220446c88b10452029416183531d9909660bc80a506aa08a412c887e86ab3b2c76b82911d4d0bde1a083431136226409e8345002a007c08c810505ee1d4494f42f786820d0c44d82b904760c4419587830e4a31341a98f5a84b3297444a41598bea02ac0ac412382160d0c1a08345065609640918897119221d446e82f71159048e38081230166042c1a18341068a0cac448886b11aa229417b88c084b3192c08582e909ce1bc2091c64b024601d412c88950e0e224212cc12302160d041a1834506560964463887111b222ac17bc13d047627bc3a885f284b3192c03a82e90e0e192c460865104b224da091c64b02160d0c1a08345065618ac3268355024625cc464887511ba22b411d813d13de1e2c38385d30cb20bdc4a8412386aa0d041a183450dfa0dac09e83f90c9a14b429186970c960cac0bc8015003e231c455823b13de1d44380865905ee048c4a6810d0d0a31fc7ac82091ed10bde27182f905ee10dc17d84f90705) (ReplayFast.packedGroup 6 0x456c7094025829205a427c880d09be141c210846306b214640128437087a11cc10182fd025a04a407a8db3254a48ba17ec16902920d646e38153097604dc03a8eff1ed609e422740f586b2130c17e90ff000e03d409681291b65130e1ac860f025a386a17ec3590a35080e1ac840b00d247dc87f820305fa04a479442fd8c1e04a479542039efa183c7bc40258a32052486f816909f2203426f85070842118c261802500d2487c8fb90f5010243fc24190d50a3e144c8c280ff06820b3c0a982ab04061b6c36f807505fa46aa261c14902d213e440684df0a0e10842318143002643d42be848301fe054c36f90bd17f1009628c816909f2203426f85070842118c01283e307d22fe4261451b825a385a261c35902a603fc09684831c3215f4305861d0bf63ff2012c16909f2203426f85070842118c26180ff00e6054c36f8bf909a20fdc01244c38292437c0b484f9101a137c283842108c6120c2be90f5000e146c26183210ba2020a28dc00702d2118c26f84f917f2130e26181528a33052486f816909f2203426f85070842118c1f383f123a2146423891270afa43d4009800717f210840b4815317f210840b484f9098704b4094851b01e602ec26181050dfe21da28dcbf317e2134228cc4f909be141c1f88bf9084220340b4846302a603fc096812908c2120c21e915b1b7618746d741538dfe0d6c1ae893102a621da231c86f08c624b2267c61924ad130e467846310a912ee03d882b01ce242a231c33f02ad0d9e384836688c313e48c843fd906a124c41543d987b2108c498436787fa0d9c20fc4fb10190d9e1fe814906be0d6c1ae836710ba241c406833109ee31e405384f90eaa1d4c48787330e62041c20f86f708dd0d9e230842306ce203427c849310d1118640684f9092624a21fec70d12d2052448a83fd084624b21fec33309be052448a892d02ae21bc0a084fb0a0e11840a4891507fa124c4a543fd89be10dc1fe86df217a097a230c49b127d105e03990f4882b123448744018936124c49a43fd8e0625ba1ecc87702ae24c21b3c33102ad0d4e24984a3129d0ade2be828682af029c0ab4149885a0522103c109056d05261a98149069a081c1b3887709c20d521b3c4fb1f550d56299850686a71c0c0a442438e7a330210cc2431aa10526216820706ce052410c816910ed086610c8169040e0d5443384dd0a0e0c6c26d813b06be0d74274835286ab081c26d813b06be0d745f587430f2e13cc431414986ce2404473882709e6136c1af835d02761e5c3a1831b09b614040a4809301c6039c1aa436b89e60d6c1ae85ed0e690d9e2168367040e216427d832286cf3a640b4820710c621bc2138169040e21bc270835b06ba13cc2f684150f7a1cf4382887317262b3c4288867256a206210cc20702d220620abc35b06ba13d48738156840f10b410c820709c2141c27c814f091a24a41b584f7067e0d6c1ae80a718f21d543998417084e12344a54219840e138428384c1097e13dc19f814f06b60d741b380a718f21d543998417084e086449f836b9d3205aa1b3c925043311443e692931cd644ca103c42d040e0d9c09e835f06ba13dc10c810706d624d42c887511862029c494436b840e086408384f706ce04f426e8507106a0d7c1ae84db06360d4e3cb87430b95086627b833f06ce0dac26984db09ae141c25f84c107fa0f6437e86ff06a6211442086030cd6197c2d582190c690ff61b384f7067e0dac26b84db06b20d6c1fe8f7506e620c21fec36709ee0cfc1b584d30a0e130425f84db07b21bf41b99293226621148c6845e87b30d9c27b833f06d6135c26d8830840f13e428384d3096e05d41b3820709ee04f41ec86fd12890f661af835d0f2e1d0c5f5849d1089081e27c8367027a0d7c1ae84f70f2e12cc3a1875922620f64348820709050f664118beb11a50dae09e835f06ba12cc3ac815486cf0d9c4a984f91f560d6c1ae8421126213d405384170f821d646184153814e054a1b3c10709e20d7c1ad835d067e1cbc3aa87530e661cc423786f71262029c20f43558b3a23aa1a9c1131061059626f8164869313f4921432b865602a40528a3a86572b640538a06864f2e443878b910e021c1c5cc430582de059a17bc31f06310b862e8807c859726f437f89c0858b331c1b3428f8da215c415191c6851b086c0448cee850318bc85c427f8bbe432213ed0db162109ce13980e501d62712139c9a501ce2c3a0c2c263030909b631d86a72411061669b8184801b0034308410f801a043a135c00d0be1003e006800e843300342b44211801a178a107c00d0b01067e006826a82fb00342ab417b801a0f620bcc00d0aa905de006826c82df003410c415d801a1542091c00d0a5d042e006852681fb003429040b3801a1462058c00d099d025600684ba8107003407e407d801a1002011c00d0045017602e91c0803f17d4182401b825204d47ad4015825204cc6e1400d8036003400a828d01290056091800d80fa05ec0bb800d064e08440fd400d80fa003432180150166042a00ac00d00fa05ec0bb85df210d00360be807d03ae148c28d8179001a007c2968177016200540df81c30b660e5c041867702b9020e0bc8177002a05bc0df4015810600540b7c2d50c51005628d852d02fa19dc0588015072e020c03e81d7001a007c0aec0f309be)) (q (ReplayFast.packedGroup 6 0x3441ae824286bf0344121823d09f620341aec70d17bd090e0688aed047a2e342968a4f014a17cc3aa873b048610c45df801f01ae2a841ae8ba8848703445c6852d149e2bb42f987550e76029411e8bdf177e02dc05c80d71de610b45d44215812601ec21180d283b71b8488c40d780f6035a012c0250e4d0346381823d0916076c27581690862034410a835d048616ac896828b0bb2048c16d912e86bb177c651421589d608f4068843102d2076c1008215048714641218c6b0e861d3c37e921517790bf60d08ba70a5644740e34215847a13ac0688431040205a40ed831b09b6066410a87430e921d343a7873b10120bf41f082d10b5a096e31b85bf02ba096a17ec199145e27f45088a3900f6026c21180d301460fbc16d82ed0a56118c50f421589b631046358a6884030c7c2ef84cd039e18dc0dc81fc81a308f4275816903b60c6c09d80d105fa080428c8243098631ac19d80a5039a08a43a187930e9e08e41ae8341059e0852100c20105fb10c40b4831b06be203417e851b18621d4439e8c6b17d6172c54a42fd940a28e44fe82fd039a31ac66e91cc81a308f40ed84eb02d203441008519048631ac3a1874f0be6130a121c6fd153d08062188169063e177c31986370ade1464302851b0b7630c410082430ea103460b484db0a42034428d8c310ea21cf46208c6b17d63bdc5348a9501c619b440684bf24091486218852081a3281451c8a2f13fa0bf4054807b01a114be2998a4c8a43177c88644eb847a076c297852102d20d0c26d84eb0dfe2eec90a87510e7a0d8c6208b2c8a5f076c11e852f0a4114ce575876f177914be0b480b701720d94275851b0a5e0b4476f8c310ea21cf409a8ef68a5f047475981050dfe2d6228cc6fd1499130e37e8aea87c334f490a8b5086b30c7c40742e781ca039c59241db847a14bc0b4897f13a60d6437e921513d21d440cc8801134e0c544d0899303b6271c2d5912d089216fc4ee84d70ca6277a0edd2150eae0cfc05384f5027a01ec21187af0a32076c1738163047626c21acc9d302d225fc21884df133e1dbc3aa873b0e661bf44f483590986264a1acc5df06b201ec21183e08a5f1bfc4f3452d82d208f2245c23d0bba122a294c34b02cd0f8627980a90bea034c20d809307c21012026c4330099149e0738f4c8a4701ec8db45218dfe1bf45ee451b814a029c56b45199862478406944eb8dfe292a261c229003d12ee1ea84b38afa31f2245c6ff171108f62458bdb047a1c0c5c3448b8e0208f43878b8c88c7310484280e502760ce411d82b90c824af4173423d847a0012224c42f06e6105631a85f918f90d9e16a8c54847b1c0411e42f7868a0bda1acc35f138d08f620a836713d613542248b3106b2118c18f81cf099a203c15a8b5d047608f432044638892127c5d485ad05b6195c862912f03d615fc0d0869e889306641ac436782da0d641a282f706cd10563858bde86cf27ac5768aa106522efa1afc5df22590d762f98d3d15750d6e0828b5a86b31c1c3808be086a729343408a1e85fb27f41148a0484b74b1c374414993e244c2076c66d221100960a4825b1d32009417e80ec84b70094076825b0e0e25d212dc70101d9080e2d08636829303b43878025029203b20c7c66d031d009612d80ed04061c041a9874d06ce03b46ed88cb05ae0d4c3a680ed06ce376c465831d004a357a1a9c36701da135409d835f06ba13ac259425b84062b3c076825b0e163a6449f425b893203b2101c35901da13ac38082031202096c760835284b70d9c07684d506ba0d7c09d87970e860d6c1b380ed09aa1f3412d88b501c639c21adc35b01d90ff60be86d50b3e4b1403e43598e1e03b20abc68d0d1201f20a9c0e304b503b6012815711e61c344ab870312c6054c1ac895d06ce04ec1af835d1d82139c2ed893917261bb426c88c30c961e5c0764359804a0ff40abc025082a24e41b3835909b6055c4b1435986ba0d7c1b3813b02a61e5c3a18367004a436c1ac4153804a054a20ac02506ce04ec1af835d09b2436c46192b50e86054c3cb40ed8f8603b2200c23b05762f921accc41118503b61b3835906be03b422443fd8e1223ca1b3c367004a20ea1ecc4fd0166059a1b5c5ab0db605e489643678942211424c88310e1e1c044138acf1091080e387820286b71264475435391de122c47542fd8e0e1c2c4b442038e1623da0abcacf1d322574382895682a713cc49541498e0e23ea012c153087e00940a484010829054e0a9802502920ff20a9c15702a600940a482fd0406100448542fd804a05241a9891a84072b3c0a481690406136c4908877067e0f62101c13b004a0524101886909262172101c02506be0d7427b87950ea20cfc63c872f1251055e012836711de052424988e282a712540128149121e1a841a940f581263422012c367004a13e407a880d11ed03d6012836711ce0dac3de86ff0e0a1cf448088fb08a2221441380530f9e23aa012c16909f2137c40685070842118c01280f5090203fc0a984df06b20d6c36f8bf917ea0fa469984d081eb05240b4842108c60d641ad8437087a03d40a9845117f20fdc1f88e811eea11d48238157093620ac04d888882af249443386f902ad03d61ac835b025a04a409780f50406406c8498f2684070fc401e915b06f63cd42a486191e6503d61ac835b1b6a) (ReplayFast.packedGroup 6 0x1cd62198ca28e5f1994913438f871e0e32393d049076a38b21c7c38f0e4917de15385f68e4b15e41a8d0df044106162a0818486170b0418583508e471c1c59c47218e0227d233ac70b0ce9195e38086568e3f0bb41ab471d8922034238dc66d0db91c4e3838b3c8e2308d454142e785ce269c07589dc8df32c9c5678b388baf2bb42e6cadf159e2baa135c25f04d6175c2e680fc8dd716b416d86dc835b045c0d646d5863a0b5487446b78e0e1c2c55446938e021c1c55645f9834207120d1c5f9034514ae8c0852a8d171c044e045a589fe2f8c2d246798e1627d232bc70713ed1926383870b13e518c638387010e162fa2313c7010e162bda311c7070dd5180e38386d48be3053c7ca45c982761d2c9354595864219222bdc33d17a10c5618d83148347165431a416782ce068a29dc3130be10a062a28280884b0dcc21241dd867207720cac5c90329064618586028017002c0c84523878a4742286c1cf0a55112e2a9844a842316dc10841dd821207721b6c31706d91286360850c860f03947a643038e022dda172c70116fd0ac63808aca84af1c045c2424d8cfa494a125c7071591074e3858b088357039c58241a383462b1c11a8a58834708bc1148a80831717bc5bd4167846e08b41188a5e8263070490e81c680ff15cc23f40338d260922005cfc7001613340e78679063e13fc0f882e505aa0ac403f816d063e073c1a1824b09fa056c0b78131090642bc894803280ff0c7c0e782e5216e0d0c8b583bd034615ec0d5813103a601f2005c4ff001605b2025c7070941002e7e38451049a13fc18f90a3068a002c025825701e64a5433c86b2809713f40a08167022a114c172877b013e062c03f83750606148c0258d0d01ed09367ca8fc7063e07c433c84ff028213f41a283572146093418385df0a7618c431985a30b2e06e43118f9103fd0c1e7e384ff0cf20c7c0f884510d660c1c3b28656860f19e42288fc709fe10d435984e3086e0d1400584fd02ce0454229809f0d161822126c31f21460d14005814103e202e435b89d50bbe093429d877b0c4e0c1c30281d10af202cc24246eb8e162bd236ccbc50bea2bd236ac70115f1195e1a482b70cad1b163088adb014e282235fc5a300f90e1e2b683868d6f42bc2bb919a89431c045e44041893e128402041d383a6334a359c7070e0212645eb41a3877a068c229419d886e0672357c54525811aae25a91a08d533b747f680c31c0d1a561f186048d0710dc345868301011a2e01e803908b51a0e0328069248515a60e38569037d02d61da8c2080430c7c010400b8032002c05a83d88d0319a424146799f8e0c7c324c4ff0c92357a33ac701178d05f60ab817d0dad19ce385870117a919a683b847e862b0c544d5465b988a04dc09a8dae8cb312d426084068caf05b40ad8afc8ca3018c7a3464f85b626a2326c63509621812324c2db1f8d190e24c849f0e022e92320c70115a918fe3808ae48c573b7409a8e9e8c5318fc95d41db83b61542125c4c904960c1a311c43b0496189c03e46118152029451e4603862a0c4c4e045f1847603944d945e58e022c322f1c3bf076638522e4c5c90e421c8c38d8be88b771c3c2dd45c98b921c7438b8b988b932e543898b968b771c043858b968b4b1c1c3858b948b4310dc8c6459fa30a44d228dc6730a3516662b984848b232bf428ec68d0a3916065b689b7256a2c022b4c54b0b65155e0a1928288a7114c04e80228aab08dc1168af4859b2b740538a0a84330b3410c4409896e10222a8c5e50baa01f2229c453004514ce2cc85a500f90c161a583048a5b10ec241452387d21822214c5b90851147621b817d02ae146e1bb90dc88a7114c04844638e021c2c52a444980de008a0c8c46309fe0644068824305361394224446388c606467ca82430322034228cc5250a3a1a52275c013000e03e2231c7070e162f72224cbcd17962f621aac1230c65090e0b580d102e2138412184311f71090e224835502e20344199845104862a7418689e70136118c3968b2d09870b0407285c88917026c2e144498e1a0d565c48449171203442288243137603440b8845114fe026c3968b070622138407281470e921cec2918b6f085a0d52231c70917b911263828b8a865f15fc34f4243865e090a1f0d23916b10d7e1af8ae9046a296a1afc22f04522a72197c231046a2e22121ca7f046e2a72100ca9f0d0229ca06bcc7713d1034611e80d101ae090c5ef843104022e341188aa10bbe44343848be08403090c5ef832f15da10c40b489eb149e2efc90a87510e7a0d7c5f0820115420c5c04d814701ca058c5988b5d023a1a6416a81050d020afc7b9435f833226845988aa106bb03941898284865f090c5ef843104522a842ef86370b5a16bc5f084a31751090e11b8235045e2e345508aed0e0a26845f040d781ae05ac068823d0486107c5ef424381a2035c3868b8c81af08f40688243065e10c40b48a4f177e0cfc27b80a7242a1d443aa87570e7a1cec40880d717520d745f0835f0bd61bec340816316b90d7e2d7863486bb27ac0cc85ab1662112495a8bce865f08f4068824317be05a4527870517c20cfc4f58bbf1342170c04d8aa0848703445768243065e0d7c52780a506ba17cc38487550e9e2f8439d877d0f3e2efc8a091cd01ae19f416f8ba906a216ac15a86da86bb))) (q (q (ReplayFast.packedGroup 6 0x284c22d81690e062c2213ec4f1020e149a0fcc1f90551002e005827c894b002c25244d580162d2224fc00b16c112660058a428923002c518448180162942231c00b16e1116e0058b32885f002c55343ab80162a8a1c9c00b15490db6005899486d7002c4e4435180162bc2194c00b17850c9e0058baa83f32c7c0058b3306522ce419f89ab014e31e43a887550ea61cf43998731064e038c0738b270df22cec635850114da024c18f859d1626203c0428aff020a07e459683458d0a0eaa0fcc4dd09f205d421b8fb108b607e41f3844a86530cfc4d58b1f18f21d4439e832701c6039c5938329068a1bf459d4345801610dc59984f9033b05d45fa819c8653125459643279dee2cec2288a6d050b0c5c14243258e121c0c5d942f18dfa2dd20d6cbb10e062dca0cac1ad0dfa0652172c481248a120a166c5b90bf50ac63ab84f7248d0abe37086e300f90ab618787452181083e270820e84af0ba48de424b80d20e4a124cba117fe2d2a11ec23d17f640d435a9078847b192c3538bfb0d8240da0c5c18b0e222e52101c0c51d9907a6143835083b71aa406380cf1b3906b60d687030dfe2e520d6cbe90e1a2e620cac7050e122e5a0c5c23704622aa2002c00b00090616879828682f3062c56385ed1589042e4e68acf139d03b611b8231152d01060e7831f2192363c0ed4033859a02a40528a3e80171c3c005804100660612020c1950e1e002c01980ed00823b0424c8b0481db1c3c34540418066002c0ca82488067065402085950066002c38940418066002c1a240339d32065400585f1006603b42c884990922145c08580d080670c94005c4ff001605c2010c575055d002e0f4800b159e13fc010803309320102019c00b06421bcc2df81e9159e0fbc24c817906da00ca005c00b03d20ac46ed87470f0a17c4231814105b608f431383ef05e2124406884fd035a0b9429d864b0406343436b83e30a3908f600582b109fe07a401090ef065219d20f4c00b0c92002c318832109ce1bc43258ddb0e8e1e1429d81f1055905e6005870b13c10106005870b152d00ce005870b15c1002e7e38e99001600cc24c8256806700cc16d804106d61c72020c00b0c8500ce359800b801613fc01983270922034424f8041047900ce005849101a200cc08586568067002c019810b85b616b40854041812a197c88440339bb61d1c3c2800b0686010404a91090c9614ec12581a1059e00ca085c6dd0db644bc33581790215035e90a8b9e810f10bc2f2400b80163f1a025c2a701ad002e74c849101a2002c02582db06d61c0424f89ce80173a6424880d10016012c04382db06d6127c32040879d32376c3a487750e020cf416d808706d6127c547408785b60c4c26a8229039a026c1b681e9010e16fc0bf928d225a06de0db83fd802247b2025ce990cae180c248800b0d260ca4025415d8b9e057476983fc8bcb16ac1b984bb18b9169677a84671dd90ab638582ac85cb1c2c17245178e022caa156c70716c9069e15682af05d6069c0bb43258e02285a0d5c1d30355092638785e483a7039407589b8830b074c19285a48163145c124409da48202c2048c09d012100c60188184858b0b1404643c185da48921aac57d24250c667b0846920010c0e7c5846920c10a9e342831884af1c3c12b4275862e33ac6bb423d8e1e0c0a0cac4ff02e2065412781990479080e24c8672838f17dc15383c104e906960d2859b038d074631186d2834712dc9274195849e08f40ca84ff1a361b541934095885e068c04a820306a90656127823d0daa13fc0e8819481e310dc07846238a2e144c34f42e58e022d9a158c6790e2e1c82125c7070e022da211ecf9501db0b9411e80ed0e162aca11ec0ed05ca188c0d7862681db0b9412580ed1d321c0455a40ed9d32180c74c84ff01da124411e40ed9d3203b424c863e84970b943878aaf049606bc15842f78a3e4ac2172c2f705ca1adc389c70b0e451ade17b82e50e1e164474c868b8e0e2c2a2c8c7010e250bde17282f70b2211441a2459185ee0b943858b1f13560ca453643458e161c0459d42f78e1e0b941a282f70e1e0b941a28e990b2116ee0e085fd16a5164617285910b760ca438089ac8b771c0453745918e022c8a1a2c34508a217921a2ca6316060ca44d14203885e080a0c5c5f503150c962dd84e70b210c6633f89b485cb0b94192831d0632139c6728b930c910c6618e83450e0e1c0418c89f6864b1a2c19284e719ca16443b7468b8e1e0b9434540ed89fa050407686e307c63432172c70f05ca0ca435b870106521ddc3b98a850922002a35bc32508a206bc67286b68eef13fc19390a70d250b9638787070e160b9419284e708a21bcc6728b93155216fc1b6c22906d90b9602582e50ee70d141b14591972616ea0e8c3250edd02460e8809081db13f43368591086e03b428e86d3022a43f423f476f99ca16921b6c1cd06d91a8e27b833f0d461bea393c5bf12b1178e3b785e30e4d1dbe1d683b90776385a3b4ce2d074e38823acc07302351d2e3a58135026e36f23a5cf2302663832337c0db22b5005600a8efb025a36ba2bbc57700f9047e08f917c8cc3001c07944e589ca1bb4319866f0cc2048a32ec72521e9164e3568fa88aff169c0c681c881632fe403a865d0162164c39682db03d615fc3274249868e068416980fd0491) (ReplayFast.packedGroup 6 0x47b400c811b0285056638189b7003a068c18e8299138e0dac37e89cd02d20b5c874897b133a05644e1429985321bfc4e5429987f20daa149c6cf0905068e1498b3f03462d3c14c8e9916950a664d7829914e2026c1498b3f09aa05a42f38a19046a170c5a14299834611445a741a3935e0a4c59f84d5088a2ae40d18a7118d61d0c3a781690be628620d1c445157213541498b3f053228642f986ff0ea22d2c39e84df0862177c28086330b16024c2b78085034625642148604888b1bf45a68293167e13540cc8afb25721d0c3a78169143248545a1429982d21352149c29309aa1c245a6872d15f626bc2228a7124820a62222c23101360ccc10342998e1a2d2a149c703169d01c62228030801700140d981b100160f7427884791f55002e0d881b30a22437c00284f1001613f4038847f096e141a038c00b09e213f4149819301fe0ad433e807105321e2c39e850709a6138426e8c41053e0b5416c82f0853f09cc77b8b1680e30a7c005807109c213745a78b45093a1c0c5a682db167d01c627884fd0a0d002e149829f00e213c40c980ff056a002c33e847b0922145c50c929f0ea21cf4283817509c22d145f58b4e8a2f0ad414c878b0f1e1cf43ab929f0a0e138426e8a3717d628b2149c29f00e213c40c980ff056a0a4c005867d12f6145c4d744918922135428bc4f7194e44c2149c4f10526001427e89b70a0e138438189ce852705a41b540e18a0e0012005c0ff056a0464070847f09d213e424884d5067e44c43a9878d052608ec0054511a1be0982278d201000a06cc0d883dd09e20a7c08e851109f60c8c0684511823a13ec1918ec702d212345d2870316d913c60d981b104c1000e0c181e70ebe1f94001406f80de163a26bc70317ad131690c87428987026c10341cb8c96191c29d4151866e04f43c981cb02a112f6392923a895b48e45b24497a1e643d2084c1070212286a244c6ff0e0a295a236d1f31f450eae37e8a46868f0d1c295436d8dbe06520e9c567242d006e00d8efb025e3c3a0d5c1ab03a6268a0ecc15301ca07621a2c7050e1a2dd2178c32505e22dda180d1ed24350bbe2cb86be85c70b8c7b6812d1c090b8e09781371b91037e0ea80df24850b862f082e0854f135c0758516852f04745a3814284f73dbc0968e0684c309841dd83b90742388a130c769077e0ea482d42498e1a2eba10ac5ed15b5081e18784c283b3054c07589e081f310dc21e80f8829319b47d84139953a05244ff813903b22a043818aab040e199c1698c8f0429081e2468a9683b305a41d54139810e0eac0a489ff027205a45404139953a04e43a1878914ee1a1419683ab02120a5c0ec8152827329dc196830f07562a741248aab0e5a054c3428109057a039414b8207028e1e3c06487410271092677b824901ca054a124cef701c62a740738a970cda319c10ac493151505261d582491502052410a815284930cfc1d5814902a61cb455582d7153a041c04384f1029e3d3413e80e3152e063c336811d05061b740dd8142842b0eac0ecc72d0e062aaa0a4c08702922a5c95a87430e9e07641b08a9c83b34ad43a184f90a4e03fc0828a770d22102424d8507085a2a2a0a4c08701ca052454e833f09ee07647a680531555076607f810508c21a4453b4149820e13c40a7808701ca0cfc7a682611555021e1b6808712f213ec0ec84dd0a0e08544c981490866124c4c641d9810e25e41b68169131613ec38181d91335085610a899b04920db4043897902d2262c27d81d9864607641b689910866126c4c64249842a266c043897906da05a44c5836d00a61c244cc421586da021c4bc81690e06262a0a4c14903b2262a0a4c08712f205a41b64087842a26640a4898b010e1c144cb42158292262c043899709ee0854124898d00f610ac24b89850dfe12b44cd424986da13e437f899b085a0c8a10ac9930292262c0438997042a1bfc4cd4215959e0b8a0a4c70d0292265a0ecc70d132d05261548087829e09ec0a4827b1326041c177836d131e076405387550ea61cec3998731049210c4043830113120d144c6408786da10c4177898f05a2021c0ae898d042a2562124c80d06d905260b5897913262664177824909e20c843e681f1130e2624153814886030dcc40685ab18fa13ec0b584bb0c9d0bbe4c8827b091a264a171c48d132109ee1fc836c84931bf44cd421f843e2aac37e8aa8843f1bfc3828aac83fb039428884fe83df0364840814682db2fe42e880750a9a0c840bb81570c9d051617181ee828709ec09b81351b5501b60428343060205140a1846d004601b410f806300de01ac01685bf05de13142658141002207f485b818901e605b45fc8591059e0b6c0dc858b0492122485990ae8493034401685bf0b1642cc33b824888bb041c0848a20849300b42df858b098a12f426581410a0e005422e83f3085a18740e38b13146609244e5459185de43a22c5c4310c6d153e2c58c368a4f1d3c94f4517857208ec329880489ff08ec07288be892f08bc24b44e78a92153c31b445b8d9e468a0fcc3d1007a0dea0a9c45b03f2284c27f8153165a07e4509845b09ce2cec27d8323085a124c589415383f2284c22d84e71676114453682311356026c28b830f09f60c8c210842d162601ec06c87390e7a43040a38153164d145e3848b3889ff05a458444e783f2)) (q (ReplayFast.packedGroup 6 0x1ccc27c8175101a10845d88267173d05b60868b1705e2009e08680ff000a0064013829f162e1404049816d14ca05dc76389590dfe177c0a94177821a001421886ff162505b604d8018804f03fc00c8313257203940a3802701362a3a013c6a103ae0c7c013880f0345009e00c831301fe03940a38c41094e4ad40ae82b9066e0414898873f0ea21d4c01387830f1a14ec27f81dd0a8245143e384a4821b04340b6800509c22e4c07e849d000a13845c980fd1d321c145d0416d821a057407f801902da1404049817717d631ac54386ff17420d8c2ef825682ef03f437e816d974a03fc00c90ad05be00142468ba9093a03f40cc83f915aa216c5d8410d803a006407f810d01c63bdc3e6815d03460cdc00284f71a7a1d543ab8733102205b427c843702ea10844068b9f1762029c2f6841d049a1bea0b6c01901fe04340718ef70f9a068c0ae8105063a04745d4868503120b5c5cf914121d22b52086c15d034600140b6811d0f9a034408681770313068c34280fd0d320afc16a8f7282db00147d886710cda03f427c880d03d9057600280ff0032057451b92b9141a3bdc0718beb145a05dc0b680fc82ef137433682d7031e422c36e828303760a5a0b6c15d0dfa28da0aec0ff0032057450687cd145a1f3c22889f882bb03fc00c831301ca051c228809b13f103fe002815d02da05a4506800501fe05b40b484e117261f3407e849d145905b607f83210e861d3c69e81f1034503fe0b080ff01fa1d0c3a781ed0dfa09fa0b0c169000903fe002815d0e861d3c07f836102da00143a1874f01fe0d840b48a3702d2058416b817714661b5450081a713f2062417941a780320c6c3a487750b82026c115417785ae49220b0c66d034d03fe07f80d102ee058400e81a282ef00140ae816d82d228320b0c00502d20fe4112874281ff1d0c3a780d101fe34f40d140ff803a1a4400287430e9e4a7c07f846103e505763a1874f02c205dc0ae836101a10576002816902ee05740b64177836e05843a1874f000a05a45678177145e069e2468a2c82ef00140b48321253e03fc5a3834105a205dc34781a6849312545d442258e9e08920b0c00502c2068c0ae87470f0a1d0c3a7801902d214ec3258075044b34f40b6ca330dfe28da0b0c00509f2093c0db82d10d221b5c36d854709be058426384cb086e05b43d941b781fa00140b4815d036e1c1451941b782ba13143828b9a82c30b4434886810db505761128161000a093c12480fd06b20b44218880d02ba1aac4ac87e3036d092637e82ba844b089415d86e501a21d0c3a78005091a0d84124422582c20c24168869104490c2615d82f18dfa03f20f9c4f905a21a4424181f30812132c10b42bb82c21cdc00287430e9e05a413fca37000a0d841fc8ba882c31d0c3a78005034609fc0b0809d02d234f451b416184fe068c11d80190626093c3a38785000a03f415d840105e209cc0b08ba485e303f413f81a3000a1d0c3c48e99086205a40ba8a370ba62ea213fc6e5034600143a1878907f20774068424982d228b20f6c70503d906b677a83911f15048e00f92151449035e00f83f908c5007e3818249064a035c3a7879f049209fc51b81ad151e08c419987fd056a048c56a801f173d048e124870d176216b400284310b16156c2ec912f0245035e124827f01ae28da14cc41f000909fe00284fb04921c345d8826b901a0012134c5df0b1506b6124870d069a06b41788521000909261248019000a1b9438683330d420274228872d04d20c2c58942498e1203f2113c6b90d861ab483c42178dae18a436d41ed8dfa2ec20a5c0fd0e121c141788a7b24822dca07ec14b01fa2dd20a5c019064e07b45d78227151a05a410b8bb30636136c5ce814b012609fc26f84310bbe162c20286330ade1a52113c21717660c6c26d832701362e740b4814b946a13140a5421783da3a645d741ed864e1bfc5d98169146a0cfc2288a8d046a006404d85c3173903f600c832704920c949208a8d0462026c199834d042e081c58a40d58e5a0274135816b249a0274396825f0cce00640298299062229ec5b78b730fae0bb418482e90b7e13ec191809b046a10840a381ef0e861d2403b87890e761dd40ee80d503da08ac0d180a302fe2b0c16985f90342089c36b85a70b6e03f2188c0530032493404e83330e1a04e4185d0a509850a66072826b82a61c34580426995162a3404e8a8e82c3058403a42179a360bc2107c4b71f8105c627c821682b33cac37b8f2e8237391c2348e40813b001408584e10a0e13ec04e816a821710c400240a18dde333c0b8401982b226dc00c82990345006613587530f1a1d443c1836b0032273c03a864b01422734396810b04e6046c4bd89a5057208ec1c182690cfa0c444c6864f041d09ae08d897b0142273400c89cf1a7a2b9c0d14159a40e046e1b58169136e046c38689ca82370dac00c89cf0236271c2188276823700644e7836b0142273439689a502d226dc920808704620ccc185879f0f1207740d1826b091a2712050c0a10e0a272a050c11b12f605640d180a10533006439b89ce82b300644e784b91a36269208dc36b02d2028638489b680331bfc4e586fd139a05644d28299138e1c0c4db836b02d225ec1b081070ea61e3424681dd138a068c1688359086220340ae86ab12b20de40088e6b0142) (ReplayFast.packedGroup 6 0x3ec7d491771e91016e1cf83d31f460e9c7cd86c9079e3e741e48f9f0ac244e41cf83d31f460f247cf85610fb6452419c805f00c2016c7a48f931d7244040d08764874f0ea4782839f07923e7c1e983a701f619141cf83c91f3e06c47c9806107a63e8c2b083390f721f841e791391f3903ee232846901f50ea61cf83d31f460f247cf8561079e3e743d387bf0fba191489c43a7873e0f247cf833505120f4c7d1856103623e4c03083a3a26e0ce207dc0fb1e910cd62338469066a3ea21cfc39f1f3e0aec7d181bd05860e7c7cf82bb1f460a8404682831f3a00f41f881f909c63e6c1d18fa907ce0f0c66482251a1a11ec1d2c12f1e910e8e33e8467044a450c24243a189f234321cfd23b00d215cc7d1831123663e721cec1d302550c9630f8324873711a488e8f48867b083c22a433585463d2214ec169016d0a2e2b182910d4a18ec34387f92466017213ac05d05224752106c29d04e1082e13a820b041a08247ab420b9d4a082c75942759ea63d941098ea684b7054c07187b08457139c85841cd9c1209dc703413b8dba1b6c1cb8634809b0a2c8ed804d0b6e0e5c62e407980f204ec1d58a48827701e4523839d144e3a641cd407984b629141ce8a2705b612641cf8a4906422fe40d783ef0b7e283c501833d0bde08bc4be813b062611444fd809b045607343b8833504ea2874253834100f10e7e12d86ff1489096e04e8a4909320e74513897d0636136c2d682db08620fe42908635148227ec2f58c6b0e861d34405880909de096c50e439d8e12291c3868a45013a1c0c524439b8e0a291203cc80b0ef201e43c94399885a44ca1cbc63d0aed0e3e184823f17050e1638189f487073c042348f3087033a1c2348e5e86ff11ac72e43799cb611a473a436f9ff60a0c801436b85763fda1accfcd05063f2a1a6c3970b0d0d261cb914a868b0e5c2524339872e0e12193c39707010c961cb850880330ed400c431187660062185c42300310c26251801885e710ac00c42f18762006216fc3bb00310b0e2498018857f0ea400c42bb874e0062154c3a500310a861d08018853f0e7c00c4297873a0062141c39b003109fe1cc801884f70efc00c4277877200620e9c61708d9016602c81d28163149405841f98a9207e2139d1b91d22063a133c0130cc1099600b917c84c3090c56780d084af2cdc753424d875a0062124c41d095e10620bbc17704f509068c884370cd108fe24d801884731f1415086ec844b090c92d80d0842b1a24296420388d2119c7b441fd9ebe11ac80541f589be07fc8af840483e7036c2d881f305b64acc38d83a283e707cc21680d483e7036c89380730db60b440b4811880f701ec00c41ed895211ba0efc37f003107761f58d0c83b73dc40968e08838f076c35482031be106ee6d78db7018e365a0dbce9d02523aa20cec013000e03ce0798143833a04bc0a141a781ce2e0a0d1c5ef042906760a18129025a36c205ac12d016a3dda0bbc13702ed06666de81291ba1063e2f183df003106263868a2a82ff2f4c07389f282ef04bc6e5416d825e37420a5c0010206051e1f38d0c82470d2c8798497071e0a1c81d410d81ca039c53340d781ae3fd207fc4fb000903f622380fd1cd2078c74540fd83c207947dd40d79cfe033481940d587ba098400c408589ce0dea013c1c70031007e04784488033009c00f80d516e6006458080850f9a1bfc5bb40d5803e009c2ee84628033009c00f846301fe2ddc06a801909f6035c1a28b7281af007c013880d08c50066013801f16d6009c00f801901fe2ddc06b864b010a0354512836f14f6026c07e831308c6048c3a887570e7a20440a386a301c617b49028b73097e203207fc0d70c960214013801f08c600645b586ff16e6203425f84fb240a048c071906e81af009c00f80d716ee1b7c231808509ba03fc0a084fb021a10dc268816d02962c020b6c6710dea0fb417d414b810a03fc086801f004e118c06b8b7702ba068c06a801901ca14ec3c39085050a052a0aec11704aa0d2415b8afc821b007c01380d716ee035407e849516dd03fe00f8027010a035c5bb80d5144a03f4231801908a229ec5b583170136048c3a8873d028e038c06f8b6f0cfe45043828ac316e610c42ed84e481bf13e421b819c81ab007c013846301aa021206bc01909b60c6c013801f08c61bfc5b98b6b101a10c427d81230ea21cf440085010dd2024c3934085804e007c5b68085091a2dba042c08501fa007c013849d16d9029686580f6810b0294013801f010a289400c8b6d09b2118c396809d04ee2c042c0845116e6108418987430e921d1c53d8b6b0d3a08d440587e90f0a026c27985ed014609540d183390a7607f411d86fb0c96172433e81df047e1b4a052c01f004e2ddc37f80d716e5021601382a88083177c2188fc2804f00140b48027021a03fc00c804104e60a142288a87256a2992020c027159e03f408680ff00323a642288041010a03943828b12810b00641428495151101060028bf90b7e1b7c27c817507d200b46864027821a057407f80050032009c07e816d06264ae495a80e505862e940a38093050a2a3c18f80a515aa0d0c0e790c9010a07ec0bf81f5047209943c081510346092402084f921e6037a052c0ff003205b495c8c41256a2e9425384ab004e03f40ae8005014a090424a87551752)))) (q (q (q (ReplayFast.packedGroup 6 0x8bc53040ab9c5209fc718408b85760a0c82a40558aaa2b241178b94803f137421b9243003e134201fc67f095900a671582831c3d00960128e91004a00fc0148309001641dc02a8015015615cc87a8007196e37cc2a1803521be379483b8dc300263f9c04580cb1c02036c8d28dfe819737946cd86cf217218b46fe8221042610c41a8408b815615cc87a8007196e37cc2a1803521be379483b8dc3180630042a38dff0882032c06d808b1c01036e22082910ad609b43f987bf06e1032e6fd86af1b12079c54c8659171e0a4a055c57321ea001c65b90770155022e1f583f523b9015601290df20ee00fc7f38029061210dc045801901962bf4204846101b60fcc7ae8ecf1f963ffc22c82910da2015206dc46103fe454c06d83930da2097c217812d1c89036e00581e7025a3d8a065c309004a00a401f808b20ee1b3c23b80ab0a920fcc22d819f03fe20340a3854f072502ae00c812d1eb9022e83b8c011806017c23b81470d9e10dc86e8d0d0a8e18f41f182ef2171017e2308004807f00c401f405b82ea001202ac3290902127c055834706a100fe74880248063001427c8faa805300942b98309001600a401f83fb006100fe01f82df049a37ca01fcdf700323fe2018c2870c1100a62a285730c5e16cc16c82db0d9e1b4401480191fce0fc41fb8ecf017a39ca015cfb1000900a62b98e01005211942358d151b8500a66ff863b000a15cc2a2819f0b7e00b41f883e91be6090c87a83a1088213ac0188dae804b00ac01282bf050637cc1f88025057e00ac1418df307e63624184800b1bf607fc01486cf0da2380402a8dfe80530afc1418df307e636240f38549024237f42b2802921722aa42d98e010aea119c6f2818300c21d6c30091491aba066a014c43107250096015800b02e637d400c8ff707e639d401f86cf0ae20a0409081b3200a03f480381831f9a14f42da875b0ace00a401282890c721a5a01fc0191fee0c241f8900b00323fdc1f98e750016401401f86d12012015631d86e70a7a060c3b087ef047e195201fd00b02421bdc803402b805637dc15f900080570a8416f8df48017003c184800f0b2600fc0058dd7026e3e6c0998f05001e00ac7d183db0d7a057a015c00b1bae04dc7cd812d1e9200ac1478fa6807f002c6eb812d1e9204cc78280db026e3e6c01f8fa908fa0a8c930403f8d5a003a015c6b9001f002c6eb800f025a3d22007c00b1bae04cc09b8f051f36003c02a803e801f002c6eb805b1f3e00ac7ce800f1f4611942338fa90ae21b3c7a78fa718321eb43f783350d3618e429f824f023d015602d8f9f001e3e8c0d98f930ada002c6eb805500563e7400c83390f6a1edc3df87c918320d147d3843f04f213aa01fc00b1bae016c7cf800f1f4606cc7c9802b1f3a00641e18cc9007e39940058dd70ada036c02a80bd1d72056c61a90d908ca0a241d1405b8016375c0158f9d0032003c7d183c3199201cc1e3808d026604dc7828f9b007e032c732403f81b600fc22f8023011609c410691a88057003c7d1800b1bae00ac0058dd7001e3e8c1e6808d019603140e98e6480570afc83b8f9e801f003c0058dd704f60dcc099866f1e09003e0058dd704f63e74007802b0a6e44e48618348801f16140058dd704f60f6c2af91271f51002e1cf805f078a3e7c1e88fa30ac2016c046800b1e0a04a47a4812b0f721f84192839f00be0f44322400b81f60e7c02f83d11f46002c35e86b11f4e474c7d4400b80be00f4005917d00160e7c02f83c51f3e0f447d18561001e016c0468f4918761edc3e48345087e03da0afd1d31f4d002e07d839f00be0f147cf83d11f46158402d808d04f23e9c29a800b1e9230ec3dc87e10c3e0d32005c0fb04f23e9c1cf805f078a3e7c1e88fa30ac2003c02d800b1f26018419c87b90fc21f4a07dc39f00be0f147cf83d11f4615840078f9b025e1b2409a8f491e0a04ac06d87b70f920d1421f915a80bf0e7c02f80fb07961912095c00f00b602341cf83270672103c20680611d723e947c9821b220103ee1cf805b07aa3e7c02f8259036a3e6c3fd8f9280bf3e74007805b073e017c73280fb1f3e057c10287b70f920d1421f84431e0a46c412c812a840b003c02d808d073e30ec1938f49081e074e81c8eb882bf0e7c02d8f9d00be399407d83d51f3e15b40da8f9281f70e7c1e58fa301f6158c2af8f931f5206c4893812b874a3e6a07dc39f07963e8c007920b22723c143ef87c9068a10fc22091b101ee3e9c7a48279231d017e7ce805b011a0e7c02f83cb1f463d443df87dd0649017e02f8eb9073e003c02d8f9f07aa09640da8f9b1f2601842b683390f7648cc3f88c1d058e0a2410287f71e91017e02d808d0126461a007c1d300b6017c7cd80fb1e92002c7c9846502be04ac0078f9f0ace01bc7d241d381f63d241cf805f1f36016c232815f078a3e7c19a8486801f125402d846502be02341cf8f9d001e39940958f9f079601bc1ce8fa28257017c7cd805b073e0df412c400f892a03ec7a4805f1f36016c232815f001e3c140de920b1f4503ee1cf84691f3e0f2c1e28fb700b61194259405f80b611940af808d073e017c7cf83cb078a01bc7d18f9d1f4a074c36481350aba04ac7828e65001e3d2425d8fb680bf016c232839b02bd016e1cf83d307923e7c1d38f9b026a3c1402d846708d2) (ReplayFast.packedGroup 6 0x8347fb415186360ae411d815125710a7610680191be90a366e980c7019a3ad49458e6284ff09ec80140c58912294c37e8a54818709fc06180c51e2909fe74f80cf1d3509c68b592a7077908de03d82f3046a26e418b809b046e07bc5c281ab035e09c213ec07b0f5d09c63828b82846f434c280422d845a08dc57b41a383461b62010c229004216ca12ec2df054209347094229809e42e2101c8070dd107f62468078838f0c7440741bfa15247da09dc4b1027505460a88742832707946c3416985c22e3a065c33f04f902d610181fc81570f9c023844d196d022681080191c15015680e80191c0d013e2a582a900aa023402785490a8a151c2d185a90b4e14c40028ccf016a06d486f808901560aac3af87e50dce032c30e81e317d2171455586bb0b6a1abc0e3828d04e1032e1648ff8816b015402782a90a9615142a385a30b52169c2898ccf0ad2065484e821f07fa0b12044c08d04fe02ac834901d204e0a7c7034055809e152c2a485450a8e168c2d485a70a62015404480cb016a01ec6f48ded1bce37ac0c98dd4816b10d486f80b5053a3fdc70980c31dc5032e2d185a9086a15142a38ccf00aa013c2a585490b4e144c0da923b06b2032c7e98fdb1fba1874363909681970a0c0df40898a2616a414380550b46013c2a485450a8e169c114843509be0224667825d053a06d40318fcb1fa63f6c065834f0c3a1b1c0b48b94853b0afc1a3820c84bb406c8228fd720821b1c8d681b50dce0a4c7fb860d17d108a628985a9050e0154027854b0a9215142a38531050602d40da81bf9faa3e5c7f18fe103271b9c25040b5803206fc14184411bb23fbc702408fa00e0a0c7fe40558326168c2d48435009e169c8418055016a17fc14e4089811e022420340b58b52169c2d184350a8a151c19240558b4e16a42d180550326013c2898569210610d42a28547199e064c2a48513247608840ca8169016a060436386c483af005c8a14035806a0dc20dfc1bf1c3a0a0c71441bf857e006482241819fd20a0c7f540b59d9e0a0c76840558b4616a4027854b0a8a151c2d38055086a333c0c981bf2106065421a909d02d21cbc5d682210169032e8b490f7080d02d60658af504522aa202ac1930b4616a421a85a7014602d40c086c502d201520c0c04f0a8a168c2d382f103a643a40c540b5832602d40c080a30b52013c2d184350a8a151c66781d722de0bc40e990e90c3a2aac38a8a8083af082405181930a961514110861d14be2bdc84e8715158d060605185a30b5210d40c081d6816b144c2d48193009e152c0df923b0b4610d42a485450a8e14c405a85a304ba075e11a81d7065605a40b3425d8146168c0c0d0b1044104060e990e8816b082405a90570506419a05ac0b5208240847da8c1d04ba060205ac28308823eec815825d0711016637f8bd6809f16a42d185470a8a152c0de81b302020bbc05a804f20ee016213ac56b04e9016628a85310032377c6f58dcf1c7a00d422083710f52180402c805d1c76205402b404f865206f42a585450a8e168c2d38345000a333c30e804f1bc243c419c404f8652187405a82ef036606f42a38531009e078c3ad875f0c021f9428585c70a1e04fc3738dec816b02d40808fe7065206f42a285470b46169c1a28da51b520014667861d1ad60ce21a2c2ef0b520062177c0b502023f9c19481bd0a9215142a385a30b4e00141a382ef01863ba2177c0b50b460ca40808fe70b4e00142a385450a9206f41a38ccf01860d147754101800a040419481bd0a9215142a385a30b4e333c1a382ef208a0d148204347999e387470c83458c3a1b9c19cc6b917d10bbe2d482be820316a400c8329037a152c2a285470a620bbc6ec8e291c4a00d408042ef8b520a0a030c061070d02d62a582a9037a152413f808d065206cc2a285470b5214c405a82ef067238bc080c10108821d8a19cc019016b0cd48258e151fb204040f1875b0c0249f482691a71dca04fc2b5823f20a21d9c05a4335866a385415f903c866b00641418e2085570aac8254329837a152c2d48024864f079c6c44325999e0652181d1dd24790bc60e9861285df006471842c99bee0a7c80042c780323692155d05d053e38ba154c5a905e6168c2a285470b52169c154830b0dfa2f12154c005199e0c2c5e342639e62098c82f42a3a24e480415541898e0a0622055c0ab20be38c414f904e8527410c15f8e1a851f0a3c15d827b1c490a3e71a82bf20c50a261448e19062238d2144c01904f6414a140c2811c4a0a0c70c428180320afc820427f811a360c01a8e14815702ac82282a91c3902ae17880aa807f00fc1f04279a0663844154902e84e3383481882a92059097e4f280e504b32cac07389ac821b043404341a7834e26fa05dc0bb0ece0b2210dc19b1939084e2db8396821f0f9c22640b185a6143405881a1021e1dec2fe859b0aa1083615f82831be508161b7831106d5074e17491ee833710cc002417589e6029c872921482e7051c063815f860611ac2338f80828f051c23584671d59051e77884691d6904ce77684691d5d048671c83111c3d032609080c302420afc0648e468243048405f812b9b420a0c6cf41219b160a0c6c6411f9c660a8471540fd81fa3b8c1888eee81fb0a0c15d8ee681f7006415f827b1dc643f477340db857e09ec77740cb846a)) (q (ReplayFast.packedGroup 6 0x17a00cc08904f6006469c4089982a0c44604402387c60f9403e838b0045000618f81cf03f6000486485bf068609bc71f40578eb204741238d7a80a31bfc5e4402f83560764119810c805b00b415f8050805b0144016802f05be4172028c02d005e38941508e2e805f01ec004c02d1c4a0a04147802f00121a8436886cf1c7a015c028863b020632dc6ef804700e236ea004c02d0502042c170828f07e6364c712822900ae01446fd8467196e089400480bf0736433c6d240518672015c0ea8467044900be705802d051e0a0460d8051026a36ec17880aa805b00b41b482890ae60a1c01682c7005e00646c980bf1bf500d611d8121080d00be016857301ae3a440178325003241dc6e790df06d2014408583eb0476477402b80350372022201acdeb052215ac1b48ddf0a86049471e826d08821fcc3df8034824b1b44044c12f011100be126802e81af006460d402f803238ba016c02d01ae00bc096813121be3f94170805105be41ac1f3808b00ae04948fd822508d63e32092c56b00a20d1426884731f1a0a4402e876b0f3204941368f3f213e41d2098c12d005a035c0288e9121fa001c65b838707ce016a096c02d20a641dc7bd812d005d04861a2821507c6169c03e411f868a077485440d79ada34fc2a4819e805f00b470c8e3505c2152460d80511d2243f41a2800706f60e1c1f380e0805b014413d8e19183609dc717802f1c7a427c6dd82e107ce022c02b802d068a134423981291b9d00be13b8e2f18360144017805701170b841f38302805f09dc7178c1b00a20b841f390df1bd600b4232834509a211cc1458dce805b08948fd846b1b9d00a61618029005a00bc08f90650542022c06b906c823f0aec1888277208e418406bc03d07e20204032848501a20bbc112402f805e38ac15d8e38805f0afc13d9064805b01ec014830901ae0d14016802f1c720484612814b07e20fcc6f190df00ae365429e81831bde1d742b184ce805b035c014823f00d2148c1d891ed010247dc004803b023e07fc094813504f206c415a802d0602015c201810b245e433c11083b5176a2a5c57080a903ca3b52016c0d70052148c03491f703fe04a415a8473068a16fc098802d04161b7c17784d107d2038215acf8f06223dfa105c523005201a48fb81ff026a09e41d8820a84f300a41e38311206d082e11f838f05b2097c38181aa83ff3d0c1888f2e8263035c1d88309047e04c40b081fe8263437c09841ff80f20ad416a82cf05b62ca45ab89e301ca2bca098c069005204c209bc2db0db5047e74983111d09035e8dc82c301a2090c1a78029005e0fc4090402f805e41b413d8e32805f09dc16f8e38805300bc01480d6805f047c039802f00be3a42017c11f00e615cc003804f005e0dec1e48e1f1ba60934094812f1c663704708810b09d60b6411d411f823e43f4014c1b9005e00941708309047e0b0c03d8c271c56309401482a11c66042c1f883f307ce015c11281ff1b2a0e1c0f280ed15320b6c53e411fa1fa035e06b82bf026e40ba06bc02f01ae0bc417082c3184e30947088029026a0fc41f38dc1044a34341d740d784f204dc08f402f837a06d401780d722c20f2a06bc309047e0b0c032806900c6121419a80d10486035c3728e99064243a409785d70172082a017c1b5037a0b84184823f0586042c8b083cb00ca018c24280d1048608943728451064243a42eb835f221e00ba1e5c08123ee00f41e38283205e04d479b43c9803204b483b8f7e878f409409781351efe48ac79740dd886e03721e1c49516f90eee0bb82a105c50e3e184823f09ae0e3a1dcc05b1d210ed61dd83b507710056106907700290efe3a586150cb50ef6141902287770eec1da900e87770ed430a9072877318843079012876b182c30e861920210ece28985a7047509fe1d982bf04fd0ece6fa82bb1bf10a4e30e86150502438414943a58c2a0a4e1d28283052504f62978aeb149a2a7c5978b5b0ea204f42bd43a38e0a2df214bc29707450b161628ffb003237e219ec08100ca0cf21d8c34506721a0a19ac0d108a20ff212ec25d06690e9614980191c4d0a5e14b8283203d0a5e1be829707490e8e814831120350e861d1827707410e8e1d182a1049a40fa1d1c3a320910eb61d6828306223cca1d6cf2905763c9a1d5cf1d05063c7a1d4ca81013626f21d3c34501c10e9615d901a87470a0c82d43a185760c4481e407f868a08ec114807e873f10dc86a405580aa093416f8e02873b0b84070439b847608a42cc42c987360a84164439ba03a0a0c8134005a19a00121ccd0ed00090cf619e800480830104002404d809a00121c9c45500090e261cc8004870f0e84002401f803e00120f9c1f3000907d60fa800482930524002437187f2001206fc0df000905960b2800484d309a4002420f841e00120b8c17100090dbe763800480a7014c0024323864600121b5c73500090d66212800483ab075400242fb85f6001203ac07500090d468af8004869f2fe40024349a48200121a3c7f500090d1627c8004867313740024329885a0012192c50500090bc6281800485df138400242e189be0012164c24d20350b1613d83111be507a62b981e88447123c002421d843a088c8588410855743fc8f842a99e5204a47bc429f80d2163a013c3db004d0a7633681128477013c2d9420d853a) (ReplayFast.packedGroup 6 0x2061878080817b003c5bd40a585e60c2c5e2408f836e04d40978e96811304240449083025a0b0c1b280d1011e11441af4089819a04240da81bd03ae166c044800d01a21cbc0a381010065022608486cb058603ea02cc1d50205001606a8325004e075411183f10876001436d80590142154c11c4059800a1b6c01380d503aa088c21d8c49047a1b6c08590b5047e0162002c02701aa088c26491f1023e0bc4192810b000a022405281250da5029616a819481130014111843d099247c408f80d505e2009c0ea83250896444c3698227004e03541f8802d0252029406d8088814b009c06a83f1005a042c0bf861d04fd001601380d503aa0fc408f82f102961214192834f014a0014228816b02b6009c06a83f1005a0fcc09480bd004e03541f8802d07e637746c8808903ce0432094c0d50216186413d81d90111049616c844a823f049415d811e824b305415f8d4c823f09ec6064109804e0424161824301a20c840f88583075a04a40cf82bb05060aa2084c02723ee099c85487cd02070b0c06840998312294c384809881f7090c03a80d081eb03d40f1832681eb064c00540db857e3cca063c3290061030e37f8bb88117040c84f8124810b090c74c80d081030c6c5cb406787ae0972031c0c3037501861c289bc808300cc07d812a806700cc37f832a80730424781400f808200e4085800f05c20dcc1d380611d32034424686fd1771018608582e1074e003c350870907862de2020c03902160b841358041074e13041a3801124e216bc1ea829f0c6900e6184800f821600e4007837100c23a443ff863480c300e41b880550b5a042c030836f01fe0ddc0b582db02750186085800f01aa00f40424055801e042c13985ad0741011e85480c68073276402a804700721d44072873d16421f345e48c6b0a0203d4549403980722df402387510e7a3bdc74c8bc8808f042c02a805b177a011c1b08a3c80ab00e45be8bb700aa011c85687430e9e018451e8c3102c61b12030ca3d1a7a2d5202ac03916fa0c6c18b8bc915260bbc14d4047807205845be40398e062f241a48a93066608c44ec809b040e346c5904035835e03da010c021028600d401c82f1008e076c13d8311180a301c0878e02808f00e40a1807b0216301460380ab1c060a0c7028e910ae60e1c090839a807305dc1dd82df0772073201ac021028600d40bb805505be09dc0238cb71c1100d6010814305e200d401c82e3057e0a0c6028c070156380a01cc143215243fa01ac1430586076c15d827b062238146e28c05180e380c86f808b213e379c014828b1c1d008601a82c3061200f49138021007a020403381c102060b841d880d1044a11443e685ba804300f4040806703f2013c1d88261048603440b081011d3211443e68021027900d601a8311050600e409480db22c23db201cc03505060c4411f82c3061200e403491f722c23c8201cc297075647dc0da80631faa060476d82090072090c06881010b9900e61d890a8806b0b0c7b58d211a3e04a478e803923ee489c03480671db20b2414b901b1fa6042c192856d030204fc3b687b900c2104c1de907f0ade089408f803482e7058408e416d82c2461483b9143023a0d14135807b230a02dc2cf8cb7077e0cac095413385ea1c7a08dc16d1c1903361618242818f43640c74045808a19ea02ec51f082e0852022d0df0a62144c2a6855321ea00b403984eb008a0664075860b1b72370402e8dac818341dc10a838c817f10dc00cc07f003102660c48a2880e302641ad8a4c809b136c101400f801e01c4168912d23b61534026409d816a0dba04acea1026a3b7a046c33f05620d82038c29902d501be19691e8801f0dc40e281b100de188c13580ff098216ac0cd806f09760dd41b982e1013a0344896821b0276025413483fb1f3218e416c83ff001e182406083c500e20e04063811a80e302fc0668132801f086c2d5819b0976027406886a10c0e43e41aa8ea32226003c0b9846900e203340bd808d04c63f7c0f0818680e33a3473480711ca105ce3508173019a398472c80711c9505ce3508383011a01c47c4400f8d42003c2c6812900e23d9a060c609078a0c641bc80c104ad02d607f816a80df077404e80d1033644b41fd821b02e601bc0af80b5019a0794233837e83cb398c2348e8e82e718241e2817283bb16ac0cd8414838b0dc414c811c836316ac0cd81b103ba07940e280d483cb066c107809d078a088c17080d101c203fc08e80b702e705cc05a41dd8b56066c1ea81c5838a15e410d41878a72061c882834c838b16ac0cd864c836316ac0cd81b10d1a19320d8d19d0435036e0948f70817b0afc13d80db017a3a220cfcf8306223dd20c7c34505c9060e1898b2282f7416c2348f8480bb157c2c4915100b903ae0ec80eb0e3206aa098c6ff16fd04b60da872f0441041622e8b59020a292a092c0f722b60c7412240ef8daa02da075c259049e03ac12f40bb891a2f52044cdb9057636d2022cdc70622373200cc18f06520064013839f01120bec21b8339068a02ec1f482670089035e0b382c4808b0e7c01390f50afa017c8be804505f60bdc1a790df02d6057416e81c48177134436f82f704ce43d2044c2fb0cc610dc19c918d01de146c07883450652042c341807f004e437c011801909a21b8c157836d02c205ec1c580bb21b2))) (q (q (ReplayFast.packedGroup 6 0x9a45b48a7918d626d2017c001016a042c1a28251059e07c400e813305d60b0c2d7836b0c6a12c417e8a6b0b75005605a810b068a156c37580550b5a04dc886822b042500061788001002a00bc1614001802a01240008045091a06bc0614001816a005402482d7000203fc161804d020e029c02780ef1d5d013e1a280b501fe0e440f9862a8093013400a8049009a0d843a8873d00c6013c06592b91631013607f81fc8093000400a84e9242a041c053833f0ea21d5439e8733009219f4046848d0bda27840a9805f060e2f52024c0610dee0122000c01500b20b0c2138001005e12344f0402f816a03fc26084bf06b24a4c1c4829d0226099c1ca8e6b0cbe45a42ea853305b609c486282510351000602c80150586109c02692150ea21cf425f8001053a00bc18981528003016405a80150586109c02692150ea21cf419f80a7068a041c07f84e900be02ec06592b91e9a1404635815301c6024c09c82d7000202dc05c8ae10bea025202fc34508a206bc09c81d90509013607f81fd01fe260405a84c1097e2b3c1ac829d022629542df8153062a192c0264059802a02d407f804500b201a4567805e80d303fc02c81fc80bf1bfc51f405980b2017c031c48d13a1017e05a8acf0dfe276a02cc0b506c21d4439e82f3097e1bfc0278acf005e0a740c1404f86c21d4439e848d177211440d78a9106ba2c62022c0ff1476275c08383610ea21cf4022848d1769011607f8a3b067e02d427484b5097e2b3c5e392b904b63d3200ac01501fe01143828a3d13b20d843a8873d058612345db804f16421f34028404f862600ba022c345021900561a2804f002a19f434c8495016a03fc529808d02c6068a00ac04f01fe016402f82c3016a0d1407f9215020e0cfc3a887530e7a1cc40318007011a01142068153002a125477089f280c70d1401f867f008a27cc0a98313256a00bc5e94059809e03fc02c849514a6041c05386f700c30d1407f81ac80b3013c07f805900bf12545294059868a0cfc0468175007e19fc255804513e63b840a9404f85860d1407f84270bda013c90a80a7011a1d5433e873304920df40af83910b49013e1a280b501fe12d402c9095009e12542468489130601e403a832101061f347d9857d142a0f5407284571e7101661a280b501fe01640039071008a42cc85884890e0a123450a834f00ea260c03c80e50422115c79e4059868a03fc33f86851446260c0228a1501ca11ac02c801722fa3ce42338c111e6101661a28f8702be3c04133858e809f0d1428c404988ce0922022c01d016900c611a848a805f0ca42e54029832a27cc228926b1551005625381ec800f001c038801501a21c1474c8104802b001c24a8070800f1a6408e80071f163da4067828c800f1a641948028800b0054003800501aa0e8416d802f05a6027401e837b0faa0742017c015000e001406a83a1007a0cf2002c007002a001416d82d9005e001416d82c304860ec411f810b007a0dec14a8024805f0b0c12183b1021600bc38681bf03560eb2017c2c304860ec40df81d90759001616d80cd000e005401383f1000a042c018802e800b001c00a80a10d9a0012018c007002a009c1f3811f00b21b3416180fb070e1b8c28e402f847e0092015c345015a05bc059872a80470b2c3868060800f001c060401385860892003c0070061002e86f82e905da06140e94007868a042c02e82d905b6005400385230762487c91d8069081647dc36985130cf61144005802f00260c440ac40139e821bdc7a1400b801606ac38681d880173c441888f16800701a48fb840b07621ca408582e1068a11cc3b284d1097a0fa40b383b50016076478d8f171c9e000c78c4007868a0b6c0b5872900ba0b4c00a80070ece01cc2398765022248bc87a8513002601ec014819702160d1417090df09a20f9c01180e901ad004e039865c800f00541a282db02d60b6400986d309da120c02f844f00560c14003922f00f600a437b81988057437c08582db002a02e401580d706a2070a015c0150da6042c1a2805d05b20b6c350845100f60112009c34502160b8416d816b0e52017400a86cd0d1a0adc87a802b23ca004c00383e707d2008c1a58559031a035a015d1dd02d60be48f2402580921c340554015818216b416c82db037a1b3c1a2801500b605c40b5832302b603dc0758062802b1b440de82db0372013c2d6859b055e01ec394802500561b3c00a802881571bfc5c240158da20bec23285ad05b206cc0de86a1002a03dc0ec8dad1b7e36cc31d828304ea36d483b8daa80570d141f980ab064a00ac1f883e703ea1bb4016861d01ea4a42012c1b90049030616d80cc802b06f416d8607068a005407c907f074a15cc06081e90aa2059a07cc61d005900561a286cf041a41dc87e8483000e005416c80f8812f181c16280270c42187430a807b005a025c71b407d86ae0c841b1812900fa0c94178810b076605840da859b02561a0c91d8ab10cf61b5c348929906ae0c840b0810b0e5e0404047c033011d04ae125808882530be430d407d864a0bc4871813302160ecc0b083e707e21344094872f036a07e42cd8101087201f405c85bc8253438c19282f101560fc41a783e709a20c9417890e30286040c0a5843708ea0edc10b412581c60522086cbc5092a2eea06ecd9d026a365a06dc0dd0725) (ReplayFast.packedGroup 6 0xec45c78037016200942df8045054e0152007c03309b60d2c12a8091002601541ec823f004a10dc078800f03960112005c1cf000a0b8406980930afe048c0d28061004e15442638437001500c6004801500f600140038243017a00d402480730152007405b801f82b6194408d401d80f6369c00cc3b10119005e00392b917d63bdc04581250049003600480070261002600b80d1003a0024006805d0072058403e80a718621d4439e80c718d62fac95c803f009a011421b83b100fe0d9a004c01f001201c402886ff011e27da004c14f00320cec3088009018e022427b827c803300c400c8031066e002421380a709ea031c13e4009846a00240388031863e07c417f40098012007e0b0807c801308bc004801997922b6c1a186d5164205444ec40098c2a08bc30e862519ae029c27a87510eaa1cf4399841b0956031c03d8031188208fc00f805b076200641f8800880631bfc4fb401d80d6005e00b824300621c3400e4031818e0224228806d137e2a0c03d8317013607bc07180df034d0076063808908a201b40188047007e01ec186801d01b2026c01c401d808e031c39c873b0e7a1e94037805f02ba013400e84d9007100c6018800d008e012c27a80a706621144063806d011209f2018c451018e02240368085067e00c427a80a704f900c638683a2802f0bbc0b0801708420e9c228809500b1005e0b08017001a016401c804b014e48543aa8451018e1cec01f807b0136034a00bc16108a20254063845102c20d3c2df8017006227644c18087067e13dc053823504f900c6018823f153100c604d8317046a0274018809900f102765db809980f6039c0f74031846a0c5c04d8031028a0aca04acbbd13d2293454f808f867e00c2027ca7d046e013a046c23f0049022e58686ff008901a602486ff1595015e386870300ad010e381806880530f3c3ce40278446009c0ab83e30085007600e8028804b00740124081803a0202044c01d0149021600e8098810700741d4407f803a01fa000c001064501f600e80c480ef007410e407580020902039c01d02f101c600e821e80db00740c5406b803a0652034c01d0459019e00e80ec80cb00748704063800210a2011c01d004501860008ab080bf00745b2405d803a2fa202cc01d17b9015e00e8b6680ab00745a0404f803a2e02026c01d17a5012e00e8a52809300745634047803a2e52022c01d02a5010e00084d080830074555403f803a2aa201cc01d13e500d600e80b8806700745cb402f8002038200fc00716521b545714019803a10dc1d88018802f00740008007076210dc02d8bf5017d005600081648027000429440118c0e0a4a007c33903ed002e0fa800a801b003c5e2400b85c2101a003c2db000200540068acf02c2001c0058173230a059494c800102ca02dc1b7810b006601ec000833917de2fb406e810f0b4245f2005c00102ca002c00680110cda10dc1d8819d031d0046000800d06de042c00383390dae1b742f48571001610dc0be82fb024202e41f887e6801700345678102800f058400a800721f21d94332800b0e5e1b54079400b800201b4266800d002a43142d88c8f0daa18f409481eb003e0cba003c001001a0ce400a800b218a323c003863d0bd2438c1cb8cfd1a2d002e0008011099a00341b7810b159e0ce41f78007001642c485f839900250046000800d06de042c19c801502e610dc00883b1000e438c0d282cc80230004006801502e613341b781f3073e05241e783cd0fc60722006c00102ca003400b85ad002206fc07b90a901160c740b090e90206166c2d690f5002a436406d8c6f0081009e00084c900860aba008c00d0b4e009c00a816102e604a401a8325007200bc00884cd017205b2017c015004e0034017816102e6169c8c2837b0cb604a401a8325007201cc03580c88073000408c855705560f8c0ab403580020e72017c06502c24a72013c001073a00340a1801702c201f41a18b63011d005e00680750d9600ba006c0010db6007400b834f06460fc4006868d0afa042200ec00104d5005e36d86dd002a058400b811d247a042484f81270285005e00a8161225e1b6c36e801725321cbc90f8393024e03f400e8033099a0ff200ec161171e03f412986d50065005e00b8143008e427c2388026802f461423e87d5004d005600080150d221b6c86282410002005434886db218a071c2d386d715ce19ec02e8ab0802b00040b0816505c203841358015237202241f88012802b00040b0801502ca050c0818acf0069005600081650002005c1a0805703ae007400a836f06f6019a00ac10b02c200540eb8391007e1d2c01c82c306c900fe05c80398342040200ec3410b4e1b7436d8553054a0a8c0134015803a0992003c3c107dd00061a28001016a001c39b80d0800f00541a2800101f6192c06880ff09d2001c5dd8a390072274c5a8833f02aa1c143a88bbd0f0606bc29d8b1a800f03fc1a2811d002a000407d80d109d2001c13081af05ce03dc01f8eb70d9a050c1788077008a292c5ac810502a60cfc15c873e808b109c2f68f38807f0004003834501a202d4017c64f0019001e00a83450002034405a80ff000e00fc0258353067e00c42288200802b0d140428001868a02d407f8001001e005401780070cfe1a1437b8a2306c2029c3a887550e7a1ccc0ef85af1d32)) (q (ReplayFast.packedGroup 4 0x1c12180150016114400281af00a603dc0b5872900021b7c32d801b07fa00a48a18117007600340018204801b0a5417791610b3601840b48026801700240038243002a0064004800b001e003400b861d002a0014170802f034a00b41f880650022025c65890fc801b002400a807b000a001c121800b00260034007803500d201cc054801f0039005e004801500f60b8401780070486002c009800d0046109c37f801721362a14682809b03de038c0738149046d005e0058009000e004c0068427001e1bfc00a807b00460504586819101ca07bc04d8a85011a002400a800505c2001c121843700c60082009c70d00170024003824300160054002807b0e5205ac00b80230146095402b832d057a004c15680250762301c1c383e30043147403a86da8027002c0048007048600540b580170146010c118834b00260454088865d00c21c0c02081cf21ae114c0a68076802f0014003801705820af4022821900ad005e00c807b1b3a056c010400b8012001c1218033017a0b8400a800500f60c2c39480310016003c0118083002e1d2439d80d30146004c08a823f0cba009421b85e9004d003e003816a80170024003816b0062002400382430e5202f400a830b00f6001401980230102005c3a4873b001e028c0ad80af0056002c0c7809f007a) (ReplayFast.packedGroup 1 0x8015061100060008015058500060048007002a002c22880010486014c11f804e8003002c2288009002a001c1218053000208fc03340018012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29043 : (runProg 6 (evenMask 217) (s29043,get4 s29043 0) p29043).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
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
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3935 := (m.poolC true [35] [16, 32] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [12] 0 0 (by decide))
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
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [12] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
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
  have Z6481 := (m.poolC false [23, 57] [12] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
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
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h8 h12 h44 h63 h64 h72 h76 h78 h80 h84 h88 h102 h103 h108 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s29043 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3874,(R Z7652 u88 88),(R u1 Z3 1)⟩,⟨(R Z1145 u88 88),Z5225,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u102 Z1972 102),(R Z5982 u88 88),(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨(R (R Z2837 u103 103) u127 127),(R Z6827 u88 88),(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z4322,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1356,Z5460,Z1356,Z1356⟩,⟨(R Z2237 u108 108),Z6156,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u63 Z3006 63),Z6992,(R u63 Z3006 63),(R u63 Z3006 63)⟩⟩,⟨⟨(R u12 Z513 12),Z4547,(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u93 Z1496 93),Z5598,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u64 (R u44 Z2452 44) 64),(R Z6458 u88 88),(R u64 (R u44 Z2452 44) 64),(R u64 (R u44 Z2452 44) 64)⟩,⟨(R u64 (R u63 Z3267 63) 64),Z7180,(R u64 (R u63 Z3267 63) 64),(R u64 (R u63 Z3267 63) 64)⟩⟩,⟨⟨(R Z905 u20 20),(R Z5069 u78 78),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1786,Z5734,Z1786,Z1786⟩,⟨(R u113 Z2617 113),Z6704,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3563,Z7362,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4142 u78 78),Z7692,(R u65 Z32 65)⟩,⟨(R Z1197 u88 88),Z5254,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2030,Z6018,Z2030,Z2030⟩,⟨(R u64 Z2858 64),Z6848,(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z4384,(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨Z1395,Z5497,Z1395,Z1395⟩,⟨(R u44 (R u12 Z2261 12) 44),Z6238,(R u44 (R u12 Z2261 12) 44),(R u44 (R u12 Z2261 12) 44)⟩,⟨Z3052,Z7049,Z3052,Z3052⟩⟩,⟨⟨(R Z563 u76 76),Z4583,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u93 Z1530 93),(R Z5629 u103 103),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2513 113),Z6496,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R u64 Z3283 64),Z7242,(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩,⟨⟨(R u84 Z967 84),(R Z5110 u78 78),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u44 Z1823 44),Z5770,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨Z2666,Z6739,Z2666,Z2666⟩,⟨Z3615,(R Z7504 u88 88),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4175 u78 78),Z7736,(R u65 Z67 65)⟩,⟨(R u29 Z1267 29),Z5292,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u44 Z2150 44),Z6066,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u113 Z2928 113),Z6885,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u8 Z357 8),Z4450,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R u12 Z1425 12),Z5529,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u109 Z2319 109),Z6286,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u44 Z3068 44),Z7087,(R u44 Z3068 44),(R u44 Z3068 44)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4660,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1580 93),Z5659,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2531 49),Z6554,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3437,Z7279,Z3437,Z3437⟩⟩,⟨⟨(R (R u84 Z1037 84) u88 88),(R Z5146 u78 78),(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨Z1845,(R Z5828 u103 103),Z1845,Z1845⟩,⟨Z2749,Z6762,Z2749,Z2749⟩,⟨Z3688,Z7543,Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4222 u103 103),Z7774,(R u1 Z104 1)⟩,⟨Z1324,Z5428,Z1324,Z1324⟩,⟨Z2187,Z6114,Z2187,Z2187⟩,⟨Z2978,Z6929,Z2978,Z2978⟩⟩,⟨⟨(R u65 Z447 65),Z4514,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1473 29),Z5568,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2358 109),Z6414,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7125,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u80 Z758 80),Z4702,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5699,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2578 49),Z6612,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3493,(R Z7335 u88 88),Z3493,Z3493⟩⟩,⟨⟨Z1107,(R Z5174 u78 78),Z1107,Z1107⟩,⟨Z1871,Z5860,Z1871,Z1871⟩,⟨(R u102 Z2777 102),Z6803,(R u102 Z2777 102),(R u102 Z2777 102)⟩,⟨Z3799,Z7600,Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3879,(R Z7657 u88 88),(R u65 Z20 65)⟩,⟨Z1154,Z5232,Z1154,Z1154⟩,⟨(R u102 Z1976 102),Z5990,(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨Z2841,Z6833,Z2841,Z2841⟩⟩,⟨⟨(R u65 Z221 65),Z4331,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1360,Z5467,Z1360,Z1360⟩,⟨Z2241,Z6172,Z2241,Z2241⟩,⟨Z3028,Z7003,Z3028,Z3028⟩⟩,⟨⟨(R u12 Z522 12),(R Z4560 u103 103),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨Z1500,Z5604,Z1500,Z1500⟩,⟨(R u49 Z2490 49),(R Z6470 u88 88),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u64 (R u63 Z3271 63) 64),Z7207,(R u64 (R u63 Z3271 63) 64),(R u64 (R u63 Z3271 63) 64)⟩⟩,⟨⟨(R u84 Z920 84),(R Z5090 u78 78),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1799,Z5739,Z1799,Z1799⟩,⟨(R Z2650 u20 20),(R Z6719 u88 88),(R Z2650 u20 20),(R Z2650 u20 20)⟩,⟨Z3572,Z7374,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4150 u78 78),Z7699,(R u1 Z38 1)⟩,⟨(R u8 Z1204 8),Z5264,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u8 Z2048 8),Z6030,(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨Z2867,Z6853,Z2867,Z2867⟩⟩,⟨⟨(R u8 Z310 8),Z4408,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1407,Z5503,Z1407,Z1407⟩,⟨(R u45 Z2298 45),(R Z6248 u88 88),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3056,Z7057,Z3056,Z3056⟩⟩,⟨⟨(R u44 (R u12 Z569 12) 44),(R Z4627 u103 103),(R u44 (R u12 Z569 12) 44),(R u44 (R u12 Z569 12) 44)⟩,⟨(R Z1552 u78 78),Z5635,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u113 Z2517 113),Z6514,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3319,Z7251,Z3319,Z3319⟩⟩,⟨⟨Z988,(R Z5122 u78 78),Z988,Z988⟩,⟨(R u44 Z1827 44),Z5777,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u84 Z2670 84),Z6745,(R u84 Z2670 84),(R u84 Z2670 84)⟩,⟨Z3632,(R Z7510 u88 88),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4183 u78 78),Z7742,(R u65 Z71 65)⟩,⟨(R u93 Z1293 93),Z5296,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2161,Z6078,Z2161,Z2161⟩,⟨Z2942,Z6893,Z2942,Z2942⟩⟩,⟨⟨(R u8 Z365 8),Z4462,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1440,Z5539,Z1440,Z1440⟩,⟨(R u109 Z2323 109),(R Z6354 u88 88),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u44 Z3072 44),Z7093,(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩,⟨⟨(R Z694 u16 16),Z4666,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1591 93),Z5667,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2551 113),Z6570,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3455,(R Z7308 u88 88),Z3455,Z3455⟩⟩,⟨⟨(R (R u84 Z1041 84) u88 88),(R Z5152 u78 78),(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,⟨Z1851,(R Z5835 u103 103),Z1851,Z1851⟩,⟨(R Z2758 u38 38),Z6770,(R Z2758 u38 38),(R Z2758 u38 38)⟩,⟨Z3729,(R Z7567 u88 88),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4231,Z7789,(R u65 Z118 65)⟩,⟨Z1330,Z5437,Z1330,Z1330⟩,⟨(R u44 Z2198 44),(R Z6124 u88 88),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z2985,Z6950,Z2985,Z2985⟩⟩,⟨⟨(R u12 Z473 12),Z4526,(R u12 Z473 12),(R u12 Z473 12)⟩,⟨(R u93 Z1484 93),Z5573,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2382,Z6428,Z2382,Z2382⟩,⟨(R Z3183 u61 61),Z7132,(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨(R u80 Z813 80),Z4711,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨Z1712,Z5705,Z1712,Z1712⟩,⟨(R u49 Z2589 49),Z6624,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3500,(R Z7341 u88 88),Z3500,Z3500⟩⟩,⟨⟨Z1116,(R Z5180 u78 78),Z1116,Z1116⟩,⟨(R u102 Z1953 102),Z5869,(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨Z2782,Z6808,Z2782,Z2782⟩,⟨Z3829,(R Z7633 u88 88),Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3885,(R Z7674 u88 88),(R u65 Z24 65)⟩,⟨Z1161,Z5241,Z1161,Z1161⟩,⟨Z1987,Z5998,Z1987,Z1987⟩,⟨Z2846,Z6837,Z2846,Z2846⟩⟩,⟨⟨Z244,Z4350,Z244,Z244⟩,⟨Z1380,(R Z5481 u103 103),Z1380,Z1380⟩,⟨(R u44 (R u12 Z2249 12) 44),(R Z6188 u88 88),(R u44 (R u12 Z2249 12) 44),(R u44 (R u12 Z2249 12) 44)⟩,⟨Z3035,Z7011,Z3035,Z3035⟩⟩,⟨⟨Z551,Z4568,Z551,Z551⟩,⟨(R u29 Z1505 29),Z5612,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2505 49),(R Z6478 u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R u64 Z3275 64),(R Z7228 u88 88),(R u64 Z3275 64),(R u64 Z3275 64)⟩⟩,⟨⟨Z934,(R Z5095 u78 78),Z934,Z934⟩,⟨(R Z1814 u103 103),Z5744,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R Z2654 u20 20),Z6725,(R Z2654 u20 20),(R Z2654 u20 20)⟩,⟨Z3581,Z7390,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4163 u78 78),Z7708,(R u1 Z43 1)⟩,⟨(R u8 Z1215 8),Z5272,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u102 Z2070 102),Z6046,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R (R Z2888 u88 88) u128 128),Z6860,(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩⟩,⟨⟨(R Z347 u72 72),Z4422,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1411,Z5516,Z1411,Z1411⟩,⟨(R u45 Z2306 45),Z6258,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u44 Z3060 44),Z7062,(R u44 Z3060 44),(R u44 Z3060 44)⟩⟩,⟨⟨(R u12 Z579 12),(R Z4643 u103 103),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u29 Z1556 29),Z5641,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2522,Z6528,Z2522,Z2522⟩,⟨Z3333,Z7257,Z3333,Z3333⟩⟩,⟨⟨(R u84 Z1023 84),(R Z5132 u78 78),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1831,Z5784,Z1831,Z1831⟩,⟨(R u84 Z2674 84),Z6753,(R u84 Z2674 84),(R u84 Z2674 84)⟩,⟨Z3641,Z7523,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4203,Z7746,(R u1 Z90 1)⟩,⟨Z1309,Z5304,Z1309,Z1309⟩,⟨Z2179,Z6086,Z2179,Z2179⟩,⟨Z2962,Z6908,Z2962,Z2962⟩⟩,⟨⟨(R (R u8 Z374 8) u16 16),Z4486,(R (R u8 Z374 8) u16 16),(R (R u8 Z374 8) u16 16)⟩,⟨Z1446,Z5547,Z1446,Z1446⟩,⟨(R u109 Z2328 109),Z6372,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3093,(R Z7109 u88 88),Z3093,Z3093⟩⟩,⟨⟨(R Z745 u16 16),Z4686,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R Z1627 u16 16),(R Z5681 u103 103),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2555 113),Z6582,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3462,Z7314,Z3462,Z3462⟩⟩,⟨⟨(R u93 Z1076 93),(R (R Z5165 u78 78) u103 103),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1860,Z5844,Z1860,Z1860⟩,⟨(R u102 Z2768 102),Z6775,(R u102 Z2768 102),(R u102 Z2768 102)⟩,⟨Z3756,(R Z7576 u88 88),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4242,Z7813,(R u65 Z128 65)⟩,⟨Z1336,Z5444,Z1336,Z1336⟩,⟨Z2229,Z6132,Z2229,Z2229⟩,⟨Z2991,(R Z6971 u88 88),Z2991,Z2991⟩⟩,⟨⟨Z505,Z4534,Z505,Z505⟩,⟨(R u93 Z1488 93),Z5578,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2395 45),Z6436,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R Z3207 u128 128),Z7143,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80),Z4716,(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80),(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80)⟩,⟨(R Z1737 u38 38),Z5712,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2603 113),Z6664,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3527,Z7347,Z3527,Z3527⟩⟩,⟨⟨Z1120,(R Z5185 u78 78),Z1120,Z1120⟩,⟨(R u102 Z1962 102),Z5962,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨Z2797,(R Z6818 u88 88),Z2797,Z2797⟩,⟨Z3850,(R Z7638 u88 88),Z3850,Z3850⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4123 u78 78),(R Z7683 u88 88),(R u65 Z28 65)⟩,⟨Z1172,Z5248,Z1172,Z1172⟩,⟨Z2000,Z6010,Z2000,Z2000⟩,⟨(R u64 Z2851 64),Z6843,(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨(R u8 Z258 8),Z4370,(R u8 Z258 8),(R u8 Z258 8)⟩,⟨Z1384,Z5491,Z1384,Z1384⟩,⟨(R u44 (R u12 Z2255 12) 44),Z6202,(R u44 (R u12 Z2255 12) 44),(R u44 (R u12 Z2255 12) 44)⟩,⟨(R Z3048 u127 127),Z7039,(R Z3048 u127 127),(R Z3048 u127 127)⟩⟩,⟨⟨(R Z559 u76 76),Z4578,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u29 Z1509 29),(R Z5625 u103 103),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2509 113),(R Z6484 u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R u64 Z3279 64),(R Z7233 u88 88),(R u64 Z3279 64),(R u64 Z3279 64)⟩⟩,⟨⟨(R Z958 u20 20),(R Z5099 u78 78),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1819,Z5750,Z1819,Z1819⟩,⟨Z2662,Z6732,Z2662,Z2662⟩,⟨Z3595,Z7493,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4170 u78 78),Z7725,(R u65 Z63 65)⟩,⟨Z1254,(R Z5286 u103 103),Z1254,Z1254⟩,⟨(R u109 Z2115 109),(R Z6056 u88 88),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2893,Z6872,Z2893,Z2893⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z4432,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨(R u12 Z1416 12),Z5522,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u109 Z2315 109),Z6276,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u64 (R u44 Z3064 44) 64),(R Z7083 u88 88),(R u64 (R u44 Z3064 44) 64),(R u64 (R u44 Z3064 44) 64)⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z4655,(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5647,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u49 Z2526 49),Z6546,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3393,Z7268,Z3393,Z3393⟩⟩,⟨⟨(R u84 Z1030 84),(R Z5141 u78 78),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R u44 Z1835 44),(R Z5821 u103 103),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u113 Z2719 113),Z6758,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3649,Z7533,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4211,Z7761,(R u1 Z100 1)⟩,⟨Z1317,Z5420,Z1317,Z1317⟩,⟨(R Z2183 u108 108),Z6096,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2970,Z6918,Z2970,Z2970⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),Z4502,(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,⟨(R u84 Z1454 84),(R Z5562 u103 103),(R u84 Z1454 84),(R u84 Z1454 84)⟩,⟨(R u45 Z2336 45),(R Z6404 u88 88),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R Z3102 u108 108),Z7118,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z750,Z4696,Z750,Z750⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5694,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2574,Z6592,Z2574,Z2574⟩,⟨Z3467,Z7330,Z3467,Z3467⟩⟩,⟨⟨Z1096,(R (R Z5169 u78 78) u103 103),Z1096,Z1096⟩,⟨Z1867,Z5854,Z1867,Z1867⟩,⟨(R u102 Z2772 102),Z6797,(R u102 Z2772 102),(R u102 Z2772 102)⟩,⟨Z3774,Z7589,Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z146 8) 12),Z4248,Z7840,(R u12 (R u8 Z146 8) 12)⟩,⟨Z1349,Z5451,Z1349,Z1349⟩,⟨Z2233,Z6146,Z2233,Z2233⟩,⟨Z2996,(R Z6977 u88 88),Z2996,Z2996⟩⟩,⟨⟨(R Z509 u76 76),Z4542,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u93 Z1492 93),Z5584,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2409 109),(R Z6450 u88 88),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R u64 (R u63 Z3218 63) 64),Z7175,(R u64 (R u63 Z3218 63) 64),(R u64 (R u63 Z3218 63) 64)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5058 u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u102 Z1756 102),(R Z5726 u103 103),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u113 Z2613 113),Z6680,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3536,Z7356,Z3536,Z3536⟩⟩,⟨⟨Z1140,Z5212,Z1140,Z1140⟩,⟨(R u102 Z1967 102),Z5974,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨Z2820,(R Z6823 u88 88),Z2820,Z2820⟩,⟨Z3857,(R Z7644 u88 88),Z3857,Z3857⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3875,(R Z7654 u88 88),(R u1 Z11 1)⟩,⟨(R Z1147 u88 88),Z5228,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u102 Z1973 102),(R Z5984 u88 88),(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R (R Z2838 u103 103) u127 127),Z6829,(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨Z194,Z4326,Z194,Z194⟩,⟨Z1357,Z5461,Z1357,Z1357⟩,⟨(R Z2238 u108 108),Z6160,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3009,Z6996,Z3009,Z3009⟩⟩,⟨⟨(R u12 Z516 12),Z4548,(R u12 Z516 12),(R u12 Z516 12)⟩,⟨(R u93 Z1497 93),(R Z5600 u103 103),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u80 Z2470 80),(R Z6460 u88 88),(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨(R u64 (R u63 Z3268 63) 64),Z7202,(R u64 (R u63 Z3268 63) 64),(R u64 (R u63 Z3268 63) 64)⟩⟩,⟨⟨(R Z906 u20 20),(R Z5070 u78 78),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1788,Z5735,Z1788,Z1788⟩,⟨Z2626,Z6713,Z2626,Z2626⟩,⟨Z3564,Z7364,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4143 u78 78),Z7693,(R u65 Z34 65)⟩,⟨(R Z1198 u88 88),Z5255,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u8 Z2037 8),Z6020,(R u8 Z2037 8),(R u8 Z2037 8)⟩,⟨Z2859,Z6850,Z2859,Z2859⟩⟩,⟨⟨Z300,(R Z4390 u103 103),Z300,Z300⟩,⟨Z1396,Z5499,Z1396,Z1396⟩,⟨(R u44 (R u12 Z2262 12) 44),Z6242,(R u44 (R u12 Z2262 12) 44),(R u44 (R u12 Z2262 12) 44)⟩,⟨(R u64 Z3053 64),Z7054,(R u64 Z3053 64),(R u64 Z3053 64)⟩⟩,⟨⟨Z564,Z4584,Z564,Z564⟩,⟨(R u93 Z1531 93),(R Z5630 u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2514 113),Z6500,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R u64 Z3284 64),Z7244,(R u64 Z3284 64),(R u64 Z3284 64)⟩⟩,⟨⟨(R u84 Z968 84),(R Z5116 u78 78),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1824,Z5771,Z1824,Z1824⟩,⟨(R u84 Z2667 84),Z6740,(R u84 Z2667 84),(R u84 Z2667 84)⟩,⟨Z3616,(R Z7506 u88 88),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4178 u78 78),Z7737,(R u65 Z68 65)⟩,⟨(R u93 Z1281 93),Z5293,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u44 Z2151 44),Z6068,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u113 Z2933 113),Z6887,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u8 Z359 8),Z4451,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R u12 Z1429 12),Z5532,(R u12 Z1429 12),(R u12 Z1429 12)⟩,⟨(R u109 Z2320 109),Z6288,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u64 (R u44 Z3069 44) 64),Z7089,(R u64 (R u44 Z3069 44) 64),(R u64 (R u44 Z3069 44) 64)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4662,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1581 93),(R Z5664 u103 103),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2532 49),Z6556,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3451,Z7281,Z3451,Z3451⟩⟩,⟨⟨(R (R u84 Z1038 84) u88 88),(R (R Z5149 u78 78) u103 103),(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨Z1847,(R Z5829 u103 103),Z1847,Z1847⟩,⟨Z2752,(R Z6767 u88 88),Z2752,Z2752⟩,⟨Z3707,Z7544,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4223 u103 103),Z7782,(R u65 Z115 65)⟩,⟨Z1327,Z5432,Z1327,Z1327⟩,⟨(R Z2188 u108 108),Z6118,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z2982,Z6930,Z2982,Z2982⟩⟩,⟨⟨Z459,Z4515,Z459,Z459⟩,⟨(R u29 Z1474 29),Z5569,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 (R u102 Z2360 102) 109),Z6416,(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7128,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u80 Z759 80),Z4703,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5700,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2579 49),Z6614,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3495,(R Z7338 u88 88),Z3495,Z3495⟩⟩,⟨⟨Z1108,(R Z5175 u78 78),Z1108,Z1108⟩,⟨(R u109 (R u102 Z1905 102) 109),Z5863,(R u109 (R u102 Z1905 102) 109),(R u109 (R u102 Z1905 102) 109)⟩,⟨Z2778,Z6804,Z2778,Z2778⟩,⟨Z3800,Z7602,Z3800,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3880,(R Z7658 u88 88),(R u65 Z21 65)⟩,⟨Z1155,Z5233,Z1155,Z1155⟩,⟨Z1980,Z5992,Z1980,Z1980⟩,⟨(R u64 Z2842 64),Z6834,(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨(R u65 Z226 65),Z4332,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1368,Z5469,Z1368,Z1368⟩,⟨(R u44 Z2243 44),Z6182,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3029,Z7004,Z3029,Z3029⟩⟩,⟨⟨Z528,Z4563,Z528,Z528⟩,⟨(R u29 Z1501 29),Z5605,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2491 49),(R Z6472 u88 88),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R u64 (R u63 Z3272 63) 64),Z7212,(R u64 (R u63 Z3272 63) 64),(R u64 (R u63 Z3272 63) 64)⟩⟩,⟨⟨(R u84 Z921 84),(R Z5091 u78 78),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1811,Z5740,Z1811,Z1811⟩,⟨(R Z2651 u20 20),Z6721,(R Z2651 u20 20),(R Z2651 u20 20)⟩,⟨Z3574,Z7375,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4151 u78 78),Z7700,(R u1 Z39 1)⟩,⟨Z1205,Z5265,Z1205,Z1205⟩,⟨(R u8 Z2049 8),Z6034,(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨Z2869,Z6854,Z2869,Z2869⟩⟩,⟨⟨Z320,Z4410,Z320,Z320⟩,⟨Z1408,Z5504,Z1408,Z1408⟩,⟨(R u45 Z2299 45),Z6250,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u64 Z3057 64),Z7058,(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩,⟨⟨(R u12 Z573 12),(R Z4631 u103 103),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨Z1553,Z5636,Z1553,Z1553⟩,⟨(R u113 Z2518 113),Z6516,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3320,Z7253,Z3320,Z3320⟩⟩,⟨⟨(R u84 Z1017 84),(R Z5123 u78 78),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1828,Z5780,Z1828,Z1828⟩,⟨Z2671,Z6748,Z2671,Z2671⟩,⟨Z3633,Z7513,Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z87,Z4194,Z7743,Z87⟩,⟨(R u93 Z1299 93),Z5299,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2170,Z6080,Z2170,Z2170⟩,⟨Z2946,Z6901,Z2946,Z2946⟩⟩,⟨⟨(R u8 Z366 8),Z4463,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R u84 Z1441 84),Z5540,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u109 Z2324 109),(R Z6356 u88 88),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3080,(R Z7095 u88 88),Z3080,Z3080⟩⟩,⟨⟨(R Z695 u16 16),Z4679,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1593 93),Z5668,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2552 113),Z6572,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3456,Z7309,Z3456,Z3456⟩⟩,⟨⟨Z1042,(R Z5153 u78 78),Z1042,Z1042⟩,⟨Z1854,Z5838,Z1854,Z1854⟩,⟨(R Z2760 u38 38),Z6771,(R Z2760 u38 38),(R Z2760 u38 38)⟩,⟨Z3733,(R Z7568 u88 88),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4234,Z7803,(R u65 Z125 65)⟩,⟨Z1332,Z5438,Z1332,Z1332⟩,⟨(R u44 Z2199 44),Z6126,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z2986,Z6951,Z2986,Z2986⟩⟩,⟨⟨(R u12 Z475 12),Z4527,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u93 Z1485 93),Z5574,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6430,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3202,Z7134,Z3202,Z3202⟩⟩,⟨⟨(R u80 (R (R (R Z824 u72 72) u76 76) u78 78) 80),Z4712,(R u80 (R (R (R Z824 u72 72) u76 76) u78 78) 80),(R u80 (R (R (R Z824 u72 72) u76 76) u78 78) 80)⟩,⟨(R Z1733 u38 38),(R Z5709 u103 103),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u49 Z2590 49),Z6654,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3503,Z7343,Z3503,Z3503⟩⟩,⟨⟨Z1117,(R Z5181 u78 78),Z1117,Z1117⟩,⟨(R u102 Z1954 102),Z5954,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨Z2787,Z6813,Z2787,Z2787⟩,⟨Z3830,(R Z7634 u88 88),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3886,(R Z7678 u88 88),(R u65 Z25 65)⟩,⟨Z1167,Z5243,Z1167,Z1167⟩,⟨Z1996,Z6000,Z1996,Z1996⟩,⟨Z2847,Z6839,Z2847,Z2847⟩⟩,⟨⟨Z247,Z4354,Z247,Z247⟩,⟨Z1381,(R Z5485 u103 103),Z1381,Z1381⟩,⟨(R u44 (R u12 Z2251 12) 44),Z6190,(R u44 (R u12 Z2251 12) 44),(R u44 (R u12 Z2251 12) 44)⟩,⟨Z3041,Z7025,Z3041,Z3041⟩⟩,⟨⟨Z555,Z4574,Z555,Z555⟩,⟨(R u29 Z1506 29),Z5613,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2506 113),(R Z6480 u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R u64 Z3276 64),(R Z7229 u88 88),(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩,⟨⟨Z936,(R Z5096 u78 78),Z936,Z936⟩,⟨Z1815,Z5745,Z1815,Z1815⟩,⟨Z2659,Z6726,Z2659,Z2659⟩,⟨Z3589,(R Z7489 u88 88),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4166 u78 78),Z7710,(R u1 Z44 1)⟩,⟨Z1216,Z5273,Z1216,Z1216⟩,⟨Z2073,Z6048,Z2073,Z2073⟩,⟨(R (R Z2890 u88 88) u128 128),Z6861,(R (R Z2890 u88 88) u128 128),(R (R Z2890 u88 88) u128 128)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z4426,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1412,Z5517,Z1412,Z1412⟩,⟨(R (R u45 Z2312 45) u61 61),Z6260,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3061,Z7064,Z3061,Z3061⟩⟩,⟨⟨(R u44 (R u12 Z580 12) 44),(R Z4644 u103 103),(R u44 (R u12 Z580 12) 44),(R u44 (R u12 Z580 12) 44)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5643,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u49 Z2523 49),Z6534,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3335,Z7259,Z3335,Z3335⟩⟩,⟨⟨(R u84 Z1024 84),(R Z5133 u78 78),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R u44 Z1832 44),Z5786,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2675,Z6754,Z2675,Z2675⟩,⟨Z3642,Z7525,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4206,Z7754,(R u1 Z91 1)⟩,⟨Z1310,Z5307,Z1310,Z1310⟩,⟨Z2180,Z6088,Z2180,Z2180⟩,⟨Z2965,Z6911,Z2965,Z2965⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z4487,(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨(R u84 Z1448 84),Z5548,(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨Z2329,Z6382,Z2329,Z2329⟩,⟨(R (R Z3099 u108 108) u128 128),(R Z7110 u88 88),(R (R Z3099 u108 108) u128 128),(R (R Z3099 u108 108) u128 128)⟩⟩,⟨⟨(R Z746 u16 16),Z4687,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u80 Z1638 80),(R Z5682 u103 103),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u113 Z2556 113),Z6584,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3463,(R Z7320 u88 88),Z3463,Z3463⟩⟩,⟨⟨(R u93 Z1077 93),(R (R Z5166 u78 78) u103 103),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1863,Z5847,Z1863,Z1863⟩,⟨Z2769,Z6777,Z2769,Z2769⟩,⟨Z3763,Z7578,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4243,Z7833,(R u65 Z129 65)⟩,⟨Z1345,Z5448,Z1345,Z1345⟩,⟨Z2230,Z6134,Z2230,Z2230⟩,⟨Z2992,(R Z6972 u88 88),Z2992,Z2992⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z4535,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R u93 Z1489 93),Z5579,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u63 (R u45 Z2396 45) 63),Z6440,(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,⟨(R Z3208 u128 128),Z7148,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4722,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u102 Z1749 102),Z5713,(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨(R u113 Z2604 113),Z6668,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3528,Z7351,Z3528,Z3528⟩⟩,⟨⟨Z1121,(R Z5187 u78 78),Z1121,Z1121⟩,⟨(R u102 Z1963 102),Z5964,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨Z2803,(R Z6819 u88 88),Z2803,Z2803⟩,⟨Z3852,(R Z7640 u88 88),Z3852,Z3852⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4130 u78 78),Z7688,(R u65 Z29 65)⟩,⟨Z1193,(R Z5250 u103 103),Z1193,Z1193⟩,⟨Z2001,Z6012,Z2001,Z2001⟩,⟨Z2853,Z6844,Z2853,Z2853⟩⟩,⟨⟨(R u8 Z261 8),Z4374,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1385,Z5494,Z1385,Z1385⟩,⟨(R u44 (R u12 Z2257 12) 44),Z6212,(R u44 (R u12 Z2257 12) 44),(R u44 (R u12 Z2257 12) 44)⟩,⟨Z3049,(R Z7041 u88 88),Z3049,Z3049⟩⟩,⟨⟨(R Z560 u76 76),Z4579,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u29 Z1510 29),(R Z5626 u103 103),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2510 113),(R Z6486 u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R u64 Z3280 64),(R Z7234 u88 88),(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩,⟨⟨(R Z959 u20 20),(R Z5100 u78 78),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u44 Z1820 44),(R Z5764 u103 103),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u84 Z2663 84),(R Z6736 u88 88),(R u84 Z2663 84),(R u84 Z2663 84)⟩,⟨Z3596,(R Z7501 u88 88),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4171 u78 78),Z7730,(R u65 Z64 65)⟩,⟨(R u29 Z1255 29),(R Z5288 u103 103),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2121 109),Z6058,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u49 Z2895 49),Z6874,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z352 u103 103),Z4442,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1417,Z5526,Z1417,Z1417⟩,⟨(R u109 Z2316 109),Z6278,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u64 Z3065 64),Z7084,(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4656,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1567 29),Z5648,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2527 49),Z6548,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3395,Z7269,Z3395,Z3395⟩⟩,⟨⟨(R u84 Z1031 84),(R Z5142 u78 78),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u44 Z1836 44),(R Z5824 u103 103),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u113 Z2720 113),Z6759,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3651,Z7534,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4214,Z7770,(R u1 Z101 1)⟩,⟨Z1321,Z5425,Z1321,Z1321⟩,⟨(R Z2184 u108 108),Z6102,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2972,(R Z6920 u88 88),Z2972,Z2972⟩⟩,⟨⟨(R u65 Z434 65),Z4504,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u84 Z1457 84),(R Z5563 u103 103),(R u84 Z1457 84),(R u84 Z1457 84)⟩,⟨(R u45 Z2339 45),Z6408,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R (R Z3103 u108 108) u128 128),Z7119,(R (R Z3103 u108 108) u128 128),(R (R Z3103 u108 108) u128 128)⟩⟩,⟨⟨(R u80 Z755 80),Z4698,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5695,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2575,Z6596,Z2575,Z2575⟩,⟨Z3488,(R Z7332 u88 88),Z3488,Z3488⟩⟩,⟨⟨Z1098,(R (R Z5170 u78 78) u103 103),Z1098,Z1098⟩,⟨(R Z1868 u108 108),Z5855,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u102 Z2774 102),Z6798,(R u102 Z2774 102),(R u102 Z2774 102)⟩,⟨Z3793,Z7592,Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z159 8) 12),Z4314,Z7844,(R u12 (R u8 Z159 8) 12)⟩,⟨Z1353,Z5454,Z1353,Z1353⟩,⟨Z2234,Z6148,Z2234,Z2234⟩,⟨Z2997,(R Z6979 u88 88),Z2997,Z2997⟩⟩,⟨⟨(R Z510 u78 78),Z4543,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u93 Z1493 93),Z5588,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2412 109),(R Z6452 u88 88),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨(R u63 (R Z3237 u61 61) 63),(R Z7176 u88 88),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5063 u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1762,(R Z5728 u103 103),Z1762,Z1762⟩,⟨(R u113 Z2614 113),Z6682,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3538,Z7357,Z3538,Z3538⟩⟩,⟨⟨(R Z1142 u88 88),Z5215,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u102 Z1969 102),Z5978,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R (R Z2834 u103 103) u127 127),(R Z6824 u88 88),(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩,⟨Z3861,(R Z7646 u88 88),Z3861,Z3861⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3876,(R Z7655 u88 88),(R u1 Z18 1)⟩,⟨Z1148,Z5229,Z1148,Z1148⟩,⟨(R u102 Z1974 102),Z5986,(R u102 Z1974 102),(R u102 Z1974 102)⟩,⟨(R (R Z2839 u103 103) u127 127),Z6830,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R u1 Z195 1),Z4327,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1358,Z5462,Z1358,Z1358⟩,⟨(R Z2239 u108 108),Z6164,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u63 Z3018 63),Z6999,(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨(R u12 Z518 12),(R Z4558 u103 103),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u93 Z1498 93),Z5601,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u80 Z2476 80),(R Z6462 u88 88),(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨(R u64 (R u63 Z3269 63) 64),(R Z7203 u88 88),(R u64 (R u63 Z3269 63) 64),(R u64 (R u63 Z3269 63) 64)⟩⟩,⟨⟨(R Z907 u20 20),(R Z5088 u78 78),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1789,Z5736,Z1789,Z1789⟩,⟨Z2628,Z6714,Z2628,Z2628⟩,⟨Z3566,Z7371,Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z35,(R Z4146 u78 78),Z7695,Z35⟩,⟨(R Z1199 u88 88),Z5258,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u8 Z2039 8),Z6022,(R u8 Z2039 8),(R u8 Z2039 8)⟩,⟨(R u64 Z2860 64),Z6851,(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨(R u8 Z308 8),Z4402,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1402,Z5500,Z1402,Z1402⟩,⟨(R u44 Z2263 44),Z6244,(R u44 Z2263 44),(R u44 Z2263 44)⟩,⟨Z3054,Z7055,Z3054,Z3054⟩⟩,⟨⟨(R u12 Z567 12),(R Z4623 u103 103),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u93 Z1533 93),Z5632,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2515 113),Z6504,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3317,Z7245,Z3317,Z3317⟩⟩,⟨⟨(R u84 Z969 84),(R Z5117 u78 78),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1825,Z5772,Z1825,Z1825⟩,⟨Z2668,Z6743,Z2668,Z2668⟩,⟨Z3617,(R Z7508 u88 88),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4179 u78 78),Z7738,(R u65 Z69 65)⟩,⟨(R u93 Z1286 93),Z5294,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u44 Z2152 44),Z6070,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u113 Z2934 113),(R Z6889 u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u8 Z360 8),Z4454,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R u12 Z1432 12),(R Z5534 u103 103),(R u12 Z1432 12),(R u12 Z1432 12)⟩,⟨(R u109 Z2321 109),Z6350,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u64 Z3070 64),Z7091,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4663,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1582 93),Z5665,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2549 113),Z6560,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3452,Z7285,Z3452,Z3452⟩⟩,⟨⟨(R u84 Z1039 84),(R Z5150 u78 78),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1848,(R Z5832 u103 103),Z1848,Z1848⟩,⟨Z2756,Z6768,Z2756,Z2756⟩,⟨Z3719,Z7553,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4226,Z7785,(R u65 Z116 65)⟩,⟨Z1328,Z5433,Z1328,Z1328⟩,⟨Z2189,Z6120,Z2189,Z2189⟩,⟨Z2983,(R Z6947 u88 88),Z2983,Z2983⟩⟩,⟨⟨(R u12 Z471 12),Z4516,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u29 Z1477 29),Z5570,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2361 109),Z6418,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3158,Z7129,Z3158,Z3158⟩⟩,⟨⟨(R u80 Z760 80),Z4704,(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5702,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2587 49),Z6616,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3496,(R Z7339 u88 88),Z3496,Z3496⟩⟩,⟨⟨Z1111,(R Z5176 u78 78),Z1111,Z1111⟩,⟨(R u109 (R u102 Z1906 102) 109),Z5864,(R u109 (R u102 Z1906 102) 109),(R u109 (R u102 Z1906 102) 109)⟩,⟨(R u102 Z2779 102),(R Z6806 u88 88),(R u102 Z2779 102),(R u102 Z2779 102)⟩,⟨Z3813,Z7618,Z3813,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3881,(R Z7662 u88 88),(R u65 Z22 65)⟩,⟨Z1158,Z5237,Z1158,Z1158⟩,⟨Z1983,Z5994,Z1983,Z1983⟩,⟨Z2844,Z6835,Z2844,Z2844⟩⟩,⟨⟨(R u65 Z227 65),(R Z4338 u103 103),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1369,Z5470,Z1369,Z1369⟩,⟨(R u44 (R u12 Z2246 12) 44),Z6184,(R u44 (R u12 Z2246 12) 44),(R u44 (R u12 Z2246 12) 44)⟩,⟨Z3033,Z7006,Z3033,Z3033⟩⟩,⟨⟨Z531,Z4564,Z531,Z531⟩,⟨(R u29 Z1502 29),Z5606,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2492 49),(R Z6474 u88 88),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R u64 (R u63 Z3273 63) 64),Z7216,(R u64 (R u63 Z3273 63) 64),(R u64 (R u63 Z3273 63) 64)⟩⟩,⟨⟨(R u84 Z922 84),(R Z5092 u78 78),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R Z1812 u103 103),Z5741,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R Z2652 u20 20),Z6722,(R Z2652 u20 20),(R Z2652 u20 20)⟩,⟨Z3575,Z7383,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4152 u78 78),Z7701,(R u1 Z41 1)⟩,⟨(R u8 Z1209 8),Z5270,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u102 Z2067 102),Z6036,(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨Z2872,Z6857,Z2872,Z2872⟩⟩,⟨⟨Z340,Z4414,Z340,Z340⟩,⟨Z1409,Z5506,Z1409,Z1409⟩,⟨(R u45 Z2301 45),Z6252,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u64 (R u44 Z3058 44) 64),Z7059,(R u64 (R u44 Z3058 44) 64),(R u64 (R u44 Z3058 44) 64)⟩⟩,⟨⟨(R u44 (R u12 Z574 12) 44),(R Z4635 u103 103),(R u44 (R u12 Z574 12) 44),(R u44 (R u12 Z574 12) 44)⟩,⟨(R u29 Z1554 29),Z5639,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2519 113),Z6520,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3325,Z7254,Z3325,Z3325⟩⟩,⟨⟨(R u84 Z1018 84),(R Z5125 u78 78),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u44 Z1829 44),Z5781,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u84 Z2672 84),Z6751,(R u84 Z2672 84),(R u84 Z2672 84)⟩,⟨Z3637,Z7514,Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z88,Z4198,Z7744,Z88⟩,⟨Z1304,Z5300,Z1304,Z1304⟩,⟨Z2171,Z6082,Z2171,Z2171⟩,⟨Z2958,Z6903,Z2958,Z2958⟩⟩,⟨⟨(R u8 Z369 8),Z4470,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1443,Z5545,Z1443,Z1443⟩,⟨(R u109 Z2325 109),Z6362,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3082,(R Z7107 u88 88),Z3082,Z3082⟩⟩,⟨⟨Z696,Z4682,Z696,Z696⟩,⟨Z1606,Z5669,Z1606,Z1606⟩,⟨(R u113 Z2553 113),Z6578,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3458,Z7311,Z3458,Z3458⟩⟩,⟨⟨(R u29 Z1044 29),(R Z5154 u78 78),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1856,Z5840,Z1856,Z1856⟩,⟨Z2762,Z6773,Z2762,Z2762⟩,⟨Z3735,(R Z7569 u88 88),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4238,Z7806,(R u65 Z126 65)⟩,⟨Z1333,Z5439,Z1333,Z1333⟩,⟨Z2209,Z6128,Z2209,Z2209⟩,⟨Z2988,Z6954,Z2988,Z2988⟩⟩,⟨⟨Z478,Z4530,Z478,Z478⟩,⟨(R u93 Z1486 93),Z5575,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2393 45),Z6432,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨(R Z3205 u128 128),Z7137,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u80 (R (R (R Z825 u72 72) u76 76) u78 78) 80),Z4714,(R u80 (R (R (R Z825 u72 72) u76 76) u78 78) 80),(R u80 (R (R (R Z825 u72 72) u76 76) u78 78) 80)⟩,⟨(R Z1735 u38 38),Z5710,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u49 Z2591 49),Z6656,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3505,Z7344,Z3505,Z3505⟩⟩,⟨⟨Z1118,(R Z5183 u78 78),Z1118,Z1118⟩,⟨(R u102 Z1956 102),Z5958,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u63 Z2795 63),Z6815,(R u63 Z2795 63),(R u63 Z2795 63)⟩,⟨Z3843,(R Z7635 u88 88),Z3843,Z3843⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3935,(R Z7679 u88 88),(R u65 Z26 65)⟩,⟨Z1169,Z5244,Z1169,Z1169⟩,⟨Z1998,Z6006,Z1998,Z1998⟩,⟨(R u64 Z2849 64),Z6840,(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨(R u8 Z250 8),Z4358,(R u8 Z250 8),(R u8 Z250 8)⟩,⟨Z1382,Z5488,Z1382,Z1382⟩,⟨(R u44 (R u12 Z2252 12) 44),Z6192,(R u44 (R u12 Z2252 12) 44),(R u44 (R u12 Z2252 12) 44)⟩,⟨(R Z3046 u127 127),Z7029,(R Z3046 u127 127),(R Z3046 u127 127)⟩⟩,⟨⟨Z556,Z4575,Z556,Z556⟩,⟨(R u29 Z1507 29),Z5614,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2507 113),(R Z6481 u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R u64 Z3277 64),(R Z7230 u88 88),(R u64 Z3277 64),(R u64 Z3277 64)⟩⟩,⟨⟨Z953,(R Z5097 u78 78),Z953,Z953⟩,⟨(R Z1817 u103 103),Z5747,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2660,Z6729,Z2660,Z2660⟩,⟨Z3591,Z7490,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4167 u78 78),Z7720,(R u1 Z45 1)⟩,⟨(R u8 Z1217 8),Z5274,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R (R Z2081 u72 72) u103 103),Z6050,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨(R (R Z2891 u88 88) u128 128),Z6869,(R (R Z2891 u88 88) u128 128),(R (R Z2891 u88 88) u128 128)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4427,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1413,Z5519,Z1413,Z1413⟩,⟨(R u109 Z2313 109),Z6272,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u44 Z3062 44),Z7066,(R u44 Z3062 44),(R u44 Z3062 44)⟩⟩,⟨⟨(R u44 (R u12 Z581 12) 44),Z4651,(R u44 (R u12 Z581 12) 44),(R u44 (R u12 Z581 12) 44)⟩,⟨(R u29 Z1564 29),Z5644,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2524 49),Z6536,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3337,Z7260,Z3337,Z3337⟩⟩,⟨⟨(R u84 Z1025 84),(R Z5135 u78 78),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R u44 Z1833 44),(R Z5819 u103 103),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u49 Z2682 49),Z6755,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3644,Z7526,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4207,Z7757,(R u1 Z92 1)⟩,⟨Z1315,Z5308,Z1315,Z1315⟩,⟨Z2181,Z6090,Z2181,Z2181⟩,⟨Z2967,Z6912,Z2967,Z2967⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),Z4494,(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨(R u84 Z1450 84),Z5549,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u45 Z2333 45),Z6384,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R Z3100 u128 128),(R Z7113 u88 88),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R Z747 u16 16),Z4694,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u80 Z1644 80),(R Z5684 u103 103),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u113 Z2557 113),Z6586,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3464,Z7321,Z3464,Z3464⟩⟩,⟨⟨(R u93 Z1082 93),(R (R Z5167 u78 78) u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1865 u108 108),Z5848,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u102 Z2770 102),Z6793,(R u102 Z2770 102),(R u102 Z2770 102)⟩,⟨Z3765,Z7579,Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4246,Z7834,(R u65 Z130 65)⟩,⟨Z1347,Z5449,Z1347,Z1347⟩,⟨Z2231,Z6136,Z2231,Z2231⟩,⟨Z2993,(R Z6973 u88 88),Z2993,Z2993⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),Z4538,(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨(R u93 Z1490 93),Z5581,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2397 45),Z6444,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3209,Z7150,Z3209,Z3209⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4723,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u102 Z1751 102),Z5714,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u113 Z2605 113),Z6676,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3531,Z7353,Z3531,Z3531⟩⟩,⟨⟨Z1128,(R Z5188 u78 78),Z1128,Z1128⟩,⟨(R u102 Z1965 102),Z5966,(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R u63 Z2807 63),(R Z6820 u88 88),(R u63 Z2807 63),(R u63 Z2807 63)⟩,⟨Z3854,(R Z7641 u88 88),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4134 u78 78),Z7689,(R u65 Z30 65)⟩,⟨(R Z1195 u88 88),Z5251,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2002,Z6014,Z2002,Z2002⟩,⟨(R u64 Z2855 64),Z6845,(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨(R u102 Z283 102),Z4378,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1392,Z5495,Z1392,Z1392⟩,⟨(R u44 (R u12 Z2258 12) 44),Z6214,(R u44 (R u12 Z2258 12) 44),(R u44 (R u12 Z2258 12) 44)⟩,⟨(R Z3050 u127 127),Z7042,(R Z3050 u127 127),(R Z3050 u127 127)⟩⟩,⟨⟨(R Z561 u76 76),Z4580,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u93 Z1527 93),(R Z5627 u103 103),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2511 113),(R Z6488 u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R u64 Z3281 64),Z7238,(R u64 Z3281 64),(R u64 Z3281 64)⟩⟩,⟨⟨(R Z960 u20 20),(R Z5105 u78 78),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1821,(R Z5765 u103 103),Z1821,Z1821⟩,⟨(R u84 Z2664 84),Z6737,(R u84 Z2664 84),(R u84 Z2664 84)⟩,⟨Z3613,(R Z7502 u88 88),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4172 u78 78),Z7733,(R u65 Z65 65)⟩,⟨(R u29 Z1260 29),(R Z5289 u103 103),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u109 Z2122 109),Z6062,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u113 Z2921 113),Z6875,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u8 Z354 8),Z4446,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u12 Z1419 12),Z5527,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u109 Z2317 109),Z6280,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u44 Z3066 44),Z7085,(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4658,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5650,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u49 Z2529 49),Z6550,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3397,Z7270,Z3397,Z3397⟩⟩,⟨⟨(R u84 Z1035 84),(R Z5144 u78 78),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1837,(R Z5825 u103 103),Z1837,Z1837⟩,⟨Z2731,Z6760,Z2731,Z2731⟩,⟨Z3682,Z7540,Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4215,Z7771,(R u1 Z102 1)⟩,⟨Z1322,Z5426,Z1322,Z1322⟩,⟨(R Z2185 u108 108),Z6106,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2973,Z6923,Z2973,Z2973⟩⟩,⟨⟨(R u65 Z441 65),Z4506,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1462 u76 76),(R Z5564 u103 103),(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u109 Z2356 109),Z6410,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R (R Z3104 u108 108) u128 128),Z7120,(R (R Z3104 u108 108) u128 128),(R (R Z3104 u108 108) u128 128)⟩⟩,⟨⟨(R u80 Z756 80),Z4699,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5696,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2576 49),Z6606,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3489,(R Z7333 u88 88),Z3489,Z3489⟩⟩,⟨⟨Z1101,(R Z5172 u78 78),Z1101,Z1101⟩,⟨(R Z1869 u108 108),Z5857,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2775,Z6800,Z2775,Z2775⟩,⟨Z3794,Z7594,Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u84 Z177 84),Z4316,Z7846,(R u84 Z177 84)⟩,⟨Z1354,Z5457,Z1354,Z1354⟩,⟨Z2235,Z6150,Z2235,Z2235⟩,⟨Z2999,Z6987,Z2999,Z2999⟩⟩,⟨⟨(R (R Z511 u76 76) u78 78),Z4544,(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨(R u93 Z1494 93),Z5593,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2421 109),(R Z6454 u88 88),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R u64 (R u63 Z3265 63) 64),Z7177,(R u64 (R u63 Z3265 63) 64),(R u64 (R u63 Z3265 63) 64)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5066 u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1765,(R Z5729 u103 103),Z1765,Z1765⟩,⟨(R u113 Z2615 113),Z6692,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3540,Z7358,Z3540,Z3540⟩⟩,⟨⟨(R Z1143 u88 88),Z5216,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u102 Z1970 102),Z5980,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R Z2835 u127 127),(R Z6825 u88 88),(R Z2835 u127 127),(R Z2835 u127 127)⟩,⟨Z3866,(R Z7648 u88 88),Z3866,Z3866⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3878,(R Z7656 u88 88),(R u65 Z19 65)⟩,⟨Z1149,Z5231,Z1149,Z1149⟩,⟨(R u102 Z1975 102),Z5988,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z2840,Z6831,Z2840,Z2840⟩⟩,⟨⟨Z218,Z4330,Z218,Z218⟩,⟨Z1359,Z5466,Z1359,Z1359⟩,⟨(R Z2240 u108 108),Z6170,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3023,Z7001,Z3023,Z3023⟩⟩,⟨⟨(R u12 Z519 12),(R Z4559 u103 103),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u93 Z1499 93),Z5602,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R (R Z2482 u108 108) u128 128),(R Z6464 u88 88),(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,⟨(R u64 (R u63 Z3270 63) 64),Z7204,(R u64 (R u63 Z3270 63) 64),(R u64 (R u63 Z3270 63) 64)⟩⟩,⟨⟨Z908,(R Z5089 u78 78),Z908,Z908⟩,⟨Z1791,Z5738,Z1791,Z1791⟩,⟨Z2649,Z6717,Z2649,Z2649⟩,⟨Z3569,Z7373,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4147 u78 78),Z7697,(R u1 Z36 1)⟩,⟨Z1200,Z5261,Z1200,Z1200⟩,⟨(R u8 Z2040 8),Z6024,(R u8 Z2040 8),(R u8 Z2040 8)⟩,⟨Z2863,Z6852,Z2863,Z2863⟩⟩,⟨⟨(R u8 Z309 8),Z4406,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1406,Z5501,Z1406,Z1406⟩,⟨(R u45 Z2297 45),(R Z6246 u88 88),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u44 Z3055 44),(R Z7056 u88 88),(R u44 Z3055 44),(R u44 Z3055 44)⟩⟩,⟨⟨(R u12 Z568 12),(R Z4626 u103 103),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u93 Z1535 93),Z5634,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2516 113),Z6512,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3318,Z7248,Z3318,Z3318⟩⟩,⟨⟨(R u84 Z971 84),(R Z5121 u78 78),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u44 Z1826 44),Z5774,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u84 Z2669 84),Z6744,(R u84 Z2669 84),(R u84 Z2669 84)⟩,⟨Z3620,(R Z7509 u88 88),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4182 u78 78),Z7739,(R u65 Z70 65)⟩,⟨(R u93 Z1292 93),Z5295,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2156,Z6072,Z2156,Z2156⟩,⟨(R u113 Z2939 113),Z6892,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u8 Z363 8),Z4458,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R Z1435 u20 20),Z5538,(R Z1435 u20 20),(R Z1435 u20 20)⟩,⟨(R u109 Z2322 109),(R Z6353 u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u64 (R u44 Z3071 44) 64),Z7092,(R u64 (R u44 Z3071 44) 64),(R u64 (R u44 Z3071 44) 64)⟩⟩,⟨⟨(R Z692 u16 16),Z4664,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1590 93),Z5666,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2550 113),Z6564,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3454,Z7307,Z3454,Z3454⟩⟩,⟨⟨(R (R u84 Z1040 84) u88 88),(R Z5151 u78 78),(R (R u84 Z1040 84) u88 88),(R (R u84 Z1040 84) u88 88)⟩,⟨Z1850,(R Z5833 u103 103),Z1850,Z1850⟩,⟨(R Z2757 u38 38),Z6769,(R Z2757 u38 38),(R Z2757 u38 38)⟩,⟨Z3726,Z7559,Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4227,Z7788,(R u65 Z117 65)⟩,⟨Z1329,Z5436,Z1329,Z1329⟩,⟨(R u44 Z2197 44),(R Z6122 u88 88),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z2984,Z6948,Z2984,Z2984⟩⟩,⟨⟨(R u12 Z472 12),(R Z4523 u103 103),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R (R u29 Z1483 29) u61 61),Z5572,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 (R u102 Z2363 102) 109),Z6420,(R u109 (R u102 Z2363 102) 109),(R u109 (R u102 Z2363 102) 109)⟩,⟨(R u64 Z3169 64),Z7131,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨Z776,Z4710,Z776,Z776⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5703,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2588 49),Z6620,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3498,(R Z7340 u88 88),Z3498,Z3498⟩⟩,⟨⟨Z1114,(R Z5179 u78 78),Z1114,Z1114⟩,⟨(R u102 Z1951 102),Z5866,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u102 Z2780 102),Z6807,(R u102 Z2780 102),(R u102 Z2780 102)⟩,⟨Z3823,Z7625,Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3883,(R Z7673 u88 88),(R u65 Z23 65)⟩,⟨Z1160,Z5240,Z1160,Z1160⟩,⟨Z1984,Z5996,Z1984,Z1984⟩,⟨(R u64 Z2845 64),Z6836,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨(R u65 Z233 65),Z4342,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1374,Z5471,Z1374,Z1374⟩,⟨(R u44 Z2247 44),(R Z6186 u88 88),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3034,Z7007,Z3034,Z3034⟩⟩,⟨⟨Z550,Z4567,Z550,Z550⟩,⟨(R u29 Z1503 29),Z5610,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2495 49),(R Z6476 u88 88),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R u64 (R u63 Z3274 63) 64),(R Z7227 u88 88),(R u64 (R u63 Z3274 63) 64),(R u64 (R u63 Z3274 63) 64)⟩⟩,⟨⟨(R u84 Z924 84),(R (R Z5094 u78 78) u103 103),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R Z1813 u103 103),Z5743,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R Z2653 u20 20),Z6723,(R Z2653 u20 20),(R Z2653 u20 20)⟩,⟨Z3578,Z7386,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4162 u78 78),Z7703,(R u1 Z42 1)⟩,⟨(R u8 Z1211 8),Z5271,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R u102 Z2068 102),Z6038,(R u102 Z2068 102),(R u102 Z2068 102)⟩,⟨Z2878,Z6858,Z2878,Z2878⟩⟩,⟨⟨Z343,Z4416,Z343,Z343⟩,⟨Z1410,Z5510,Z1410,Z1410⟩,⟨(R u45 Z2303 45),Z6256,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u64 Z3059 64),Z7060,(R u64 Z3059 64),(R u64 Z3059 64)⟩⟩,⟨⟨(R u44 (R u12 Z575 12) 44),(R Z4638 u103 103),(R u44 (R u12 Z575 12) 44),(R u44 (R u12 Z575 12) 44)⟩,⟨(R u29 Z1555 29),Z5640,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2521 113),Z6524,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3328,Z7255,Z3328,Z3328⟩⟩,⟨⟨(R u84 Z1019 84),(R Z5128 u78 78),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1830,Z5783,Z1830,Z1830⟩,⟨(R u84 Z2673 84),(R Z6752 u88 88),(R u84 Z2673 84),(R u84 Z2673 84)⟩,⟨Z3639,Z7522,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4202,Z7745,(R u1 Z89 1)⟩,⟨Z1307,Z5301,Z1307,Z1307⟩,⟨Z2172,Z6084,Z2172,Z2172⟩,⟨Z2959,(R Z6905 u88 88),Z2959,Z2959⟩⟩,⟨⟨(R u8 Z372 8),(R Z4483 u103 103),(R u8 Z372 8),(R u8 Z372 8)⟩,⟨(R u84 Z1444 84),Z5546,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u109 Z2326 109),Z6370,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3087,(R Z7108 u88 88),Z3087,Z3087⟩⟩,⟨⟨Z724,Z4683,Z724,Z724⟩,⟨(R u64 Z1624 64),Z5670,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u113 Z2554 113),Z6580,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3460,Z7312,Z3460,Z3460⟩⟩,⟨⟨(R u93 Z1070 93),(R Z5155 u78 78),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1857,Z5841,Z1857,Z1857⟩,⟨(R u102 Z2763 102),Z6774,(R u102 Z2763 102),(R u102 Z2763 102)⟩,⟨Z3741,(R Z7570 u88 88),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4239,Z7810,(R u65 Z127 65)⟩,⟨Z1335,Z5441,Z1335,Z1335⟩,⟨Z2215,Z6130,Z2215,Z2215⟩,⟨Z2989,Z6956,Z2989,Z2989⟩⟩,⟨⟨Z495,Z4531,Z495,Z495⟩,⟨(R u93 Z1487 93),Z5577,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z6434,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨(R Z3206 u128 128),Z7139,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u78 78) 80),Z4715,(R u80 (R (R Z826 u76 76) u78 78) 80),(R u80 (R (R Z826 u76 76) u78 78) 80)⟩,⟨Z1736,Z5711,Z1736,Z1736⟩,⟨(R u113 Z2602 113),Z6660,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3506,Z7345,Z3506,Z3506⟩⟩,⟨⟨Z1119,(R Z5184 u78 78),Z1119,Z1119⟩,⟨(R u102 Z1960 102),Z5960,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u63 Z2796 63),Z6816,(R u63 Z2796 63),(R u63 Z2796 63)⟩,⟨Z3847,(R Z7637 u88 88),Z3847,Z3847⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4122 u78 78),(R Z7680 u88 88),(R u65 Z27 65)⟩,⟨Z1170,Z5245,Z1170,Z1170⟩,⟨Z1999,Z6008,Z1999,Z1999⟩,⟨Z2850,Z6842,Z2850,Z2850⟩⟩,⟨⟨Z255,Z4362,Z255,Z255⟩,⟨Z1383,Z5490,Z1383,Z1383⟩,⟨(R u44 Z2253 44),Z6200,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨(R Z3047 u127 127),Z7037,(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨Z557,Z4576,Z557,Z557⟩,⟨(R u29 Z1508 29),Z5615,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2508 113),(R Z6482 u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R u64 Z3278 64),(R Z7232 u88 88),(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩,⟨⟨(R Z957 u20 20),(R Z5098 u78 78),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1818,Z5748,Z1818,Z1818⟩,⟨(R u84 Z2661 84),Z6731,(R u84 Z2661 84),(R u84 Z2661 84)⟩,⟨Z3594,Z7492,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4169 u78 78),Z7721,(R u65 Z62 65)⟩,⟨(R u8 Z1221 8),Z5275,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u109 Z2110 109),(R Z6054 u88 88),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R (R Z2892 u88 88) u128 128),Z6870,(R (R Z2892 u88 88) u128 128),(R (R Z2892 u88 88) u128 128)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z4430,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1414,Z5521,Z1414,Z1414⟩,⟨(R u109 Z2314 109),Z6274,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u64 Z3063 64),Z7082,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨(R u44 (R u12 Z585 12) 44),Z4654,(R u44 (R u12 Z585 12) 44),(R u44 (R u12 Z585 12) 44)⟩,⟨(R u29 Z1565 29),Z5645,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2525 49),Z6538,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3361,Z7263,Z3361,Z3361⟩⟩,⟨⟨(R u84 Z1029 84),(R Z5138 u78 78),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1834,(R Z5820 u103 103),Z1834,Z1834⟩,⟨(R u113 Z2708 113),Z6756,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3647,Z7531,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4210,Z7760,(R u1 Z99 1)⟩,⟨Z1316,Z5310,Z1316,Z1316⟩,⟨Z2182,Z6092,Z2182,Z2182⟩,⟨Z2969,Z6914,Z2969,Z2969⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),Z4500,(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨Z1452,(R Z5560 u103 103),Z1452,Z1452⟩,⟨(R u45 Z2335 45),(R Z6402 u88 88),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R (R Z3101 u108 108) u128 128),(R Z7116 u88 88),(R (R Z3101 u108 108) u128 128),(R (R Z3101 u108 108) u128 128)⟩⟩,⟨⟨(R Z748 u16 16),Z4695,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R Z1654 u88 88) u128 128),Z5690,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u113 Z2558 113),Z6588,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3465,Z7328,Z3465,Z3465⟩⟩,⟨⟨Z1095,(R (R Z5168 u78 78) u103 103),Z1095,Z1095⟩,⟨(R Z1866 u108 108),Z5850,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2771,(R Z6794 u88 88),Z2771,Z2771⟩,⟨Z3773,Z7588,Z3773,Z3773⟩⟩⟩,⟨⟨⟨Z141,Z4247,Z7835,Z141⟩,⟨Z1348,Z5450,Z1348,Z1348⟩,⟨Z2232,Z6138,Z2232,Z2232⟩,⟨Z2994,(R Z6974 u88 88),Z2994,Z2994⟩⟩,⟨⟨(R (R Z508 u76 76) u78 78),Z4539,(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨(R u93 Z1491 93),Z5582,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u63 (R u45 Z2398 45) 63),(R Z6449 u88 88),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨(R u64 (R u63 Z3216 63) 64),Z7165,(R u64 (R u63 Z3216 63) 64),(R u64 (R u63 Z3216 63) 64)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4724,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u102 Z1755 102),Z5715,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u113 Z2612 113),Z6678,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3533,Z7354,Z3533,Z3533⟩⟩,⟨⟨Z1139,(R Z5190 u78 78),Z1139,Z1139⟩,⟨(R u102 Z1966 102),Z5968,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨Z2817,(R Z6821 u88 88),Z2817,Z2817⟩,⟨Z3855,(R Z7643 u88 88),Z3855,Z3855⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4138 u78 78),Z7691,(R u65 Z31 65)⟩,⟨(R Z1196 u88 88),Z5252,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2003,Z6016,Z2003,Z2003⟩,⟨(R u64 Z2857 64),Z6846,(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨(R u102 Z292 102),Z4380,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1394,Z5496,Z1394,Z1394⟩,⟨(R u44 (R u12 Z2260 12) 44),Z6228,(R u44 (R u12 Z2260 12) 44),(R u44 (R u12 Z2260 12) 44)⟩,⟨(R Z3051 u127 127),Z7045,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R Z562 u76 76),Z4582,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1528 93),(R Z5628 u103 103),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2512 113),Z6494,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R u64 Z3282 64),Z7239,(R u64 Z3282 64),(R u64 Z3282 64)⟩⟩,⟨⟨Z962,(R Z5109 u78 78),Z962,Z962⟩,⟨Z1822,(R Z5766 u103 103),Z1822,Z1822⟩,⟨Z2665,Z6738,Z2665,Z2665⟩,⟨Z3614,(R Z7503 u88 88),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4174 u78 78),Z7735,(R u65 Z66 65)⟩,⟨(R u29 Z1266 29),(R Z5290 u103 103),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2136,Z6064,Z2136,Z2136⟩,⟨(R u113 Z2927 113),Z6876,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u8 Z356 8),Z4449,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R u12 Z1423 12),Z5528,(R u12 Z1423 12),(R u12 Z1423 12)⟩,⟨(R u109 Z2318 109),Z6284,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3067,Z7086,Z3067,Z3067⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4659,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5653,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u49 Z2530 49),Z6552,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3434,Z7278,Z3434,Z3434⟩⟩,⟨⟨(R (R u84 Z1036 84) u88 88),(R Z5145 u78 78),(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,⟨(R u44 Z1838 44),(R Z5826 u103 103),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2734,Z6761,Z2734,Z2734⟩,⟨Z3684,Z7542,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4216,Z7773,(R u1 Z103 1)⟩,⟨Z1323,Z5427,Z1323,Z1323⟩,⟨(R Z2186 u108 108),Z6108,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z2975,Z6924,Z2975,Z2975⟩⟩,⟨⟨(R u65 Z446 65),Z4508,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1470 29),Z5566,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 (R u102 Z2357 102) 109),Z6412,(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7124,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u80 Z757 80),Z4700,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5698,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2577 49),Z6610,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3491,(R Z7334 u88 88),Z3491,Z3491⟩⟩,⟨⟨Z1102,(R Z5173 u78 78),Z1102,Z1102⟩,⟨(R Z1870 u108 108),Z5858,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u102 Z2776 102),Z6801,(R u102 Z2776 102),(R u102 Z2776 102)⟩,⟨Z3797,Z7597,Z3797,Z3797⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4318,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1355,Z5458,Z1355,Z1355⟩,⟨(R Z2236 u108 108),Z6154,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u63 Z3005 63),Z6990,(R u63 Z3005 63),(R u63 Z3005 63)⟩⟩,⟨⟨Z512,Z4546,Z512,Z512⟩,⟨(R u93 Z1495 93),Z5594,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2435,(R Z6456 u88 88),Z2435,Z2435⟩,⟨(R u64 (R u63 Z3266 63) 64),Z7178,(R u64 (R u63 Z3266 63) 64),(R u64 (R u63 Z3266 63) 64)⟩⟩,⟨⟨Z883,(R Z5067 u78 78),Z883,Z883⟩,⟨Z1770,(R Z5730 u103 103),Z1770,Z1770⟩,⟨(R u113 Z2616 113),Z6696,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3542,Z7360,Z3542,Z3542⟩⟩,⟨⟨(R Z1144 u88 88),Z5218,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u102 Z1971 102),(R Z5981 u88 88),(R u102 Z1971 102),(R u102 Z1971 102)⟩,⟨(R Z2836 u103 103),(R Z6826 u88 88),(R Z2836 u103 103),(R Z2836 u103 103)⟩,⟨Z3868,(R Z7650 u88 88),Z3868,Z3868⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29043 ok29043)
