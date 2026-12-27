import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s25730 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 963875879145463872) (lf 57349) (lf 57349)) (node (lf 1351843) (lf 864783492532666408) (lf 1351843) (lf 1351843)) (node (lf 15638143113) (lf 7969822192339821985828) (lf 15638143113) (lf 15638143113)) (lf 141303419363561)) (node (node (lf 9740061023700435124228) (lf 8855211853688846254096) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 15772016811) (lf 12080037940) (lf 15772016811) (lf 15772016811)) (lf 9003002017000365523092) (lf 3416479)) (node (node (lf 11745353871) (lf 963853888912982040) (lf 11745353871) (lf 11745353871)) (node (lf 9002839869819446395028) (lf 81372987424776) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 1843297) (lf 3227975)) (node (node (lf 87421443301511) (lf 7084306415907579953182) (lf 87421443301511) (lf 87421443301511)) (node (lf 1564735) (lf 107762206408726) (lf 1564735) (lf 1564735)) (lf 16577847527) (lf 10939924496))) (node (node (node (lf 1335435) (lf 1080980471888609364) (lf 1335435) (lf 1335435)) (node (lf 125906229436549) (lf 810742496027377708) (lf 125906229436549) (lf 125906229436549)) (node (lf 59928551661581) (lf 134152767569976) (lf 59928551661581) (lf 59928551661581)) (lf 1108019665060905138)) (node (node (lf 11342585993) (lf 864770298393133072) (lf 11342585993) (lf 11342585993)) (node (lf 130303739076749) (lf 963875879145439286) (lf 130303739076749) (lf 130303739076749)) (lf 1108004270019068102) (lf 3424537)) (node (node (lf 14161191059) (lf 7895918118056491204636) (lf 14161191059) (lf 14161191059)) (node (lf 31339772813337) (lf 107761266884616) (lf 31339772813337) (lf 31339772813337)) (lf 106994141370981130044981282) (lf 3359067)) (node (node (lf 48929945346057) (lf 783713201681711134) (lf 48929945346057) (lf 48929945346057)) (node (lf 11806492703664705601592) (lf 1359910) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 1080992019110461608) (lf 89620667088924))) (node (node (node (lf 10000343173) (lf 684626311821590544) (lf 10000343173) (lf 10000343173)) (node (lf 1035923583015338118) (lf 116559775957036) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5839167571) (lf 7969876246530466807864) (lf 5839167571) (lf 5839167571)) (lf 16577781975)) (node (node (lf 42334217805837) (lf 702645108377616408) (lf 42334217805837) (lf 42334217805837)) (node (lf 855780147877691534) (lf 16107044918) (lf 855780147877691534) (lf 855780147877691534)) (lf 15101272277) (lf 3309867)) (node (node (lf 99516071190675) (lf 7084333436405832597532) (lf 99516071190675) (lf 99516071190675)) (node (lf 864792845361676440) (lf 129751768203276) (lf 864792845361676440) (lf 864792845361676440)) (lf 1876069) (lf 3228009)) (node (node (lf 828746454143238280) (lf 1080950779504148510) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1614019) (lf 108863999754296) (lf 1614019) (lf 1614019)) (lf 132507057823917) (lf 954849988058832926))) (node (node (node (lf 4764917767) (lf 711647909585862672) (lf 4764917767) (lf 4764917767)) (node (lf 128105521160357) (lf 7896071250339426730030) (lf 128105521160357) (lf 128105521160357)) (lf 102762974726246480931749908) (lf 16510730430)) (node (node (lf 25840603766799) (lf 8264916047727113371672) (lf 25840603766799) (lf 25840603766799)) (node (lf 31339638464533) (lf 14227767372) (lf 31339638464533) (lf 31339638464533)) (lf 6510321741) (lf 3473723)) (node (node (lf 7822122132367603810436) (lf 963856087936237596) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 4362575917) (lf 127553281785876) (lf 4362575917) (lf 4362575917)) (lf 16443547845) (lf 3416479)) (node (node (lf 990895282651824268) (lf 8855401012569777553438) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 12027736550504384708614) (lf 130856380121176) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 16175194287) (lf 1008901984982138926)))) (node (node (node (node (lf 548883) (lf 116553870311491) (lf 548883) (lf 548883)) (node (lf 1351717) (lf 1008898681950797864) (lf 1351717) (lf 1351717)) (node (lf 127557845958792) (lf 118758396592166) (lf 127557845958792) (lf 127557845958792)) (lf 132507124990184)) (node (node (lf 84122371432583) (lf 8855220860888101011472) (lf 84122371432583) (lf 84122371432583)) (node (lf 59926403964965) (lf 105565196386356) (lf 59926403964965) (lf 59926403964965)) (lf 65427317923927) (lf 3490055)) (node (node (lf 1140973577) (lf 8265096191712208519192) (lf 1140973577) (lf 1140973577)) (node (lf 65424767508519) (lf 1114120) (lf 65424767508519) (lf 65424767508519)) (lf 141302345474265) (lf 3457357)) (node (node (lf 118208171532423) (lf 6641602572536254922782) (lf 118208171532423) (lf 118208171532423)) (node (lf 4228309039) (lf 134150485868566) (lf 4228309039) (lf 4228309039)) (lf 15503777959) (lf 878287699444989976))) (node (node (node (lf 7158066364012550996100) (lf 14228676692) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8412526037914533249156) (lf 864785690750533676) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 16040648847) (lf 140750776959046) (lf 16040648847) (lf 16040648847)) (lf 7852433461)) (node (node (lf 9597722763) (lf 105562780467216) (lf 9597722763) (lf 9597722763)) (node (lf 1062952877763674252) (lf 117653516156982) (lf 1062952877763674252) (lf 1062952877763674252)) (lf 1108003719927611542) (lf 3473693)) (node (node (lf 1220629) (lf 7084306414808068325404) (lf 1220629) (lf 1220629)) (node (lf 35737953542185) (lf 130851011411976) (lf 35737953542185) (lf 35737953542185)) (lf 1876163) (lf 3539291)) (node (node (lf 48932092846101) (lf 8855220868584682405918) (lf 48932092846101) (lf 48932092846101)) (node (lf 141300197744825) (lf 129753513033766) (lf 141300197744825) (lf 141300197744825)) (lf 15906726059) (lf 954852741669879836))) (node (node (node (lf 11074117765) (lf 5829873768000938803216) (lf 11074117765) (lf 11074117765)) (node (lf 57727112241189) (lf 123156845821996) (lf 57727112241189) (lf 57727112241189)) (node (lf 16309215443) (lf 9002983986652628320312) (lf 16309215443) (lf 16309215443)) (lf 1711438234930479196)) (node (node (lf 95118293049483) (lf 6346391613663047041048) (lf 95118293049483) (lf 95118293049483)) (node (lf 1071961176664227982) (lf 12885524544) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 1008925627905638552) (lf 3359023)) (node (node (lf 117110136283283) (lf 95667980976156) (lf 117110136283283) (lf 117110136283283)) (node (lf 516147) (lf 82472901722126) (lf 516147) (lf 516147)) (lf 7852630117) (lf 3162479)) (node (node (lf 972878684850667656) (lf 8265006123018195828766) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 11953868503918561476612) (lf 130854232637496) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 130307833233580) (lf 10603749406))) (node (node (node (lf 10134560903) (lf 8855148803294062952464) (lf 10134560903) (lf 10134560903)) (node (lf 1044936279962468516) (lf 954858784151928878) (lf 1044936279962468516) (lf 1044936279962468516)) (lf 121510599237781) (lf 8657838145)) (node (node (lf 96216999387275) (lf 8264925054926368129048) (lf 96216999387275) (lf 96216999387275)) (node (lf 93091568025198314593337380) (lf 15033172044) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 761941) (lf 3408193)) (node (node (lf 7822230220957885309060) (lf 7896161312436369653788) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 4094074909) (lf 107762072190996) (lf 4094074909) (lf 4094074909)) (lf 7986815079) (lf 3539325)) (node (node (lf 1288081174635470870) (lf 131951999451166) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 14430036103) (lf 134155988795496) (lf 14430036103) (lf 14430036103)) (lf 16040911023) (lf 864790095440904244)))) (node (node (node (node (lf 1204357) (lf 123158389325900) (lf 1204357) (lf 1204357)) (node (lf 88255274414894044026257412) (lf 117659019165736) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1925323) (lf 140748629475366) (lf 1925323) (lf 1925323)) (lf 1990771)) (node (node (lf 84122371432581) (lf 8855247882485865283600) (lf 84122371432581) (lf 84122371432581)) (node (lf 11068532857727317475340) (lf 1080962874132234292) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 103367511432038939215151126) (lf 3293449)) (node (node (lf 79724123619464) (lf 117657945423896) (lf 79724123619464) (lf 79724123619464)) (node (lf 93694038668630720082395158) (lf 129751499767816) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 17181712604) (lf 3293521)) (node (node (lf 963853893275631750) (lf 7822194193255813709854) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 12953575583) (lf 108861718052886) (lf 12953575583) (lf 12953575583)) (lf 1621353597059760168) (lf 954852741401444376))) (node (node (node (lf 2483101701) (lf 14362001475) (lf 2483101701) (lf 2483101701)) (node (lf 56628003266567) (lf 7896071249239915102252) (lf 56628003266567) (lf 56628003266567)) (node (lf 15973531790) (lf 130857453863016) (lf 15973531790) (lf 15973531790)) (lf 134706416615604)) (node (node (lf 13624270987) (lf 8265096187314162008080) (lf 13624270987) (lf 13624270987)) (node (lf 25841409253391) (lf 1008922871206674486) (lf 25841409253391) (lf 25841409253391)) (lf 53332287348761) (lf 3408159)) (node (node (lf 46732801155093) (lf 6420241642551826022428) (lf 46732801155093) (lf 46732801155093)) (node (lf 106115288703145) (lf 8707691939896383438856) (lf 106115288703145) (lf 106115288703145)) (lf 1892547) (lf 3440993)) (node (node (lf 84122774184073) (lf 7896017198347805163550) (lf 84122774184073) (lf 84122774184073)) (node (lf 1153027620231151800) (lf 1769560) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 7584194667) (lf 1008913529384468508))) (node (node (node (lf 13221798021) (lf 7084252365015470014480) (lf 13221798021) (lf 13221798021)) (node (lf 57728185999397) (lf 8855247898978539700270) (lf 57728185999397) (lf 57728185999397)) (lf 1744981) (lf 1711431637323710524)) (node (node (lf 95118293049477) (lf 7084261376612771282968) (lf 95118293049477) (lf 95118293049477)) (node (lf 92487031301390908245950482) (lf 116561118134336) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (lf 680011) (lf 3375413)) (node (node (lf 99516071190661) (lf 98966515908636) (lf 99516071190661) (lf 99516071190661)) (node (lf 1564861) (lf 127552879132686) (lf 1564861) (lf 1564861)) (lf 6778560549) (lf 3482023)) (node (node (lf 1279072875734867988) (lf 963857187447865374) (lf 1279072875734867988) (lf 1279072875734867988)) (node (lf 14295801989) (lf 127556503011396) (lf 14295801989) (lf 14295801989)) (lf 1648379043718709294) (lf 94568939356204))) (node (node (node (lf 11208351879) (lf 756683907336044560) (lf 11208351879) (lf 11208351879)) (node (lf 1044936279962452104) (lf 116559910174766) (lf 1044936279962452104) (lf 1044936279962452104)) (lf 134705007206597) (lf 17248821441)) (node (node (lf 9731956871) (lf 98966247473176) (lf 9731956871) (lf 9731956871)) (node (lf 103916265447589) (lf 123159530176596) (lf 103916265447589) (lf 103916265447589)) (lf 761885) (lf 3522881)) (node (node (lf 47832447000599) (lf 8855401011470265925660) (lf 47832447000599) (lf 47832447000599)) (node (lf 499741) (lf 134150351650836) (lf 499741) (lf 499741)) (lf 7449927751) (lf 783715955024183312)) (node (node (lf 10671538318) (lf 7084333443002902364200) (lf 10671538318) (lf 10671538318)) (node (lf 15637995717) (lf 140753863966836) (lf 15637995717) (lf 15637995717)) (lf 7584211053) (lf 12080021539)))) (node (node (node (node (lf 1204359) (lf 622659) (lf 1204359) (lf 1204359)) (node (lf 99517145063557) (lf 7084333445201925619756) (lf 99517145063557) (lf 99517145063557)) (node (lf 5167996941) (lf 118759604551736) (lf 5167996941) (lf 5167996941)) (lf 16443662547)) (node (node (lf 10268778629) (lf 954842291477331984) (lf 10268778629) (lf 10268778629)) (node (lf 95119232770189) (lf 117659824472116) (lf 95119232770189) (lf 95119232770189)) (lf 135804250415303) (lf 3178773)) (node (node (lf 9731932296) (lf 6346391615862070296604) (lf 9731932296) (lf 9731932296)) (node (lf 93696104730989123407757334) (lf 90169080578056) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 876647) (lf 3359063)) (node (node (lf 13745439023113) (lf 94568603549726) (lf 13745439023113) (lf 13745439023113)) (node (lf 1564831) (lf 1343524) (lf 1564831) (lf 1564831)) (lf 16175145189) (lf 10201096216))) (node (node (node (lf 2483200005) (lf 15033983072) (lf 2483200005) (lf 2483200005)) (node (lf 783718705347707014) (lf 963864884029259820) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 7583932433) (lf 140753327095916) (lf 7583932433) (lf 7583932433)) (lf 2023543)) (node (node (lf 24740957921293) (lf 123154966773776) (lf 24740957921293) (lf 24740957921293)) (node (lf 11142328850567594852366) (lf 1080981565829988406) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 119311441764505) (lf 3522847)) (node (node (lf 83418980840616371656237074) (lf 8264916049926136627228) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 105565532881064) (lf 1146892) (lf 105565532881064) (lf 105565532881064)) (lf 1925283) (lf 3162467)) (node (node (lf 101715094446217) (lf 864777994169139230) (lf 101715094446217) (lf 101715094446217)) (node (lf 565315) (lf 1998964) (lf 565315) (lf 565315)) (lf 62129722466349) (lf 13087506460))) (node (node (node (lf 2617319431) (lf 6198817656675055681552) (lf 2617319431) (lf 2617319431)) (node (lf 101716168335497) (lf 1008901980485500974) (lf 101716168335497) (lf 101716168335497)) (lf 64327135043605) (lf 17181884654)) (node (node (lf 774704907479523466) (lf 86871619387416) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 1482805) (lf 8855446067257749012544) (lf 1482805) (lf 1482805)) (lf 1728715) (lf 3408183)) (node (node (lf 117108525670533) (lf 7896071240443822080028) (lf 117108525670533) (lf 117108525670533)) (node (lf 1564843) (lf 101165002326036) (lf 1564843) (lf 1564843)) (lf 15638241445) (lf 3187075)) (node (node (lf 103364630315148) (lf 8265096195010743402526) (lf 103364630315148) (lf 103364630315148)) (node (lf 56630687883271) (lf 134153707094086) (lf 56630687883271) (lf 56630687883271)) (lf 16175194343) (lf 11543273516))) (node (node (node (lf 13356032135) (lf 774698304369164304) (lf 13356032135) (lf 13356032135)) (node (lf 90068884478223274941366282) (lf 123156980039726) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 9003002018649834406084) (lf 3187075)) (node (node (lf 10671480971) (lf 7822284261949826400280) (lf 10671480971) (lf 10671480971)) (node (lf 134702322458773) (lf 131956428636256) (lf 134702322458773) (lf 134702322458773)) (lf 123160135106716) (lf 3227973)) (node (node (lf 84023517546408279848181778) (lf 131951865233436) (lf 84023517546408279848181778) (lf 84023517546408279848181778)) (node (lf 12685058221) (lf 9003074038853966594068) (lf 12685058221) (lf 12685058221)) (lf 16040927463) (lf 963849490866397200)) (node (node (lf 303139) (lf 98967321215016) (lf 303139) (lf 303139)) (node (lf 15637995657) (lf 127554355527716) (lf 15637995657) (lf 15637995657)) (lf 8657969261) (lf 107215269134390))))) (node (node (node (node (node (lf 155653) (lf 1008911880586788928) (lf 155653) (lf 155653)) (node (lf 1368227) (lf 7896071247040891846696) (lf 1368227) (lf 1368227)) (node (lf 127557845958852) (lf 9003074047650059616292) (lf 127557845958852) (lf 127557845958852)) (lf 141303419347177)) (node (node (lf 9740061028098481635332) (lf 94567664025616) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 15771984011) (lf 864790089602433076) (lf 15771984011) (lf 15771984011)) (lf 9003002018649834291348) (lf 3449251)) (node (node (lf 6420178585566483398790) (lf 1008889885857775640) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 9002857884217955877012) (lf 82472499068936) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 6510338137) (lf 3293511)) (node (node (lf 118208171548823) (lf 756691603917439006) (lf 118208171548823) (lf 118208171548823)) (node (lf 4362592311) (lf 118757322850326) (lf 4362592311) (lf 4362592311)) (lf 16040911015) (lf 9664225296))) (node (node (node (lf 1597579) (lf 14227767331) (lf 1597579) (lf 1597579)) (node (lf 6641602578041397330052) (lf 7822230229749414133804) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 100344827939107644646129676) (lf 140749837434936) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 2007157)) (node (node (lf 11342651529) (lf 7822284257551779889168) (lf 11342651529) (lf 11342651529)) (node (lf 846771849111306380) (lf 1008911876090232886) (lf 846771849111306380) (lf 846771849111306380)) (lf 972895731106496662) (lf 3375389)) (node (node (lf 12013723795) (lf 8264852999531353325596) (lf 12013723795) (lf 12013723795)) (node (lf 35737953558569) (lf 118756383326216) (lf 35737953558569) (lf 35737953558569)) (lf 1892581) (lf 3391835)) (node (node (lf 48932092846103) (lf 7822203200455068467230) (lf 48932092846103) (lf 48932092846103)) (node (lf 1441222253865320508) (lf 101166210285606) (lf 1441222253865320508) (lf 1441222253865320508)) (lf 7449976939) (lf 864780749122306076))) (node (node (node (lf 11074084997) (lf 684626313297985552) (lf 11074084997) (lf 11074084997)) (node (lf 1384489) (lf 8855401020266358947884) (lf 1384489) (lf 1384489)) (node (lf 14430150867) (lf 9002893914660080746552) (lf 14430150867) (lf 14430150867)) (lf 135805928259798)) (node (node (lf 81000834017446539126980612) (lf 8264843990133075312664) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1071961176664260774) (lf 963875879145537600) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 123709622493337) (lf 3375405)) (node (node (lf 117108257235091) (lf 7895990175650529263644) (lf 117108257235091) (lf 117108257235091)) (node (lf 516157) (lf 134149814779916) (lf 516157) (lf 516157)) (lf 7852597349) (lf 3309929)) (node (node (lf 972861642219094152) (lf 10603642910) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1630403) (lf 118759604551736) (lf 1630403) (lf 1630403)) (lf 131957302051044) (lf 963877533244899358))) (node (node (node (lf 4765048839) (lf 7084261372214724771856) (lf 4765048839) (lf 4765048839)) (node (lf 128104447385737) (lf 8265006131814288850990) (lf 128104447385737) (lf 128104447385737)) (lf 119311307530389) (lf 2105473)) (node (node (lf 25840603750411) (lf 94568200896536) (lf 25840603750411) (lf 25840603750411)) (node (lf 64325255864357) (lf 1080981565829988428) (lf 64325255864357) (lf 64325255864357)) (lf 794717) (lf 3506491)) (node (node (lf 7822230220957885309074) (lf 1008892084881031196) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 4362575901) (lf 129752305074196) (lf 4362575901) (lf 4362575901)) (lf 16443547813) (lf 3441021)) (node (node (lf 1302559) (lf 117658348077086) (lf 1302559) (lf 1302559)) (node (lf 1761479) (lf 134154915053656) (lf 1761479) (lf 1761479)) (lf 1958123) (lf 1080959575597277230)))) (node (node (node (node (lf 77978150488493595035746308) (lf 116561319460940) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 29140078370853) (lf 11274911784) (lf 29140078370853) (lf 29140078370853)) (node (lf 127557845942408) (lf 127554489745446) (lf 127557845942408) (lf 127557845942408)) (lf 140753663541484)) (node (node (lf 9731907719) (lf 95667175669776) (lf 9731907719) (lf 9731907719)) (node (lf 59926403915789) (lf 954862082686812212) (lf 59926403915789) (lf 59926403915789)) (lf 48934106488855) (lf 3178761)) (node (node (lf 1140957193) (lf 116558433779736) (lf 1140957193) (lf 1140957193)) (node (lf 30239992635415) (lf 101164197019656) (lf 30239992635415) (lf 30239992635415)) (lf 140752589652184) (lf 3178833)) (node (node (lf 711652314142883974) (lf 774706000950558750) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 4228309023) (lf 140747555733526) (lf 4228309023) (lf 4228309023)) (lf 9076870068535266164902) (lf 810737553325326360))) (node (node (node (lf 1089541) (lf 1080981565829988419) (lf 1089541) (lf 1089541)) (node (lf 8412526040113556504708) (lf 1008900880973873196) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15973564614) (lf 134154915053656) (lf 15973564614) (lf 15973564614)) (lf 134706483601589)) (node (node (lf 11476770955) (lf 954842291477512208) (lf 11476770955) (lf 11476770955)) (node (lf 8707709974640019669132) (lf 123151745384502) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 1777753) (lf 3490077)) (node (node (lf 29139004465171) (lf 756690504405811228) (lf 29139004465171) (lf 29139004465171)) (node (lf 35737953542169) (lf 134149546344456) (lf 35737953542169) (lf 35737953542169)) (lf 1876131) (lf 3318163)) (node (node (lf 48932092846089) (lf 95668115193886) (lf 48932092846089) (lf 48932092846089)) (node (lf 141300197728441) (lf 1507384) (lf 141300197728441) (lf 141300197728441)) (lf 16040943787) (lf 954870333855924252))) (node (node (node (lf 13221601413) (lf 6198808649475800924176) (lf 13221601413) (lf 13221601413)) (node (lf 31338833174537) (lf 131952938975276) (lf 31338833174537) (lf 31338833174537)) (node (lf 14430134419) (lf 9003074065242245660740) (lf 14430134419) (lf 14430134419)) (lf 1711438234930479164)) (node (node (lf 86321394720901) (lf 6420178589958019465240) (lf 86321394720901) (lf 86321394720901)) (node (lf 1466419) (lf 7896161332227578953792) (lf 1466419) (lf 1466419)) (lf 778333) (lf 3457327)) (node (node (lf 86321931657349) (lf 810733699934355484) (lf 86321931657349) (lf 86321931657349)) (node (lf 516139) (lf 1163278) (lf 516139) (lf 516139)) (lf 7315693637) (lf 3244399)) (node (node (lf 972878684850651272) (lf 8855301933377975222302) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 11953940561512599404548) (lf 134152767569976) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 131957302001836) (lf 11275624488))) (node (node (node (lf 11208302727) (lf 86871082516496) (lf 11208302727) (lf 11208302727)) (node (lf 1044928033423917192) (lf 1008901980485681198) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 134704738771141) (lf 70926084087873)) (node (node (lf 9731956875) (lf 8855220865286147522584) (lf 9731956875) (lf 9731956875)) (node (lf 93091568025198314593337364) (lf 16107044940) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 6241820701) (lf 3440961)) (node (node (lf 1237015) (lf 8265096193911231774748) (lf 1237015) (lf 1237015)) (node (lf 499765) (lf 108861583835156) (lf 499765) (lf 499765)) (lf 7047274567) (lf 3383707)) (node (node (lf 1288081174635470862) (lf 774711499985092648) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 15503909063) (lf 134156257230956) (lf 15503909063) (lf 15503909063)) (lf 1958063) (lf 107214463926324)))) (node (node (node (node (lf 1335429) (lf 131952334995532) (lf 1335429) (lf 1335429)) (node (lf 99517413531813) (lf 8855446054063609479208) (lf 99517413531813) (lf 99517413531813)) (node (lf 1663115) (lf 7969822193439333613606) (lf 1663115) (lf 1663115)) (lf 7986913395)) (node (node (lf 92918464454789) (lf 98965710602256) (lf 92918464454789) (lf 92918464454789)) (node (lf 11068532865973856059404) (lf 12080218164) (lf 11068532865973856059404) (lf 11068532865973856059404)) (lf 103367511405016791359471638) (lf 3326217)) (node (node (lf 79724123619464) (lf 8855446045267516456984) (lf 79724123619464) (lf 79724123619464)) (node (lf 93696104730989123407855654) (lf 130851011411976) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 17181712600) (lf 3375445)) (node (node (lf 963857191877664902) (lf 7895981169550786134046) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 1581247) (lf 130851950936086) (lf 1581247) (lf 1581247)) (lf 1621357445551800360) (lf 963853888912908312))) (node (node (node (lf 4630585349) (lf 14362894422) (lf 4630585349) (lf 4630585349)) (node (lf 88859811120682653817520134) (lf 8265006130714777223212) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 130855441318030) (lf 134155988795496) (lf 130855441318030) (lf 130855441318030)) (lf 134706416484532)) (node (node (lf 909820592747806859) (lf 8855391997673941401616) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 61026049777679) (lf 1080980466318344246) (lf 61026049777679) (lf 61026049777679)) (lf 53332287332377) (lf 3440927)) (node (node (lf 29139004465157) (lf 7084324429206577840156) (lf 29139004465157) (lf 29139004465157)) (node (lf 106115288703129) (lf 9003074032256896827400) (lf 106115288703129) (lf 106115288703129)) (lf 1892515) (lf 3490145)) (node (node (lf 101715094462613) (lf 8264952079822667284510) (lf 101715094462613) (lf 101715094462613)) (node (lf 140750441922748) (lf 1900648) (lf 140750441922748) (lf 140750441922748)) (lf 7584194661) (lf 1080971123422527516))) (node (node (node (lf 7231862348606289805445) (lf 702640711807500304) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 57727112224777) (lf 98967723868206) (lf 57727112224777) (lf 57727112224777)) (lf 64327403610181) (lf 17249001711)) (node (node (lf 6346382602072256233604) (lf 711652309108768792) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12148170899) (lf 8265105220901695832128) (lf 12148170899) (lf 12148170899)) (lf 1558297154291384394) (lf 3391797)) (node (node (lf 117108257235077) (lf 85767007682588) (lf 117108257235077) (lf 117108257235077)) (node (lf 1548467) (lf 82473304375316) (lf 1548467) (lf 1548467)) (lf 15906709733) (lf 3162487)) (node (node (lf 1279072875734867980) (lf 1008893184392658974) (lf 1279072875734867980) (lf 1279072875734867980)) (node (lf 15369543813) (lf 129755526299716) (lf 15369543813) (lf 15369543813)) (lf 1648379043718676526) (lf 1080958479508570156))) (node (node (node (lf 13355835527) (lf 8264898028930557345808) (lf 13355835527) (lf 13355835527)) (node (lf 1400875) (lf 8855401021365870575662) (lf 1400875) (lf 1400875)) (lf 121510330671253) (lf 141303419248833)) (node (node (lf 96217938927759) (lf 83567984427032) (lf 96217938927759) (lf 96217938927759)) (node (lf 101716973625493) (lf 131955623329876) (lf 101716973625493) (lf 101716973625493)) (lf 15101305045) (lf 3547567)) (node (node (lf 47830836371475) (lf 117658213859356) (lf 47830836371475) (lf 47830836371475)) (node (lf 12953559221) (lf 140747421515796) (lf 12953559221) (lf 12953559221)) (lf 7449927719) (lf 79168461365264)) (node (node (lf 12751986838) (lf 8264925063722461151272) (lf 12751986838) (lf 12751986838)) (node (lf 13356277897) (lf 91270471270436) (lf 13356277897) (lf 13356277897)) (lf 7584211049) (lf 12080930868)))) (node (node (node (node (lf 1335431) (lf 1597516) (lf 1335431) (lf 1335431)) (node (lf 125906229469349) (lf 8264925065921484406828) (lf 125906229469349) (lf 125906229469349)) (node (lf 7315497029) (lf 127555697705016) (lf 7315497029) (lf 7315497029)) (lf 16577880275)) (node (node (lf 11342520453) (lf 1008885487811084304) (lf 11342520453) (lf 11342520453)) (node (lf 130303739125925) (lf 123157382692916) (lf 130303739125925) (lf 130303739125925)) (lf 135804250415255) (lf 3195157)) (node (node (lf 1543675923) (lf 6641539521041959993372) (lf 1543675923) (lf 1543675923)) (node (lf 1515577) (lf 7969732104954111623176) (lf 1515577) (lf 1515577)) (lf 843843) (lf 3408215)) (node (node (lf 31337759301653) (lf 6641611579735509680158) (lf 31337759301653) (lf 31337759301653)) (node (lf 1581121) (lf 118758262374436) (lf 1581121) (lf 1581121)) (lf 132506789388457) (lf 13087473688))) (node (node (node (lf 4630683653) (lf 16107462768) (lf 4630683653) (lf 4630683653)) (node (lf 1035923583082487970) (lf 1008900880974053420) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 7584096273) (lf 134156391448686) (lf 7584096273) (lf 7584096273)) (lf 1684411689229664342)) (node (node (lf 42333143965709) (lf 131951059927056) (lf 42333143965709) (lf 42333143965709)) (node (lf 96218744414351) (lf 14362001462) (lf 96218744414351) (lf 96218744414351)) (lf 15101272279) (lf 3195173)) (node (node (lf 83418980840614172431630340) (lf 8855211860285916020764) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 105565532881048) (lf 101164465455116) (lf 105565532881048) (lf 105565532881048)) (lf 1990851) (lf 3195235)) (node (node (lf 119307280490633) (lf 86866519310366) (lf 119307280490633) (lf 119307280490633)) (node (lf 581699) (lf 2015350) (lf 581699) (lf 581699)) (lf 7315497005) (lf 89620801306654))) (node (node (node (lf 4764803079) (lf 6346391609265000529936) (lf 4764803079) (lf 4764803079)) (node (lf 128105521160359) (lf 1080959575597170734) (lf 128105521160359) (lf 128105521160359)) (lf 102762974726248130400632900) (lf 140753999085758)) (node (node (lf 774704907278172292) (lf 8264898033328603856920) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 31339638579237) (lf 123158187999296) (lf 31339638579237) (lf 31339638579237)) (lf 14765670602) (lf 3424567)) (node (node (lf 117110136348821) (lf 8265006121918684200988) (lf 117110136348821) (lf 117110136348821)) (node (lf 1466539) (lf 107762072190996) (lf 1466539) (lf 1466539)) (lf 16443613413) (lf 3219847)) (node (node (lf 120956816359564) (lf 8855392005370522796062) (lf 120956816359564) (lf 120956816359564)) (node (lf 1468220762288046086) (lf 140750776959046) (lf 1468220762288046086) (lf 1468220762288046086)) (lf 132507192058031) (lf 95668450803758))) (node (node (node (lf 1122313) (lf 7084324422609508073488) (lf 1122313) (lf 1122313)) (node (lf 11745468587) (lf 131953073193006) (lf 11745468587) (lf 11745468587)) (lf 8117540287063797563540) (lf 3227907)) (node (node (lf 11745222795) (lf 7896071238244798824472) (lf 11745222795) (lf 11745222795)) (node (lf 6936804533563976614036) (lf 76974940848136) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 6510338135) (lf 3293509)) (node (node (lf 84023517546408279848181766) (lf 6346436652957855711262) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12685058205) (lf 91269531746326) (lf 12685058205) (lf 12685058205)) (lf 16577798375) (lf 963877532305375248)) (node (node (lf 319523) (lf 864783491727278120) (lf 319523) (lf 319523)) (node (lf 15638143173) (lf 129753378816036) (lf 15638143173) (lf 15638143173)) (lf 8657969257) (lf 1335350))))) (node (node (node (node (node (lf 548869) (lf 12886237248) (lf 548869) (lf 548869)) (node (lf 1400995) (lf 8265006128515753967656) (lf 1400995) (lf 1400995)) (node (lf 118760544960648) (lf 101166210285606) (lf 118760544960648) (lf 118760544960648)) (lf 1153054011731837160)) (node (node (lf 9740061028098951421958) (lf 783705505100316688) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 8633859947400709554314) (lf 7896071253637961613364) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 1761367) (lf 3514795)) (node (node (lf 1187857) (lf 1080947480969445400) (lf 1187857) (lf 1187857)) (node (lf 9002857885867424645268) (lf 9002686722688942260232) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 8657838169) (lf 3162443)) (node (node (lf 118207768879239) (lf 8264898036627138740254) (lf 118207768879239) (lf 118207768879239)) (node (lf 4362592303) (lf 129752439291926) (lf 4362592303) (lf 4362592303)) (lf 16577781959) (lf 13087408144))) (node (node (node (lf 1335443) (lf 14228414548) (lf 1335443) (lf 1335443)) (node (lf 8412526040113757855906) (lf 8855247897879028072492) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 13624729743) (lf 134153572876356) (lf 13624729743) (lf 13624729743)) (lf 7852679221)) (node (node (lf 6198790635083801870468) (lf 7896071233846752313360) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1062952877763674276) (lf 1080969471201902646) (lf 1062952877763674276) (lf 1062952877763674276)) (lf 1108004270019068054) (lf 3391773)) (node (node (lf 14161207443) (lf 8855148809891132719132) (lf 14161207443) (lf 14161207443)) (node (lf 35737953558553) (lf 127552476479496) (lf 35737953558553) (lf 35737953558553)) (lf 1925349) (lf 3440987)) (node (node (lf 31337759285257) (lf 7895990176750040891422) (lf 31337759285257) (lf 31337759285257)) (node (lf 1441222253865320504) (lf 118758396592166) (lf 1441222253865320504) (lf 1441222253865320504)) (lf 16040960235) (lf 864776894858919964))) (node (node (node (lf 13221568645) (lf 8855121781696298680336) (lf 13221568645) (lf 13221568645)) (node (lf 31338833174565) (lf 117659287601196) (lf 31338833174565) (lf 31338833174565)) (node (lf 16309199059) (lf 7969885253729721565240) (lf 16309199059) (lf 16309199059)) (lf 8658002029)) (node (node (lf 86321394720907) (lf 85772107743256) (lf 86321394720907) (lf 86321394720907)) (node (lf 1071952929991475342) (lf 1008911876090331200) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 14564368537) (lf 3391789)) (node (node (lf 99516339626131) (lf 8264925057125391384604) (lf 99516339626131) (lf 99516339626131)) (node (lf 499763) (lf 90169349013516) (lf 499763) (lf 499763)) (lf 7047258181) (lf 3342697)) (node (node (lf 972878684850667668) (lf 864777994974527518) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1663171) (lf 127555697705016) (lf 1663171) (lf 1663171)) (lf 1080994218402152620) (lf 1080971123556745246))) (node (node (node (lf 79187223900077411688054791) (lf 711647911062257680) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 128105521160329) (lf 8855301942174068244526) (lf 128105521160329) (lf 128105521160329)) (lf 134704470319301) (lf 8657969249)) (node (node (lf 25840603750407) (lf 783709901670432792) (lf 25840603750407) (lf 25840603750407)) (node (lf 64324987297813) (lf 14362001484) (lf 64324987297813) (lf 64324987297813)) (lf 6510321693) (lf 3350935)) (node (node (lf 7822230218758660702340) (lf 1080949679992700956) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 532541) (lf 134150351650836) (lf 532541) (lf 532541)) (lf 15369543845) (lf 3473789)) (node (node (lf 1288063580368977934) (lf 8855446048566051340318) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 1892551) (lf 135254426697816) (lf 1892551) (lf 1892551)) (lf 16040943791) (lf 11678277678)))) (node (node (node (node (lf 1106053) (lf 117653516156995) (lf 1106053) (lf 1106053)) (node (lf 88255274378863047984037892) (lf 116559507521576) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1663051) (lf 129753513033766) (lf 1663051) (lf 1663051)) (lf 140753663541480)) (node (node (lf 10268778631) (lf 7084360451406527102992) (lf 10268778631) (lf 10268778631)) (node (lf 11068316684945203691532) (lf 963869282075770932) (lf 11068316684945203691532) (lf 11068316684945203691532)) (lf 65426915254295) (lf 3211529)) (node (node (lf 1224988445433233416) (lf 8265105198911463276568) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 65424633258023) (lf 118756383326216) (lf 65424633258023) (lf 65424633258023)) (lf 15101296856) (lf 3211601)) (node (node (lf 7895918115861830975622) (lf 7084324430306089467934) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4228243487) (lf 91269531746326) (lf 4228243487) (lf 4228243487)) (lf 1621357445551800420) (lf 89620398653464))) (node (node (node (lf 872488965) (lf 1080981571400237142) (lf 872488965) (lf 872488965)) (node (lf 1368103) (lf 11543167020) (lf 1368103) (lf 1368103)) (node (lf 13557612686) (lf 140751984918616) (lf 13557612686) (lf 13557612686)) (lf 134705544077493)) (node (node (lf 13624254603) (lf 1080943082922934288) (lf 13624254603) (lf 13624254603)) (node (lf 1062952877763625100) (lf 131948912148534) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 53332287348821) (lf 3522845)) (node (node (lf 29139004497941) (lf 8264898035527627112476) (lf 29139004497941) (lf 29139004497941)) (node (lf 31339638497305) (lf 140746616209416) (lf 31339638497305) (lf 31339638497305)) (lf 1925351) (lf 3375457)) (node (node (lf 10330573028832560988180) (lf 7084360459103108497438) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 106115624304824) (lf 1605700) (lf 106115624304824) (lf 106115624304824)) (lf 1071986469458493610) (lf 963856087936163868))) (node (node (node (lf 11074183301) (lf 6641530507245635469328) (lf 11074183301) (lf 11074183301)) (node (lf 57728185999399) (lf 7084360467899201519662) (lf 57728185999399) (lf 57728185999399)) (node (lf 16309182611) (lf 9445705852119044259910) (lf 16309182611) (lf 16309182611)) (lf 1711438234930348092)) (node (node (lf 95117487743109) (lf 6641539518842936737816) (lf 95117487743109) (lf 95117487743109)) (node (lf 3691421747) (lf 8265096213702441074752) (lf 3691421747) (lf 3691421747)) (lf 761931) (lf 3506479)) (node (node (lf 99516339658901) (lf 8264952078723155656732) (lf 99516339658901) (lf 99516339658901)) (node (lf 417835) (lf 101164599672846) (lf 417835) (lf 417835)) (lf 7315693605) (lf 3285391)) (node (node (lf 1286173) (lf 105563719991326) (lf 1286173) (lf 1286173)) (node (lf 11953940565910645915652) (lf 140749837434936) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 1957999) (lf 94568939175980))) (node (node (node (lf 13355786375) (lf 6346436645261274316816) (lf 13355786375) (lf 13355786375)) (node (lf 8560118005452542083208) (lf 1080959575597350958) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 119311307415701) (lf 17248952545)) (node (node (lf 87420906365063) (lf 95667712540696) (lf 87420906365063) (lf 87420906365063)) (node (lf 93091568025196665124454420) (lf 8265105231896812109908) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 761933) (lf 3473729)) (node (node (lf 30238650343447) (lf 8855392004271011168284) (lf 30238650343447) (lf 30238650343447)) (node (lf 4094009373) (lf 127553281785876) (lf 4094009373) (lf 4094009373)) (lf 7047274535) (lf 878287698908119056)) (node (node (lf 10551960982613777367054) (lf 8264916056523206393896) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 14430036103) (lf 140753327095916) (lf 14430036103) (lf 14430036103)) (lf 1974385) (lf 954862087988478004)))) (node (node (node (node (lf 1597573) (lf 131954482479180) (lf 1597573) (lf 1597573)) (node (lf 95119098552453) (lf 123156577386536) (lf 95119098552453) (lf 95119098552453)) (node (lf 15772246155) (lf 9003074048749571244070) (lf 15772246155) (lf 15772246155)) (lf 7718199347)) (node (node (lf 9731907717) (lf 864770297587744784) (lf 9731907717) (lf 9731907717)) (node (lf 90673421238057828838834188) (lf 8265096207105371308084) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 103367511432038939215052822) (lf 3178765)) (node (node (lf 9731948684) (lf 123155503644696) (lf 9731948684) (lf 9731948684)) (node (lf 93696104730989123407855638) (lf 134149546344456) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 843877) (lf 3424597)) (node (node (lf 963857191810515078) (lf 8264916051025648255006) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12819226783) (lf 134150485868566) (lf 12819226783) (lf 12819226783)) (lf 16175145191) (lf 1080971123154092056))) (node (node (node (lf 1409392645) (lf 15033720928) (lf 1409392645) (lf 1409392645)) (node (lf 96218610196615) (lf 8855301941074556616748) (lf 96218610196615) (lf 96218610196615)) (node (lf 7584096333) (lf 140753058660456) (lf 7584096333) (lf 7584096333)) (lf 1103514964915290292)) (node (node (lf 1155085) (lf 116557896908816) (lf 1155085) (lf 1155085)) (node (lf 11142112669538808283150) (lf 14227767350) (lf 11142112669538808283150) (lf 11142112669538808283150)) (lf 123709622509781) (lf 3473695)) (node (node (lf 46732801187861) (lf 774704902915325980) (lf 46732801187861) (lf 46732801187861)) (node (lf 101716973658265) (lf 78074720927756) (lf 101716973658265) (lf 101716973658265)) (lf 1990891) (lf 3514795)) (node (node (lf 101715094462601) (lf 8855247890182446678046) (lf 101715094462601) (lf 101715094462601)) (node (lf 140750441922744) (lf 1933420) (lf 140750441922744) (lf 140750441922744)) (lf 7584194637) (lf 10940022812))) (node (node (node (lf 1105927) (lf 8855139796094808195088) (lf 1105927) (lf 1105927)) (node (lf 57728185999369) (lf 864786790262161454) (lf 57728185999369) (lf 57728185999369)) (lf 48933972254741) (lf 17249001663)) (node (node (lf 702640716170477700) (lf 8264852997332330070040) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 16308936883) (lf 8855401031261475225664) (lf 16308936883) (lf 16308936883)) (lf 1810643) (lf 3424565)) (node (node (lf 117110136316053) (lf 1008892084880850972) (lf 117110136316053) (lf 117110136316053)) (node (lf 1548459) (lf 90169885884436) (lf 1548459) (lf 1548459)) (lf 16443580645) (lf 3252619)) (node (node (lf 10478164998020038557708) (lf 1080950779504328734) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 1026937276495052932) (lf 134153572876356) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 16175194347) (lf 1080958476085649452))) (node (node (node (lf 11208417415) (lf 8855193839290336739344) (lf 11208417415) (lf 11208417415)) (node (lf 3154485291) (lf 117659421818926) (lf 3154485291) (lf 3154485291)) (lf 134705007206549) (lf 141303352131776)) (node (node (lf 10671497359) (lf 1008889885857595416) (lf 10671497359) (lf 10671497359)) (node (lf 134702591025317) (lf 123159664394326) (lf 134702591025317) (lf 134702591025317)) (lf 15101304989) (lf 3178821)) (node (node (lf 47830836371463) (lf 8855446047466539712540) (lf 47830836371463) (lf 47830836371463)) (node (lf 12953559213) (lf 8707691946493453205524) (lf 12953559213) (lf 12953559213)) (lf 7986798631) (lf 89619861782544)) (node (node (lf 12751986830) (lf 95668786282536) (lf 12751986830) (lf 12751986830)) (node (lf 15638143175) (lf 101166076067876) (lf 15638143175) (lf 15638143175)) (lf 8657969263) (lf 12080144436)))) (node (node (node (node (lf 1597575) (lf 963886874261880899) (lf 1597575) (lf 1597575)) (node (lf 99517413499013) (lf 95669054717996) (lf 99517413499013) (lf 99517413499013)) (node (lf 5167947789) (lf 129754720993336) (lf 5167947789) (lf 5167947789)) (lf 16577880243)) (node (node (lf 92919001391241) (lf 1080943082922754064) (lf 92919001391241) (lf 92919001391241)) (node (lf 130303739125901) (lf 131953475846196) (lf 130303739125901) (lf 130303739125901)) (lf 135804116164807) (lf 3277077)) (node (node (lf 10134659219) (lf 7084261378811794538524) (lf 10134659219) (lf 10134659219)) (node (lf 35737953558581) (lf 91268592222216) (lf 35737953558581) (lf 35737953558581)) (lf 942187) (lf 3424599)) (node (node (lf 48929945346069) (lf 783713200205316126) (lf 48929945346069) (lf 48929945346069)) (node (lf 1441187619047702584) (lf 134151425392676) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 15638241449) (lf 878288799225069596))) (node (node (node (lf 4630814725) (lf 16107044931) (lf 4630814725) (lf 4630814725)) (node (lf 8486285992611741450374) (lf 11543347244) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 184725470445644) (lf 140753461313646) (lf 184725470445644) (lf 184725470445644)) (lf 1684411689229664310)) (node (node (lf 42334217707533) (lf 5829873772398985314328) (lf 42334217707533) (lf 42334217707533)) (node (lf 131403384971407) (lf 1080987063388209206) (lf 131403384971407) (lf 131403384971407)) (lf 123709622509721) (lf 3309861)) (node (node (lf 83418980840616371656237060) (lf 94568469331996) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 101716906541208) (lf 107761535320076) (lf 101716906541208) (lf 101716906541208)) (lf 1990819) (lf 3178857)) (node (node (lf 119309428007061) (lf 954849988058726430) (lf 119309428007061) (lf 119309428007061)) (node (lf 614467) (lf 2097280) (lf 614467) (lf 614467)) (lf 110016382146554406048989228) (lf 864780749256523806))) (node (node (node (lf 1543626759) (lf 6420178585559972954128) (lf 1543626759) (lf 1543626759)) (node (lf 128104447402121) (lf 11677384750) (lf 128104447402121) (lf 128104447402121)) (lf 102762089264516544363790356) (lf 17181884606)) (node (node (lf 774704907479523460) (lf 92369177608216) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 64324987412517) (lf 131954281152576) (lf 64324987412517) (lf 64324987412517)) (lf 1810525) (lf 3359035)) (node (node (lf 117110136283269) (lf 105563585773596) (lf 117110136283269) (lf 117110136283269)) (node (lf 104466222563498) (lf 108861583835156) (lf 104466222563498) (lf 104466222563498)) (lf 15906676933) (lf 3375485)) (node (node (lf 120958896808084) (lf 116558836432926) (lf 120958896808084) (lf 120958896808084)) (node (lf 1468229558381068294) (lf 127557845188696) (lf 1468229558381068294) (lf 1468229558381068294)) (lf 1974511) (lf 864786796906020910))) (node (node (node (lf 22541666230281) (lf 774698305845559312) (lf 22541666230281) (lf 22541666230281)) (node (lf 11611234443) (lf 98961147215924) (lf 11611234443) (lf 11611234443)) (lf 9003002018649834406036) (lf 3260675)) (node (node (lf 10671480967) (lf 8265006119719660945432) (lf 10671480967) (lf 10671480967)) (node (lf 9002857885867424759972) (lf 78074452492296) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 6510338079) (lf 3162439)) (node (node (lf 87421443301523) (lf 6420223629252828135454) (lf 87421443301523) (lf 87421443301523)) (node (lf 12684992669) (lf 1228822) (lf 12684992669) (lf 12684992669)) (lf 15638257863) (lf 1008913528579162128)) (node (node (lf 352291) (lf 1008898681950617640) (lf 352291) (lf 352291)) (node (lf 14564237449) (lf 134151425392676) (lf 14564237449) (lf 14564237449)) (lf 132507192107241) (lf 548918))))) (node (node (node (node (node (lf 155655) (lf 12885450816) (lf 155655) (lf 155655)) (node (lf 1466531) (lf 105564391079976) (lf 1466531) (lf 1466531)) (node (lf 127556637982856) (lf 107763280150566) (lf 127556637982856) (lf 127556637982856)) (lf 1153054011731837160)) (node (node (lf 9740061028098951421956) (lf 8264925050528321617936) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 1417261) (lf 8265006135112823734324) (lf 1417261) (lf 1417261)) (lf 48934106587159) (lf 3547567)) (node (node (lf 1140973581) (lf 10201169944) (lf 1140973581) (lf 1140973581)) (node (lf 31339772796967) (lf 91268592222216) (lf 31339772796967) (lf 31339772796967)) (lf 12987084341976450695256) (lf 3244363)) (node (node (lf 118208171532435) (lf 92369580261406) (lf 118208171532435) (lf 118208171532435)) (node (lf 4362592287) (lf 130851950936086) (lf 4362592287) (lf 4362592287)) (lf 16577781927) (lf 734172511369134104))) (node (node (node (lf 1597587) (lf 14227767363) (lf 1597587) (lf 1597587)) (node (lf 8412490009117514285188) (lf 98967589650476) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 16040681615) (lf 140750642741316) (lf 16040681615) (lf 16040681615)) (lf 7852564533)) (node (node (lf 1006739467) (lf 8855301925681393827856) (lf 1006739467) (lf 1006739467)) (node (lf 1062944631225090188) (lf 12885426230) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 1108004270018969750) (lf 3440925)) (node (node (lf 945853788350218387) (lf 86871887822876) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 31339772715033) (lf 129751499767816) (lf 31339772715033) (lf 31339772715033)) (lf 1990885) (lf 3490139)) (node (node (lf 48929945329673) (lf 8264925058224903012382) (lf 48929945329673) (lf 48929945329673)) (node (lf 1441222253865304120) (lf 127554489745446) (lf 1441222253865304120) (lf 1441222253865304120)) (lf 15906726091) (lf 107212853313564))) (node (node (node (lf 10000375941) (lf 83572547584016) (lf 10000375941) (lf 10000375941)) (node (lf 22542605918217) (lf 8855446056262632734764) (lf 22542605918217) (lf 22542605918217)) (node (lf 14295916691) (lf 8707836081472738623544) (lf 14295916691) (lf 14295916691)) (lf 8658001981)) (node (node (lf 95117487743115) (lf 6198817661073102192664) (lf 95117487743115) (lf 95117487743115)) (node (lf 1071961176664260750) (lf 1080969471202000960) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 15101272217) (lf 3457325)) (node (node (lf 117108525670547) (lf 8855220867485170778140) (lf 117108525670547) (lf 117108525670547)) (node (lf 499755) (lf 127552744914956) (lf 499755) (lf 499755)) (lf 7047258149) (lf 3178861)) (node (node (lf 7969822186296669536392) (lf 7896071241543333707806) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1728707) (lf 129754720993336) (lf 1728707) (lf 1728707)) (lf 131957302050988) (lf 10940039198))) (node (node (node (lf 9597689991) (lf 7822131135164449013776) (lf 9597689991) (lf 9597689991)) (node (lf 828755251310133384) (lf 105564793733166) (lf 828755251310133384) (lf 828755251310133384)) (lf 117112149942421) (lf 8657969217)) (node (node (lf 87420906365067) (lf 7084333434206809341976) (lf 87420906365067) (lf 87420906365067)) (node (lf 93089501971846011145191444) (lf 1080987063388209228) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 6241820749) (lf 3375425)) (node (node (lf 7822230220957683957892) (lf 10469605404) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4094074925) (lf 140747421515796) (lf 4094074925) (lf 4094074925)) (lf 7449944167) (lf 3506557)) (node (node (lf 1288081172555022350) (lf 123155906297886) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 1630343) (lf 140751984918616) (lf 1630343) (lf 1630343)) (lf 1958119) (lf 98966985687092)))) (node (node (node (node (lf 1138821) (lf 123156241842252) (lf 1138821) (lf 1138821)) (node (lf 88255274414891845003001860) (lf 8855401018067335692328) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12175328511995280900106) (lf 134151559610406) (lf 12175328511995280900106) (lf 12175328511995280900106)) (lf 140753663525096)) (node (node (lf 11342520455) (lf 8264952072126085890064) (lf 11342520455) (lf 11342520455)) (node (lf 11068532865973856059428) (lf 1008905279020564532) (lf 11068532865973856059428) (lf 11068532865973856059428)) (lf 103366625961301253300994070) (lf 3260681)) (node (node (lf 79724190736521) (lf 8855401009271242670104) (lf 79724190736521) (lf 79724190736521)) (node (lf 65424633159703) (lf 127552476479496) (lf 65424633159703) (lf 65424633159703)) (lf 140752589652184) (lf 3244369)) (node (node (lf 963857191877664914) (lf 774706002426953758) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 12953575599) (lf 101165136543766) (lf 12953575599) (lf 12953575599)) (lf 13282160193960349040680) (lf 864780748853870616))) (node (node (node (lf 1409359877) (lf 14362632278) (lf 1409359877) (lf 1409359877)) (node (lf 30239724216359) (lf 864785691555921964) (lf 30239724216359) (lf 30239724216359)) (node (lf 15973564558) (lf 129757942218856) (lf 15973564558) (lf 15973564558)) (lf 134706416615636)) (node (node (lf 11476787339) (lf 9664299024) (lf 11476787339) (lf 11476787339)) (node (lf 1433647) (lf 622646) (lf 1433647) (lf 1433647)) (lf 48934106603545) (lf 3359007)) (node (node (lf 46731190542357) (lf 92369446043676) (lf 46731190542357) (lf 46731190542357)) (node (lf 35737953443865) (lf 7969822176946659196936) (lf 35737953443865) (lf 35737953443865)) (lf 1990887) (lf 3408225)) (node (node (lf 10330573028832560988168) (lf 810734799445983262) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1153027620231151800) (lf 1622086) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 1941613) (lf 963877533110681628))) (node (node (node (lf 13221666949) (lf 702640710331105296) (lf 13221666949) (lf 13221666949)) (node (lf 57727112241161) (lf 8264952088618760306734) (lf 57727112241161) (lf 57727112241161)) (node (lf 8929188018558074372242) (lf 9003074076237361938520) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 1711438234393477180)) (node (node (lf 95118293082253) (lf 711652307632373784) (lf 95118293082253) (lf 95118293082253)) (node (lf 3691405331) (lf 8855392024062220468288) (lf 3691405331) (lf 3691405331)) (lf 778323) (lf 3277107)) (node (node (lf 117108525703317) (lf 8855247889082935050268) (lf 117108525703317) (lf 117108525703317)) (node (lf 1414164371881738282) (lf 118756785979406) (lf 1414164371881738282) (lf 1414164371881738282)) (lf 7852564517) (lf 3309935)) (node (node (lf 1279072873654419468) (lf 954849988058906654) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 15369674949) (lf 118760409858116) (lf 15369674949) (lf 15369674949)) (lf 1648379043718709350) (lf 864785697394393132))) (node (node (node (lf 10134610055) (lf 6420223621556246741008) (lf 10134610055) (lf 10134610055)) (node (lf 1044936279962468488) (lf 11677564974) (lf 1044936279962468488) (lf 1044936279962468488)) (lf 134704738771093) (lf 17248952513)) (node (node (lf 96216999387271) (lf 8264952076524132401176) (lf 96216999387271) (lf 96216999387271)) (node (lf 101716973740197) (lf 117661971955796) (lf 101716973740197) (lf 101716973740197)) (lf 6241755165) (lf 3506497)) (node (node (lf 47830836387863) (lf 116558702215196) (lf 47830836387863) (lf 47830836387863)) (node (lf 499757) (lf 129752305074196) (lf 499757) (lf 499757)) (lf 7986864231) (lf 774708755769425936)) (node (node (lf 104464276177038) (lf 8855211866882985787432) (lf 104464276177038) (lf 104464276177038)) (node (lf 14564253893) (lf 134156391448686) (lf 14564253893) (lf 14564253893)) (lf 62129856946281) (lf 1008913530995081268)))) (node (node (node (node (lf 1138823) (lf 1335372) (lf 1138823) (lf 1138823)) (node (lf 125905692598437) (lf 131952670539816) (lf 125905692598437) (lf 125905692598437)) (node (lf 5167996997) (lf 107764488110136) (lf 5167996997) (lf 5167996997)) (lf 16577896691)) (node (node (lf 92919001325701) (lf 79169937915920) (lf 92919001325701) (lf 92919001325701)) (node (lf 11068532865973856010252) (lf 116560312827956) (lf 11068532865973856010252) (lf 11068532865973856010252)) (lf 119311441748167) (lf 3408145)) (node (node (lf 9731948680) (lf 131951596797976) (lf 9731948680) (lf 9731948680)) (node (lf 93696104703966975552176150) (lf 140746616209416) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 827459) (lf 3539285)) (node (node (lf 1253401) (lf 8855211861385427648542) (lf 1253401) (lf 1253401)) (node (lf 1564847) (lf 140747555733526) (lf 1564847) (lf 1564847)) (lf 15638257833) (lf 10939990040))) (node (node (node (lf 4630618117) (lf 15033172035) (lf 4630618117) (lf 4630618117)) (node (lf 127005338443943) (lf 105564659515436) (lf 127005338443943) (lf 127005338443943)) (node (lf 6510190609) (lf 134156257230956) (lf 6510190609) (lf 6510190609)) (lf 134705476960436)) (node (node (lf 15944059559947) (lf 117657408552976) (lf 15944059559947) (lf 15944059559947)) (node (lf 11142328850567594852390) (lf 1008923970718318646) (lf 11142328850567594852390) (lf 11142328850567594852390)) (lf 14564384981) (lf 3490079)) (node (node (lf 83417800140907063963435012) (lf 7895981168451274506268) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 106115288604825) (lf 81373255860236) (lf 106115288604825) (lf 106115288604825)) (lf 1925315) (lf 3539297)) (node (node (lf 119309428007063) (lf 98966650126366) (lf 119309428007063) (lf 119309428007063)) (node (lf 140750441906360) (lf 1949806) (lf 140750441906360) (lf 140750441906360)) (lf 7584194605) (lf 10469531676))) (node (node (node (lf 1543577607) (lf 85771570872336) (lf 1543577607) (lf 1543577607)) (node (lf 101716168335525) (lf 963865983540707374) (lf 101716168335525) (lf 101716168335525)) (lf 64327403610133) (lf 17248936127)) (node (node (lf 774698310208405636) (lf 8855148807692109463576) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1089970077883973778) (lf 117660629778496) (lf 1089970077883973778) (lf 1089970077883973778)) (lf 1810635) (lf 3359031)) (node (node (lf 99516339626117) (lf 10469425180) (lf 99516339626117) (lf 99516339626117)) (node (lf 1564851) (lf 1212436) (lf 1564851) (lf 1564851)) (lf 15638241477) (lf 3449251)) (node (node (lf 103914386137229) (lf 10603823134) (lf 103914386137229) (lf 103914386137229)) (node (lf 1630279) (lf 140750642741316) (lf 1630279) (lf 1630279)) (lf 16175194343) (lf 11544059948))) (node (node (node (lf 13355901063) (lf 92368640737296) (lf 13355901063) (lf 13355901063)) (node (lf 7181033515) (lf 8855446057362144362542) (lf 7181033515) (lf 7181033515)) (lf 134704470204565) (lf 3162371)) (node (node (lf 11745239183) (lf 10200989720) (lf 11745239183) (lf 11745239183)) (node (lf 134702859460757) (lf 131955757547606) (lf 134702859460757) (lf 134702859460757)) (lf 14832803997) (lf 3195205)) (node (node (lf 47832447049751) (lf 123155772080156) (lf 47832447049751) (lf 47832447049751)) (node (lf 12953559197) (lf 9002839851673342902292) (lf 12953559197) (lf 12953559197)) (lf 6912794663) (lf 107212048007184)) (node (node (lf 104464276177038) (lf 8264952085320225423400) (lf 104464276177038) (lf 104464276177038)) (node (lf 14564253833) (lf 118758262374436) (lf 14564253833) (lf 14564253833)) (lf 7584194665) (lf 105564055535670)))) (node (node (node (node (lf 1204363) (lf 1008922877850550356) (lf 1204363) (lf 1204363)) (node (lf 125906229502117) (lf 7084360466799689891884) (lf 125906229502117) (lf 125906229502117)) (node (lf 7315496973) (lf 130854232637496) (lf 7315496973) (lf 7315496973)) (lf 16309182643)) (node (node (lf 10268844169) (lf 9664118800) (lf 10268844169) (lf 10268844169)) (node (lf 130304812884133) (lf 105558217064502) (lf 130304812884133) (lf 130304812884133)) (lf 135804116066455) (lf 3277079)) (node (node (lf 12013707411) (lf 711654508132024348) (lf 12013707411) (lf 12013707411)) (node (lf 31339772813353) (lf 101164197019656) (lf 31339772813353) (lf 31339772813353)) (lf 942147) (lf 3539287)) (node (node (lf 31337759301641) (lf 7084333437505344225310) (lf 31337759301641) (lf 31337759301641)) (node (lf 11806492703664705601592) (lf 140748495257636) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 16175145129) (lf 810737553593761820))) (node (node (node (lf 9463472261) (lf 16107724912) (lf 9463472261) (lf 9463472261)) (node (lf 1035920284480454790) (lf 8265096202707324796972) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 184725470281744) (lf 140753863966836) (lf 184725470281744) (lf 184725470281744)) (lf 16577880279)) (node (node (lf 42334217674757) (lf 6420169582758764707864) (lf 42334217674757) (lf 42334217674757)) (node (lf 131403384938639) (lf 15033172022) (lf 131403384938639) (lf 131403384938639)) (lf 14564384921) (lf 3162407)) (node (node (lf 86321931657363) (lf 783712100693688348) (lf 86321931657363) (lf 86321931657363)) (node (lf 105565532782744) (lf 118756651761676) (lf 105565532782744) (lf 105565532782744)) (lf 8929278100447367282850) (lf 3211625)) (node (node (lf 119309428007049) (lf 1008893184392478750) (lf 119309428007049) (lf 119309428007049)) (node (lf 680003) (lf 107764488110136) (lf 680003) (lf 680003)) (lf 132507057873069) (lf 86866519416862))) (node (node (node (lf 2617368583) (lf 6641539514444890226704) (lf 2617368583) (lf 2617368583)) (node (lf 101716168319113) (lf 864786791067549742) (lf 101716168319113) (lf 101716168319113)) (lf 102762974726248130400632852) (lf 17181819070)) (node (node (lf 1171471) (lf 774702702415675416) (lf 1171471) (lf 1171471)) (node (lf 64324987412501) (lf 1008922871206674508) (lf 64324987412501) (lf 64324987412501)) (lf 6510321749) (lf 3391803)) (node (node (lf 6641530511650192507012) (lf 954848888547278876) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 4362575925) (lf 118757188632596) (lf 4362575925) (lf 4362575925)) (lf 15906676901) (lf 3391869)) (node (node (lf 120958896808076) (lf 8265105202209998159902) (lf 120958896808076) (lf 120958896808076)) (node (lf 12027736550504384708614) (lf 129756868477016) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 16175194287) (lf 95668450983982))) (node (node (node (lf 9739988966106397196292) (lf 7822194185559232315408) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 15772000427) (lf 1008905279020384308) (lf 15772000427) (lf 15772000427)) (lf 9002984002601856041108) (lf 3293443)) (node (node (lf 11745222791) (lf 105563317338136) (lf 11745222791) (lf 11745222791)) (node (lf 9002857885867424759956) (lf 81372987424776) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 6376054815) (lf 3211591)) (node (node (lf 118207768879251) (lf 756691602441043998) (lf 118207768879251) (lf 118207768879251)) (node (lf 864795044384964764) (lf 101165136543766) (lf 864795044384964764) (lf 864795044384964764)) (lf 15638257831) (lf 1080971122617221136)) (node (node (lf 417827) (lf 11274731560) (lf 417827) (lf 417827)) (node (lf 15637979273) (lf 140748495257636) (lf 15637979273) (lf 15637979273)) (lf 141303419363565) (lf 954868679756505152))))))
set_option maxRecDepth 524288 in
private def p25730 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x355a6a0c2011a8134660318d189b370e3c64c4cdd8782337215dc07105750a161028284847b080c11e423b840608ea115c201045508a61008228844b080411242278402089a11cc20304710f561e083d485af081c16b444f878e113a111c20104451bc61b886f09b3301d46694ceb80ea33aa65bc079196d365e0be80289b2b039c0144ce584b2120a156c49f19c90a9e15383550559364e26b842e9b2317843044d61807635826c7c4d708591aae355834f0e6a1b8a6c6c06b04b2334a6c5c5a518a11cf639e858e9b13080c2c3823a99a7080c6694d61877215146b0447399220e721efc3bb07bd119e2398466879b0ee41e64d8780ea09026c2c55b1965360e01781a70105122e07d802887bf122c1ef4d81815a136a372c5a50b851a4e34986e50b1d35fe2f58cec88c7118c26d474b8eaa1d2a36ec66d0a211a7e3b586dd069d1a3e34f874d0d1d35f61c9866f076535ee1bc83028a2b14541ee43db87760f6a657c39318c9120e1018cae88ff11fc26a84829af315543008d089aef13dc0ed4d758aaa1d6e2bd85a08ea71364250473b8aae1682290c75b0e76148211fc203047d021e3ac8752810b007c06d4001810a00040434ce1836633826b9c0b5023135c66b485c29adf03dc08b4d138d4a1ac237bcd130ded35b60eb816699d715fc6754d6b873207ca39ecd030e7935a629a862e9acf12e46b2c4430949358e30b85610a7d358622a83cc9abf0f8c2644d5d8e86020c348c72b0d211afe01f810f1a65164e31782d50b950c261c98c62846707ec184824d04661afc2c94d5b802200340c54305801a0632180c30506a60c026acc3e30941355e279850c995f01e46574d55829e13dc23e4d538bba196265cc397197106ae01f80a5002e035a0c9c19316b2069c5e14193834a06ac5af418f832600640c7463d86523532309c5690a86184c2c6873d0eb21d4c31e4d51840201241114d4f870e13f46794d4d91e20cbc5444d4b823a057a31bc62912dd18ce27984c10a19172e31b85270c65171e2e585250b8d352627680bd19ea16ec1498d478eca1b1e3a886c69a8b10c421580b10205350e13a82b89a831594115446788ce136a69fc6170c6134f630b85610c6134ee07c802891a3048c181833a919b2344466831d119d1d1608e818c8dcb1b943a24d39872231940f98d37823a059269ac0a9020534ce05480d69a0f0d3c683875c9913322426d4d31828e34a2120c2030b0e0902697c38f197934b626b842a9a570f0427983d48db71d5c36d4477878215841ea84f708ee0772694c4f703b9349e15282ad04fa035265dc3951975349605480d4888b11143104d23840a09f401446fd80b61bf2690cc65066e057a68fc38f0759347607881169a37006c29f4d198aee0f761dd83dc9a2f019c67d4d1581021aee35d8d138eb61a3235fc6bf0e791c4639587108dfb0eec1ee80810dfa1d643454d1188b6343e3b187158eae1c52686c53f0c36136a685c5010ce934262bc85a09a0f1dac36e475f870a0e7a340c75f0d021cbc2834d0586ca192a1e5c3b90795340e3ac86fc9a032e645d98249174108360fc820c99ff0dac3254cfd877215141e54cfb84f602bc08140dd8732197a06cc0d9001e0372679ccf30a0d33e61c5816d03d133de1c28ce299eb0dbc2dd864e99e70e8c678c7330e6a1bba677c67109230e4c32f43b789221a0c35941698a0e115c0e8416382c600440b443b5876e0d441da46a18eae1a82676c3970cc133ae101825b047d33a6232847109b50aee05782bb0205339e2aa85a099cb161466c4ce386ca0e8a670c11d0321337e1e0820100a200a266ec55d07a91a6e3ad869a8e931d643a44cdb8eb61aea66cc6170c85330e00f81948d5f330c3574cd785760d7266ac2410b06161c3304cd38b0e08fa668c2030481333e091818a999b04740c54ccb89ea317a664c5eb198f04041634cc586fa0e9a661c76b0e5933060ac81470051050e0a18153005132fe0808cbd84f60b1a1d3c4f7074d32ee08081f4997317ac32f4cb7840616241204cb586ee0eca34ec74d0d3932ce30b862e99631d6c37b4caf8b1208fa38cc76b0e3132b6352872e8d8b1d843624cab98da1cba38ec59f08151a0e341871c99530ddc0ef46fb8df61cac35e4ca786ea324a652c6d50eae1a9a651c6f70eb61cfa650c6d50eae1d8a64fc27b058532763428766993701f45844c8186da320264cc3750759325e19b83ac98c70ccc6314c95840a081c1ae4c9384f60aa239cc3830e71324637486a58ec21a92647cc79073d323619d8baa9917084c1bc82a2991304940f946d38ec21b4a643c3c5078e136a642c4410921320e2db8292990313c42db864e98ff09ec1bc835c98fb13c40e84c7b825206b263ccc6d0dd131de1bd8c75829a0772639c22f17411ce616683148de313c432646bf8eb21afa343c6870de119e633c87390a411b2e3a886ca8d931dac3644c71823a00a2637c44308f931b63b0875e98d71b9c634c76b0d5d1ade39a86b698cf02d41544c658662318e1b983ac98c30de41524c5f86fa077a62ec38518b70d8c1d180b90dde074c342c6850d551a5e35287610d2d316662c8a3d0176220a62cc0b9018222ba1d3c14f03b90e9629a852d03e6060c3214343874e0d0c1d24c5789ca0d8c0e84c5589fa0e1c0f44c538146072a628c4110855) (q (ReplayFast.packedGroup 6 0x3b2e2bf8eca8dfb15c437e4ecb84b616822b5c05b0ad51dae3a1876a8b2315a42c84ec9843a0a8a763c52d0b913b1637c83ca9d870f2c37b80809d831c0c3a74ebf89fa1aba75ec3c308653aee1c383a09d730fcc1f8826a83cf05bc0f34eb78182074a75ac55d0ab611e2759c66909c638ca6d0c3e302023682758c6db0dd53abe27b80b109b53ab62728e069d57061c0c480289d53110c25b847a9d4f139474f4ea5830607c2751c18303e53a862728e9f195a141a357c1eb052f1abc2834291852e0d1c1484e8989723a2274fc36d0172074a74ec0f107da10c274dc5c90c11125e24b842c9d3305341804e9786c23942268c09d02310bb61a682ec882f134420b845c9d2b0fb421942c98bd60b16164835905893a4e0a78d769cd70dec7354e9181ee3a3e2f082c69d1b19b4745c5df1d0130fe2e58c3e83db037c0f64e89829e11ea743c6630a213a160c281c89d0715641154e81872e197a73fc4f518ed39f633985129cf70afc08b4e7984ea1c8a73bc62905d539d61c983ac9ce7112c0934c97871e325a738c37306660ec2737c071047139b624184309c97392c3b14e6b829a0762708c1291c2139a61c78c629bdf0db46f786290d5a1da47274e6789da193a732c2350679398e27a8e609baf18746eb4df986e637e2730c6710a21397e34f86c3051d397603a82389cb708bc15a4e5999420ba272bc4f50a21143e279850e9a530ddc6944e55816a3942729c4ab0a251b46175869f0da1394613a82929c9f16ec276865099eb13b467a4e4d8c523812725c71508bd38ee2098e3a9c9317042df853e9c8f0dac314864c9c8b084c16982fa9c3b0df406781d9027e052c044809d1a463872721c5dd0c1538f60668e3c9c8309ec07b85eb072e0b1a71fc6630a2538f606380289c7703ac0594e398426099a22dc41708b531262e58c489c6f31e43264e35991e1932719c39f1c6331e43274e2f8cda144a702c36b1c0a1932716c6db0d6538ae11d8cb70bce10c22c1c583047538a62ef83970586389e03882c68a43148437f4e1f86fa387a712c447024d388e1238c0a9c431ab438b4e1f89ea379a70ec0cf03b20aa4151814b1c37157c1144e1986e213c42d7864e9c2f084c17e4e1586ea37e2709c44309450fae1f5853e9c23188c17f4e0f845e0c4a706c4bd0a19382e03880289c13149c6f0468989ea19cc28842b7859a08bc34486cb056d37ae1ca8dea9c0f04b40e84e0599420baa701c3031c030d6c1524dff875a0d641524dfd872619c41d94dfb82b607726fcc38f076537de1c782c69beb13d46b14df3859a1a7a6f8c2dd052937be1b384e7018237b609a81d49bd703cc0fa4de9866e0ed2287c4b50a1d08962b182249bcf033c0ef4de58546378e13f85c29bc314d42e1446f88de172a6efc04d044537762ac8224995313d46544ddb89ea077a6ecc5590086089a638c06f18e1375e08f82d6857f01c415f4dd580920462399c0710e6501de03b83e3032137060178dc09ba7012411346bb8d76083a6e8c5591a1135b60238d6c9b9f01d411f4693809a158c17c82288acb159402883d48ad715ac01885470d2516ae2d582849b9b095c241402d805a159c08585f30d271a4c0404497892e136a2e9c29906b90f762b383dc8ba3109426d45198ba214642e94dcb8aa20f2a34ac5890479030e33b869501851b8e38a86e29b93158c1144c9386f2324a6e3c17f024d37162ac82269b87110c26d4dc188aa0f326dfc551041a1bec1e64dbd8aca08a26ddc3590551328e2b282268a8b15146514db980d206d40524d958086088a468c675075219823b0c8b7117212b445a42bf857e160c6684745823a36543a24733857e1cca386c101031d1456468876088d3113430e812688c711a423143df80c20f7a01bc037083a1452385c5070d9e1cba28ac43f0e1a1c2c6588d030a2936de25888b69b6b0a0429f4db38a5a170a055c0ab050936c620b86ce9ac3105c3704ca39ac2328c2c64daf87260eca6d6c391076536ae48b84b115ed36a61c881f48df31be421f4da78aa616826d2c43511751cf63528c5687bb0f742f9873c9b4705240934761806e1d826d0c5e10861358e1bb81dc9a930e440f74cfd815a035239ac2d3024d1c1639a8bf48df31c1437c43c999620f2228ac515079533560348190990700440c848d199461dae2a2858e8ec3107467e47598c4214fa3abc4d908591d5620980288ea30314014474d8ce60ed239cc4f503b51cd65fc824d17e51cce2c1823c8e5713cc2884729873207d234ec69d00151c9e6c7850c8e4b0474468416989ca05a2119c56d04651c8e1b78d488e43080c66a470f86de320a31ec3c11ac508461cd863c83f307e4108420f83f2083a1e4c3b907911bce18e873887c30eec1f046b98de61ae2356c6f30d591b7e39a86de80cb1cd403247098e6a1cca33fc72b0cfd1c0e39587028e0f1d4438446d58eae1b52367c7610d9d19f63b0867c8dc31dac37046d78ed61b5a168c74d05a1103e3aa840e8e0b1d5438746c18eb21b0233bc7590ced134e39484d28dc71c9426946e18e42134a36fc72709a51b3e39184d2881f1c1c20746c18e0a103a1a7c6e3069d1a26370834e8cfb1b7c1a742d18d9e0b4213cc6c104f101963448064801719f4005467b8cf6002a33bc677001519fe33f800a9b3f13d42864d9d896a) (ReplayFast.packedGroup 6 0xf1475e4c8983e632240c84ab791ea2adc0b789be9e2b0b543104ed185fa0bfc0268226947716dc51d496389da13c44b14cbf872e32fa705c4110b59324e13d8379193e0b1c64982a5040602a40388213043a08fc63f853114d70b4c01444cb86f231fc64a82d50a7d056e0ad8ada86170ad418581e482b72a6c7a884cb02b63e2a51fc3651f0d20462b3851482b7056c1b2831b0bba3c5430685530b2a354c2e4853518a20f8c321415b8636056c7a48a6a82b7177c0ad859f1efe18320adc39706f632542ef831b02b6180c65c415b86f616bc1b2860d0cc60d0c37486c518da193c32584dd09da13a43118811147628fc0ad81e1016a36e4149830304e60b4c16182c71c16120c35f8ed09f172a6c7a884cb1f1617741b2831b0c163c563318f1506852b7e26c842a947f2b7c67a8a3e9f173dfc65c4f8985863dec1634f879ee60e7478ac6e90d8a3c527c2c5850c853e0e025840a9ef307747bc81de9b6b32546da835c9f030e1c1c189be9e2b29e45248ae904ea3c527b9c3851ee53dfe3318f7d94923cac5744f7b80e208fa7bcc04701ad3dc60ef81dd008e34ca7b1cc91068529ae1b283430dd21a9453589631e3e28ea535cc6d0d4a33d476e8938901f338418144cb89962b6a381c21304d5132e38185c10b7e16bc18d85dd1d9a132c217843109b20f945358f6307020d5c1b286630caa0e843748c6d0c96193c31184ed0c42203c29f4a6b86f2325472482d506ba0a743accb39020e2d2a265cf711ec6037c2e085bf0b5e0d9418d86630c06132c1c083a10dce1ba46348c6d0eb2193a265c5dd1d9a0de43308c950996084c77c89d3011e01c413549d399f634d464544cb81be0d9418d8f7906861b9c3748c6918da193c26584ed14d6274c1c281ea9ef3327c07f8cd29ec717743068d531972167c6c48ba114f23d8c50a4f718bba3b341cc8ee30cc2180c0fa866306f216bc64a80f901fa04041b28379063607cc6c38f71066a084c135809b00521c94311864b1eef1da47bac68706853dce1c18a589ee30cfc0db817d036a00a4584840b00963dbe0858b38997b0e5c65e4f6d85aa0d727b5c7110e9d3da63738c69097e3d9e4f38abf15ea3d960bb81e49ec708bc55f4f6182aa0c0a7afca7901c2279a7acc5270a46190a72dcf1706051d6626584ed03d6274a381cf5906f217b42ee860b0cc618242cc859f0b2a3b3472d870306ae0d6432a82a50552080417a8edb09b210443ac47038cc236245db8bb51742168c2b985cf0e9e1c0c3888d19087a2ebc20d83f117593d0e1ae8c9504fe14fa72dc3991e8609cc0fa80df1cb53b361e28ecc9cb70c6c1a186e70d92396a7a1c3791e85396e53c8a15157e0e1472d4f5d843e0a9a7adc69519f13d661bc839704f60a941778c7e9eaf31ac1ce4f5580960f527a9c01f03213d467a28ada9e9f16d45f64f4d96122e847a5c06b04713d263318cb89e8b19d47a24f47815e0a127a2cf3f17793d0e1528f4185de0d7279fc66715f13cf61cc86609e77056c0f04f0389ee3c0a78ac5bb1e293ce61c18c8e9e6f167c3044f3589fe07aa799c38703d53cc60708f2f82da0792796c6e707393cae1b28cf50e461da41a58f298d0e0e8a793c6c71d2d3c960b581c49e470dec6fd4f2182ee13fc0f44e678b6a399a78fc4f11d3d3c7665182270086102a78dcc8109e2327474f4f19865e0d0a78bc35b05553c5605e82928bb316ec5a045d58baa176429f4f1386f6077276cc0a31db13c461bc821f1c3b09ec15244cd8bb6387220bc4cd082d3ace1b28eb2990b13ec6424ed58a9e3b52744c4431d11079e27f81e69c0f0da47034e1786f2385a2b5c2530ad53c3e091819085a307fc168427983fa09e2207c3bd081d1b061de86c09e1b0db475b4edf86e23b7a6e5c03d1b95391e2748e469c9f0dbc7274de786fa379a6fdc4f71bf53c2e6478cfe9e130ddc1d343198abe0c62651c051194537661318dd89a8301446a04f0787223a8a75bc4ef1d6d3c1627784731d6d3c0e0ee81df01523302780c15903c13bfe3438cf69c230dc427886a518da074470886f09dfb13a4097837103a13bee1b0839c9dbb13bc76e4ef9846e14fc16a8c7e8bb7033c7354237846e176c64f4ef78cea32e277ac16d18a93bce27d84e50a0d0ede1db81e89de30d641a882a49ddf10bc26b850a9ddb0dec1d3413b814e00d409d4eeb89fe05bc0f44ee981be07aa773c0f503e932162568c849dcb0e6432e4ee38bba0372770c35b06a6084c1524e0b85860b1c0548e0a9c030de470082fc9dbf13c40e9424180e2090276dcedb085d3b7605d81d29db734d4039842a8cb70e5c2ef865a9db3084c1384d6d873207da183c34d07060c1c1ce434f870609d41ce834f060f0c1c15a431980920a84115431786320d2418b4085808e075c0428d6c853f157c14f82269daf01a408e81b1032135c62ad8d709dab0b9410743dd80c60f72769c06f0329346e00e8d1a8bfb154c2fe4db9809236e2438c55310e1389e7138cd29da3012c2034db98abe0a841134d839ab636e237bc6f71b0534562a8803d1a2a0832495c57d0b4121b643689eb017224aa767c28b048e27aa376c4f106e2193a34acc6b074101e603c8694805b151c129802c8d3b1b1c376413b8d3a04ea766c3c3085521c630185a090db212c43880c110d917f62d285fd0b85))) (q (ReplayFast.packedGroup 6 0xdbc14990499a8e1942823cc6903cd0ede27f84af076d4116134827100d63342821c6631dc54106037818aa0130e4c8045035a06a279a81fc36d0d3e1a8c78f503d98f21bc281dc41b1b9527ce03e89f2a0731c3c57c50378726197a81ac36f071a038413a80b91e3e1a8c354830b0d8e1c3c55e413d827a28aa605c2511815269e35689a6a06702e412a50319e8e0d725e2c55b0aaa1812496c9ed125a26141b78275178a3c7a816c0b912594026337865e978b0c2c351424d849a2c2c5d1824f178915e62bc90089c4732441d04bf989d640b25f9cd35001a349258cc18103e1094e1298bf91c462c92129cb19049e094c5f9502f89d60d8c816c12f03a12c3e1048b0e8bd317a411f82c09fb73f6c56d4b1d965a30441238bfe96332c641248b1ca0570f542b2804b054540a600a802702c1409e06480b2a04b0dc476e4ff58bc20b1246dcff511b60e4c56d50239a7607c2810c37118f9405e1f28430a0073924705853e9ebf198c1da43b788820eda46dc8db1ff53ba627f8ee891b7236c7af8331200609ec80ac5eb1c4e35fa801c8db1f8f17ac64f4f5f9b36236e7fa900311b62b6c5a4c333066208e473780751fee2afc48a8f5f13ce05b45a448db9fea236c56d49a78ed2194246dd00306620ccc80a90172042236c52c88e91fce269a46dc8db00ce2d2c7e380e118e626fa810c06900de408a80bc37906620ccc0829025202e40841518cfb0eb140860828d35202640844f98a5911d2269c03e816d1605405e1998331204a041410e80a5202e236e64d88db13fa3f9c4c25025820a356c0c580a5003e040c811d0172043326c7e38b4aa02b407c80a4c9b98e6326c47a501f83e601bc0fa501d86f2055c06881d8a0370294809804103b1174e2e981d8a02b07cc80a900306620ccc80d8ba116122e641238a14a0370a1c16c8105014a0044015804503220f8c5d08b99175a2ebc68c85510dfe336c0fc5015a00604141988333043a029480a9016a0332e845a582b3176d405e4f98c9b11d14056082900306620ccc10e80a516122854639807d11e9404e01f80a4a02334ec0f74fff86f23ffa807c6b103d1403631782fca01734242d090098af61982803ccfb1a6a0aa2802c3e30855400e7fa8379075a2b6a800c62f06053ffe10f855505f92e9e2c3807104792c3e09482fa960f173424842559dbe1a5c086424d84aa09341258b0e84ab2e9c12a8b0688eb18bc29f8475190d17be5ef8be10bde2f727fec57b0c86149c2d047559a7607dc21781810ea93a5e0f98e9703e93fee7fa8ada9c03087c7004ff980d608fa7fbc2391cde01d40f74ff5873609b27f9c4570c993ca67948768998f09ec6634f118b823c42663c395198d3fc60b683149fdf17743064f3b89ee3cea7f6c4ed083e193a7f5c75709453fa61c1832507413f9e0b68b7c856b0ad41a683109fcb0e647c54fe385a6047417d4fe186b60c0a7efc3650c993f762ee86609fb724541978a14998f17846634fd986ae0b4c69d81f488e725dc574836308e50d1e1a3839c9faf084c1534e9782fa34ea140c2811c152b7e56f84a28d3b1a7474b4fd587c610127e9cf991db93f4605c8b3888e711cc76e4fcf816a074a7e5c2751f953f3631c8d528cbf177432f4fcb81c20c2a7e4c3631db93f1e4f980e113093f16033806f038526560db81f29247248c4ca4fc38cea2ef2491c9e51e36248a09ecabd1e36255209cc3e30861000e09e800302713ec60aa82d31f613f061038a6a9f7f177c06e426d85b204141364fbd993a3b7a65fc5eb197d3eee13f835c861731a4364830b0d3d365e0c08d969f7316dc13a828e9f6f3e6463e4fb58732037c0fa4fb38092035a7d8c17d1c4934ee07e8d3a9f5f084c2d786231c013e9e36b86c9045e0c8c7d34fad87e611ea6aac4b9088635527d5c27305493e8e278864e9ecf0e340f5448b81fe122a7a2c2d318fd10f62788371087a0742715c4bf039134ce10e8151060111a61bd82d3028a049c17f8469088e18ba649c20905f528fe070838d1e691b0e7378e2a887b3274378426d82b62a6c1b28f45087a3dcc7d1826d0bba34cc51f8fa90b3e3d7c7b386630cbe182c53c8abf14920d5c1a885af04ea3eac4bb814d19260bec104828f1cbe1b0c36483069f5702e478f8f8d9d2e3da636386a89ecf3d7c7b983650746324e3738c691ee6324a699cf451536056c7d18f9d1f52056c5d54c939ed2324c1f18f669927351404684088e831d2c3a0858c84db0e642ee8ee31e7a198c7c68fab147e3ea4649859f014639ac13681f5043234ca7d5cf9d17563ea650a8323157d3e9e707834d05693e9669a800d1a653e8e0ad8f9b17553e7e7248f950a7d0aae1bc85c1043e0aaa7bec4af15e1324e53c8a4912ee13c462e474f8c5e0bfa388c14502ae00a221ecf4502b62a6c1cb85df1972198c21e8cb90cc635fc1cb85df1f3e3df221ec2af0bda0d947cd8cbb1f022f241d085190dd21d3c6368711087a13b432785af19263df27d0c62f06013e7e13d8c9f0b0e3e247cec59f1db13e6e55f832512293e6664883a29f2f31ac1d14f958b3218227c9cc6b03d53e461c28387134d3e3e75581f29f1b361c39080711ad93e2e390807103e93e1e1178c049eff02d476f4f51845e0c8c6024db595f2292478d8976921b0d6c1aa8db491ab24340bb88d49d7b) (q (ReplayFast.packedGroup 6 0xada4f2c2a9009a386a4bac07509450ade13a82b7157d25562dc80c1052124e609a82e720d505ee1c98cb502f62a6a36cc3710d4a31b476f8fa3016a40fa0bdc311156e37a41c9865d1972279c31c817b1b5e0dd453c838d12ea230c4aa89391fe20b3483086d892eb2afc63e8a4882f725d44f2891314ee0e3455e8ff10db21a940bd4c7d84ea0da41c482cd09e216dc34f8e5f0d461d7482282e518f92ade1c88ee6862309b445c42b198d21b5c34f81e505620c4216dcd511bbe0762136c2db04d9235646a8ab685b70b6c845c3771b5d41d61c590749d1313dc744506389ee077a16bc33105ad346e8398d1b0a7d3b4e845835c93fb006476949df8032410246ac9df11a927de83189fd13ee0c7450250998aa609a284bc0d1212b052c0ec4fd986762f32407ceab1fb233644075093a0ba3352848c0430149006600f8019020534366438d0c9a37346c0118102a11f10a4201508d8146099a845c1232113187416b4e2d859a0e2c7164ded86d213ac6f64f4b84723d2c03a81c0a10f0d9418e8e47210b31e43af5083849e3042780c4f706fa034478050818c522bc283fc075199d41f61c881f2a06b04b481a4b67825e2d9a83dc20b17313c7e1668f1ea0f30d943274dc389ee370a58ccd3b163200a283bc5851a1941d635986db1fe1418613a83670cf93fc616683211fe141161b586509d63148c2af90449b5b037c2184a4784ea2922175c32105d50b76362867d05ba0a3a51dc3771b59192e32585b51475192e3258a4688e70cac7b18e0685b711cc1cb906105b604f483b86631b6a19d42ef8c9f045a2b6c09e90751afe18e454d8abf06270b341c190671d620c4a83bccb908e541d61af8363129941c618e8f5688e7418409e90711b6a3dcc2394f1f86d23c7c83550738042006c0815071a0c22b6a832c3931ba5418616d897707260dd46be83b30cc62be47e98ae8a07f16bc1534df3871237ca652cca51c0d3f4e1b890649cef0da48358ca51ced187e30f844b05ad36d656d8db5157d0ba616682e89d6f11343104e058c5213a40988e0482f70da475b891282f30d8c7e9400782f6001c0bc503987c6102281ac13112d53f2e1b58e669f6b41ac64e8e469ed30cac7118e069e7f080410182689e3f04d48304efb807e035275bc12d18f939461c88dd386ea0eca6dac31d15352b660b781ac937f131420549b39f6a0ae22d5ce511ed23ada16dc2db12ed0d363378cb885b729242d5813d1e3e1a94374834d1f023bec8298663136632e478f86a306e204f416d8a4f1f9629fa16dcf1f0d4a1ba477d86a90d8e02e41b882da936726cc18e89be869b16ac1a68a59a0122b6a1a6c13d14b22a1c56c834c94b329646da8cb894b340d453c46ab9ba61a9a2d5d03912ee04f454d85ab15b60c7455f45ab94923c7c35286e915b63bec1a183851e7e29e216dc2db063a40fc13a8a58869b2a8c3558a62857b0af42d542db869a0b6c1465039997625dc52480b91e3e1aa43638db51dc629e413a90389b6b198c3378db4a0df157c02182289cef04d473b506d8afe3dea835c36909d604d40e850698dd2419e1c183a09f8f09ec7e35065a04a32747334f2187163c827e3d0151f8d36f60288dbc85cf1a9c36a82e69c5b05dc27f83151c5a07a2355c2cd04ea0dbc78f83890d55418e8318a7f06522a8a831c31f06462a1a830cca505d5417e3b386851c0d417600880190149269e2788371134e3b7a82cc021002603527fdc049008e0bea6c1c109161133261b0828e99070e5466445a79b06320c06b429386c20a4a219c5a708653fd62fd8b249b07005c00680d691b716541f28406827b04f465d88da91c30dec47049ed9426010c17d48e1829a1c8c73548db9ff62afc4f3905f1fea236c4708af90b6e413a470c8db06620ccc4708d8313d93fd6198833306e604f446d81051492418482c8b0920ba406c03580671fe9417682c8b09020a255482e8fd0a0c30ccc19889e7142a24546c1c10502da01f45be8d8316112b664ad906115b1417e82f8ffa9f373e6c56d50619e923c6a82fc13d15cf0dcc68f464b8b762b9a144c2890c95416e2ac8555060140ce1f18fea9e7f3cfc56d4e73828a39ca4efc17102da277a736ce6d058940b629a852d0c853fde2db904a9e7f198c7df8f3e8b0f161c3214b49840a080c1614a1b9c5a0c42509c2fb0ac6089a4f9c5530b42251629685c4925b17a4491c075058117a62f482c684db2ef40adcf3f15b504f6136815b1426236c136837320122ce409e81d905e6171c5cc8bb50516292209ec3730726236c136833120120ecc3318a1316720ccc5a4813d12461ca406f894518e640b47fb4923827a248c1c58b3914f2041c639892c928b286c4a289f320653b6e76d8c9b89ae104c7bc415b85b2056a509c26d05b2284c0adc10502b5284e1b98d7d072609b4198833311b604142e381ab176a2c2482d89f3169216dc64d8a1293e727cc47445ab815e16aa82ed013007e005c069505b91c201f44f6505991ea01f44fe4ff7872228ac4f68ff718e51a7634e905280ef35b4218872500ed415e2cf860ca0ab0f8c6a2505386c20e8a828c6b31ba71a840d643eb885e10c420883ea8e47158c6e982fa84db09b433188db149229e413a872315d1158e17d856305fd413e2e38bb484db0ed413683b515b5413620980d6a097) (ReplayFast.packedGroup 6 0x7cc6448191084a0044169811d07aa11a4201840504ca0cfa290c1010bba3cf41cc866f0cc614841f1900518a213642a18549830612fc251454383e6126c391859f067e2ec45d5909d1fc5148600181010bba3cf428084f9205a3d642e486090b2a190c30d85d11e7a40b47ac85c90c12165432186170c220e647c581fb976a2e845dc8bb7175e0eec2b88d1903f6168c2a485208a332ee45db8bb30a32150c2b38740889f177400c844f09b617442088d451a36019c2cc86090aba101a391c609080615742e4468b848a2e62001c37b1bf6000a2e9c68b09c61afa119cba517862f741198be480ef19847b68f848007000c2ee8ebd00ee10c421784d7082619bc39185d306f6033c0f08c8b040a31d22e9c5dd0cde000c03b8723086210bc20984111d7a174c63a852b1db7172479b45d38bba000c2e9842e99370dec63fcc9514d729ac1ae4723885e135c63b833f085e104c26b84311d7a0dec28e8c7503c2033c3914c758e2201b408b472386f6078439180cb06ae0b4c16a86610052161474e8642933f263484d899e80ef1774001837b00ee364c63a48a587c61fe628087608b270e1c85440778bba000c03b866f0ff23f8c45285928a5f14bc291862e914b407476d83871d7a0dec217843109ae104c789814507ce1c4469182010a3a3de4152451d8402081c28e45938bba164a3fcc5dd0006140485384308b270dec64d842e8007164c0018c7f06f619bc2ee87f91fc6229463a8f1187c634b23fcc593000631fc80e84e301be19bc3318fa51d7e0e2c35f83810fee1fe47a2848a8b27000c63f80771e2212ac806814d1cd63f142c98d34a01b3c44001901d0bba3b3480683971e8a2d24245500d8956000c80e900d00ce01cc20484050b320f52806c077000631fc255901d06f633ec8038d3513a60a8c30180a51c6d3c460018c7f09c6037c33185631f4931fe80e837b0bba033c07880eb1d9a07640a287111a4608041514593872e3f1c63f8f110426164a7d2c0770d153ca61b28f291fbd164e2c983351d313b6e46c84b313b9383e390826a8d7f1afc75f476b93c612b44ee4749870e0e1470746bf8ac60e341c58a548d17275c21b886a8adf41cc2c2807319f6401c7b68e48800701dc33785dd0cc63b6c1ab8381072e19540018fa48a3b14f4295900c805f16ec8254003820a0dec0e685ed05b242940cb814d1cd631d435f84d7085632dc3b58bbb176e2d5c5d08b090ade00bc02c807f0d1a1a2c34d8749010e000c2e784ad0a3a18ea3b5cbbb176e2d5c5d08bb1161215bc017805907ea0fbc03f8bb3175a1a44127876aa14b3b3407580f101be0dec8588fe3214a1c44100853d0a561f1c31784fd05fa07ac18d8c69215d42968528f12a163138c76685011d7e1f1c3888f1309ae10ac853cd5f17613e9676d8655072e0e0406f807706f619bc2ee86630a02138c64d8fa51cd6277c2158cb71abe429c5f28b831d7e2e9418789c2a14f3f8c853909d068542be37390a986ca0e82852c4d5095642bc25290a502d642a2857d0a1214e414c47150ad8b3e09ac71bc565081536be75f8daf1c6e42ae42d8437131d42a60f28ce398d21b9c67150a59332429463c90529cbf31b467a4e3786c238dc8294daf9b5e397c4cf50a78dce1ba46348c6d214a13f40f54fb385162fda76dc37b0bba32543308edb01ee03c40758ecd214e1c4478984d715853de618d85af1d653b6e2ee837b192a198476d80ff01f60dec7bc84d715863b3416a86170e220c0c7d981d89db71774330807706f6429c76d4885883a221276dc5dd15863b6c26b81dea14f0dec29a8f471ed942964eb909f99ea26624c1c323138521664c1843710b1426e4318e791389374e1c2836104ea374c8294fe391fe12cc5684fa38d2a07aa739c38d1d7d397e1c48ebf10c6271473c898c9c1f0e0c4ce4dd38d3e1b9a561d0051f0a10aa501c3891c1d27ee27d89e2914b1d3c452843715851d3e2568ad08d5f27ec501898109fe0e2c35745d389ae3c4a2b1c4fd070e1aba03bc0770e5111a617f86170ac501de6e990a500ee0e642ee8f3d06f6325423485d31d9a34ea2e9c37b05a605142e98fe288d311a47668e7288d33d642348e5f1a7501de1cc85dd1e7a0dec64a8fa31bf601da392c2d31c4901de1cc8cbf1f16177479e837b0cde0cfc10987250b3e01dc6c286088e4b084c1bd8399192a177479e866f0e9e09ac2bc860321363b34770861b1a76051430b8725024d1d3e1bd8399192a177479e82651d9a182469d8d8505a6427a2b1c5630e9d429680e8dd2a14710dc56450a1896212cc577509f828a0c0a7d1cfa303e5427684e8325145a297444f8e79155d427684e88469ce734ec1698e72a1370dec1cc8c950bba3b3469d8145213542764838f2b11c5426e2ee859b0c0614fc31784111fc216b27a9c4b115ad386e00b8f529ba7386c1cc85dd1e7a124439481f3203e03e41bd8f791ba6127c6964e1b89220dec1cc872901f23de40f985dd1e7a32ec0c183a5050a3db470d86429f47060c74b8e5f8a7614c43214e1b8b0a34b26e9c37b0322169c0a281d89b5f295444a8a9f1cf228a263ec4f71bcd2af607a8ea485630e341584a779e1a324482945ab813a045a248c0f50e510ade06085b90b5505ee54d83931ba632e453c817b092217341888ab7142a279c1c68a4906d6)))) (q (q (ReplayFast.packedGroup 6 0x21b4766855f053e089c2b784088adb1d542ee856d00ce0fe46a2456d8eaa000c5f9860310da17742b6866106a20d6415486c31b8a2bea436c00f001a040a2b6c6030eaa00dc001866f174e15ec5f985dd15f621b430c815500de15b46a2486d8bba17b419f886d0d752bf66db884690db2fcc039886d06f2401a57dc2a717322e845da8b391612107c767475587321d540fa4a6b8aba1822016c05900591d562ee80fd1d9a3cf41cc803714d62bf46968afb1f623a8c04c87550a7a14cc3214afb814a05741e88ea915f52bf6766842507c62bec7d880990eaa14f45614afba12607ca535c399006e07cc07e866f14d62bf4203840908d60f3c1e884c5096e11b419f819106020b4c57d4afd94d600dc2ee8ecd1e7a0e642128afd098a102c56183d10a7a3a5a57ec3e3084a0e6401b81f301fa177479e866f15863d6419f819105aa18ac008814906022bee17f8379044d29ae01b81010d8629ac2f685dd0c061aea535c39903e603f42ee8f3d084a0f8c1f883f5158618ac23f8155029206424c1c3791e8521b65da8b0916722e845d5841f049621b2452c62b08f915b61f183f119b211fa0fdcbdd0ada159c5f0405f8d4a2b2451b8f0d12b900de0fd803700be01de050811680bf07ec02f809f006e045a02fc5010bba07ec01b84311abe0f8c001866f0bda045c1fc807719da1b0c19f857500bd01de2ee8431085e104c1f1811707f2182404a8655022a036c1bc829d00ed09c61018266806f07ec01b80eb01ee000c2ee85010142167c30488a513060cd41388ed90432265606d81189307357c08c88db90b6101a452c59f215a0a6e65b8408847b08042af80790b9101fe1bc8e0280f30de414d821d14d500de0fd85dd00fe182407b80f501be138c082866f0cc601e404f810f012a08f466e85ed080612ac361833f0d7e11345d18b3b178200dc5df423d87c60fdc2ba8bb080f3140400181fb00fe177430485af01ee13e427181191b72216c203840b00f21744680823c90b715747aa423d87c607ec21280f501be19bc2ee86630956229433083811d7e1abc2268eb280ff180c0fd80f101ee17742f68595047a01fc35dcbb5176e2ebc5d085a30ae6216c68c444d939a260c4c3403780c600da03fc1fb01ee03c42ca823d0c0603ac280800309f21774766810505b20fc41f183f507f204642268bb517622e845d68b09173242842a5803d00b201fc12386ba889b16642ca85dd0402012401485d11b8a113414c9002914b177430d8ac290bb0544029485b9d82173a424cd4f10ba2194424885b0a2b0e1453b423384661266083810915f508ce59a810b15f9017e5a78ba500be08ca0fdc5dd03f610bc20880030862236c28a8d7f197a03643ac88a50b3e18242e48f5909322ec228ac8db0a2a000c2ee81fb085e104c2188995167e3bec5a5ccb704d52cfe2ee84310a021d644528cb704d22ec419a8d5e932b167c46dc5dd000607ec218851510de146403c842f08261044766901711b6340443b87591df6242e6c18b4a91b70de430185991a4e0a9c1528013008e0d6c1ac853f0606185c330486f8bba39b228cc0d90eb201e4442901907e2340443745158bba07ec21784110a2a084c10d8eda8a2b17740fd8e6d0bba07ec2b28003085e104c2188079110a087406a8759114a2ec42ee8003086201e4442821f085e104c10e80d511b6182414d82011d9a10442f6901707ce0fdc28c853f00520d5c32a8eb705ea145214bc4fd052e07a228ac24d0a29236e1fa8bb0910b03643ac8b39203222145d6474f870e3e4a178c2f11e8118660e182f30391184e0a881411a7518461bc804b009e396a2bad0a1122212b4485451597762e845d68b39176615d428a456d97ba2f3c28a8b3e8a430d6c1aa8302855f040c0078227055d113e7b78b08855f2e845d68d0116722ecc2b6851485571d3c56b41fb855e0de429085dd1d9a000c227842b18a2104c155865503f63254320863f1c923e545e142ab86f233b43308bf302060d64155806720560aa4301840683f717742278c51055e0de42908ecd0caa3d6464a81fb1df23f1a0fdcf590bba10ac20982410206003403383d5080e236c30186430c22185c0fd444f855e0de400185210a0213e42f6807307c60f9467d8519072e19542e88cb7200e27f422786030c320c3e5dd8ba117722ecc5be830f0c2514661f183790bba01da157c66f0006148428084f90cc6036415785dd19da14642158d4509b201bc25489950a4e148c22749958bba10ac26c8ced1a8a01bc2548067001a19841c0835709c6037c1ea840511b612ac22786210c4636ba28cc5dd07c60f9422785270a6a172430483f507f22ec459c8b0902161fe2157c6550006148428084f90bba3b342f6899507c6190431f900518a2104c5e185990c1236142ae840700ce040c157851887bb2e845db8baf07ba2eca5e1c53f1692346a4cad02d1eb21724304859f0b2a3dec32186110c36185c2e881fa8e8315642aa8d27054e0a940238fe08a870b4c2a1449d893a17422a1c141024d14862ee8f3d07323b3400185010a420de464a854307c6190431f8c511f3d150e1cc8379192a177479e84f91d9a19bc8168f590a861d045e189951d2e32cc6994bc387320de464a85dd1d9a3a5c10e809908121014301804b054d1d0621290768a873d6407e84f90992) (q (ReplayFast.packedGroup 6 0x8de03c80eb01ee00b401b80030142167c205840907a226541098cb71d7103f613d82a281f70804138407981f600b401b80030cde1774331859f1d9a182403c80fd00ce026c1fe83f7085631446a284d909ae104c1cb8b4909163d1421f40fd8bba167c3048ecd01fa084c2df85c104d601c44e98397046e132a07ececd096e131425580df01b20bdc07e82810e1a08f2140cc5113fa101a11ec42507de118c0ae8725091503f606c84e3053a267c1b28b391612042c42440798bba00b42cf8609000603ec76682430bda0e6479e810101f203f40f98d8700f20ff477d828080f3383c1378079047909a605d891882bb057410c805281f700b401b80fb066a055462940fb800600dc01685dd0b3e182413480fb0576026c68b82f88577084c205826b07a20aec17ccd25191503ee2ee8003006e00b42cf860904d23b3412185ed01b20bdc07d806701360be424582d3088e0524093830f18a21c8a187c3e3031d0be66a283f305032ecc59c8bb710222eb207dc5dd006e00b42cf860904d217b457d840b081214d4208828107c603ec5618d7e81f710240398019031a32dc07d8655061d09a6766824307323cf408080f901fa07cc6c382f906f2084c64a826b04d2026c407858517662e642a383dc85f3361c1cc82f701f6026c755823fa05a3d642e440fb95f6383c13780798b520bc2016c5dd005a03ec218807907ee045a03cc037005a03ec2ee842f0826104426b84d908623b3480b83e705f2182475a85c9047e01e408b83f31f5a11e4680862b0f9611d217cc3f9022d0a7627e8ebf0ac60e342838a6111ce411c39640fb81f600b407580f101ea17747668037098a12dc14e810f012a0ff41fb84010856314430484d909ae10fc17c818f0a6600a4222c2d31b4510fe17b85c9005218b40a48480853b00b407a866f006e03ec25b84ab0bba03dc36180eb01e2037c3318119087e18246dc8d0109c616bc05a85dd1d9a11141bc80cd053a1afc3578c7f089a0e047594445888a0d242328563071a27c2232c97b1302374c4be44459d7e25ec4c0869d12f910fe01680fb0bba03dc36185ed0c060fd435d42f78a5614e42e442d585a6371a07fc5231d8d03ee2ee802d01ee1b0c07580f101ea3b3401b80ff0856314426c80fb0812027c08780950c121c8c17c85330b1600a432082d305a903ee2ee802d01ee1b0c08285ed0c060bdc1ff80fa85ef165401b85dd005a03fc215856f0c06135c26c8c5101d603c47668003080a0f4408c80db06f20bdc1528359040a348c33081490c7a11f217bc4d709b2080466f82992006052445240ff8bba00b407580f101ea3b3401b83e307ca03fc04f810f012a0fe41f9860905f20bdc295862d169d0be63378379067e01e4151835b1a46052417d4079840201e43158e4885ef172429c802905a6111c16ac149031e049a07fc425005a03ac07885dd1d9a00dc00180ff08160f4414f8467050204646dc80db06f20abe14e830306ae31fa03cc20100f239241ab865508890a7e2ee8608850311c423285d081ff17b42ee802d020a03dc361860307e203ee5db8bb517422eb42d185730836173c7b5843e815f0e1c1d1402d805a00dc2ee842f0862136426b80af00da18641fb8fac815f000c337802d015e03ec2ee8431006e405c26283ef07ce08fc2ee8609085e104c75e82c5110a0de419f824d10ee1d6482c80d51c920b547fd40fb8bba0fd421840af805a000c3aa8037015e1774217841109ae136475e86091d6a172421886090826405c20583e307ce0f4406a875901f62bf45d840fb89ae13640aa81c308fa065431580251c9102be2ee842f09ae1364218860307e211ec23c815d05f20bdc1f38d27053e1462016c0af0eaa00dc33785dd1d9a00b4033861901fe0e5c6bf80fb05020fdc628823d19a6327c16185c906b60d545d240ff80ce0fdc6a2402d8bba02bc00180370ada0e5c6bf80ff055e182466980fb01fe3b3464f82c30b5208f406c802c855f0e5c07f866f0c0615e411f82ae8ba7055419f42af898a0aba2b6c0af01be19bc3aa86630956174a057c037015e03fc59f86191afe19bc3aa85dd0502180c6698397193e0b0c1ad83550b5215b45d285c88c3305540ae80a4850317741cb80ff0c1215e411f83970bba18242bc82811d9a327c1618dd906b60d542cc82af0c322f0a5d2c62d06052d3e23f814900512cfe3aa80af1afe0e5c2ee8b3f0576389a59fc037015e03fc14f85dd0c120e5c64f82c30b522bee20589fd879e17222b6c55f1e390a7e1cb866f0c0615e411f85dd05020e5c5a485791d9a327c161835b06aa0a7c2b6842b0ade14fc15786198c563d822b7c4d709b218b42ab84788adb177476683970af22d241408c9f053e0b0c1aa835b1afe0abc0aa81c3055a0c0a157c5dd072e0b0c1aa835b193e0a045a485791d9a166429f833f0c563b4214fc5591b8a328c29f815d0c5611fa057c56d0eaa21b483985dd1d9a000c01b85ed17e60a7c03380a51a8a040c36183e502aa0fcc057847f0c5a18ac80182ae853f177414f86610d860d641a883570eaa000c5f9856d0cde00dc016860910da41cc2af82270ade055430c8fc520aa27f22b7c33f08121094766840b07ca119c801862b05fd0a7e5d385dd0ada19543aa800317e60a7c016cb9917662e845db8b39005a2c2214fc5dd0c12) (ReplayFast.packedGroup 6 0x154c2e147af8aa61eba3d8c57f04ba3fe23d7c6030b891eae83086e88f4f397c374479d870e0d8c27287959f32074a3c4c32b18d51e1609781ce8523082c1484751802a032c3a8477f96fe2c2c0cc8b588ef723744fc832b140d10862108b388edb08dc3b6430580220c123b6cacd15a612bc47e432986520d0a39ec73d0e5d1c161af832b074114de1b28d4e8a6313d47434529871e327a284c0cf0545139e6d68ebe84c71c1413182451815105e1998e98878b027c08c43c380b634521e0c4e9088204c43914263980a092460d41e7888204bc20b86e0804f3d5c245402384162d1200acb4b0029007620e841b1681005600a883f1071005613183c3004e00741e283c1103e005401187a70f3a10b426384c10976037c3c487ab101606343d781e709ce2e0427f84411b621ac2011c01504c6008c294877b0bf22ed2011c7c5103e009c00e84c7098212ec814879510420634416812f0f61005640f8263002a008c64383991dce142427980d50a6e14c4814876d0f0a10e440d476d902a20843ca877f017604bc59b45378eda1e9a294c5370a52170a647c38720a5322e19b8c7499130e141d1479b86ea37f23bbc09f022d0ade1b682b684c7098c41c879b0eee1dfc21b881498eb0ddc1d64c6f870e0d8c1d14777886a1dda635c48b18d63aea633c36313a5314e3348fde98130e5c7474c0799e20e825fbc0030cbd14c62988ee48eab0e343aa4b4b87860f145a5445fa0d6388422f4be588a62d7a29dc331076914c6298853b0c862f861cc8ea297bb0d9471a4bd386d6323c7234b5b98f2391a5a7c09f039523ee7708e16906732440e8482986ca3fa23bbc43b0eed202e3c487af02de1e723f7c3931ce11ece3978c6d1c8d0f1e0b58c5484c70f1c40587ef0a2508a613182288edb1ecc21c876c878f143427a85130cc60f1a40fc4f5190d202e1e183c108051ee61ba8d7c8f6305bc5a9479b8a5214c41e183c10f350f1e3bd83c70f621ecc21a87a6878f1dec1e283c70f7213d426d47ef8c023b323e1cb4f20411e6e2028bdd08051df609490208ef71df43bd45098a12321a3bdc77b107e1e6c41c84c110511e6e3bd883f0f8612ac1b884f1107220cc26384410f362fe409787eb8d4e1c5422e47c3897620e21d9c37307651df65ad881a8ef71dec289877d0cda1dee3bd88388efb1dec1e083c3080610140e685310a52009c00a853b0b42028c13280a104c61f0c3be813d0fde18c40af8fb508fe207a3e1c1cd0a6e14a401380150a76008c47d81610c5e0c042e180d50f86202c7da87ea8f872d6c3e147ef8efa04f43f747c387821f0c5d2c41f17a51f0e1e08b3c8ef71dec5d2872f1786206a3bdc77b0a061f0a5eec0a10b411f0e1e383c309420f14802865317cd1dee27d84fd07860f143e1842b085a177407a882d08761dea5d2cba509e2141c1e183c1080a206c419843709621e1404f879a907f0f0c1e2881b086a2d2c41f4bc386e21a946368ba79fda3b7a5d2c81b086a0f1480285dd107d2d6e20e841b167d2d3e64e86ec9697177421548fb87820f1c27988fb08f62d263118129087923ee1e083c711f52cfe7de86ec8ad300fc7c145458ad215122d4c5a50b520b1a591c1b519a92bf61b785b709c6193a229cafd16b6114c5b24afd88ae11545ea43cd807a0f3257dc371191e1bb2561c43715d529861e1907694270c9456e49fd8d5a4092456c5b70b7622b24f8c37703b1274e09786ab17f1267e37486ef0d4a31b4384899582d21bc24c0c16d19f20c84828497d848a30424bdc03d03f1258e7cc8c5691f713cc23c48f986ee418a473c4d909ae11e2455c3911f1d22961af85b71e1522160b6838b052d217627984b518dd21261bc82131cb52046810880f9a2607a23aace071a263baa3a2c3650b6e38c482947258bce10aa391ce470c52392a386c36903a11b361c58f648d7f138c4b1403980723b5235dc5551d951abe1b48eac869f1b341a7469d80de1d122b7c3630add18ae07a81168c331554700461181b6007c0b0459586da074a2c5ccf51265087610e885c8b0b005c00680da8ae7266478689268adf388c0e942af82820aba2b6cb21180e092c60b45198ac20f52265c0e11ce5122e1c38eea88eb384476f835b18cd11c614b886a88db33d443d446b81c23d9a233cd9909410a0e14185ac88cb14fc13f9002888b1ba41cf443f86da0742210c42117591096209842c87e70d5c1a882fc8577080415d43e7898a10220a4c01105a6052450943dd86f63cea187c44708890be65848bb3049e2e8216ac36303a50aee10282a4855f112c16a429d9e1a1ab43b48cf48503138426f88aa84e3156c6b485c8847b15542ac82fc846f08dc47c84b1159508de25984ad11f50146028861084330db478241fb86f6055c03cc04b03b101de5fb8c09048e2c8a01bc41b0a963b12016c37b1f820bfc17e82010e21000e016807900ee17740168079006e000c12185ed0b3e028c04d842f0862104c1f983f707c603543ac8afd03f505760b58296806f000c01b802d00f2177421883e70b3e10bc209841109ae136475e860902ba32f411e415d81b22bec0ae83ef087d05761e8815c80f301e40168037000608dc2ee8ecd01d603c407b80a10b3e182408c8219080e0a04235846d07a20de410982ae8433086406d823d84262d2a10cc2191695))) (q (q (ReplayFast.packedGroup 6 0x1e861b189628f1b000c09e478786d23b723c0c4bb0a19143e3fb83890fb912d6070874e85ef058440242c3872e0b0a10cc3710cd20c8c1d04161802600943c082190a1e12d40b082f70f0e12d4690852b0a7a18bc5b242f78a561e04287853d096a18bc10c8025002605845a482f68a1f08643c0850f0f1a36743d047bb9af61e5a3d0c52b0026009429e820102c23e823c6c50f04321e041cd878d0a56004c012853d0c62057c42e8d2116ed1df631187ec8a1f38bc71f82190f021ed42958013004a14f4287831b06c6081c10087a10f221eec1d08d070dd2188c352877d06051e8618d837910761f5c7bb8c808a1f18c40af885d18f108663c087a1104a14ac29e862f0f6a1e0428787c706c613ac18d82190fca0e8437486a503a204a45a4856f097a08046838afb08ae3ecc3eb47e587023a8c3dd421986c61ea43f2881704321f5c5a48cdf07391f1e3d08d21104a1fcc6e287fa8f4312f46ab450f8a1e14cc2958203040242342d08c048a1f1e843c087b50fca1f1c33187f30ff60b3418e8e770a1e20923f2ce8d1c211f1e278852b0a7a18c41b183a31e521ba469086a517f91e86145837905ef0bdc3da47818f6a1e0433685d98a6614f43218d5285ef1f5c0098021102e0bdc06d80c10bb11e063c087a910761e841c187fa8f432bec2da88168f031ea418d883b0f021f5c3d087f3063a1fea3c0c4f10e8a3c6c1c383850f021f943e347a186f21e82239c7970f6a20bc4d987910a6614f4239866d0c863b92239c4f10f5220ec70187d706f211cc3f94e0389e21a5c70149b38f2213c419587f306f21f5c4d987a910763c6c701c7450f020e143f2cdeb0fc926ce3368e8d01ba1f942e6838504ea380c35186c91365380e7868816905f1e5c4178d7b864a1fea417c79706c620bc3e38027870e009a63ccd210f0e10f25bbc78716ed2d2610382011af51d1633387448f9b110422f47a1840e080417e8b4905f50a2e1038201051514763368ee285170bec0aa851c805b00b418d83430dd21a9463687b504022e643eb86ed05163b7a07dc4bb0a2500b6009801b004a0804010802d06021e840b080fb1e7e1ebc200859f177a355c33a47a18402080c84647758026008406987a10eea3f443e647db9c062d047008b3885830e0c1c287bb05821f6a1a4cc7906923812711c2cd1c09314e2718c529a0f40f41d04c9586c6388c8174c1b89fa13941d0856f0dce02d463481eb01be044a3ddc38707061eea161c5df05852ff681087ed82522172160c203040a0e5416047e78966306a3d4c66710750996202826508051e7e2718f288f230e6464a478f8cd220d23c3c78f0f0e1e423c7c79f0f521fb23c6c78f0fce1fdc195878c92fb080c1008bff12fa308a409c20b17f91f4e13a8d068f5f0e4c3d747d190261f4c2da87d08b2b141c65685948f5f1f5c3d785bb102d204e2dd85b71025348669087f29c632ff4607824716550b0607982c08f5f1ebc64a4e2784022ffa602c2630f951ebe1b98e270f5d2c7e58f8247180938b619687969c4f1fcc100907b0fad348631488248f5f1f2c1bb87af1a421ed23d7c5391e7e0ed43d78bb49a430ddc1b98013004a0cdc69087970fe604b45ab478b840a081c1ba835c8f0f1e2c09a87868f5304b43d44e218eca1da4363868705260d2c1cf42e385c20b8a15dc5390a560df42e182ba9c2f1b648344e1187060e143ed4e0f859a39da63cce4718f21c12171c2e308791e7e09781310f3d1fa61b48f688f1f1fa4190831d0f1d1fa63c583250fd1035e009802101ad1a2e3458baa8e9f1d3c1a14e03976a38061458b988d17080c100868b174137ee3da80b90fad376633488049ba70c747164dc78c8219626e2c31d1e3d37062ef8660915b22b443e85b5110117a62f48017001a0352355c6ab20411a5634a81e89b2f005c0068d969b6f13bc05d856e9b6313a43674daf870e3e5c2354dad82de12c414b4da381ea07c20f7c39501e607ba6ccc5bb1a2932f61ca8cbc9b2f2d1407681f099671554659445b88b61b82697c5eb1a5d360e1c78c649ad312c42834d2386ee13d46ed8d2303b928860fa901f144134f627d8c1a9a77190431f82289a6712c47794d23a0fa31fc6d44d1b89fa11aa68ac3651c620e8a67dc3e3094533c633883930cb9337e37481290d4a4082669c0f70b5533066348c54997b07d400a81f2993b41440f4445f89d604d422f43b782de0eda64dc5e70bc608a2648cceb19ca100a046c099011a00a2643c03300b23b0a63fc0a9008e0052638c1f506a2077a34bcf631d3d0f362a8845507990436086869703a502be1b280ae9837137c283413ba04204ec76f4c0b8822178c2174015802a31c2455c015115500b600a802c930700544c14465802a11925c0c0151f81184e00a861296b3005463f4b4b802a326a388c0150e212c6600a8b18968b00546cb4b37802a408a1f5c01507d5175600a85d495a700548084a91802a3a5a512c0151a75243600a890c94430054781483f802a392241cc0151d55050e00a8142905b00546604821802a38f2266c01509991a7600a869c8a7f00546914229802a14fa014c0150051010e02182288def1bdc6e0481f88821c8e2748722810700c402b808290371d9c34286ae902b0c74833447b8b9634f423d480b901628842da8a24901716ec2db8a908f8b) (ReplayFast.packedGroup 6 0x1a143c58793101a1eb48128edf0ef21ed605a83c48f171e2c80247a38c661ebc3b386850f2e1e8c41347af86ca1e923d4c7510a1a13743318365077e0ef427f86e10eba19b43d2c83d1cce20623d1c45720411e5e3a887918a1a1e3e27a87b6891f123c41887511c7e0f8c3a883bb189a1e0426a8d2d0f17194c6ac47758ea238fa0e3c09f038d1dc62da86ec8edf19c43d246f98ea2144a247c7fd09fe0efc1dd8177091e1c6c37c84ed10311d462638799097613043a8883109fe209c1df83bd1b611d4625d875109fe20c23a8c71b095620c41df83bb02de123a391c29905e1120627b816109010846108877a8e23199c67b46f9877a0efc36744cf8966391c3918767099e1c243f346f586ca3ce47ef469d8d3a0c841928a888d3b23c418e88fe8d172e9459e4657827e119231ed081153518c63348dd886170d941c3832506163cb2309cb2d04963042122c245165e091c6004245848a092c58d415f804a057c0b280c920c517661668e4c8867169421945d5821e404a009c0131b8117160098b488aef004c63f453d8026365a046c013011914e60098c9a8a67004c69d452b802632f2287c013144111ce0098d2288cb004c3a8401580260052210c01311550fae009846487bf004c68643cd8026184a180c0130e210bde0098a608587004c58c42c180262d12145c013166d098e00983ea8453004c2ea420780262b4a102c0131521080e0098a248403004c41f41bd802620e20a1c01302850586009882c81af004c41040d380261a72016c0130c7900a60098228804b004c0144021872e08ea00dc5f10bee30c2009c013051600840168243067d004e299852b040600b41008263048600942d086010c060084009801b01a62c7c5fa8c1d183e02941ff81050df2305a069c0210f2e00b41028201065e38b440287f318c21eba010c02d0d160094016824301ae14cc438820702c208041028c610026008416180d3037a0ffc5da8b39058210846fd887c8587027c0de420782c214ac29e820704020dec0a68eed200105860b0828b804a0ea43c541bd805a080c1008b991742091c5844161805a090c19c402582c20092031c3f71b1d00960168243004a00b44be806301f6200a031c02d00c600b41218025804a0cfa031c97d0bb21ea2012c025005a080c10081bd0372018c58e4025804a035e016820104063402012c02501ae0b0c016820110060a2c20084c7060220141088b1e858700b4121820704020a2c40184c7097620141a0847306f60c0a145c02d048614cc295853d1006357431740d7804a018e2898802804b2dcc016820304022c744be87ed18222ffc00d802507fe10041fc8c27185a30a41e680630aee1bd468183df07c22e5c24281b5032100b6145802d1ba60b0c06b879106f60cec3dd8baa858700b46e98804857713d436e428b840a00b4100828b0a1214e429585c901ae1f2c0168bb5040a0804145850905860aec3e842c3840a080414585090b3e1f42160c2010fb50aee7f78f3f040a080414585091ba614e429580130036008419d8b4b0cae3a6a145c28b0a7214ac72b866d057617143e88bb485170a2c6e9880285170a2c16190730406177480c87708517374c7e140d78f9600b4101820105820bdc1458e93198a143c06b428b8a561f2c016853d051618c46908bb88a1f02742cf826a85ef374c33a82e389ea3722160c52b0a7a0a2c31882e31aaa17646e982c085c70a2c690852b0a7a18c46e98e5710062fc2160c7a9177900b601681618f5e0dd44d9402d8f6a0b8c40287cb02c20b040098025005a057c3f9836304022e645ab82e105ca341a016c36304020e8c37486d906c60e8c3748c6d005a188c37842e3900a0bdc3c742c185ee20140b087cb0406080484687b50ff60c6c1008363106a1394401856f15f6385c70087d682c30584171838305821dd2171c7af0a1e004c01087cf0f461fdc1c587bd1bd60b8c0698fd08a1f384428742e38a7214ac0098201004237ac161876f01a617143ed416185c6058440242e387021e2a0b0c38102c21e3c3da85330a5614f410382010db22e64374898306860b8c3f94e0580063b8a3f2c35f0fc92cf600e8b3c9c0703047c68f0c974b00745d2424984922e7a6ecc4fd1b5d374e1bb89b29b93131c286428b86f60a2a6e2c4e30cd23452401cdd90f1e200a58fc20304022c7c5fa4217842e3872651cca3009a11fa6e0c1431999119e24184668df3106c81d85f10df1357627985a1098219b4285459180ae06846ae859085eb0bd46e44d7b802200340c84cdf8b6a2cfa643c3630dce1ba463486a518aa06740e8431386be0c4a63cc3891f4d1e261af87888f0b13ac3c24afd872e37024bdc55112f524361ac890c80871564021434f8cca2bf216ec36705b90c2e1c4830a868b1bbc1a74307868a0c1a189c31d0625169e70d85a6980f0e5c80a44658baa1192602c5531d612ff61b78fb88c33154c30c4b7787163fc24dfc09f137d2d2669d865c8fc3110c25b8cfa8fbf301c28347718ee21f7c21b87e093670814103839306b9258e05d8b3e90770e5c1ae428b866a0a2a417c4f51c1914261be85088f531ea440248258aa2321a40bc4c70a251fb61018e27049330441248c348f171e2c3d747e5870e41c479047dd8c72374a3e3c363070e13f41d181071f250b0e10182050585)) (q (ReplayFast.packedGroup 6 0x19fe65d828a8a5713d4295413b8cce2bda002c005027519ee002867a801700140054677800a19da33cc0050cf1178e002867e8517145c01687a3116e178c1458ee30cc62b9445b8f2b14890a2e145851d15ca1edc45b83651f921a9437487bf07390a2e14588b70bc71edc1b289e30f7e3d5c2f1428b94ea410c4b98cf70dd61a841cd84f506fa367c66581dd0956034409487bf035a05ac145814519191efe1928aba8f471e8c01647b7870e0e144d247a395ee1b7e36f83650cce0e8c3cec6e918da1c4e7338ae4805b1c4c0168ad68f330fd430645e394ea178c55d402da01200b22f1c38b1e6100b63cc88b712e6145c57280bb19e233bc2c086630bc641942e380d916821a2c322802d16851e664b98ae5116e3f4c57b473f93c23f4c4e847138a2e2b5c344870b916e2bdc21c8ae48df313c470342dd98da0b7468243478826409a15cc34705711b8e7a281908dbf0e1453a46c9926e3cac4b0469b859a280a34cc5cb17c518ee7b686428c6b0c947ad463186ca18c22c9c7c70f39145e28b8af48b1b04a469445618aea13245d8451f948a0a7457245178a2e22da28dc66515ed145e21b8ae48a0739bc11c80751a9107c61bd8ddb09ea3dc42d381f089a716ec7014493a0ea33e2247c05d01c6030e3528c6d018511de3388cb8818700141b884f12042074c733811b006a030a230c31b1f5d115e111822519450ad636b86c9070608bc15a43bf88ca4252002c00509221efa1dec6a30eba2e9a002c0050f91044e04e8112800b00141b880050f46139427e83bd077e115c36f87670dda00143d184e509fa0ef41df84d30d5a074c20f8818838f13140e3445788ae1e8c332883c88af40243d18669100d108e1b1817709fe1a5220bc3870add0eee2248f148773199c68a41fb870a05e2002c48f000a20da0fbc67504d905661be80cf03c1051e0de81f6800b00143db4137874e0d44751408789ee06240de8161092500163858005026e05643cc84f7095612c44038831010e110c3e48d6b0e52051c75786e282b304dc27b84e309560efc1de8d630f3212c441881470f9213f436786b119f21ff209bc1590f31021e33484e3077e0ef427e83870dc21be437381a30b2500160028819104e33147848e93016a201c2718669084616ec3ec40058e16206427183bf077a11440fd87e3000a021c40387f517c218a43e484fd0dbe10d43b3883d1c9e1ee43ec408788a205342298565082e201a002c70b08a21f8c40c819709c612ac1df83bd0c46172c16c87d1000a1f9c3704009809611da002c70b095a114427183b9001200141df871308c210d4043813683f7138c33481fb025205343fa83b9077e18a47238d0f08c107ee3858819086a19a41b284e3077e0ef422b85030eb9021e28f83b90a36145c34c869b010e1cfc31d858d17760eec30b81fb19662f420fdc56107aa07ec31a43bb87720eec5ec8bd507e22fa2281c5030dc1115e22880050a36145c1dd8cf50c9a391c311845708a62d742b28b5503f2336c39f858d07e22d823f3c4fd0f911f8e41884ad104d1f5e31487d5863a1bd23e8cea50306053473582af038602a404647bd829a0abc7358465030a02240e141598966209a0a3c443028e05643d68eaf037a00941f48e128f5b110c27b81f118e236040de47839e220772385c7a30f0613f427187ad077e0ef43858665107a402440347838f7a1f2424887828f9f0e4c3378cb48f7b1ef43d147cb8cba19842ee86748f83421467a47358896061c0a287348f5b13f427187ac88470ee41de842320f11efe3d187830f7b10dc40c47bb81da039c01247ad8cd21eb23d7c39104091eb61df83bd0e150c1e18383148f53138c33485068f4b0ddc1c8850e8f47123c41b4797845e0c5a3c9c6710a251df663686a520421df4378452b86fa332c06481dd01a214aa3c8c6291a211e3e2da866709da34523bac13f0585123e3ba8491091d1c9e1f187268e2f13d41be8ccb0aee0772371c1bd09270f44754448f8f06123c249871688bb1b8c22e47178f6e13d436e883d08722062249c4c7098212ac41387170f31123e24787c90f22124c3c18e3f10323f243c786ad0ed23b8c3d7478f8cc610e47958fc90d4a1ba467b866d0fc632fc3ea422987c6128c56f8feb0892112c300908f04520f4c101470789aa33ea249c4930f061dd455b880688471d9438384228e2f13c41dc83bf025e1fac77e4493900e124c3c78e60892733c431c8671091e18cc28984ab0976131c249816b1ad61f043df879313fa1c5a249c3bf07761e5c3c98809103a124c38d86a520491e5e1df83bb0e261c5c38c86ad09264094406479389e20ee41df845d025e1e623bac48f0f911be61df83bd09a61ae40f4448f8df2198c24783bf077a19b43cb84f106e21dd41c387930dc21b3c35186e70d62408475d819b03d11e4e1c384ff0f46209c3c983711a0e0e8457d86230dd21a94810812910ba20ac2da880c8f4732543c9c3250ff91dd633888068edf13b42da8d148ea314cc23e85611d51123e3a8848f0ede144c33988068edf123c3ba87a30ea2144c338850d0c661ffc27a879306e21dba3d1c7510a2613fc28684d509ae19c43c58800891f1d4424785128f270efc1de84e90dc21d743d24779813e070a247c48f0f521d4428684f509ba135c26a866306ca19b43d1864d0ece) (ReplayFast.packedGroup 6 0xf6e07c842487870d446dd42819a162ef2122c31d1c1d015667e842c809b0df40268055088613dc78084b9029e0784064880319f5085e19a8f9c83f31024202855707a9062613d883a80ab01345f0805506fa07e410b85dd048a055c0a6860482af0a040ab84fd0312141a122c4ab0fe507e602a87fa83131cbc636883882af1f5c431404d809a3c8c030c4691919013602a8835009a0a040ab806109ce2182030c8b51126133c423404d809a14040ab83e11abe015441a8281090a19d44358b8b0d3a2f6c03083db0dfe336c0c4863f03f214cc29c8c5083f30b641438541043e2e7c0fc897b00622f5c1fe8b16831314043e584a90702135426c8ebf01be125a0abcd6b009b013424d8055106a05ac0ab82810a0211c43e54157809a126c28083990f9501360c4811d00aa20d41f183e10bba0134218806f199901361438399197e051c7f2815700820134027833b08d2304c6008c41188a2cbc12283c28313015441a816b0a02062414083e3040e19d41f0849b0f963b94238c38108e10f862808055106a19d45f342078bba34b20c4c37d03b9051e0c4820680ab0df40a384f71e02015425c8e89029e35541e781e10192200c6b28e131a7e0fa44164055828e110c27b84db1e020df428084851e4634c40ee815f00aa10441f6869d0cea17b42ee833b08d22f245e0857107c21c043a585cf0b462f1c2e08533096e128234ecfd908d320fc34e8aa6828f0df423484ab10ce051c5f082170bba1fce1f187f28c0b2fdc00188aa828f219c23484ab06fa18140a38217105617741f18cfb13be10c2302c8670bba2fdc00188610cb2371c1ab831b0c7e08041f58fff0c09217e31889dc8c0f20144ee446986fa051c303831b10be21f410b84e3134a11a4406856301c2297418e8a52934b138c53389a50a0e10dc27e89c4934b1cb46348d1b139911a60018bf7029a354c1ab846890fb051c280883d1dee10ec4d2485f8c0e051c1be84e310ce085c42f883f09cf1774280800317ee2f9c2cd83811abe139c226485f89c6217c0018bf70b360e0421b844d1d7e038452f4607828e21f430384e30a0e10dc27e89d68c0f3dd439b459b8bba354c6e3863f04020fac2cd860690fb21f42e5850110ba26cc5f8867517960ce425f859f014640e24d9c87d10ba25f62e5893786762f2a43ec14706fa21f40a6897d126e10ec2808ef7134b10dc536863113a925f643e814d06fa20f449bc0030bba2fdc455cd531b8e0d5c31f83eb043e2f14181487d90c2219e21d8ac290c3000c2ee8bf71aa62f346e383590c7e0cfc100873e907f1a7447b832b1501051e0a38be1086e1cd65498907099e2b820a3c83f17c20e64280873510c232fc3e58bf70c7e19d406e8539028e087c4338385207e3712433ca5d064a23b2430c735107e0e64280843b0f962fdc31f8675158203741c18539028e087c81f8eb2907f2f8441f885f91fe2a242678ad090bb2a243148ad0907f0e645fb883c828f03240688203028d20f621d8437158d1f5e43388610fae217a416c37d029a0abc41648399126391c45a4837916a18a44494835916a12cc423462181921882267c131099d188606881bc8167135c059444988921882418c4ab0fbd20561af881490070614401482d83c21d36064874c90570df426a844b18be07740688164904f236438289b6904320a452e434786fa34c47808203068d20761ac901f0a7d206626f84e1139d203621b89d6901318a44e748078af221c2402c629136d085e13d83970bbe2bf431f86411f12080410b83ea900705fc01248018cca22ea3ffc66513d11ff61f484048ff7369445747f782fe04fc0e247f5897e00940468e848fe735140c28ade8fdb0a8c15385531bc51eb61908e22868f3c043d64189840606240de853f068d1f262ba8af48f2b1f1c488476f86c61e523a6c0d1004906b609881ac8e3b19b4385c5dd20ad1bae2eb82008dbf09ec3e446c984f60e5c2ef835d193e3f742c3c61d0b0d095614e8a42805b1c2c01682550a2e19cc3a683330e561fb212ac51704aa32ec56b8e8d02762bdc375876e84ab145c01686c915ae1b7c28e84c70cda354c7ac86390bba22dc2858eef01be21b46958a7515762b9481280bb0d46095463c807b0e3a284236fc6df0d91130e2618d568dbf145c15d89728d931fcc36488b715ae1b7c539897103f62b8a3b7c76f15c91b2636487f382762b5a364c8b715ae1b2428b802d1cfe33143f6c5cb0fb22ee2364c5c70d920a2c5da47eb86fa425a3f3cc810e1f351c38741278192135416182c1024d1f8e3378e148fb32a643148aee8fa313f44f147c98bd6301c294479d872e2fda389ccab19e911d635284748cff344c75345cd8c7a172c5dc430799ea291215cc14d03890a2e2da85b7147107c60a580d113e107960f881e50c721ad463486590d961b9c2e682b883e30e1c192816d03ca1ad43598c690d961b6c3738306805b24441458f49005a19fc28b81f105151b265718f2b148507c61b28e8d03e22bdc3ce86eb074507c674688b715ee1c4c0f886c91e363f4c51c471386ca1c4c3b4868706861f1e1958a98832306442d3811d0e711cfe1098c608cff0a2c01685170cfe1cfa3dfc12700491cfe7a48e8d116e1efc4b9873f070e05e457247bf872e09ec1be835d0bd61e8e6bf861d0b0e327a375c38713c5))))) (q (q (q (ReplayFast.packedGroup 6 0x10d427087f3122e0f8c2ee8139200a314406f88d90ac612ac3a985330b3229ac20147f38a7e1f5e21a89168f1b13941b187de8abf0c942af4783886e22a22a2cac911fe138c3c687d707c617741038139200a314406f80b109b21d442a286630f06354a3a8c3e30fc212dc03780130ea212822a2cfe3139a22142a28ebe8faf1e3429fc53f1dc51f0609688108f1b10d456e47838a6616647f747598b6a41e2230c461130d1d5e300899888c30d94397873718da1a1c83c864d104e11841d0474b863623ea300c3850c011cee1c289e90b6a3712372ccf5145101561bc86d90dca0152380ccf9154d1b96109833e8da30c0c2d78f168d3b16ec5f646139e1a381c50f46018b7637122ffc8bf0ee223aa2eac38520a5157e1b190668ab706f40f9454986ca1f0220ac62906420b3409886d0816707d41ac80b318e10a0e20a82828a8b0e3452a453f8a920182273cb57175a2ecc2a28bb0886712dc6b2405598da10ca00cc05505f1003e00787b90031129e3098c2288f7211444e888510d111d602283d488e3058c5b2401980321fea219ce1908e908a610a8fe50452099a159c8030565109629f82a28843156c18143ed8cca245a1e9c3930b8900660078019206e219a1d4c3ed1b1d0d1e3328a7a85e3199457942d78cca285a132c27b06ea109212bc06f199d00660078019071e09ec1ba8d2f1afe17ac36f863f0a52366c6c1825701fa0d7416b8dd700221e0c692418b888603546ac409b85e20a8a02ad0911a01006602a800f013639bc433801900ce0ea42ea9091054e180c68083d28033003c4338055013639bc1f183750a021e34227826510da006469a806f0fc22fcc1e982f90c0234b41a381651ac5026e1f18055013612fc485818b00d2404c3ac418b87c6062a1e9c43714150ea61ba8f0707c217fc80343479e0e0f82152c3e308123f542bc873a84cb0e44783833d0759097e698874c80ab003c1ba80551ce908a601f800d042a1c8415390990ae1062e21887570315061e1f18d8e828f1014204804b0b3a0f5204dc431085a194c3a9408f980a1b9202ac055096e003c3dc8229001e0ea41ba8147011e026c12f83d31a6a345c1514147801e01541148147089e2fcc22783e307520dd40f9818707a6126c10a804b080e165c2ce8265054a0d746f082d684cb0cc41ad827f0052172c224414786620cdc41583a907c609940f981470c42026c227426593be157c2548d630ca634b2114c00f066e015419883750eb2242c04d83f7045210b42098efa845320ac2188d8f03ba34dc0c5c6530951015602a8443001e08a41d48337068e1a74485808f031633ea06ac47b08f9015600780d504520ea4007859f068e0f8c20484030136015206ac0d5088608a400783a9066e0dd41a3869d1216097c1f1843304c90f4e0f9818704050d1e1ba8da903e6061c1e98da9089e02a4210804b1fa90356007833704520ea41a380d513be0f8c2738653094d0356007833106ea242c047809b01aa112c29f847081ab242c04d87590a0213e46c080d4868f0dd46d481f3030e0d1c1e9c09b04be20740de80a905450d1e6d48375089e02a42108fd5042a0f4a114c00f066e0dd4114844309ee34c41a381df0e9a1a7437fc08f121508a60078331066e20ac433859f06620cdc1f18cfb0812026c1148d370d3a363c6b1414783e6061c0a3469d93be33ea30fc721196e25d2212cca7084a0a920c9c19315fe2c2c0d48b0c88670f4c693855d08650f4e02583d30ae118162918db28b531ac463486a518da1cb44ca459b97ca2f8c22c8bce893b0e3c13d8375194e12742d485c28ae3379415340218042268a219c4330b85157e00c886d02c91276154855f054511c630f835c8043266c26788ca801f003c01083eb8cd222a2010c00f0ae200843318d530cbe18fc320835904020fac10f8c60856712fc67d4021801e198c2b88e8b0cd2299c5448ee31aa6177432f859b0c820ce4010849d0566281c18f8aa685672f245d182b3169a2fcc2388b3a893b003c33185710b360ce42ee8d531dc63a2c3348a67139a038430284f707c2110c2348b4d13be127425b84a28c0b172c42e83e108d22f2a2e9ce5920890bae166812d05d5168e33485a28b9f179c6e345718ae2003c2d1c66515b915c6334800e8a93000c685454188060114204400f977a003c001828089cf0f8c56f418b9ab6062c00f80d50eb10bf61bc85dd00062fdc6e3859b0cb20d5c31f83eb043e18b418185d305f90f2621b890682af140477b4103886e29ba026c43b086e259200ec43712cd003e026828102ae12dc1e48103096e110c1f185490d3a0cec2348229115e003c1e88fd508062efc77d860300390f261408157096e040c0ab84b708860f8c2508cfb0502114466385491b0e1a7419d8469174608a421b8bc11a3200ac1e886ff07922efa24bd0a3115111c656480bb12b910960248d2487c312fc3f9415785020f8421281570956040a212c04d07c20a042ee85cb09c60f8c21880df020612ac25f833b08d22f2c21b8967084a158c42e4425939e3ed44d741038bba401420984d907c631442188d5915be18fc320853300de08042cc8d9102050f8614085010bba013427c872907323cf407c863f0c820fac24e859903e6126c0de83d3080501562b283d50b8236441538bf300a908a61f18229037a) (q (ReplayFast.packedGroup 6 0x68c29f481b8a0222dc40d8de709ee265240dc7b90cd62adc4f089211362206c39e466b89fa19aa48ec941034624724d3ccbf10d5269672088b6934726b40d18a4c9343138427d84b10a0e1cbc63689a1034610d453249a19f96272a4cfc4e1133727340d18a66932f40246d249958f9213242e587d917c525d627084fb0962141c3978c6d0d4a254c4268771201222424a9c6af10ad251e27084fb0962141c39786a515121abc4ae4943924a381c4da493f924e381c4db492d9ea640246d5492392b2381c542491f89f612c42838eff0e6d157e52b855f128523e643d8f0d10a106be0b881ae91d712c456c48d78722033c4f88c75203e232e67081f28dc7248c371473d8e7a399a45fc43515a91dee21a8daa8cd719ac67c8c69086a0ef44b8466b886a2ae212ac25512e115ce079892d03dd0c1e0788572858f1cbc636830683470e346d640ef8dce414a058c2c7120e03bc16380b10cd61dec0d182c706ca275c55784fd070e18d20d1c0ef058e2b220cdc36309ca13f41c381a30a0e1f7c0cd82968cd7198c745866b159121f6636834e835f01f419381ae81df03bc45f82c715d610ec43e48bf869a02c243ec2c7115d219e53e86af12a520d648f8e07135d209e4b38e07152506b619081ac889b113442047c187061e3a3bdccbb01610b1e0588cbb058d1c0605081188ae7022c08b42c7858e15cc0f080ef81de02c22b9c2c7119610dc42342c7858e198c65c80b0893b16ec4cb42c7886e127421b82c7016210d445d84fd001e138457e889f0c722214249883511263c8c433449d90d60b1e0588501058e12743318e8b02b51276058849d0f82211224ec2c7119610d45608add09fa33e46348826835313f43968c690e01068e1b181a910fa3aec35181a3198106a662b836310fa06a475d444d8706414a15fc33f089a2f3210ac72f0d4a15ca0afc77b065a3532077c5eb117d026e1bb827b019e026c0c48509057e12744f8811f042a03bc0af48cb8f8202c245fc0f7027122264c3820b133122061bb88f91a62119204dc0cf013521be07b886e90d31cb46348cf9158121567038f0d144d211621a89e88f8303dc2f08138877b0dc41de47ad82da0e2c3e043cf853a0b2621a8a4a858f02c41c780f71afe17ac16482c706aa347c6c68116830f1f3c4f485b5138626dc1b587ad1cce27743b28c7d11f21b1c72a8998816302c40c383cf20120d1a1e7c18701620f3c408d0090c810f3e0588187079e10dc80488008fe7344c67c46418cca2baa29cc36f0b763c3406086a30d52269c34f86c71be1133e0b58810879f061c05888eb079e12ce55b87fe88f3199452543cf8162061c47586630726197431c83ed079e0dcc27e86630cca2b0467c816d0d660ebc36d831b06620c5c1178a16879f13f43328ac109262a72186c3731af90afe1bb80cf0a1227944f84187830e0afc47588af08762baa180cf1b12cd061e15f8a6f09c602c455b82bf030e275a12bc2751fed061e15f890701620afc4758aeb071a13f455b8301095612cc1c98ae107c6110c3f084a102d618e431f864103d2356c55786b1092631b4549834f147a061c0758257002a260c1e7862d08fd061e1f18443094218fc09c81870a720f3c31684788603221455782bf8162138421a843706020a1c3f988eb108a22b444485c711020f8c14e836f04ea1d743b3885518d21c241bb84cf10d20e446d487a511663dc40f984b31a5a2b0415f8bdf07122ea424d869f061a2eea3f9c43511d629ec18088eb016233d43b387090eba31a455b843509c227a4267c4fd071a07ac0f4850701be1fca180c437117e10d418088eb14f50c0647580b1156e10d44658a4b156e10d42708de7019e31f44f884d5022a046406f80eb01e201041808015127e39cc46b89db099e26d249fc4ab19f5232e21a89e9086a0e3448b84fd086a24fc259897911962bca49fc43509c2221456048eba01202c2465c7e1178605ac80748bf801e220a440ccf5110122ae67a8a1c914b34dc0ec4269817a09a2433c883053a215a40eccf5132d17fe52886af128d14fe27084fd03c617fc67c853f0ee224fa3f9c16b095640ca2e0c5c11eb91cf61b8836b1235151642a8f0d110114fe4d4888514b5078621a8437108902c62a286690a8a02c429f87f303c2275c5578ce31de914fe248853f0ff5066e0cd873c840f110c2ee83e3200a04e41038c5110391fee43387fa856b0c8c15a44238716108a1dfc011077d1dd60a58774904b091c412487d89ca321a1a4c32b069121b633380ae8eb3199c3ac425f86fa097a175c36905d50ae619982b890c30de4722483f895a34f2108c39b04210f0625783c082b7168c0ad483b801e00b204dcd9b04f60e3c1ba809a868b0d841a2483986c2388234ac3870d2920b61b8899e9057199c45242198706086240ec4130ea11fce1c28387134119ae3358aea88070c9455741e1920e02c62a28669103a1fcc20184370a8a1d242ee9005027202c41f18c51040e13643a880df09c2078427e8ebf03d612cc6348ab5104f1b9c41441e18bba401409c80b107c6314410384d90ea226ac43589c313ba180474e8325192a2664493837d019e078466684a90c8218fc29982011f2920762a284350fe6207420189e906ca13f431a8ac0903b0e141c389a88fe714fc21a84370ea7124445d44038a8a) (ReplayFast.packedGroup 6 0x2dfa0d1c17102de26e20cdc9c71542248c27e87f2830f13f43d6409b8e2a079a02ac4fb1ad1006604d801900aa13840588491005a12c427d85070e6e1a1c3978c6d19ea061a04dc01900aa13840588491005a12c427d85070e6e1a1c65f8cf71041015602a801909c202c40cd84fb0962141c396872f18d231b4245909f09c212c427d85070e5a31a4245839b0a02026c33a8cb90e7626aa04dc37d096213ec283872d18d2122c04d86c91355066e00c839b016214040d182150cea32e40cd8a44842b02c400c81a3148a278c0cd85bb070e0e5c7598bf70f29068e0168e410f6e278c1b284fd0c6a2aea0cdc60114e9061e4148a2c81d30df406780e880ab061c00c84e1016201540cd897309f612c4283872f0e6e31b434382151976068a10ac5d51279066e02a83990a3e34cc39786a509c20f3c5fb885480ab13840cd897309f612c4283872d0e5e31a4636848b00a9066e0cd8229042a34ca114c19b053a264a0d1ccf51261061e0588019030e13840d184fb0962141c39787370d0e08a42708c6d20f216bc6298623105210d41cd85010cea32e452d8365070a3c641d0874b142d08a627084fb0962141c39787370d0e1cb4634848b0d4a10d44a18cbf0bfe0e143828a9c834702c400c802d030e390411481a30abd08a627086e918da1d645e1897083471c4457b4187830e138427d84b10a0e1cbc63690790b5e1cb4634848b0736068c7028bf700060d6439f82be8347138427d84b10a0e1cb4634848b0e5e1a940d18cbf127d068e27084fb0962141c39b8687034625241c2870512a1068e27084fb0962141c39786a51c0e247c5294187805a39040c380031779061e27087c714ea0e14759841f0ade25ca04dc4fb0962141c3968c6909161cdc34383851e321182010c3890629006621b80190162026c11b802081cf31a47908aa68043026c00c80b1004212c427084fb0a0e1cbc63684e1058900864e38a3109fa33d421a80208137061c00c809b034612c4058850101ce402479185c709922f7c55b88ac81cf068c25884fb0162039c80484e10a0e1cbc35284350a89039e1b983931bd61ca46b5901f01ce35ec5ac8f4703530af423d41a381622adc45b409b8032026c80484e1096213ec283872f18da33d4164409b830e006427080b101363c8c4f1857509fa06a204dd0090135061e00c80b1030e068c1148237846e138427d84b10a0e1cbc636849108d908de24888b6845308dc1148019030e068c2808ef704a90b163728cf5110a263212ac4e11342268a11bc4e1045213ec25885070e5e31b400c8187034611b42ee84fb0962141c39687191336273407b8d7f02de10c431c83d7092908a600c8187034606b60588ad680431d9c3848020834702c428081a320121e942e3857509922f7c24888ac8347265c1bb84e1016214043e785c7035a13ec25885070e5e31b40d18d1f0bd603dc1628e65067a220412d84c90bde21a440e41a38f9e10d427084fb0962141c3978c6d103a068c45541ad81621f443e7877b09c206a61638506830f0064058818709c206a427d84b10a0e1cbc3528c6d0c26162a0d4c959053a28c20c3c01909c202c4804809b096213ec283872f18da1a940c3843512f1061e703880b0dd9026e21a825480ab33d448c402189c224b428340198042006402a88a906f202c4067809b01d335ac3948d7b01a6076204dc0b1019e0f7411b809b117e138427d85070352273204dc4e1013603a40d640558042006427080b100aa00b444a88510962221469988630e5e0e646368bf70ee2229a02ac187073202c402a827b01e61b8c6b64055830e3f940588f530452138428086751dca03748168f590b0200a42e180f50c2e18746b6816b15ae13ec283872f0e621a8402a821311f601fc18d8c7a80ab0de419f805505fe3b5c25342299c0a061a02ac0551251061e0588e41030d03a61cb8f4504f60de46048e2901d2035c7648b58835b1cf444289cc830f138404d84fb0962247428380550e5d026e2708aa1138e3d4c44240198162140400c808f9e46158200cc0b10136061c65f80b1013640240c384e1116e12c427d85070e5e31b439686d7069a05c400c853b1dca143c31c8327035a0c5a00ccfe507260de400c8331042608a46938c050b86023c23dd02d1e790066287839308f6407c00c450f90ea1dc4425447b86f215e443887410b410d364278771113906b6117888a830f138445b84b10f7211ea04dcab71c82026c27084b109f6141c3978c6d0f7214fc493877113d1026e55b80b1201219ac4f1402189c202c4010809b06fa061c27d84b10a0e1cc4350834d112a22340b88885035a218c45183990a1d0d361a68e41133d1cf652a81a31371061e04d88b7030e0d36067837d1ad631f46bd88a4830f2a842708501138e221463e876c8137251c56b40218042061c39e809b197e12c4270834d08f710d423d409b8f72026a39ec1870e7a138427d84b10a0e1cbc63686a50fc6213239ecdeb0f721384258873d110a10d4560418781622692010c0b11122206c4cb84e1096213ec28387310d420dd41c98c7511ae033c6f3831b03b213dc09488eb030e0082448c0b1103624844ba484d92a622443b8884c924302c440d87b90a7e2adc39ec4e1096213ec283872f18da1a9439e89428a7f138425884fb0a0e1cbc636872d18d2))) (q (q (ReplayFast.packedGroup 6 0x153e3348a668a6f138c29b441f8a9e2adc20f454f8a9e15cc449454f8ae6153a20fc573083e2a222b9c3991dce15c41cc8c63083e381441e88a88ae312440478847011e38142a24561811e23fa28fc4ad12dd0f263728a9e877f015447f42c38792211a0c0c37f057903d607a8ee71b460d440be818108ca0efc05982c2883f124428f42b589ca0ad420f8d148abf023c476451f8a3e224c28f854f886e2a4a17bc2f70e49151621d8437120914fe4418601115d14ee10b88768a3f0e6c280851f073614047028fc28a3f38140ad45178962171c5fd42bd873203747728729057a35aa287c6631f7d0a2616683670dd20a2436982e889630ddc16d42898dce1ba434f8c6d0511129e04881b90f7d0a3e824828e89270b341178f2102ee286a247c38719ee1b9c3748c6903d6123c0f4447b870e11b6278874480e301c42184461802200340ca42bd857a3b4a0d0cb5f16a6068457f444d832e113222fc35904fe171222ecd7b1a9511367be87c8888b022425f87fc8843027c0e04419859a24e2201c1c1013a27b21eec09f098a072a1d7c4af13a50e561d7809107290f3e04f8e2a8783050c0e142dd86ca0c7416e844481e709ec07943bb822209f41dbc0f100490ec607b8776875f3b9c6d1835902fa060416080d71c75044e07b8112872b368c07a817d0302035c08842b589de1dba0f7c2b506461b9c3af40f383de0e54079817d030215cc06b8112869b18f461f4345816a39aa0a0c14102a2009218bc533077509f613e8e3a859f12fc81941ff946603044ad41fd83fa07fc34f42c987c634b43c042c58cda1b7471781bd8bba083a07ec5bb01fa33d208ec4f51dce368c07a835118e2077406580c5023a06f466a862a81fb3c9c3b240e381fa402407142938ce63942142c2750a71083e30683f51a59038e48a80fd1d1a038a0a2cc790dce0e140a240e381c623fa0efc62908bd038e48a80fd0e3a038a0a2c3230739038e46e80e301cb0c8c47b40e391da2374361833f1f0e23da05fc37b1e26051423281de80570a142dd827506ca0e143588c690d6e1b14636867d0dce0d141498cc91c9e0b3c01580e501c602fc2a785e306461af4107423789da08da142c385063a0b343d5802a842302846b741a9842223fa07ec915120e03f448b879b0b8e16d45da40fd81fa23fc3338916823715c41ad842081fb23fc07e8913120606a43b486870e223bdc47440fd81fa241a002c11b000908de1c28d9881fb23fc11b891709da0d9473387670ed21a143438711050a23b46f588cf0706419c8298323119a232446383790426387c07e8fcf11790a163b4868710d908de11b890684830df40c44237922e06bc1b28e670ed21a1c3888237050a0b1412087c111c90b163e088de850b3cac226424186ca399c3b386850b6a13b42958d15070621047e488c0846f1f0446741af870e1e3a0d4c91311fa061e2768758811f023c02a801901d319a4564408f8032204402ac1870a0202c4047801912ce00640c380e90a0202c428b82370352138c02a872f18da1bc431186ed0b5e1a9481081291dbe02d40d7884918b106be25884e300aa1cc435088af035e282a0d4c8970876381455640e9830e006405882c904822b94162839901d235ac3948deb203e386c6bd8b4b03520a12164c0190162090457283170592100c56442c9896213ec164431780322aba120cab7046f138c058801915ca12c4557888513ad061e00c8187046e02c4016846915922a4c25884fb155e0d7c1c184e30fbd08de0588187046e00b400c83170f4a090218bc0b1030e00b400c84b113ae2abc271888485932b241c1878d12cd061e2488186857f05c40b789ba830f061c058818f00322b9427d84b113ae05bc15f8ac9059213dc3e78de71ac6171c0948b85101626045574187803202c427181870962015439786a5106a22144334187955225844e88187151909061208a92862b1c243d442c980321cd2148c5b7069e351c14842c589c60b12163c2c7129604c44af42c7825a04bc54542c580aa1cb46348ac90916275a11bc4e30162006411b8ae4857f1e2454942558baa28f2120c3c115c108de02a872f0d4a209a114c0470c2100ae1b083850739006600c86690055085620e841908b900ae10a802b0b46006204dc6a301361a9a10ac1e70056006421b8ab71001079e00c802b03ce168c00c87ff003202c428d816f096213f41bb83930cc632e432e8347076218e41c6831b076e32742c682f083cf00ac00c850102b6079c05880190a36198c23c87ff086a32e41a3838d1dd61ac43528f0d12f1079e1ba80b10032146c1c9866309c21ffc0b78435075e0c6c0f386b10d661b6c10a833105ae2b0465c865d14f618e43cb42158d4a25e47038a9c83cf198c775838d034732e41a3402b8032198c771802b201200640cdc43707d500ae00c8663197202c400c819b0346079c25887cf0cc627340b785dd0055079e3e78ad6834702c400c819b0f9e079c3e784fb0cc62a2455381a31399079e33189c7150a13f455081a39f9a124a0cdc0190cc602c40c7819b061a079c25881a30bba32e4015cd530c72063c5c38b8309f6041428084c914ce2a9c4e6830f1e421acc341849507ae10c407580f1048200945bd802b012a08bc37e8b0283cf271c7f38aa0833702c40c784e12012066c0d184690676) (ReplayFast.packedGroup 6 0x1cbc39b817718da1a1c1e485d51459018e0cd82d90a7e000c24282cb0666018c21084ab0c2605345a7442180c60b6416584e30a7e071c1c6819b00060a5c0b58177084205344ab406385b2138c29f800300c612143fc84ad086e2b82031c2d905960ccc29f81c7071a066c75f84cb052e037c42b816b029a31dc15c806302b910fe1c68297099605dc427419b85b214fc0018485083e071c21f876b1de61cdc34389990baa273416c82cb0a7e000c242841f087e1dac27d87ef0cde066a21fc5ef09ca0b6429f800309f612140e382cb032e0e3433f843f095612b4411821905560ccc267443f8cfe0b6429f81c7071a17bc272800305963bcc14b872f0e6e05ac0bb86a50d0e10fc2ea812908422a9a33fc2d90a7e071c1c684e5000612142c5829702ee28b2210c333084117be16c853f000613ec242841f0bde1dac36f86ec8bdf0b6429f80030bde071a2ffc67f147d17be1c684e5090a1b8c2ff85ef0ff20a5c0bb889e8bdf121480485ee8bff12142ff45ef89ca07342f784ca8ddb0b64372c41f133117fe37285ff113d1b9627284850a0205dc14b85ff0ec11b8e1c684850b16132c14b817710f11b7e750886a8dbb257414e8ac881df31a407746d3910610dc51e4575926615d443d415d83960704255815c8d931a9478689d68d8b0dc43528c6d1fe607420cdc4e30336141a35bc36f1a9d1a9e4bc843512cd19ae493829d13ad18b67908a2c8c27147c4b945ff9d4e1a8c21d8c6915ee3c84560458b8b1629122f7c2ab005a164c28f45db853a22ba2c6d00915e5162e2568a408aeb40945174573853a2712026d009009915c6795886a8ac31a54373816b18d207ac06f90328a8b05dc34a453f859639a43ce81568a6f0e2c1e4451591f22282127cc0f1656093c61942cb85b205a43ce82d902d232e468582cb05b205a457383310dbd0b2e16c81690f3a0b2a1e3c66911fd0b2e04783ed09c615c41e382cb0e5e31b43968c690a2a3c844798cf511bd14564698cf511910f1e04780b1120210d430942cb89f602c416543a98cca25e21b6c665158108f659690831869029611e8ed080d701ac05242cf86da13940e841e183c21514421416982d2023c167900907d90b2e1658506859f05a4804808f000612142c0841f09c623641c688f702ee0a5c165cdab086a241a0f3c9db069e26420cdc72f18da27a41a7899882d31584334841f0b02000c0478561070a05a479188c5056a241a0b4c8d9090a15d429b402b80563c82001c16900060f1c167808f122105a620f8003059e066c184839b03ce05a4331906483cf079c488419b8b02107c00182cf13c60e341b982cb07520ccc2b98435148609d414e8971029a39ac05a819a87530e6c0f38435121d0b2e20f858100060b3c4f183a90ae60ccc1b98ae31472138c11082cb016a39ac4b043a9859e146c0b442cb86da09d41c68c810eba1d943b3869f0d8e1a141658bfd161e07420cdccf506de16ec0cd42cf80060c240584295855e053473580c501961194401808903810a0625f8217013e0f1408b82558aee0722110c2750e1e0d3a10cc66906c613f41c285d501de1ba44168c690d4a086462a419b8eba1d9434f86c70596324c14a4003800600b42c0819b04420954334838505020ad44b942818bb608dc522425580322442110c00315ad066e0018ae482d301544804003833619a428a819b0b020a0411082cf000602c412a836509c217746a784ab0bde0e3427e816903d60bf606f8138859f02c42c680b1055e0ea412ac4370a7d088628a819b0b020a04167858b05fa02c42c58581071a13f412a8c6903d6315406f816b02aa12e4221822084ab1b9c12a458b89fa0d942c0838d12ce17fc57042cf816205341c684fd055e0d942718daf115e1ef473584ab08ca1f7c0448185063607020cdc515050216040cd82ce8443359c2ee863f1b26098c316847c8337162c00180e90336198c1c684fd01620abc4ae8a371e1a1a8c63481eb01be17745fb8d5318163a74217835706a214cc2098bc50282009411083028b1703a4058858b03350b3e16782810cd62b2417e895d053a28da002c37109fa3afc14b8507195a0012335ceed01610b3e2c08515071a13f4058866b15a225742d481eb03d2037c0b582ce8cd702c456484370b1622a22c6c5db1075145620f8635083e1604140858d0cd61454001c0030d4317746a985cf0c1618fc100466b81620abc33583a998ee39ac23280f1075119ae007875713ad16a61b885a882d30d9427e86b118d21a9463686e70e5a1754629893d02d2290231ac669139918762ea89988c27015448746119e4a3152140c5a3050117fe41683a28bdf110c1f1809f080a0f44159841301d610b228ac999124e14544eb458d883e27322c5c4bf0f7909a613489d68b03071c52944cf969e027c09484cf0391157e1b284e3095a353a1e3c33300060ed20e3c55f078e071a2b9c6630fdd0f1e53784350fde19bc53d4219800a07aa10bc4bf169d071e2a7841f00ba26ac533855f0b02287410b8a710ae625240aa859311160d941c3809f14de306c1de831b18d20f1c0e342178ae6252427e882d042e27d410c8a5c8b03157c2b98949053a29ba2b9c573143a176c081888a8ae715cc7768a708ae714dc25584ad14ea1ef44458f2b14dd017653d843514dd001602e800503a1)) (q (ReplayFast.packedGroup 6 0x89621a896c844713840f3844112e1079e67a875d1ac2079a110c221086a2492110cdef086a276a0e2c1c502ae10d44a741c5886a26d20abc4fd09c203042ca40638002055c3e7815715ca00145498ae100022bac031812913e202d4110829114de334c505419b8be230da0abc053000a138c01184fd02ae259c2838fb50e5a2bbc6348f211569055e0028a928227141c7da872f10fa2bca05cc4fd153a1a041a74023936e27744f18927026a018a000c001146e000401187830225008e0008023000a140405c8ac9022a171c33a869c817302e42558001000a14041558113013e172c42e8bf10b7619d45f58603207102e60118157020202e20abc001000a172c42e8be3097e02e6000811309c6014c05c8224822b027c0a783a7098a0f741a883550672167c1f3840b1a823ae47488cb68227000456440b989f613f44e3400786ce082c05c4001800228f40898007000204540cd802d145a0d7c270838709fa0c74418815683370d7c27e81371459055e1c384fd063a158440a4113800e00040118a3d02a6044c08084e1148218a43ea8a2c822713841b284fd02ae1bbc38485070956044c2c5415782a6205451641158002054a089c09f029e0f740e1831b074903f61c2878e800f0a5c000c0050336000421b88930f4e03ba000c19b0046000427e838719ea055c3ae8c6903d6037c08b81150112195a000c023020a066c07e848500a6065c00289b719ea18043b486870652205408981c50b96261c04e89bd100a2e2458a80010d1e001a089c17f030a25fc4ce8465022507160a784b908860e9c6bb81c503860d4c0628089094d079e3c88cf4833703f4011805313ae0e1c0cd8d550c461e7a0cdc00509c62a4c57086290faa2aba080c14f09723a246bb804b018a200c3bc40fd8046014c080814f033603f44f184fd02ad03f60cd8101004603f427d814f02af0e1c67a81e70ece12ac18a40fd8336014c2b880230202053c6bb80b50336014c0ab80fc83372b9427d836100a600144eb8a93026e2aba0abc02302020e5c1d383551d22055a080c101005a2b9411b83b114e904062718101044609a41d8819b095a180453842698d6e3cac3fc423389fa089638985068447157c570410180a6278c00280530ed6206427d810081fb03f44d541e799ea16ec3ae8eb318d20c6c308419b8ac6037c3bb41018a0e1cbc6368cf518a620244d740ef902a227a05cc31f05d1017e002834f0c9a079c31489b4804702e407784e500be008c0cd85748047008c06f80b901de014c08084fd0d461ab463487690a6e07aa0cdce9f0a2904062b9898c80bf02e401180df01ee040427e86dd00be28643588f66820302e40cd40ef92ba02e607780b90446164c080888281df088c27e802301be0e1c07781ea8447014c08090ab00a602e408080d91fa20a7443241018172008c08084fd01be0e1c0f58c690dce31ba080c29700a602e401180f7044a1b2437440b98046037c07c84fd070e07ac63486e7191e24f2011c7770202008c43d8437145d008e3bb81010792036400288a901722cd421b84991506028c04c8a010446008a080c0530eee00141e484e507be164c13482d50d4a1ba40808989102a262a080c4e50b26014c13482d50d521b1c06c8363000a316c1a5828d020208cc10580a310b10f7e3bb88830eee0f7c1e4838714ee22ba1efc0530eee21aa1e4c01d0eee215a1d2c16b0d290bde21a8a3c852f014c4cc42258baa26aa0cdc053139906567da8a4082a700145134137863a1512080c989135e0a7448d40f9924e014e0028195092203e478487af01b204040a983d10132014c112840a820313140ca40f98732065400282971fba040409b84f70e52407c7498205074a3d6407c804b1a7e120426c82f707bd04061cc82971fba00141bf872902020e6475183991ad605f40cd429789221fea112c1cb04c20f4423f822500a508661358338838f109c1ef419ba05a42248184195838e065420f8cbb15c2066c8048437086a22ca0cdc19b086e226443f88a3063a15220e3cd6b02d60e645f08195005a071c80487fa838f14043e58639190a1a0c398883e833722d421b8a68832b03d40ca819b038e3c1c56841c7892206540cd88b5005a25bc52084fb1d4210ec2c682aa833732ec0ca8491116a29044b784e518ba29c20cac1951f6a107a0cac1951e0e257420f814916b60d0a0cac41f092200b40aac7b3107d052618e895680c712b440f404d82aa0f72015c4610b0a330c06d40058056013400282d9083e19ac16c86e5000b018c271800480c700ac026ceed0595001616c853f000a071c1c682cb032e01341b786dd0baa180437381fd0432259a026c2d90a7e000c49e8a3d077a31a4316400585b214fc0e3838d059600ac0aa8003090a107c1b98333000a12ac271804d02ba071404e808902920652026c02b05b20b2c29f8003038e3c243698063009a215a031c5ff0bb5001627182d905960ccc1b9802b0a7e071c1c68155052e05ac002840306ae0eb2002c2d90a7e000c0e382cb00563c242288197071a0a5c0bb84cb087e1dcc002402b85b214fc00184fb090a107c0e3802b0ed6206428387370d0e018c30e89cc80c70c24165402b85b214fc0018485038e018c271819b0b1612b4155882315c200ac55a419b80c60b6429f81c7071a000c27d8507052e) (ReplayFast.packedGroup 6 0xfb209bc003004220043ff813710760e4c3318cb9068e346c0ae83a91916050a0aec6b10d4a000c40087870c8104de01087ff0cc611e40d180031002198c68d80e1071a1ad43658b071a85008680486631dc6000c1f586350cc632e42a7866909fa11ac35986db1aa618e455380210e16281a010c31f0d3500666a88ddf03b5000e3318019026e000c0ae81df026e06043318393196a37a40ae83ed07520db4357865d059a0c8435186390dae2ddc3ff8deb1ad60d1c0b58020800737e4001418183023d7c09b418185b20cf409b815d06360b6433182d706da0e4c1669065196a11e41d4820b035a085c17884b908ae06020d6c0190a3506062828b9a82bb402409bc50102b619a400c81370cc6006456b8e8b0a9e2a9c1c482d901d205740e285dd1aa6173c31f8285146e0804305415d80322b5c0d686630cbe0d441d3885d0b96141425f8be2826f198c09b8e8b0005039e173870c80333d240c081c702ba039c00c83ed07520d1c0ef84e50eaa12ca0efc6651539071e33280e703022adc53d8663072639c46f480e7153a050e16b87ff06da0c7c0a1418181ce168a0bec4ab0f99050e1c6849281cf402407341378cd22a22073c0e7011e0f1a08ac44103bd039e334811501d2198c821863501ce17746a98157154e1834305863902ee3c842bd82010d66185c30d86830a0a13ec24a83d71a5a10c4262847d01e2050a08ac01909c61214331850109f2045431a86630bba354c09b8aa6822b0e6477280dd03ea40b47ac85d7038d039e00c81c50cc628dc08a86351e1a039c3514115883e0b640c040198cc6422c2d187cf01d2045400c83c6822b19a43e780e909c2198c08a80f50bba354c5538635026f18e40bb84fb15a21104642871b0e3e1b3c35c840d0d9a037c2174115998a3bb408a40c780aa0174483805d00aa1f5c804805d077e0174058805512220174165805511e2031c27e835f026e015402e88f6818f0174248805511b101761d8805c803f007c0be40b99d0217942e2405d852201741c680c7013e1ddc06f81ea80bb017400080b90f72299a05cc581018e0a4404f838701720c7452e429180020a441ca89d70f722112148c001072a26ac0008395139a0e1406382b513ad07ae27e81eb0d621a947bf8118851f060c0e142378ca61292063c0010466000411b809f0eee046406f80cd018e0e54111830704aa1ee4271892712e6257427e83870ac60d9428f8fa302860c6c1ee428d898a0f020bec33502822182076c7291ad603b40be80d709a10a0619c8f8684fb178407b85ab1cd909a6088813f02ae0eda12ac44b056508de35380010467033c1be81d9027e1fac26683ba844b31b40c34223878a0c1c06b422189e21b1210bc369127107b61c3839c83cf143c0ad41c989d217620e2c66912b9062e850844c82d3149c18b41678b02293a0aec2d902d1000e16c800280ab065c02a4157818e09f2047c197011d054e221875081730d8c60d405386d61052003c4b7031500060008053000e10dc4414007947a0006000800700bf10ec21b900915d5001e02985db0002001c0298f09003a215a029c007098a0004784805300bd008e25c81ca800f001c5208001000e02e400281530b9618a401140b9800e292c00382f6804719bc5f84007800e402400040078ff600040028023095602e4003809f0eee046407c83370962055a003c001000e02e401184ab000a12b404f877700c6046454c80f9066e12c483d8a108173000401184ab000a02e404f8777023203e419b8d5102af2a5c83d8a0c822709540e540b98002008c2558053000a027c3bb811901be03e418d83371aa202e483d892f1c1e27fa07cc09f04aa2d3a05cc951136e13f42d481eb07162a0202fc09f0eee046405480db008e012c0e18fd508c1001e000800509c6017c18d8337000e2b045798aeb153a285c1b382cd0c5216ec10585d2800f001c002800100be0cdc2e580b9152e2b8407c8a0c8173171c05c85b70c5230da07cc5b9044902e600284351525017e000800706ee39d2003c001004612ac02f80f9000e25bc05c8337013e0e4c15240b9813e02e41c58ab48173139427e815d039204a40b5880f059d001e07c805f0172000400284df1f6a13f44bc834f0eba31a40898337000d044e04f83cf042e05ac0bf816712ae011c1c581ed022103e602989dd01f2017c05c800100a60a041b3831b066e270c444841880bf02e401186131f6a017c57940b9800a254454e805f8b6e1ed459f40238002402400280010b960e4c0118c8b0b8e12c405c811315d62bcc50b85bb00bd044e2db843514162b8402fc20b0c52300a011c0010046017c19b82808173138c02980050171017e002805302ae138c02f84fd0226138c003405f86de138c4f489271112017c4ee85b7026a1d8c31486d505da0a3a0abc4e3017302e44db4063813e12fc3bb81190152032c40181c30cae11141f483d50b321022003c3670c6e255c497800719421932011c06309c208cc000815700a600143e7802282af018c2708001000a171c0ab81c5044213f41c98c8b0b9612c41118af30b7618a40f38c030882082c50742258416145a111c43500c50886031805313f600142708435103a27843ae87630e2a276c402844108b507160318005086a2a720abc06300a600140e2822109fa055c11284350445)))) (q (q (ReplayFast.packedGroup 6 0x4ec4f484f10cce16dc64089d70ece1a143b286c706c203044aa81d505c220e209dc47b02f504562f68e8d1c5e130c3a484ab02ee0a1408a8ae081e726dc079847b153903ce7468a5309a62a4a077c95101da25e407789491bd6249c1c381491056130c31b40ef8b6e199c1c2827505ba255a056c0ef015a25cc0008af501e604ec7da84c315dd03ce0008af501db19b440b40ad800203bc0568a49000205544f380f301da29e46da8abf1fca0a0450a415580021f9455f40ad892203bc056815502fa199c2618e41032905f63338105098605f44ee8e470ece1a143da8dec82fb199c27f8fb51046123c5384155927a05541ca892682ab199c1c384c312de05245e940ad81de0554056417b89862bcc3148fb50f9a198c729417794f629c4717862902f9055626181550cc6144c2558115058a2bca0aac4c31f6a2bcc3368bbc815b0b144bc4091812202b2077c951153203bc54e8155092226da0aac6670fe2289c08284ff091e390452940ef80020b1454d40ad81ae0462047c017005a3a940478ea28133194c14185328047005c016882f004605dc04c4023802e00b45f080ad004605742cf833902a902b600b802d097e008c33a859f0672072c0a780ee810700042e64023802e00b40118be102ba3a2c0564023804602dc00b802d02ee020c6aa8e931d120f448268ce882ef028c19c40838002008c00b802d0c7a12fc33a85cb0672090c041817715fa127c2044177802e00b45f08675015b17741f04083802e00b425f80b7032e17b45c48b1517c62fa42058d41173a00c42a380830b221a445dd87430ca6163c2b38bee8047008c05181768133005c01684bf0132028c3fb87f501de35547498e89015a33a2077c00101de172c31e8bca8047005c016817b029e008a0bdc0010b9618f46da8bca82ef03bc5d541558002005c01681771aaa18f40aa4177840e172a0aec0010621055661080ef800227da038ccb700e23342036c185037601b40ee84d5095102de05b84f5002e383401640b780020df41d385cc816700041a64017802e39fc083401785c6000454d8001016e3c242e5863d002e0ddc64b80b305b604dc40980bc8167005c05b8485016502f60008a14816f003c00b80ef017a02da0a1c001157d02f6000866303ce196c55f87dd13cd02de0008db5001e015405b863d15d202f46628a48816f00040078db500aa005c05b8cbb00020dac7c08137017a0e7c1448aaa816f03bc00b8485016d02f62dd80bd107233d209bc001149103be00080ee826700044f3401785c6005a095c6671539049e27f8dae815702ac7354017802e040c083c001027a22e2081c0011535005e1718016811f0d447b84017800229e40818017011e410c0008d6b02d60e6c16c8db507320dac3af86e70dae1f2c31c86f3157d040e0008a59002f00041b5808f05b2015413680b10cc63c2431e8103002e192c67f875d148e37ca081c00104da198c5558e79002e28aa058c00103ed023e171800113ce02c402a800107360dac16c8a791b6a023a077c675062102c605882bb01621f3c00740e9946a16ec56340c78b6e16d451740b185c600044f3800114f2000402a826d01623c2433a40b180aa0004070826d0cc62bc4723875d18d21b3455f408f870a3d5c51f405f800229e202ec00115e1015600088b8803b00040bd400f80022b6a002c35103e5000e6e1802c8003007420f8001011e1e7400e8581001e0604001800105960174435800f06ca000c00082cb00ba023c0018005107613ec165889f02ee1a54191853a801f000c000805f024e0b2a000c01d083e000c063801d136e03a4000800f00aa00b2007c387003a000c2718dad11e1000600e80e9000203bc4db40018162000c000808f001e02de05b8240816300742c080e9016218c421b89ae81df000c449859312a103a602f801d1511023e04787fa8163007444940658242059202ac0030162003c000401d8006015400180c7058603a4001805f00ba003c032801d0482140477b80b7872e177c3d1401d80ca000c02e80e9026e02dc00e8003086e164c65f89d6816f03a413d800f005a13ec00188af10ae0ef421a8c691176302406f8f33134d01960748143002e04dc001805d01d2003c0168287016e040c21b8064816f000c457885717861ba4077406589f60dac2718003070a33dc21d86e70dd21bbc68a8f2919e61a94313862512ce1e840e981fd026604ac16f80b70216041c33e82770b7a1d1c36086790cee1b841ec8231090e01920a1c13700060174074800f005a05540a18cc502b90606318880c82bb29c442f88b4828704dc001805d0e9205740a18631124e05e44eb415d81d2003c016886b0fca227a0a1c0031356164c4a441378006017c093c05d092d03a600180c70006000402f80e911fe211c795890681d3000c00088e281670dd46bf85eb0a52161c0c4405f80060154047805f2012078202fc05f0166000c02e8435115d02ce001805d201222ea047c003018d00866f9875c8007000c01083eb086e03a2010c3930042198c73882ca8043402401081de802f02cc09f8775011e005c3a640b38fd608141ab837d03b2049c0ee408f829604fc3ba820301650086010850102b6198c65c8663011e28ec01083a9000620041a3836d026e419423c413786d23a9c13a8df30d45023e0108137011e) (q (ReplayFast.packedGroup 6 0x2ec549432391e211a464a40c1839a030425e8e2e863f0e1c54e878f15250c5e54b885d205e1ab43b48a9d02561dc45494315953a18a4579431180e6050403f41ff83fe085a180c36506de07820eacd6b00de1ca2080c10103ee0d8c0e3410186be0da40ea40638202018a17fc08702650bae65282ea85ef2db42fb8b6e857f022417b40938126375212fc25f057e2aa207cc4c7078a027c07c811685f733d409b42d798da33d415542d3941a18a44fc42a386d60dbc513425182c6172c1738b64842b08542db85b513d5085657585bb13dd082e60e8bfb04a230ba104ca9d025a082a103c12f054506765cb8c2d033a2dca0b3c30114790496696851081cf0c941958296810f039c09283e30fc20f6c043412581ce00fc5f082cf05a60b844be40e781ce04940b340e78556039c33182ff05f1039e17c82fb17c2038c09687c31fa60a742d7819505f62f8407181430df20b34190836b0d7e04b407382090d46059c6d0805f026e0b5c6f9416785f20b4c5f08cbb040e071c1018167052e07dc1b88385064a0e7437486a51f920852103cbe103ca0be410382ff9dc609b2103ccbb0cc6045400782bd040d0806097820085f70b4c08142f98922015216bc3751f550b4e2488106856b13ac151c3631066322208dc379054e046c15142b386f23ca468a86230da10a6609787c2851b13542864289970a2c440cc8b6284fb1594181801f8aba007a137c67502b62f32129c253140d09a61978327154d097e15f816d13a1094e197832513fd06860d082530332069c5c14253961a0674581424f86ca3eda120c2c503460e34120423389ae1442117c0ad10b9088e26b850c843b06543a988bb12f2387c4f48a4b0a62122c3588c6d19ea2baa105ca9d026225b2079c37b1bb603cc39485771ad5081e27887e883e730e42fb8c3483b316dc1b78383064a38ca0d6c53d09ea195c0a587bb18e106161c38f971e69052609b820b0205049601f81148247148c4a2411393d216d44eb40f18b6e24d2077c5b50b6e263a068c49d13a9014e49d85bb12c901060b78171138100fe01f8473156e015201fc39100a607cc3d2901f1e0e0ddc08280d10c420764020901b007e34e2020c05300820346239900900ef0b6c8274041872207cc310844e807f010401f89f080a72adc016801720fa386c029812306ee169c07881d880a70e441bb83ad072207cc1bb839102262adc016801701c632ec2398da90aee01bc068874d04be0ad415980ef05120e241398299095e014c10383310a06406c0d684c900ed048e55b802d002e0e446bd81f28227407c46581d881e30e446d4801503e50346064839101a2156c6b184f7020a00b400b80e3027a13240c582e10d3103be1c8837703e6048c1ae40cd820e0b5a04ec197059d02462cf826e809b003c0a1805f1ea202f200fc04f07a9004e04e8091046603bc1bc8233013e004c0ab81050eee0c1c11183c5009a03dc0a08011003e0b4c08984f903820bfc17d81250a320a842e880bd0d86101c2b680cd0bda052401b8033161103360a0837907f6416c06685a1170214bc17f40cd819a0872048c013079e055c0c2880302fe024204ec3751cea004e0099009013a08cc078822e847b092c2118142845f03bc19a86c3017a017c63981428167068c1178290813b09f4009c23d01e2004c04e833701de1fac067837d04d20762009c0f1047a39040098d89016600742c188d08027027c11e8013049e26fc6de82530179093e2e582e1049e02f2059c0ef02b619d463e80b2802708f41ca815705f2155c2aa8559060e004c1708e310179004e262847f00260a3217cc23d01e21684684875b07ca34b46f380ef11a2007211ec0f1066a0ccc0ad8675017a0c4404f823d1ffa2c7410f82f886230cd472086c285f3342432c42558b6a199c1c38afa81e3027c0ab8119022e0334078825500490bde0da84a685e300041b28e3285db2e8458482f9048e402c2ac8b9885d32af4056400180023e42173c0012069038e00080e283ff00040ff42e1800218f216ec00111a909b6000826c85b7000432542d7800236d2167c0011f3504f6000813c859700047ed42c580023e02161c0011f510af60008f72856b000444d42b38002221a155c00115d10a960008aec852f000453f429180022a8a144c00111610a1600089d885070004484428180022ac213bc0011599092e0008af4848300044e44231800223f210bc001158908560008a8e840f00044474203800223ba100c001152907de0008a8683eb000447a41eb8002230a0f2c001122907860008a3283bf00044c241db800228120eac00112b5071e000894c838b00044b541bb800228220d6c00110e5068e0008a62832b000457c4189864a05b41c380e103c904ae0958a888303102420384c10ac905f6333897882f702a40878efa82ef13d463b8022813704bc27584af088213fc04d82150f09055638b8d6a821b13bc05d810c82933034593824b183904ee27880e102190456000897681e713d478940ef801e02b600080ad050e03044bb837f01de2be4248847b13cd03be000828701de279c6f582bd14f236d4331854915d103be0008af515362ba400083870b763c3429c8e030d4609cc53c8c0918d23ba2060c0ad092203044f1897315320e1c23d8af71d1a29d41428ae48183124407780f3022a) (ReplayFast.packedGroup 6 0x4fe031800e81eb018c0078e8b0cc6018c01181071c82017408a8087058a0c04083809d01cf0c6c14a82ce813b0e8409b82d70dd10176031808700ba039c00782c51dfa1a94374809d06e20e72073c063004607940838013001e04dc15584d3053a198c745805e80c70c34011d00901ce079407a8063004503d608a8103001e0174122814281cf0b842e5809d032e24da043d009092203d40f28107010e039c19d84c903160b8462440f589220154083900902d2071408a80cd05c23b8c331800f0dea076205bc727211e0b22047c3730662319410983f31ae237fa002c25301ea02dc27a808f027e1ce40ee80cb018a0b0400240f584a600fc0f080f500a9094e129803f04ab03945d54253807e0cfa0fec1fd02290946304801b0329093e45d885710d622bc12a88a8849716d4570423195a2199c5794217866a02b2108cd411d06174420341cf8852101a078c0f109ea379c14582bb209d03c615d8af681d31d9c34281cf12b9014e029893d0b7203c2063c0c701d105160a2893c84071f6c4414201803a0b6c2e38c3883ff31ac12541fd825a05220f4c4d30555039e07381e9046107de0fb8491026507de0b6814283eb033c3f64035806a0b840b185cb16c907c613a87e683d3039c148832103ed036606c827b0bd1005e00b802c83c304f40b4400b866a002a0ecc2971f6a0a020dfc59f0179068e5e48b13033e2e1a017cbdd03c2068c13a802e83730b3c5e64027850609dc1428027054900be0f082170b7600bc1a2904a805f078410b81ff005d05de099824b004e0792005c037037e144c0058671006d002e01b80ed0015044e229859a8017002c0bb8037036a06fc18d85130cc635ac49389cd1386044c1c18afa801700dc076809f037200b40bb81d91176002c42981af10a1002e18d88a9070e11b43338423001507660f4831b037e00dc0bb809f037200b40ec85130cc62b240f5cfd315b907a618d81bf006e05dc04f81b9005a07641c3850d09ba144c33184231b6e1a5c0058aea83b313fc4ae850d0a26198c25a84d70e9e037c21785eb129106e601b81b5037e1c1c2864177806e05dc0dc84f503ba0d4c39c81bf018a0a3415f41d3873a1ba435281ad9f920aaa06ec4651aed00de01b809f00a900de01b833300da36545cc833301b900de09e8338806700cc01b40918142024209fc13f035902b61cd80ac838f04140bb4169820a008a093c53502d1039e0738126838b13a427881c483830dc43e98c80803b00740ca40ef84f60dd41c7835c81a303bc06841a79a561e02084cb5102122c920c9c1cb0326038a0c4c0d7084906162c4857f080d05d65988b75034e311a0b9c13515ad04be579812f12f105c65da85f1176d006e00d8bb482b7106c57540898112347200ec5ed02b617b4331801d0cc60e4c1d9414d85c209420a4c13d02050516096812f144504d62578ad08257050c0f2832102050396095826901ca23fa095c25311b9049e0fa831d0405037603681490179030e0b88325075d029e0d080e2806b00d40f58203026a0a0a01ac2e70402071a005c4f109fe0e1c3338365030a1e3c1d1824f1a2a3ca437386e90b6231a40fe86a503d23b7c0ba8173014e00d400580c30bc619ec0938279081e19f4367861505be0b4205bce1f1cfe02da03ac0dd00ea09642338075088609646e7852319ca33ac2a083d51921047608b890b00a90376675903900eb33ac06e84831b9a339465b840b1afe0ab47ac8075197608440958461005a005c02a890b1a4a113a03accb9072e01d4670818f19060474290833a825718cc65d846107a9047603a8337075636a47878cd681bb33ac20481b504b22c8c0c7849120b901b603680dd0cde004c0ca80550cc60454064cfd3055501b600981f101ba0dd405b8017029a39ac63b8333005a032426b82af1006009415c81c100da019c3298e9481bb03043dc826c8183004c02a409b87260bb2030c0610cc60b8472b82e100c2198c04d88f1064e21740608837015a12f428940c181ba018404d88f1064e217454086631972294c6a986390bba0ba4303864701c2051482b82d28137254406e82e100c2198c2898a9301361474303409b952e026c25d87d880c303741708061064e1a244a882e101ba01843398a97065623c2030c0c105d204740308892823b0b8442e80dd0182074c1748323023a2542060c0dd0c0e03044a882e105760372030c8f101ba0b84095860700c20a4c65d8a93144e39e4529412b85c20374804885d0cda32e452981891501037609582e11cc60b8409580dd0c0e2a744a8832711e22a4c1b88a9717f21ab43b4809b0ee21f6433180fa82572174095831f0c0d04ae54982e105d20c5c42e8a9d0256289c29580fd14a504ae17488f10256217454e8a9709d20764540431791e20c5c4a840dd85d223c454b82e10b9600fc83e895102c605ac1b8812f0ce23b9406e832f0c8a2d8c2d283470fb20ebc18d83b4868f0f4c24d855d17c90cbe4788a97007e2544195c16316cd0ca67e98a92864f0b84263879285d332ec5298a9305d20b8455b8893098e39f421c8a9c85d30ba44a880f500450ba654983270256073442e8a81071205e417443278a3a0b82174c2e9106d0c8e54b832310b9074e1c28e8d14a5030654b84e910ba0d941708387049e0e8c09786e911e21a9406081d31126))) (q (q (ReplayFast.packedGroup 6 0xe4c00080210afe022404a825b18ea00d425b84430c3e02e42198e13046e18fc2998d3f07e2243423f88e71bae01e42d64095812a02ae010807b04b602240584095995e01ea045c5b30b6e0832044c02700ed01ee01087b120da047202ec6751871008605580010042156402e83932015017603d80ab00b901ee01380888043022403d806d06ea02ac0108001000e000c02a839320ca3264200833d07f2025404581890166112c40384a3094233346ba807e8167001c07182dd031e2e0c187818a80f7022406080ab004201ec001805500260454000801d0006015416583710db21ba47208001003a001c12083a11e9a02cc0ed40c18002000c02a837d03e902ae001805501420082044c02100060154050800101120b6c5da405d8002007433a82cf067e308a010c0010006015402e80ab0182013402f80c506ee02f413081f50662000400e81370206050c15182ab04ea008467a40c580ba02f408a80ab009a0dc406080c500da017c18d8007000601541988133020607940a181f7059a1be415886a2818b045402f8137000200740ca800300aa35cc0f8404d809a000433a40b9872e02e2060c0031ade0152055c00300aa030413380ab00ee0a8408c4077800201da060c0ab000601540608db902310306055855300ba000406085c7000e077c0ed83870b5e00040ca80c5022a13c41dc40c58002000c02a85c304fe1422060c09b011202ae055826700ba02f2058c0010cea00740dc40ab8ab2000c02a80ab01620e4c1d683731bba024c11540b18156000433a82008157000400e8195013619d47a782aa81370e4c64c4089800227ca041c6051b4d01761218001009a026c33a404d800200745de40018002039a01bc12d020500060018055006e004c000800300aa0ec401b400180be000408a81e9026d000601b800300aa0004749814f1dda01342d583a706a20d4c06580c509ee020c0448e2500b902260018055000200dc1cd81b700de1f2c012844701a9020e01b800300aa00040a783dc809b0e6c19c8f4b0099017604480dc806f0e6c167836500ba020c07181ff006d020e155805d07360b3c1b28007058a0e843748c6d00060154000808309ee110c26d84130bba3a740b0815905f5020e1cd82cf00ba0d9400382c507421ba4352800300aa045457d8edf0b5e02d408c829f07fe1a2c155405d86ca0e6c16780070cc604cc0f281ed02ee1b9c6348143005e17746a98fef1c86037c31f855304c5013e3918d00807f0a6c1354037800e04ca013c0030181005e022805c800f0be4001c0032012001c09e833b020a03345d54007827a003c0b48007020a033408080270dd21a9400b4027873a0d0c0f382bc802f05a40d68114800f05a40828101022a033416281d2800702c40a482d90006009c00b8f0905c2172c1c98b2b18ea0cdc01b400383ca02c401f800703fa04f4001819716ae04cc22e8d6a807f065c08281e3000600b40b780aa800f000c0cb803e80070bfc09e8083032e04f40f180b1000e0e4c63a833d06ee0414242800309ee104c20881dd02c2054c37f4007820a05740cb81e3027a05240a684430fc212dc6ad878b1a96135c00340179cc604140278017007f00fc16e80ab831e2df2027c04f096e398c055407981de171a027c07b06ee013c78490391faa155c1ea814b00f1013e0828e630192057403d803f01c640e47ea855701ea0f546ad804f034103d61f18377007e34c42218e132082356432981388193398c03d80c901c601f40df90388193398c78480ab827a020a052c5c705b62faa04ec55d08e902460aa8728810f12444454071a0be194202ec04b023100be1c58f2e804f04540ca801d0191008e26380e28003020c00090090bba02946a98afd0f960d5c1a883590046009c29a85250a5a382c317807104fa180c050809108160cd42644027804617740138f368047021c00080a50266039c6a986630586008c11e811480470004804805d010602943e580e70586008c1ab8e6b18ee0224470846509aa00bc2a140238992008c19f8c18804f402402e8083014a354c3318afd01ce0c0400080870b5e0274161810705e213742748c77004d02760528d530c0601740418afd0bba02842e480ff04360272052c05d0bba0004052859f047e0942052c0f50cbe198c0738001010e029408a8133058608f2052c5dd027e182465980f50af20174041900900020dec31d835b014a40b443780ab067d04fe02e8001047d041e08a82c505862bea07ac05d000219548168f590b92390a073d009001d0276038826a80e7046406581170386195c031c07303f100be63b84dd1cd603141bd81b3036e06d4000808708c2045c0378b81005e1664205885b053d00be19a805d0002021c11383030c4614bc66c827115fa09047218663005d017600980010992021c0c782dd1706008e0c581e480030764011806300ba045408380e701ea04fc0438001038a0d940f2809d0f7a31dc33181bc83b3021c09980870046018c02e811501ea04fc0e2805f026e050c13a830b0bba0bf20e2c00106ca041c07380cf0b8207142d785bf0a660aac27681d920f2194433186230cb2049c37541d980020d943b486870742198c35041c5819e17041b2837b1fae0a9c15483c306b609fc22f85330cc619841d085d70dd200a463684490c461a4c7ef84dd02b1) (ReplayFast.packedGroup 6 0x260c2e3405d92e632540b9405b8632001471b405780f60082020c0ab00be17743cc811c807b13c4038403b813e18aa019c065018900c60208ab902da2782013c0f10059001e08a8006804707cc00cc5fb0bf230ba004cdcb0df625ea003c10f0859001603d8bb5000a100400385cb001217dc619400980c216d404a4007800a100414f8023000a028454e8007065a285a003c07b00ca001405083150b960ff45da833d02b6310a002c0650066038c5da807700f6046408b8009004e001c0b1804701a60134078809b000a00640188b99042a0344123816f171a1ccc2f88b928063019403d8163000a11bc18a80d102de2e52003c00900ca00c41a08007175500c60138119022e02a403280e300ee2adc0608039060a032406d40278012019401980e3176a01dc03d8027006200ec2fc8055165900ee1a0803a804f002408b811900ca00cc0718bb500ee01ec0b1804701a60134078809b000a009c237831501a205bc58240278be2009c594400980122c22018c05704122bfa004c06500f600240498031022e058c0b28121009a026c10840318012019401980e3176a01dc03d8b57034a2eac130803d00ae0822004c24300ca00cc0718bb500ee01ec5cc80090062015c1048b56806315340188117020a05c42148baf00b602043468cb119b608342dc83cb007a0fec5d6403996fa06645ab40098072045c08c80650066038c03d8163008e075c02e808b033e2eac5dc803d0d76002401b408b80ca01ec03b80d30b962e5202ec06500f6058c04d807701e207340718bb5020a087407780c680af04140e680f10182026c10e80c68073090c08b811900ca00cc5da807700f6015c0198bb5173200e454e82e516ad00e60188117020a05c42148baf00b602043468cb119b600e417b903b07f62da202bc243020a058c02380d302ca04840268315173200c404586bd0d22020402b805b0ba22e4201dc007161500ce584803b00ca01ec0b1801300ba17b45da810501320fec2cf8341000e00cc60b40998076019403d8163022e0464023804d0c12009e2138026807717b45da810500762c040198b6907de0fec5b58b6d0ad603fc5cc403b8bda2ed408280990c1e0fec01d8033175900ee0828b210836152c01d8ec481332c24011805d00ca069464640958c522b82046c3630d2901e66c587c5080d01463bc80a6800711540014037806e2eb420d8bb480170f8c04a801d00f204442508cb300160ffc2b2809d002e012c028844f0405002e03c80a3011a416c0058404811b01e408884a1009e0abc00e8099011a1012051c07902a2044425181b1080a02762ab811a803f199c45d401d80f2013c00e80a3012a027400f8fd4803b025404e801f00f2007204ec079009e049c051811300f202540938d85013a35c42f684e71775044e0938079012a027404f85af0246013c3318095022625bc57089631169028e30186050146369a093c0792072049c04a8cdd002e157442d807903960c6c0e18183009e044409183f10c0612843ad8337089e093a093c0791fa902461e280a9022d00060488000824b064400040f181e20002011c023000103b60768000824720bc00040f981f2000208ec1250001046e0d3800081f703ec000411584660002088c28d0001041e111800081e703cc00041038f260002080c817000103fe0c0800081eb071c00040ef9cc60002073cdc900010376171800081ab11dc00040cf8efa0002066c7810001032e395800081931e6c00040c59aae0002060cdf5000102f673f80008173383400040b79cc20002059cca9000102c62858000815738bc00040a59bfa000204dce1f000102566ce8000811318cc000407b8982000203cc4bd000101de25d800080db13cc0004065898e000202fc66d00010176339800080ab19c4000404f8a260002026c4f5000100f65da85f7176500de0828b99175a2c244128ba0806b005c20340298c6e0182013c4db08c60192010c50d0001007605b8000802b144400040139cae0002006cd9f0001001e0af81a8800700f46df4001800e00340cb80010256000c19d826e800701dc1c98c990002065400180130b6a0aaa009c007000200740068115006e1f0a001c007001a065c19e8077000601540678700800f013400980770042000400e8195000601541c98caf006a026c72e8007016a033c08a804f19be06ea003c035001a065c003800300aa356c0138077000200a408d8015199a01a4088402980ee001c0008393195e00d404d800d032e063c6ad83b306f2087c17a82ef024e3eec01485330bce234201ac00300aa00340fb8b7c804f01dc001815700a9004e03b80031c820152007c5f3187900360f2800300aa004c00085c705b6003400e805c801b038c1848001001a038c0368f090b960b84052400d83ca0454007800100da0b6c01383331cd232bc00680bc804f001c09981430716000400e806d026e0654640875d06e2040c16681c10d3e017c139800300aa03dc2f58df6801f04540008195000e009c099800f08f604da006c021000200d411d82390a46048c0068227041500d6010800300aa027c1264021804201ec12d8007011200d40c782dd012a04ac5c7403580020084055809500f6097412d8089000e0e4c63a8035096e110c30f823500f241fc66680ef01c60b6c2e3812b02e901e603d859d0156)) (q (ReplayFast.packedGroup 6 0x5a000c0b70001001665d8a6e8003010400080050032007c4bc807b12b9007e02080170032001400681ea8033000c07380e3000200144b389d7159231bc37386e918d21a94245902f005a033c570400d802e3f2435286e902f231bc1c189c2800b015c00b800d1976000407380e3000a10e400c401d8872005a00ccae1159229bc2758206801b0104000897912ce257465d80fd129100160208af3003625e456e82b514f5000602b80cd0082005c0008af308722b82000c017000a003407180ef0032005c000843913ad00060018017001a35ac0ea8001024900660208add13d203cc1a48a9c800b03bc0138019003a0014245401d8082005c0408adc8033005c00680e2802f0104001801701aa222c45788bb01de215c15b80c91105005e00188a90006007403688b50082000c00b80e3003232ec45d88af030e1da4343866706ca01941cc87291ad6081406f816b113e021c84381ef0ebe224c43b831b079a025c0c9401d802e039c0714019802e038c06e800310ae000c43580410006007c0208003115e22ec63782250dd1005e020800306ca22ec33388af030e1da43438fe9113d00561b180c28023010450b400d80c203d2003c007001a13c40968011002a10f400785b505d62aca00ac2d904960c52008c4f11c0e1ab43b4836b05b2193c01e800f08720c52006c96f000f18a409882d90b960184238400598d21b9c0574003808200640038119022e002c04480030c0a382442d80170c861962001c4910112000c071800b001a006402784ab000e045c08c8011002a00141fd8022802b00ac00e40058016003400c8491000e045c08c8011002a013c0028003031e32e40718089060e0084144822904263bc43908007006d00562488003031e038c072833f002a2f1c010c5f917790066005800d0006038c044849100aa00fc08c80330032020c01c803101ca0cfc00a877f0452186468481a30be22f1a00cc00b0922000c0c7803f0232000c0718021008e0062010c03f022e03dc18380330b2e33442ce8119016a03ac00580550cc6003400180e30112124401280db07aa00ec1fa802100a213740b1811f1c72084c18d80351c12017c321838117762ec402189dd008a2b2c2b78968808b122409a848d011a25ba021c4af02e61d2402e403b860e00fc08b80eb0066167404483d5001a046406d80f70b2e334403c8031042600d601f8036806700fc08b80f701d604640068089060e00ec0198cd1196e148c0c2803507a900fe050803b80aa000c19f800304a900e600580030922063a005c077001500ce13580490066016a018c0890006058c0028050801b0c1c026809b001a02fc2e38004803b00c400e40338e06036a003c04f07ee001c019800f177900ce02783fd175a107459c402b94262b02014c17d12b90076579897918ce2b7200dc12f122d006601c8b08802b00c45bf4011802a01340bd806d00c202a4052837306ea02142c280db0022012c00c80fb031900665ab801500da0134027806101c6051416385bb0512413c10780178bfa073a004c07d161200641218197020a003c00481ab0166059a004c01900aa090c0cb8105003217b400780092122019c0348da9172e005c179825f00ee067200bc04320de07ca004c287020a065c121800905b20cf2004c00f17fe090c00b80088033090c0cb833e80130924004806b008a309a00bc00f07fe10041fc8c27001202c46968dd11731003e00d8aeb002e198c007804f0802006406485c6801f006c00b8663001e22bc02780c9014a171c1b98004801f003c00d8aeb0bea17e45da85fd176d003e00d8aeb0cc63fd400785f90bf6042c617810901962d1c21488da8037402400bc04115d6199c564400f802e003c61a40178bea17ec618400380ca03b40308017013e000c20580330aca013c1e2840910b6198c07c83391d7200fc1168e7b19da006c31c8a9d003a0c4c560401d81da018403280170006027c20583c50066216c07c83390812159475c8e7b00362a7400e87790252013c331831b159e0724552401d80c2019400b809f0006102c019856501f201d410c401780ca0f1404f81170006102420585690066003404880db0a32159442d8310800701940628065013e024408b83c500061de4023801700c6050200bc065078a000c3bc80170252027c039804f0cc602d403080ad003a16bc07384dd045e03a4324401d802e019404f800300e602b43bc83c5008e045c03085cb045e07e4214806101da022c56e401780ca002e08381110f16013a001c065013e024408b80f9078a0184076857700ea01bc001828f017200740bf81230016200c26e80d70672005c04985cb048600a442e80c71666300c6278c4b182a2de402c85510ded00a62e58065009e198c07c831b078a02d40158607082e00a2015c065009e198c07c831b078a02d4076802b082e014c5f5402b80ca03b44ee80d1189e312c22a8b7880070194027810701da000c0158ce71af215f4215402b80ca025405e8003078a027c08b857701da00ec0418461005601fc0fc85591255025600180f900c20ce2001c06501f20f1404f81170aee02d403080ed04860cd41308021001a051c2e5822f09ba085c1f883b114ce2b7412b8b9916e230ac0018c248117066c61d408188722b2203dc1af124d01c621c896680c30154080405f8c0a) (ReplayFast.packedGroup 4 0x8663020200043318013000a000401180890042002c0718003001e00740088015003d00160008007001e007400480050031001e071808920fa040c0b584ab000e005c004801b001a1aac1b9831b1ce9005e000801d001d001e0208007002d008e02080288037010400d4021808208c2001c0030059007e0208ac0803301044f4401180822b72006c041153900260208978800b005c0208061122e035453d902501c21a8c634802f15810006000800500c2038c036804d001200344b3829915c1003600b84390019002600b800d00020134004843902cd0026020801700020014006804d00da0184071800706ea0024047832900e1002600b806101c616d450580091ce9003600b8041000a0004026806d00c2038c0038aeb12f22a7405d837112c60a742d78a4b011e004403e800d14f6043409d80df1b5227a2006c003071e329c13280d8800b005c0208001009a0014575897915ba07ec53d8cbb0019001600c8ac9002e0004026801906ca01b426e8ae112ce3ed478d8a93147a00141d18f290dd21a9411082d503a22fe405a812908b2038c15980650aca2f3a002c387070a00144eb4019802e000402680190f1e0e1c1c2801f19763f4c4a4401f802e01347e9892680330004026895d1fa6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25730 : (runProg 6 (evenMask 217) (s25730,get4 s25730 0) p25730).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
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
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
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
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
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
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h16 h24 h40 h60 h62 h80 h88 h91 h100 h102 h103 h104 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u103 Z2422 103) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have u13 := (R (R (R (R Z6301 u16 16) u24 24) u80 80) u88 88)
  have u77 := (R (R (R (R Z6302 u16 16) u24 24) u80 80) u88 88)
  have good : Claims4 f s25730 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4531,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z5364 u102 102),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u100 Z1864 100),Z7515,(R u100 Z1864 100),(R u100 Z1864 100)⟩,Z2871⟩,⟨⟨(R Z164 u36 36),Z4809,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u93 Z1083 93),(R (R (R Z5595 u60 60) u91 91) u124 124),(R u93 Z1083 93),(R u93 Z1083 93)⟩,Z2187,Z3331⟩,⟨⟨(R u103 Z346 103),(R Z5023 u102 102),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1357,(R (R Z6752 u24 24) u88 88),Z1357,Z1357⟩,Z2435,Z3645⟩,⟨⟨Z543,Z5197,Z543,Z543⟩,⟨Z1553,(R (R Z7297 u16 16) u80 80),Z1553,Z1553⟩,(R u113 Z2612 113),(R (R Z4038 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4660,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z929,(R Z5434 u102 102),Z929,Z929⟩,⟨Z1943,(R (R Z7640 u24 24) u88 88),Z1943,Z1943⟩,(R Z2942 u125 125)⟩,⟨⟨(R u100 Z186 100),(R Z4850 u102 102),(R u100 Z186 100),(R u100 Z186 100)⟩,⟨Z1140,(R Z5657 u91 91),Z1140,Z1140⟩,(R Z2236 u111 111),Z3434⟩,⟨⟨(R u65 Z441 65),Z5067,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1416,(R (R Z6819 u24 24) u88 88),Z1416,Z1416⟩,(R u49 Z2505 49),Z3733⟩,⟨⟨Z574,(R Z5226 u102 102),Z574,Z574⟩,⟨(R Z1629 u16 16),(R (R (R (R Z7411 u16 16) u24 24) u80 80) u88 88),(R Z1629 u16 16),(R Z1629 u16 16)⟩,(R Z2676 u124 124),(R Z4142 u91 91)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4739 u91 91),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z988 u91 91),(R (R Z5491 u60 60) u124 124),(R Z988 u91 91),(R Z988 u91 91)⟩,⟨(R u45 Z2084 45),Z7690,(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u127 Z3042 127)⟩,⟨⟨Z267,(R Z4909 u91 91),Z267,Z267⟩,⟨(R Z1195 u88 88),(R (R (R Z5702 u60 60) u91 91) u124 124),(R Z1195 u88 88),(R Z1195 u88 88)⟩,(R u100 Z2279 100),Z3524⟩,⟨⟨Z488,Z5104,Z488,Z488⟩,⟨(R Z1465 u124 124),(R (R Z6941 u16 16) u80 80),(R Z1465 u124 124),(R Z1465 u124 124)⟩,Z2522,Z3795⟩,⟨⟨(R Z612 u80 80),(R Z5254 u91 91),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z7435 u16 16) u80 80),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,Z2773,Z4227⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4772 u91 91),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1030,Z5536,Z1030,Z1030⟩,Z2161,(R u127 (R (R Z3263 u111 111) u125 125) 127)⟩,⟨⟨Z308,Z4961,Z308,Z308⟩,⟨Z1321,(R (R (R Z5799 u60 60) u102 102) u124 124),Z1321,Z1321⟩,(R u45 Z2331 45),Z3594⟩,⟨⟨Z507,(R Z5159 u102 102),Z507,Z507⟩,⟨(R u29 Z1502 29),(R (R Z7196 u16 16) u80 80),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u113 Z2556 113),Z3875⟩,⟨⟨(R Z722 u77 77),Z5299,(R Z722 u77 77),(R Z722 u77 77)⟩,⟨(R Z1791 u39 39),(R (R Z7470 u16 16) u80 80),(R Z1791 u39 39),(R Z1791 u39 39)⟩,(R u103 Z2823 103),Z4402⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4595 u102 102),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z883,(R Z5385 u102 102),Z883,Z883⟩,⟨(R (R u100 Z1869 100) u104 104),(R (R Z7571 u24 24) u88 88),(R (R u100 Z1869 100) u104 104),(R (R u100 Z1869 100) u104 104)⟩,(R (R Z2889 u88 88) u104 104)⟩,⟨⟨Z172,Z4822,Z172,Z172⟩,⟨Z1102,(R (R Z5605 u60 60) u124 124),Z1102,Z1102⟩,Z2195,Z3347⟩,⟨⟨(R u40 Z360 40),Z5037,(R u40 Z360 40),(R u40 Z360 40)⟩,⟨Z1369,(R (R (R (R Z6781 u16 16) u24 24) u80 80) u88 88),Z1369,Z1369⟩,Z2473,Z3675⟩,⟨⟨Z556,Z5209,Z556,Z556⟩,⟨(R u29 Z1564 29),(R (R Z7304 u16 16) u80 80),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u113 Z2617 113),Z4052⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4664 u60 60) u124 124),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z933,(R Z5443 u91 91),Z933,Z933⟩,⟨(R u103 Z2022 103),(R (R Z7659 u24 24) u88 88),(R u103 Z2022 103),(R u103 Z2022 103)⟩,(R u62 Z2965 62)⟩,⟨⟨(R u65 Z221 65),(R (R Z4856 u60 60) u124 124),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1145 u88 88),(R (R Z5674 u91 91) u102 102),(R Z1145 u88 88),(R Z1145 u88 88)⟩,(R Z2241 u111 111),Z3455⟩,⟨⟨Z459,Z5077,Z459,Z459⟩,⟨Z1424,(R (R Z6825 u24 24) u88 88),Z1424,Z1424⟩,(R u113 Z2509 113),Z3741⟩,⟨⟨Z581,Z5231,Z581,Z581⟩,⟨Z1639,(R (R Z7418 u16 16) u80 80),Z1639,Z1639⟩,(R u113 Z2714 113),Z4162⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4751,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z993,(R (R Z5500 u60 60) u124 124),Z993,Z993⟩,⟨(R u109 Z2121 109),Z7715,(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u62 (R Z3179 u61 61) 62)⟩,⟨⟨Z281,Z4922,Z281,Z281⟩,⟨(R Z1199 u88 88),(R (R (R Z5722 u60 60) u102 102) u124 124),(R Z1199 u88 88),(R Z1199 u88 88)⟩,(R Z2291 u124 124),Z3536⟩,⟨⟨Z495,(R (R Z5112 u60 60) u124 124),Z495,Z495⟩,⟨(R u29 Z1473 29),(R (R Z7056 u24 24) u88 88),(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u49 Z2527 49),Z3818⟩,⟨⟨(R Z616 u80 80),Z5263,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R Z1734 u36 36),(R (R Z7440 u16 16) u80 80),(R Z1734 u36 36),(R Z1734 u36 36)⟩,(R (R Z2785 u102 102) u126 126),(R (R Z4243 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4780,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1037 u88 88),(R Z5552 u102 102),(R Z1037 u88 88),(R Z1037 u88 88)⟩,Z2175,(R u62 Z3280 62)⟩,⟨⟨Z329,Z4974,Z329,Z329⟩,⟨Z1329,(R (R (R Z5808 u60 60) u102 102) u124 124),Z1329,Z1329⟩,(R u62 (R u45 Z2335 45) 62),Z3615⟩,⟨⟨Z511,Z5172,Z511,Z511⟩,⟨(R u29 Z1506 29),(R (R Z7228 u24 24) u88 88),(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u49 Z2577 49),Z3879⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R (R Z5307 u60 60) u124 124),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u100 Z1800 100),(R (R Z7476 u16 16) u80 80),(R u100 Z1800 100),(R u100 Z1800 100)⟩,(R u103 Z2832 103),Z4426⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4604 u102 102),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z908,(R (R Z5405 u60 60) u124 124),Z908,Z908⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z7577 u24 24) u88 88),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,Z2893⟩,⟨⟨Z178,Z4834,Z178,Z178⟩,⟨(R Z1118 u24 24),(R Z5621 u102 102),(R Z1118 u24 24),(R Z1118 u24 24)⟩,Z2212,Z3357⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R (R Z5044 u60 60) u124 124),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1381,(R (R Z6788 u16 16) u80 80),Z1381,Z1381⟩,(R (R (R Z2485 u80 80) u104 104) u111 111),Z3694⟩,⟨⟨(R Z562 u91 91),Z5215,(R Z562 u91 91),(R Z562 u91 91)⟩,⟨(R u93 Z1582 93),(R (R Z7334 u24 24) u88 88),(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R (R Z2652 u36 36) u60 60),Z4094⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4683 u60 60) u124 124),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z955,Z5458,Z955,Z955⟩,⟨(R (R (R u103 Z2028 103) u104 104) u111 111),(R (R Z7674 u24 24) u88 88),(R (R (R u103 Z2028 103) u104 104) u111 111),(R (R (R u103 Z2028 103) u104 104) u111 111)⟩,(R (R Z2994 u124 124) u126 126)⟩,⟨⟨(R u65 Z233 65),Z4884,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1160,(R Z5688 u91 91),Z1160,Z1160⟩,Z2249,Z3462⟩,⟨⟨Z475,Z5088,Z475,Z475⟩,⟨Z1450,Z6834,Z1450,Z1450⟩,(R u113 Z2513 113),Z3760⟩,⟨⟨Z593,Z5241,Z593,Z593⟩,⟨(R Z1655 u80 80),(R (R (R (R Z7427 u16 16) u24 24) u80 80) u88 88),(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R u62 Z2736 62),Z4172⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4757,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1004,Z5517,Z1004,Z1004⟩,Z2136,(R u62 (R Z3183 u61 61) 62)⟩,⟨⟨Z290,Z4926,Z290,Z290⟩,⟨Z1278,(R (R Z5735 u60 60) u124 124),Z1278,Z1278⟩,(R u45 Z2306 45),Z3563⟩,⟨⟨Z499,(R (R Z5124 u60 60) u124 124),Z499,Z499⟩,⟨(R u93 Z1484 93),(R (R Z7112 u24 24) u88 88),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u49 Z2532 49),Z3830⟩,⟨⟨(R (R Z694 u13 13) u16 16),(R Z5279 u102 102),(R (R Z694 u13 13) u16 16),(R (R Z694 u13 13) u16 16)⟩,⟨(R u100 Z1753 100),(R (R Z7447 u16 16) u80 80),(R u100 Z1753 100),(R u100 Z1753 100)⟩,(R (R Z2811 u39 39) u63 63),(R Z4334 u102 102)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4790 u102 102),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1041 u88 88),(R (R Z5569 u60 60) u124 124),(R Z1041 u88 88),(R Z1041 u88 88)⟩,Z2179,(R u127 Z3300 127)⟩,⟨⟨(R u103 Z333 103),(R (R Z4988 u60 60) u124 124),(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1344,(R (R Z5844 u60 60) u124 124),Z1344,Z1344⟩,(R u62 (R u45 Z2339 45) 62),Z3619⟩,⟨⟨Z522,Z5179,Z522,Z522⟩,⟨(R u62 (R u29 Z1510 29) 62),(R (R Z7235 u24 24) u88 88),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,(R u49 Z2587 49),Z3994⟩,⟨⟨(R (R (R Z772 u77 77) u80 80) u111 111),Z5329,(R (R (R Z772 u77 77) u80 80) u111 111),(R (R (R Z772 u77 77) u80 80) u111 111)⟩,⟨(R u100 Z1847 100),(R (R Z7487 u16 16) u80 80),(R u100 Z1847 100),(R u100 Z1847 100)⟩,(R u40 Z2843 40),(R (R Z4457 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z4611 u60 60) u102 102) u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z923,Z5420,Z923,Z923⟩,⟨(R u40 Z1928 40),(R (R Z7636 u24 24) u88 88),(R u40 Z1928 40),(R u40 Z1928 40)⟩,(R u113 Z2927 113)⟩,⟨⟨(R u100 Z182 100),(R Z4842 u91 91),(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z1127,(R (R Z5640 u60 60) u124 124),Z1127,Z1127⟩,Z2223,Z3412⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),Z5058,(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1385,(R (R Z6794 u24 24) u88 88),Z1385,Z1385⟩,(R u49 Z2495 49),Z3716⟩,⟨⟨Z567,(R (R Z5219 u60 60) u124 124),Z567,Z567⟩,⟨(R u127 (R u93 Z1595 93) 127),(R (R (R (R Z7399 u16 16) u24 24) u80 80) u88 88),(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,(R u100 Z2666 100),(R (R Z4111 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4700 u60 60) u124 124),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z983 u91 91),(R Z5475 u102 102),(R Z983 u91 91),(R Z983 u91 91)⟩,⟨(R u40 Z2046 40),(R (R Z7681 u24 24) u88 88),(R u40 Z2046 40),(R u40 Z2046 40)⟩,Z2999⟩,⟨⟨Z261,(R (R Z4895 u60 60) u124 124),Z261,Z261⟩,⟨(R Z1172 u24 24),(R Z5694 u91 91),(R Z1172 u24 24),(R Z1172 u24 24)⟩,Z2272,Z3467⟩,⟨⟨Z482,Z5097,Z482,Z482⟩,⟨(R (R Z1461 u91 91) u124 124),(R (R (R (R Z6934 u16 16) u24 24) u80 80) u88 88),(R (R Z1461 u91 91) u124 124),(R (R Z1461 u91 91) u124 124)⟩,(R u113 Z2517 113),Z3765⟩,⟨⟨Z605,(R Z5247 u91 91),Z605,Z605⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R (R Z7431 u16 16) u24 24) u80 80) u88 88),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z2750,(R (R Z4180 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4768,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1023,(R Z5527 u91 91),Z1023,Z1023⟩,Z2156,(R u127 (R (R Z3258 u111 111) u125 125) 127)⟩,⟨⟨(R Z297 u102 102),(R (R Z4934 u60 60) u124 124),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1307,Z5743,Z1307,Z1307⟩,(R u109 Z2322 109),Z3574⟩,⟨⟨Z503,Z5142,Z503,Z503⟩,⟨(R u93 Z1490 93),(R (R Z7191 u16 16) u80 80),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u113 Z2552 113),Z3866⟩,⟨⟨(R (R Z718 u77 77) u80 80),Z5293,(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,⟨Z1785,(R (R Z7458 u16 16) u80 80),Z1785,Z1785⟩,(R u103 Z2819 103),(R (R Z4359 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4801 u91 91),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1065,(R (R Z5578 u60 60) u124 124),Z1065,Z1065⟩,Z2183,Z3318⟩,⟨⟨(R u103 Z341 103),Z5005,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1353,(R (R Z5863 u60 60) u124 124),Z1353,Z1353⟩,(R (R Z2381 u102 102) u126 126),Z3635⟩,⟨⟨Z535,(R (R Z5187 u60 60) u124 124),Z535,Z535⟩,⟨(R u93 Z1531 93),Z7284,(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u113 Z2602 113),Z4027⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5349 u60 60) u124 124),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u100 Z1854 100),(R (R Z7506 u24 24) u88 88),(R u100 Z1854 100),(R u100 Z1854 100)⟩,(R u40 Z2854 40),(R Z4472 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4534,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z5367,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R u100 Z1865 100) u104 104),Z7558,(R (R u100 Z1865 100) u104 104),(R (R u100 Z1865 100) u104 104)⟩,Z2877⟩,⟨⟨(R Z165 u36 36),(R (R Z4810 u60 60) u124 124),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u93 Z1088 93),(R Z5599 u102 102),(R u93 Z1088 93),(R u93 Z1088 93)⟩,Z2188,Z3333⟩,⟨⟨Z347,(R Z5024 u102 102),Z347,Z347⟩,⟨Z1358,(R (R Z6764 u16 16) u80 80),Z1358,Z1358⟩,(R u40 Z2440 40),Z3649⟩,⟨⟨Z545,(R Z5199 u102 102),Z545,Z545⟩,⟨(R u29 Z1554 29),(R (R Z7300 u16 16) u80 80),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u113 Z2614 113),(R (R Z4039 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4661 u60 60) u124 124),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z930,Z5436,Z930,Z930⟩,⟨Z1949,(R (R Z7642 u24 24) u88 88),Z1949,Z1949⟩,Z2946⟩,⟨⟨(R u100 Z187 100),Z4852,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨(R Z1142 u88 88),(R Z5658 u91 91),(R Z1142 u88 88),(R Z1142 u88 88)⟩,(R Z2237 u111 111),Z3451⟩,⟨⟨(R u65 Z446 65),Z5068,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1418,(R (R Z6822 u24 24) u88 88),Z1418,Z1418⟩,(R u113 Z2506 113),Z3735⟩,⟨⟨Z575,Z5228,Z575,Z575⟩,⟨(R (R Z1630 u16 16) u24 24),(R (R Z7412 u16 16) u80 80),(R (R Z1630 u16 16) u24 24),(R (R Z1630 u16 16) u24 24)⟩,(R u49 Z2682 49),Z4146⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4742 u102 102),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z989,Z5495,Z989,Z989⟩,⟨(R u109 Z2110 109),Z7694,(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R (R Z3049 u91 91) u124 124)⟩,⟨⟨Z270,Z4916,Z270,Z270⟩,⟨(R Z1196 u88 88),(R Z5719 u102 102),(R Z1196 u88 88),(R Z1196 u88 88)⟩,Z2281,Z3527⟩,⟨⟨Z489,Z5109,Z489,Z489⟩,⟨(R u29 Z1468 29),(R (R Z6943 u16 16) u80 80),(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u49 Z2524 49),Z3799⟩,⟨⟨(R Z613 u80 80),(R (R (R Z5255 u60 60) u91 91) u124 124),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z7437 u16 16) u80 80),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R (R Z2781 u102 102) u126 126),Z4232⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4773,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1031,Z5537,Z1031,Z1031⟩,Z2166,Z3264⟩,⟨⟨Z314,(R (R Z4963 u60 60) u124 124),Z314,Z314⟩,⟨Z1322,(R Z5803 u102 102),Z1322,Z1322⟩,(R u62 (R u45 Z2332 45) 62),Z3595⟩,⟨⟨Z508,(R Z5160 u102 102),Z508,Z508⟩,⟨(R u29 Z1503 29),(R (R Z7197 u16 16) u80 80),(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u113 Z2557 113),Z3876⟩,⟨⟨Z724,(R (R Z5300 u60 60) u124 124),Z724,Z724⟩,⟨(R u103 (R u100 Z1796 100) 103),(R (R Z7471 u16 16) u80 80),(R u103 (R u100 Z1796 100) 103),(R u103 (R u100 Z1796 100) 103)⟩,(R u127 (R u103 Z2827 103) 127),Z4407⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4596 u102 102),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z894,(R (R (R Z5387 u60 60) u102 102) u124 124),Z894,Z894⟩,⟨(R (R u100 Z1870 100) u104 104),(R (R Z7572 u24 24) u88 88),(R (R u100 Z1870 100) u104 104),(R (R u100 Z1870 100) u104 104)⟩,(R (R Z2890 u88 88) u104 104)⟩,⟨⟨(R u100 Z174 100),(R (R Z4823 u60 60) u124 124),(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z1114,(R Z5618 u102 102),Z1114,Z1114⟩,Z2198,Z3351⟩,⟨⟨(R u40 Z366 40),(R (R Z5039 u60 60) u124 124),(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1374,(R (R Z6782 u16 16) u80 80),Z1374,Z1374⟩,(R (R Z2482 u104 104) u111 111),Z3689⟩,⟨⟨(R Z559 u91 91),(R Z5210 u91 91),(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R u29 Z1565 29),(R (R Z7306 u16 16) u80 80),(R u29 Z1565 29),(R u29 Z1565 29)⟩,Z2626,Z4070⟩⟩,⟨⟨⟨Z35,Z4679,Z35,Z35⟩,⟨Z934,(R Z5449 u91 91),Z934,Z934⟩,⟨(R (R (R u103 Z2024 103) u104 104) u111 111),(R (R Z7670 u24 24) u88 88),(R (R (R u103 Z2024 103) u104 104) u111 111),(R (R (R u103 Z2024 103) u104 104) u111 111)⟩,Z2982⟩,⟨⟨(R u65 Z226 65),(R Z4869 u102 102),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1146,(R (R Z5675 u91 91) u102 102),Z1146,Z1146⟩,Z2242,Z3456⟩,⟨⟨Z465,(R Z5079 u102 102),Z465,Z465⟩,⟨Z1425,(R (R Z6826 u24 24) u88 88),Z1425,Z1425⟩,(R u113 Z2510 113),Z3756⟩,⟨⟨Z585,(R (R Z5232 u60 60) u124 124),Z585,Z585⟩,⟨Z1645,(R (R (R (R Z7423 u16 16) u24 24) u80 80) u88 88),Z1645,Z1645⟩,(R u113 Z2720 113),Z4164⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4752,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z997,(R (R Z5503 u60 60) u124 124),Z997,Z997⟩,⟨(R u109 Z2122 109),Z7760,(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u62 (R Z3180 u61 61) 62)⟩,⟨⟨Z284,Z4923,Z284,Z284⟩,⟨Z1254,Z5732,Z1254,Z1254⟩,(R u45 Z2297 45),Z3540⟩,⟨⟨Z496,(R Z5118 u102 102),Z496,Z496⟩,⟨(R u29 Z1474 29),(R (R (R (R Z7070 u16 16) u24 24) u80 80) u88 88),(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u49 Z2528 49),Z3821⟩,⟨⟨(R Z617 u80 80),Z5264,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R Z1735 u36 36),(R (R Z7441 u16 16) u80 80),(R Z1735 u36 36),(R Z1735 u36 36)⟩,(R (R Z2786 u102 102) u126 126),(R (R Z4302 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4781 u60 60) u124 124),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1038 u88 88),(R Z5554 u102 102),(R Z1038 u88 88),(R Z1038 u88 88)⟩,Z2176,Z3284⟩,⟨⟨(R u103 Z330 103),Z4975,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1330,(R (R (R Z5811 u60 60) u102 102) u124 124),Z1330,Z1330⟩,(R u45 Z2336 45),Z3616⟩,⟨⟨Z512,Z5173,Z512,Z512⟩,⟨(R u62 (R u29 Z1507 29) 62),(R (R Z7229 u24 24) u88 88),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,(R u49 Z2578 49),Z3881⟩,⟨⟨(R (R Z748 u13 13) u16 16),(R Z5318 u102 102),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u103 Z1808 103),(R (R Z7480 u16 16) u80 80),(R u103 Z1808 103),(R u103 Z1808 103)⟩,(R u127 (R u103 Z2833 103) 127),(R Z4436 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4606 u102 102),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z920,Z5408,Z920,Z920⟩,⟨(R u109 (R u103 Z1912 103) 109),Z7581,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,(R u49 Z2895 49)⟩,⟨⟨Z179,(R (R Z4835 u60 60) u124 124),Z179,Z179⟩,⟨(R Z1119 u24 24),(R (R (R Z5622 u60 60) u102 102) u124 124),(R Z1119 u24 24),(R Z1119 u24 24)⟩,Z2213,Z3359⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z5047,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1382,(R (R Z6789 u16 16) u80 80),Z1382,Z1382⟩,(R (R (R Z2486 u80 80) u104 104) u111 111),Z3707⟩,⟨⟨(R Z563 u91 91),Z5216,(R Z563 u91 91),(R Z563 u91 91)⟩,⟨(R u127 (R u93 Z1583 93) 127),(R (R Z7339 u24 24) u88 88),(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,(R (R Z2653 u36 36) u60 60),Z4099⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4684 u60 60) u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z960,Z5459,Z960,Z960⟩,⟨(R (R u103 Z2029 103) u111 111),(R (R Z7675 u24 24) u88 88),(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,(R (R Z2995 u124 124) u126 126)⟩,⟨⟨(R Z244 u77 77),Z4885,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1167,(R Z5689 u91 91),Z1167,Z1167⟩,Z2255,Z3463⟩,⟨⟨Z476,Z5091,Z476,Z476⟩,⟨Z1451,Z6875,Z1451,Z1451⟩,(R u113 Z2514 113),Z3762⟩,⟨⟨Z594,Z5242,Z594,Z594⟩,⟨(R (R Z1656 u80 80) u88 88),(R (R (R (R Z7428 u16 16) u24 24) u80 80) u88 88),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,(R u62 Z2745 62),Z4176⟩⟩,⟨⟨⟨Z87,(R Z4759 u102 102),Z87,Z87⟩,⟨Z1005,(R (R Z5518 u60 60) u124 124),Z1005,Z1005⟩,Z2150,(R u127 Z3242 127)⟩,⟨⟨Z294,(R Z4928 u102 102),Z294,Z294⟩,⟨(R u93 Z1286 93),Z5738,(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R (R u45 (R Z2312 u13 13) 45) u61 61),Z3564⟩,⟨⟨Z500,(R (R Z5129 u91 91) u102 102),Z500,Z500⟩,⟨(R u93 Z1485 93),(R (R Z7173 u16 16) u80 80),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u113 Z2549 113),Z3850⟩,⟨⟨(R (R Z695 u13 13) u16 16),(R Z5280 u102 102),(R (R Z695 u13 13) u16 16),(R (R Z695 u13 13) u16 16)⟩,⟨(R u100 Z1754 100),(R (R Z7448 u16 16) u80 80),(R u100 Z1754 100),(R u100 Z1754 100)⟩,(R (R Z2812 u39 39) u63 63),Z4354⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4794,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1042,Z5573,Z1042,Z1042⟩,Z2180,Z3310⟩,⟨⟨Z334,(R (R Z4993 u91 91) u102 102),Z334,Z334⟩,⟨Z1347,(R (R Z5847 u60 60) u124 124),Z1347,Z1347⟩,(R u109 Z2356 109),Z3620⟩,⟨⟨Z525,(R (R Z5180 u60 60) u124 124),Z525,Z525⟩,⟨(R u93 Z1527 93),(R (R Z7237 u24 24) u88 88),(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u49 Z2588 49),(R Z4001 u91 91)⟩,⟨⟨(R (R (R Z773 u77 77) u80 80) u111 111),Z5335,(R (R (R Z773 u77 77) u80 80) u111 111),(R (R (R Z773 u77 77) u80 80) u111 111)⟩,⟨(R u100 Z1848 100),(R (R Z7489 u24 24) u88 88),(R u100 Z1848 100),(R u100 Z1848 100)⟩,(R u40 Z2846 40),(R (R Z4458 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z4612 u60 60) u102 102) u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z924,Z5426,Z924,Z924⟩,⟨(R u40 Z1936 40),(R (R Z7637 u24 24) u88 88),(R u40 Z1936 40),(R u40 Z1936 40)⟩,(R u113 Z2933 113)⟩,⟨⟨(R u100 Z183 100),(R Z4844 u91 91),(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z1128,(R (R Z5644 u60 60) u124 124),Z1128,Z1128⟩,Z2225,Z3413⟩,⟨⟨(R u1 Z408 1),Z5060,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1413,Z6799,Z1413,Z1413⟩,(R u49 Z2497 49),Z3718⟩,⟨⟨Z568,Z5222,Z568,Z568⟩,⟨Z1606,(R (R Z7404 u16 16) u80 80),Z1606,Z1606⟩,Z2667,(R (R Z4112 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4710 u60 60) u124 124),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z984 u91 91),(R Z5476 u102 102),(R Z984 u91 91),(R Z984 u91 91)⟩,⟨(R u40 Z2050 40),(R (R Z7682 u24 24) u88 88),(R u40 Z2050 40),(R u40 Z2050 40)⟩,(R (R Z3020 u60 60) u63 63)⟩,⟨⟨Z262,(R (R Z4898 u60 60) u124 124),Z262,Z262⟩,⟨Z1186,(R (R (R Z5695 u60 60) u91 91) u124 124),Z1186,Z1186⟩,(R u100 Z2273 100),Z3489⟩,⟨⟨Z483,Z5098,Z483,Z483⟩,⟨(R (R Z1462 u91 91) u124 124),(R (R Z6935 u16 16) u80 80),(R (R Z1462 u91 91) u124 124),(R (R Z1462 u91 91) u124 124)⟩,(R u113 Z2518 113),Z3767⟩,⟨⟨Z606,(R (R Z5249 u91 91) u102 102),Z606,Z606⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R (R Z7432 u16 16) u24 24) u80 80) u88 88),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u62 Z2754 62),(R Z4206 u91 91)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4769,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1024,(R Z5528 u91 91),Z1024,Z1024⟩,Z2157,(R u127 (R Z3259 u125 125) 127)⟩,⟨⟨(R Z298 u102 102),Z4947,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1309,(R (R Z5744 u60 60) u124 124),Z1309,Z1309⟩,(R (R (R u109 (R Z2328 u77 77) 109) u111 111) u125 125),Z3575⟩,⟨⟨Z504,Z5143,Z504,Z504⟩,⟨(R u93 Z1493 93),(R (R Z7192 u16 16) u80 80),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u113 Z2553 113),Z3868⟩,⟨⟨(R (R Z719 u77 77) u80 80),Z5294,(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,⟨(R (R Z1787 u36 36) u39 39),(R (R Z7460 u16 16) u80 80),(R (R Z1787 u36 36) u39 39),(R (R Z1787 u36 36) u39 39)⟩,Z2820,(R Z4374 u91 91)⟩⟩,⟨⟨⟨Z141,Z4802,Z141,Z141⟩,⟨(R u93 Z1070 93),(R (R Z5581 u60 60) u124 124),(R u93 Z1070 93),(R u93 Z1070 93)⟩,Z2184,Z3321⟩,⟨⟨(R u103 Z342 103),Z5006,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1354,(R (R Z6716 u16 16) u80 80),Z1354,Z1354⟩,(R u45 Z2383 45),Z3639⟩,⟨⟨Z537,Z5193,Z537,Z537⟩,⟨(R u93 Z1532 93),(R (R Z7294 u16 16) u80 80),(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u113 Z2603 113),Z4028⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5352 u91 91),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u100 Z1858 100),(R (R Z7507 u24 24) u88 88),(R u100 Z1858 100),(R u100 Z1858 100)⟩,(R u40 Z2857 40),(R (R (R Z4502 u60 60) u91 91) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4542 u60 60) u124 124),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z5368,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R u100 Z1866 100) u104 104),(R (R Z7567 u24 24) u88 88),(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,(R Z2887 u104 104)⟩,⟨⟨(R Z166 u36 36),(R Z4817 u102 102),(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z1091,Z5602,Z1091,Z1091⟩,Z2189,Z3337⟩,⟨⟨Z353,(R Z5025 u102 102),Z353,Z353⟩,⟨Z1359,Z6776,Z1359,Z1359⟩,(R u40 Z2452 40),Z3661⟩,⟨⟨Z547,Z5203,Z547,Z547⟩,⟨(R u29 Z1555 29),(R (R Z7302 u16 16) u80 80),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u113 Z2615 113),(R (R Z4040 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4662 u60 60) u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z931,Z5439,Z931,Z931⟩,⟨(R u103 Z2016 103),(R (R Z7649 u24 24) u88 88),(R u103 Z2016 103),(R u103 Z2016 103)⟩,(R u62 Z2953 62)⟩,⟨⟨Z188,Z4853,Z188,Z188⟩,⟨(R Z1143 u88 88),(R Z5659 u91 91),(R Z1143 u88 88),(R Z1143 u88 88)⟩,(R Z2238 u111 111),Z3452⟩,⟨⟨(R u65 Z447 65),Z5069,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1419,(R (R Z6823 u24 24) u88 88),Z1419,Z1419⟩,(R u113 Z2507 113),Z3737⟩,⟨⟨Z579,Z5229,Z579,Z579⟩,⟨(R (R Z1631 u16 16) u24 24),(R (R Z7416 u16 16) u80 80),(R (R Z1631 u16 16) u24 24),(R (R Z1631 u16 16) u24 24)⟩,(R u113 Z2708 113),Z4147⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4747,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z991,(R (R Z5496 u60 60) u124 124),Z991,Z991⟩,⟨(R u109 Z2115 109),Z7698,(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R u62 Z3169 62)⟩,⟨⟨Z275,(R (R Z4918 u60 60) u124 124),Z275,Z275⟩,⟨(R Z1197 u88 88),(R Z5720 u102 102),(R Z1197 u88 88),(R Z1197 u88 88)⟩,(R u100 Z2283 100),Z3528⟩,⟨⟨Z491,Z5110,Z491,Z491⟩,⟨(R u29 Z1469 29),(R (R Z6947 u24 24) u88 88),(R u29 Z1469 29),(R u29 Z1469 29)⟩,(R u49 Z2525 49),Z3800⟩,⟨⟨(R Z614 u80 80),(R Z5259 u102 102),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z7438 u16 16) u80 80),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R Z2782 u126 126),Z4240⟩⟩,⟨⟨⟨Z113,(R Z4775 u102 102),Z113,Z113⟩,⟨Z1035,Z5538,Z1035,Z1035⟩,Z2170,(R u62 Z3278 62)⟩,⟨⟨Z317,(R Z4967 u91 91),Z317,Z317⟩,⟨Z1327,(R (R (R Z5804 u60 60) u102 102) u124 124),Z1327,Z1327⟩,(R u45 Z2333 45),Z3613⟩,⟨⟨Z509,(R Z5161 u102 102),Z509,Z509⟩,⟨(R u62 (R u29 Z1504 29) 62),(R (R Z7199 u16 16) u80 80),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,(R u113 Z2558 113),Z3877⟩,⟨⟨(R (R Z745 u13 13) u16 16),Z5303,(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R u103 (R u100 Z1797 100) 103),(R (R Z7472 u16 16) u80 80),(R u103 (R u100 Z1797 100) 103),(R u103 (R u100 Z1797 100) 103)⟩,(R u127 Z2828 127),(R (R Z4410 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4599 u102 102),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z906,(R (R Z5400 u60 60) u124 124),Z906,Z906⟩,⟨Z1871,(R (R Z7573 u24 24) u88 88),Z1871,Z1871⟩,(R (R Z2891 u88 88) u104 104)⟩,⟨⟨(R u100 Z176 100),Z4827,(R u100 Z176 100),(R u100 Z176 100)⟩,⟨(R Z1116 u24 24),(R Z5619 u102 102),(R Z1116 u24 24),(R Z1116 u24 24)⟩,Z2199,Z3352⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z5042,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1375,(R (R Z6786 u16 16) u80 80),Z1375,Z1375⟩,(R (R (R Z2483 u80 80) u104 104) u111 111),Z3690⟩,⟨⟨Z560,Z5211,Z560,Z560⟩,⟨(R u29 Z1567 29),(R (R Z7320 u24 24) u88 88),(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R (R Z2649 u36 36) u60 60),(R Z4074 u91 91)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4680,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z936,(R (R (R Z5451 u60 60) u91 91) u124 124),Z936,Z936⟩,⟨(R (R (R u103 Z2025 103) u104 104) u111 111),(R (R Z7672 u24 24) u88 88),(R (R (R u103 Z2025 103) u104 104) u111 111),(R (R (R u103 Z2025 103) u104 104) u111 111)⟩,Z2992⟩,⟨⟨(R u65 Z227 65),(R Z4872 u102 102),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1147 u88 88),(R (R Z5676 u91 91) u102 102),(R Z1147 u88 88),(R Z1147 u88 88)⟩,Z2243,Z3458⟩,⟨⟨Z471,Z5083,Z471,Z471⟩,⟨Z1427,(R (R Z6828 u24 24) u88 88),Z1427,Z1427⟩,(R u113 Z2511 113),Z3758⟩,⟨⟨(R Z588 u16 16),Z5236,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R (R (R Z7424 u16 16) u24 24) u80 80) u88 88),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,(R Z2731 u125 125),Z4167⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4755,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z998,Z5510,Z998,Z998⟩,⟨(R u109 Z2128 109),Z7781,(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R u62 (R Z3181 u61 61) 62)⟩,⟨⟨Z285,Z4924,Z285,Z285⟩,⟨(R u29 Z1255 29),Z5733,(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u45 Z2299 45),Z3542⟩,⟨⟨Z497,Z5122,Z497,Z497⟩,⟨(R u29 Z1477 29),(R (R Z7071 u16 16) u80 80),(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u49 Z2529 49),Z3823⟩,⟨⟨Z671,(R (R Z5265 u60 60) u124 124),Z671,Z671⟩,⟨(R Z1736 u36 36),(R (R Z7443 u16 16) u80 80),(R Z1736 u36 36),(R Z1736 u36 36)⟩,Z2787,(R Z4322 u91 91)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4784,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1039,(R Z5555 u102 102),Z1039,Z1039⟩,Z2177,(R u127 Z3298 127)⟩,⟨⟨Z331,(R (R Z4976 u60 60) u124 124),Z331,Z331⟩,⟨Z1332,Z5838,Z1332,Z1332⟩,(R u62 (R u45 Z2337 45) 62),Z3617⟩,⟨⟨Z518,Z5174,Z518,Z518⟩,⟨(R u29 Z1508 29),(R (R Z7232 u24 24) u88 88),(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u49 Z2579 49),Z3980⟩,⟨⟨(R Z750 u13 13),Z5322,(R Z750 u13 13),(R Z750 u13 13)⟩,⟨(R u103 Z1809 103),(R (R Z7482 u16 16) u80 80),(R u103 Z1809 103),(R u103 Z1809 103)⟩,Z2840,Z4442⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4608 u102 102),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z921,(R (R Z5409 u60 60) u124 124),Z921,Z921⟩,⟨(R u109 Z1917 109),Z7624,(R u109 Z1917 109),(R u109 Z1917 109)⟩,(R u49 Z2913 49)⟩,⟨⟨(R u100 Z180 100),(R Z4838 u91 91),(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z1120,Z5633,Z1120,Z1120⟩,Z2214,Z3372⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),(R (R Z5048 u60 60) u124 124),(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1383,(R (R Z6790 u16 16) u80 80),Z1383,Z1383⟩,(R u49 Z2490 49),Z3710⟩,⟨⟨(R Z564 u91 91),Z5217,(R Z564 u91 91),(R Z564 u91 91)⟩,⟨(R u93 Z1593 93),(R (R Z7340 u24 24) u88 88),(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u100 Z2660 100),Z4108⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4698 u60 60) u124 124),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z968,Z5460,Z968,Z968⟩,⟨(R u40 Z2044 40),(R (R Z7677 u24 24) u88 88),(R u40 Z2044 40),(R u40 Z2044 40)⟩,(R Z2997 u126 126)⟩,⟨⟨Z247,(R (R Z4886 u60 60) u124 124),Z247,Z247⟩,⟨(R Z1169 u24 24),(R (R (R Z5690 u60 60) u91 91) u124 124),(R Z1169 u24 24),(R Z1169 u24 24)⟩,Z2269,Z3464⟩,⟨⟨Z478,(R Z5093 u102 102),Z478,Z478⟩,⟨Z1453,(R (R Z6886 u16 16) u80 80),Z1453,Z1453⟩,(R u113 Z2515 113),Z3763⟩,⟨⟨Z599,Z5243,Z599,Z599⟩,⟨(R (R Z1657 u80 80) u88 88),(R (R (R (R Z7429 u16 16) u24 24) u80 80) u88 88),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,(R u62 Z2748 62),(R (R Z4178 u60 60) u124 124)⟩⟩,⟨⟨⟨Z88,Z4764,Z88,Z88⟩,⟨Z1009,(R Z5521 u91 91),Z1009,Z1009⟩,Z2151,(R u127 Z3244 127)⟩,⟨⟨(R Z295 u102 102),Z4932,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u93 Z1287 93),Z5739,(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R u109 Z2314 109),Z3566⟩,⟨⟨Z501,(R Z5133 u91 91),Z501,Z501⟩,⟨(R u93 Z1486 93),(R (R Z7188 u16 16) u80 80),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u113 Z2550 113),Z3854⟩,⟨⟨(R Z696 u13 13),(R Z5281 u102 102),(R Z696 u13 13),(R Z696 u13 13)⟩,⟨(R Z1763 u102 102),(R (R Z7450 u16 16) u80 80),(R Z1763 u102 102),(R Z1763 u102 102)⟩,(R u103 Z2816 103),Z4355⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4795,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u29 Z1044 29),(R (R Z5574 u60 60) u124 124),(R u29 Z1044 29),(R u29 Z1044 29)⟩,Z2181,(R (R Z3316 u124 124) u126 126)⟩,⟨⟨(R u103 Z335 103),(R Z4997 u91 91),(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1348,(R (R Z5854 u60 60) u124 124),Z1348,Z1348⟩,(R u109 Z2359 109),Z3632⟩,⟨⟨Z530,Z5183,Z530,Z530⟩,⟨(R u93 Z1528 93),Z7243,(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u49 Z2590 49),(R Z4002 u91 91)⟩,⟨⟨(R (R (R Z774 u77 77) u80 80) u111 111),(R (R Z5337 u60 60) u124 124),(R (R (R Z774 u77 77) u80 80) u111 111),(R (R (R Z774 u77 77) u80 80) u111 111)⟩,⟨(R u100 Z1852 100),(R (R Z7501 u24 24) u88 88),(R u100 Z1852 100),(R u100 Z1852 100)⟩,(R u40 Z2848 40),(R (R Z4459 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4651,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z926,(R (R Z5428 u60 60) u124 124),Z926,Z926⟩,⟨(R u40 Z1937 40),(R (R Z7638 u24 24) u88 88),(R u40 Z1937 40),(R u40 Z1937 40)⟩,(R u113 Z2934 113)⟩,⟨⟨Z184,(R Z4845 u91 91),Z184,Z184⟩,⟨Z1131,(R (R Z5647 u60 60) u124 124),Z1131,Z1131⟩,Z2229,Z3417⟩,⟨⟨(R u65 Z434 65),Z5062,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1414,(R (R Z6806 u24 24) u88 88),Z1414,Z1414⟩,(R u49 Z2499 49),Z3719⟩,⟨⟨Z569,(R Z5223 u91 91),Z569,Z569⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R Z7408 u16 16) u80 80),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,(R u100 Z2670 100),Z4124⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4711 u60 60) u124 124),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z985,(R (R (R Z5478 u60 60) u102 102) u124 124),Z985,Z985⟩,⟨(R u40 (R (R Z2051 u36 36) u39 39) 40),(R (R Z7684 u24 24) u88 88),(R u40 (R (R Z2051 u36 36) u39 39) 40),(R u40 (R (R Z2051 u36 36) u39 39) 40)⟩,(R (R Z3021 u60 60) u63 63)⟩,⟨⟨Z263,Z4904,Z263,Z263⟩,⟨Z1190,(R Z5698 u91 91),Z1190,Z1190⟩,Z2275,Z3495⟩,⟨⟨Z485,(R (R Z5099 u60 60) u124 124),Z485,Z485⟩,⟨(R (R Z1463 u91 91) u124 124),(R (R Z6936 u16 16) u80 80),(R (R Z1463 u91 91) u124 124),(R (R Z1463 u91 91) u124 124)⟩,(R u113 Z2519 113),Z3793⟩,⟨⟨Z607,(R Z5251 u91 91),Z607,Z607⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R (R Z7433 u16 16) u24 24) u80 80) u88 88),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,Z2757,Z4210⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4770,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1025,(R (R (R Z5529 u60 60) u91 91) u124 124),Z1025,Z1025⟩,Z2158,(R u127 (R (R Z3260 u111 111) u125 125) 127)⟩,⟨⟨(R Z299 u102 102),(R (R Z4949 u60 60) u124 124),(R Z299 u102 102),(R Z299 u102 102)⟩,⟨Z1316,(R (R Z5747 u60 60) u124 124),Z1316,Z1316⟩,Z2329,Z3589⟩,⟨⟨Z505,(R (R Z5145 u60 60) u124 124),Z505,Z505⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R Z7193 u16 16) u80 80),(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R u93 (R Z1499 u77 77) 93) u125 125)⟩,(R u113 Z2554 113),Z3873⟩,⟨⟨(R (R Z720 u77 77) u80 80),(R (R Z5295 u60 60) u124 124),(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,⟨(R (R Z1788 u36 36) u39 39),(R (R Z7468 u16 16) u80 80),(R (R Z1788 u36 36) u39 39),(R (R Z1788 u36 36) u39 39)⟩,(R u127 (R u103 Z2821 103) 127),Z4378⟩⟩,⟨⟨⟨Z158,(R Z4804 u102 102),Z158,Z158⟩,⟨(R u93 Z1076 93),(R (R Z5589 u91 91) u102 102),(R u93 Z1076 93),(R u93 Z1076 93)⟩,Z2185,Z3323⟩,⟨⟨(R u103 Z344 103),Z5007,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1355,(R (R Z6733 u16 16) u80 80),Z1355,Z1355⟩,(R u45 Z2386 45),Z3642⟩,⟨⟨Z539,Z5194,Z539,Z539⟩,⟨(R u93 Z1534 93),(R (R (R (R Z7295 u16 16) u24 24) u80 80) u88 88),(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u113 Z2604 113),Z4032⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5358 u91 91),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u100 Z1859 100),(R (R Z7509 u24 24) u88 88),(R u100 Z1859 100),(R u100 Z1859 100)⟩,Z2867,(R (R (R Z4503 u60 60) u91 91) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4543 u60 60) u124 124),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z5370 u60 60) u124 124),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R u100 Z1867 100) u104 104),(R (R Z7568 u24 24) u88 88),(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,(R Z2888 u88 88)⟩,⟨⟨(R Z167 u36 36),Z4821,(R Z167 u36 36),(R Z167 u36 36)⟩,⟨Z1095,Z5603,Z1095,Z1095⟩,Z2193,Z3339⟩,⟨⟨(R u40 Z357 40),(R (R (R Z5026 u60 60) u102 102) u124 124),(R u40 Z357 40),(R u40 Z357 40)⟩,⟨Z1362,(R (R Z6780 u16 16) u80 80),Z1362,Z1362⟩,(R Z2458 u16 16),Z3665⟩,⟨⟨Z551,(R (R Z5205 u60 60) u124 124),Z551,Z551⟩,⟨(R u29 Z1556 29),(R (R Z7303 u16 16) u80 80),(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u113 Z2616 113),Z4050⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4663 u60 60) u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z932,(R (R Z5440 u60 60) u124 124),Z932,Z932⟩,⟨(R u103 Z2019 103),(R (R Z7651 u24 24) u88 88),(R u103 Z2019 103),(R u103 Z2019 103)⟩,(R u62 Z2964 62)⟩,⟨⟨(R u1 Z195 1),Z4855,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1144 u88 88),(R (R (R Z5660 u60 60) u91 91) u124 124),(R Z1144 u88 88),(R Z1144 u88 88)⟩,(R Z2240 u111 111),Z3454⟩,⟨⟨(R Z455 u77 77),(R (R Z5070 u60 60) u124 124),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1421,(R (R Z6824 u24 24) u88 88),Z1421,Z1421⟩,(R u113 Z2508 113),Z3739⟩,⟨⟨Z580,Z5230,Z580,Z580⟩,⟨(R (R Z1632 u16 16) u24 24),(R (R Z7417 u16 16) u80 80),(R (R Z1632 u16 16) u24 24),(R (R Z1632 u16 16) u24 24)⟩,(R u113 Z2713 113),(R Z4156 u102 102)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4748 u60 60) u124 124),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z992,Z5499,Z992,Z992⟩,⟨(R u109 Z2116 109),Z7713,(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R u62 Z3171 62)⟩,⟨⟨Z276,Z4921,Z276,Z276⟩,⟨(R Z1198 u88 88),(R Z5721 u102 102),(R Z1198 u88 88),(R Z1198 u88 88)⟩,(R u100 Z2286 100),Z3531⟩,⟨⟨Z492,Z5111,Z492,Z492⟩,⟨(R u29 Z1470 29),(R (R Z6976 u24 24) u88 88),(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R u49 Z2526 49),Z3810⟩,⟨⟨Z615,Z5262,Z615,Z615⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z7439 u16 16) u80 80),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R (R Z2784 u102 102) u126 126),(R (R Z4242 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4777,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1036 u88 88),(R (R Z5539 u60 60) u124 124),(R Z1036 u88 88),(R Z1036 u88 88)⟩,Z2171,(R u62 Z3279 62)⟩,⟨⟨Z328,Z4968,Z328,Z328⟩,⟨Z1328,(R Z5807 u102 102),Z1328,Z1328⟩,(R u45 Z2334 45),Z3614⟩,⟨⟨Z510,(R (R (R Z5162 u60 60) u102 102) u124 124),Z510,Z510⟩,⟨(R u29 Z1505 29),(R (R Z7201 u16 16) u80 80),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u49 Z2576 49),Z3878⟩,⟨⟨(R (R Z746 u13 13) u16 16),(R (R Z5304 u60 60) u124 124),(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R u103 (R u100 Z1798 100) 103),(R (R Z7473 u16 16) u80 80),(R u103 (R u100 Z1798 100) 103),(R u103 (R u100 Z1798 100) 103)⟩,(R u127 (R u103 Z2830 103) 127),(R Z4422 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4602 u102 102),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z907,Z5404,Z907,Z907⟩,⟨(R Z1894 u39 39),(R (R Z7575 u24 24) u88 88),(R Z1894 u39 39),(R Z1894 u39 39)⟩,(R (R Z2892 u88 88) u104 104)⟩,⟨⟨(R u100 Z177 100),Z4833,(R u100 Z177 100),(R u100 Z177 100)⟩,⟨(R Z1117 u24 24),(R Z5620 u102 102),(R Z1117 u24 24),(R Z1117 u24 24)⟩,Z2211,Z3355⟩,⟨⟨Z380,Z5043,Z380,Z380⟩,⟨Z1380,(R (R Z6787 u16 16) u80 80),Z1380,Z1380⟩,(R (R Z2484 u80 80) u111 111),Z3691⟩,⟨⟨(R Z561 u91 91),(R Z5213 u102 102),(R Z561 u91 91),(R Z561 u91 91)⟩,⟨(R u93 Z1581 93),(R (R Z7332 u24 24) u88 88),(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R Z2651 u36 36),Z4078⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4682 u60 60) u124 124),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z941,(R Z5455 u102 102),Z941,Z941⟩,⟨(R (R (R u103 Z2027 103) u104 104) u111 111),(R (R Z7673 u24 24) u88 88),(R (R (R u103 Z2027 103) u104 104) u111 111),(R (R (R u103 Z2027 103) u104 104) u111 111)⟩,(R (R Z2993 u124 124) u126 126)⟩,⟨⟨(R u65 Z232 65),(R (R (R Z4873 u60 60) u102 102) u124 124),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1148,(R (R (R (R Z5677 u60 60) u91 91) u102 102) u124 124),Z1148,Z1148⟩,Z2246,Z3460⟩,⟨⟨Z472,(R (R Z5085 u60 60) u124 124),Z472,Z472⟩,⟨Z1430,Z6832,Z1430,Z1430⟩,(R u113 Z2512 113),Z3759⟩,⟨⟨(R Z590 u16 16),(R Z5238 u102 102),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R Z1654 u88 88),(R (R (R (R Z7425 u16 16) u24 24) u80 80) u88 88),(R Z1654 u88 88),(R Z1654 u88 88)⟩,Z2734,Z4168⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4756 u91 91),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z999,Z5516,Z999,Z999⟩,⟨Z2133,Z7824,Z2133,Z2133⟩,(R u62 (R Z3182 u61 61) 62)⟩,⟨⟨Z287,(R Z4925 u91 91),Z287,Z287⟩,⟨(R u29 Z1266 29),Z5734,(R u29 Z1266 29),(R u29 Z1266 29)⟩,(R u45 Z2302 45),Z3559⟩,⟨⟨Z498,Z5123,Z498,Z498⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R Z7075 u16 16) u80 80),(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,(R u49 Z2531 49),Z3824⟩,⟨⟨(R (R Z693 u13 13) u16 16),(R Z5278 u102 102),(R (R Z693 u13 13) u16 16),(R (R Z693 u13 13) u16 16)⟩,⟨(R u100 Z1752 100),(R (R Z7446 u16 16) u80 80),(R u100 Z1752 100),(R u100 Z1752 100)⟩,(R (R Z2808 u39 39) u63 63),Z4326⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4785,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1040 u88 88),(R (R (R Z5556 u60 60) u102 102) u124 124),(R Z1040 u88 88),(R Z1040 u88 88)⟩,Z2178,(R u127 Z3299 127)⟩,⟨⟨Z332,Z4986,Z332,Z332⟩,⟨Z1335,(R (R Z5840 u60 60) u124 124),Z1335,Z1335⟩,(R u45 Z2338 45),Z3618⟩,⟨⟨Z519,(R (R Z5175 u60 60) u124 124),Z519,Z519⟩,⟨(R u62 (R u29 Z1509 29) 62),(R (R Z7233 u24 24) u88 88),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,(R u49 Z2586 49),Z3990⟩,⟨⟨(R (R Z771 u77 77) u80 80),Z5323,(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,⟨(R u100 Z1846 100),(R (R Z7483 u16 16) u80 80),(R u100 Z1846 100),(R u100 Z1846 100)⟩,Z2841,Z4452⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z4610 u60 60) u102 102) u124 124),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z922,(R (R Z5412 u60 60) u124 124),Z922,Z922⟩,⟨(R u40 Z1925 40),(R (R Z7633 u24 24) u88 88),(R u40 Z1925 40),(R u40 Z1925 40)⟩,(R u113 Z2921 113)⟩,⟨⟨Z181,(R (R Z4840 u91 91) u102 102),Z181,Z181⟩,⟨(R Z1121 u24 24),(R (R Z5635 u60 60) u124 124),(R Z1121 u24 24),(R Z1121 u24 24)⟩,Z2217,Z3393⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),(R (R Z5051 u60 60) u124 124),(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨Z1384,(R (R Z6792 u16 16) u80 80),Z1384,Z1384⟩,(R u49 Z2493 49),Z3715⟩,⟨⟨Z565,Z5218,Z565,Z565⟩,⟨(R u127 (R u93 Z1594 93) 127),(R (R Z7342 u24 24) u88 88),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,(R u100 Z2664 100),(R (R Z4110 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4699 u60 60) u124 124),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z969,(R (R Z5461 u60 60) u124 124),Z969,Z969⟩,⟨(R u40 Z2045 40),(R (R Z7679 u24 24) u88 88),(R u40 Z2045 40),(R u40 Z2045 40)⟩,(R (R Z2998 u124 124) u126 126)⟩,⟨⟨Z249,(R (R Z4891 u60 60) u124 124),Z249,Z249⟩,⟨(R Z1170 u24 24),(R Z5693 u91 91),(R Z1170 u24 24),(R Z1170 u24 24)⟩,(R u100 Z2270 100),Z3465⟩,⟨⟨Z480,Z5096,Z480,Z480⟩,⟨Z1456,(R (R Z6902 u16 16) u80 80),Z1456,Z1456⟩,(R u113 Z2516 113),Z3764⟩,⟨⟨Z601,(R (R Z5244 u60 60) u124 124),Z601,Z601⟩,⟨(R (R Z1658 u80 80) u88 88),(R (R (R (R Z7430 u16 16) u24 24) u80 80) u88 88),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,(R u62 Z2749 62),(R (R Z4179 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4765 u60 60) u124 124),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1017,(R Z5526 u91 91),Z1017,Z1017⟩,Z2152,(R u127 Z3246 127)⟩,⟨⟨(R Z296 u102 102),Z4933,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R Z1304 u91 91),(R (R Z5740 u60 60) u124 124),(R Z1304 u91 91),(R Z1304 u91 91)⟩,(R u109 Z2315 109),Z3572⟩,⟨⟨Z502,(R (R (R Z5135 u60 60) u91 91) u124 124),Z502,Z502⟩,⟨(R u93 Z1489 93),(R (R (R (R Z7190 u16 16) u24 24) u80 80) u88 88),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u113 Z2551 113),Z3861⟩,⟨⟨Z714,(R (R (R Z5282 u60 60) u102 102) u124 124),Z714,Z714⟩,⟨Z1765,(R (R Z7452 u16 16) u80 80),Z1765,Z1765⟩,(R u127 Z2818 127),(R (R Z4358 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4796 u60 60) u124 124),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u29 Z1057 29),Z5577,(R u29 Z1057 29),(R u29 Z1057 29)⟩,Z2182,Z3317⟩,⟨⟨(R u103 Z336 103),(R (R (R Z4999 u60 60) u91 91) u124 124),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1352,(R (R Z5857 u60 60) u124 124),Z1352,Z1352⟩,(R u109 Z2362 109),Z3633⟩,⟨⟨Z531,(R (R Z5184 u60 60) u124 124),Z531,Z531⟩,⟨(R u93 Z1529 93),Z7245,(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R u49 Z2591 49),(R Z4016 u102 102)⟩,⟨⟨(R (R Z776 u77 77) u111 111),Z5347,(R (R Z776 u77 77) u111 111),(R (R Z776 u77 77) u111 111)⟩,⟨(R u100 Z1853 100),(R (R Z7505 u24 24) u88 88),(R u100 Z1853 100),(R u100 Z1853 100)⟩,(R u40 Z2852 40),(R Z4470 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4656,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z927,Z5432,Z927,Z927⟩,⟨(R u40 Z1940 40),(R (R Z7639 u24 24) u88 88),(R u40 Z1940 40),(R u40 Z1940 40)⟩,(R u113 Z2939 113)⟩,⟨⟨(R u100 Z185 100),(R (R (R Z4846 u60 60) u91 91) u124 124),(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z1139,(R (R Z5654 u91 91) u102 102),Z1139,Z1139⟩,Z2235,Z3427⟩,⟨⟨(R u65 Z440 65),(R Z5064 u102 102),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1415,(R (R Z6818 u24 24) u88 88),Z1415,Z1415⟩,(R u49 Z2502 49),Z3724⟩,⟨⟨Z573,Z5224,Z573,Z573⟩,⟨(R Z1628 u24 24),(R (R Z7410 u16 16) u80 80),(R Z1628 u24 24),(R Z1628 u24 24)⟩,(R u100 Z2673 100),Z4138⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4712 u60 60) u124 124),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z986 u91 91),Z5489,(R Z986 u91 91),(R Z986 u91 91)⟩,⟨(R u40 (R (R Z2053 u36 36) u39 39) 40),(R (R Z7686 u24 24) u88 88),(R u40 (R (R Z2053 u36 36) u39 39) 40),(R u40 (R (R Z2053 u36 36) u39 39) 40)⟩,(R u127 Z3037 127)⟩,⟨⟨Z266,Z4907,Z266,Z266⟩,⟨Z1193,(R (R (R Z5699 u60 60) u91 91) u124 124),Z1193,Z1193⟩,(R u100 Z2277 100),Z3498⟩,⟨⟨Z486,(R Z5103 u91 91),Z486,Z486⟩,⟨(R (R Z1464 u91 91) u124 124),(R (R Z6939 u16 16) u80 80),(R (R Z1464 u91 91) u124 124),(R (R Z1464 u91 91) u124 124)⟩,(R u113 Z2521 113),Z3794⟩,⟨⟨Z611,(R Z5253 u91 91),Z611,Z611⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z7434 u16 16) u80 80),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z2764,(R Z4219 u102 102)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4771,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1029,(R Z5533 u102 102),Z1029,Z1029⟩,Z2159,(R u127 (R (R Z3261 u111 111) u125 125) 127)⟩,⟨⟨Z300,(R Z4954 u91 91),Z300,Z300⟩,⟨Z1317,(R Z5797 u102 102),Z1317,Z1317⟩,(R u45 Z2330 45),Z3591⟩,⟨⟨Z506,(R Z5158 u102 102),Z506,Z506⟩,⟨(R u29 Z1501 29),(R (R Z7195 u16 16) u80 80),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u113 Z2555 113),Z3874⟩,⟨⟨(R (R Z721 u77 77) u80 80),Z5298,(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,⟨(R Z1789 u36 36),(R (R Z7469 u16 16) u80 80),(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R u127 Z2822 127),(R Z4386 u102 102)⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4806,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u93 Z1077 93),(R Z5593 u91 91),(R u93 Z1077 93),(R u93 Z1077 93)⟩,Z2186,Z3325⟩,⟨⟨(R u103 Z345 103),(R (R Z5009 u60 60) u124 124),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1356,(R (R Z6749 u16 16) u80 80),Z1356,Z1356⟩,(R u45 Z2395 45),Z3644⟩,⟨⟨Z542,(R Z5196 u91 91),Z542,Z542⟩,⟨(R Z1552 u126 126),(R (R Z7296 u16 16) u80 80),(R Z1552 u126 126),(R Z1552 u126 126)⟩,(R u113 Z2605 113),Z4036⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R (R Z5360 u60 60) u91 91) u124 124),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u100 Z1860 100),(R (R Z7511 u24 24) u88 88),(R u100 Z1860 100),(R u100 Z1860 100)⟩,Z2868,Z4527⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25730 ok25730)
