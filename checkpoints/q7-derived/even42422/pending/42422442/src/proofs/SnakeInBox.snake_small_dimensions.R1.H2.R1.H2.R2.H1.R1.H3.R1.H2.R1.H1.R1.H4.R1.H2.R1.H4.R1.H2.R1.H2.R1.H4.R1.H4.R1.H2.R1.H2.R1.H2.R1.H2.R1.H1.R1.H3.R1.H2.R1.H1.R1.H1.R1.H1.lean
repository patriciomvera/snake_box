import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s34880 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3408201) (lf 9002839860469435924516) (lf 90117)) (node (lf 6509797393) (lf 963853888913047576) (lf 6509797393) (lf 6509797393)) (node (lf 1614019) (lf 698139315229851656) (lf 1614019) (lf 1614019)) (node (lf 15906676901) (lf 9002758780282980319240) (lf 15906676901) (lf 15906676901))) (node (node (lf 79791760533807327459983364) (lf 3539325) (lf 8781623047872106397734) (lf 79791760533807327459983364)) (node (lf 15772016811) (lf 11677532206) (lf 15772016811) (lf 15772016811)) (node (lf 130305886871749) (lf 1130531059751780372) (lf 130305886871749) (lf 130305886871749)) (node (lf 16175194343) (lf 738667310071709708) (lf 16175194343) (lf 16175194343))) (node (node (lf 9346855575561) (lf 98966986260532) (lf 9002902921859335503928) (lf 9346855575561)) (node (lf 12282388627) (lf 7527055302971760164908) (lf 12282388627) (lf 12282388627)) (node (lf 122610110881991) (lf 138001997414448) (lf 122610110881991) (lf 122610110881991)) (node (lf 140204310192311) (lf 8560172033800502018062) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 100615582834823) (lf 810727102059282448) (lf 9003056051943247773766) (lf 100615582834823)) (node (lf 4362543129) (lf 1080962874937835572) (lf 4362543129) (lf 4362543129)) (node (lf 6510321741) (lf 17181139024) (lf 6510321741) (lf 6510321741)) (node (lf 3547567) (lf 1153011674626949142) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1335435) (lf 3424599) (lf 1044925280483409956) (lf 1335435)) (node (lf 3557138469) (lf 7527046286976412385308) (lf 3557138469) (lf 3557138469)) (node (lf 12027664485213765386246) (lf 1130522262853320712) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 15638257831) (lf 1153022668803866632) (lf 15638257831) (lf 15638257831))) (node (node (lf 13624270987) (lf 107212048400400) (lf 107757508788272) (lf 13624270987)) (node (lf 103915460010125) (lf 12080611380) (lf 103915460010125) (lf 103915460010125)) (node (lf 16040648847) (lf 747687708499165220) (lf 16040648847) (lf 16040648847)) (node (lf 62129856913489) (lf 1153022669072302092) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 3288473609) (lf 131952334995528) (lf 9076843020541638803512) (lf 3288473609)) (node (lf 101716973625493) (lf 918828887084433452) (lf 101716973625493) (lf 101716973625493)) (node (lf 53332287348821) (lf 882806692436803640) (lf 53332287348821) (lf 53332287348821)) (node (lf 7047159865) (lf 1153003977911222292) (lf 7047159865) (lf 7047159865))) (node (node (lf 3825410071) (lf 79170474934288) (lf 1108013059601662032) (lf 3825410071)) (node (lf 94905178124558540946620442) (lf 8265105215404137693238) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 15101321431) (lf 1108015261108060268) (lf 15101321431) (lf 15101321431)) (node (lf 3211543) (lf 882787995705966614) (lf 3211543) (lf 3211543)))) (node (node (node (lf 10000375941) (lf 3309923) (lf 828753594659766310) (lf 10000375941)) (node (lf 1035927981531652258) (lf 918820090991345692) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 48933166964745) (lf 85221546786828) (lf 48933166964745) (lf 48933166964745)) (node (lf 16108036326) (lf 9076689871766028861448) (lf 16108036326) (lf 16108036326))) (node (node (lf 95118293049483) (lf 1597504) (lf 130849266335792) (lf 95118293049483)) (node (lf 91276186993368266130636814) (lf 16107044928) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 62127843385361) (lf 1130531060825522212) (lf 62127843385361) (lf 62127843385361)) (node (lf 132507124990184) (lf 9002983962463372509196) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 14161207443) (lf 85771570872336) (lf 1062957271447371844) (lf 14161207443)) (node (lf 101717107957927) (lf 1080959575597252654) (lf 101717107957927) (lf 101717107957927)) (node (lf 5973286937) (lf 972885282054144068) (lf 5973286937) (lf 5973286937)) (node (lf 2089087) (lf 7305793440084505690132) (lf 2089087) (lf 2089087))) (node (node (lf 101715094462613) (lf 95667712540696) (lf 1153055659521900632) (lf 101715094462613)) (node (lf 9224227824150015983770) (lf 1008923970718318656) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 140752589668568) (lf 1152999579059339272) (lf 140752589668568) (lf 140752589668568)) (node (lf 3506473) (lf 1153040261929697302) (lf 3506473) (lf 3506473)))) (node (node (node (lf 4764917767) (lf 3506545) (lf 7969876236634862157862) (lf 4764917767)) (node (lf 7046832165) (lf 9371909845535072895004) (lf 7046832165) (lf 7046832165)) (node (lf 13758980235) (lf 85221681004558) (lf 13758980235) (lf 13758980235)) (node (lf 132507057823917) (lf 9076842994153359736840) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 7527046286980775231620) (lf 1335420) (lf 1108015258624950320) (lf 7527046286980775231620)) (node (lf 62126769446959) (lf 14362001492) (lf 62126769446959) (lf 62126769446959)) (node (lf 102762974726248130400632900) (lf 137999850012710) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 68727329169461) (lf 7969732108252646506510) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 99516071190661) (lf 9664692240) (lf 1153051260133146692) (lf 99516071190661)) (node (lf 1515577) (lf 98961684168756) (lf 1515577) (lf 1515577)) (node (lf 1810643) (lf 1130522267014070342) (lf 1810643) (lf 1810643)) (node (lf 17249059056) (lf 1153040261795479572) (lf 17249059056) (lf 17249059056))) (node (node (lf 1286299) (lf 810731500105793560) (lf 1286299) (lf 1286299)) (node (lf 4362592311) (lf 963882476215369804) (lf 4362592311) (lf 4362592311)) (node (lf 1990851) (lf 738665108900970504) (lf 1990851) (lf 1990851)) (node (lf 3473729) (lf 1153012775078117412) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 286739) (lf 3457357) (lf 7969876235535350530084) (lf 286739)) (node (lf 6510092313) (lf 95667980976156) (lf 6510092313) (lf 6510092313)) (node (lf 1613893) (lf 747682759421771784) (lf 1613893) (lf 1613893)) (node (lf 9003074085041038983332) (lf 891787497708060680) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 684626317392527492) (lf 3441023) (lf 9076843010646034153510) (lf 684626317392527492)) (node (lf 26941055082509) (lf 123156980039726) (lf 26941055082509) (lf 26941055082509)) (node (lf 130305886822541) (lf 1107970730417373204) (lf 130305886822541) (lf 130305886822541)) (node (lf 16175194287) (lf 7231871351402665394188) (lf 16175194287) (lf 16175194287))) (node (node (lf 1140973577) (lf 1144014371850010678) (lf 1044936275599687736) (lf 1140973577)) (node (lf 1482805) (lf 7527082324569524437036) (lf 1482805) (lf 1482805)) (node (lf 135804250415255) (lf 138003205521456) (lf 135804250415255) (lf 135804250415255)) (node (lf 1144050111280234678) (lf 972855590743834638) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 118209782145159) (lf 8264952072126085890064) (lf 9076861042636729712710) (lf 118209782145159)) (node (lf 12416630964) (lf 100061195796534) (lf 12416630964) (lf 12416630964)) (node (lf 8389369941) (lf 1098997064119549979) (lf 8389369941) (lf 8389369941)) (node (lf 3326217) (lf 7969741119849947774998) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1089541) (lf 3440987) (lf 1107975676206120996) (lf 1089541)) (node (lf 125906229436549) (lf 6715398554930970476572) (lf 125906229436549) (lf 125906229436549)) (node (lf 15503909063) (lf 1130533257969762312) (lf 15503909063) (lf 15503909063)) (node (lf 16577781959) (lf 8560172030501967134728) (lf 16577781959) (lf 16577781959))) (node (node (lf 24740957921293) (lf 13087506460) (lf 1098986069003108400) (lf 24740957921293)) (node (lf 846771849111306380) (lf 112162400469046) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 130855441318030) (lf 90168208261156) (lf 130855441318030) (lf 130855441318030)) (node (lf 62129722695729) (lf 8560172032700990390284) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 79724190736521) (lf 112163273277516) (lf 9076897063737167347768) (lf 79724190736521)) (node (lf 6936804533563976614036) (lf 8265060173910305767468) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 6510288983) (lf 101165472284728) (lf 6510288983) (lf 6510288983)) (node (lf 1693418338057388088) (lf 738671708118220820) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 48932092846103) (lf 8855355968876922372112) (lf 1108015258624950352) (lf 48932092846103)) (node (lf 1548443) (lf 1144014369366966326) (lf 1548443) (lf 1548443)) (node (lf 17114587351) (lf 140754334695542) (lf 17114587351) (lf 17114587351)) (node (lf 3490077) (lf 9076680872263355498518) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13221666949) (lf 3309933) (lf 1044926379994775590) (lf 13221666949)) (node (lf 3288653861) (lf 1080949679992602652) (lf 3288653861) (lf 3288653861)) (node (lf 44535120437257) (lf 1130511268005314572) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906726059) (lf 1062924286098538504) (lf 15906726059) (lf 15906726059))) (node (node (lf 112709673787525) (lf 1597512) (lf 1044953867785797680) (lf 112709673787525)) (node (lf 1071952929991475342) (lf 688200) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 12396716473473078722576) (lf 1130534359360454692) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 7986913395) (lf 9003074034455920082956) (lf 7986913395) (lf 7986913395))) (node (node (lf 46731190509587) (lf 7526974222785304559632) (lf 140750642348100) (lf 46731190509587)) (node (lf 135802102669479) (lf 8265060175009817395246) (lf 135802102669479) (lf 135802102669479)) (node (lf 123159866687640) (lf 1062957274601717828) (lf 123159866687640) (lf 123159866687640)) (node (lf 141304358953199) (lf 9002893894868871446548) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 119309428007063) (lf 10201137176) (lf 1153051262549065832) (lf 119309428007063)) (node (lf 8389140541) (lf 123153624596544) (lf 8389140541) (lf 8389140541)) (node (lf 1892581) (lf 8707529810309797806088) (lf 1892581) (lf 1892581)) (node (lf 3506477) (lf 9076861016248450646038) (lf 3506477) (lf 3506477)))) (node (node (node (lf 11208302727) (lf 3424633) (lf 1153029267886997542) (lf 11208302727)) (node (lf 3825606665) (lf 11543248940) (lf 3825606665) (lf 3825606665)) (node (lf 44535388921925) (lf 698140415546802196) (lf 44535388921925) (lf 44535388921925)) (node (lf 1080994218402152620) (lf 1153055654153191432) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 1215980696489771014) (lf 17047249022) (lf 7305793459875714990136) (lf 1215980696489771014)) (node (lf 7583703085) (lf 17046683732) (lf 7583703085) (lf 7583703085)) (node (lf 102762974726248130400518164) (lf 1062940781927301158) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 134706416615604) (lf 9076536752677232869390) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 810731505810817156) (lf 774698305040252944) (lf 972886377069412422) (lf 810731505810817156)) (node (lf 4362543159) (lf 98964368523316) (lf 4362543159) (lf 4362543159)) (node (lf 1827027) (lf 140754334302278) (lf 1827027) (lf 1827027)) (node (lf 17248944352) (lf 9003074038853966594068) (lf 17248944352) (lf 17248944352))) (node (node (lf 1946329101) (lf 819738699360550936) (lf 1946329101) (lf 1946329101)) (node (lf 8523341879) (lf 8855446073854818779212) (lf 8523341879) (lf 8523341879)) (node (lf 7047258181) (lf 738665111048454152) (lf 7047258181) (lf 7047258181)) (node (lf 3178821) (lf 90165322580004) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1204357) (lf 3211601) (lf 891802891542118436) (lf 1204357)) (node (lf 1297089473536000016) (lf 10469572636) (lf 1297089473536000016) (lf 1297089473536000016)) (node (lf 97926681115941660810297348) (lf 828747552714588168) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7449927751) (lf 1098953083654111240) (lf 7449927751) (lf 7449927751))) (node (node (lf 83572548509828) (lf 10939924496) (lf 101160438923312) (lf 83572548509828)) (node (lf 90671650296583557193433100) (lf 100067638165556) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1062962225558880396) (lf 137998776008726) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 17114718439) (lf 76971183046668) (lf 17114718439) (lf 17114718439))) (node (node (lf 5435957263) (lf 139648916504640) (lf 1107986671322398776) (lf 5435957263)) (node (lf 64324987297813) (lf 7527091331768779194412) (lf 64324987297813) (lf 64324987297813)) (node (lf 135804116066455) (lf 138004547862576) (lf 135804116066455) (lf 135804116066455)) (node (lf 7986913369) (lf 1098956382189256718) (lf 7986913369) (lf 7986913369))) (node (node (lf 963870386017198214) (lf 8264961079325340647440) (lf 1062968266563715152) (lf 963870386017198214)) (node (lf 12416614552) (lf 1008906378532159542) (lf 12416614552) (lf 12416614552)) (node (lf 15101305037) (lf 1071984265065775208) (lf 15101305037) (lf 15101305037)) (node (lf 3162383) (lf 1044917583901753366) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1409392645) (lf 3440993) (lf 8781623046772594769956) (lf 1409392645)) (node (lf 1026919682161262724) (lf 810733700471226396) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 44535120453701) (lf 140747891343368) (lf 44535120453701) (lf 44535120453701)) (node (lf 1908841) (lf 9076680864566774104072) (lf 1908841) (lf 1908841))) (node (node (lf 80999653353768227677749252) (lf 11544059948) (lf 1044943972181000240) (lf 80999653353768227677749252)) (node (lf 8707709974640019669132) (lf 131953610063926) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 53331750395977) (lf 882795697320525860) (lf 53331750395977) (lf 53331750395977)) (node (lf 13577312605488510795824) (lf 8707754992490189996044) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 9731948680) (lf 1144031964036055126) (lf 7969885260326791331908) (lf 9731948680)) (node (lf 9002857884217955877012) (lf 1008900880974118956) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 53332287332425) (lf 1130531062167699512) (lf 53332287332425) (lf 53332287332425)) (node (lf 2089211) (lf 747678907372978196) (lf 2089211) (lf 2089211))) (node (node (lf 31337759285257) (lf 1143993478645710864) (lf 140753998102608) (lf 31337759285257)) (node (lf 1564827) (lf 112155823800384) (lf 1564827) (lf 1564827)) (node (lf 6510288977) (lf 630578719991365640) (lf 6510288977) (lf 6510288977)) (node (lf 3277089) (lf 8707754997987748134934) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1006706695) (lf 3244399) (lf 7231952430489609371686) (lf 1006706695)) (node (lf 3825606695) (lf 963856087936204828) (lf 3825606695) (lf 3825606695)) (node (lf 57730333810761) (lf 1044920335097200652) (lf 57730333810761) (lf 57730333810761)) (node (lf 68727060930605) (lf 140746615816200) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 95118293049477) (lf 688195) (lf 1108004263508508720) (lf 95118293049477)) (node (lf 3288719405) (lf 1015880) (lf 3288719405) (lf 3288719405)) (node (lf 14430134419) (lf 91269867372582) (lf 14430134419) (lf 14430134419)) (node (lf 16577880275) (lf 6051207674188580175886) (lf 16577880275) (lf 16577880275))) (node (node (lf 46732801187861) (lf 100065222246416) (lf 9076770969544670511172) (lf 46732801187861)) (node (lf 135802505322663) (lf 1008901982364893230) (lf 135802505322663) (lf 135802505322663)) (node (lf 761939) (lf 1107993268392067099) (lf 761939) (lf 761939)) (node (lf 140204310388927) (lf 8707754996888236507156) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 119309428007049) (lf 123155503644696) (lf 9076870070726705397868) (lf 119309428007049)) (node (lf 4094009373) (lf 1080976068271767624) (lf 4094009373) (lf 4094009373)) (node (lf 1876131) (lf 7231799291609604079624) (lf 1876131) (lf 1876131)) (node (lf 3506485) (lf 6789149506826970382372) (lf 3506485) (lf 3506485)))) (node (node (node (lf 13355835527) (lf 3187075) (lf 9076689888258703278118) (lf 13355835527)) (node (lf 10920940896786177097736) (lf 117659287601196) (lf 10920940896786177097736) (lf 10920940896786177097736)) (node (lf 59928820162573) (lf 85222083657748) (lf 59928820162573) (lf 59928820162573)) (node (lf 1080994217999302828) (lf 6051198665889813790732) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 9731956875) (lf 918841537910636588) (lf 8707746009480191049784) (lf 9731956875)) (node (lf 4362477585) (lf 139652339056726) (lf 4362477585) (lf 4362477585)) (node (lf 65426915254295) (lf 1098969578946330662) (lf 65426915254295) (lf 65426915254295)) (node (lf 8523800631) (lf 882783596853985294) (lf 8523800631) (lf 8523800631))) (node (node (lf 47830433718291) (lf 7895981161854204739600) (lf 1098987168514834502) (lf 47830433718291)) (node (lf 4362543157) (lf 918833285667848244) (lf 4362543157) (lf 4362543157)) (node (lf 1728715) (lf 129752774836304) (lf 1728715) (lf 1728715)) (node (lf 3219847) (lf 738672805482364950) (lf 3219847) (lf 3219847))) (node (node (lf 990878240020267148) (lf 963853888912883736) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 17114325167) (lf 1080981565829988436) (lf 17114325167) (lf 17114325167)) (node (lf 7852564549) (lf 1153011673687425032) (lf 7852564549) (lf 7852564549)) (node (lf 3293509) (lf 1107975676205858852) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1204359) (lf 3391829) (lf 9002902910864219226148) (lf 1204359)) (node (lf 1368227) (lf 123155772080156) (lf 1368227) (lf 1368227)) (node (lf 1026932878448541828) (lf 891797947497889800) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 6912794663) (lf 828737103596027912) (lf 6912794663) (lf 6912794663))) (node (node (lf 9597722763) (lf 79169669324816) (lf 1098979471933243440) (lf 9597722763)) (node (lf 90673421238059478307602444) (lf 12080283700) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 16040681671) (lf 1044920335768289302) (lf 16040681671) (lf 16040681671)) (node (lf 1974385) (lf 140746883989516) (lf 1974385) (lf 1974385))) (node (node (lf 44531361882121) (lf 13086916680) (lf 9002983986652628320312) (lf 44531361882121)) (node (lf 101716973740197) (lf 963864884029161516) (lf 101716973740197) (lf 101716973740197)) (node (lf 9076770979996205891734) (lf 135250333057072) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 7986683961) (lf 8781623034677966864398) (lf 7986683961) (lf 7986683961))) (node (node (lf 13745439023113) (lf 1008885487811166224) (lf 140751984590928) (lf 13745439023113)) (node (lf 516147) (lf 918834387863830582) (lf 516147) (lf 516147)) (node (lf 1826911) (lf 140753058881640) (lf 1826911) (lf 1826911)) (node (lf 3326223) (lf 828744800177422358) (lf 3326223) (lf 3326223)))) (node (node (node (lf 9463472261) (lf 3539297) (lf 9076843009546522525732) (lf 9463472261)) (node (lf 88859811120685952352403462) (lf 819740899725983772) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 48933703852103) (lf 738675560435449868) (lf 48933703852103) (lf 48933703852103)) (node (lf 131957033582820) (lf 8560181037701221892104) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 81000834017453136398098436) (lf 12080930868) (lf 140750776483888) (lf 81000834017453136398098436)) (node (lf 61026184060967) (lf 13690830912) (lf 61026184060967) (lf 61026184060967)) (node (lf 53331750395921) (lf 90170356006948) (lf 53331750395921) (lf 53331750395921)) (node (lf 141303419363565) (lf 1098955282677628940) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 10134659219) (lf 6346364587667236257808) (lf 9076689904751377694788) (lf 10134659219)) (node (lf 65424767508503) (lf 1008900882853265452) (lf 65424767508503) (lf 65424767508503)) (node (lf 48933972287513) (lf 891820488761327684) (lf 48933972287513) (lf 48933972287513)) (node (lf 14020088513050675347516) (lf 828743700665794580) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 5972893705) (lf 6346382606463792283672) (lf 1153049062452035672) (lf 5972893705)) (node (lf 2056371) (lf 117653516222528) (lf 2056371) (lf 2056371)) (node (lf 1153045214564942040) (lf 639585919246123016) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3260711) (lf 1062931982679932950) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1543626759) (lf 3375473) (lf 9002839861568947552294) (lf 1543626759)) (node (lf 7046897703) (lf 1008892084881096732) (lf 7046897703) (lf 7046897703)) (node (lf 99135754527527676485877768) (lf 1071941932861472780) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 132507057873101) (lf 1153040260990173192) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 6346382602072256233604) (lf 15033720928) (lf 1099005860212703280) (lf 6346382602072256233604)) (node (lf 4362477615) (lf 123158993305676) (lf 4362477615) (lf 4362477615)) (node (lf 48933972254741) (lf 882796796832153638) (lf 48933972254741) (lf 48933972254741)) (node (lf 2007157) (lf 6789140487533087719438) (lf 2007157) (lf 2007157))) (node (node (lf 99516071190675) (lf 9664364560) (lf 9076843027138708570180) (lf 99516071190675)) (node (lf 9076653869361651925142) (lf 819754093865517108) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 778315) (lf 140750642962500) (lf 778315) (lf 778315)) (node (lf 9445881521099197104318) (lf 1098959680724140052) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 7969822186296669536392) (lf 774702703086764056) (lf 1153056760912593012) (lf 7969822186296669536392)) (node (lf 12685058205) (lf 1080981565829988424) (lf 12685058205) (lf 12685058205)) (node (lf 1892515) (lf 8707538817509052563464) (lf 1892515) (lf 1892515)) (node (lf 3350935) (lf 7969741127546529169444) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1122313) (lf 3416479) (lf 1071947978161913894) (lf 1122313)) (node (lf 11745468587) (lf 139649520484396) (lf 11745468587) (lf 11745468587)) (node (lf 100344827885064449117683724) (lf 882790749048438804) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 13503584177088541573166) (lf 1153003977374351372) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 11745222795) (lf 1008901984982138926) (lf 891813886658396216) (lf 11745222795)) (node (lf 3691421747) (lf 16107143280) (lf 3691421747) (lf 3691421747)) (node (lf 103367511432038939215151174) (lf 138001057775664) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 140204310421687) (lf 140747018207246) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 84023517546404981246148614) (lf 783705504295010320) (lf 8707836089169320017990) (lf 84023517546404981246148614)) (node (lf 466997) (lf 1008905279020630068) (lf 466997) (lf 466997)) (node (lf 1663131) (lf 134150821412944) (lf 1663131) (lf 1663131)) (node (lf 3350935) (lf 738672807629848598) (lf 3350935) (lf 3350935))) (node (node (lf 1946361873) (lf 963853888912949272) (lf 1946361873) (lf 1946361873)) (node (lf 11806208975238779568176) (lf 9372026971011221946454) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15638241477) (lf 7305658325498614562824) (lf 15638241477) (lf 15638241477)) (node (lf 3227975) (lf 828752496758816804) (lf 3227975) (lf 3227975)))))) (node (node (node (node (node (lf 90119) (lf 3490121) (lf 9076626836764408348708) (lf 90119)) (node (lf 6510092317) (lf 1008889885857841176) (lf 6510092317) (lf 6510092317)) (node (lf 1630403) (lf 698140414741495816) (lf 1630403) (lf 1630403)) (node (lf 16443547845) (lf 1153012773199069192) (lf 16443547845) (lf 16443547845))) (node (node (lf 84122371432583) (lf 3359103) (lf 9076770953051996094502) (lf 84122371432583)) (node (lf 8633859947400709554314) (lf 112161863598126) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 112713566560397) (lf 1062934734143586324) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507192058031) (lf 7969732107153134878732) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1140973581) (lf 100066497396790) (lf 9076689898154307928120) (lf 1140973581)) (node (lf 16308953267) (lf 8264925065921484406828) (lf 16308953267) (lf 16308953267)) (node (lf 122610110881943) (lf 10402529328) (lf 122610110881943) (lf 122610110881943)) (node (lf 135805189939383) (lf 1153029266276384782) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 118207768879239) (lf 810727102596153360) (lf 9076843028238220197958) (lf 118207768879239)) (node (lf 466969) (lf 1144013269855338548) (lf 466969) (lf 466969)) (node (lf 8389402717) (lf 17181925456) (lf 8389402717) (lf 8389402717)) (node (lf 3178761) (lf 7231871356900223533078) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1597579) (lf 3490135) (lf 1062939679261327396) (lf 1597579)) (node (lf 88255274414894044026257412) (lf 774704903452196892) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12027736542807803314182) (lf 1044920334828765192) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16577847527) (lf 7305793433487435923464) (lf 16577847527) (lf 16577847527))) (node (node (lf 7453250302387237781643) (lf 10939990040) (lf 972885277557686320) (lf 7453250302387237781643)) (node (lf 130304812884133) (lf 139650057355316) (lf 130304812884133) (lf 130304812884133)) (node (lf 16040845455) (lf 1130494776941264932) (lf 16040845455) (lf 16040845455)) (node (lf 62129856913457) (lf 7305793435686459179020) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 5435957257) (lf 139651063988296) (lf 1153049060304551992) (lf 5435957257)) (node (lf 134702591025317) (lf 1008900880974020652) (lf 134702591025317) (lf 134702591025317)) (node (lf 48934106603593) (lf 1130511270958104632) (lf 48934106603593) (lf 48934106603593)) (node (lf 1693418338862825560) (lf 738671705970737172) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 5972893719) (lf 963849490866438160) (lf 140753058463824) (lf 5972893719)) (node (lf 1564861) (lf 8855401025763917086774) (lf 1564861) (lf 1564861)) (node (lf 1843423) (lf 1130538762238869612) (lf 1843423) (lf 1843423)) (node (lf 3227927) (lf 7969876227838769135638) (lf 3227927) (lf 3227927)))) (node (node (node (lf 11074117765) (lf 3342691) (lf 882796790993518630) (lf 11074117765)) (node (lf 1035923583015338118) (lf 85767544635420) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 57729259986953) (lf 137998104920076) (lf 57729259986953) (lf 57729259986953)) (node (lf 16108036324) (lf 1153030365385375752) (lf 16108036324) (lf 16108036324))) (node (node (lf 112710479093899) (lf 589859) (lf 134148203872304) (lf 112710479093899)) (node (lf 131403384938639) (lf 1015872) (lf 131403384938639) (lf 131403384938639)) (node (lf 62128917192721) (lf 1062939682415673380) (lf 62128917192721) (lf 62128917192721)) (node (lf 140753663541484) (lf 8707908114877520871436) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 14161436819) (lf 6346382602065745772560) (lf 1071964470836330564) (lf 14161436819)) (node (lf 135802102669491) (lf 95663149350958) (lf 135802102669491) (lf 135802102669491)) (node (lf 103971162662587912732344344) (lf 1130522266879852612) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 14093884496544902529086) (lf 882786896194338836) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 119307280507029) (lf 98966247473176) (lf 1153056759033544792) (lf 119307280507029)) (node (lf 4362575925) (lf 1080981565829988416) (lf 4362575925) (lf 4362575925)) (node (lf 140752589652184) (lf 6789068426640514777096) (lf 140752589652184) (lf 140752589652184)) (node (lf 3522857) (lf 8707908120375079010326) (lf 3522857) (lf 3522857)))) (node (node (node (lf 4765048839) (lf 3252619) (lf 8560172046994641551398) (lf 4765048839)) (node (lf 3825508361) (lf 95669054717996) (lf 3825508361) (lf 3825508361)) (node (lf 1925323) (lf 882790748645785614) (lf 1925323) (lf 1925323)) (node (lf 132507057627309) (lf 1153049057083326472) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 7527046286980976582788) (lf 1015875) (lf 140753326932016) (lf 7527046286980976582788)) (node (lf 62125695688721) (lf 15033172052) (lf 62125695688721) (lf 62125695688721)) (node (lf 102762089264516544363790356) (lf 1130522264866586662) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16443654372) (lf 8560027918612425900046) (lf 16443654372) (lf 16443654372))) (node (node (lf 99516339626117) (lf 139647641436176) (lf 9076897070334237114436) (lf 99516339626117)) (node (lf 35737953558581) (lf 963869282075672628) (lf 35737953558581) (lf 35737953558581)) (node (lf 1810635) (lf 1044943975603830854) (lf 1810635) (lf 1810635)) (node (lf 17249059040) (lf 8707908119275567382548) (lf 17249059040) (lf 17249059040))) (node (node (lf 1269907) (lf 810731500642664472) (lf 1269907) (lf 1269907)) (node (lf 4362592303) (lf 1008918473160163404) (lf 4362592303) (lf 4362592303)) (node (lf 1990819) (lf 6789140484234552836104) (lf 1990819) (lf 1990819)) (node (lf 3506497) (lf 828752495148138532) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490125) (lf 8560172045895129923620) (lf 77978150488493595035746308)) (node (lf 6510092305) (lf 98966515908636) (lf 6510092305) (lf 6510092305)) (node (lf 46734412161093) (lf 1130494775062216712) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892455) (lf 74772159791112) (lf 1892455) (lf 1892455))) (node (node (lf 79174032212100) (lf 3506559) (lf 1153049059096592422) (lf 79174032212100)) (node (lf 59926672416805) (lf 131953073193006) (lf 59926672416805) (lf 59926672416805)) (node (lf 130306960629901) (lf 140754333892628) (lf 130306960629901) (lf 130306960629901)) (node (lf 17114718443) (lf 9076545758776975998988) (lf 17114718443) (lf 17114718443))) (node (node (lf 26939175854089) (lf 13086818368) (lf 1062950674377605176) (lf 26939175854089)) (node (lf 31339638464533) (lf 810742496564248620) (lf 31339638464533) (lf 31339638464533)) (node (lf 135804116164807) (lf 127553751547952) (lf 135804116164807) (lf 135804116164807)) (node (lf 1112522164304265398) (lf 1044913185855504398) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 819738705199775878) (lf 8855247882485865283600) (lf 9076897071433748742214) (lf 819738705199775878)) (node (lf 101717040857240) (lf 963870381587300406) (lf 101717040857240) (lf 101717040857240)) (node (lf 6241820701) (lf 140754334449752) (lf 6241820701) (lf 6241820701)) (node (lf 3178765) (lf 891795194289455126) (lf 3178765) (lf 3178765)))) (node (node (node (lf 872488965) (lf 3318163) (lf 140748494864420) (lf 872488965)) (node (lf 810742502000967812) (lf 7895990175650529263644) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 14430036103) (lf 1071941932593037320) (lf 14430036103) (lf 14430036103)) (node (lf 16577781927) (lf 8707745983091911983112) (lf 16577781927) (lf 16577781927))) (node (node (lf 42333143965709) (lf 783715955829489692) (lf 1107993268392067120) (lf 42333143965709)) (node (lf 1062952877763674276) (lf 12214501430) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 130856783528078) (lf 137999715532836) (lf 130856783528078) (lf 130856783528078)) (node (lf 62129722499121) (lf 9002893890470824935436) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 79724123619464) (lf 131952334995540) (lf 1153055657374416952) (lf 79724123619464)) (node (lf 9002857885867424759972) (lf 8855355984270085161004) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 53332287348761) (lf 138001057972280) (lf 53332287348761) (lf 53332287348761)) (node (lf 1693417238545760312) (lf 7969732111551181389844) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 1677893641) (lf 918813497142902800) (lf 140753326932048) (lf 1677893641)) (node (lf 2056381) (lf 5637734464) (lf 2056381) (lf 2056381)) (node (lf 2089183) (lf 5239505895649074839560) (lf 2089183) (lf 2089183)) (node (lf 3522845) (lf 1153029266813255702) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13221798021) (lf 3342701) (lf 1098969576328527910) (lf 13221798021)) (node (lf 3825524773) (lf 85770228989980) (lf 3825524773) (lf 3825524773)) (node (lf 57730333745221) (lf 891797947766325260) (lf 57730333745221) (lf 57730333745221)) (node (lf 9224444023324234301610) (lf 1071931485487497224) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 95118293082253) (lf 13691543628) (lf 1062968266563715120) (lf 95118293082253)) (node (lf 1071961176664260750) (lf 14362001480) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1728595) (lf 1130537657895387172) (lf 1728595) (lf 1728595)) (node (lf 16577896691) (lf 9076861010750892507148) (lf 16577896691) (lf 16577896691))) (node (node (lf 29139004497941) (lf 94567664025616) (lf 8560262135479863541828) (lf 29139004497941)) (node (lf 135802102669463) (lf 1080959575597416494) (lf 135802102669463) (lf 135802102669463)) (node (lf 14564376728) (lf 1130533261996294212) (lf 14564376728) (lf 14564376728)) (node (lf 141304358953151) (lf 1153029266679037972) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 101715094446217) (lf 112160387203096) (lf 9076897090125446414440) (lf 101715094446217)) (node (lf 4094074925) (lf 1144037459110920256) (lf 4094074925) (lf 4094074925)) (node (lf 1925349) (lf 9002677715489687502856) (lf 1925349) (lf 1925349)) (node (lf 3359023) (lf 1153051257046138902) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13355786375) (lf 3449251) (lf 891803991053746214) (lf 13355786375)) (node (lf 7046897713) (lf 11543314476) (lf 7046897713) (lf 7046897713)) (node (lf 59928551710789) (lf 738675560972320788) (lf 59928551710789) (lf 59928551710789)) (node (lf 8855504637150434525356) (lf 6051171644292049518604) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 9961448974183116652550) (lf 783720904101576748) (lf 882806687403638840) (lf 9961448974183116652550)) (node (lf 35737416605713) (lf 123159664394326) (lf 35737416605713) (lf 35737416605713)) (node (lf 1761367) (lf 1130533259983028262) (lf 1761367) (lf 1761367)) (node (lf 16443539636) (lf 747675608838094862) (lf 16443539636) (lf 16443539636))) (node (node (lf 810733704834072708) (lf 774698305577123856) (lf 1044943972181082182) (lf 810733704834072708)) (node (lf 4362543159) (lf 918833285130944564) (lf 4362543159) (lf 4362543159)) (node (lf 1827019) (lf 138003205521488) (lf 1827019) (lf 1827019)) (node (lf 3162371) (lf 9076861015148939018260) (lf 3162371) (lf 3162371))) (node (node (lf 85837127663780156267462668) (lf 8264961083723387158552) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 8523341871) (lf 1008918475039309900) (lf 8523341871) (lf 8523341871)) (node (lf 7852630117) (lf 7969732104954111623176) (lf 7852630117) (lf 7852630117)) (node (lf 3195205) (lf 972867685371478052) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1335429) (lf 3244369) (lf 7969885242734605287460) (lf 1335429)) (node (lf 303139) (lf 112160655638556) (lf 303139) (lf 303139)) (node (lf 97926681115943859833552900) (lf 1130504670667014152) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7449927719) (lf 140746615554056) (lf 7449927719) (lf 7449927719))) (node (node (lf 1138699) (lf 13087408144) (lf 972878680487821360) (lf 1138699)) (node (lf 90673421238059478307651620) (lf 12080119860) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1062970472097464460) (lf 882790749182656534) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16040911023) (lf 972854491231944716) (lf 16040911023) (lf 16040911023))) (node (node (lf 44533509398543) (lf 112155286896675) (lf 140749837041720) (lf 44533509398543)) (node (lf 93091568025198314593337380) (lf 7896026213243641315372) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9076798002144061571270) (lf 138004682096688) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7986913337) (lf 1107963581578215438) (lf 7986913337) (lf 7986913337))) (node (node (lf 963870385950048390) (lf 9371765723749927010320) (lf 1071975465952673872) (lf 963870385950048390)) (node (lf 516157) (lf 918834385179476022) (lf 516157) (lf 516157)) (node (lf 15101304989) (lf 1130534363923857512) (lf 15101304989) (lf 15101304989)) (node (lf 3211535) (lf 140747555078166) (lf 3211535) (lf 3211535)))) (node (node (node (lf 4630618117) (lf 3473761) (lf 9076770951952484466724) (lf 4630618117)) (node (lf 8412526040113556504708) (lf 8264952078723155656732) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 48933166964805) (lf 140754333794312) (lf 48933166964805) (lf 48933166964805)) (node (lf 7584161865) (lf 1153029265873731592) (lf 7584161865) (lf 7584161865))) (node (node (lf 81000833945388945089052676) (lf 13087637548) (lf 1062958370958917680) (lf 81000833945388945089052676)) (node (lf 1062952877763625100) (lf 12214829110) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 62127843418185) (lf 1130511269615927332) (lf 62127843418185) (lf 62127843418185)) (node (lf 13577312605488242360368) (lf 972854491232206860) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 9731932296) (lf 131954482577520) (lf 8560181070686570725444) (lf 9731932296)) (node (lf 9002857885867424645268) (lf 94566322176044) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 6510288981) (lf 1062950677531951160) (lf 6510288981) (lf 6510288981)) (node (lf 2056435) (lf 9076545763175022510100) (lf 2056435) (lf 2056435))) (node (node (lf 48929945329673) (lf 1008885489690476560) (lf 8707908156658962727000) (lf 48929945329673)) (node (lf 2056383) (lf 963882476215304256) (lf 2056383) (lf 2056383)) (node (lf 12986944728738600517712) (lf 8559919828922833928200) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3326245) (lf 1153030366324899862) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1543577607) (lf 3260783) (lf 7305739406784581795878) (lf 1543577607)) (node (lf 3288653833) (lf 918820091528314908) (lf 3288653833) (lf 3288653833)) (node (lf 48933703852041) (lf 1130531059214909452) (lf 48933703852041) (lf 48933703852041)) (node (lf 62129722466349) (lf 8560262102494514708488) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 112710479093893) (lf 1597524) (lf 140751984590896) (lf 112710479093893)) (node (lf 35737416622125) (lf 17046683720) (lf 35737416622125) (lf 35737416622125)) (node (lf 16309182611) (lf 137999849750566) (lf 16309182611) (lf 16309182611)) (node (lf 16577880243) (lf 675618014800035854) (lf 16577880243) (lf 16577880243))) (node (node (lf 83418980732527781374738436) (lf 9664200720) (lf 1153040265016705092) (lf 83418980732527781374738436)) (node (lf 135801968320663) (lf 9371954891426951331886) (lf 135801968320663) (lf 135801968320663)) (node (lf 761931) (lf 1107993270875504708) (lf 761931) (lf 761931)) (node (lf 9445881521099734106334) (lf 1153030366190682132) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 828746454143238280) (lf 131951596797976) (lf 9076897092324469669996) (lf 828746454143238280)) (node (lf 8389107757) (lf 117653516222536) (lf 8389107757) (lf 8389107757)) (node (lf 1925351) (lf 7305586267904576503816) (lf 1925351) (lf 1925351)) (node (lf 3522869) (lf 7231871364596804927524) (lf 3522869) (lf 3522869)))) (node (node (node (lf 11208417415) (lf 3219847) (lf 1153030367398641702) (lf 11208417415)) (node (lf 10920940896786848186376) (lf 123156845821996) (lf 10920940896786848186376) (lf 10920940896786848186376)) (node (lf 59928551661581) (lf 137998641790996) (lf 59928551661581) (lf 59928551661581)) (node (lf 1957999) (lf 666609716033650700) (lf 1957999) (lf 1957999))) (node (node (lf 96216999387271) (lf 1080971124496269356) (lf 9002893914660080746552) (lf 96216999387271)) (node (lf 7583834161) (lf 131956428636256) (lf 7583834161) (lf 7583834161)) (node (lf 47834326425623) (lf 1130538757541249062) (lf 47834326425623) (lf 47834326425623)) (node (lf 7986667575) (lf 78070694674446) (lf 7986667575) (lf 7986667575))) (node (node (lf 47832447000599) (lf 8264916043329066860560) (lf 1107994367903793222) (lf 47832447000599)) (node (lf 35737953542169) (lf 8855355988668131672116) (lf 35737953542169) (lf 35737953542169)) (node (lf 2056403) (lf 138004547862608) (lf 2056403) (lf 2056403)) (node (lf 3227907) (lf 6789140491931134230550) (lf 3227907) (lf 3227907))) (node (node (lf 990895282651873428) (lf 1008889885857677336) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 139650796011694) (lf 123153624596564) (lf 139650796011694) (lf 139650796011694)) (node (lf 6778560549) (lf 747672308155727880) (lf 6778560549) (lf 6778560549)) (node (lf 3342661) (lf 140748494602276) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1335431) (lf 3424597) (lf 9076689887159191650340) (lf 1335431)) (node (lf 1400995) (lf 131951865233436) (lf 1400995) (lf 1400995)) (node (lf 125357547602052) (lf 1130512367248523272) (lf 125357547602052) (lf 125357547602052)) (node (lf 16040927463) (lf 7969822176946659196936) (lf 16040927463) (lf 16040927463))) (node (node (lf 11476770955) (lf 918841536031588368) (lf 1107986671322202160) (lf 11476770955)) (node (lf 95119232770189) (lf 117659824472116) (lf 95119232770189) (lf 95119232770189)) (node (lf 13624729743) (lf 1130531059885998102) (lf 13624729743) (lf 13624729743)) (node (lf 62129856946281) (lf 7231952416195958210572) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 3288473613) (lf 117658683621448) (lf 9076770962947600744504) (lf 3288473613)) (node (lf 99517816152213) (lf 1008900880973955116) (lf 99517816152213) (lf 99517816152213)) (node (lf 9076798002144061472918) (lf 138005219033136) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 7852597337) (lf 9076861011850404134926) (lf 7852597337) (lf 7852597337))) (node (node (lf 31337759301653) (lf 1080943082922835984) (lf 1062977062656868432) (lf 31337759301653)) (node (lf 516139) (lf 9371864823832450269238) (lf 516139) (lf 516139)) (node (lf 6510338135) (lf 140754334580840) (lf 6510338135) (lf 6510338135)) (node (lf 3195157) (lf 7969822184643240591382) (lf 3195157) (lf 3195157)))) (node (node (node (lf 10000343173) (lf 3162467) (lf 1153049058962374692) (lf 10000343173)) (node (lf 100617059360903) (lf 7896026204447548293148) (lf 100617059360903) (lf 100617059360903)) (node (lf 57729796874311) (lf 1130493675819008012) (lf 57729796874311) (lf 57729796874311)) (node (lf 131957033582820) (lf 8707754990291166740488) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 86321394720907) (lf 12215148598) (lf 118753162035248) (lf 86321394720907)) (node (lf 61026184060943) (lf 688192) (lf 61026184060943) (lf 61026184060943)) (node (lf 62127843418129) (lf 137999715794980) (lf 62127843418129) (lf 62127843418129)) (node (lf 141303419363561) (lf 140746884251660) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 12013707411) (lf 684626312492679184) (lf 1153030369411907652) (lf 12013707411)) (node (lf 65424633159703) (lf 819750793988456494) (lf 65424633159703) (lf 65424633159703)) (node (lf 5973385241) (lf 1130512371275055172) (lf 5973385241) (lf 5973385241)) (node (lf 14020088513050675216444) (lf 7969822183543728963604) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 5973155865) (lf 702645109585575960) (lf 9076861052532334362712) (lf 5973155865)) (node (lf 1400987) (lf 123151745450048) (lf 1400987) (lf 1400987)) (node (lf 123709958095064) (lf 8559928836122088685576) (lf 123709958095064) (lf 123709958095064)) (node (lf 3309863) (lf 1098960780235767830) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2617368583) (lf 3408241) (lf 1153022670817132582) (lf 2617368583)) (node (lf 7046750217) (lf 85770229153820) (lf 7046750217) (lf 7046750217)) (node (lf 99135754527527676485861384) (lf 1098963530625744908) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 132507057873069) (lf 8707908112678497615880) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 7526974222789667537028) (lf 15033983072) (lf 1108013059601662000) (lf 7526974222789667537028)) (node (lf 3288719377) (lf 131955086458956) (lf 3288719377) (lf 3288719377)) (node (lf 64327403610133) (lf 1130511269750145062) (lf 64327403610133) (lf 64327403610133)) (node (lf 8389566549) (lf 7231862345302922264590) (lf 8389566549) (lf 8389566549))) (node (node (lf 99516339626131) (lf 117657408552976) (lf 1153049061109858372) (lf 99516339626131)) (node (lf 9076626847213796245654) (lf 8264961099116549947444) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 680011) (lf 140754334285892) (lf 680011) (lf 680011)) (node (lf 9408965512754617893054) (lf 140747421122580) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 972878684850667656) (lf 7527046284777389129752) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 12684992669) (lf 1080987063388209224) (lf 12684992669) (lf 12684992669)) (node (lf 1990891) (lf 9002686722688942260232) (lf 1990891) (lf 1990891)) (node (lf 3375425) (lf 8560036937906308562980) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1677860873) (lf 3441021) (lf 1098969576328790054) (lf 1677860873)) (node (lf 11611234443) (lf 98967723868206) (lf 11611234443) (lf 11611234443)) (node (lf 100344827939109294114947084) (lf 1130511268542185492) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16175194347) (lf 6789140486433576091660) (lf 16175194347) (lf 16175194347))) (node (node (lf 11745222791) (lf 98966985769012) (lf 7969885253729721565240) (lf 11745222791)) (node (lf 12282405043) (lf 139654083887216) (lf 12282405043) (lf 12282405043)) (node (lf 103367511432038939215151126) (lf 107762541953072) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 135805995245751) (lf 1153022669206519822) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 10256777044238889312262) (lf 8264925050528321617936) (lf 9002983994349209714758) (lf 10256777044238889312262)) (node (lf 3825639449) (lf 1144013269855010868) (lf 3825639449) (lf 3825639449)) (node (lf 9224371956932425629850) (lf 138005084799056) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3449251) (lf 7969732112650693017622) (lf 3449251) (lf 3449251))) (node (node (lf 4362313753) (lf 1008889885857742872) (lf 4362313753) (lf 4362313753)) (node (lf 565315) (lf 1080987064193646688) (lf 565315) (lf 565315)) (node (lf 15638241445) (lf 747672310303211528) (lf 15638241445) (lf 15638241445)) (node (lf 3260743) (lf 7969822192339821985828) (lf 3260743) (lf 3260743)))))) (node (node (node (node (node (lf 155659) (lf 3539273) (lf 7305793448880598712356) (lf 155659)) (node (lf 4362280977) (lf 8265105198911463276568) (lf 4362280977) (lf 4362280977)) (node (lf 1663171) (lf 738675560167014408) (lf 1663171) (lf 1663171)) (node (lf 16443547813) (lf 828737101985349640) (lf 16443547813) (lf 16443547813))) (node (node (lf 84122371432581) (lf 3383707) (lf 8707908129171172032550) (lf 84122371432581)) (node (lf 1417261) (lf 11677630510) (lf 1417261) (lf 1417261)) (node (lf 130306960629957) (lf 1071941933398343700) (lf 130306960629957) (lf 130306960629957)) (node (lf 17114734831) (lf 8560027917512914272268) (lf 17114734831) (lf 17114734831))) (node (node (lf 26939175854093) (lf 100066497462326) (lf 1153030368606601272) (lf 26939175854093)) (node (lf 16308920467) (lf 8855220876281263800364) (lf 16308920467) (lf 16308920467)) (node (lf 135804250415303) (lf 16844980272) (lf 135804250415303) (lf 135804250415303)) (node (lf 1144050111280365782) (lf 891790796914212878) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 118209782161559) (lf 7527082309176361648144) (lf 1153049061244076102) (lf 118209782161559)) (node (lf 101717107974297) (lf 100060390490166) (lf 101717107974297) (lf 101717107974297)) (node (lf 6510321693) (lf 1130531064315183192) (lf 6510321693) (lf 6510321693)) (node (lf 3211529) (lf 7305658333195195957270) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1335443) (lf 3277145) (lf 1071946878650286116) (lf 1335443)) (node (lf 99517413499013) (lf 7895981168451274506268) (lf 99517413499013) (lf 99517413499013)) (node (lf 98531217821732469624815622) (lf 1130531058946473992) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040911047) (lf 882780299124572168) (lf 16040911047) (lf 16040911047))) (node (node (lf 1155085) (lf 13087473688) (lf 1044942872669356080) (lf 1155085)) (node (lf 130303739076749) (lf 12214337590) (lf 130303739076749) (lf 130303739076749)) (node (lf 130856783528134) (lf 90163174998043) (lf 130856783528134) (lf 130856783528134)) (node (lf 62129856716849) (lf 882782498147827724) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 44533509398537) (lf 112163272949836) (lf 9003074058645175894072) (lf 44533509398537)) (node (lf 134702591025301) (lf 918828887621337132) (lf 134702591025301) (lf 134702591025301)) (node (lf 5973401685) (lf 1130512370469748792) (lf 5973401685) (lf 5973401685)) (node (lf 1693418338862825528) (lf 7231862348601457147924) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 31337759301641) (lf 1008885487811231760) (lf 1071986461069115472) (lf 31337759301641)) (node (lf 1548467) (lf 1008906380411404342) (lf 1548467) (lf 1548467)) (node (lf 17114603743) (lf 140753863868443) (lf 17114603743) (lf 17114603743)) (node (lf 3277079) (lf 8560172038198548529174) (lf 3277079) (lf 3277079)))) (node (node (node (lf 13221601413) (lf 3178861) (lf 91264834207782) (lf 13221601413)) (node (lf 1035927981061849222) (lf 963856087936139292) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 48933703852101) (lf 828747552983023628) (lf 48933703852101) (lf 48933703852101)) (node (lf 7449976939) (lf 972852292208951304) (lf 7449976939) (lf 7449976939))) (node (node (lf 86321394720901) (lf 1335368) (lf 135247849717808) (lf 86321394720901)) (node (lf 855780147877691534) (lf 17046683712) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 12396716465226405969936) (lf 1130533259848810532) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 140753663541480) (lf 9003056020057410568204) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 7748434236364146507923) (lf 702640711002193936) (lf 1098986069003206724) (lf 7748434236364146507923)) (node (lf 135802505339063) (lf 1008901980485648430) (lf 135802505339063) (lf 135802505339063)) (node (lf 123709622509721) (lf 1044942876092203076) (lf 123709622509721) (lf 123709622509721)) (node (lf 14093884496544902398014) (lf 7969876226739257507860) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 101715094462601) (lf 100065759117336) (lf 8781713156148537688168) (lf 101715094462601)) (node (lf 4362575917) (lf 1144031961552699456) (lf 4362575917) (lf 4362575917)) (node (lf 843811) (lf 7305577260705321746440) (lf 843811) (lf 843811)) (node (lf 3391789) (lf 9076843001849941131286) (lf 3391789) (lf 3391789)))) (node (node (node (lf 9597689991) (lf 3375481) (lf 8707745999584586399782) (lf 9597689991)) (node (lf 7046897701) (lf 98967589650476) (lf 7046897701) (lf 7046897701)) (node (lf 1663115) (lf 1044920335231418382) (lf 1663115) (lf 1663115)) (node (lf 130307497500845) (lf 9076861008551869251592) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1171471) (lf 1597564) (lf 140753863868464) (lf 1171471)) (node (lf 4362477613) (lf 16107044948) (lf 4362477613) (lf 4362477613)) (node (lf 102762974726248130400632852) (lf 1044926383417786406) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 134706416615604) (lf 8707601871202370748430) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 702645114753925252) (lf 6420241635954756255760) (lf 1153055658179723332) (lf 702645114753925252)) (node (lf 3825655861) (lf 1008905279020466228) (lf 3825655861) (lf 3825655861)) (node (lf 2056413) (lf 1130531063107223622) (lf 2056413) (lf 2056413)) (node (lf 141304291786976) (lf 9076843000750429503508) (lf 141304291786976) (lf 141304291786976))) (node (node (lf 1269899) (lf 810731501447970840) (lf 1269899) (lf 1269899)) (node (lf 8523358271) (lf 112158508220492) (lf 8523358271) (lf 8523358271)) (node (lf 8929278100447367282850) (lf 7231862342004387381256) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3522881) (lf 882795691481890852) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1106053) (lf 3539277) (lf 9002893903664964468772) (lf 1106053)) (node (lf 1297071878934036496) (lf 100066027552796) (lf 1297071878934036496) (lf 1297071878934036496)) (node (lf 97926090784102505085681668) (lf 85221278351368) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7047274567) (lf 972852292208689160) (lf 7047274567) (lf 7047274567))) (node (node (lf 83572078723204) (lf 3539327) (lf 9076861025044543668262) (lf 83572078723204)) (node (lf 59926672416781) (lf 11677958190) (lf 59926672416781) (lf 59926672416781)) (node (lf 1062970472097464516) (lf 1130493676490096662) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 140203773485231) (lf 828739301008605196) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 44531361898505) (lf 10939433024) (lf 1071957873766563896) (lf 44531361898505)) (node (lf 64325255864357) (lf 8855247897879028072492) (lf 64325255864357) (lf 64325255864357)) (node (lf 118211661586583) (lf 138004279394352) (lf 118211661586583) (lf 118211661586583)) (node (lf 1144050110474928310) (lf 1062927584633421838) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 963853893275631750) (lf 810727106085814288) (lf 1153055658313941062) (lf 963853893275631750)) (node (lf 101717040857240) (lf 1008906378532094006) (lf 101717040857240) (lf 101717040857240)) (node (lf 8389369933) (lf 1062977065811017832) (lf 8389369933) (lf 8389369933)) (node (lf 3195149) (lf 82468741185558) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1409359877) (lf 3375457) (lf 8560262117887677497380) (lf 1409359877)) (node (lf 1026919682631049378) (lf 6715425576528734748700) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 15503777927) (lf 1130534357481406472) (lf 15503777927) (lf 15503777927)) (node (lf 15503777959) (lf 8781532959386884407304) (lf 15503777959) (lf 15503777959))) (node (node (lf 42334217707533) (lf 107212853379100) (lf 140750642249776) (lf 42334217707533)) (node (lf 1062944631225090188) (lf 117659958689846) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 130856783495310) (lf 828752501791981604) (lf 130856783495310) (lf 130856783495310)) (node (lf 62129454063665) (lf 1153029266142167052) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 79724123619464) (lf 10939760724) (lf 1153056756886061112) (lf 79724123619464)) (node (lf 9002857885867424759956) (lf 918828890305691692) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 5973401673) (lf 1130522266074546232) (lf 5973401673) (lf 5973401673)) (node (lf 1024123) (lf 8560027921910960783380) (lf 1024123) (lf 1024123))) (node (node (lf 3825410069) (lf 1008885487811330064) (lf 1108019656671526992) (lf 3825410069)) (node (lf 1564851) (lf 117653516124224) (lf 1564851) (lf 1564851)) (node (lf 1843297) (lf 630578717843881992) (lf 1843297) (lf 1843297)) (node (lf 3178785) (lf 891795194960723990) (lf 3178785) (lf 3178785)))) (node (node (node (lf 7231862348606289805445) (lf 3162479) (lf 1107976775717486630) (lf 7231862348606289805445)) (node (lf 2617548809) (lf 1144000075715313692) (lf 2617548809) (lf 2617548809)) (node (lf 48933166948361) (lf 85221547048972) (lf 48933166948361) (lf 48933166948361)) (node (lf 1941613) (lf 1098953083654373384) (lf 1941613) (lf 1941613))) (node (node (lf 112710479126669) (lf 13691805772) (lf 1071975465952673840) (lf 112710479126669)) (node (lf 1071961176664227982) (lf 15033172040) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 5839167571) (lf 1130538757407031332) (lf 5839167571) (lf 5839167571)) (node (lf 16443662547) (lf 1153055654421626892) (lf 16443662547) (lf 16443662547))) (node (node (lf 46731190542357) (lf 95667175669776) (lf 8707836088069808390212) (lf 46731190542357)) (node (lf 135801968418983) (lf 9371909855430677545006) (lf 135801968418983) (lf 135801968418983)) (node (lf 123159866687640) (lf 1071964473856475204) (lf 123159866687640) (lf 123159866687640)) (node (lf 141304358887647) (lf 891794095449096212) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 119307280490633) (lf 10201235480) (lf 1153055660595642472) (lf 119307280490633)) (node (lf 4094074909) (lf 131949717749824) (lf 4094074909) (lf 4094074909)) (node (lf 1990885) (lf 1153002877594271752) (lf 1990885) (lf 1990885)) (node (lf 3391797) (lf 1153052356557783062) (lf 3391797) (lf 3391797)))) (node (node (node (lf 10134610055) (lf 3506553) (lf 7969885243834116915238) (lf 10134610055)) (node (lf 7046832137) (lf 112161729380396) (lf 7046832137) (lf 7046832137)) (node (lf 59928820162629) (lf 1130493676355878932) (lf 59928820162629) (lf 59928820162629)) (node (lf 1080994218401956012) (lf 639588116121894924) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 1215997189231337478) (lf 878297596391964716) (lf 7969876246530466807864) (lf 1215997189231337478)) (node (lf 62126769446957) (lf 131955757547606) (lf 62126769446957) (lf 62126769446957)) (node (lf 65426915254343) (lf 1071947981182058534) (lf 65426915254343) (lf 65426915254343)) (node (lf 2023543) (lf 7969741115451901263886) (lf 2023543) (lf 2023543))) (node (node (lf 810733705035423876) (lf 7527046280379342618640) (lf 1062958370958999622) (lf 810733705035423876)) (node (lf 466999) (lf 98961684234292) (lf 466999) (lf 466999)) (node (lf 2056415) (lf 127553751547984) (lf 2056415) (lf 2056415)) (node (lf 3187075) (lf 1153055654958497812) (lf 3187075) (lf 3187075))) (node (node (lf 103914386137229) (lf 918817891968090136) (lf 103914386137229) (lf 103914386137229)) (node (lf 12819292335) (lf 9371954907919625748556) (lf 12819292335) (lf 12819292335)) (node (lf 7315693637) (lf 8560027915313891016712) (lf 7315693637) (lf 7315693637)) (node (lf 3227973) (lf 1044925280483147812) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1597573) (lf 3342673) (lf 8560181053094384680996) (lf 1597573)) (node (lf 319523) (lf 10469670940) (lf 319523) (lf 319523)) (node (lf 125358017388738) (lf 882790748243132424) (lf 125358017388738) (lf 125358017388738)) (node (lf 7986798663) (lf 7231952413996934955016) (lf 7986798663) (lf 7986798663))) (node (node (lf 1006739467) (lf 774698305241579536) (lf 1044936275599491120) (lf 1006739467)) (node (lf 90673421184014633310388236) (lf 12080185396) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 8707854107422429315212) (lf 1130511268676403222) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 17114718383) (lf 1044912086343614476) (lf 17114718383) (lf 17114718383))) (node (node (lf 1140957193) (lf 112163272884296) (lf 8560262128882793775160) (lf 1140957193)) (node (lf 93091568025198314593337364) (lf 9371765739143089799212) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8191327264458147414166) (lf 134150821412912) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 7986815065) (lf 140747018469390) (lf 7986815065) (lf 7986815065))) (node (node (lf 1253401) (lf 918813493921579024) (lf 1098997064119550032) (lf 1253401)) (node (lf 499755) (lf 7896125297933001785398) (lf 499755) (lf 499755)) (node (lf 14832738461) (lf 1130537662458789992) (lf 14832738461) (lf 14832738461)) (node (lf 3244303) (lf 7231952421693516349462) (lf 3244303) (lf 3244303)))) (node (node (node (lf 4630683653) (lf 3490145) (lf 8781695104366632828964) (lf 4630683653)) (node (lf 1368103) (lf 810733703155580956) (lf 1368103) (lf 1368103)) (node (lf 57729259987013) (lf 698136016963354636) (lf 57729259987013) (lf 57729259987013)) (node (lf 925801) (lf 891787498379329544) (lf 925801) (lf 925801))) (node (node (lf 81000834017446539126980612) (lf 11678277678) (lf 1098987168514752560) (lf 81000834017446539126980612)) (node (lf 1433647) (lf 139650191573046) (lf 1433647) (lf 1433647)) (node (lf 44535388905489) (lf 891802896575283236) (lf 44535388905489) (lf 44535388905489)) (node (lf 13577312604388730732592) (lf 1044912086343876620) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1204243) (lf 139648916504700) (lf 8707755023276515573828) (lf 1204243)) (node (lf 1499191) (lf 9371909854331165917228) (lf 1499191) (lf 1499191)) (node (lf 53332287332377) (lf 1130537659237564472) (lf 53332287332377) (lf 53332287332377)) (node (lf 2056427) (lf 972858889278455828) (lf 2056427) (lf 2056427))) (node (node (lf 48932092846101) (lf 1080943083728535568) (lf 9003056061838852423768) (lf 48932092846101)) (node (lf 1466539) (lf 1008918473160097856) (lf 1466539) (lf 1466539)) (node (lf 141302345490649) (lf 9002641686692668473352) (lf 141302345490649) (lf 141302345490649)) (node (lf 3162407) (lf 972859988790345750) (lf 3162407) (lf 3162407)))) (node (node (node (lf 2617319431) (lf 3285391) (lf 828753596270444582) (lf 2617319431)) (node (lf 7046832167) (lf 918820094212669468) (lf 7046832167) (lf 7046832167)) (node (lf 57729796874249) (lf 1062934733606715404) (lf 57729796874249) (lf 57729796874249)) (node (lf 68726792233005) (lf 8707836055084459556872) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 112711552835717) (lf 14362632278) (lf 1062977062656868400) (lf 112711552835717)) (node (lf 26941189365777) (lf 13690896460) (lf 26941189365777) (lf 26941189365777)) (node (lf 1089988771729391762) (lf 828753601303609382) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16309182643) (lf 6125057700878335901710) (lf 16309182643) (lf 16309182643))) (node (node (lf 83418980840614172431630340) (lf 9664266256) (lf 8707908145663846449220) (lf 83418980840614172431630340)) (node (lf 7010591510958326464662) (lf 819754092523339828) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 761883) (lf 1107993268728021060) (lf 761883) (lf 761883)) (node (lf 9445881521099734106302) (lf 972858889278717972) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 972861642219094152) (lf 10201563160) (lf 1153055660864077932) (lf 972861642219094152)) (node (lf 8389107741) (lf 123151745450056) (lf 8389107741) (lf 8389107741)) (node (lf 1990887) (lf 675614716265152520) (lf 1990887) (lf 1990887)) (node (lf 3359031) (lf 7305658340891777351716) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13355901063) (lf 3375485) (lf 972868784883367974) (lf 13355901063)) (node (lf 1400875) (lf 131952938975276) (lf 1400875) (lf 1400875)) (node (lf 100344827939109294114947140) (lf 828747553519894548) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 69826572574767) (lf 6051207673089068548108) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 9731956871) (lf 107213927448620) (lf 9076680890955053170744) (lf 9731956871)) (node (lf 7583703057) (lf 15033401440) (lf 7583703057) (lf 7583703057)) (node (lf 52232641372183) (lf 140754334040102) (lf 52232641372183) (lf 52232641372183)) (node (lf 69826975031351) (lf 972855590743572494) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 10256632912558071889926) (lf 8855211853688846254096) (lf 140750776565830) (lf 10256632912558071889926)) (node (lf 4362543157) (lf 918833288352202804) (lf 4362543157) (lf 4362543157)) (node (lf 1728667) (lf 130852286480464) (lf 1728667) (lf 1728667)) (node (lf 3260675) (lf 7231862349700968775702) (lf 3260675) (lf 3260675))) (node (node (lf 990895282651873420) (lf 83571205734424) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 4362575921) (lf 131949717749844) (lf 4362575921) (lf 4362575921)) (node (lf 15906709733) (lf 6789149491433807593480) (lf 15906709733) (lf 15906709733)) (node (lf 3162439) (lf 7231952429390097743908) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1597575) (lf 3539285) (lf 1153030367264423972) (lf 1597575)) (node (lf 1466531) (lf 10469998620) (lf 1466531) (lf 1466531)) (node (lf 1026932878448541828) (lf 85221278613512) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16577798375) (lf 8560117987306438590472) (lf 16577798375) (lf 16577798375))) (node (node (lf 13624254603) (lf 963849490866135056) (lf 140749836845104) (lf 13624254603)) (node (lf 130303739125925) (lf 123157382692916) (lf 130303739125925) (lf 130303739125925)) (node (lf 16040681615) (lf 1130537656955863062) (lf 16040681615) (lf 16040681615)) (node (lf 62129856946257) (lf 828739302619283468) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 5435957261) (lf 117660831105096) (lf 1153040264211398712) (lf 5435957261)) (node (lf 134702322573477) (lf 1080958476085624876) (lf 134702322573477) (lf 134702322573477)) (node (lf 9076798001593970114710) (lf 17181138992) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7852597305) (lf 6051207677487115059220) (lf 7852597305) (lf 7852597305))) (node (node (lf 48929945346069) (lf 79173159223312) (lf 1071984262045827152) (lf 48929945346069)) (node (lf 516123) (lf 1008906378532257846) (lf 516123) (lf 516123)) (node (lf 8523620447) (lf 1071986464089030764) (lf 8523620447) (lf 8523620447)) (node (lf 3277077) (lf 1153022669743390742) (lf 3277077) (lf 3277077)))) (node (node (node (lf 11074084997) (lf 3195235) (lf 9076861023945032040484) (lf 11074084997)) (node (lf 127005875364007) (lf 9371765730346996776988) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535120453641) (lf 747682759690207244) (lf 44535120453641) (lf 44535120453641)) (node (lf 131957033582820) (lf 8781541966586139164680) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 95117487743115) (lf 1335360) (lf 127550328799280) (lf 95117487743115)) (node (lf 61026049810471) (lf 14362001472) (lf 61026049810471) (lf 61026049810471)) (node (lf 62128917192777) (lf 1130522264732368932) (lf 62128917192777) (lf 62128917192777)) (node (lf 141303419347177) (lf 8560262104693537964044) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 14161191059) (lf 7895891089861657165840) (lf 972885277557784644) (lf 14161191059)) (node (lf 93694038668630720082395158) (lf 963865983540789294) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 6510288969) (lf 107762542051396) (lf 6510288969) (lf 6510288969)) (node (lf 14020088513050138345532) (lf 9002839851673342902292) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 48932092846089) (lf 8264843990133075312664) (lf 1153051261475323992) (lf 48932092846089)) (node (lf 2056363) (lf 131948912214080) (lf 2056363) (lf 2056363)) (node (lf 1153045214564942040) (lf 8707502788712033533960) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3326247) (lf 140747555340310) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4764852231) (lf 3457393) (lf 7305793449980110340134) (lf 4764852231)) (node (lf 3825606693) (lf 8855401011470265925660) (lf 3825606693) (lf 3825606693)) (node (lf 1663051) (lf 140747891376140) (lf 1663051) (lf 1663051)) (node (lf 130307900154029) (lf 8781695088973470040072) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 7527046280383705464964) (lf 16107462768) (lf 140753058463792) (lf 7527046280383705464964)) (node (lf 7583703087) (lf 13691224140) (lf 7583703087) (lf 7583703087)) (node (lf 64327672045637) (lf 1130512369261789222) (lf 64327672045637) (lf 64327672045637)) (node (lf 8389566517) (lf 7305649321597894688782) (lf 8389566517) (lf 8389566517))) (node (node (lf 86321931657349) (lf 123154966773776) (lf 9003074065242245660740) (lf 86321931657349)) (node (lf 9076653869361651826838) (lf 98960878862388) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 104576584825608356753915930) (lf 108862053679174) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 141304358904033) (lf 8560262109091584475156) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 972878684850651272) (lf 774702707113295896) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 103915929829532) (lf 123153624596552) (lf 103915929829532) (lf 103915929829532)) (node (lf 1925315) (lf 1153003977105915912) (lf 1925315) (lf 1925315)) (node (lf 3408193) (lf 9002758795676143108132) (lf 3408193) (lf 3408193)))) (node (node (node (lf 4899086345) (lf 3473789) (lf 140748629082150) (lf 4899086345)) (node (lf 15772000427) (lf 100067235512366) (lf 15772000427) (lf 15772000427)) (node (lf 100344827939107644646129676) (lf 85222083919892) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 132507192090799) (lf 7231862344203410636812) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 783705509597364358) (lf 107214463893556) (lf 8560181064089500958776) (lf 783705509597364358)) (node (lf 12148170899) (lf 17046683772) (lf 12148170899) (lf 12148170899)) (node (lf 119311441748167) (lf 138001863180336) (lf 119311441748167) (lf 119311441748167)) (node (lf 140204310323415) (lf 882783597659455502) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 100615582834835) (lf 8855220860888101011472) (lf 1153040265150922822) (lf 100615582834835)) (node (lf 4362543129) (lf 963869284625989684) (lf 4362543129) (lf 4362543129)) (node (lf 1810525) (lf 135250333057104) (lf 1810525) (lf 1810525)) (node (lf 3482023) (lf 8560027923010472411158) (lf 3482023) (lf 3482023))) (node (node (lf 6509797401) (lf 1080947480969412632) (lf 6509797401) (lf 6509797401)) (node (lf 581699) (lf 698134917183275016) (lf 581699) (lf 581699)) (node (lf 16443613413) (lf 7969741112153366380552) (lf 16443613413) (lf 16443613413)) (node (lf 3293511) (lf 8560118002699601379364) (lf 3293511) (lf 3293511)))))) (node (node (node (node (node (lf 286731) (lf 3391821) (lf 882795692287361060) (lf 286731)) (node (lf 6509764625) (lf 94568469331996) (lf 6509764625) (lf 6509764625)) (node (lf 1728707) (lf 1130493675550572552) (lf 1728707) (lf 1728707)) (node (lf 15369543845) (lf 882780298319101960) (lf 15369543845) (lf 15369543845))) (node (node (lf 684626317392527492) (lf 3408255) (lf 9003056034351061729318) (lf 684626317392527492)) (node (lf 59926403964965) (lf 117659421818926) (lf 59926403964965) (lf 59926403964965)) (node (lf 121509793800333) (lf 1130537656821645332) (lf 121509793800333) (lf 121509793800333)) (node (lf 140203907735727) (lf 9002749775282748817420) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 44531361898509) (lf 100066497560630) (lf 972878680488017976) (lf 44531361898509)) (node (lf 8929043885775664726162) (lf 810742495222071340) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 119311441649815) (lf 118757658394672) (lf 119311441649815) (lf 119311441649815)) (node (lf 1144050111280365750) (lf 9002902898769591320590) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 118209782145171) (lf 810727103401459728) (lf 9003074066341757288518) (lf 118209782145171)) (node (lf 101717040857240) (lf 918834384642506806) (lf 101717040857240) (lf 101717040857240)) (node (lf 6241820749) (lf 1130533263338471512) (lf 6241820749) (lf 6241820749)) (node (lf 3227913) (lf 747680006884605974) (lf 3227913) (lf 3227913)))) (node (node (node (lf 7158066364012550996100) (lf 3359067) (lf 1098968476817162276) (lf 7158066364012550996100)) (node (lf 125906229502117) (lf 774704906136551452) (lf 125906229502117) (lf 125906229502117)) (node (lf 12027736550504384708614) (lf 1062934733338279944) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16040911015) (lf 7969876220142187741192) (lf 16040911015) (lf 16040911015))) (node (node (lf 24740957888523) (lf 10940022812) (lf 1062957271447273520) (lf 24740957888523)) (node (lf 130304812884109) (lf 12214403126) (lf 130304812884109) (lf 130304812884109)) (node (lf 122059348295822) (lf 90170355744804) (lf 122059348295822) (lf 122059348295822)) (node (lf 62129722695761) (lf 7969876222341210996748) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 5436219409) (lf 1080976073842098252) (lf 9076861034940148318264) (lf 5436219409)) (node (lf 103915996881045) (lf 7896125292435443646508) (lf 103915996881045) (lf 103915996881045)) (node (lf 48934106603545) (lf 101160438923291) (lf 48934106603545) (lf 48934106603545)) (node (lf 1693418338862694456) (lf 7305649324896429572116) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 48929945346057) (lf 1080943082922901520) (lf 1099008059235991632) (lf 48929945346057)) (node (lf 1548459) (lf 9371954895824997842998) (lf 1548459) (lf 1548459)) (node (lf 1827031) (lf 140754334679156) (lf 1827031) (lf 1827031)) (node (lf 3440925) (lf 8707745990788493377558) (lf 3440925) (lf 3440925)))) (node (node (node (lf 11074183301) (lf 3195245) (lf 972868784883105830) (lf 11074183301)) (node (lf 8486322024707295297670) (lf 1008892084880932892) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729796874309) (lf 882790748511567884) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040960235) (lf 1044909887320621064) (lf 16040960235) (lf 16040960235))) (node (node (lf 95117487743109) (lf 589891) (lf 17180524592) (lf 95117487743109)) (node (lf 1071961176664260774) (lf 13690830920) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 12396716473473078755344) (lf 1071946881670430756) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 140753663525096) (lf 9076842996352382992396) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 1220629) (lf 702640711539064848) (lf 1107993268392165444) (lf 1220629)) (node (lf 101717107859607) (lf 918829987132964910) (lf 101717107859607) (lf 101717107859607)) (node (lf 15034163414) (lf 1130531062973005892) (lf 15034163414) (lf 15034163414)) (node (lf 14093884496544365527102) (lf 8560172037099036901396) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 119307280507017) (lf 10201071640) (lf 9076861061328427384936) (lf 119307280507017)) (node (lf 4362575901) (lf 1080987063388209216) (lf 4362575901) (lf 4362575901)) (node (lf 106994141370981130044981282) (lf 7969660047360073564168) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3457325) (lf 1153049058022850582) (lf 3457325) (lf 3457325)))) (node (node (node (lf 10134560903) (lf 3408249) (lf 9076680881059448520742) (lf 10134560903)) (node (lf 7046733833) (lf 100067101294636) (lf 7046733833) (lf 7046733833)) (node (lf 1679437) (lf 1062934733740933134) (lf 1679437) (lf 1679437)) (node (lf 1080994218402152652) (lf 1153051256106614792) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 9961448974183116652550) (lf 17046986878) (lf 140753998102576) (lf 9961448974183116652550)) (node (lf 3288702993) (lf 1015892) (lf 3288702993) (lf 3288702993)) (node (lf 102762974708232082422267924) (lf 1130531060959739942) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16443654324) (lf 9002749776382260445198) (lf 16443654324) (lf 16443654324))) (node (node (lf 810733705035423890) (lf 6641602564839673528336) (lf 1153056757691367492) (lf 810733705035423890)) (node (lf 3825655861) (lf 1080962874132135988) (lf 3825655861) (lf 3825655861)) (node (lf 1810587) (lf 140750777180230) (lf 1810587) (lf 1810587)) (node (lf 141304291786976) (lf 1153049057888632852) (lf 141304291786976) (lf 141304291786976))) (node (node (lf 1286173) (lf 8264952076524132401176) (lf 1286173) (lf 1286173)) (node (lf 4228309039) (lf 1144026463994544204) (lf 4228309039) (lf 4228309039)) (node (lf 1876069) (lf 7305649318299359805448) (lf 1876069) (lf 1876069)) (node (lf 3547567) (lf 891802890870849572) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1138821) (lf 3178833) (lf 1153029267752779812) (lf 1138821)) (node (lf 1297089471120080912) (lf 10469507100) (lf 1297089471120080912) (lf 1297089471120080912)) (node (lf 97926681079912863791333380) (lf 137997836484616) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7986864231) (lf 1044909887320358920) (lf 7986864231) (lf 7986864231))) (node (node (lf 83572548509830) (lf 878285499884830736) (lf 882806686598234160) (lf 83572548509830)) (node (lf 59926403915789) (lf 139649654702126) (lf 59926403915789) (lf 59926403915789)) (node (lf 990904631520952460) (lf 85222217875478) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16040943791) (lf 891789696731316236) (lf 16040943791) (lf 16040943791))) (node (node (lf 3288473615) (lf 131952334995520) (lf 1098979471933440056) (lf 3288473615)) (node (lf 64325255864341) (lf 810742499248603180) (lf 64325255864341) (lf 64325255864341)) (node (lf 135804653068487) (lf 129752774836272) (lf 135804653068487) (lf 135804653068487)) (node (lf 7986913385) (lf 1071934784022380558) (lf 7986913385) (lf 7986913385))) (node (node (lf 963870386017198226) (lf 9371756716550672252944) (lf 1044953867785797712) (lf 963870386017198226)) (node (lf 12416630936) (lf 1144014369366474806) (lf 12416630936) (lf 12416630936)) (node (lf 8389369885) (lf 1130533264412213352) (lf 8389369885) (lf 8389369885)) (node (lf 3244301) (lf 972859988790083606) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4630585349) (lf 3408225) (lf 8707836070477622345764) (lf 4630585349)) (node (lf 1026915284114751620) (lf 810733699665920028) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1035945575395639430) (lf 1130537656016338952) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 9076870068535266164902) (lf 9002893888271801679880) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 42334217805837) (lf 107212853706780) (lf 108857020432432) (lf 42334217805837)) (node (lf 1062952877763674252) (lf 123157516910646) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1071978770662473870) (lf 1130504672546062372) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 13577312605488510992432) (lf 8560181039900245147660) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 9731948684) (lf 139648916504660) (lf 891820483728162884) (lf 9731948684)) (node (lf 9002839869819446395028) (lf 9371864818334892130348) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 5973401625) (lf 1044936279022436408) (lf 5973401625) (lf 5973401625)) (node (lf 1040507) (lf 7231871355800711905300) (lf 1040507) (lf 1040507))) (node (node (lf 5972893717) (lf 79173159387152) (lf 140753863868496) (lf 5972893717)) (node (lf 1564843) (lf 123151745351744) (lf 1564843) (lf 1564843)) (node (lf 6510338129) (lf 7305541231908302716936) (lf 6510338129) (lf 6510338129)) (node (lf 3244321) (lf 8560181045397803286550) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1105927) (lf 3211631) (lf 140748628820006) (lf 1105927)) (node (lf 7046750245) (lf 918820090991411228) (lf 7046750245) (lf 7046750245)) (node (lf 57729259970569) (lf 137998105182220) (lf 57729259970569) (lf 57729259970569)) (node (lf 68727060930637) (lf 1107960283043332104) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 112711552868493) (lf 1335380) (lf 1098997064119550000) (lf 112711552868493)) (node (lf 8781505959233624260750) (lf 16107044936) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16309215443) (lf 140754334023716) (lf 16309215443) (lf 16309215443)) (node (lf 16443662515) (lf 6051198666989325418510) (lf 16443662515) (lf 16443662515))) (node (node (lf 46732801155093) (lf 98965710602256) (lf 9002983993249698086980) (lf 46732801155093)) (node (lf 135801968418967) (lf 8855446057362144362542) (lf 135801968418967) (lf 135801968418967)) (node (lf 15034163352) (lf 1130537660042870852) (lf 15034163352) (lf 15034163352)) (node (lf 141304358887615) (lf 8560181044298291658772) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 119309428007061) (lf 117657945423896) (lf 1153056760107286632) (lf 119309428007061)) (node (lf 8389107765) (lf 112155823800392) (lf 8389107765) (lf 8389107765)) (node (lf 1876163) (lf 6789077433839769534472) (lf 1876163) (lf 1876163)) (node (lf 3424565) (lf 747687701318516772) (lf 3424565) (lf 3424565)))) (node (node (node (lf 11208351879) (lf 3539321) (lf 8560181054193896308774) (lf 11208351879)) (node (lf 7046897673) (lf 11543412780) (lf 7046897673) (lf 7046897673)) (node (lf 44535388872717) (lf 747682760227078164) (lf 44535388872717) (lf 44535388872717)) (node (lf 1067481769849749676) (lf 639588118269378572) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 96216999387275) (lf 918828892922937388) (lf 8560172056890246201400) (lf 96216999387275)) (node (lf 62125695672337) (lf 14362312790) (lf 62125695672337) (lf 62125695672337)) (node (lf 48934106488855) (lf 1130534359494672422) (lf 48934106488855) (lf 48934106488855)) (node (lf 8523800663) (lf 828740400520232974) (lf 8523800663) (lf 8523800663))) (node (node (lf 1237015) (lf 774698306382430224) (lf 1071965570347958342) (lf 1237015)) (node (lf 3825655833) (lf 1008905279020531764) (lf 3825655833) (lf 3825655833)) (node (lf 1826971) (lf 138004279394384) (lf 1826971) (lf 1826971)) (node (lf 3195139) (lf 6125057705276382412822) (lf 3195139) (lf 3195139))) (node (node (lf 846763051944411276) (lf 83568521379864) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 17114325175) (lf 1008923970718318676) (lf 17114325175) (lf 17114325175)) (node (lf 7315693605) (lf 9002749773083725561864) (lf 7315693605) (lf 7315693605)) (node (lf 3260741) (lf 1098968476816900132) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1138823) (lf 3375445) (lf 8707755005684329529380) (lf 1138823)) (node (lf 1351843) (lf 117658213859356) (lf 1351843) (lf 1351843)) (node (lf 112163408068740) (lf 1130511267736879112) (lf 112163408068740) (lf 112163408068740)) (node (lf 7986798631) (lf 7305739390291907379208) (lf 7986798631) (lf 7986798631))) (node (node (lf 5033287691) (lf 89619861864464) (lf 1062950674377408560) (lf 5033287691)) (node (lf 90673421238059478307651596) (lf 112162266251316) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1062970472097415308) (lf 891797948437413910) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 9372026984762366017710) (lf 1098955282677366796) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 26939175837705) (lf 10939433032) (lf 8707836081472738623544) (lf 26939175837705)) (node (lf 93091568025198314593222676) (lf 94563637657644) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 9076798002144061571222) (lf 138005084799024) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 7986815033) (lf 8560262105793049591822) (lf 7986815033) (lf 7986815033))) (node (node (lf 1677910037) (lf 79170474868752) (lf 1108004263508508752) (lf 1677910037)) (node (lf 499739) (lf 8265060179407863906358) (lf 499739) (lf 499739)) (node (lf 123160135041180) (lf 1130538761970434152) (lf 123160135041180) (lf 123160135041180)) (node (lf 3260687) (lf 7305739397988488773654) (lf 3260687) (lf 3260687)))) (node (node (node (lf 4630814725) (lf 3514795) (lf 9003056033251550101540) (lf 4630814725)) (node (lf 3691372583) (lf 819740898383806492) (lf 3691372583) (lf 3691372583)) (node (lf 40136939708425) (lf 698139315498287116) (lf 40136939708425) (lf 40136939708425)) (node (lf 860233) (lf 7969885227341442498568) (lf 860233) (lf 860233))) (node (node (lf 81000834017453136398098442) (lf 13087653934) (lf 1107994367903711280) (lf 81000834017453136398098442)) (node (lf 26941189316623) (lf 589888) (lf 26941189316623) (lf 26941189316623)) (node (lf 62128917192781) (lf 1130512369127571492) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507192107241) (lf 1062926485121794060) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1543675923) (lf 83572547584016) (lf 9002902928456405270596) (lf 1543675923)) (node (lf 31339772698647) (lf 8855446056262632734764) (lf 31339772698647) (lf 31339772698647)) (node (lf 5973385289) (lf 140754334187576) (lf 5973385289) (lf 5973385289)) (node (lf 14020088513050675347548) (lf 1098959680723877908) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 3825410057) (lf 85772107743256) (lf 9076843038133824847960) (lf 3825410057)) (node (lf 1466523) (lf 112158508154944) (lf 1466523) (lf 1466523)) (node (lf 141302345474265) (lf 639585917098639368) (lf 141302345474265) (lf 141302345474265)) (node (lf 3211559) (lf 1044917583902015510) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4764803079) (lf 3342703) (lf 8560118003799113007142) (lf 4764803079)) (node (lf 3825524745) (lf 963856087936303132) (lf 3825524745) (lf 3825524745)) (node (lf 57730333745161) (lf 1130533258238197772) (lf 57730333745161) (lf 57730333745161)) (node (lf 110016382146554406048989228) (lf 9002983960264349253640) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 112711552966797) (lf 14362894422) (lf 1071984262045827120) (lf 112711552966797)) (node (lf 62125695688749) (lf 117661435084876) (lf 62125695688749) (lf 62125695688749)) (node (lf 64327403610181) (lf 1130504672680280102) (lf 64327403610181) (lf 64327403610181)) (node (lf 9224480056519836713138) (lf 738668407435853838) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 86321931657363) (lf 112159850332176) (lf 9003056050843736145988) (lf 86321931657363)) (node (lf 9076653869361651925158) (lf 7527091336166825705524) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 778323) (lf 1130538759554515012) (lf 778323) (lf 778323)) (node (lf 9445881521099733975230) (lf 1044916484390387732) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 972878684850667668) (lf 139648178307096) (lf 1153056760375722092) (lf 972878684850667668)) (node (lf 12685058221) (lf 1008923970718318664) (lf 12685058221) (lf 12685058221)) (node (lf 1892547) (lf 8559964864919107715080) (lf 1892547) (lf 1892547)) (node (lf 3359035) (lf 747687703466000420) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13356032135) (lf 3391869) (lf 1044926379995037734) (lf 13356032135)) (node (lf 3154485291) (lf 11543740460) (lf 3154485291) (lf 3154485291)) (node (lf 100344237589254090412032012) (lf 1130504671472320532) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 13503521126143666995246) (lf 7969669056758351577100) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 11745239183) (lf 95668450885678) (lf 1153029269094957112) (lf 11745239183)) (node (lf 62126769446929) (lf 139653010145376) (lf 62126769446929) (lf 62126769446929)) (node (lf 65426780905495) (lf 101165472088112) (lf 65426780905495) (lf 65426780905495)) (node (lf 140204310421719) (lf 1098956382188994574) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 10256777027746147745798) (lf 774698309066784784) (lf 8560262136579375169606) (lf 10256777027746147745798)) (node (lf 3825639449) (lf 963869282075836468) (lf 3825639449) (lf 3825639449)) (node (lf 2056395) (lf 138004682096720) (lf 2056395) (lf 2056395)) (node (lf 3318163) (lf 7305649325995941199894) (lf 3318163) (lf 3318163))) (node (node (lf 8117414155484147122316) (lf 83568521445400) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4362543153) (lf 9371954913417183887446) (lf 4362543153) (lf 4362543153)) (node (lf 16443580645) (lf 7231871349203642138632) (lf 16443580645) (lf 16443580645)) (node (lf 3211591) (lf 7305739405685070168100) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1204363) (lf 3359063) (lf 972867685371740196) (lf 1204363)) (node (lf 1351717) (lf 139648446742556) (lf 1351717) (lf 1351717)) (node (lf 1630279) (lf 137997836746760) (lf 1630279) (lf 1630279)) (node (lf 15638257863) (lf 9002839845076273135624) (lf 15638257863) (lf 15638257863))) (node (node (lf 11476787339) (lf 1080971122617221136) (lf 891820483057057840) (lf 11476787339)) (node (lf 130303739125901) (lf 131953475846196) (lf 130303739125901) (lf 130303739125901)) (node (lf 14966907023) (lf 140754333909014) (lf 14966907023) (lf 14966907023)) (node (lf 62129856946225) (lf 8707691942095406694412) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 44533509398541) (lf 123158389325896) (lf 9003056044246666379320) (lf 44533509398541)) (node (lf 103916265447589) (lf 94566322012204) (lf 103916265447589) (lf 103916265447589)) (node (lf 1777753) (lf 17181925424) (lf 1777753) (lf 1777753)) (node (lf 7852466233) (lf 8707538824106122330132) (lf 7852466233) (lf 7852466233))) (node (node (lf 1677910025) (lf 918813493921644560) (lf 1099005860212703312) (lf 1677910025)) (node (lf 417835) (lf 1144014369366638646) (lf 417835) (lf 417835)) (node (lf 8523604055) (lf 1130537662727225452) (lf 8523604055) (lf 8523604055)) (node (lf 3162391) (lf 7305793441184017317910) (lf 3162391) (lf 3162391)))) (node (node (node (lf 13221568645) (lf 3228003) (lf 1153055656032239652) (lf 13221568645)) (node (lf 819750800901554310) (lf 85766739329052) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 57730333745223) (lf 1130494775330652172) (lf 57730333745223) (lf 57730333745223)) (node (lf 15638249700) (lf 9002902895471056437256) (lf 15638249700) (lf 15638249700))) (node (node (lf 112709673787531) (lf 548928) (lf 129749620490288) (lf 112709673787531)) (node (lf 61026049777679) (lf 15033172032) (lf 61026049777679) (lf 61026049777679)) (node (lf 53331750363153) (lf 1044925283906158628) (lf 53331750363153) (lf 53331750363153)) (node (lf 1153054011731837160) (lf 8707836057283482812428) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 12013723795) (lf 8855121781696298680336) (lf 1044942872669454404) (lf 12013723795)) (node (lf 93696104730989123407855654) (lf 1008901980485582894) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6510288921) (lf 138001863278660) (lf 6510288921) (lf 6510288921)) (node (lf 114852565098911132447113276) (lf 1153022669609173012) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 84122774184073) (lf 94568200896536) (lf 9076897081329353392216) (lf 84122774184073)) (node (lf 2056347) (lf 8322187328) (lf 2056347) (lf 2056347)) (node (lf 140752589668572) (lf 9002650693891923230728) (lf 140752589668572) (lf 140752589668572)) (node (lf 3375401) (lf 8560262110191096102934) (lf 3375401) (lf 3375401)))) (node (node (node (lf 2617434119) (lf 3482023) (lf 882796791798988838) (lf 2617434119)) (node (lf 3288637449) (lf 963856090486456348) (lf 3288637449) (lf 3288637449)) (node (lf 1679563) (lf 738675560569667598) (lf 1679563) (lf 1679563)) (node (lf 132507057823949) (lf 9003056017858387312648) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 7527046286980976582794) (lf 16107724912) (lf 1071986461069115440) (lf 7527046286980976582794)) (node (lf 35737416622097) (lf 139651667968076) (lf 35737416622097) (lf 35737416622097)) (node (lf 64327135043605) (lf 91269867634726) (lf 64327135043605) (lf 64327135043605)) (node (lf 7852433461) (lf 738668409583337486) (lf 7852433461) (lf 7852433461))) (node (node (lf 99516339658901) (lf 131951059927056) (lf 9076861041537218084932) (lf 99516339658901)) (node (lf 9076653868811560468630) (lf 918833285130879028) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827037) (lf 138001997496390) (lf 1827037) (lf 1827037)) (node (lf 141304291786976) (lf 8707836061681529323540) (lf 141304291786976) (lf 141304291786976))) (node (node (lf 237595) (lf 6715425574329711493144) (lf 237595) (lf 237595)) (node (lf 1564735) (lf 1144037459110920264) (lf 1564735) (lf 1564735)) (node (lf 1925283) (lf 6125057697579801018376) (lf 1925283) (lf 1925283)) (node (lf 3440961) (lf 9076545771971115532324) (lf 3440961) (lf 3440961)))) (node (node (node (lf 4899151881) (lf 3506557) (lf 8560262118987189125158) (lf 4899151881)) (node (lf 11745452171) (lf 11677466670) (lf 11745452171) (lf 11745452171)) (node (lf 100344827939109294114897932) (lf 1044920335634071572) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 140203907735783) (lf 7305649320498383061004) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1187857) (lf 98966985932852) (lf 8707755016679445807160) (lf 1187857)) (node (lf 16308936883) (lf 783720897457799212) (lf 16308936883) (lf 16308936883)) (node (lf 119311441748119) (lf 108862053597232) (lf 119311441748119) (lf 119311441748119)) (node (lf 140204310323383) (lf 7969876223440722624526) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 118207768879251) (lf 6715425569931664982032) (lf 8707908146763358076998) (lf 118207768879251)) (node (lf 532537) (lf 1008905280899776564) (lf 532537) (lf 532537)) (node (lf 6510321749) (lf 138005219033168) (lf 6510321749) (lf 6510321749)) (node (lf 3514795) (lf 9076536757075279380502) (lf 3514795) (lf 3514795))) (node (node (lf 4362313745) (lf 918817892505059352) (lf 4362313745) (lf 4362313745)) (node (lf 680003) (lf 698136016694919176) (lf 680003) (lf 680003)) (node (lf 15906676933) (lf 8560036922513145774088) (lf 15906676933) (lf 15906676933)) (node (lf 3342663) (lf 8707691955289546227748) (lf 3342663) (lf 3342663)))))))
set_option maxRecDepth 524288 in
private def p34880 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4972998c21904894cbe310821906a60912996c029005e401c995c4010bf2106a994c6bb20554c9e3229024a64b0ff430a84ed08494c8e9229026a64306540e881cb203e3ca4277813726214c7e2b5848c8a07140c27f857aa63b19a498dc5db0dc54c661fd85f109ae1042945c71f204d146e201928a8a3314642b4851aa62f03dc76f5315800a03a2987c3fb00c210d427b930d261e05e2989c60325192236200888ca6230ff42128177261f0ccc3fd530d8c2a13dc212530b838e4c26033808c86bb18a4035842e86b70d6c1d6835ca60f00e409492d0a60b01640bb53038bee18fa980c8630f294bfe2f085d525fb141c21752fb802200340c552f9801a0632199c8550f490cbe19983a5065d489e03b9226a5ef168c2df52f58b561a143a9523787e248da979d2f316d20f4c58352f387920f0c1e28b0e832315942af83ef0ead063e0c88019031d4bc610b804304554bbe1c1837f13c11bae22f84a68dcf1bac2e686e68ce3007c06191ee8cdb19c42e5866ca5db1cb42c680ad08fe195414b92eb90fa1f1e42f87c6977f1b7436f8bbea5d3181c11952e7828a009a972c09901b14b8697089d2a5c7228c10288bca5c3081456052df87da0d5296ec5e3004d4b6e09c818ca5b317242e58696a5af15b425352d5a5aa467c8c7871f22114b5696a91950e3a441a96ac7210e36443a95dc13902d1434686892bb1cde046c77952d3813203f2968c09901b94b3e39887628e1b1b2c37447098e12175438652cda17e430434d90bca5970864123c62b048d4b262c8926a8b87157c2e152c78b4616ec2e1c563094910762008591083917062e1855f0b814b162c9926aa5871004301841ca5834b04961820b138d4b0e4e892c1840e081455f52bf8d0a1d8a95ec34b0a2907d60f081f483f307e410281ff136d07e64e381f9141d4aee08781031d214ae604c80daa56f07940f080daa1a3044408e81271cd9426e84d90d0a56b086c13d8026a37f03d409851298c32108e1fe8422882b100420a511ba2521c7438d911aa25344a439091bea5670ff40318424a563100401f841ca55f0bec1e052ad8246045475a4dbb822236ea933c1c724cd4aae389871122294aa60248164a54f086431385e48e9f1d3c3b047778f761ddc3fe8426a54b050427f84d4a547168c25352a18c4e01a4121529f811a0244032812e935f26bc4c686db130d26be36e86df135d4a764398784a53749ec40752998fea21c43c148839106221440b4d3588aa10ec60d4c879a6a0c2c643529782a21b6c643529580ca129a949c4e1252321ec40dc86b10354a3e34a80fd094d4a36200928b807e106a944c5e50e661b442bd52878092106a367c6cf0dc54a161f183f890d321ec393877b8ef621a2941c3c90e714a0616e8237209149fe2c18736a4fb0fec207527b90e21fd239cc72d0e7149e608a812302423a4293bc06500d6129a634ccbf0492339239bc72d0e6d300e0379270980331a46018197180131a60d5819f18d149d639683cf0e7149ce30d8638a4e301dc253526f84c240222f4c3fb0bd2111c207526d8bfa1b8a935c5a30b75038e09c816481bf037c00780e28aa71cc42d487010ead11fe1e986550e7911e623c855308fd47a62bf85310b6505b62c6864f23d1059e0b3801102d949a610b803d0c0a0c8c118409181220034047526780ce023a932c049082d1dc600587710edd498e8f2882ca1a3432484a871921b5426e84d90930e2e434284dc7210e2a426a930c3f10eb5497e2fc8414a4bb08641a38244a4b7141421752598432188412152578bee18ea92ac6290d960d2c385525386060f02928c2fb06ad493e0248168a32f465c88391090e2a44428cbd197231e1c648d051978e421c5c8cb475b8e621d6a926c401042e012c013524b8bfe121420e484d90e22132924c60700961062923c82b0fe14916365870a93ef13644fb47b382760f023bcc7790f65028e0f280a2904b215441252438b22490622f848ea47f18ac122523d827e062a91dc13903151ea62c987a8a47309e416552378e6216ac34a8758a46b08643168246a4671fb4918c8630f1d48be3f7922d90aa1e72915c6cb0dc51f4e2c8848e8f031e043e9522990e61faa913c62d0489207e442881e8f8b21e43e2522590ee20ba411c837104520863bd8820a3bf16548ef47558e621d52911c6dd079e1cea910c6470cd1216642c86b0a43f1f3c435887aa43b09e4163485d8c3a18e2321c5c90e0d190632085c90c852166441888510b11df63be885ca4030f44900521ba3ca21d2907c3cd241d0b3e1da82cea433034c0fa5217843608741e0521584f20aba909c4610af5484631a86b2a3db1cb48f6520f8e5a163c36e873aa41b47e41fc47cd90f21f32905c405080e15ea904c525099a1392903c4cd09f548168f386b4a407194414b52018b1e194439e51ff85f647f613c83d7078147ee39683750dba0fe439c91f990ee1f728fbca1113922a548fac3d923e7057c0f951f183fe25528f7c1f503e20f640b451ed8b1e1cea446c60308351ed643887b4907722341fc87e58f021f923b6c76d1076171a3e5c8850f9547ae09c8026a3d31ac439e91e790b621de43c8876a3cb221444151e387ae0aaa8f0c883110a1f6a8efc1e101ae1ea61ed81f48eff1dfc3d441f383c207ca8eec64b077615ea8edc4630949) (ReplayFast.packedGroup 6 0x4a1a9a5c401008a106a997d021000e10dc99c900693c717e480385e713c600d420953218eba066e2d285be82eb066c9b34005800a05d20cdc7d70336407a4f2c243113303dc04847d7800e40842199361200d066e7fc90210fae3de481086211ff222646f4863f2606409c990808d00763ca419789e3061e066c4f25321a04e3fe40e68f29065e278c1878a988faf4c8481487d70bee4db23ebc35120410e8644287d707414c8699790208f5f06542a5420da0524c0c9b64007800e08340358de900ee4d52106c0072042404410687af00d23f5c0328edf1fd20adc30c80671ef2013c0879321203e1e560d18794a6433fa476f8f79056e1864990821526e608e419a838ea65b04dc0ce84d9006a05523d7d0210f5e001a982c3d70661496e36587048f5f1ebc7eb93531bd1278e2fc85f724b6401a3d7cde9041a013c00d807300de1ebc0398f79033e0834996806f1dbe01cc7bc9011009e04241fe80810f121f643ff930d20520d241c747afa0223de46f48edf032a1884996810901021e2498287d909d613dc3ff90290fea0d24812870b0e1209042e686870c750836106878380d24d9a106cde90f063fe41068073269508367fc82571fae3fe47bc81a5265a013c006801900de3b7c08480810f0e278c43187af02ca079c10683f71fd14c5618784df02a94c163c487d90ffe10861fe842093c7188498189e28f071e0c039879f9fae3fe412b8de88f0737a4982804f1ff237a47bc82571fae01bc76f8621032a006c99680810f0621c43c8879f269e01bc76f804f066a4c540ba534f84820ad407653059ff24c149a5c2571fad4c16037934e8f1f0734993408f8ba6199a003c0071bd2023c07f808b00723a0408d8fe8811f001c6f490210f1e023a4ddc219244d1e3e30f8403085e1e3c97e85112676407a3cec1bf01191e3e30f8403085e13ac7bc93632606103c320863f204e401c34c85e70bea0fec811879d011a00a401d80391e523a0426f847308221fc43f6882b10c621243c789bb051a3fa24ddc657016a191404a934a8f3b401c1fd9027032a07440e5901f1e52135c09b8035134210443f487ef10e221543cf879d260a26ec76f81291d014d8e7fc861f0c7e17dc813936326cb1c7c80f5363a04e3fe465d9362a64f00ec04349e39e523fe4813832f061e278a047d011000e37a48109365011e4c9c7bc8195011a00ec7949371035e407a9b8d3331fae19047f4808d00723a0401d8f29007e401c014861900c60ff40f49371084a1fdc3fe887310561e343dd9375066a4bea9bac61900c6085411c82b905a240949ba80b8a64f0654046803b2057065c794408fa042001c6f49365011e40424fbc6bb24e526ee019813709b207a40a9479580ba0ff4277842526221fe400288630f2a039a047c9bb0116023c01f803b03a2401c794901f09b226824ddc9f71ef20714046803f007600e44dd49f7a0563f5c30c8063264e3a049bc808d007e00ec4ddd0071e5226ec4fb901e93773ca47408cb903d226ec0f885930a9d4de61fe81d10396021480f8f2909de04dc01881e9084a1fdc439879b02a6136c26c9027200e17dc9bbc40108354c9e01c9321011940ae32083fd0432188492e82450c7e4c0c7bc83350692179c2fa902700c240a481186c90c2a13dc98687f70ff621cc42a883d0f4a05e4004932720554dd623986b720454dce1fe87bd0fb21ffc212937189d6152a9b7c42301d64c043fc536d8e26409a9b3cfd726ce3fe29b5c5f724554da631d85e5050219f4165536784a23fa29a8c7eb10e6018c9a853659ff23fa41fb8ab6a6c71c4c8145329a65240929b0c62126711c36438879e800f1c34003535f8ae2144a9a4c401008a4d229aec45f09554d6e3228656a6b30c940b352fd8c3e100c97e53578bae1764013534f82123b7a9a4c48908314cfe24384830af54cf6285857aa4b7137c8134cbb8806187492d47f58c22108a386c1211fd1001e810800726aa179c1a8c6210c7d0d3699e902283db015c992402f869a0d441e04007a042001c99f862126a9001e9aa87f5000e00bc814840f200e407c30f840320460864122824326920cd41f68ff924ba0d047bc84f103d900be2079007005e407c65d8fd700aa095c7fc870d0fd621cc3c281b9010132ee30f8219269e0912207c61f267107b60d38053197632e41fd802f01021e143c1887310e21fac3cf9319081e10440bc902708e6136409a8e811e520104192802702d6026c0f683c0a69f0d2444c5317a53a020244cd34f1ff1001e3fa861f0806408c217863f0c824c0c28385050ba217e48138f792052401c364805307f6001c1219354800f1a6415a8689204a19143078677109e215c43987d9107a1e642e38007113203ac98b47f5a0224d3c7fc87f526ab3f5c9a9c2531fd14d463fb91288feb015c1fe82190c4249741228f79069240a498687f510e21e0c02b932d033e02029a7c2691fd14d362fa863aa69740942508edea67f17d499f53498e3240a29a3c6470cd54d161a48244a50f100494353438d7a18ea9a0d31b0ccd4cfe31d933d8d7a40aa99dd0290e224c0c81353398bf218fa33cc6990e821a148128645057219e2386c3fb005e104498c84d90e1a409c1928f28a66f1284098529da53a1faa386c02f2632409c2fb870ca66b17dc37453278b8e1aec99353338c42)) (q (ReplayFast.packedGroup 6 0x5160f181448daf1ccc36b428384360a0a3a9c7310ea51d5e39887568eb31cc43ac42438432090a120c219048107be0f081ee83e307840f841f783c207da119c217046508c610b8230845b085c116422f842e08ba11fc219047d105e20084168c971cd4325442f880610ba183c21d060d135620384d48457085c11547b987aa47b220cc40108311e6e0398850868716ac1a142458c5209122a9c07326650ace1f7855282f301dc91a417588024922003c00702f20acc808881900c63f5c0ba8fe904d6278c7fc4459804e175c12141758566404440c80631fae05e40ba81c50f723fe2159c17502f20acc80f81c710050ace0bc80070e421c5438d8ff92052409c288925482f305e47fc81751ef2001c3cd806108b24042156c2ad074e0aca4f2c56309551e6e40c817502f23fe400384598f36116480f479b82f21e6a3d2c6890d811e8e0a381d682f305d480380691ef21e8c81581788f4705d43d1901f03a2401c03482191ef2018402c90111dbe18b44f2417982ea1e8c80f81d1200e01a410c8f791032100c316922704860cd43cf808d012210bc15a88991e5200e407f84eb1dbe04dc7408179012a1e9499480ea8f4705d4803928b0f454cb63d2932990aa1e5a0bdc17b0f4a21543cb80e8a05705d43cf902a88b34c4422c532381ee04ba988c4030a0a0d7240ccfe9000e2064988530f8c8e199a40cd30f26463fe440c819513c54c8e1c188188f73001c39087b9203d4c3e40c8f7920563fa4003930f262309547eb530f82ea001c9878ff9251640a43879027064a1b9a987c26b000d4bf62af92e78ac6129a8ffc5ff269137a61f691fe903305d40038819203e1c8438a8ff920524a2c6f48fd6a51701a420d48199032401a3dec7d90f7920660ba8819247f01a49b147b98e2e40a4315850906a61ee2812c4610925408e0f480b2a043117c24948199032401e8038fd68f83188c3e05007800e37a612a8fe8997300fc985484f8c8e476a40cc84f000e05d4034841b205220640ba884f00d2404400381d1197210d4046803f200d32e60ba884f00d2106c8148f29000e40443068cb91ef204dc27b9310997305d40e889e3868e0e3a42bc7f9260203b2429c137261d214610c8353247d213e7fc800704d63fa2423c5710a3920f610c83490c56090240cc715203d201622f84a48ce31654338441b8432106a401c5070a951fc643c88188fd718ac1a492448faf04f42bd441187f610423e0c7490e09091e039821906a6091a0bac1751fd11ee6003871d26451ede2fe922a8f471e8c003479b8f36001a3b7c2190edd1e8e38a90288f4303e4013479b8e423fe23c1c1c90a951dbe1a392268cf302742bd44598e2e40a20bac1751bd1106e315934486871a54930420d839e152a0bac26d000d002609b819d02f1001e81081750c3e4c0c8138007203e00247bc8245083500267f481752042001c80f861f2606409c20d820d0f0637a40ba806b20421e7c7948007203e067409b800900be187c31f85f5204617342079007080610bc2758641068605e419a87070cf2213c43983890f360c24996434382ea408430f84030f0637a4035842f0a1608343cf8f29026e002402f816f081e401c01a863f0bea408c1fd85d10b9a190410a8cb90f421e9443988550fd61dbc42989e3001619e423980930e0e3a041a1803925cd001e003820d0f0637a40ba806b20421e7c794840f200e0fec1b0861f083e147c0e88459011a200c01c88371d021f043f882728f3f072c9aa4783a6a60022287c50f26791dde38585cd0c7d127e03a92fc84e3127c2bd4245880601d4288842e801305d4810861f000e3f5c03b820d043209141a4841f00120d8413887c30fce201499d845888371c448144009800e01fc0ba80772042187c106925d1ef2014c9819027043209141a490290d920cd412182b5080610bc275840f0c8218fc80386990d12179c2fa83fb204a408c30786450cee213c428887310c620f43d18008841b083480f8ff90eee4a2a106d02102ea106c035820c8837106c3cf477782ea4084254c61f2605106e0ba90210c3e01dc7fc863f0bee409c9b2902102ea08367fc861f19760832004c5c7001205e20bac175009e40441fe9021083637a4033806900ca3de47eb8edf042a18643bb861b0c3a409481482bf09ee0cec25447779fd2106c6f487772042001c8089339200e10cc80f81d1012203fc31f85f5204619040ba80651dbe01a47eb804f265212b615b8619095a215c3ec879901d91dde0ba841b0f0637a2256c6450d3e19da20dc175000e404421b9007204217e400e800d083512a63bb8238831712a42b584ac82eb40441fe8007204205d40c5901f088210cc3eb8de9200e3f5c01f933900c61864046861d032a07140e590291ef23ca42768137067605e43d288550ff6109a3c8c8710f210d36431885083170ff48108fe9265e07443209363011a1a647948011007e00e48038e810fe2182c310861b0c3a3f5c8129029042a0ae43dc80631ef2062c11c87b710e6211c1a69367851a17b4239935a83170cd40c547b9842a018409b833b09ee08e43dc88550f4a065c0bc47f1a042190434c863f0bce17d4811828d08e6278c3f8882b1092195c3229328a65f3fa48108de9265e18841298fd6a65f4cbc6f4417582ea40429b1c1cd26ab00ec046534f8bf2) (ReplayFast.packedGroup 6 0x1c847738ee90fd63b627bfc4f720653cae7bd84ed1efd214e7bb901320362b2a210d2a5123e1e5c7b98069200602cc92e928b0396086401c8195000e062c92f886b0c4e3de49988689066a0d049a4814500b2480c9a984211e5640b4819885320114d4e9329012a4bb001c435935324ca49729a4cf7b1efa3dc42d886ad17b54a967b98797123e4a928f7d1ef1edd4a96003886b26aa49949a4902ca3df3df412a8f70a0074a940034f738f2e247c035835d10e221cc9b281d106b62a9c8f78f7320060cec7e853758956117c9b8c09d01b54db617e8144a6cb1e5c035929b10e621c400391ed24ca40b47ec934984aa3faa986c03901154a9608889549e4b1a243204797800e3c9481581d10f2e4a940c592fd0a8e19048eec5a30d7616fa3cbc06b10e221cc3cb844723ba3ff297fcfeb08723f9a97ac06901154b9e30e925a9e5b08640134f259e5a3c940598039082e1bac2d18546a46708643139331004e3f4e18081449e5b3c940598039000e4cac43c4f25816600e49734e85a3de3ff47e882551fc539ae2ca81f08167247c9a49371039a074400381950166001c735936c918748cc95547b181d2230c9bd4797a6f23f4a059ce6b01664c3481492f481673a14796805925fe10c473e8f25012a00c40f480e90f261e5c3c687b1016612c410752ff80b2401473f9365006611bc04a80b30f161e440744f2d9eee10c47ba4e8580d621c44398e8525fe025410a805b26ea4de41fd844700663cb409b80e926f74c043b95379a01609647fa53759efa111c7ba53738ad616ea9b8c0071cd64d24815936d825e255280dc4ef09e2406a9b3c8130fd949962d88acca46748cc059502ba05601ac43892652012111c8165235800e16c44358bd69e3b1c6c91a4bd99e3a39d2210c4ef08422eb45ec87fb05e60ccc0048f22a6cb39fc0f48f269e3b07a478e5349a6764d229a9cf731fee4d4c7fd53559ede3f547ec93538b6213bc5eb5349807e4bf49bb8417268b17fc810533d8b62404a99dc03f25cf01ac973502980d621c265bc61b031532d601f932a93433dec21c8f76928f32d465b857a923f40a499d8067134221c448f803b0072251c003533b80ce2684438891f007e0044003902b038e0632999cfd51fee09447f352f59dba10c476d49a1934240a6033891f002206324d1d0151faa09547f349a1a052001c48f8011007e00e4999803b128f071c0428e6b13464bf443581f1134a251c4d085211d0607a47955029923e0044033818d00ce4a6c4398007123e004401f80392666071c042902923da39ac97a533380ce49949528873031a40a60e281c720523fea952d2a5202a111c8024e859d0a111c73e526588a21114805491f923e019c003926510e2022c046930b01fe07144358ffb1fee16c421c8bd709da400c3cd92271fa14cbe2d1854ca65314a429f89f8a63b1194255529b8c4a10ba932d26525354c3677184471db54bfe7ed84471fa54b9e21785c926ed4a6e48f8067000e4b9c43c808b011a03fc0e28ed91ff63ff47fb8fe300ba16c430686ad08464a6c26452f58b622692973c91f00ce091497392ed838a0232974cee108a23b8a81ac6ad0d4a40d2973cffb20061c547fe4ee58d321aac9a68ee4a55711bc2f452a5887610c480552a18bfe1062813c60d0d5a409a932c1c70a95497e2b48571094d4976816826b1fd5495605d8026a497164c1ec81f4a46b4ddc3018ee6a403164c0f84e6b82220474735487990f2404c21d902c923f019c003808b011a4c2c07f812f240208643cd8873031621ac313824326620ad4344817d240640ac48f8ee120263fac819805d0c2a108c3fc930101d6024c01385cf0c7a09ac816491f8b622f5c48f8bdb004e02f459182e91fce13b47f852038802009c05f8416a403001c900886b240648642d891ef246a3f3c1fb8baea4931aec320523584a23f9c913cedf0ff2204c26492238d321902901d20324333f641288feaa40710e47f382511fa9480643891efa3ba09641358fcea3db49ac2d189e4a3bb3fb41288fdaa253189c121502ba056404c2189008a057111421c9004a0533f6412c902ca04f108c3fc8813203f13242d6854ca023152c7f548858b461baa005d22d001521e62288439202921ce316842e90e3187c217486ba4d6168c97344ad80b612b20b6c72d02d9218e0f091ee90bf0f4c97648558e6a4772421c3d32405210634f9366907f0ff498648378e1e4aaa23fc72d08fd20d62ca92188e7f1cb439f42238426088a0f5c1df03d510361fd840c88270fec2094239842a08e2212c3fd08491d0e39787428e8b1cbc3a2482b8e5a48023f3c72d24451cee396873a884f0ff4213473d8e5a1cf23a3c72f0e8d1f0e3f387c28f571f9c3d5480b906e20d23ecc83710151e663ec87988f131f643c447fd90561ff2404c85f10111f3e43587ce900f21e44034775910a1dd23eac8850fa91ec642a87b09027218c409478d90e61e323b5c8710ed5171e42185c6905321042e34827907e171a2aec8290ab91dd6413855c80171dd400547738ee6002a3b5c76b0015401e2fe931c8feb01743fa4ff980ea4bfa7f4c1d101210d76201835c83db11040f64fd7842e4ba27bcc2192541101e20392a49e531cc497a4edf80c644a2740c40124c9278e200924a90a3100492f481980e649723d4c1e10f51))) (q (q (ReplayFast.packedGroup 6 0x42344dd87a30c5a090c6f4889c8f471e548e380e7207a00f48dd87a304613b7e3ca8edf238d29462af85168f2b002c073903d0f2317ec386c61f0c7d125e0bf814480171c348c491bb001610e48d4400b9b42368c073903d1e56423401e85fb0462002c87087951e360194094808d0f223b2c24b83d72312039c81e91bb064207147b581ef1f9214640f484ef14a11e568c48da11b46039c81e8f2b211a186401e800b01fe46ec87082b70f2a09447e491271edf019c9764f2b807a01a43b94f238bf608ba24bc0e7207a00f48dd822f0bf6181424b91c6913b08bc3d1c605092d1e4612891268e1b22748e340e781ce00fc386932b238d1c3613090e0841f17e428d40e78f463f248dd915f21c20924846806904c2471c3109331066a090c15a825d224e00dc2f9821f001646a422280e71e3604a476582ad09220a242378b2081cf46ec2d884450346002c07f80050f5a1fa410784112632079c7b591d303964d62002c0590f221c3400280e69dcb457c10f90e11d960ab4248828908de276a3d1c85321c1002e3d1800a8823136420847a380ce43846d18da110a640f401e8f23224e09ac12887a290a70984124825d238e42342a991268017002c765803910a63ba48c4489d913a46ea429cee523763c6c42991a89dcb002c7658edd807224f6032808a801746ec005893d1e3525ae01e82ac927b019405290e1011600fc01e915f207a0ab41448ee5023625aa44ed0e104d6098476e47a3a38e42343b9c6210bf6136e9988243046237a4117419d8c0e08c2005d0e1020a02947e491bb0016136c28c806b011200f401d903d055a3dac144819d1271136e4aa85410a5a24f2005d0e1020a002c7b581cb224e0fdc4a940b1875e0aba018c2ad1295002e0ca90e1020a02547e48059014a04dc01887a303d2002c81e82ad04260a2444a80b102a748c43b9400b9f9204dc8dd803d24d2022c8e9806b09b6462428c815307fa13bc44e800a9e4f00fc20b4f2380ce07140434f1d807a08aa774c06b0115214e2d881110a3e107c4294ee7810e003c07e4ee5888a46a2771c15f07b216540f94edfa376093c12c8edda07a449c93484978e36474a248c4910ac6125a76dc6630d813b66920845f0abe129276bc2c322513b5679584ef1efd3b4626986d302893b3e14f864913f139d609c924e9ce30bec1944ca98c56090a140c2810bc915a62b48571095532960a2802697b315bc2bc84a693f3026c14149a3a0363dda076c05901d926860be8026923f03a423787f680b70adc089805b012a00cc23780eb0f261e443c6880f016a0ba426248c78c3617d435b863a91870954816486b8bea49ca429c86b12b917a62f487f7a6ce13123dfc0350222025423790228f630fbc1e044dd8da21f02264c6d10e1502ce2c8848c812f025c03480b308430244106c08d02e300e409740e980664aaa04bc0971dae05c48148edd1daa247c768842101663b7c3fc8813012203fc00380e90346132477040e99dba001c4fc84ef03163b8430d8ee5203d025e0b89029084202cc48f80971ede27240d18fd903164bf432091dd0a99025e10680070166247c2108171012203fc814807910a63b7c3ff87bd0ff24c043fb92290c32017431888c306c227240c5861b0f624c0c19a8239056e32a465282731fde065c3df80e915963c8c000809709ea13cc9a787751fca13742f884109187272407682b703423f8a429cedf0ff2204c04880ff10a61326320854d0d321322106c17120523f547f382b7123e02cc21093331eee27240d1820d20251ec65658173154d05c60b88ed51dc6095476b4171800e247c210817123de0164059809101fe268c4e481a30f623f6c7e790271fb11ec602c8edf0ff24c0407682b7202113262d684c882e31084059891f000e01ac048808d01fe00a401f80390076230c02c89c91596231c0b887b1012a065c73848c39efa3dd473a8bd9012a11bc461487984122b3242bd37b01d5205601f87eb8bf21062106c6410fd6065c1068f268fd727043ccc68903151086059854b08411e5e2b585be884302cc003879708424ba4770902908723b723cbd02b007e150e034808c895b187431f44218166001c48f842110f2024407f902b007e17e420c846713424bfc09791ff0a8610e47ec902f095a40c430d863e8a8701640038fd5267a405c15b86ab01da131c3cc8814884340ac01f806b011902ce3cb8421039a07440598ecf1db2150c3f58ee30c424c0c1978edb1dcd1fae76c826b1dad150e76c8ed704a23b52059c42103a207347b987970166247c2a1900301fe020c77487eb00ba3c747e888571fc53c760c5861b26060cbc54a8371156d3ba67938ff726661884981832f20323b6e1878a948a87073401c854300d24bd4003818b24be189c464824324661a2405f8465159e2b1c25384b70b462b32412c6890485150e0e88e8488433dcc2108edd123e3b4477084ef0f2e48d2210c4211ee61e5c80180830a861fae31082431e4a062a2a1c91f0f2e3dcc80180ff08421fac0e5882500ba150c7ec8feb10af3b7c15b885690a73dec7b785b1244d209679388530c3a4c0c99c9019200a137c56447eb8a8648647fd4543800e21ac93244219ee61e5c0598039032a247c00392a508423b447718ee11dba18342778061084a1fec41285b11e3a150c76d84d70e2a) (ReplayFast.packedGroup 6 0x1f94567837f05e60fe494283e507c22a045698aa70e6233dc6f453db956e06445678a950dba0dd437382f321314f2655b83c903222b3c56687690406082c2c18a1112aa0f6c8ef80cb158e499456481ef096e1cf436d8533028e057c9e488c98dce47020c8cad1032a2adc1e4819112aa47c41058a11159a0f6c8ef8593158e2b248fb81f30b1a1b6c1ba87e7028e231644093670fca0e6417883f883232adc46488c527b628441018acd27ba2a549f28ac90db647bc43a887b23ca1dec9f48ad327321d7428f854515960644393872307ee0dac31890e7154e1b1c9f5c6f90dfe196e330865b0bc9064637686f303222a9a9f4c5630abe158446488c507ca47442cf8acb0a8a4e2c3a18673095603d407893e905fa056424b53e9a762009c9ebc08502654e2e2af85610dda1bc49eb51d18e8a474437686ef154e2b2c2a2938aa7cb2b248f7887523ca4f8c2a28acb27ca16fc3ae8ad327cf0f949bfc59f26fd4f962cc85a527c22b4a9f1d3990b762b4c2cc85a107ca1d143778acaa7bb2adc9ed8a110b1e0f241848375241e1b7443d887f0f9e1dfc9ee830915921b9c0a88f3d062e07ac10f80a5055a198c8188ac708de43ca9f0c6ef27bf0f943a253dd8dce443a9edc8c907b6032c0f7815f278604ca9ecc37125094f5e28b8185154d4ee632693b924c94f5636e93948fa31f4456453d3a3de2b229e8c3cf0dc21cea9e7c6db15914f3631a86b48ceb19d40b653cb8b3a47429e4c51f10f621fc9e3c81b101613949e2c5570b654f0e1ed80cb03de055c0ae8083256a4dea9e0c6850d854efe2c885baa763031c9d853bd84f203dc34a83f105954eee1b882f307f14ee62c880cf26a14ede76b835aa76b0dfc1fc53b38cea1d1a9d8c0bd004d4ebe07880a2a75b0bec19653ab8b8216ec2d28760a7531dd440d846988d213829d3c5ff26ed4e96906873a8f031e0440e53a38dc24d9a9d0c5890e4e46a439d539f8c9e4e761fc91f90e794e6e0678132a72f164c9cb53998eba17029cbc7a903e601040608157004d4e5617c9367879e4d9a9c9c24102f21a440c553918c4e09029c7c59303e54e3634383f1058e01bc165537d87b64df279bc26104ce3cdc0e58e10a717061428b53898d120b1a9c3c24d20914e1611d80f305894e0e3d5881ca7031f94437537f8dde1d129bec59320794dee06581ef055e0aa40ae93798c0208c29b3c3150f9e21ec39d53658c6a0bd435a53598dbe1c9a19fc237067d4d562d085450b794d4e2b0926aa6a34dcc24953498a8a49aa99ec06f004d4cce25d816ca63321fc40585b2a5ff474436d888710ee49fa976c2610e554ba633180cf055d4aae2c487e6a54b21ec3bd86350e55327603a923a90b321643a34c2f985e067c64e529f939208144aa529994222adc0fd89c8a4cb2b3c3278ac68fa30f3c3708151062a1f443e7877f10f607ac39f80a50c9a0aba92ed21f0629493e43b87e6a46b0cc4913c3b50555486605281eaa407162436d873aa3df1b6c3dc51eb8e4e47763bd8888a3af102c2919150a3a71bd43a251d187d21bc43a251c78796161c05791bb82a207aa8d4c77b10f5462631b8acea2bf00f404648239046222a893c7d910fd4386302822ca11b21ec3bd872aa07b032c0fa5033855209f4333503180924a82815c5fd0dca176c3335027808e08aa80fc5fb0459406e116822b0b92003412150118b2607d2804c5fb200700f41174ff78bee17e48ae4f7380da47aa429c4bb10a53b5e0378ed69ccb181c025822e9b47010c1174853a6a249f2016c0471b45002e42991c71ee6002c73290e1005a3fdc12f903c9ff700341184ff78bf649ca7e4c6070096136a7bfc22f1efb090c6f49330890f121c7bac045082d3dce870802d1ee6471c35d91d69ee7002c1368e649ed70a0c1e04f1b8a0e21ca772c32304613b7e303804b26ed3b2e28084fd0af5204e024888c84e3126c138478790261e1a6d1c5fb196f0c8411847738be649f2027c2fb06b100b68e8800b1cca00b442991c70ee632dc7658043009d36862fd863e996f214c8e3802900163994870825304d2097c08b908d224e40f42a9804b008e3f248af8f6b00a606640408787102646a40058e65022e1a9423784c48ee71dcc8c4800b1cca103c8af84492351214e0058e6504da43823fac62d04851dce0058e65087a46a2016c00b1cca00b4027d03d04be4382016c00b1cca013c893802d211a094c870404f8016399413490e0805b474487091a9001639946d18da1024a09b48e385fb0ee6154c118804f00ee01bc7e4832123123c6c7b5843d005a06643fa805ba5320202005c05b0072002c76f912703a24384046806b00d20194846824904aa40f48e385fb196e18fa3b5c1d10119016e8d4800b1dbe449c0e8805b007e4a7a02dd0e11d96047c4298fc922be0fec019846f1dca3c6c04a80590ed601ac0349189211a10c402d476b90a63f24765800b1dbe449c0e890e10f3e02347b5803d026e40f410982890ed61e2c05a4ee580163b7c89381d110a63f24032879f011a3dac01e81971dca40f2429c00b21c24c2c01e885320793b7e8708edf04ba40f276fcedf21c2368c6d08f2b04a2423276fd1c704d6438244ec0650252071c04447a3807a4c2a3cac6050461039e17d83ed06b1002e6d18da12376039c81e803d001601ac3ca91c71dbe)) (q (ReplayFast.packedGroup 6 0x9c200943ca86f511ca1b8c54a89315e42b38492a88f0a241468cc2a88b0ea41dd82af0af2159c6879447188123b61d483bb055e15e42b388ed1a1e3104a2294478926329c14788ef08e2340aa22c3a907760abca1a54438ade50fe20184a6a86b078c0f2943e91db50d41d483bb055e23b42bc85670926510c61e824904aa30e47918c50a887078c0f2828d11de50f4238924d19be51061248006a87f08bc10b85cf004d23be0f181e511de23c4013543da87a11c42368c46a87b31342398d3ca87350e4124825f181150e66508253180931a6634826104aa3282a1ac3a907760abc47681e303ca33a4a1a8027042e50e2a1ac3a907760abc4768ce9286a50e61248cc291db15e40f1856703ca086401384010b9e12544768c55287208bc66154398802352414488f118bb11bc6b848ed8ace15e4200849511da0a2c478943918ba50ee1308c5098bb159c2bc8401092a0a2c47894390b9e27dc62e5439880211cc2388d3c91db173c20088ed051a23c4239822f196123b61178c3891d7078c0f288ed11d6009aa1bc28b187150d62e7822e9f9318b403b8fc8a847082ca115433864608b2a18c6590cbe1792a17c21b04320b12a16c27f059550ae2008405091950a62cd859d17891ba62ea85c90dd10e56301881326ee0a6606981f6852b0a641ca8294908f169c42384aea84f1674562542592a6508e1008a0ea84344fc723843722d5507e21884491c2d507622484471cc5506e8a48e3308aa456aa0cc0f50856062aa0bc66f0d8150563678328a827157c2b19218a81b0f14169940c859b4e9c92042c9859a0ebc16453d187b24f42a08c0f70d120b2aa07c071085d11fe2c0931908fd503613b8296a8171d743439400a7bb1c049ee54098a8a4b12a03c5fb046550163a291dd26b30dd49ac540387de1c2a79bc6ef1e6d50061f88758a7ff1a1c3769260a7fb164c8fa53fb85ca0fe29fcc0a5028e48029fbc0cd03e14fd63158240a7e7160c3f3485f84ee0b5442f53f182ae4fbe2688144a7db169c21586eaa7d300ec04553e580de08fa9f1c9bb03154ebe9d7887aa7bb06141ac53db8b464d7218bc3cb04420de418b53d388ca028a9e8c15f03dd4f3e300822e8f570f448e386e10f56220453553c98b1a1cf29e3c8690f712a9e0528aa6a7733fcc871938b8c0208b294fc23705814a662c892f6a43f487c18951f78b264bda8f8c591264106460c88ab695a719441e986dd0e7221ec43e87cf0f8e2b4a8e8c47b0ab216ca569c2e904420a4c566c39f06252a9e0a381ee92ab15fc29985b28fa314cc272419b84ee0b5c14b41918322066c94f895523e206541058a11159a164c8fb83750fa129ae32a858d0e7d21e62c6847e901b1f9440647d194d6255417588790b261f445538ad0958f117c2464aa7878a1944567932115a60f941fc87dd10ee480c56447d195a21f4493a419b95a247445668ac9040628440cd8195032229ac1e2920310fa22043e387e525322a548fb815f07b216540f78ac7014a195417283c505320a5c10f839b07f20d841b5832905f62a9a94cc19114d60f14564920311021f9443d87cf253206441728a6aa5330f141b882210dc20fe41cc8312a49f0fe41cc8314a4331a2407b84aaa3a3064453583c523a2164c5088591158e02bc2be8ad108fe21fc3bf81eb0caa0dfc1729218a3a34bdc0cd819114d60f148e88ad30b4a1d742dd8ad1159e147c2a282ed0ca22b2456584cd0db61624901887b103613941bf921991021f9443e87c7032229ac1e287d107f228441cd81e9052d47461e283e524d615145648acb0b3e1bbc3a2888710ee480c5684f37899a149427d419b83362b42462c5a10b7d21e636f8ac883374a644e48209159a064453582e510f2066c56983e5078a23141ec8a9506e60fe492787dc918b066c56983e5078a40440668ac708fe22043f2838107f1066e2c983c503361d74567838105da19443e8873d10f3162456447d1878a21ec43e88810f9e1f1c3f283f907360e6414b80a5202248041ec8147152a1b7418a4191956e064494c929f13924df443c4191956e06540c887d112aa47c41058a11159a0f6c8ef8593158e2b240f991f70b0e051c56886e107860d8446293d08fa3064455b87d1159a080c50883db23be40f40658ac7159215f40f78ad10db614cc0a3815f039e3a041e4873b0dce453c43d887f1d8211bc9e347d183222adc9be8a110fa22b449e787b910f61dec568937d14220d843dc887523ca3cdc54a838527ca2a9c9f48ad32732147c2a287270de62b2a79bcad10f7221fc3bf887b0f9e21d48f2858f078e0d84184921927324f8c56985610abe0f948e88ac90dce167c0a88acb062e4e2c79b8724a4330744564813302a248623e8cab703220d8456787d107460f5c54a8ad127921b7443d887d0ef61df431a93d30e56147c9dc53d385e618d432090dd0e4a1abc3b086ed0ce616943ad47d1956e0644567937d14220f1c1b0864105e618d46868d0b15a2163c9e488810fca0fe4942839907c22a0455382791bd21f4454a53c9a6fa4f4c508419183222b429d7c81b09c94b7e23293aea4cb08ec96f4191956e0644567819507924f249ed895523e20bdc50883db23be164c5639265159247dc0f9858d0db60dd48fd814707324d9a9edd3c9156e0f240c8937d14224f6c56491ef1102) (q (ReplayFast.packedGroup 6 0x33443b78c8e92e3329c68a826504ce093c67b8c0d19a24a2c4b84a5384de099c67b8cb7194d28960f181e50bc24b72477c04d1a16078c0f288ef004e085c10c89b9994e093c66849718e1e3462477cd03188215e42b3840119f6123c42ac46f119921360f181e526ad013600187fd0bea013431d47fd8af215bc30d861f09491fce21881908f77174c33744a98bea18fa22cc7bb0ffa109a116c1e307620edc0c6819303920d5a0e0c4530321013635e8d1c80071164254800319f6012c01f8ca7181a099c1268d0b26c23342001c4a91882343c22c83a907760abc2bc8567081217b42398495009a0a3c653804718e200f4606802903c20704426927d0fda1fcc9188789045a181468a84df16e2294c054814b00052136227901f1a15070601e8c0d0452070422784371a161c3467f41c1808e31c401e8c0d005249f43f687f324621e240e081150007020400190228383011c638803d03563032026c5670af2102424a84a91882343c239845907520eec157804d007a011c60681c1109a33dc13782571a1633443109302909b0704638832311de2c220e0cc7118223452026c5670af2102424a84a91882343c239845900520ea41dd82af109a3034026885503820c945928c451a2921566068ca704c633da0e0c4730bda21540ca81cf0382341c647844d00a6045498b927c90ab07840b3484d83c2288401d81e918e1192e08f846f12d912a625483a907760abc22c884d1a92192c613803d0076320ca1b85670af2125462a8d7108de367232bc1d11131192e25483a907760abc22c8013002a192c1368d8c8c97097c66185fb0af20eec1d8825304d233a469986210486195c2f2864b1dae4da2426c04b007e23ac6614825812a041405a44a987520eec157845909522154426828d0af2159c4128493183a11c408f8c5a904b213414681e1007e00ec4128b0118f2046c0f48943010a26e4124825d04c2065c66c8d211a8a154c64948258ace15e401f8495007600f414684731b3a31ac63e86ab165609246378627104921365fe803f007a00eca1b8c3904c2314430d9303186e30e462383a9076e213242ac855095231741368c510c36314422c8013002a0ea41dd82af0762094c12f8269187a30e451282430bf625c262ec2531dae30f262cc25f197d21562bc85670926215408b828d00f20ea41dd82af18b2316e099896c98b311c41368d6c90ab097c42a4c458db62cb2477c1e114420544592485590aa01e4a1c828d08b20ea41dd82af0af2078c2b381e5249a011c2fd849504d223bca19825319b231bc67884731823137c59248ef84a6335242ac4a9022e0a3442a88ee92e3176c9b448ef9dae01e41d483bb055e15e42b38493025a001c238896c90ab186c6d04657876e15d420d897089531164009801507520eec15785790ade0ec42b3857510aa23bc16384a904be09b41348657144b0edc2ba8c3918a231142fd86210836289232bc5670af211642b7857510aa0eec1d888ef058e12a412f826d04d2195c24a82cb07520abc08b943d051a03dc4b64b279092491c93e4a258bca25c6a1986d68caf004c00a83b70aea012c65f8cad0c4217e420d85e526061b5a254c3bb076223bc16385670ade15e42ba885508b2004c00a83b70cae25c42048b0104c209746118c110c4217e420d85e50dae12a425249718cae2ff414683a907760abc1d888ef059615e42b38495182a11cc07b8c5d12d9195e1dd83b111de0b2c07b8459007a50dc2b38579007e12541d483bb055e0ec447782c718b207842b785750cae2c04623826104ba3514690928b0aa63fa46a98c931a82145c2788a25164e02ac4b8465787760ec44778459007a50dc2b38579007e125401d82c7056a00a41d482af0cae30e4239896d023e001a32bc69f04ba50f432b484d98b60cc426f83111615195e2f6864503c2288432b88451092212c42692470ef219dc20982230c16183c0a8933118ea0d246444c598af207842b38c5918560a3401f803b092a353464284731ae931765fe811f18392c06580804b007e3012580cc15007a32c24edc34725f523be47789db16023014a1c826d0486188465f4b0193b623bca1c825f04c2090c3108c2293b723bc4ed8c3904c2092462892591879276e2b3857908b200fc24a83a907760abc4778cc7286e00fc34f89db196211cc5808b2b0572317465049db807e098412489db08e6351492c8cd893b709242f7803b0d3e191401481e11602288432b8b2b05b6212c4b68779010a317411189db029631ba663ccc704c209246764d9d83c235d2477c45907520eec157857903c607842b381e5249a011c24a88ef1a9a31646428473051a35d60f48a2099db33b492c8d9091df159c2bc81e503c6493424a8459007a00a41d483bb055e23bc5fe8253187a090c310826d18a123be34f828d11de11cc2f6884116022cac42482b9248e49f462e8c090892337a62ec2430c421b02477cc1504a63364121862104da3512476c50506b111661d483bb055e50d447683a907760abc0f183b103ca5114a24943711de11641638219004e1004a1e840118aa31746a448eb84be309a22cd43711de078c0f288eb288e35d46ce82b919d2086422c4d7591d623bc2bc81e30ade07942388d75094a0ae42018f2d19bd512e20184aea88f23ac0f181e518aa316415c8c3d0432) (ReplayFast.packedGroup 6 0x22549388028912b33a442ac2531a1d1ff603280028fef10f40c847f588aa06420a4c24f000d029e0f0814903c2029a3f6c58f07aa1cf23dfcd0b088633fa3c2c8bd0c9707ec45144c580ee1fd20a4c9410406257208ac11519a209b4672411584a6096c6854103805200340818bff00de13141d483bb02920abc08a8c0c82931314014810317fe01c40a444c58052040c5ff806f1812303412a8c22822b3c8ca1c41038052045460c8c0d00ee302415b83b101ca0eec1628102822b107c0728bd882070394074812b129903a601480e9188204540818c0d00ca3182074c1210236043c5fe80651869029ea12899880a3112c0c8404d8b9e00b62e880268053000c01480a7005a231c6b6402d80a200b4053804d01d209ac694841b24d235f43878d7881d3029c2f4804c814f014401682190f0a131407480a706a310ec2238d38814f03a4262802d0052189c12182b5009a0d4408f867300a208643c282350c9634e4053860d00ba3052325c1e503c600b410c864b004e01340148ed706a2047c2bc856700a21e14247846f025e226a325c04d098a1ab4001802d00a208643c28029118e0d4408f891f0c9503a602684c5000600b402882190f0a00a44638ed706a2078c0f28403004e00f401d864b01d21fb4918826118be1efc635464b807a1fda262c003005a15e42b3805104321e142478029118e3b5c02683510776078c1d481e51a8a11bc5ec8403004e00f401d82a9197e31fc1448d9c86a300a400184c5009a00b40148ed700a208642bc81e30ade07941a8803d287e009a1a8c261187100a61a88051005a086402681e303ca00a46b68b710806009c01e85e984c2001a014c051005a08642bc81e30ade0794014803d0bd100a60268051005a0d4401485790ace08643c2848f07760ea41d882a916e21fd416588550fee03dc32547f79a8a098465845e9804e103620184a480530a140a980290ff9054e01e9434805308643c2840d0052111c6288289197d00a610c8785081a078c0f281530fee100c013802910aa047c144846f197e40d42f44855a87630e21a8c02d000617d41a847fd989a0a24003440d881a311a3fbc5790ade159c2ba8c4b0512251a016c003009a00b463487878ffa12a23c2c1e303ca100401f80268cd710c46a2440d851232c2016c02d03ca078c92685790ace123c028804d0006103461e81e503c6085c01e8027080615e42b784a504aa13164638c50881b07940f18217007a009c426924d0c02215466c82550c7e3512016ccdf189a014402681e303c2079412a824904a235b40038d29042e493401e802d24d2009c69e8c7d1af2137c0f488ac82a7107c5b8405381ee04b2028c04d0fee014402981490005029e6a680a718c505262bc856f118e1292053ced719b1014e2bc81e303c2159c0f28c51184635b46b1802b12e210f41fe805700a6054c1448cbf042e49342478d45149e244c48a80a7004e011c63f81490f0a02041298269032a06646728c371a5d05269148771029210320a9cc51184635b46b1897100a6015c21e802b0af2078c0f0856703ca097c65f8217249a123c6a28a4f164224540138047044a31fc5b5814b02a2020494e840c80a7078c0f2846f18563512028c7f7009a078c0f28c5d184630ac02687f718ba35b40288d910d4a308c4b88c5103ca078c2018c1d0432009c0148d45089211bc12f8cbf008e31fc0a980531931054e3b78c4480a7014c0cc84c480a301343fb8c5d184625c46b68c5103ca078c2018c1d0432009c2bc81e10ace01442478d4508de097c65f804718fe3b5c09681e91291014600186470fee317462881e503c6100c60e8219004e01341dd83a90bfe49341548cbf04260a24028866b0d723662028c04918fe308c4b88c510052078423384a1025a31944b78943112a014404a88250292054a262c4c50f0e0202637c2a90cd9317662d8002983b000c60e8c5b8bea1c3260ec7f7009a30746114c4584d234ba61bc9db193130ae9268c5892cb25944be896905ae266a4bec2d305c225d24b2c96512fa0bb44bc4c1d84a6339260ac09526dd1fde3fb81e303ca30ac9268c15089e115469e4c15983a111c60a4c2b809a09b447747f7809a09b43fb4c118dca2c062ed866e92e3049408b8c4c8fef2c04615804d0d4625c460a8bfd0fee30725b8c5790ade1292580c00318621ae44b88c1517fa01342bc8567183a123c356846f17a11fde074846f023e1fda4b8c04d03c6079492688ef84c2301241fc647254d016e0f181e102c9013602d804d1a16000c38a8d190e362c0202dc04d1a16310468388ef12e233fc306805b181a00fc01e8cfb194e10d4132824f19ee334468181d1251603a44ed8d190fd2323c93d806109ee109202dc02904ce09bc221825b00ae329c67b8cd1008e106c6388d1916e206540e48c8f022a016c41f4b7180ae00a408a89db191e20fc0cc805a92e323bc014804d1a1631044b88c0d04ce2dc4653804718e125c64b888ef1a0e013468580030af20eec1d4856f0762159c01f803d0552329c132824f19ee33440e8862d0122090c44c94110956123c9a34b7183c60794133826f04b6329c67b8cd1249a1dbc02a8cfb191e113c0cc8d0301d2046498b418d83c6141c0c64b2b844a0aa2580c7b71a2925c60268d0b000618042fe897080ab015c02a805319fe))))) (q (q (q (ReplayFast.packedGroup 6 0xbf409c832896a32d445d24f2d876a0cc278dc3c90e753bbe380875a9dcb1a143ad4d9d8cc60ab26c8c6330e553636376875a9af31bb41a14d75881e1242694c6851a5135c62d5935c96a308dc5a84d5d8b561a143064d538c6e1ca26a6c4b51a93102c23c4d458d0e330a6a0c21d19bd34f611e921c9a7311cc875427d8e6a09f41e04cd981ae3362699d40f095534be02180dc85831f543e5823706d20b02694c5ab0eb109ce03e863704e51e8607d87a09a43078c17e91fc9a331b6c29d93a08533058c14c439f9dde4f94820433fa7ca4e4a160c33f073e0b0268ad2d3001a4b42687c6e306550ac61eb8661044e0ac2683c6e3065933fe0ad8163004d330e0f085ab08be165466184a499f70f8c5444cf786d62aba678c3b5074e0eec1404ced82b2009a674c40528953396195832d008e08ba594c6511651337e17e802699b316540fb4cd592860cc2633c6ff18cd33460ad8026998f0b1c64982ca99871cc4930857b0c521b44285870a90ab159c2bc8855092532fe0f98c8f03e90a0690b8281078132c61f08aae995b0b7c1758b029943010c79144fb82e613ea64cc06f0835324e0379330991f010406e4c898d0a16ac1f793eb0eb5321617f83c0990717342e4870a98bb31741984c7f8782485c13e85e4881b10142064c7d844e0ab20a4d07b0292467a63cc6d10bc931d6034823e98e3027c1414c6b85ee0bac59b4c69844a0ab218cc3190781319e37c85e498b3195462c4c6587b6035c1574c638f8e5032630c64f0976481462fc64f279131761da82b098b302b414b467b8cf61a042f24c5587b207ca628c5a709551a0e1eb822704f20aaa33ec67d0d061792429c4c110a531365d593c2912b168c44a47d18afe1f42625c59d25fd19c60078670872b180c1ca4c0987d64eca4bec45f181120662cd88188cd70b7c4be4115822a19aa623c3ef27b92b4e1bc8ad2882300d42084c198a7a4ca21f4c3e9183123be2d188ee988b164481040a78b5a029a3b9c0370ee5015e3118056831b01d40c64c418bea3fda535c3d314d530f61ed903c987301d478d4c37879247ea61ad11b0e1e1c5c38a9118906b078441a456f8c0215ba489c403122521ce03b88729857012c7eb4c27959a0a4260ec17523fe0aa260cc59f23a530562d283ef0ead0e5620a859507293036314850b085d30269a2848e980b0f6c9cb4bab81964f42529c769246d26e61eb81e1019637a42b281f691df16442dc48958956158c2dc482585c24a1240cc521240d1ffe16382cb01324cf23fcc3d7244e0caa3dfc3c92405183630684aa8f2701249d347898b2a07d23c3cedf09211dc62998baa8c1b4b4c03884a48b8b1934361456f80860a941194485890212142bd454d8c020a8c11744af80921062040c1e303ca0202211c5fd268108b603a82450a0e08b21fec06513710d46067866682a7111c0c8411586a2357421a8d3c820714742df854c81d7080c4db40e98d7a401a040c2170086009a02bc6470e921ae434b4055800600ae3c38055022a015c4a1802900ee1e1c02a8057128600a408a806f0055015e02b8d0b04ce329a02bc26d18b100ae02a85790ade00ac25740558f0e054c0818c0d1846250c477402b8c8e1e1c1db8575022a189c602881900aa09b412f8d6318ca326465f83fd00ae042c30089430052314400e800d005602549538231045e0c84191828518fe1b5c09b883d056a03ac3c993010f1a1dc43fc88250b8a225423381751a8901563c38c050f7e323c67f8d0b00aa099c3068ca7084618044a187ff005203a46208789001a00ac0408a53033231c2602cc0504de09b467b4c05988a342a4a1c0431285300e2fa934297fb01d4289405b8092016a5eccbfd17b2308a5ffc63703212ff65fe8ce5049a32fa5fec25b04ce32825eccc09049e30125b8c5ff082919ae3358d6c96d706140eb4a4f810a009a4a3c36912a1054e4a3815292871804152822e82a700a401c804d109a054c2bc81e30ade0794527802704322dac4a14a4f8af215bc2018a4f16e2224a527c1e1149d2dc64dc84a696d7022c31e89b90d6e12aa590c8c11152080c46d4a4f918207fc45440a783c2508c05349b9825200a24b8c43f032125be01c808c82a70a940a9466b8cd6358a4a4c1f9126d01360f181e50099251e2bc856f24ed250e63489b91a15247e2198190922b181477248eb889e064244ac43708451ff621b8190800715e42b78895094e23ac0018c550ffa011420081e303ca01ac01385d126ed244e0f181e5043201dc01347fd8ffa159c2bc848d0006315448988eb91d6309a489c3bb075207840f2803905560382475c7fd1986097c68748a38556215244acd0f0ffa330c0018c5507760ea41558855025223aa42ac57903c2159c0f280df01b2011424647fd800631542bc81e30ace079402187fd19d22154926848d256e343c45181291129228e0018c5503ca010c2bc81e310aa085ca21802690ab21542bc856f094e343c0328c270ffa094c674489584a6309a42ac06b184e22543fec5790ade300c0018c550086085c2bc81e30ade07940138403094e000c62a81e5008615e40f18217004e100c2b78ed70949000e052800318ce228c3fe8855184d228e674806f00511ff60018c67014a1ff2001c579014a228c613856f01ca129c0358002914703942bc80a50ade) (ReplayFast.packedGroup 6 0x78490b82810cb6089406882ac85030f640b1829905024c1c0f747a58a6627ba140c3d90d0a16ac1f7875b05f6058c37c80150dfe07843989457050208a419887b70bee1e92a2bc00d001e03f40628132a7170b641728a62a6c30cb43658d06940314cc500533385b20e7a683d4391a0d48de16d82d112d1335600c800d02d51ad625986b490770f9441d937e98d70f9457b4b51844229ca5a4ce6527164bc424844cb8dda132c28e4755869e2572345c6dd28ad0d3ea52949907b24b048f9855f02be4f4477188db15e64d840f08c6b246e1a2ca47834f075a1d548278b511692193c871842319a91d5641e93910ea50d3e3ac87550ce6413c1a78b51169208dc99983c9167d523e635949903c252941ec92c111b6057c345923726c25274a51837f209e523c5c6468b8e620fbc17d8385242e50e434554a5a6c25222a51d361213952861bf909ca9131b9c5bf90e4974b2e9455754878c6606425f9c6050dc92dfea438bf316fd521e36e9486a88f0f246304233985608cc300848c974b511c4e84b978d4e431a0aec0d102ba07ba1a7cb8d174a52245cb413f869e04faa4fd2791b62046c7054c79a41631e42bd54018b52500209fc13f0da60c1a635cc6b15ed46ee1e6858b2375527611f8c7500e6074a635caf515e631aca4c91df157e0f2417b949115b1526e1bc8b64a773102c8a44c6b95e64b04a4c8c6b27720f945398651293629cc771948d1539522e2ca815d29154ee66358b1b0ca24ee4a4dc66d21c54ee66358b1b0ca252647718b6504424ee2a4ccabf03fe2862a4bc83b07d152568fc9284a92747743944cd987b63362a48c63518c1523e11b8b3ea8f3096c827414b829651e25f4c65117d10c561e18314a91b194461b548b81a607c2a44c3c92665514e1e4873ca51301149685221899e15ea632d45324612fee2688145077215ea5f5c62925111c9e376872697d31b7439c4b398cc6319259bd2210c8e51d2594cb2917d62ce43298bfa96532cdc3278b28966f2fa459b4bf38dbe2fcaa43c6db16f152161d282aea9070be418954818abe2792a3fc4d30dad51f626981449e2b3c54863810b1ca151ee00f801101b551e60a78a58a8ef00e406d54758b921a5aa39c30106b151c68f2937e9ddf0fbc777546f82a21b7c18a546d8c3e1792a35c4cd09c551a6300945ea8cf0aaca32c04328c717ec118546184ce4252a2fc03d04615176907945ba4364dfaa2cc5fb05594e8e3108c92a67b163c0a893a2843f087c32682aa96b709e499e869524390676025819c86cb0d945ad837117190d961b2836916c9021e0088019010d515e2c793668f2b0abc15580430f292fde2b5848e974f010c020832897432fdc5d08ba697ef1bc43798bf6a8ab0f1414b4165801a0592a29c017001a0372a28c3d9289d1a4e349803d0651513e0af8da327a127ee4fd85410a762f524fdca030a6e27eaa26c655096a102c23cc479224e21e2661c6951985512e344935c97d319545f44287850e1ce2a24c5fb0bee0cba635cc6b16360bbc5e3544782e62baa9f1d3e30591174e2ed85d30e155116315870aa86f086c10c82c6a5d71e84a1b484387a60bbc32888431fc74bac39c4e8da12e3f8c1478e8c8d270ca4a1c822e8d1f1a3c34985e4a887174c3345437859250b411d8026990b1ccc64253978082010c1974119a72e0b2a083c5ab286e18342b18465197d0406083811902020434748543f8a762fba14cc59507b20a62668c82309f120d6268857a8ce30f640f085951dc620d43388cd118a9368ea1c8da3065150ee43b9202a8730ca4302832ca86f16ac342845f0c1950d640387f108ee50ce2ad84e0995b0f4c14b873fa5d61cfa62cccad18b22cfaa12c3d32405503e2c48736a7d713842ad8474a7bb00ec0b24c5985be0b5458d429184ee0a423b9c46d0ee51ad631986b494d70f4c53592eb18b10e7e11b839ea793099482453c387d62bda7b5c5770142118c7b553b38bfa17dc35f4ddf9bea377c1328dfea7431f1c148529d8c364a729c3d2d3001a4ae29b0c2f105ea2f1a7e7cfcf1fda4e1c7074fcfa6c2096c1338fcea72f1a4c99882c4a4cb0604932431d876a0c74155539386fe0e0c4f9536f85e20b6c59f53699c26413c1268ff2a6c337841278df2a6af10640ba8045055147f61eb822523f94d1e1b6838313d51a2e2d587590eae1a2c633534584d209b41299056a68709446fb53419cc609846f84ba18dde2e8299ec695068618ac6635329886a38d298bce031c260954731530185f60d5297fc3d702c603440f752dd810e48c401d81ee9cdb47941f44db7a5221cda08ccdb71cda046477952a7a4e6304c1358c24a4e7303c67c826f1a19041e6db8dad020e382a31dd2730c764a7630e875aa4fb08dc1b69040a4e3169c252524d876a0aa2918c0390111489e37183309fef3fdc7014ee780ca3b9a903c61d0e0d36363398d8c8d6718cc359520589aa15ea7e0c3eb26fd0c6e18d83c0834b44747e081a51cb147f601c82a8873f0db41cf4755a7224fd43aa462785960b1431391fb80d24cc2436c7d910d9214e2f9803710a5474e03e8c3296932d2411b8b968d071984341511b8d0a1b1283dc5a707de1c047725007a722401a423c073108d40f606b90358b2a4082811d3f502f208fc0398518a00f05e49f2818a9fef37c41278e629faf)) (q (ReplayFast.packedGroup 6 0xec41f791d7297e4d7e9af84a4a97f187c138863f09a217442fd85f7004e058419851d78322534c1018a151426285c8eb8a0ca6671a1436080eb01e203d407b85ad0b2e16ac20686ed0c3a18fc2e89333094a15c43fc8361070a320c28a81c502fe04cc9d880a529b20a64a6d47f98bee17ec2e894490ff2534409953338bee17ec2e880f50b561a142068731298621c412294bf099253340ea8041009907f61018a0926662832075c0eb138e07f450754dda9b2536e5618abb297a283aa6cc2812716080c5038a1514262824a568a1c81d7082407547858f0a229aa6ac7310eb6485c8f987b729a23cb27b5c2fb07de53547b554d79d96151a264c2710c52142c2644cdf87ae0a741128cdea9ab1cc41f792171911534e55b8ab9154a2aec55e91d78de6475aa0ac3d72829534601d8ced0119533e17e8330a99b03c407a85ab0e6204a41fe94bf04e21d6c26883ad0746009ca65c03b06611fe69cb87f901c12f961bf8be4873f29fc1cf8aa4944f0f1c1e283c9144d53260e581c519494db60358fd1807a022a6efc09f176d02a605680a9142528062948a00863f00f449e4319863e0c623d8c73105f61ec2633d36d004d26860ea832103b508a610b82fb070a319c1aa8229134109bea64826f1fa2093c1338dde84df532413782591bbd3f466f1825b1fa15326a6494cb0496098c6ef54cba0ae093470e54c99ffa3f6c12b8deca98f531ca64824f04ce37f2a64cdeb04b63f62a63d02d1ca6093483f54c58c061b8a62ec3d7008a012462e54c38d0a16ac83d83ef085e1bfc3ad4df3a9864104824826f1be5530ea618e0f04b23812a61c25b04ae4252706d0471c1a09347f54d759aea1b02a60c42f0baa1352a5fc0710c5200a4285842ea9770bf4a5d54bd8db64f1a285c50b04e152ee0ac8144a97305d419854a58bf612b2674c06d00de4c025dbd42312a6080c4a049e58b063c6a4bcd4a512f1041e2c18581176d027e083868513ca027c674523787b207848f9d21719bf337c1e04ce98b5612ac2b191f5071e16ac25584650ac6062c67483d91a1e48dc0fb80cb23e548de67f806b026147ce1ec85ab03ee368c06283ad05fa0bfc3ad80270c52506438549e58b561a1408383d9294627948f94979a46e2bfc1738978a1030aec15b90808d9f2e9c9cb86cf0bfa17dc36050cd857e4332a5bc5d50b921b8a687c217043a343a81ec663207952bea518b5b87b252ba0adc5631ab9041e083809f16b60f64083815b294652be8f985631aba4f42a53c53f0a6627320add2ff07b21a142d580cb01ea03c420681ef02b633fc95a821705512d6e1f88b5aa89f18dc39546cb8d9607d617881f48d97253416c895283eb0b6c53f4107813e0f6434285ab0d960eb41f8874b020e07d43c4c0cd0f11343e2f185d11a1d07d620680f101ea0f640fa815f27a247cc98380c50ac2513ca588027028a07240bf94af0b6252dc9c58529294d52de7058417296b064422690a0a95f52bca59d38b282d52c610b85e30ba2489aa57d3d1260e105c79ad4b3032107d614080f101ea3cd428f87a503ea0824a5880a5295d3cd620680f101ea0f6479a8cff042e178c2e886e3071e0caaa59d0bb1c1a11248514f3587b216b40f780a5260e153c79a9417296308244df82d313813cd61408f351c1a06aca57c9bf139627044ea89cd295b09dc36d94ab8caa32b2a53cb3d05a22c62a0bca7f05a229a20fac40d07b207bc0fa8133247633fc2b085630a2e17442ef84a52052505a083c6cb07e2041aa52d4a514c60b7c4a554a585a60bac4a64d459d260a3c7f546cb87b2078434285ab0e62485c3ad86cb07b203d4078840d19fe31540f785610ac603142528027048a4db2697c53312b11b2e34285ab0eb60f6439881e1242e027c0838d4501f603e469785e10d9534be2d58685013e0f6439881e1242e1d6c0838d4501f603e4697548f94d20b9c4a94d2f87b232fc2b1840d094a33fc314824503de1c2c06e80390a0a0754a5146cb85fe1b2c67f83311a5e07ba083c3d90d0a041c9e894a28f4b14fc3d24be586da2a92447c8cd116621e4472477190be29a2231c36b14cd0a6629e87708503160c2c0857f17c909f629b8ae0844f14a455e409f813e0a642d5868519d20fbc3ad94a505021bfc37c83d90e62078490b82fb078209f40ad92eb08c6089c1414463813e16ac3428463095509f614c85ab0d0a33a41f7875b294a1bfc37c83d90e62078490b82fb07824d841a482c9111e09f4113c65b18ce089c15680cb29450a662328298911f0a0c2e59456813f07841ec873107de0bec1e0809f0d0a16ac3ad94a50502485ca47815b294e223ca5194a9819604caa53c6850b5601942068026a91f07841ec873107de0bec1e0809f0d0a16ac3ad94a50df2485c9b0948f0696529ca51c5ad2582528c49b54a78d0a16ac06580f5081a07dc01385610289529617d83d902be0e149b0488f85021a142d583ef0eb61be41ec873103c2485c17d83c1291e056ca5280f725d616b496094a3111d529634285ab07de1d6c37c81e107b21cc417d83c1242e0a04a47815b013e0a0c2ee802700e2476aa51c20912a5523e17d83d926c20d2ca2b85cf0b9631c497581450ac23152a2bc22f244d0a060b182810532158c62a42998d0a16ac2554281802a1a142d583ef0eb61bfc37c83d90e62) (q (ReplayFast.packedGroup 6 0x343467383bd07660b1c6c982b91a1a34c41fb8b3a936b16ec96749ab9aca351c21b8c2493530a2c741479d8f3a26d432a89a88f3b194c32889aa836b019c01d879c836306c472c81b51b9906c60de81b11ec13db6185830d1ed953de49e818aa56701940444b278c324aca019c47300662c9c420530d800e443c6e7c3111e71068e70d81a31b9d2f461b883f8934f2f444d384b113512f4625f84b917a146f68de91d499ab33549f440d981b24c32a7ad2470825267e25e84c3133d53ce034824282cb00640b251bda37a135c8b054f18b1e16cc91287b888d721a478d43978a661b6c2c6872d099a166c4aa882d105e1fc443b84e10e761cdc1cb846b0ee953be17683f8a9db088400354eb86ea20ea9d7d2ab0dc24eba7fdc06f24b13146628818a8483090411f85c91ff551fe182947ea9d30eec02a864d07520aba3ffd4370ffd309e1e58c26a6f70f6c9bd540587ca5012a73c5d10bb218faa72c5cf0c7d538e13094e1849241da866c3eb116d420628380749e33389c2238e5290270cac40983289ddb42047768f1905723bd2840d081219a411aa6fc3d30e755376135826904ba37b2a6dc3a306b1536650683e9143d535e55283e91589475e8eb88bca9ab14cc50a449782b2125aa69ce0b049a4112a66c8c1040622a29afca1f078a20ea9a1d35f1f9d410e821905104a63852821c2692685095e703904304ae423aa61c59d0b362bc2a5fc59d12c5042e439818a820b04040858105022636c2a58c56d0aee12aaa4fc6bb031536ae2d38514823f049408f8daa80eb01d421740d9802e003406c548f8c5a1792a3ec04508313146628842ea8af1e6c2894c5d98ba105a902d1db1c4e481472954178b9210ba9cbc59d27bd4e2e1d683a30655037600f801101b94d7e00392a78492097c6fd526d842e49b2939d2a724e54d162b6857709494cce7ab81e91d694c6e227913ca54f4a9c134826d1a614b462588956a4f333fc0f951dba3b6452c21b9176a4db086c1555205886a38da8edc443089e44c21cfd48f05e20e7a6f9d39725a1125e268849699bf337c6f94eb7a7ca32a40274e0d85160a2475b4dfd82ea10547408603065d37d65b886c09bd7382c12b9044977317f498d866e93e317dc2fd832a82c7058c20b45358a6a27bc2958bb88a6b14d429089f098bb012c62e4a3b8de228ea6efc5290a662b826d6c02d0b5a1d8a18ec3d7063935d62c0857f1249058e1ec8163008a07ba676d49f24f204740938dac99bf4d1466f825504d637d266fd3451bfe094470e4c6785fa319a63fca551c192c062e68b0098cf0ee417f920494ab29546fe82491bd5295612f82531fb1293e2ca848c815702ac5034a278192009a3ddc2fb07de0d52367c6012005125e17e84968a1b17243dd44c9844e080c2948a168917160c2c2858114a90e7e4a582e5291d0cfe037833e853f160c2c089aa81fb003c00680fc83fb0f5c196409f87ae31fa016cddf0b561a14016935d01ea117c25294c32432027c07880e5081a122c0948d750cc6197c28d848f0ac20a7c0fe9417073d0a7e1c781c50f3e074463385d9053e10bc28b86ed117a4e2c513448b9bbe16ac342802d26ba03d422f84a52432337c04f80f1081a1cc42d681330192033c67686c10c9a122c02a84c9149e09c43ad83ad074614343674ced8d7a187c207863f10e212342e88561004e03ac17e8ced092d475e10188a69ed705f4a3e4d398b0616142bf8a5a994b0e8c3ad4c67871e07140428c66922f34e4885429f8a7a14cc48b402d8d0a377c2d5802d095611942b8818b081a027c7b5806b2986476c360820d010a475c1eb812f12860a7c1d68ca51a1e53441944ca5838a1e7ca588ca4a3b701ac35e861f0c7e17442fd85f729a20cbc91a838f23af0214070812e9ed700b40988dde99db01046764cdfa98605e2513cbe529b6080c5138a1514122874506920307c60b0443a47f9a2d2463c2218e44867f16ac19f8ca907de1d6a367c42f298217542e48011027a515a114cab90406284a016cddf01e203d42d6809f0b2e16ac342840d0e6203ac3fc864d00aa00b42a382290eb60e8c3678a4f8936535a114cddf01ee16b4016854720f60cfc28f87f90c9a015435e809f01d603c407a85970b561a1420687310dda1d2c3db84c923b608a414f866f0ba2293ca6881d1065d293e099933301c24e5c1b094da805b1fe45b886bd1bbe03dc2d6809f0b2e16ac342840d0e6200b43ad83ad07460fbc19f91d726be1436326805501d603c407a80f704e2134428684cf149e49b4075832b0662072c66f4a4f842e293c4d0402d8ff2193402a86bd013e377c07580f101ea03dc2d685970b561a1420687310e9632a43db84c9094a476c2b8802d04520a7c33785d1190614540bf8027010a337e9998299298d0a7e32680550e620f5c66f8133018e0a7c8f94cdf810a5352114c2170c02337c337402d9ed60e1411483d726020cbc337817d02c200b2264c73129861322999c20314120b647e747f9813e377c07580f101ea03dc2d685970b561a1420687310d824ccc2a387f90eb60eb41d183b1297e1b3e25285710a3a071c0e4817f0266343c36780268ff3147c07586ed095a17ec2fb87f906c207440e78133014a537491ac3d724694cce34286c110a203ac07880f50b5a165c2d5840d0e624ccc3ad83ad0746) (ReplayFast.packedGroup 6 0x5492100d4ff1151007616e9210802b237c00a85d70bba1a5c2018405003a08042d185911aca129c32682c300aa482c14b81270646100c2008d01195633f44298cd2852f0c8c67094411a09080600e80150ce6236c47484c301fe16741008401080a165424780a5149e1934a8c83bf1166216c17787c510b20e6c1c98296877f10142008a4f2a32193445982ef0d61007600a85d70bba1a5c4498403080a100407b92fd094e123c2d180cd164100562eb85dd0d2e4b5c2018405283a168c25380f71abe51d40c88015124e227c25a952129fa350a00ac5dd0b9e199c00a889b077e12cc319919a802b007400a808b2a3954966a19520aa3b547425a84c1124d548e19182aaa83b064446d941d1abe1d7ca90c403080245248ba84352345507625e84b1124d28dea0e941a935728dc4d554f9a9f220baa8cc4050802165406b848ea51f54644604201840222a24d3c3c918bd08061008892804716ac201801d080a008c94784a4933f269c25b899eaa3b100c200951d284210d4a8fc4431c4954762018401225e355c8b5551b8442025aa8cc20b11254f7e1f893dea087255491287be996f00b469448af8a8e410a456c8af0f7e22b264dccb7193534ee20184050b5634ea26dc32309b5545e065812eaa2b0dac1fc458b8b16544e36f9208aa2310142008595019a123a9efc68705954e069c0872aa3d747ac9ef53f78b2a4fdaa87c33b2205543636d93a4aa173fbc7ee82531bdd4e961e493a4a41b0f3c90692aaaa1311cc75d54ff918207ec45254fb8e8a498e93185b2a9f321dc44754e5840a2302a3ac01d002a4adc01448f383c2164c69a48f191e2249c32a88f291e3193c32888f0a6b70984124907ea5d3168428a52d7a0860642747d0b31fce0a3c7474fc988063f2496b8433089611148b55043a0864ba47e492d6a6530fdc84f52e9a086111422584330bae173c201863f22d54b5e201840125ae44cc228912ea5af10fc21c913ea52b1a1438350438bae173c2019043252a18fc8bb52958806410c2009131088e45a2821c5d70b9e18fc2009042a3b70a2475f5043a08644f421a918ea08710ec218914a9f93175ca724eb7a3b6110422b844d2265368e219843f1c51365e2258e389b2b173c2f086e29acb1644a15440d8b4610326b0c5a30af5357e2eb85cf0c71355e22793289a9f1b6ca784d438b6e16d490547a78f4e206c27149258db6249269dc685094934d639885a52415095e82182569a57137c2094d2580d21e7a691c3d30ca2160c39e427d8a5a09f265bc261196d33762588228996f326c13290909937442412e90bc992b097488a4c818c8e51d433349138c6a18dc5ed404b80960c8c4898fc896970ae45a549b58ada15944da4c7b8d3a4d6a60dc5770ada4a525f9c06b2622023498581d106b12fae2bb92d68233046463a4b3b8e661cc431583490e0d021e04381689143011c65b43bf9142193c44d432383220efc59d817506462fac21e84371a7d2fae60f8431182d0c8e1df8b3b02ea0c8c60d8d3b0892357a59dcedf0aee15942478943091928dea7f8c1b086a305a3ded4a32582257228dcd35183e110c6af43bf877e01942b683230aee129a1dfc03d064602341df84010b9e175c11883ab0772146c6c98b3b260610b66b28d47086235ba1dfc03d011a0eac1dc83bf0f7a2fac0ce43bf807a022c1df801f011a0c8c1d583b9042e146c9b181d1085a4ec46d1822a885b00f404683230aee0ef404583bf0a3607449b1930b0766028c077842d1d6e4c045f98a370862337469282511a0128de1d5856503e6312466d8cfd18f6348c64a81e907ee0cdc51b4bf39a0a34ac1288ce0877f00f41dc8573042e009c1df87bd807a022c19183bd0756146c732817525d219043de8bf31abe10fc6b74bf388a210e46b247bd9ac2361421d8d6a8a37146c3de8d61086235aa3dec4450866357a28dcd3b1a7e10e46a1442d877a0eac11582310c020aba1dfd30b26c60512191c3bf064610b43de803d00d6023428d94fb03a24c44a7c451b8646146c2164beba6262cea3ded50b0a36351a191c3232a160efc76f8d4686470efc22b8edf0e661cc46a1832317e6355a191c7170e1e348c1918d4e885b0efc76f8c16877f100c39a8733042e1ef42f2842d0f7a0efc223844b089e307c10b8403077a0ee42b9803d26da08bc6b5930b26c6051401393b125bd2cee9b181d106591ef61df8447089e10243028c1f29f635ec01e806b011a074438e8d2a8b8f0854364833b0b8e1ef411c43bfaa165424612803d077e18043028d951b1e01ac04684090aee0eac1d98565077235bc246844508da3614985936303a24c4464d8359190250e46988d9706720c3c5ab43bfaa165424612806b007a023420187350aee1ccc1df856d076615941dc8217291e2fac2f28d970c4a35bc2228d852616074464d83591a620ce459d550b842e17eca365509889235ba476c9bb11da21caa47c7350e66100ca4755078e661cc43158704aa0b1ccc3988bf38c52141438243238e660c8c5f955038a121c12a36c7350e66100ca36550188062faaa7fc443089e34eaa7ec7310ec1481e3998731240d53eea7d8d43088e35aaa7dc44b08a234fa28dc6070a3553e66ab87171a453d865db949912b93a0e07589d1157e07ec50c4d939b2610ec2238d3a9b27357c21a8d3e9677)))) (q (q (ReplayFast.packedGroup 6 0x491c3b98d2b089231cc6928c0e80c3002432086bb296100ce00480612492187c2bb8565042a103c6019303091a00cc6848d051a2233f468b846d088a135c5e74033877a0ecc163861f0c7e179c19183ab055615942bb840f091a040c0358c51260e07b4019800704923382019c323006633241248cee80670c8c01982b9049221646628cb308da2d1a019cceb19b630fc222803283db0c8c65e824919c5040e1de83b3058e07b42088103084a35ac2248c20884b11342228c1e8207040c1918ca310b20ae45a14411864622a46644215aa0a127c30f8323077a0eac2078c03260618fc15585e7042a0ccc6648ca3198a33346468cb319960ae4309864500be0fec2e343338aca15dc24683b907660d7c398824919c233cc6758cdb051611b459786f1162108562b28577091a0ee41d9835f0646334c6828d111956344c68d8cfd1922345c10a86130c8a11b401b83fb06761b245cc88290db653d20f6ccdb04a6305a081c24904be302a030c0090c821aec9a240098646333c4858d691266366c47a8c8b0012356c2f980611b1610cc20887e924f6040c67a8063164e4c942758a271b51040e48c890b1ad224cc6cd80611b1623d46458323199e00246ad85f3086610443f4927b020630cc26c8553084a4a2c64f88af17a5040e1918ccf049a07b467a8b3b1b510186004806111fa30ca030c9331b3624644858323199e074468f824919ea10942a540099266366c48589190646333c2b685650ae617e425680092672188467a824d186632e40e88102801300544858d691266366c48c85f9095a36a430a88f519160c8c66787350e6615b42b98d8b0a2613b4527806112361fec2f283330c4233d41268063186600fc7b78c9f06760022527cd8b121635a421c8d82944f1ccc398861d0e0910962b68573144d0186593842519ea01842a98c9e944f154c59d851c9357110c0c84933921635a46c1892988760642485c323199e242c6cd82611a3d242e47a8c8b121636a448c8323199e15dc1d5856d07661cc41dc861f2606369c19883112672356c26f8b7b16da1c446c5849f0c821bc45ac835f00ee496490c8fe923a6261a485c1911252366ca828d8b081e242a494c9190646333c4948c332516093c67a49298646099c66749199a6e0c8c48c8cce924f1ccc1d9873107720d5c1aa861d2a05249639985f70dc5248e01d8067037e022248ec5c90e0923d61918ccf11ea34dc48cc25d1a3d242e6ad84451b0523d600a8323199e1cd439988f51866099c1268d9b19ea086431085e50bf223f66ad84011b0523d62bb856d24ee1e7a479c45f0b461a549308cc327b6129437f870101f610ba3c9c45f09261e4c92048f1876a0e9c19448e9919a29ca472c015017e289a46fc015018a495241fc0150c0220fa040c015010200a246dc01125f1235e46b88db1d6611b475348db88e211cc89e48d7a3223afc237914c91a708a456c48cd940e080c53448c1870a039a45bc3c3277522ce3779404915f13dc6d448ad8b4a1d4a454cd1304be30b2452c6670559227e2ce8c089137032c1544893a4c64f2a358cff7049a099c845440d9d0a103412e82610492415a206c6b104964f22202c6dd29e1100e07b82c8802b10342028015080612942d388af0321223e1478289217d21661918cbd1966135c6654853998a09846c7440d802a10323a1c3bd2a45177621d84551c45173e067848e880311240c84201800e4a9ca694015802a2302011d21b10f1005601188db040223cc47484010046236c100859303c2214c90588e5002a19cc2ee85cf07ca5394449937d2a2216fc459866f119a223c35d865510ea36546c78d9f23ca1c3c3a1440188022292429c0230b46236a0a7c589099a053c9d744018802080401188db27fa4b5c2a288f30a3e242c491891911fa2474377859f2809100642982010046236c2c981e125ae005420184010d76350c1d589ab039a07ca429c02311b647dc100474d84be09241308dfe840323043a6802311b64b5c33982010a8a216443a91e511d20f944294859915a0f1c469920311c9214e3a3859f11ad1d3634280148d63410412790948baf11bc7614023804635d400a86890d62175c2ce867310a6222c405874c90a743343a3474d8b663f240c846b18d621cf625881908d63008c46645d7802a34ec47444c39fe6125681d82551fc10efe11882aa852f38cc1df8e42804710142008023149e5332011c0150cc6193469d88e911ca008c44388770b061cf41e988b28047167400a86730e8e0fac34488b6802b008c00a8297092a35940c888df0966233224ac5dd0b9e1934333859100aa34d214bc8db0046237c08ac4bd0321008e00a873125ae147c202840100460a5c26185d711b62c8494781e1022a482c2cc86b1019a1252358c8e50b0653e42d9411591ca36542ca811523aa1b6c46945d78bae173c20184010b4a18e40c885bf0b2204548b69141086a466a2f0c5e10d62473c38991228d631c3c38e912c8bc344ac8ec87172399130e14b8023002a4b5c3a684c30b6e1da2261c7312416000ca158114852f008c14b43bf886a398a14bc5dd0b9e19a208ac8f1126623d432989288047005408a88f30ed210048a495190bba173c2f0802301961b8c3338ebb235e46ac239892512510456590801525ae1cc42eb85cf0806100431c8191022a) (ReplayFast.packedGroup 6 0xafc15d9044965f16743a341ed84423fba037c219042e01bc6868cab049e334a037c219042e07b40378cc0965b2cb4147828d1fdd2cb6743828b1d2d2c9e08f81bbaa1606ec825824d1c21230e4618fd8964b086410b8b251fdd130e10c821709852c9681b82551fb92c867ff909705123a7a588c219042e2c26a73840c949f411412790bc944f475c46c41bb84be092470041b7836e06bc0dc81bb1b8506de0db8e1b035a371a0dbc1b703563cea510c1b7033e3e6a4d1c87d11021f1c3f2945507360fe24bbc59126a125d62ef85d123be0f6c333926c92db12cc205913e925b004c012859302d5240676a89a32025047e496811f120124b636e86df125923fe1d18354823f1b6c47f41178dfa2272082c6870eb504060808105023e36e408b8e6e8f3b1e744b689750c9e25da4dac5331a9d24ce6d18e228caf0c8c1de874305521ae432b40db802e003406d492785f60e14196492588ee156c271491b8a6e102c2c384e892330f0ca75490b85a64a1247ec587081611f247ad2ab244a25523bac58708d311a43ba48ed8dfa1bdc10a483f84f20b1490a883f055122be13c80c101f24f4a454c40b08e922762d4875291331b741ba846a90b30d1c63a42a3853a0a8c1e040158132010400a485384f248741d182aa908b16442df484182fa0604472470b8e161ec43824015802a3dca414c01524f1027e00a809e8fff00546a047fb802a47ca3f4c015246d1e8600a94d08ee7005467f476d802a4baa347c0150d1d19c600a86708cf7005433d4697802a1e8233ec01519e1196e00a8c888caf00543ff4613802a3012307c0150cb517a600a867c8bcb0054a18456d802a4ec228dc0151899123600a9232884b005495a4215802a1792013c015004d00ce0e18e74801300cc10a80090849104601c889c801306440048033042a123428d86310ada104401f806907660ee40468069038e135a28dc033042a12342b6851a8013002410a8631006649ca081d45b0f7d00260048033091a08540c886310ada104401f94fd02060b0c9d386c0820715b49678631082200fc03483b30772040c65c808d06b21514a8345e7899a15ce2c493ae8adb18b41dc83b3210223b226bcca906b208fa246c21500660c8c2468cbd04ca34b2246c21500660c8c2468721195d123610a8033091a098467c448d8e420852212c323091a1094657448d8646099412c8ca2884b09941278cd6861f0c3c2128b090c9e2c32212c6550ca22dca187cb75161e194c5c0421580660854187832319f232ac1318c0e861f0c8c1878c1304ba301a187c32304be09a46574215884a00cc19183ab07720854492832a842b109465a800900660c3ca7e86bd0aca15dc24686bb0ada085425243338702346210ac323077a0eac00494fd0d7a0aac35d85770c3e01ac6289307042a2992187c3ab06460ef4399856d0ae60c2499a830f09ae26d49a7923f039a53f449386bd240e0aac2f385e900d6019428e8333012d17a69b1830e8bcf00ec95d44d7864633e4655830d1a2d0c3e19184d7195e332c1878c6c89af321c186831118ed085619182151956310c1478d1088672b741e98a6c885b18848fd442580660c8c6608d3104ba343208cc32304c21092081c069077a0ecc08c406188ae0642019c1910066018468680610066040c68284511a11040e6828103088e541467e8d1b085a1ccca62442d8e1e345a208cd930859040e6868d0508763402030c061082200fc9d3810280df09840374103882215dc2b6927700c2104401f81030aee0ecc2b283b90ae63dbc3cf808b028a105c24988e5025250bc45a82d1116110460198323086609842084433998210961368c06842b0c8c212821519891096145828918ad07b612a832304c2328a081c323077a0eac15491ff0e850186019832303da330403081030823097c6124103877a0eac19182a91982040c037c24919cd018601981ed1a8e35bc1918cc100c200242bb85650e6206442248445184a36140e8806f082252c4773812918a6123c144846f14d9104635c8b3680df0ef41d98899059650bc35c806f03ed07b619181ed0bd107de19183bd0aee0eac2b2848f18dd01be0fb83bd0ada0ecc1dc8573007201bc2088beb058a18b4439928b0ede4cc45f985168823005401c83b90ae604a404c94c9011101be398806f166d07de0358c1a83db054c19182611965040e00a8039077215cc10c8d2500d24bd47b78145276101be39a856d0e621a5c64086250dd6033c03292d280c300cc1918061196609846a34061806601842b28577091a01bc19183bd07560aac0198cc11ade0a2c2368a6c80df0c8c0c884470bd1018619188528067005400483230e6a0ef439983ab006608643108b3b0bca190460193030bce17e435d82ab00c23fec081819100de15942bb848d03ee34fc6a58411260e07b42388c4888230c8c659825f182d07de00a85650aee12343998735043217942f38b3b03ee35cc6bd8d7f0d9235dc191800704260fec322860f0eda21144208c4f04be4c1c60f41f7889211140fb8d870cae30a20fbc06f064615dc2b6846d03da301c1459219024e25b20f6c323075615943cf930703ee07b41458215851a30ea0f6c32307720eac1988a21164a2cb494b8b0882070c8c6828cab1a26344467e8d171a36084c01b864508da0fec30786c91052)) (q (ReplayFast.packedGroup 6 0x4c2f4414980261792037c0130ad9009e0098612804b004c10a40218026009a00dc0130c8e188c2518c788027539c010801b0026085c0128219011a3f3a012c21d162200842618149004a0fb4a1b86bb00de1e1210ecb1100420e3a012c02518360ba448740218432085c58485d90ba218fc010421b8ef615720a4cc1b11c223da010c149042e08641638c1b1f9e07140e8835f070a008410e821b1fd6093c823421d842e08641638c1b1f9e072c1af85d10bc608741ec922684370d7c1c2821704320b1c60d8fcf03a222d40e28149004217642f1821b057e1c1c45e42bf89861d74513421b8bb2178c10b824f046e3dc419d88b10e0e0afc45540218036004c10c806f0986176410d85e3004241248648f91116a0cec11b90db0e0e1d2c15f87e91155052610b8219058e306c7e781c503a20d7c1c28149124218dc86485371255052610c84c3183601bc2ec80130436006c2f180210c6a41248648f91116a0cec86d87070e961fa40a48a26916b241429b8906858f23ec48782c705d20092163c35f070a22d4261890311f6243c31a890d11ee0fc410c821b058e1d2410b8fcf2092436c0e2833b1f21243610c928091f70d7c1c288b5120601bc26180130436006c010875d057e23dc11b88e1117a1d2c3f48a2691c30b4401248bd8432085c7e7904d2092074438a9046916b240c2ec82190bc6244438386f1116222d486d824f209922d645882190492098484448b18432085c7f8903904aa3f7a1afc35f18360094174890f05a223dc45888fb044217442f186e511f62c9436f890c9163130c35d838907da50da1afc8bd0ba208642f1821706be1b94593435f83a2130c1c4835f0ed21d840a485a50c73164c2dd435f838a072c1b084c306be1cc43ae82bf07de18e44708a27116a0f24603928523f24fdc458435f8986176410c85e3043a1d8c0a4859303e60e8c1af93490e09306e1728024982f097c7014c1384a637c23c2c0130436006c010838f07220fb43f487848987539c2614c0b87b21e2251bd41b146e468c2278e509813033481a48cb86f24bba458c8b111c11ac63588ff71fc2096c81d48b1919621e44584c0783c20f6c90b4c058d0a35c25f5c58326324aaa5f4c37f2a192f4e1eb87b0979f43cc88f8447221d2e0643d88810f9e1f949274b7b86ea0f2461b9275073249725bac37527492dce4dd945696db1b1432386c690af08943ff409580b2025442b4b5986024fba59dc03b036a009c09e851688f3195423c4b398b061b7443487e6966f00f42a14975943a4aac50a493583c615b4a744931833a1242497c545039a3b44382492d9936001a484d43b105d223e4478e908daf0fb436b42c187ce0b0247ccbab26f50a8e19182a291bb16749f0458b82a2162a46cc0351a5523562208da29177111c6ab410587e204121a8c3af06a122e61918f2a912f17eca2f474387561d0a448c219291d20a61918cc08edb0c8c65546d7a86e1db2160c2d9058119f65b88c5c8caf0f6441445bd876e319a20ec3cb17d10fd6176948c86330c8c18c43bda84652621a8c3bd0cf90c5618186d6823f09e459c4025912e22c410c821b06a200941d183db271222aa012c8b50436085c15485bd019600949718890804b086c10b82a90b7a032c31c926d0c9a16f42e885e30b264ff40f986e5023e051c470802507da22ec45c88bd07ea1ce443d87cf06290096936864d00aa004c01292170cae369a1a8c897116225d446a8351083923564ba821904360e8c45582c501ee25d420e48ab915623dc101814911f1233e0678d9c912f22c446782d905b6225a20ec41d0c71233e10d82170cd216f244dc3f1078119a61ed889a8bbf0fc433443518bbe174410d821705520d4493644c38432130c453904f049e4372453c24904c2422a1b1c36b10750c561b182f9062919a634a82c6857f086410d82be8c97101c2bd4639917a224410588d88b7b289c20ec14911790f766fc824f1c710d5e1bf883a857f0fc415f41eb87ae0ca20a4c64b07ba229c1ab8545078e177c2e882190026086c2f1821711c2163c2de93490b82164420e88cf0dc6232c8f786db10fe1dfc31c866f0d7a07ac05281e905520f5c0a4892d08de3d220f5c21d042e46ec0f588b9028e4c1231cc8cb0026008431c88b101c219540578ec88c73086c10b91e3055a22e405291ba8b7b23842d085df0ba2004c2f1876111ba16f442288cf0dc6107433388cb0c9e46f21eec8a706ae1514470858f273223741ee83df07de0fc445d88b505c20dac9d286db119d0f7645383570a8a4e6439883dd11ba23842ef85d90ba2178c10e93490ace164446786e3013e199c46586db117224b432781511ed10f7646e88e1114e0f1c2ef85d104360874458866905da20ac328888100061f941e083dd0c72061459d4639966e545445d435791c20d5c2ec85d10026006c2f188d511ba1b8c467842f0c724ddc0c886db0c6646048ab8431233d239e259819091ab1d742ec85e31e52500c694464b8c96229a1abc9090bc617643828219043a23541b0837506ae0e8c68788b891ab238447388d50dde2d0c467490986fe2d6449a893112121bcc5a1892e96b30f945ac937f11a92d66453888710ee23848f788ce968f1694a054b438b121b6c292846a967708641c293010746343a59bc3e111750afe34382c68577) (q (ReplayFast.packedGroup 6 0x2ad61f283e11569328e204849085633cb415849118b52244264fcedf055904368638ef9021a384a64dc03f2541324692b91ae991b12647654c8b8e2646c241ac1e31069322601f804903a9226e39882791135321e70c905504a642425aac3db03e51a6e7238e4b0d3639223f4c7e916a9277e54987e715851fa63f489de990306240c3802098f32a143df8a8c93bf0e041ba89de96ab1fa44f4837b16a92efe5df8b690db62d82528c56114a1314e4ac8c5312a51976332865d004931de267851c98eb1b6c272431b86460c6a639d4211176547c897444384e236aa0d3d11d1f3a069c710429788860a5a637c2710a391f460c187d09633030458c4c6d8306145403581d4989f09e415445578dc22b520adc5ad1ec2056ca51447b8a6611ea0adcc4f02b60f6c8ef895712be25642998556989f082c0ad83db23be23d65608abb157214cc23d8ac282b723d40ad8947297e477c4a9895712b2313c629c7bf12c1313e43f880b18330644553c4b123d123d6105815b128e2b1447a8ac2928f09e42d483f10d0e041477786fd198d23d61058abb0a66477c55c84b90afe07842ce8beb0b662a4c41691f523ca15949e58de915491f460bf80208aaf258423dc4b70b021b6c327927f10f621f443f881b1012202c2d985590aae11ec55387d0913b001c83b824b22111c9e1bc92a4853f102c0c8415ba946477c0ad829f02ba1c9c8fa849727a215842af8563018200840c1895312b225344b083e30a661b6c78d887523ca2274215851d0dda1c044a3846a913b52fc4b1860d0e8d1c9e0ad872723be0a7c4a7894d07c625843658b248e4f254c0add1df04162ae425c94a3157616b447a8ac502b652bc3b48ab702c64ee20adc20b1586082c54994a311ea2b142d491df157212e41ed8abb14fe16b41e792ab0dc221ec3bd815b15820b8c0b686731dde2a943b4889d0a660d9c393415b84162aec955887f101612e429989550aae15cc0a381f302b607ba47ad1df04162ae42c084b9157629fc1f58c1915262b0c25c88f49833169c2ce815d23ea125c9e88561018200840c1842b0a3a313c6d548f58b3a23d260bc5570ae52fe660b8fe0974700640068168810f00ec0434b8b983250fc5024b3d9d723a9426f8e72966b18cc9c04b27803210ba58cc0d100410fd62a490d285b70fd44ad82db164d1b5e5e286f1171519de5fc86f117450b6e4ad82db16322af216dc2db18a62cd436b8676966b0fd44ad82f105ea2f0a16dc3f512b60bc416d8b3c96272c4c59a4c6784f21cc41f88c5d8d0e0f0490e88b5005f00bc3699444976715644aa46d7804e057400c868901f61b5c9f143f587ea2bba5d6d02b0f292d8e17c933c969b18cc63043f592b62af40ff8abd0cee314c1fa8b4d142e24d49fe8bb2969b256c55e81ff168e2d344798a16969b2bb41e4949115ad0fd64ad8abd03fe2af41fa8c530cee2d8c50b93fd169a2eca5b1cc530d1e285a1fac3f5157a256c58cc1ff142d0fd633b8c5327fa256c5d68b1918762bb454d83f514e12c669fe8b3d17862d8c58c86dd04ee210c08e8c578dce430a5d6d3fd12b6477c5d68c3b17672b845888a9a975b4ff45e18b6317660f3c630863317592dde36e86db16ed314e5758abd0416256a5a6c3e5169905761ed815c989f1bb428f94fa989b0fc465b4b138de22c4a51dca3b14c1312631a83790e552ab65568af0904f02441374677939e2af4102895a869b19dc1a6882698871ccc9294c3f828a008249ac3e515e10fee49a9376812b0fec04a45c787f6171a413c3fb104d30ee1f18a86986731149d39242985b00241384c2188be1836339860c983f0fbc60dc75d1a5118ee2fa863a980f3dd4740920089c7155c2714b4d87c62d325bac53f16770dec59c470b990a1c2a41fd215055220fc18182a2964f0b9c5384aad8de22ab2592c6dd16e92c461ba920c96130b949064a27905647e434b48ab842e22aa4f0d20324364f2a4bac23706d20b64820493580221352359c4bd0d651afe3d086be852b029414a492b87de1c0406949218c061052488c7010209241e04e8020869f1da41a740d38b56241a061c0c301a60082487c42b1b5524360af849727a217a40c1808303a9241e3ab875b0d0a1da2482c87905a65252481c17d030217a247dc06b253522fe0a393f687f70fec45f48f7808a2232468c6e125250fee1fd88d111db14dc0c848e58dba0b4c1f193a491c70b7c36e83750b1a4e92470d3b324550fee1fd88d091bf105c20a800d282d21863ec886091871d842e043fb87f6238a45ec6ef19a24dfa3f6c2fb070a311a2a8c6db25250ffe32787ec87f70fec1ff86db0b124a4c3df44e789ce154427448b58b563b92458d35b118522ae13c83a506020aac90a80430041110e221915b086e4612221c44f088644ea447c975141521061ed80cb24291fa61b5836f06ce27823d0c07110e11e16706888e8ee733740c8474b80d61e7a34bc3c529dd1a3e2c993208cf7011ca3142cf875a0b3a338c2511bf1196e2d188048caf04a4918401380262cea323c0131269005600980148c27004c420460f802623b22f4c01311bd179600988e48bc7004ca3645d98026195a2e8c01318f115b600987a08987004c3b944a3802654021afc0130d1d0b1e0098670857f004c33d421d80261a5a10cc0130cb5085e009860e842b) (ReplayFast.packedGroup 6 0x81c4a9883f1589224e6938832907f224c083883f0b3a160456084b7157a14ac2d98aa51cda20b241fc0eb1126041c2ce8581158212dc55e852b0b6620b441991e50efa227c53f80f7107e29a432980f7107e345c5344893820e2af4a14889315891a0634086c49127041c449810b81ee1a2408582c8912714ac2c088931116202c39e85b291273f0453f416d8ec61b12083c10702da272a346c2b30a7f24443b4416d84122ae4083d4a301d614fc449890b13fa041c2d689d3138e27543b483c9280219cc346816d16820bb44df490b820e224c2d4853f138e244408289c50dee1bf44ea83e106d60f2407589b9137e21e444087e527f5224e29f8107138e275c1f2859d13aa224c4df887910ea22048f287e5272e34a44e984b70d2e1c6423f4893938e16742c0889313a612dc582890b10fd224e2c089c901d6529c69e88931389272625889c893fb12c425b89fc9a831d8c689453f8a7e528a69fca751a77195457c4d2d87da4aba5c4c941015e252a3ccc0f70f3114fe104853e96830f6c06592150cce19a61ed827901962e222ccc2790cd114fe6968581020e16b429f8ac1096e2d045298ac48a7f041c0758d2d1a762a941b7853f0b0234fc5a085b3158a16641f88105196e1bb45618b39152534fe2588ab69a772a94416882f23ca21dc9e58ac51a7635045604d3b8b52041437b86fd137234ec5614d2d841234b20b4c7b302d134b669f853f0b0216b46968ac10ed212dc15994270b6534f61f681e107b609e406592151712310c10b82151a7934fe104882f01d634fc43b8d41958621e467c8a689a7f041c6948ac09a7721e45344d3781de03cc010483f87da07841ed8279019620fc91c430386460c0a4dcc21710810c6e4dc831b0cd134d650d864f143934c61e483c7143934b669481069a572b0c23f8a689a5303dc3448131025e50644b7437786ee4bba693c77d1a2d346e07b868927c5345e17493cc9a2703dc3448cd69a2350b4687c12f026200e4070419b8ca6066a3e4c6b50321066e25b87d90f92066a684c3d313c11f662c0880b0fb24742680c6dd1a01341639e847e9a031f9c43d877b19eb2ffc3954c7d857e1b0a055c0ad01552fee546847b15090aee3308c7c856f0adc15d8ef305723baa57fd07704a244224eec64f0ca627724fbc64f0ca629da123c2470a250ade8609079056e3c3a083ccf5020e08244e548a187b622824d1c6bb13ed1a7e0f18bfa8cd700d498a45c780be171a083c467020d149e57f80ff0cd50d1e1a39022864f1aac34f431b864e0c6a0a7c527029d2366034876a8caf019432b45f18be2236230bc3c51345171e30b85c699ff0f8c5414cfd87c60f945474a8b87c62a2a67acab9020f1cf40834c9d8db6290a582c64f28a5277e16e8ac093b30adc82d4107820e0824a5180eb139627044ea89d913ae167482189cc93b327542c085a70b5a24ac4e2836b0f4a26fc1ed8c3d019607bc4e694a70db611ac376854f1939242e40594a70b6524161b593cb23c21f561e2890a8f4b0f2448245c587b6032c0f7812f01e203d4261433d825e04cc07a808c857b01bc09741078b5a0af4a5180eb020e24aca138763067a29fc55c8ac3158a14fc1f5847f0b6629a4416882f19f2479443b8abb15821d1c36d86730b8a49fa19ec5ad0ec6509c08389ed13ea1e9423f85b313b220bc1ed80cb0fe221dc0f789ef028e1b6c93f950909cd0af65828ac50b5a528c4e38e83020e2a9453f8ac307ce0dbc29f872d19ea1da4342802d07162a4c4ef910d1a4e1b7417c83cf10ea4d9c1d087d5032e0af419e4cf595722b0c67a8ac10c9e33e433691aa99f30f6c23d8aba99eb1a1479491992832444c282838b0316170c07885d8960b041c5a08b0513d12d06552853f112716744494b058b3a4f2c445880b0f4a16ca57fcb0516820bbc57f4b0585c60b5458e466b85ee19ac1758b04860709e4181483d807a20f2679cc35236920f601d88f123f90d1e262883d068e1462678c2671fe533be0bc85a7098a20f41a3851c949f293c0034c1d82ea30741554ceb84da094c8454ce784da097c81d48a199b2035c45041198232303a671ce511f7a06647ad4ce18d5246aa2f0d4b70bc1336e39982170e85335e36286c3031617d4214863e8e0f1c1c28c4cd3884a0aa2527d4e3149d33462fe833082271864213410d9e2a043409281131b810c361868dce860708ec1818081078122ae38b871d23590c0e181823d1155333e36f8ae6999b17d4a2c4ccb8abe4c7a664c3b5028a1092663c5a91ddd0cfe76b833e8c8717343214707899e1c1a18ac4cf0629091e123851496b3061c5ac43158df60c52458c8b11fd6411c12790c89967519c1574c87990e37ac1348cb28ce319c47044cc5a126432412c9046889742ec85e844b2141330e82790dd049e3fca660c03f258508fe003823f04ca092c83b423fa212093c82a41b18362388411f911c811f172404749f7a5b227da65ed2cd0d3e466c35191a48d3f1a7c354919c8f67078c3d94847a0660ab211fc1b31e7d05e60bc93e5272208fc9fa8846823304646124cb384a237ea64ec56114a2327428948a1855222845c4c2af0c020aa2348c4570896389208bc691022d2e1e5d1923a970b2e245c3840b170932be41a821c9957169c79486850a0a2012654d2fb01c519f620a86030cf9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1dc455b8a0f1572160455d82990db647bc43d887f1036202c6d689ed03d2139c272846f27892ade5d593d1157629a40528ab70962102c23c477182b61dc44a949ed95762ae43b98ab70816318a470c27705a24a7a166c5951812033416647458b5e1d1469148cd8406285a3a2c745157a080c6488a168e8b1d141018c91143a0f244da8c9104060f8c50a87bf11021f943c389ed11991d165618c91141e0f542d689b50daa2aec8f7887523ca2384562942707d627845978745154a19cc3768185070a169c4028cab898a0d6a470cac315761b6c14c802d0d0a3ca465588e12381324660589b5a9463b8c5db45af9cde16bc1048203136a2bb44e78a171dc60f645708ad708f62bba4dac5af040616b44da8c91143526d62d782030b5a1da44da8a1d032212f431991a3142a1b6c8d794b724ad16be2d78ac099231da44da45af8b5e2af24dac3d90f12041c14bc49727a203142f4841701060644320842b052d16be2d68769158626d4a1385af022e064455d86330db632448d149b59cee283c0c884bd136a2aea73bc3d90f122aec23d8ab89ceb033c1564e7381e2129a737c5ad05b6528c5db8ee30ed239ba736c20b0531348e47e8a7a92070bec1ec815f27a2240c3494c798b06348c25e931894c714a416d48fd951a39b42c18a7f0416080c4a68a0927a22eac7718a8518f202945318a830db621ec43e86551036202447e8a809cdf056c27d899f218d39b653d94a3161a14d44e04b0d8b5a1b566058e82860f1b5418342d585c60b545864e1b881a3c7466f46d78dde1b5a4c9c6f313252ea6a38882c962b1bcc5d448cf86d638323c3c0cf0cc61e1c4674b1396261bcc58a4e0d8de62d0a701c03925c92c1698c8b049263033c3318931119d37be066812e850f0be41e587dd050e1f34a414acd87962b346f742878e5a1f6c3ee83a110ee0a1a61fc085039630fa39fc73f052538060be94729be30dc46f84cd999b21e4e2ca87929be348345714def9fc60a4a61bc64d186d37ae6f58def206e096c7ee4dcf8d22373a0c9c011001a064a6f5cdeb049e099c7004deba10e093472f46919bd61a445a04deb888a11442298e28887f391c3fc843f1c69373e78c8e44867f131419f818a9b8f29cc1108a9c982317f46084dc396fe44aa6e0c139255131a60638c6889af135c1aa4bc7978e36a617982d9169d2f1e59f82dd178d14be0ca852e9b4f03dc1af82c89b47169c3e8851c9b3f219c39544038d12100a6cec0ef285923fe1d288fe8a6f14dc5d74d9b906a1792095d2f11e3a04aa349c69303a514be2978b8a9b0b03d42f247818b161e046c24d958b5603dc6ca4793819a1e4a6cac69526b922a625988a89b2711b484848f984f223e26bac3851ae9362e07a80209b0f0f94a4b4d85879a51ba6a4d1bb2706162a49dc93b10cd218635a88611a91360e40d858b177535fe1c4912a9af707bc0a393949aef020c0104d7585f651426b8c0a527a135be2c58ae29ad71f941ba86969ad30f144f64d6587c627b26a4c4b31a9120961ba88249aaf05640b0802084f709ec96f4d4d963602bc5234d298dde52f265dc12f12de04c263ac4cd18e9318e75d8f75229124e6112802091fb102c29b943311f924de49b89c68047008c9bf493793a224dc4e589490b2649ac4ea851f139a16344a485930db61efc43d887d103620240c8840b09c2139c2ad8147240207cc05283db11fa11dc32a84b51271040e1f2810293eb520494d92fc92d701bc4b58132926f27444fa893698bf0b641ab49f593ea27044f789d707ca27544e687bf10ea47949bf8d29139d27d64ea89cd0f7e22043f283c905b2355a4f7c75d26424e643428f292902170c36280f5197524fe32a893f10f127b617293b493bb195443c80af127f318c43e493793a224dc4ee493b8fe2162a49bc93713da317c49d89490f52029449f89f50c9e06444f78cd18b1a1b6c6a691270e6d24de4e58c5f126e24fa441d37f1106334249bc93705ee0644319944713a9317e4e989c713aa272c6b287610792317c43e877d10f61dec32785c10a3e273436d81910c661ad41fb872a9acb0f2462f88810fca4ef44e08d5f86fe20926adc6dd16f64fe430b49dd9396274c4e389d513ba26fc176858d160a21f43e4c77d0f91355e1bf9284927f4b8449f4d4f831e3e4a6a3c0e50261350e3d084aa9a7b1b0c3628c5b0b851dde30e8776997f0e9c13f8cbe9a572dc442886c699f31bb49ac4cd18a4a51aa18ec31d0f292d0689f918f089a391a499d2051d6e24ca59dd0f71d4211bc88948f1853a23c2423c847076a33424b2c1e107b6226a41fcb190f51207e3798b388a6b05cc1048ab885630f5c158429185a20a42295c875275221ea293c2e514e913ee293896482e70824103810702e62af4295859b14d220fc5618d2b10f212dc43a8ac1103e14d40168cb715763ca41f784cd0dda13ec5524535957a2a4c561852b0b5a2cec37686f301a60fbc5524397953e2be40a78ae482e734f44a980eb158605cc67c8ac082e7041c07592ff01962b0c55e82bb08322d04552818f02e62aec55e85350b5a15241cb8e7708de3e8a69ec10715262af455d814f1585349e39883f11a4209e41eb93df271a03bc323806f16561fea5a0c83f13fb0fbc65b49c98c461c2a4dcc27f1a5920fe104883e92170ed41d3832c907f) (ReplayFast.packedGroup 6 0x45e2908bea81e703cc2bf8581022e0fa42198c0b139a081c4ac44339a7203ca1f4c53513fd045e079857d23ea34e2079c0f3294603cc08b8535020e26fc4e789cb0b36280468289d4852f1f946b44117961a03ce1f484bf01e611ec14b91f50abe240c7718309022e2ae456e8aa915aa0dac36d846b0dda1bcc0828476822f03cc25f890327a211ec14b87410866029408b88790caa21fc39e87d8822f03cc77184bf08f60a5c1f485ad15ce06440b1840b022e151c0169152822f0c242758d09022d10ce1848a6914ee299c53784630db611ac6d686f308ed0fa625f80f327a211ec14b89031dc619b405283d907d2206455c8add08662aa456a8adb05da480c1b586510c2d20662d68769014a0c2440c88790caa21fc3ec84b71a122b0449f88fc90332be440c865323550a5e445829701e64f4405291f50ac6157c25f89031dc624141e98ab115be2aa44f08ad495630c2443c887523ca486447e8477127e535a482c30915fa2acc5618905243223f2445c4bf01e6240c5348a770792306214bc0f3097e0a5c23dc51f121a377a14bc0f30b5a1d9425f89031dc60f6414b94c307d23a142d9847b1032222c55c8adf02062b52445c4b70caa2ac45728c4b15f5206657c84b715b911ee55e8aed15ae271457743e988f629da079c3e911160fbc65b830901e611dc264859b0b5a23a440c8c5291170c240798477099216b44748ab5133e1d9c37986db06da21a240cc19118f2267a1f4c3e9070a0c2407984770b36132446688fd07d63f04444888b1042202c2d986ef0322166c27585ad0ece151c266881909f205bc21881d7028e220a264c4eb09910fa618480f308ee0fa444388771766224e4cf82031b2d03ce0798c4d112603cc2d688e9097e365462982290ca608a40c8853d18a618cc3b3840b0c8246cc5b8914a912703cc1f88cb711252ad655282031419224e07985ad11d212fc6ca8c53032212f428f82290ca6224c68b855910b6201c4548766919b34545624767942a080c55d43e9a9ae080ca6c40f3897e1d9c0518d3b07d20bec1c292651aae075c0be80f287d334ec3b384bf0b5a23a40798497099223346a08361032218dc55a82e507d135065f28d76956b132455a88cc9a771d9c25f85ad01e6125c2a34ab587d2080c9af43e9958a2a94377949307d11d9e69785ad11d21d9c1b0838503221dcc29e86370b6620c441c877b0fca1ca455a8ac50de22a9255acab51ad134be2ce94271a2b080c50f47678ece16b44748763053244741bf8ac3284e3a5a14cd4d504060a623b3c5ad0ece151a629ca1b136b080c56047678b5a12fc6a08766933f2b0c1018a1c8ecf064411485ad11d21d9c33686370c8247244fb8d3a919b233455e49099572082c4ab479d8416252a25fc79d176e47d49e885631aba2edc7718c531d4216744848191097e4b423cec3090b5a267c23b84fb176e26d4275859b27a234543368ddf0ed23be4871890902221e724cfcd09176e3b8c750859d18a6267c4844c539cda34ba484c5b3105e21dc629820b158629a44848aba9d432b1410589629833306453c447b94ea29bc23d8a6c92130f4c48485b29abb34246ae486990d2537a74bc2290ee611fa079c0a3156e03cc743c5e527ae0082449c653096e224c2d94e85905a20bc8f288771d0a21e45548ad707d22b7a742cab315fa0fa45774903870a240a73bc45f243139be6ab94389b5b342453c432b86560c8c6b24d97957647bc5074d778ec64472054c0ab015229b2657c9bb195e4cc26b2c2fb24ca26e46ab4d098b5a31345294cc3a1f213dc88849b983ca26e263bcc770dc519ae2f8922f0cd50c6e8258e1104b6436213fc717234503be1f6827903c20c6a051c27f01de118405f80a2995f18ac28c49338bca1242453c5a708be32ba24accc3092a229c66148d5a40a24cc75b88d51b2d33c621e9176914309e44504ce799e2339c9a04cf1a1ba33c47094ceb807a532a672d31719d651e486e49f193e23392648c07326612c4e3778b129657454427b8fa28e0f1c1c28a4b0584f20f5c595417382e611da4ebc4c303dd271625b8b0482e705cc4e289d7138e273408189d4938b05cc2d694a301d6271c36a83d91396273464889d31a1227f44e24d09939a1bcc1b58b4313a9324623d89d482e708242d694a30daa05cc55c4c638d5e36343914bb39766287a60cca6713c229ba5d9ca07143a28546848a0c956f04c409780830bc927b624b815f27a202ec06285e90fa2020c0e94771810a35da3a2c01503b513962998ae488ef045c3a28d2309ca1dc44f682db0406285c5d593d114e211dc57749ed82e6273a3b8c1171579139608b874515ad11de052893e822f13943a285af1a46082c1018477050216b43b88229142a1efc43f888110161f944f688e9022e287c2ce8c1893db0f246b24771820e0f640af81ef0ee227b4065815a93db0f640af81ef014a0f8c24b89ed0bd2020c0c181d306c21e94a59950d14dd27b64bc8959295a252a3b8c3d902be07bc24b8ad512ae1efc5d585e9110229b404181830fca074c1b087d4822f00b43428f29022e1b0c37b821688ef0a041f18107092e2b74101820b143a25841ec815f03de2eac05285e915ce29dc041818315a20f1416981d30962102c1b083f90fba1f8c403880b176611da272c7451572041c2d78d231586)) (q (ReplayFast.packedGroup 6 0x33fc1708b24862f2a5c54c8a9f1542193c4d3887d10fe202440583170321007650788070f9a08a4629801d142e1ca43eb8a0905c21cf43f0877d1032331c33986b3142120663e6822918a612dc403801d0e521f5c5048a1706ea0c2455a838902f208dc82a47d78fae201a394ca170b02282c3f68ab5143a0bcc1b483e109930f249cf401d98a6201c07687cd04524ef450485ab0b3612dc2c084c90b6620cc418877d0ef600741bf86350ce61ca437686f30eb60fbc5064807900e283a406c0bd04f215fc24b806f0fa2020c4d091e2900f1f341148c531a5e53543c28a1c8f9b03b48ef8a0f01da477c62987cd133e282417083e30b062fa450a47cd8f9a1f5e9de80ec8f9b1f3407691df141d1f3607680cf2646477c4cf83c9143e314c504889f110e21dc9018a14833716240cd4273844209ca3d5c52511651e761c28d648f0b16344e246d78e821b5a18ec3b506391dce2c48c74805f541c01747678dba2dea3a2c3e711c11cfe2cf8f368d23147c348473d878620922f3d4a713f516c65d589028aff031c582447781ea4fb20b9c30902e50c1e18484768287050c183427b817a09ea29ac1950a6902e62d38c6e80274d8c009402f876a00ba05bc3c31701000605c8001016d15663c280068aaf23540c8453f86f2513a148c2911fdd14ce60b8bea8a5714ac6a2828d135114ae81791db219513a63a281dc85032b4c57340ed850203b4534447f8dbe160439693f30a562faa234c37904420b9c61340ed850211a4076819110f221f4404887f1016195418b8aba81db0a040768ab888eb4594615903e88d30a0456144058972254a1efc59b15790f4649587628503064414080f314ca29dc9f9887b0ef61b741ba853d289d0a4e130825f1c8d0a06149828107a221e443d87cf0caa0dd436e82e504422b321e8c28115ce03cc14883750a661b7c67a8375078a219c43787cd0fca0c4e18983991ad10a06149828101e62a8443c88810fca16b41bf8d690f4a0f7c1f283e11a462a8c54885a90e0214fc3ab43cb91a221e218bc4b10b02102c553855908e90a6640387f112490a4e07980ed15ba2a5c56a829310f61f3c37083c505ca08841b8831307324832140c0f301da0a6418b8ddf05020f2c54d837515de22643d286ed06862a1a1e5c73d01e603b41e586e70b3611fc57386df05ca430a1e5c59b05022a8454c872d05261b6c23f84cd10ea21ec440881b0fca11a41ce8d68873735e44a64317952e2b5c6ef82810b5a2b741f4889915521bb4166c3ef01a50a66a6180ed01e616b414087630dce377c14c85b3059a0c5c149887510f622048f2881b0fca0e6c57488dd15c10e6e39686db1b4a11a426689351ad10c5e57e8aef154222cc57342cd95aa2a5c56b88b315bd0a66416882f23ca21dc1498afd11ba2bba149c87913ca155c54b429184422a82139c2e706f209ca119d203154103b614880ed0f3a29a2076c29315760a4c07980ed05222b0c54985952916117c11986e1255621ec43e87cf0f8e254c1cf8221000e04741bc8c268527082c14880f301da25844a783c5073e08841b88293014a25641e292ab241a21f41cd93a0852739ac4ac81470dc22e04955429182ee03b20cdc6e125564a442744177a9160b32076c0ed033603cc2d688e908f60c5c11440ed976e16b447480ed01ee05dc0cd8a7f04ee0f44079847b0b0a1d9c0a8899f25561b8443d887f10361dfc3eb80a50bce52cc11085b10e7e13a43268ca28337283c0bbc203176e16b447483c501e611ec07680f714120b4c1ba92850fba21dc44740ed81da2eda08ac53d080903b607680f308f616b4474819b079503b6079847b0b5a23a408a85e71692088407685b129663faa076c5b11dc203fc0ca82b502622adc04b813502fe13ac7bd80ed00b24cb40bb419b85321dcc3b38d390b5a23a410180f308f60a443b982290ece34e42d688e9078a080c62982931412066c052812e8527314c25b85ad11d2194c079847b052616cc2ac881f1a5d0a4e079847b106220e43bd87e50afe0a4c4664773853203cc23d85ad11d204545a482e504423faa149c3e5116d0456149811501e616b4474847b079708a450783178ece1eac4cf4293822a122c28f80f30b5a23a423d82030ece0c5c148c2910526282416983e31622267a149c3f10d0e3442148c0f308f616b447483cb0452080c697877314120b4c13b837104421f543ee87e30f8a202c148829308e216ca3b9cd2f0ee616cc46683e51a5e20b48f287470ce64f8c68783ed1b390c5e3b380f308f616b447483cb022a08a4101848b0a3e314c25b8653062e2064504886d0b6615640c88825101a22a2436c3e308f635ac41c48198452314c32984b70ece11ec245851f103216cc2ac881f832215fc43688a890331d9c23d851f10621dec2bfccf906850c5e08a822918a612dc079847b0a3e15fa08ac317022a30146294115822a206218bc81f01e616b4474847b0a3e283c3b381510dbe0de418b87cd10ce33d240fc51f01e616b4474847b079623343b383e506e20b941fc87df0ef61b7c67a481981e6179a3ebca0f23761d9a2f3c47b0b5a23a45a494ec8aff34e469788cd18a616cc1f288390a531f9445b447b88f62a4a25fc16b03c61f5a23dc2031415118e0a3857287d314a41f444338dde1bcc51e43e986ce207a103c5210bcd) (q (ReplayFast.packedGroup 6 0x14c478d887523ca4dfc57b4533803a2572298c01d0ec62f2c4cc86ef26de439a290c01d15c50a6e00e829b15c513ee00e8bba897b00745bc429b853612e4053429b853612f2272c9f927a112f61048d7507410a6e10480a7053612e60838405803a2abc67b8e0c87cf0074467899085370f6c0f083a102be4f445e98385053639c21d0c01d1539089e175891884130f9c11383a1041233f420282df151e2a14258c59f0f5510161ba8919241a2ba21f3c3a1044e080e4b1859f04050e861d0868f07cd0fa62968d9087cf0e842c9822704120dd436e83e715ca2a14564873d0a5a2cd21f3c3750dba0f9c3df852507c62a2c43d821f15010f9e1ba823d241a051c5aa84fa87430074113820919f62a244ae82df1be10c1e3778992844f041c113820912a629fc36e830712f229a413b8a6b157247c456283eb26fe221c43b92ab15750c1e1048307020d0b8e00e8ba0844f29fc4a9822704122b041838a6904ee0b8c36e8a6b10862ae4052948b18650c1e2c9830387b607cc55d81470479089e00e82090dba2bcc1138ae2847b13342928572844f4aac105c5250e4d082654682091586029c4b082df12321a3c57e4209951a2b0c57c83750e7a1f7c3bd8ae70dbe1494395863315a1080e3d5895882b71b7c2928c48822f1b3426a4107803a2afa076c01d179103ae2608bbf18ad029e57a801d81d6080c104801d136e041ca51801d81d6082c00e80ed02b6256c053896312b2040c4b040eb844e045c0f380ea844f045c00e81e7176d045e113811701d5089e08b94a3020f089c0834173801220d208bc01d15860c0c00e80ed02b60b6c2cd8583014e477c08b8abb1572148418384b902e5045e00e80ed02b60b6c8ef8307047a166c2c18ab915760f9c25c852107d6045c2d98a93105a4f448fa91e50abe158c3068b2e860f00744a94303a84625120b9c1170b6605cc41691e529ad0b3e07b85a708ee117c6cd812e847b029c562412b83c204aa0b9c27907b60784549812b82be0e1473883231a5904561ed81e1022903ce13c83ed188608540794115915e1a24079c27907da310c90e823d0606085c15540a78e620b3c09580f307ae04541f88d2704f2029c0ad8c5c822b04ac0b985ad059e0c1c08a8b5b1ec100be0f083db005e2592167c12b0b5a0b3c00e86d5020d0b3e09580f30b5a056c7b082db23be0b3c2cd820b121225844af89590a421e12167c5ad1ec203cc8ef83d711e904ae167801d02560e8410489c2874304ac54942cf82562a4c105894e859b0f5c1c289b90f3a0bec7389265127108a610e83430d2a0b3a08bc59b022d089e3c993f68257089c0958b750dda14d40ca85ad29460e841d180d2844f08a4095c12b044e03ac8ef81072945089e00e812b02b612c416d84bd06120f3c113820b14c6160c44c83e90dda16b41668950844f477c00e815b05b6166c2c18227177e1cec43f880b0b66101455c44bd803a2eda017c3f10d0e4874017834289632754561801d04162582095c0ed13aa12c40838d950b0603b409589be896303b4a51448b8ed20aca167c02f059d11fe310835a886710cc51d447b9e263b4c27b8f048797102c1e541f1a5e2409c0f843e7929a082c53f43df8dd24c0a1e6c7d127e200821d0c7891d050d9e1d294da85f31bbc3798b8e840f054420587a7238d045610382f9020e082408a8c0b15250be617c8207029e082455d42f9840e08a61048ac2840f081c083801d0b5a1b544e14207820e007408a93f7028e275410389cc825727044e3837511c9045600e80ea820f00742d68e83022a007429a8107138617140794107803a14d4083830901ee04c4a8b89bf0256546a08ac01d0a6a272c08389cf139a280408a8173099a166c2d689d50a921b9c36e8d8908fd04560b989c2803b064408a80ed277a007210fc77b1b21007610f853d003a16140f382290b5e166c2728c5284530074101821f0a7a04540f385ad08f6314c25e8633133e1b7490794f110f60f7c3bd892b0e560d9c55a421f81da1e1c00e820314fe04542458aa507ce14f42c281e719ba087c183859b0de616cc418877b17ca354a10fc01d03ce08a466e820309162a94076853d03be11ec1e6836705f22b0c396920f0dba2ce4345887510f621fc37681e907421f3c45a87d904ea520c1d1821e891700740f380ed13fa24c423d8cdd040614f456186dd29e241ec1ef41158322122c2ce8115003a161429e84b109cb12f42d9882f10ee079c44944b1936a0072245c01d03ce233208ac19101da138c0768787022a03b400e87870a7a348c2c281e71a5e233466e847b0b660fac5d48306822b007410181e7158634bc66e8114803b03b400e802d8a3652a200ec0ed003a1e1c114819101da00743c384e509164ef42588a0f141228741f182d9164a431c0168a0a89cb064427280ed003a1e1c50944e5943e03b400e84e3141e28242ce84b10b0214f42d9882d107247943f28fc1060e282c1e182d927b1138e13c868901ee504425bc3ed27c50c5e13d8d8a803b1f34076801d07b623d400e80ed01960f6c0f7814717561f342d68317096e2be45728adb0dc213943b486e7033614cc2378ecc896f03b40658bab11f20f6c0f783170786051c61e857d0d662fec1f182e103222f4425b87dd0fc61fc443b880b134e2b9c298840b09c62552359cadd1506) (ReplayFast.packedGroup 6 0xf94a2e8ae688d32bb42cf87ab15c9113e2c58ae887cf01bc09943cf860606421b1c0eb023d0a6e14d8a990db62a8214dc6dd199d0a46148829a85d738440848ef6853733cc61a911f0e32472a148c6d9106e30d48db871f2241047e00e8b7f0dce0a4408f8027203e0a6a148c02305b6047c01387690ec61aec663901f07120d8a08fc01d023e0a440e88361004e1b9c5bf83cf07ce47348e0834f089e2c8c5b789a517ba2f545ef82eb07ca4832227c451235d0f9e1e7811f00460b6c1598388879f047c01182db07a20e22148c01d0522009c3738b7f239a39a40c8844f04ce11d2148c01d00460b6c08f80270dce2dfc1c487630d1a0a4470890d90fea430a14dc29b207d047e08f83cb852a0bba08fc11f004e3c741b1c01d052a1b9c5bf829b2001047e00e802305b6009c3738b7f07a20d9408f8e1f223e1154887434f803a14dc5dd411f803a2ebc5918b6f134a2f745c88cb1023d0c3e00e8b1b13322eec5d78bc9289a2ed2181cdcf0d220c0c5a0844922950c0e22a931a85df00743738dc28443007458d822116c90a46148801d18b10a6e00e8dc6852b00741bf949a852300744cc897305a625ea143c01d175e0dd45b7423d8242043c6df42038d7a32ca0aec40b0335045672f91810fee467a013c02701d7164c011934905b500be37286610f29009e00e80eb0ec600bc2998027022a0d945bf86e71afd04ae1798b2481d700bc01182db128e294a017c0eb020e477c01740eb803a262400e897b13320f8c4d989ad06ea0b64906402f803a33ec01740ad803a5222017ca9d15122bd44718ad8804700bc01193fd014e35d425c402f80464ff41ec80eb09d6078413c812b014e0f9c0138c6705c61c243b190e7024e46c2013c01d069d008e0138023047a080c01788f301d5008e013802f01d602b45a3815d047a2a8c1f28aa114ca008c54b42738dde2e0a11ec027152508a608a868901f64f8a101caa303db167455040ad82ba009c0f68203061e2a845328a9715322a540568cd084070c3c4c689851316259c4c189a705da479c35a41eda5e626045b48b5f16ce2c1c5ae82ef16990576013802f0b260f6c0f9814704522a4c5518a9715322a541f2840b0b0e220a0adc5890795047e175811e804f056c013815d01d600bc5a3820303da0bc448c41ed8dba2d1c2c98ae9047a1efc0a3887b10fa48040f987cf0f8e02941ed846914f10576075802f168e2bf42cf87ab15cd056e075802f004e2d1c2c98ac3158a1bbc36e8303157629a4292858906f221a2013c273004e07b40ad8ae502062bea0adc15d0f7e46a40ad4273805e009c0f686e70ec22efc1e7859306062b144a98ac1157629a4377823d0a4a162490182ef0ca221a40a3887d1eda48043e3829483db2b0c01381ed044f2b942588afa83db2b0c013802f03da29dc4b0822715f907b62c983db23be07cc0a381ed02bb057457482f7123107b60ad88670fe2544c2c38adc82bb26c41798918804f07b4013829b005e03ac36e815d050e29d41398ace850f0dd417b82870ca2356c20e42878dba29bc29287270f7d07b6013829b005e07b436e83cf0b262ef411e9203028e21ec43e920103e61f3c3e380a507b611a458e41ed804e00bc075815d15a61b741e78287162d009e0f6829b005e13ac07580270dce29dc175859315ce1b7c0f8829083db00bc5e6829b01d6057458f82ef0b261b9c5df81f103d90a6e0178229053625844af894b06ea1b7420e82ed0ca2185c9fc80b6853726744cd8ad312d108a601780eb02bb13ac013c1e107b6009c0ae889b003208a2017c02f07410a1e29287272405047e1e783f9274a1554143402f814e1b74075829b005e041c053853306ea047c104801d05d60f3c5a88ae3241a4aac1cc921e805f029c36e8533020e029c017820906ea0b7c189c01d15b10b7e1758655015a185c43c4209803a29ca017c01d0a660a6c08380a7005e31ac1ba82df0b1a08245f642df85e24e9216ac37504420c4a14dc01d0ed21d52139c52d04e614fc3e1886e805f03ac275802e841300742cf87ab15c503ae104829b27fa29ec14d93fd041203ac16a85810a620f2429e82df15460d8c548453d85364ff4104898f12fe14f41b5896705a6361a298c29b0412166a16ac29b0b264ff410485731542166c298858323e216141d182d481d70a6c9fe820901d616042cd8aa30b3b040c54c459ba7fa2a4a075c29b27fa08241f785730b0203ac298858323e2161616f85a514ca2a7c54a86510c66130485f863b2179160e54b885f14c914c62c993fd07b60b560f981471532149429887be81d716042b9829b27fa08242c18b5f23e2477c16a8b6701d62d722c1d3fd0b06217c58345838b1a4ff42c983db03e62efc5b08147264248245b3881b0c9e21ec39b458185364ff41048aa08ae70a6c2d293fd041226344c083c90a7a259c2b9898523e2522c4c589830ca218cc61982d3014a50343e2885b18421aba2b9c29b27fa08244c683c90a7a259c2c6893f10f2029443d92011036051c4d79209130d14f614d93fd041226342c983db23be07cc4c289af130e051c2c6873b0a6b1494298d2910ee50a6e00e829b15110f9e00e899907ce26b214dc29b014e12e625c85208537007410480a707420f640af82fb070a249c571801d0db208241d0815f07b20a6c9e1858926c2)))) (q (q (ReplayFast.packedGroup 6 0xc8ca329469033a07dc9f781cd0b2e36ac2bd8499056e0a8c3e190a52192111e222819085470a8c35684470a6d0ade15b8cbd0b01111e35684511dda1602151c1910896111c22890a283ef0c041b287c3211e42540a9909082c309ec3b884d1010a1f4404186470a360564097816103ee0c8ca34817727de3324a42417789a205da0fbc27b0ee2134404287d10106191c28d8159055a148c2ff93ef03ee05de00981cd0b2e142c6d54161846222920acc27b019e05643c3939b010602143b881610b9a17542ed83050c7a0a8c0bb87d127de004c307922b0f3a1e4c3af91cc82ef05640bb812a85471734042855f0cb905860b0939b010a033c2e482a30cbb4ddc9204523874a4932151d39b010a05640bb845f04f61584151812a891f071461f42a38852368c311927082c319743e64159819e04cc13d80cf025e03d407b83d729d2117c04287710f0e1f343ff849702b24e9c2478ed90ac23b5c46394bb038e05f47b78fd702c20a8a18bd18f22ee1fcc8a5416187e60c5c3a8816082b309ec067812f01ea1dc424b842f0baa056404287ff07ae117c99d848f0ac252ec7b78d06862f1f0c27d860d0d22148c66241618f8a426a0acc27b02c205643b8831702591f6600e87d787924e722c1c58f0b12160a3eac0830ee2125c94d47cd819e124476f8e748487020c12147c7819e198c248401d803a33ea0a5c01d02951f1600e8da88f8700745e347b9803a33da3d5c01d126d1e9e00e8d4c8f3b00744894795803a2e923c9c01d16fd1e1600e8c6a8f0300745944365803a0d923b9c01d268d1d9e00e93928eab00746584739803a274239ac01d16051cce00e89988e5b00745f74729803a2e42393c01d17191c6600e8bd48dcb00745f146d5803a280a35ac01d17391ace00e8bd68d5f00745754691803a2f02108c01d04211a3600e8aae8d170074579463b803a27ca319c01d1769183600e8bae8b9f00744f345c5803a2d922d9c01d140916be00e89ea8b5b00744de459d803a2c6a2cdc01d1661162e00e8a468b0b00745194583803a2962263c01d098d160600e8b4e8ae7007459f4555803a2f7229fc01d179514f600e8b528a6f00745ed4529803a2d1214bc297110112c613282591fb911a684390370496447a227c44f04c2099c607444f984a097c686441d92c6287c0ff8ac487d302640949476878b2b0c0fd8a1c81e71934330805501e50d4610a835105950e662fa930e85d71ccc39a802481630e8c05842d580d610ba11ec01d15ed08ce11e82ea844f0074544421f96420a2c1468e7a841721cc103c49b1d9505762c98c548257007405b8a47178200745b28bc9241e360c43d40b7803a04ac575812b016e057450b8a9b040e2d1c577821f15d9081e61d820682bb02dc0958a9b126a0574103caef0b1e0b94592415d926a297c1ba8b0914ad04ae05b812b003a0e8423a8af5078a1b74907887b11021f3c3f282d4825702dc095815d040e0dd4105821f03220a6c573893b07d1087e1ba82ed083a19443b381e90c2d082e05b812b02ba081c1ba8a11111e0a6c10f42078b4a0bb41e2820b044e16442dd851f15322a54550829b046618cc32888cf10f621f41038a90844f0bb454b8a99015e194c4308a94841716941768a310a4a28bc51a86330ca21b6ca1288cf10f621f451682078ef61df41f78c6283db3634357415d816e04ac176815d06ea24640f68ae90b161e0440e83991ad507b61768919143d057609580b705da0f141ab8aa2825702dc095815d03da081c57c858f0fce21ec40d858b15c9081e5a3875d27324c848f8851f0afa082c0c88add15ce1334103420b86ea1f9c44c88810dda1bcc3f28c150faa29f20f6ca1d0256286c1ba8b470eba4e64990851f0afa1f9c44c88810dda1bcc3f28c150faa28a20aec0b7025605741138afd12320b4c0858a8c82bb02dc095815d241e21d443d91e510364f9c227415d943e040c50a412b82562a845058a9f168e47c453d89dd152d04ae5508a0b15460f949bf888710ee0a6c3dc40b7841605740f6812b15de1b7450b920f15e212c41ba815105e602da105c20b02ba07b4234837515ce162c3c0881d073214a2298c0cf188911a650e820b83da0574234820b241e21ec40d858b0963483c44087e50e7a29bc9de8a84841707b40ae86dd111e082c50a421f90f614b410f446983da04ac234920f10f6206c22744698256287a0aec1ed025611a400e8aeb09622bb4578939923e2147c0ae8aca896329844f78a5c88d300742348af508d204ac57c89ef15f911a60f6812b08d212c400e920f10f6206c6b744b9810a0f9a258c469241e21ec40d858b15ca27bc574446988d211d600e8a1888d3287c4f78a1a83db2a840f6812b154629941e48a99240622043f293bd1abe29ea1e1c5910b9d07b600e8a9d025607b454f86e7154647c454a8a9905362a5c2058d2b22c907b654f875d154504ae23481ed07862bbc1e183e5142e163c09543c386ea0f0c1f286ef0b3e24649bf87ab110e222443b877b096211d452d44b18dba1ce4354872488d311a40f6c1ed153511a62348a710b3e1eac51183e528ba29da234c469096224c41ba83e50972295c52f920d05b2042c51544b985362b5c5778ae1241e054443d881b123606420aecad715de2b840a8815c89630f949bf888710ee223c23ac59f0f56) (ReplayFast.packedGroup 6 0x67c6e448258b9a247240fc6dd103d208e31a83790e49207e36f8bf484e709cc5be469da1aa1a7486b481d99ca407c3afc75f26d20924609481984564bc401e81329017236c046421f843e3a32403c25d04c243ba221c59108be35821e5c44307951ffe1f693848ff31ae433647e781fe4f441b147e390a237d23efc1ab033e3c8229fcdcd032e377229ec5c325ed10de87590f9086e38621f5c53d0ae60fac29f453d87ca0f8c29e47dd8a9e179c88c47c58ec61e4c4644797829a12f23afcbf9209d0bbe3b182ee83b33a0420b803f03b102c61549469016108961eb8c69044a211c154473f8f363b5c3ad472b9482290c51f863512d9115e7e38e6303323d9a12dc25b20de093480a425b84ce096c7ea443b88aa10ec7294455887e114c22884391c71114e22a845319e110fe21f87f908ae11048b54729957607ec50a44efa0da420c27b8f8889db13b42778fc48bbb41641278468886306442188c731176177238cc42b0a9506360c68c008967064425986fd943607ec56046f788e211b47448e7d04963a6a37ad0f1221611bc74f46d79d965302359cab903f6284a34fcbe117261bd45f346718f3a46e2181c1910c820c0a330c58917d111260ad8bf0886331cc3308449086238e2330ce29087a44ca32ec5630f2d18f605b8bbe8c77158c9b9460f94a24d222e5c59117ee4efa2c0c5450a3729240ad8a5c88c71a2c0fd89d30a8a2bb40ad81ff12bd0f1e28d937e872f149426688bc82b7056c5728a1b078e149457c92030db621ec3bd837f23121caa0adc68b0b02147c57284cd01fe079c1cb8527153e4df42318a75159e2be40ad8ada88c74fdc2318af88b034b143454527a7fa302c3d543978d16257c50d838126fa0e5c3c49011014a29d457c83cb15b621e42938616872f0f641cb456d85e60bb6174859c85af0b5c2ce82e10e690b5e16b82ed0ae515568718b9721b9151e02287ea8a6f1b5c17c8bc48a532dc464f446b8db61624235432b85f60cac9d644e9825213a228dc8230e7d142e36e86db161512e636d852089333b2c26a444b8b92510a222c591158d110e4fb8a6d0ca22b721e5cd3f15b50eee014808107760ea402a864d11450ca61dc832306510c76846873683e30c840f842878a4a1b5208fc11f1ec107de1bf81f684830dfc120423185f608c2120c16d06c218ec14a836d0e4e0bec7b082318046057c1ec945127a247d416d8b5926c215842af81851632147403581d282db06543b34161829224ca0acc5f90bfe1b1a017c02f005a04ac1eb816d005e05840ac827b026204cc07b80f5018e01bc6ab87ff03a60ca40be8175200e08c46438cdf04ae10c4438941f089219c2118c60d0a5225d439441f786da1c9a0bfd0ef20c60944852416d82b2020c13d851b005e04ac2b683d702c202143ff832902ea0cb4a1c87710a8e52dc0eb842f0c7e05f40b688d317fe0c7418b913f087244ca0b6c5550d66183439488cf0e3100be0b0827b0b4e05fc0428771092e134401785c90852368c37e8703095a188c0b6818282ff09ec0b0817f02b2074c740802d0b2e07dc2718131026603d40378d570c8e134409d87930dce0a1c96787630172311c37b86fd2596085c1188240850f46bc734840122c907de016816102fe05640e98e810ed207dc3c986e7015a0bbc8b283f7050e234c20584fa83ef1da40fb417f84f605fa0c1c76906ca0bba0bfc1830fa205fc25c4161805a05840958385020e1a3435780a7119e1482193d4b7260508de2b982370e4d0c762058520858b0c9c65e86a50d5a471215bcfdb04a637b213ec27d03210a8e6d086c084831b0495f86c682c305840c181c502fe0f9a0fbc1590cfa190451b819082c305842d38159026604c40fb80c7019603dc07a83e70c8e125c2688241039e4fbc5ac86e70f26165c1dc869f0172127496582a30d82518c15542a3854a06ea120c161026203d40fb83e709a2191c09980cb02b207546d582b70852336a0fbc16102b209ec0998131018e032c07b80f50042191c24b84d105461d0c15b93ef19920aac1d28b59063a32cc120879303ee1e7472f8253210d0ade26881cf0b2e110a155c4d127de33241d282aa8547058409880f702663b3c15382a5018e09ec07a802109a2125c0ac8cef0c822eb43c98dea82c3169c0ac827b010602143b8879f03a2125c26893ef16b233246d58517074a0c146578429183a058432082a328d21e745d681910f2622c4527844522ad0a8e13d8771092e020c3cf8b59010a134466485a703a2145c9f783a5060a36ac21481610c8232bc1d6831d055e04a416287c303ef1e743c990d882c3085c65992950d8100be13d8771010a1f44268808302b2105c0b081f727de2d6466483a5060a085c017879306ca32cc5e7819083ef09ec3b880850fa2056428d859702c2138c121841709a2020c3238013039a04ec6d581f70e8615ec24c86c30d824dac3c9823185460e8c11842a384060ebc118c35506ca43cc892910f08da234a0fbc4e304861984a34863f0819058613d87710c8205840e68b590f3a1b9c3c98365223d058613d80850fa21dc42688dab02c226ec0bbc3d1079505860ac827b010a1f443b884d11b56075c28d85970c82020c323840d064608c42bd81770b96126416482430c820584206812904f61dc426880850fa2020c323851b02b2)) (q (ReplayFast.packedGroup 6 0x7ec211832b13990f0e573858f078615ae0fd89cc87870f5c17d83850e660b6457383c907ca0f0c3e38ad506fe1f5c6c9908e87872b9c3a0852115ca19d456a873b0ad60f0a33ac8e70ce90b361f682cc8e771d8442246bf815e24fc1134625862608243d2822680eb189403a45358a6a480a358c37f0fad09363fb840f0c7e4074310824d20e5162e73184010fee456c8c28e6513761ac222ac59d0c66195422a8d71195911562ce863308aa52aa120c6db1585064614f8191048220021c9ca43053e292c64e85890a3e13ac266854b09c2205c40d91e510f60e4c52686bf1486162464e84cd09c2205c8f2881b10f60e4c526858b0eba22d43278a4887274dfc1c9873a8d7f162c3fc851f0a8a290c522829f0b0e133452588b50c9a193c52492f70d0a170c35f9480916b290c64e8db709c11fe62e0858a8aa315443df47598a8a02da396d48712bd02c61d780b0897727243ac443f8976193c9b243158b1a1322127c6db12c1071618a88b703a2072c0e2806b011600fc01c872d062a071445b843f02be07441278a1500d6022c01f87f9142612d414f913c8ff32854035808b007200fc4ab829f17fe452c30f85c11806235a396c40b09de0a7c39688ed1e891cb60f488ed1d4d13be45889588817255c0ff8ab885bf3d1c0f48ea8849f23b450a41c5916e3c9c0e881c502be10fc45b831526a64ba420588cd24d20b6c19394b70dce0e148fd924512020b7c9a992e905b609f412784ee881717041b082db05360e1413e87f90eba1c2420e872d117622d43778a0f1576102c56148bb92ae0a7c4ac48b583fe1bbc50e8b4314291fe6320827d062f2ffc18b4315916e10fc0af81c503a2072c04188bb062a4d4c45a87710ff218f479386e7119b23344689145123e4652468c4390fe6453a466d17b226e111c8b848c9925210d48a248bd8b4639ca3fcd29b119118265ff919f22ae111c8da43159176057c0e2831507121c043074315916e057c0e58085082e22ec0e281d1269217049a9860f116a4a2c37383890ec21dc418a840301e209eca408f1d13460afc3fc86089177057c0e281d1117a22ec24b87710b82183c3a488c981e247b2146c5590a5610e414642af87ae0aba45ec3850106021445b815f038a074445d8417195e125c3b8926b0b8203c413d860f2902190c924822f0a8122ee041815f038a0744935935329761dc407889f4916f057c0e892c8916b52ec7e9838891670bd456048b183fe2aea396cb2b226110fe0af80eb0396164c0f983a52402074405d9353087d0f4641284ac82bf057c1c281d10e5a0f4415987c511da14823f3c2e50b351cb6396815f070a07445ff86e70f2646d48148cb522f6453c3f991948e5b23b4276872c8fbf42c48378249202915064588a4f08a2111c22dd063214a0924805415f82be14cc01781070eaa082405382e508a71984290415f81fe072c0e88f610a661f9c1b1802323ea3b8c16d85610abe057c24b84528323116c0c8444d889a064203ec07d032112d625a81908a5b15040c844ed8a5a0642220c441032110e621c8190886b10d40c8445188a2064216fc4ed05bd14fe3ef853e8c1f1514307439787ca0e5a30cc279197d116630c84588d23081434842318b6208c2294cf750a5122be1ec89d6878f0f941e34377832a0dda195c385065522260ca8888915b04a47014305860a3daa454c1c31b810e6635b8398914b03fc07543ab81fe0d8a194c3ab06510bae0e3892e813f0bac04f45d185d6174222cc06308b208e2451c75d1159227e0cb81ad1f31218e2c992010076218a257c5f9095d22662e2872709f62d8c2c54735a3be1eaa350c2e505b21cd229cc53903211a7634e8f0b0212391a34ec1231b7513c60ff8d35142513b62768fbf09ee46da16fcfaf22ee13c48c1429983c6110a120c5870531057e07f83bd02be315418780a70626082412082de858b0b1465e869d197a1a8435390de802b00540db489388621284362488f8c3e222e103842e91130784443c1f90d22254a441c3f721b9202e033880a83bb07740db87aa90ef004400c808c90df01bc669486d8c5a18842184437886e064208bc271040e045a430c207298119de4038ff482b714dc0ad8676889311245de47fb92161fea42fc471122d216e103854a908f04f441cc271106f1904218483389be28c2418c083237d207e2ff928c902707341978792860f0c1c4ad47a78b4639da3cbc65f02920bac910428d9d1e0a3473f828b1d610a36144828d202d10f61c1837f06da27a221bc437283e385421e90e880ff01fc0c8443b8876064238ac6f51d3611b474e471186c61ef22d6c107014e2eac61e85210ece15f416c950c859b348416645858b5a47342c291d88b5b16b4387871b238516b68e787112371161638a91c0815302a45c489568297052c2d685cf02a21b520a5c14b0f2e1612399cedf10251a460fd89408c6f1ab48e444c189820642306c81f153d123e2a281d488ab1e9c31943d387920f4c2ce445398da2c62205c6db0a4a4f1a187c30f077a1cca187c57d0abe158407687330b2a13ec319845306c61f9c011815f014a1a4424b82410db60c3c58c8c6d0a3e183425a840b0c6e50d46cf430f88a61ccc3f380a50b2a0c3a118c3850461114e9608732887f020c247443b887e1154229843b1c6d20be3778b14905b) (q (ReplayFast.packedGroup 6 0x39643e184a108021f8c8a946ff807e33ac8a9930302a646e237cc5b1001e005c05d80f1011a04b235fc6a10ae60b442ce423b87da03dc2018689285a08eca4085d886a33d840178e8285af1a2c3b482f32941034e0838e831ec200bc49580b701a6365434940d39d063d84083892b016e0fbc06986ff0df200bc16b86850d7e0e1417d80f724ca50446ce8351074e39ba35fc47511d2029c35f88d285af1a2c52987690f0219b416b90e28f6b19b43c090e28d2720c4349801f01e22ada349cd570d2605f4309877102651a4e1c282fb0d260e8c26b47a7a21243ac21a90f883db18d40f688228f4b0f643d8414b8dce052c0b387931e7918de85690b90ffa384a1d5ce510ffa45d21afc071111d00ae015885486171aac31b416984f20fb46f48168860749044be928d026508761d5853282430c2c7ac411b843a110c32d84d306bd035608d8303024203541c7474394860a7c52041218242049c70c43fb8c8618fa181c0d50879049629c8124823703fc04880d58e76229406c80d50236049c75988ed0e850a667598db100c23ad2092c29f1c4d035609280ff0e76229406a938701be4ae402280431dba03641e793a30b8203641e782990d7a0c0a14cc0d910a61a2418140d581fe049476e873b01b2164414c80d5008a0b9c56388ef0d7a0f3a14cc0ff024a3b7439d80d9053201c4477865b249210ea14cc5911dba026496980210012229c14c84d30f4a1e8421783cf0b920fea3d2c65b1e4a10ea092c73b114a03fc09280390116036c0358884824b043c06c87a5024a3c24226844100c23bf4782840f1e151e960938db88d6323b414b46979d4a3ad40288eb28d07190c148447ba96e0a42011c02305b50e7e8ff889286571a5c56042f19c621fcc72042a1a28e45cc3fe8e4e83eb38fc3f98e4c81b31cec178811b01fe151445282db0e8603645078d491525036635888a503ea2d1c3a180ff17fe151416d812101b2147c150839f083a1a0c37794b724564c0c73042a18d620bc445281f5168e03fc1cf8a0f083a0f5c1958ac317ca34a206cc7a701fe1cec2a282db114a07440e381cd021e046c09386b10e861ed419787a5007a4db4868808b01b20a8406d93ad23e21c2423d47b581fe2ffc093811b0f6a24f401c94b726063ad23dacbff024e043ca5b93031e151e9e39d88a5039a043c08d81270dce1d0c07f87a505363c423d2c93d007200fc59e476d85e22efa39dc0ff077a0bc41d5c73b0755149e07f840b0a4e2ae23a1c8b1142914c62d1853125364dd2298c5a30dd64dc495142f5a62214c2173c2f105ea0b9c58e44338a6e07fc21946b185e203fc35883ab114a1cee18791f48d6322cc17b869783fe286a33ac6750382111c7034675a96a382a096c101025a14ca30bc4211fd6083c30b8de0841f10847f5820f1fce10e4003420f800e10847f5844708a23f941078fec8ca74b243d546178382001a2bfc7c1093a173400d456b833e1eaa298c87306b510862108fed0a6237843fa80068a6310847f6800702a624a47f28fe726264c447f7870f1fe110862988de108423f9c00387f3196a3f92298c00708421fdc7f342398f6a08e2210c4211bc215ac0034421994e14c43b6806b0842223c2db8ff2884314c4814806b0a8a1082298c0070a6237842b5c401081e3f92298c61f0a9e4c0c0e888131fdd149e50980eb0f5608144ab452187b6009c61e80cb0afa35ea277d48125ed138e72384711b650f0e5ff91a286e3399405989430fa50da65ff819086af164c011935505b50aa614089590a4207fc1548a1485bb01ac0c542a9914a0aa214bc28112b2148414b89cd114a0b062778a14852f0a044ac820515750a060798ae505822a6414b828114dd0b0655d837f01e62b9414b8a6f05d21484573865105822b5443c8617014a02bc9258a1485830b745428d9505810b760798abb15ce0dfc14b8a6f15ca0f8c3d28a2715aa302c50a42c195762ba40798ae5052e29bc174852107ca0b0450a8c0b0a4e2b541be86530d2e1f243f042c181e60da214bc0f30a424df450a8297150a4ef4574836915750a5e290937d142a2b9c2c780f315ca0b7455d83e306fe1f5c57380f315ca193432787cd15a903ce29082c115d203cc537937d142a0d5c55d40f385822ba455d829701e62b52160c521168e2a143ae8abb05b252841b0852115762d1c542868f05b20f8c50a8ae70b1e1d743eb864d27810a5e160829715d10b062908b47150a0b4c1f1868f142a0a141b891f115a90a5e1f28ae7052e21e2079c5210f4e2a141608a6f05a62b9c1f280f3142a302c6048c3715310d5e277836901e6138c16c8a8481e713bc57383c907ca1484079837115aa16440fd89cd26920d5c57042c18b22033c331902081e715ac1e18a850a422b9c2c783c907ca317c592837f15c22a64942854501e61f6c8118aab24fa1bc40e28d4705810f0e573858f07920f9429081fb139a2c941bf8a990fae20ec1eb864d15c248542a2880c86e32b9c2c78a6f0caa1ac21b4cae707ca2b941b48a6f052e20aa1b4c4ef15ca2b9c2c783e50a420dc4555836905e61f5c326864f0a622b521b8c1e709de2b94573858f07ca1d0429080f3153202dc2d0837105e61cec3eb864f15a90aa610289cc81e713bc1eb83c3150a09e43ff857f0c8e34b4191874310de0aa400f80cf01e6) (ReplayFast.packedGroup 6 0x1e4c84c85210fce1b9c3c99099255621ec3e7877b290623b4976414b86ca1eac36a85cf0b5e0e2c2c493d5029622fc3de416d8f261b9c0b6819520f60e2c3ee43698bca04ca192c5dd2001091e262824682c70da410e93fd0f56254c1be8957052e08740ae93fd0f5602440b1807f053e3854192824f1c5d0da610e93fd0f56081455c829707b24044052815d028e01ec29d84b506d1087629987bd04621cec053821d0eaa198415446e18df61d5a18dc3910ce908862ce857305a217141108617203e438478e901b06361b8427d481785e6257a409c5912049175e03581290942124436082c515b6175c409914108a24534988800b011a071438b830e902704a40358153217e124456d808d038a09ac18745d7a2aa175c8cd456d8ada1a2a406c80d102645fc3f9919a9027054c21a916c901b455489a89292281200626084b515b51ffe7cc87ab033e227c70c8f3900d64c9a278c4f10ffb257c3fcc9570c9e2582278c4f10a4e0cac3278ac28fc723b416047e1a28a3ae4239c473051e29b23d6c7ad2289153e2a78e4a8f9b1f346fd47818f0242821d5c3ab22911f7e73491650ffa4632089c0370825018e03181128fb71f6c89e8e25088244ba3edc7db089a1ff48b447db9c6a247c72247578eae45023e6d05f0ffa41aa2a7c54f22851406280932e8f9332342a547ad9c9a11348ca47819c161ff48574757a2da1ff472447299f72067c7244715a3161fcc8b146fb8df61fcc3fb8e2a8df744d42008e3a8df3116c3f987de8deb0a7c8a446279f7a067c72843a7874e0e8c31382cb0f823802338c6711c42444c3fb87f5220a103c89146338fea18ca348cdaf08e238ea33ac6910cea10040a98e1c8d2343ac70c88eb221119d670a87f521dd19c671090f70802444a319c0790862141c0cf85979f6e10047d2455f853e44fa2a7c7fd080245ba271c7fd1f590d2e5df86e71bd508462ab92a10695001600287ad042112fe25f87f30fee38ca25fce43080244ea0fac1f522e239343fe91448977054c4758e4c892b18f46f54403a336100472d43d582a623ac72443998dde4dfc8ee872286970d2c1cc8971135639521ccce3b00c245e21cac5a113762dcc974434b9cb646cc220917e868f10040e0914c868b512419794b70c7d0cce03880f10936355c0108157097d07d60fa91370fee38ba0fac40103e90c3e37a885f0e290bb617681ab032e3762176c82d1e3d0b5e25d87568367138c72d409f80a6164c0b387ab013e06ac0d941fba3721fd48cc41b39eaa1fd42008f5d10a23d1204fc1b3089a01840e08f4310a23d5a02cc05922a646642008e5880b301648a481c11c650166223844d1ca1014e029809f0b2201643d580e70d2207ea166c3a324a107ee073805900a607660fc895281cf027c2c880590f56014c00a85b700ae039c35981d90f561acc2b1914922761fdc4948e3322b649c497e8399025245842388eac81cf0054282850703f6039c65541fb802a027c2db80590ac207ec035915f011a00e409784a11a7a03dc3208cef092907ee00a809f0b6e04c425081310ac234f407b864119de33920bdd4490c7d015e7ba8f2702650056029809f0b2201643d586b302f6061c0c485c10abe158429680570a2607ec00a84170fc619f400784a11a1d07ee1e286b30dfa1d8432788e7198e464425082bd0cd900562af856102f6014c04f859100b21eac359852d00ae144c1e281890b82158c90c8015068e07ec3e486bd18fe235c01c8f6e83f70f3c8af8540802b061c0c485c103f647b40788c81002a04cc46b803d0d7a13142a04015825200520fdc4a10d7204c415e93dd059a195450381fb14d10b367af81ad222d015e04f85c10b22158c380834b048a230c6fe92c70f3222f402b86bb1902235c01c843a82f7027c2c880590f56014c2af85610a2a145c48786ed0e02230c65d84a10fc605ec1b083c50a5a0b340b08743193a2ffc3c042cd87aa3464394417b8f561acc296817b03b30a7c140417b9f460684876416187920ccc3944059813e164419a84eb032a15141c28497030a1fb40ec816103b61dc42e0809304f603c43b091ed249203fc2b1855f243252cc16682d700b205ea16bcef31de2111c77a42cd9f223e342288f8e857719d479a4161813e15140c285610abe0e1428a81db16d601ac9f4409f80a63d8416b82bb0fda1d8c04f842902c21b1425486c282c30b5c04f82bb0fda1d8c1668185070a014c655842b0852125c37d82bf02b205842cb42d785761fb43b18185092e027c029855f0ac2147438186fb0b2e052463e847702b20582166d413013d0aee0298e82813f014c2b28769013e1a2c320879d224643743b387c3059a0b5c176409f870a3a0a029c5930462179c2a7892b0ec6014c320867080a716542c9830f0c6608c42f3854f05f60e5449587cd025a1d8c869856700a60d1438186fb0692027c20186a0813f032c15d809e80a718cc2ca8593061e08c42a7836107b2157c2b085170312061c2f486f900a632023e6c76322a51f262af8561294a17ec3868512872b0f641ca8e8129711e068a78327229518ce2c9892b0b2608c43b386328dff1ff471046338bce153c6bb430f8b2a164c11887ab0a660814187412d89f60a7c319405392561d8c17d85a70bce153c88e8053257a144a029d19921a610a437f8053025a))))) (q (q (q (ReplayFast.packedGroup 6 0x56495842ef88be169c3cb42e38f2a353a167c58d09921a2a0fbc2cf020a1d8c299802f03ee15b4863909d0c821e740af858a859f0b3c08287630a6600bc68d81f702f20ba4863909d0712057c24b82e308ee0da2171c1f70ec6029c08383130ebe33942c68ca10fb211c474c42cf820a1d8c299802f05c61c2487382cf05d304142998d1b0d7d0b9e438800d0fd50b3e17181050a661d8c38490e7005e15b2159d0912126114484a4295852a07a474582551d8d0a567b282551e65093686287f3215508c6995821f807e0932107d37928c61b1a104c7f31ba5041607f810484070dcc1d041b9837228820b9c59108be168c23b81730bc906ee0ff866112c1066e473880112bd05fe19284b108d105de25a92d482d7431c22390ac8277521c076c32b12bd014e14f801d8816284a00ac01d002a014c9a44015803a151400a818501da076c5b580eb19a904b6173894b05d2257a076c01d0a8a4b240c281c503aa3a0400a860f079e0d24a52936b05760cfc0588a54802b00742a285a7030a4d4c964860f25d2015c38080ed098a00540e282bb079e529408fca55040207042238de5049237da058c3510f5900562d3801d0a8a06149a4860f0e0203b4381801526a64ba441886390b82076c5b5808502d6007c09d80b081db18ec90c88c281631b9c96480570c72135c26283a3075e230c05880e10406034c0b6829b219d034e37392d517fe05fc223907f04a24452058c3a3098a4b2402b812f0162128440c804f0d7a386a057c16d029d013e37386c10c7e013c05180af0ab2087c1fb8447177e2cb462040af94da0c3c1fb8379160d028e29588d714d9013e107804f0146428c2398e928147028c22384731d21028e37390a90e3e423a027d0cb214e111c85f401d803a0414017892b009e1d8c68980d3014600b2027c01d009e071408280831256061426b83af01a64b7c05f80ae81a71dc424b8294815f0074082892b005e00b43b1804f010a020c0948cd7225202bc04e83cd01c102be0c2801d038a0d6c02781050106135c1d880091256169c253850f2622005414a404f838a0414041802f1256169c1da82fb06021dc423280f125be17a405f84a7005a486426280d2805b1d942b687b4803b0414017892b0ec600741c286e7023e1e4c73490e50ada207412f8d13203640fa00ec01d12561d8c0048185020a00b41b3817705f6014c0278733076204c410382d0805b00744958763030a074c0a3851f0a0a00b417780ad04120fdc20485c509f6066c076402d803a14144958763020a06140e9800900a608c447480a7005a0b3c349402d88ea3a0446984bf037602bc23c802d0259007600e818503b60acc1c2811f005e1f14056834f0ada344c350401d830a00740ed43aba90e183214ac1c5052a0bba00ec385023e1da400e876286fb18fc256847e86cb070421c84471c450d8e87e8cb521d10d460e084471c5d0cfe3b689ae85a312fc1d54287853e453a141ce4322ea12fc3fa91852656093602281328477390c8ba84bf1dbe1fd48c285f9049908ae4ca829f132d088644387aa81a7034c14a8763044e42744ec8efa843b1e1408342098dce1e4c3ef41bba20a1bfc87b4017802e022a0b6c16d088e014485e416da14211448524027a7fa009a0a7d0a32192054c85d414b8d822b6a082c533020a1c447b0412b8296007409580231ec104ae00e87bc820b08741de402d87ee18da00ec0a7005a04ac08385ab020a007435084528257029c0a5816d0d0a06ec360936b029e16ac94e802d0256052c0f083d90e160ed44f882090ba6346c272838e8413029c016812b020e052c2d8823b0a92086435084b9219d06ee053802d02561a142d5814b0c9a01540b683d903761ec411d8649050631c498e41bb8ba6320c337845f100a1654251416d81a605b20a7c0a702960fbc0b6412b805a029c0a5812b029e06ec085822104121b9c3c983a106ea089c1699098829f00b4053812b07a6052c11582970d5e053c1d0422b8b661b543d588bf0a6904ae0a5812a8377057c3c9802d02961b9c09980c504561a14085833f037500b60a5802f04321524016818f0f2a1d9c1c78f9a843314bc1438b8a82db0a5c08384050d5d055e14f93ea805b034c065814b005a152481e82190a52179c46b83128297029c0a5815708ea0874083836305a20d440b64363803a24443aa4351a77a089a0b6c14b02ae11d41ec878902da0f242d483510f560a5c31293ff1a310d460a5815708ea0f643c4816d0b5224348fa851f0afa0d442cd86e50caa0b943eb4351aa1a11ac9ff86a085a3052c0ab847502da0b441f185ac85a30ad413bc3d90f1218920b6c36113da1d9a0abc1e706a2055c0b686db03ce034c393814b1d06125c7b0858f0b3a0d8c2b991ef10ea1f2c2ce827705a21d1422a80e5156d0d8e0ab86db0296079c74184971ec2034c2c785a90d0e04141f88d9d0dda1dc48f7887b0ef607dc43487250a3e18c4360813323fe0f3a0b6c1e701a6163c3aa81510f724e940b682e5041105b60f3835082af079c1408f6082a31b6c14b414ba0f60e240b6814b06ca055c23a858307422264154815127aa1a320abc79306ca1b9c1b1815707920df425e87bf10f61dec4768cf482af1484a4593f71bde477c0ab8d3704411486096805721e50df61be86b50b1223b4680437d8dce) (ReplayFast.packedGroup 6 0x2f404d81a501064a6c00a89bb00ae122c2ef83a0891f46cc8aa84472335122e10181c524921504801860525b21d24148416d82da432223cc1c509d20aa20d8c479177906960d8834f00ae069418b447fa1f6441c3f990ec88f30a7c56d41b1869e06c421c8971123e015c0d2913e88eb07a43a1402d902600b2222c4450059027e04f802c88e713c40164469891e00b21cac395005911563ac802c86af0d5c01644538a4e00b21b8c3710059110e277802c881714c4016411b823600b2202c8bd005903ae075802c87f3218c01640b3816600b21fac8a300590fae963802c87b7502401643d3a54600b21e6c44300590f0629e802c877b183c01643b9918a00b21dac5cb00590ece32e802c87634d4c01643af8c7600b21d0c8c300590e7e2c0802c82bb05740164387983e00b21b9cc0700590da660d802c86b31a3c01643558cb600b21a8c88500590d3e9df802c85d70bac016434992ee00b219fcb4700590cae94c802c864b21140164323a7b600b2189c89500590c3e477802c86174ff40164303a69200b2180d32100590ba6808802c85c747c401642e1a73200b2167d3ab00590b269be802c855347b40164285a40200b213cd26b005909de921802c847b1f4c01642378b4200b2114c5b50059089e2a2802c844b168c016421d8eba00b210cc5a50059080e2e0802c83ef16fc01641ef8b7600b20f3c5b9005906f62db802c8373164c01641b78b2200b20d8c02d277e06c42238051034a45aa0d8c057225e11440d29132834f111c87441a5805a170492492c6834715541858ce12345066e0e091b2830705a4035814282e700b422f8173027105a6016813f2486050c094929b27b504e601685910fa6124c10f93a681a300b43d5813901a204ca0afd2c90059050e0168591248204a44424139805a1eac2c8813902e60c0a09cc7ab027204fe0168591267622140948302827300b43d5859101ae168c920845f025212ac47d86ea81af1eac016859102e64902068c59124d600b43d581730a95021e329802c80ff01fc0438e4f02a63982043c8eb0802468203fd1591c621fd48a34047925226ac727402f843e10c2013cc4500590066016859307b607cc0168019010e0f6c13c802707da1ecc41f4027805a4df4013808707b64b740238279266217241ed91df26ae21b200cc02d26fa009c1c88019010e4b6c1ed92dd008e07841dc83b32a0e01fc1ac80d726621eac374802e810f00b49be80271746034200cc02d07b6164c0f9802d26fa009c5d1802d003220fa03fc27907820c8c6274019805a011c9be802707b60784008801909a204e403f802d0b4218ac316851c80ff4cc40048168808f00b49be80270e6a00b49be8027008e0e2c0af808700fe06c45c3818280ff00b49be8027008e0e2c3f4815f010e04fc03f81b7005a011c9be8027045248ea09fc02d26fa009c023838b0fd2057c04383db03c21d842d2889b00fe050c0c7813f17fa48f20c1c1a5034e06f40d48ddc82f34e3c016416b9572193c560415f805a164c0af802d26fa009c023838b0fd2021c1ed82790dce00248ef8c1d0cea4924164802d0b2607842a5829b040e07d20afd2f70059021e016937d004e0f6c2c9808703e5041e7d2915909ee44ca082cfa11f5a10d47db40efa58a00b2068c02d07b64e3a023c02d07b6164c02381f2819720040cd8956814f1ea40164047805a011c06887a8808f00b49be8027257600b49be8027072207841f683db008d01fe0dc81a2808f0d541dc8168805f0a6c617402d82be03bc10c802f032a01fc34580a71d06477c01683eb020e0c4c113820302d500b610c802f032a3a0c1ed81050a66032c0f78c3d0aca07840af802d0b32011c0b4415f82be03bc017819500fe1da424586e70f26152429791c082bf03bc017819500fe0e2c0c140ef805e065403f80ef0f86079c0af80ef005e065403f848b02f1057e03f80ef0f86057c345876503ed03be10c81050a664ef401781951d0603bc016402f8e720414299802f043301fc3b4815f00fe1a2c2b681f7a90e43720f3c07f0ed21d9c1c7909c82f301fc3b487c304320fd20b5c2e1059d057e03f864082a3023c9a6412b90622adc0788e86815b1b74846927480ff041c03f812b047901fe08285330e820f940538763079202b436286c70ce619340af876702a221d444091e50fca1d1c1fc859f00fe1aba0afc1050e821d8c29980ad02b21d8c0af8bff1106448a0acc6c702620e7c09940ad815a029c3578103055105460538151250502b63a081050ec600b429981591a3a347c86380ad01ce05e485c8429081e18fc0b585f521a6323436141798fe61fdc8568cb51c2502b63b180ac82b31d0408285330ec601fe68982d9044d018e0ce867b079d00b60fb8e830ec60414299802d1a36401c03182e903ee1dcc053909d209e0e1c13b8236805b018c0fb8773020a14cc3b2802d0ada3a0c84e8c0b070d018e0fb81050a66018c3d58cd91d05018e0ac87650d1607dc3b9821d014e0c04031909d05e6041a031c1050a660e1c03180f70cd22104450930f27c5018e08285330196079c13d82850ee61f0c1718e9909d605e48278237059e00043c5927b00c642e42158c0b00fe130c112808d1c250c060fb8e8282b307dc74181050a66032c09981050a661d8c065903d03ee1dcc189838f1676)) (q (ReplayFast.packedGroup 6 0x38ba07bc03b0f1e4acc16e40c1832a092c0ca815d050a2d546088c65053603047ac8f490802372a060c1ab032e376a034cb7117fe01a40448229109e030433686670c0209ec16482bb086209f407b812f0316497c01c810f060e1eaa087c431106207440e6848d081903de03480890452213c06086670c020aec218808f01ee0b3c08787aa859f030413e866d05920c1a13ec069011208a442780c10cda199c30082bb08623edc16780f504fa1eac0d0819722121e7c7ab427d85920224113827c859f001c218812f059e00e446c892c861b42bc21a90a0821f0744121840c818301a4186818b2492032c1b180c11dfa521c4af810f2141030614b829f01810d8e785913f052e0a7c4ab810f21790c36065806901121904218806501224fa418f8edd044e008c0e8800708460cbc1ae83ab061a3d5c89f933310650d768cf88c922e10c5e8b991a1086a451a167d4e121790a567a389291e8109f632680550576023c044800903a2108c5ff919f217a18f47be8afe80d3023c034866c8183521c56d40a78dbe0a7c8a240698c8201a406580a701d62dc400e813b0abe0b02053c0690196190404481bd001209f40f080a701820a943e48761052a21cc52742958856331c2ec838b0fd21ffa13ec06904950956038888a80d3107c0448229037a193400482c904f601543b08255025e04c4052803900f201ac16a804f2622008464687ab0eb60eb49f78147060e0a0435980690df9053e0a7813084ab03d4445414f883e01ac16a804f011a081c0b8408981121904044814f03720b3a0a7c255029e092a12ac08916e20f3c00b80d500d6023c2174089829e2dc435e821d06c6005c20f8089009e03ac16d835d04f9022600b806b011248c400883f90495053e5b882950d7a0d8c1d780bd0f560894077921905021acc29683c5029e0a7c18b825529e6418212ac7ab0a5a1acc14f825522950c5ea5b86db0c110a565b88317017a1eac0778294862f0aec18b43638d7a0c5a13ec1bf003a09f4160829f22a10c5e5b883ce852b1acc1408295060f12cc3594303a65243a2170cf4d086a3d0a15dc6bd0c810ace35e885c852b0a7c29c913c850f1af41014017802e0c5a12cc7db06ca026e3ed809b1c4e1fcc71b424fa0521e84098424b910e25220dfc6ef0839069e2198306832303ac23941218c360d5204dc7db0fee10048984069a90e23b40c84051803a0b0414f805080a7014c16040518dce1f8c14d914e809f2ffc113824f07b608dc04d8069009e1f8c8a5404f844e014411b809b1fa2089c028824f01aa071411b809b02423ba430f93e90072013a090c227046e0ec412781c50a26145487490050f36092a034c22700a20ebc12780d501660ec411b83db038a026c00a800f01164fa41ca9477007a01a4090848f113a11b400e412187b6089c1d780d5016608dc04d800f28ee071430f804e815f0c34090404f875e02cc101864124920d1431f8ccd009d01a610183b1046e144c05781a7050d014612781c5044e08dc033806b00d236ac00a856103ce01440df86b122ed014614a82b300a2096482e42b384b241b214ad0e900a243ea125c24b20b90a1e89991771e9e3abc26c81e906da28e2127c03f049e181c9bb424f846e089c04d8247196a093c80a9013069e330438d9018849f08dc113809b048e10240e2824f21f60d8c1a78cc10e364402127ccb5046e089c04d8247007e093c0458069049641ba127c721046e089c04d8247196a45dc1a78cc10e3a45ea123c03f1dd106fe0df864083971ab435591b281470ab405141bf8a32187411b821d0e0d005e00b8451037d005e00b8439088e44ca00bc1cb227d003e007801683af43ac8848051220d072e48f916a837f0c5c4b88051225d05de715825320c9047e0bb861f0c7e05dc1138237023e0714035944901364fa208fc177002a089c2fc89bb0bf6047c15d417782ee089c11b83b10406144c0d3c61d0c8208741fd4177844e06141d88daa82a306dc0f2921281631eb40588e570802453a06ac22704060c0c0db8151060603540d38227079e072c0df83bd0f6e089c18181d7036e05dc22941d7846e089c1e7809b060606dc1ed8957058206943f1828681ab0c0c0db8227040605440eb85fd049e091c0e28303036e0354a0a8bb881ab075c1138203048e07145b58303036e08dc04d83db0f6e2ee421194b7054a08748fd909b01aa250420e89510de20a520ebc247038a089c0eb8303036e326c101815105662334057871f062d093e1138303036e080c0a88303048e071411381d7036e326c12742b38a220a42127c6e705360a4412288cc848f0c0c0db8b71044e080c18181b7079e054635e8150834f01244f141a5849e0b02069c22701a60b8432040d386420e140e2830b044e034c4dd843a81a7089c11b94c70fc60d3c02b83ce817b089404d40af88fe02bc21c81a6815f43ac48f90f8813706941d8809b048e02f4097834f00ae071404182b301e202bc3b8849701a511e6314847a85670d74159424790e64c8c12342b388f610ba05ec09b025e0ec40d280852052187c07880150fa2190428b82e107f5026e10184792492020c0d284792536005404d87d5137607141a7805701a62f94159409b834a020c23c929b002a26ec0e2834f00ae080c05e809b05c21aec2a090030c0a1a0a04dc34f08f2) (q (ReplayFast.packedGroup 6 0x2cc82f844d1bf502ce22381c11bed02c609880bd02e2150a04ac0e5016202cc83a8131010e190489e80bd166e001c01b82130c5a01dc43980ff024a34943b78f55011a53cc7da8039056a04dc04a8696824b075c0928fb50a22465a092c0bd03420342059c0b101ca03fc0598153026202f404f907f01362cdc8168037192a2cdc81682130c5a01ac692876f1eba0234a798fbf00720ad409b80951d7902ce05880e520c204c403b90a3017a02cc8a58b3724dd02ce05e854324b200e499140b1802e027e0438640813705b40a990a2810f026c1e781a7017a021a04dc0ef075e080c35e80b301621eac296818d0136093c13c82810d66049414f81ab033e027c7a28ca91f4502c605e8259049e0c9c08f829b0161069e13c8203079e005c0358195036e003c36084a1041906361d782030d760fac059806b0c3e1e4462880ef07d2028a0a2cfab0fe63ef2070c8e70de901e603c8ce30fea115a060c8cb06350276236815321a900be017818b026201ac11484ab025e027401c80210ad2003c06080e1031a1eac11381cd038e10bc0a294bb199217241d283be831b062c098806b025e00e40ca808c818300bc0c5813100d64c449b181be805f00bc060864100ae003c0d340c1805e06f400480c104e20f2c02a413d831a1eaa060c0c1005e03c407a81bd001e00242ba8c0d06be095410582c50b922b6c09e801110b610640df80e10266175c0e890030dee24b20dfc229037a1d8465281f2827b06f4004857501ea2182060c0f5045206f400480c10ae215d409e86d709490306740802f037a003c00480c107fa09c432081a787962032060ce8101e203d409980410042078c41c402f81e203d40de800f0012191c0348021011200bc7408846805f003c07a808900d200bc07880210c8e06f400480c1034e05d442d8836834f0aac2a540c1801e02240348227082e190400782c508622b6c4398449053e2ffc714906304a64292044c2c902520ab40ba8641058a2b6c8af8227039a146c5ff8449053e0b7a034c01112d500be07a864701e206f40048021028209c498586410a5210c2007c00f00ce0aec01792a10112023c840930b086100be033800f011200bc0e38b71106e023c840402f80ce003c04480690182023c15d9081005d03060348067001e02240609031100620da060c067011206f41258b550cd901a6033864100ce00e401d828519361eac12582810d660c1c14f8bff227d019e00786bd0d72007c0348b710862019c0608923246205fe142824a81832dc421887ab03161e6409480c1002200f41fc838305021acc14f82d30cee2164527845b1252098480240c196e24c2421840bb8112007c2a540698112003c401801f8c9a015410e86bd001e02240de800901aa070c0e38b71086242047fc82450a1a101c03f8b5504e204c40df82da801f022403486bd0d722dc400f87ab01aa028405d81d10182003a0a7c01d0582069425a829f01b24282087c023037d042e0d391632396054c8d6400f839a0744011800f28ee042c439936d0819042e0b080c7063e0cbc14d40c7a1a20692060c6e7177252dc41e82d529ed02ee0348089003e1eac06a80a100462dc410e86bd086203040e980bb0f6e1b9c03f8385034d030643981cf19bd02ee06a86bd05b6008c3268055043a06f428f800903a602ec06083850e12069c03f40c186c2035416d8023043a0a6c0df841d0b3e47aa05dc1d301820e145df80ba81831c2417c807e817710c406080bb04a903061198952817710c40118629037e01fa050c089003e1eac03480d50c9a015410e86bd045206f400480a110e6042c418842f0a1a52dc31482c904f602ec099813107ce031c15382a50666533c24a40bb859207440e6808506b60fcc05d94690c7a05fa05dc3d70ff50286044801f0f5601a406a8b710d72087435e8009086207440e68085017605840508bbf065e1534493832d0e120bfc08740a1810607340e880d50c9a015410e8229037a03043848825029e1c1417585db16021dc415e80a10ba1053e286862b059223fc49380b68183020c0e681d101aa1ae435e8229037a0304087845528d20b2414281f3081a143409485e9074e090a087c08501060cbc367854d042e341c493862f075a215c6ce949c8183020c06a8b0128fe0b243b882bd016e02842de81fc8177020c0e681d10c9a015410e85fd0f6e1b9c5dc94b70dc623c47be83d7190a0d6c68d83f2803f2dc403486b90d7a022411481bd0182043c0a7801f158602ec5d886db02c217f43db8c76817703040348089037a08a435e86b916e2043c00f8ac3029e147c32680ba82c30d740a3c14702a61fcc8c04147a26e24a48ab40bb8b1a0a0436d940f053e21ec43e881b1012139c27081470ab60a5423e401f829e10c40ca851f28320b3c079801f0d660f142c3829f02c2132c2a8401f803e02ec1fc42d3a1424294494909e859f1e6425280f30ae2147437687b7070211ac56e83c5151a0a7c16485d914ee0a6c16990a8829f193402a8009040e10a40a74295859e065c14a82dd85c23d5a14ac46f05290b3e082846f1f3e09f64948fa4821f1ebc04440c181120654060854a81ef37546e881531bad0306034819504961af45b88089001206f435c864d00aa030407b84311d9610ac23285d90dce0a6c0878633033e3eea087ce5f0976) (ReplayFast.packedGroup 6 0x17c2ba81cb013a02c4171839f08c62b02058c5371f9e2ab41728b12813b011c86d8e6104be40e202fc1d1026204cc0e494bb1b0900d62048035088a0274113803500be054c3f984090012065405884311ac642c40e88083039a071c04290fd031a3ebc1fb81370cd60974128837902c240548378b5f296e18147bf40b1813a089c01a805f08021fcc20480e901e604cc0b986ab15b604d40e78dc5016210240598043294a2454a32863f024a07d41c2861b09be0fd434f40b1826a073c3f98035044e017c04e80f3080210240588a6d02960c9c91a41358fe600d4113805f013a03cc20481730802385c1fb8ab88207492425f40f383a2071c0798c971f163e5c12e82511eee22e47c240f383a2073411380f30bee51242fd8103026a07443208085038e0734041822702aa0f441ac863d2202406412e90b482ab065407f835b06ce49640bc82b507da02dc31e80051c0234dc783413596ae2e145c983750dbe4402081c335085a320c08140f383a219040e382270c7e12b41be861b0c420fd4079810382060ce419b90708207543c82940f3970a2e6c5c98b9502062e62074c195021242cc0e881cd038e43fc7a88fb107ee04dc335836d230e2e142fb837c813b089c01a805f02a61fcc236829f22fe03cc320405f82a6102412788731062111494d842f0d820b142ea85c915b6369c04e846d053e42145a591c4806b054c20084090012089c07f864d00aa068c23381b703ae04cc0988035049e21cc038929b085e09c47078dff0bca3974305862905720504352807f01ee131c19d805f0472203a01ac1d70266068c23384010fe610240ca80e903ea07746e280350be2137c3f7922d026a07246e9813702aa0c24188856f1bcd04d66e281310266119c0ca81d31c2e01b433581350bc907760eb840901d207d40d184010fe6073c70b8409086217d419582b30e260492074c1d7081210c40d18133019e03a419541d7834610240c1c227030506be814929b0d89068e00781530802102411381a31cc6093c25f41a3801e089c0d181af05aa1a0404741af82a61fcc8c241a3801e089c12788c70781052e0988003021211b40d18431094211140a541a38fe6089c04a824f0505066e0dc81f682cf059c3f984011c2d059e70a87f721d102560de8009026208c404a861f093e1e841138255088a1eac0f08167180102561188131249204240018173012a1fcc3fb8e2d0c8a18440cd8de5042617bc1ef81f5177e097412482d91c2a37dc1a68c990d9204920cdd46502650256118817302660254711825f28ca401204ac23102e604cc92481090bda10042368e3d0c821b9c0fa8095054602c46f38c7b006e212442592470ef2104c36f8222812b18846fc9465012905ce0b987f3080238220b9ce070fee427a001c699000605cc320817782121a9c35582c51c1e1fdc99b90b082e7000c91182c5026212842188edf24460b1400181311dae0802001c13f02e6000c911880d058a01ac94d81a3037a0024646417382ee04fe7938173027d06660b9854a82ef488c16281770d561a9c68690a50346342c3f981bd033642c20bbc6e7244600240cc86a9053605da0cdc06b191a4a6a0ccc2c501ca340c035929b034606f46464177a1b21aac8cf410982ee04240eb86e082ef04240bb8e3b1c9224a472d417782ee1fd43fb917e82ef466c4d5916c822312bc0ee4109821205dc1ea8402821305dc0888109033239242238e55037a399a0ccc177022204242268401232206f48d54111985210046b9410982ee09e4204844500060d7c0848e491b7a04440cc4109800609e41af817708023c3420484450212066609888ba82ef000c0d781f3033205dc0138445008a06ac995819a8357111422f81b71d96072a0cccd8f1a9617e42f1417783e606bc0cc914122aa0d1c24f81ab10e605dc85341ab844e06ac3d5419991be07cc0d784290416420474081bf10a23d8c0cc8fc2841721440cdc19b233507ce0d78e2b1cb6075e2fc84150bf24d2c01341af835e38ac0eb8e5508a239220ebc1d70a0e07cc74082ed037d07ce0eb84fd1852000c1e641d79852000c0e588de835f1fd40d7820b03e6237c00181d683e707cc3fa85070e51082e3fa8061232107ce03081f31dbe099c81741f38fea000c0df8d7303e607f627e83cc83e7000c0df81d79ae6072e01383cd008a4ddc2e685c9164e13520dfc7ab044e237a0d7c7f5228106ae7d3819f1c5506a608e8956834f01ac0b4418d831a24a40a98f40831b3d3c3f98f4682e324a489c4047808e39043fa917282db0a84092c2f108021fdc89c40e5861a42f2059cedf0bf610c2058ce091c760a2c6f3409fa30a1fd47214087844a021c1a780568137026c04f8e430872394204fc1c1088245d204dd1991cb21fdc8be40958492379a043c0870c8202541e780bd0a5a034204ac017079e0254043809b21763c248c781290942080c1da9193001e1a8c058409b879e0254043809b013e04a410183b50165027e78b81531dfd025604f80948167003c0e580b0813f351c04f801700d602f48af4095812a08d404f85408163235c56d409581ca025405880b3017a0344092844708724174077816d035e3cba0b6c03b0e96038c82881a91f05049605980bd01a2417c48f906b01de0494798803b0e96038c82a81a91f0d04960d780d08167)))) (q (q (ReplayFast.packedGroup 6 0x1360a28fb28093054c3f98fae806709f4082402d80123b2a013c11d004e016c11b8189030e00b401981b900120dcc02682848067016c0368227049500b674088a90066012426180c30059016e2a58073023a009c02d806d1972072416d80751dbe043c023835304dd01ce08e807306aa04da026c04509064ddc02685cd0c9500b69d3802c826f01b416d854b023a01cc02d8cb9082a20940878046825b0894252407398723fe446f822d0646101c0db8c2c80b7009c10c83ef00b6141c12280750eb5016e01382190e6201b408e805b044e13fc0398c8102a2105a039c045009205fa02dc02707de0864398806d023a32e476f854b0392070c02d88f71242180c37386e305c639c436683a907ae12140968ced02121084396894b051e3a5202dc219065e2ffc08a89af0d3a1cfc1374047808e468473087f72305009e02d811d004e01cc11392fa824b12045b8407380b604740c98027882e4e9c013405b80da047465c8edf090e01147ba88f709064ddc2e4800900b6063c0e48c9104dd016e9bb8edf044e140c1db83a900b601341988073071a209a036c11d197204cc02293770b9a101c7ba8131001201b402683cc823b049408e40898112293a092c1c702964c2401e8125007206d4405850709fe04d404a87ab264606b409b808919de010a0a5c1c7261200e413b4137949e276c496408981121be40a98929200904d60c682dc824b499c08ec4310a0e1e0c218850710e6337a07bc0f70b2e23ac3fa8fa0820708246e840f3925204746d7409f8206027c07987f71cc5040e8d1917513563942079c929013d010e02187a6819f44ec494915a819b05cc3c04095812a039204ec131025e01ac4b7409585a61fcc0a990b08113098437c405f80d606ba021c0cd0fe6054c87e4035865a0cbc1eb9008803f48fc310817a800b089c01a805f000a007c118824f008602240e681c7085a1ddc04e809506fe423c7ca90e920a20b6419d84f708b1025604a861b01e5027611890f5013a02fe1fb90aa813b025430e906704a242aa04ac63f260617eca24809c8113017c0218227003e093c118800502e6059c1fb80890eee0492044c10301e5010e320801f800a017c00f808300863b7c94685c926621032021c01f0106089c0218089011f069c94d80cf035d022602f8043000a00d411382d3017e022410e911a81131c2429b817122b1010e00f81c700be00d41138043011e04a4248808905a620343558adb08e23aa44948ea28113089c01a805f003e071c021808f02521244041887305aa4a6c2e4808920061032047c227006a017c002801f0106060c047929b005e110a047cbe50199010e021812f1286025c04781a7100e0b4a047c00f011e0ecc16a83d2808704a4021800f17fe456a021c1a7047a0b4c066857108c21dc4a5d946917fe04d200fc05f006a089c04a805f000a04c40aa85c91926337a002c04300be001401a8227026e05540a581cd038e0bd416980cd003e15842b18fd3080a1dc200fc22702aa052c0e382f5039a0894042808302aa00240fb8159003e1b040ad812902ee0c1492f8a250cf21dc20bbc2150f823de41ad415b83ee04bc014849d1dae15ec26e835a82b31f1c8018159047a15c42308fd30ee10566094825d012d052e0ac8229037a052a0aac21f26ed052e0988133001203a421880c90c260ccc0e941378086001402f82270b9a172409b8133026205640de821d104a052c0748149158d052e02b85ff0c264edc36041378b92010c002805f006a089c0e681c705aa04fc16980bf019a04dc4948717227644e40a1c21d104904de09b8605100e402a09bc5cd22ae04d430086c10d8e1f041b38927177d04d612e900a819b43bc49490e8817f0c0c1fb892921dd010e02f8005006a089c1188043039a071c1be85f7289217ec04e845502f20d641e88366813b2efc80690f304ba42a2021c227049e08c402f803502e6059c021837d01660272021c231006a089c127817300be059c0998131013206040be802100860276134825d1bc90016320805f000a3b7c02b821f111a4e9c09f8133026205dc05280cd017e184c04e81d3271633a46ab4005866a017c01a8227032a03fc09a81cd038e0bd4169800502520a145ff90ef05be0fdc52481430e5500165ff90ef1f4a3c041fb89df000904d61138095886221cc12b405f844e07440998131014a017c02b8095026a19041c2843100e21284112802f085e066c0478003013904d604a805f00ae074409882270c8210c403884a1044a00bc217808f0c5205dc03f875302b503ce37683f50a6d02560e8805f00ae089c074824f012a0e1425f821d064e1c240fa812501e62ab436d86f30dde2e7a079c82f15dd03a6098843102b21284067c00f0d81025602f805703a2089c12780cf012a12fa067c00f097d017e0e881330192033c02f8edf279e111202fc1d10266033c0db81310012017c32691ff00aa03a4320843108960952074c05f0c9a01540e8813323fe089c058824f0d6e0d52058c2e303a204cc06781cf27ee06dc0988009044e10c4439807104e2303403f80b1070a02dc1a5405f83a204cc06481cf27ee02940988227088a4cac0bb805f016e02743608ed70695027611380b708920e7c54f8d491785017e0e8813301924ddc2e4932b019e073c9fb81310012089c1c28c831926) (ReplayFast.packedGroup 6 0x89c3218291008e19f41c44047844e021c0548035124221441138f751e4e021c02381a5003a12d40558298808f36d476080611d8900d61138047079e00d400b4047844e035422283db010e047c0284035883e013a012c825070e320a005c00b044e009401182db006a107c023805b0766017c03388710f42036c08082c1083a167c1cb895280cf089c01a805b10e6002c672405f844a3ca434286291a65016e01a8195008e06fc20f8227004a0b6c00482250016008c28f821d037a02ec087810900b601fc3148705085e1b4406d801d05821074a1e84cd0b0e1cbc2cf83970af613e41c9845d1042077c2ae405b843a0b6c112851f0c6221c43d0924901b6031c255801d058210741cc872308ba13342c3872f0b3e0e7410d4047806a089c01282db0012002c171832b021e006c22f81b7044a011c222807f0cb2197c331802b0945011e4398225001b3b7c5ec800c806b089c01282db001600d40db82e30656029c1aa84310d7240840878045008e20949bb4035844e009416d800b004600d442880cd01b2016c10e810f02da4b9c0d281f480b7002c01a885105a100d60058025086210545b889211d023dd4084803500b624a43fa80f30d22255a02dc10900b606cc0d48db280b7048c3fb895708e23aba01ac00b08623b7c11380250046001c01a8e47233e4ccc75a92ad051e26bc1588a06806b002c113805b135639343878035013d016e005822722e21c3c11d80358286011a00dd2490185002e11380250046002401a81bd0016006c16a806b2676016c92080391099006e0058035037a009400d881f06a240841aa80650d124b4a00dc025006a002c02f801b043a089c0e380a705b6043c039401b837a0874004822726222094946835108be2b1c1aa80650776006a02fc00b006a08740e881cd044e0094011806726222094946922b014e017a033c00b006a0874113802503a20b6c087911100ce4c4c65a806e80cf089c16d821d021e008c00481bd1afa016c053831680b701ac94d933b0356490419186631159002e01a821d004a002c02d806680df22ac8d040679e4e074411382db021e44448a390c501b20fdc115405b80163c9c01a821d044e00940e881cd00464c44412922b00b6017e09a804302c20b0438e84df227d002e7938035043a089c012802300164c44412922b00ce016e113821d07a1002e1138035004a02ec10e81d105b6071c011805b00be1b640878f270a3e01bc005407380e624a43f9810680e744e40a9918280df01bc89c90b7220611b409383f7132901be49487f3049a1c8c6a890f51f52355405f812710ca219c27a84f3132e255c3f8877480bf089c01181d1038e016c793805f0e2a043c16d405f9e4e089c011814e80b73c9c16a82f5205252dc02f810a806b0744113803526220b5481485e0806b00d4012805b044e0cac79382db0046043c160801d053e459a02dc035004a0cac02d4067828e017e0d284b50039016e1138023104a48ac946814f015d00d601a93111e5100d634283c0804b089c02d806700be031402b81d1000a01cc0128105006a0f448898c8b015d00d602181610e3a468a012c073044e016c033805f018a015c0428083039a071c0e88005060215842b394bb00de009419380810085009610c890b004a00d41d283ad05ad009636386c516da03242a686010cfe009418b86d3065902061938605245609fc18b406f865e0d143638bb900de148c0f5407380ce031402b805b03a202140418005044e1b9c1078081000e01cc1ac863d21860974887407387a246c4373808f2225019e062805700b6074404181cd038e0014113821d016e04a403386e70102093c44b83d10256025c0398273011e443c7cc8cc316ed023e389825d2185020604780808257225c1e880972222097486240818dce0254021816107ee2efa033c05b016e0314033821d00ae07440428083039a00141138105065e0204095808f012a010c360816101921c7418b8aff104a188c26d412b865e00d480482fd00dd03260648042820b071c0e88005044e52dc19382d524b60254021831707ee14dc460824306b502de0628067045206f410e805700b607440428083039a071c0048005044e02dc08294b7064e0b5492d809500861b0418b83f702b614da082c32f12160abc1178f23104a023c021831701931c4c0b040b7850a015c00282270dce02dc31e91451eb211d475c40c580b6020c1138168816352ec3b8405b8266016c0648787036e04c40048227018a12843d082250256117c360833303c612242bd814103a60dc405840c5800a031476f823101d3041400340c580b610c4053c32b24920d5202dc22700ae03a4127805b064e07d202dc05b0db2015c11380e9049e0334099800505a21af431e810905920314a0380070516142c5998a6d014e2c3a02dc22700ae03a412782d1044e015c074824f000a087492486bd0a9e042432285eb044e093c0668131000a0f440b68713086e07241c2805b0a6e4e8c16c85c70f9905168ba918502a644ea09bc3dd1bcd00360db81cb090a4e9c0928011001a1b5a08ec7f704b504161498e0b04ce42f2081ce330fea456a061c45f044a350c1aa40afa2ca46343f991ae80eb068433a40499f7a054c7e34033820a01240198f9e80e702bc986405b80b63e842718dd480b7040c3fb84011f3d)) (q (ReplayFast.packedGroup 6 0xd600982d10c8200142808d810072189c3d5402d802600040168035000a0b442808641080235642b580398c3e06dc222845f0d6e0bbc6a140358fee004c00485f910a200d46b38037800a0d541e6864100be0afa01ac00510a206dc018c50103ed00b62008013000a040c016802f8f563a0403c402d802600142a58d99013e00240fe401381360164009802d005e468c0e08e62805f01842288e50805b026c02c801303f63962009c013046e079c0db885080270c3c17340019f7a0cac10180011bba1fd42008fc710a23eaa000c0050f5600bc03593111e4e3eac024802d10e21e447c98f81006203fc000801b1cf100062f98037044a11bc14484c7102248a43c68113000202d40a6809300263c82018c005012100be7d9804d125220547e3402d9f261a6435586a51f9621ac7e6401f84ee0f3423b81e30bc9005e1b0803d00760014036843d1196007c1668e70802b002c0284011800a152a007c015002e103c0078009002a005c008845f044a06dc0f7802d0a963b7c5ec8eca805b01ac01f4017802a06dc920801700d6006e01c808d001a022a00bc017088a193402a801508be06dc1e78005005a152a00bc44518b600561aa800f002e11144638014802f0d44007802f0656005c8ff813306aa1ae4924801b0022117c66f8ced12be00c40ce8371053a1d3c18c4031a6863f3c3a686ad056d005e1958355249206dc810804526ee0d44007802f002202cc9a18017023a24a40188fce805f06dc32b881f2041006e11281b7003600140f7401b836e078402a864d2042117c0f181e5088a01140108035049500561a881b72482195c2184011805e01dc00881e3005217941dd4011836e08940f7802f00ee004401f862d0096006c262845f036e013c7658014802306dc11281f7005e01dc023862d088a131420d8343002205243b04011836e08940178077008e49040f78005088a193402a801111220f341c882c709a617941254011888a197c2e6802f0c5a011c02584c500ee106c1a189bb0682006c1f6805300222fcc3b08ce680a70014222864d00aa06dc920802f0c5a012c00d807708be1794918804f09320f32027c44f02321084136882880971c3499c85f50889011e0178047081e011c017862d09521112023c01b005e01dc0db8023007e490401c808b036e00bc03b803f248200e4023403f848e00fc023c00d0119006e017804b0035008e01194dd0c2e098c1328e0e8047008c6f1861704da3ff2017c3511dae0d52011c0231c3a0984702402384be518200dc445128609da007c00502bd00360438005800a002c3208026800b002c3208bff001e0014006400f801e089c723801b10e641dc12990bc8037003c2188edf01d1003e0e3802e801b03ac0058641001603b4006800b01da521c007800b0ec10056439835105860d52007c32b0196468a006c015290e000c005800d0862003c34a812d06aa049406581090d3601f43fe400f801e06940238921111a03f41a8400f81b2130485e400d844a0054007800900060654439801b001a06fa00dc00f290e000c00d807d0982391a00dc2c10006069400d8023070a1eea011c2db12a62584467895080371b9c8ab8e5f080201fa00ac00f05b613b400181db03aa006c00a8873298e0c8403140158006155c644815f0ff20842007c003044e11a400a81db07120c8406987e300de26eca63400380a6107c0278003005e057c00e806b10e2008c16d800f001604ec27681912365014e039801d005e057c00780031e4e20340058190805f000c1138073005e3c9c01f933b00cd00be00180eb0016002400e81bd044e00bc019813b00a6032c1a89241088a01941dd803925a622b4332811a80a70b6c6b6913f22d6014c27b8351088a0d542bf91a0805f01ac113887300060744005808b26da00e413b80cb047d000e00e800b017a020c113816900064a6c0174003803a02f4113808302d2028400581d10c8204fc11481cd000a039402183f704d644fc0d8800306161d0c9998129094e497c23280b0803b0204195801c810302f4002800b0c820f0a00ecf2700160d5c07682c101c2007203fc29b233d01ce005864080df14642ab8643250d017e267854a8033176400c405b82c60882028c54b010d00d607a83d280631d346f6402589220144003401b80fa2ffc729401784b604da005c0170016006c1018031038a096421d86bd069233b40ba80248063002c00b803500b60714018405b84061e8492482a8806300d400583cf02be237a012c087051a00c200bc00b010e009400d8035002e0b6c276805b079e11e416a405b84ee40a430f80590c7e003c2fd80a2802f005c012c05b00be002c01a8025102a0442012c43b007e106430180250521017e02d800b00be021c01f8067927a0d4202fc00b00b610ec090933880b7002c0af803511bd005e0058203002e49241f540518fc2469a023c115008e26ac4948e4c808f38fc3fa91708037002c023801b002e057c7ba401b803600e49958051036e0a1c66581ee80a3006c01c8035010e008c06d83e90815006e01a804700a210ec00d820280a309642a3843a808f00d4043802302be021c06d842f10e21724a3e83cf07d200e42054035846e089c1a7803506e600d4490822710a2011c10e8087082e0cfc07e858506d21d441894047806a10544908851002a) (q (ReplayFast.packedGroup 6 0x210c001401b98c2000a00cc1f90005005e00392e1000500560038ac0802708140014011800e286a007c1ff0005003617b80028013001c3b040038012000400188ed132d0026000800700062b0c4af800f12ae00244a283ff10fa202443d881b132e000c120800c8013001c000800f12ae000c561858d12be193c0dc8009132e090439b887b10fa206c404800d800e000400789570b1a257c32780cb02ad002628f82788007000c009800d00120042009c0070002205a001c0070002257c179800f00061eac1c0800d079200441f18001052e0e6c68c40118002001c00780030f560e044af831512ad000e00380050742001c000800301d600144af800f12ae25843fc89a70b1a21ec40d8013002a253c16081a5002e0b6c3f6895107c2004200bc007241214940f48ec108463afa00ac007000208944af800f12ae25844d388810fca21f43be887b0ef61fe436e873d129a0fc417981ec80270004075894080230dac17987d68007001c0008003129e03ac4a080a512be003c4ab8961134e21fc3bf91bb052d000e0038001000603ac4af82c1128225441f082f30375000e000800f01d6037c1eb947b01b60bec1c282c1174e000c95b842502de06145e9895b078e1072006c00112c1000e00280028017000407540098002254c1f289628007000c0ed40078002001c00a802b00260894a258689100a06dc00680110012081a003c0130d12001c00584b72471002e0008013000e002c07c80fb0496004c0dc8018800f0004005824b0002004c00380fb01f2005c005801b003a22bc1429327204e008a00ec001003606e40f08013000e03e400b800b001a195c9448c8f0862030400080dd0652045c6f9401b8372004c00380fb01f2002c2ec8390800f002c00d800100260034005868903161c6411284ab08ca005c00e8c8f01be001c0ae80c0803b0004009868929020074174861907460b2a00ec0010016092a00bc0010016004c344801729024f8c1f682cb0c32092a00bc00b003a005c1c8401d8002002c3d5800d0706006c444801d037a0024428835f086d0076005867100370004048401580261a241128edb0cc611142078804801b057c005800c8027003c000800b0f56004c125816307221b2c00a40178002016a00ac0010dce0ddc84c8e0500f626ba009c00100160242006c00101de0882003c0010aee15e42b8933f01ba01144834001802a190400980170002001c094949e800f0054320801700021af40068877064e001c097833d07f21244032803d00d21eac14086b3006e0a7c8ae802508e23aaa00bc013002a190400380170d760b4200bc131026602640438015064e001c00981f5002200341aa85c328321eac01b85d90535004e0048087002a190400880070026003430f809d09fa18fc03884a10bea007c078849b0d8606f441a835f004200a41fe8041027900560438011000e003406b8087002a00040de8009004e0044003800d002e006c0194017810e00040de80090022003400b801b813a13f41fe8270802f065c0d08087000206f40068877000e025409a804327ba349416481f1011100560038087004e03dc00680d100ea067c00884310a0a13f4098800901820e3c0738bff184602e2003c00700ad004e006823700a1001e043800d03310006101800d00a200040188013000e1fcc0068509002a005c2a19072802f0004018800700261fcc3d1901d049242e200ac0010062004c20480070fe6051400b801a8027001c0008031002600b40674013805a00040188007002600bc07f913b1e06017491184c7101e49ec320801509d61424213861522cd004e00087a3000e00c42338815215a403c00e825d002500760008467102a1e8c807801d2159001e003802d2291001e0008007006300342838050800f45d48638001086a468c3d180070062444c2a9824920f900c600087a3000e0974863402f80021044006854b076604e400483fd0a0606e43d58509005e054c3f99185003606b400b80e31ea500be0008411001a152c1d981391e4e00241fe850303721eac28490ad005e06b400b80e31e9500be000913b1252456c3d1900f002600762a9824920d1006e20482030002004c3f987a30aa642e483982492039004e88287f321ed000600e80310036128400086c518b61b0a000c00d0026006c1d98087025204e43d5803100d600bc0008641032e4d8c7a58f5b02a63d9a00dc013006201ac00d812e80630034028800d0026000411b819b006200e419287aa8073021c006819700723d4a018c237001a00bc0098001064a1eac0cb81a1006100e60b29362806f0a0436d83c48063021c01b806500721fcc7ad803b006100e69b18f4a806f4bf41dc4031846e066c043800d1eb6444c0b2876a805f004c00e802d805a08dc1928f26805b0044043401d802600740488013802600140168631013e00bc72881531c6600c43d58e810a7d00c66188631006e027a017c0050c62002447587f5229236040188005005d00de0028009006307f42a5402d805a394473180310c3e003c01b4031805a398c254802d1cc600c472880391c862144719810908da00fc250810d0262255a01fc02d1cc61b0c3204039883e00de42884be806300b47318013186239440048031097e17e401b4031802606dc0028030806b003c3d5402d805a468c01a800f10a1) (ReplayFast.packedGroup 3 0x400389c7000a057c0008007002a2ae44e3800b141e2b0c00183fe800f0004003800b0069001e0078011143a003469880070c6a006a003c001001e26dc002815f142500060098001052e2b0c55c8015000e1b6ca07800390fa1df40014001832a006400082970a76065400980171586477c5498a690ca20deca4380ac80030654004801323be0002004c1950032002414b853b032a004c00b8ac3154a29a436d858906de1944a43831c80130f6419582e9014a002400f8275052e06540098017158629a436d801c803f07843d24007800e05aa000c00103b1000e21f8002803b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34880 : (runProg 6 (evenMask 217) (s34880,get4 s34880 0) p34880).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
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
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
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
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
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
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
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
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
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
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [12] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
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
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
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
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6501 := (m.poolC false [27, 39] [12] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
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
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [12] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 58] [60] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6641 := (m.poolC false [43, 57] [12] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [57, 63] [12] 0 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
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
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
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
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h15 h16 h20 h60 h64 h79 h80 h84 h88 h96 h100 h103 h104 h106 h124 h126
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s34880 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3653,Z7519,(R u1 Z4 1)⟩,⟨(R u16 Z792 16),(R Z5036 u106 106),(R u16 Z792 16),(R u16 Z792 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5962,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2555 113),Z6815,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z163,Z3879,Z7614,Z163⟩,⟨(R u93 Z1083 93),(R (R (R Z5225 u15 15) u79 79) u100 100),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1956,Z6212,Z1956,Z1956⟩,⟨(R u103 Z2819 103),(R Z6951 u104 104),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z354,(R Z4462 u126 126),Z7702,Z354⟩,⟨(R u93 Z1292 93),Z5422,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2220,(R Z6460 u88 88),Z2220,Z2220⟩,⟨Z3044,Z7131,Z3044,Z3044⟩⟩,⟨⟨Z546,(R Z4827 u96 96),Z7784,Z546⟩,⟨(R u60 Z1432 60),(R Z5648 u126 126),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u45 Z2331 45),(R (R Z6626 u64 64) u104 104),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3339,(R Z7319 u64 64),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3719,(R Z7540 u104 104),(R u65 Z29 65)⟩,⟨(R u20 Z894 20),Z5093,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R Z1787 u39 39),Z6004,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2605 113),(R Z6838 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4044 u126 126),(R (R Z7644 u88 88) u104 104),(R u65 Z233 65)⟩,⟨Z1138,(R (R (R Z5245 u15 15) u79 79) u126 126),Z1138,Z1138⟩,⟨(R u103 Z2022 103),Z6350,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2846,(R Z6991 u64 64),Z2846,Z2846⟩⟩,⟨⟨(R u16 Z370 16),(R Z4574 u100 100),Z7721,(R u16 Z370 16)⟩,⟨Z1347,(R Z5464 u100 100),Z1347,Z1347⟩,⟨Z2243,Z6494,Z2243,Z2243⟩,⟨(R u60 Z3072 60),(R Z7187 u64 64),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R u16 Z571 16),(R (R Z4861 u100 100) u106 106),(R Z7806 u104 104),(R u16 Z571 16)⟩,⟨(R u29 Z1483 29),Z5693,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2409 109),Z6682,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3424,(R Z7354 u104 104),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3773,(R Z7567 u88 88),(R u65 Z66 65)⟩,⟨(R Z984 u84 84),(R Z5139 u96 96),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1827,(R Z6054 u88 88),Z1827,Z1827⟩,⟨(R (R (R Z2679 u84 84) u100 100) u124 124),Z6854,(R (R (R Z2679 u84 84) u100 100) u124 124),(R (R (R Z2679 u84 84) u100 100) u124 124)⟩⟩,⟨⟨Z281,(R (R (R Z4212 u15 15) u79 79) u96 96),(R (R Z7663 u88 88) u104 104),Z281⟩,⟨Z1169,(R (R (R Z5264 u15 15) u79 79) u96 96),Z1169,Z1169⟩,⟨Z2049,Z6380,Z2049,Z2049⟩,⟨(R (R Z2889 u88 88) u104 104),Z7019,(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4751 u15 15) u79 79),(R Z7743 u104 104),(R u65 Z447 65)⟩,⟨Z1388,(R Z5538 u96 96),Z1388,Z1388⟩,⟨(R u60 Z2262 60),Z6542,(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨Z3211,Z7248,Z3211,Z3211⟩⟩,⟨⟨Z594,(R (R Z4923 u15 15) u79 79),(R Z7831 u64 64),Z594⟩,⟨(R u93 Z1499 93),(R Z5738 u96 96),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R (R Z2486 u80 80) u104 104),(R Z6747 u64 64),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3514,(R Z7382 u64 64),Z3514,Z3514⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3831,Z7590,(R u1 Z103 1)⟩,⟨(R u20 Z1002 20),Z5182,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨(R u109 Z1906 109),(R Z6122 u88 88),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2773,Z6872,Z2773,Z2773⟩⟩,⟨⟨Z298,(R (R (R Z4246 u15 15) u79 79) u126 126),(R Z7680 u88 88),Z298⟩,⟨Z1210,(R (R (R Z5292 u15 15) u79 79) u106 106),Z1210,Z1210⟩,⟨Z2157,(R Z6420 u104 104),Z2157,Z2157⟩,⟨Z2965,Z7088,Z2965,Z2965⟩⟩,⟨⟨Z499,(R (R (R Z4782 u15 15) u79 79) u126 126),(R Z7762 u64 64),Z499⟩,⟨Z1413,(R (R Z5601 u96 96) u106 106),Z1413,Z1413⟩,⟨(R u109 Z2314 109),Z6576,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R (R (R Z3312 u96 96) u124 124) u126 126),(R Z7277 u64 64),(R (R (R Z3312 u96 96) u124 124) u126 126),(R (R (R Z3312 u96 96) u124 124) u126 126)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4980 u96 96),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1554 29),(R Z5796 u106 106),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2518 113),(R Z6794 u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3617,(R Z7500 u64 64),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3675,Z7524,(R u1 Z15 1)⟩,⟨(R u16 Z796 16),(R (R Z5059 u15 15) u79 79),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1712,Z5978,Z1712,Z1712⟩,⟨Z2574,(R Z6820 u88 88),Z2574,Z2574⟩⟩,⟨⟨(R Z189 u100 100),Z3883,Z7621,(R Z189 u100 100)⟩,⟨Z1107,(R (R Z5230 u15 15) u79 79),Z1107,Z1107⟩,⟨Z1969,Z6226,Z1969,Z1969⟩,⟨(R u103 Z2823 103),Z6961,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u16 Z358 16),Z4510,(R Z7706 u104 104),(R u16 Z358 16)⟩,⟨Z1307,Z5434,Z1307,Z1307⟩,⟨Z2225,(R Z6468 u88 88),Z2225,Z2225⟩,⟨(R Z3048 u124 124),(R Z7145 u104 104),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨Z558,Z4833,Z7789,Z558⟩,⟨(R (R (R Z1461 u84 84) u96 96) u124 124),(R (R Z5656 u96 96) u106 106),(R (R (R Z1461 u84 84) u96 96) u124 124),(R (R (R Z1461 u84 84) u96 96) u124 124)⟩,⟨(R u45 Z2335 45),Z6641,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3359,Z7325,Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z35,Z3737,(R Z7544 u104 104),Z35⟩,⟨Z929,Z5103,Z929,Z929⟩,⟨(R u103 Z1808 103),Z6012,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2615 113),Z6842,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z261,(R (R Z4124 u15 15) u79 79),(R Z7649 u88 88),Z261⟩,⟨(R Z1142 u88 88),(R (R Z5249 u15 15) u79 79),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R (R u103 Z2026 103) u104 104),(R Z6355 u88 88),(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨Z2853,Z6995,Z2853,Z2853⟩⟩,⟨⟨Z380,(R Z4616 u126 126),Z7730,Z380⟩,⟨Z1354,Z5476,Z1354,Z1354⟩,⟨(R u60 Z2248 60),(R Z6502 u104 104),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R (R u60 Z3077 60) u64 64),(R Z7207 u104 104),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨Z575,Z4872,(R Z7810 u104 104),Z575⟩,⟨(R u93 Z1487 93),(R Z5707 u126 126),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2420 109),(R Z6712 u64 64),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3456,Z7360,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3816,(R Z7572 u88 88),(R u65 Z70 65)⟩,⟨(R u20 Z990 20),(R Z5144 u96 96),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1831,Z6064,Z1831,Z1831⟩,⟨(R u113 Z2714 113),(R Z6858 u104 104),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z286,(R (R (R Z4216 u15 15) u79 79) u100 100),(R Z7667 u88 88),Z286⟩,⟨(R Z1197 u88 88),(R (R (R (R Z5270 u15 15) u79 79) u100 100) u106 106),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R Z2055 u39 39),Z6388,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u49 Z2895 49),Z7028,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z466,Z4759,(R (R Z7747 u64 64) u104 104),Z466⟩,⟨Z1395,Z5554,Z1395,Z1395⟩,⟨(R (R Z2291 u106 106) u124 124),Z6550,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨Z3242,Z7254,Z3242,Z3242⟩⟩,⟨⟨Z601,(R (R (R Z4927 u15 15) u79 79) u100 100),(R Z7836 u64 64),Z601⟩,⟨(R u29 Z1504 29),(R (R Z5745 u96 96) u126 126),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2506 113),Z6759,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3533,Z7390,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3860,(R Z7596 u64 64),(R u65 Z117 65)⟩,⟨(R u20 Z1006 20),(R (R (R Z5211 u15 15) u79 79) u96 96),(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1925,Z6170,Z1925,Z1925⟩,⟨(R Z2782 u126 126),(R Z6882 u64 64),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R (R Z322 u15 15) u39 39),(R (R Z4252 u15 15) u79 79),Z7688,(R (R Z322 u15 15) u39 39)⟩,⟨(R u20 Z1214 20),(R (R (R Z5297 u15 15) u79 79) u106 106),(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨Z2162,Z6430,Z2162,Z2162⟩,⟨(R (R Z2996 u106 106) u124 124),Z7093,(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨(R Z509 u106 106),(R Z4802 u96 96),(R Z7769 u104 104),(R Z509 u106 106)⟩,⟨(R u20 Z1418 20),(R (R Z5606 u96 96) u126 126),(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u109 Z2318 109),(R Z6600 u64 64),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R (R (R Z3316 u96 96) u124 124) u126 126),Z7284,(R (R (R Z3316 u96 96) u124 124) u126 126),(R (R (R Z3316 u96 96) u124 124) u126 126)⟩⟩,⟨⟨(R u16 Z682 16),(R Z4991 u96 96),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u29 Z1566 29),Z5807,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2525 49),(R Z6798 u104 104),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3632,(R (R Z7504 u88 88) u104 104),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3690,(R Z7531 u104 104),(R u65 Z21 65)⟩,⟨(R u16 (R Z802 u15 15) 16),(R (R (R Z5063 u15 15) u79 79) u100 100),(R u16 (R Z802 u15 15) 16),(R u16 (R Z802 u15 15) 16)⟩,⟨Z1736,Z5986,Z1736,Z1736⟩,⟨(R u49 Z2587 49),(R Z6826 u88 88),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R (R Z193 u84 84) u100 100),(R (R Z3982 u15 15) u79 79),(R (R Z7635 u88 88) u104 104),(R (R Z193 u84 84) u100 100)⟩,⟨Z1116,(R (R Z5235 u15 15) u79 79),Z1116,Z1116⟩,⟨(R Z1973 u104 104),(R Z6248 u88 88),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u103 Z2830 103),(R (R Z6974 u88 88) u104 104),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u16 Z362 16),(R Z4550 u96 96),(R Z7710 u104 104),(R u16 Z362 16)⟩,⟨Z1327,Z5445,Z1327,Z1327⟩,⟨Z2235,(R Z6476 u88 88),Z2235,Z2235⟩,⟨(R u60 Z3055 60),(R Z7149 u104 104),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R Z563 u79 79),Z4844,(R Z7798 u104 104),(R Z563 u79 79)⟩,⟨(R (R (R Z1465 u84 84) u96 96) u124 124),(R Z5667 u100 100),(R (R (R Z1465 u84 84) u96 96) u124 124),(R (R (R Z1465 u84 84) u96 96) u124 124)⟩,⟨(R u109 Z2357 109),Z6658,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3382,(R Z7337 u88 88),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3760,Z7548,(R u1 Z40 1)⟩,⟨(R Z933 u84 84),(R Z5120 u106 106),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1819,(R Z6026 u64 64),Z1819,Z1819⟩,⟨Z2628,Z6846,Z2628,Z2628⟩⟩,⟨⟨Z268,(R (R Z4194 u15 15) u79 79),(R Z7654 u88 88),Z268⟩,⟨Z1146,(R (R Z5254 u15 15) u79 79),Z1146,Z1146⟩,⟨Z2041,Z6362,Z2041,Z2041⟩,⟨(R Z2864 u64 64),Z7004,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z4690,Z7734,(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨Z1358,(R Z5489 u106 106),Z1358,Z1358⟩,⟨Z2253,Z6512,Z2253,Z2253⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7219 u104 104),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z579,(R Z4888 u106 106),(R (R Z7817 u64 64) u104 104),Z579⟩,⟨(R u93 Z1491 93),(R (R Z5718 u96 96) u106 106),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u16 Z2453 16),(R Z6723 u104 104),(R u16 Z2453 16),(R u16 Z2453 16)⟩,⟨Z3472,Z7365,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3821,Z7578,(R u1 Z89 1)⟩,⟨(R u20 Z994 20),(R Z5151 u100 100),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1835,Z6078,Z1835,Z1835⟩,⟨Z2749,(R (R Z6862 u64 64) u104 104),Z2749,Z2749⟩⟩,⟨⟨Z290,(R (R (R Z4227 u15 15) u79 79) u106 106),(R Z7671 u88 88),Z290⟩,⟨(R u20 Z1202 20),(R (R (R (R Z5275 u15 15) u79 79) u100 100) u126 126),(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨(R u109 Z2122 109),(R Z6402 u88 88),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u113 Z2933 113),Z7054,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z478,(R (R Z4772 u15 15) u79 79),Z7752,Z478⟩,⟨Z1404,(R Z5579 u126 126),Z1404,Z1404⟩,⟨(R u45 Z2298 45),Z6561,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3255,Z7260,Z3255,Z3255⟩⟩,⟨⟨Z611,(R (R Z4932 u15 15) u79 79),Z7844,Z611⟩,⟨(R u29 Z1508 29),(R Z5757 u100 100),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2510 113),Z6769,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3569,Z7490,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3866,Z7603,(R u65 Z127 65)⟩,⟨(R u20 Z1013 20),(R (R Z5216 u15 15) u79 79),(R u20 Z1013 20),(R u20 Z1013 20)⟩,⟨Z1940,(R Z6186 u88 88),Z1940,Z1940⟩,⟨(R Z2786 u126 126),Z6903,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R u103 Z330 103),Z4336,Z7692,(R u103 Z330 103)⟩,⟨(R u20 Z1218 20),(R (R Z5302 u15 15) u79 79),(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨Z2199,Z6438,Z2199,Z2199⟩,⟨(R u60 Z3006 60),(R Z7108 u88 88),(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨Z516,Z4807,(R Z7773 u104 104),Z516⟩,⟨(R u20 Z1424 20),(R Z5618 u106 106),(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u109 Z2322 109),(R Z6610 u104 104),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3320,(R Z7308 u88 88),Z3320,Z3320⟩⟩,⟨⟨(R Z719 u80 80),(R Z5006 u96 96),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1594 93),(R Z5839 u106 106),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2530 49),(R Z6805 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3639,(R Z7510 u88 88),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3708,Z7536,(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z5068 u15 15) u79 79),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1761 u100 100),Z5994,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u49 Z2591 49),(R Z6831 u104 104),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4009 u100 100),(R Z7640 u88 88),(R u65 Z221 65)⟩,⟨Z1121,(R (R (R Z5240 u15 15) u79 79) u106 106),Z1121,Z1121⟩,⟨(R u103 Z2015 103),Z6270,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2840,(R (R Z6981 u64 64) u88 88),Z2840,Z2840⟩⟩,⟨⟨Z366,(R (R Z4564 u100 100) u106 106),Z7715,Z366⟩,⟨Z1335,(R Z5458 u96 96),Z1335,Z1335⟩,⟨Z2239,(R Z6486 u88 88),Z2239,Z2239⟩,⟨(R u60 Z3062 60),Z7154,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z567,(R Z4854 u96 96),(R (R Z7802 u64 64) u104 104),Z567⟩,⟨(R u29 Z1473 29),(R Z5678 u126 126),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2382,(R Z6670 u64 64),Z2382,Z2382⟩,⟨Z3390,(R Z7345 u104 104),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3764,Z7555,(R u65 Z62 65)⟩,⟨Z962,(R Z5131 u106 106),Z962,Z962⟩,⟨Z1823,Z6046,Z1823,Z1823⟩,⟨(R (R Z2675 u100 100) u124 124),Z6850,(R (R Z2675 u100 100) u124 124),(R (R Z2675 u100 100) u124 124)⟩⟩,⟨⟨Z273,(R (R Z4202 u15 15) u79 79),(R (R Z7659 u64 64) u88 88),Z273⟩,⟨Z1155,(R (R (R Z5259 u15 15) u79 79) u96 96),Z1155,Z1155⟩,⟨Z2045,(R Z6370 u104 104),Z2045,Z2045⟩,⟨Z2868,(R Z7013 u104 104),Z2868,Z2868⟩⟩,⟨⟨(R u65 Z434 65),Z4736,Z7739,(R u65 Z434 65)⟩,⟨Z1370,(R Z5501 u126 126),Z1370,Z1370⟩,⟨Z2257,Z6534,Z2257,Z2257⟩,⟨(R Z3180 u64 64),(R Z7240 u104 104),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u16 Z583 16),Z4906,(R Z7822 u64 64),(R u16 Z583 16)⟩,⟨(R u93 Z1495 93),(R (R Z5732 u96 96) u106 106),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R Z2482 u104 104),(R Z6740 u104 104),(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3503,(R Z7372 u104 104),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3826,Z7585,(R u1 Z99 1)⟩,⟨(R u20 Z998 20),(R Z5173 u106 106),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1843,Z6086,Z1843,Z1843⟩,⟨Z2763,(R Z6868 u64 64),Z2763,Z2763⟩⟩,⟨⟨Z294,(R (R Z4234 u15 15) u79 79),(R Z7675 u88 88),Z294⟩,⟨(R u20 Z1206 20),(R (R Z5280 u15 15) u79 79),(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z2151,Z6410,Z2151,Z2151⟩,⟨Z2946,Z7084,Z2946,Z2946⟩⟩,⟨⟨Z488,(R (R (R Z4777 u15 15) u79 79) u106 106),Z7757,Z488⟩,⟨Z1409,(R Z5591 u106 106),Z1409,Z1409⟩,⟨(R u45 Z2303 45),(R Z6566 u64 64),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3261,(R Z7269 u104 104),Z3261,Z3261⟩⟩,⟨⟨Z615,(R Z4955 u96 96),(R Z7852 u64 64),Z615⟩,⟨(R u93 Z1532 93),(R Z5775 u100 100),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2514 113),Z6774,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3613,Z7494,Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z141,Z3875,(R Z7608 u104 104),Z141⟩,⟨(R u93 Z1070 93),(R (R Z5221 u15 15) u79 79),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1947,Z6194,Z1947,Z1947⟩,⟨(R Z2811 u39 39),(R Z6931 u64 64),(R Z2811 u39 39),(R Z2811 u39 39)⟩⟩,⟨⟨(R u103 Z342 103),Z4402,(R Z7697 u104 104),(R u103 Z342 103)⟩,⟨(R u29 Z1255 29),(R (R (R Z5308 u15 15) u79 79) u126 126),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2210,(R Z6452 u88 88),Z2210,Z2210⟩,⟨Z3038,(R (R Z7117 u64 64) u88 88),Z3038,Z3038⟩⟩,⟨⟨Z536,(R Z4815 u96 96),Z7777,Z536⟩,⟨(R u60 (R u20 Z1428 20) 60),(R Z5633 u106 106),(R u60 (R u20 Z1428 20) 60),(R u60 (R u20 Z1428 20) 60)⟩,⟨(R u109 Z2326 109),(R Z6618 u104 104),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3328,(R Z7312 u104 104),Z3328,Z3328⟩⟩,⟨⟨(R u16 Z788 16),(R Z5015 u100 100),(R u16 Z788 16),(R u16 Z788 16)⟩,⟨(R Z1628 u64 64),Z5859,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2551 113),Z6809,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3645,(R Z7514 u104 104),Z3645,Z3645⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3658,Z7520,(R u1 Z8 1)⟩,⟨(R u16 Z793 16),(R Z5037 u106 106),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5966,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2556 113),(R Z6817 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z172,Z3880,Z7616,Z172⟩,⟨Z1091,(R (R Z5226 u15 15) u79 79),Z1091,Z1091⟩,⟨Z1957,Z6214,Z1957,Z1957⟩,⟨Z2820,Z6952,Z2820,Z2820⟩⟩,⟨⟨(R u16 Z355 16),(R Z4470 u96 96),Z7703,(R u16 Z355 16)⟩,⟨(R u93 Z1293 93),Z5426,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2222,(R (R Z6462 u88 88) u104 104),Z2222,Z2222⟩,⟨Z3045,(R Z7136 u64 64),Z3045,Z3045⟩⟩,⟨⟨Z547,(R Z4828 u100 100),Z7785,Z547⟩,⟨(R u60 (R u20 Z1433 20) 60),(R Z5652 u126 126),(R u60 (R u20 Z1433 20) 60),(R u60 (R u20 Z1433 20) 60)⟩,⟨(R u45 Z2332 45),(R (R Z6628 u64 64) u104 104),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3351,Z7322,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3722,(R Z7541 u104 104),(R u65 Z30 65)⟩,⟨Z908,(R Z5095 u106 106),Z908,Z908⟩,⟨(R Z1788 u39 39),Z6006,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2612 113),Z6839,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z244,(R (R Z4054 u15 15) u79 79),(R Z7645 u88 88),Z244⟩,⟨Z1139,(R (R Z5246 u15 15) u79 79),Z1139,Z1139⟩,⟨(R u103 Z2023 103),Z6352,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2847,Z6992,Z2847,Z2847⟩⟩,⟨⟨(R u16 Z371 16),(R Z4588 u100 100),(R Z7722 u64 64),(R u16 Z371 16)⟩,⟨Z1348,(R Z5468 u100 100),Z1348,Z1348⟩,⟨Z2244,Z6496,Z2244,Z2244⟩,⟨(R (R u60 Z3073 60) u64 64),(R Z7203 u88 88),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨(R u16 Z572 16),(R Z4862 u100 100),(R (R Z7807 u64 64) u104 104),(R u16 Z572 16)⟩,⟨(R u93 Z1484 93),Z5694,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6684,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3425,Z7355,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3774,(R Z7568 u88 88),(R u65 Z67 65)⟩,⟨(R Z985 u84 84),(R (R Z5141 u96 96) u106 106),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1828,(R Z6056 u88 88),Z1828,Z1828⟩,⟨(R (R (R Z2680 u84 84) u100 100) u124 124),(R Z6855 u64 64),(R (R (R Z2680 u84 84) u100 100) u124 124),(R (R (R Z2680 u84 84) u100 100) u124 124)⟩⟩,⟨⟨Z282,(R (R (R Z4213 u15 15) u79 79) u100 100),(R (R Z7664 u88 88) u104 104),Z282⟩,⟨Z1193,(R (R (R (R Z5266 u15 15) u79 79) u96 96) u126 126),Z1193,Z1193⟩,⟨Z2050,Z6382,Z2050,Z2050⟩,⟨(R (R Z2890 u88 88) u104 104),Z7022,(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨(R u65 Z452 65),Z4753,(R Z7744 u104 104),(R u65 Z452 65)⟩,⟨Z1390,(R (R Z5544 u100 100) u106 106),Z1390,Z1390⟩,⟨Z2264,Z6544,Z2264,Z2264⟩,⟨(R Z3233 u64 64),(R Z7249 u104 104),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z595,(R (R Z4924 u15 15) u79 79),(R Z7832 u64 64),Z595⟩,⟨(R u29 Z1501 29),(R Z5739 u96 96),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R (R Z2487 u80 80) u104 104),Z6753,(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3515,Z7383,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3854,Z7591,(R u1 Z104 1)⟩,⟨(R u20 Z1003 20),(R (R Z5208 u15 15) u79 79),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6130,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2776,(R Z6873 u64 64),Z2776,Z2776⟩⟩,⟨⟨Z299,(R (R (R Z4247 u15 15) u79 79) u126 126),(R (R Z7681 u64 64) u88 88),Z299⟩,⟨Z1211,(R (R (R Z5293 u15 15) u79 79) u106 106),Z1211,Z1211⟩,⟨Z2158,Z6424,Z2158,Z2158⟩,⟨(R (R (R Z2993 u106 106) u124 124) u126 126),Z7089,(R (R (R Z2993 u106 106) u124 124) u126 126),(R (R (R Z2993 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z502,(R (R Z4783 u15 15) u79 79),Z7766,Z502⟩,⟨Z1414,(R Z5602 u96 96),Z1414,Z1414⟩,⟨(R u109 Z2315 109),Z6578,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R (R (R Z3313 u96 96) u124 124) u126 126),Z7278,(R (R (R Z3313 u96 96) u124 124) u126 126),(R (R (R Z3313 u96 96) u124 124) u126 126)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4981 u100 100),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1555 29),(R Z5797 u106 106),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2519 113),Z6795,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3618,(R Z7501 u88 88),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3677,Z7525,(R u1 Z18 1)⟩,⟨(R u16 Z797 16),(R (R Z5060 u15 15) u79 79),(R u16 Z797 16),(R u16 Z797 16)⟩,⟨Z1723,Z5980,Z1723,Z1723⟩,⟨Z2575,(R (R Z6821 u88 88) u104 104),Z2575,Z2575⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z3885,(R Z7622 u64 64),(R (R Z190 u84 84) u100 100)⟩,⟨Z1108,(R (R Z5231 u15 15) u79 79),Z1108,Z1108⟩,⟨Z1970,(R Z6232 u64 64),Z1970,Z1970⟩,⟨(R u103 Z2827 103),Z6969,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z359,(R (R Z4516 u96 96) u100 100),(R Z7707 u104 104),Z359⟩,⟨Z1321,(R Z5436 u106 106),Z1321,Z1321⟩,⟨Z2229,(R Z6470 u88 88),Z2229,Z2229⟩,⟨(R Z3049 u124 124),(R Z7146 u104 104),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R Z559 u79 79),Z4834,Z7794,(R Z559 u79 79)⟩,⟨(R (R Z1462 u96 96) u124 124),(R Z5657 u96 96),(R (R Z1462 u96 96) u124 124),(R (R Z1462 u96 96) u124 124)⟩,⟨(R u45 Z2336 45),(R Z6652 u64 64),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3372,(R Z7334 u88 88),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3756,(R (R Z7545 u64 64) u104 104),(R u1 Z36 1)⟩,⟨(R Z930 u84 84),Z5109,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u103 Z1809 103),Z6014,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2616 113),Z6843,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z262,Z4134,(R Z7650 u88 88),Z262⟩,⟨(R Z1143 u88 88),(R (R (R Z5251 u15 15) u79 79) u106 106),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R (R u103 Z2027 103) u104 104),(R Z6356 u88 88),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨Z2856,Z6998,Z2856,Z2856⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R Z4658 u106 106),(R Z7731 u64 64),(R (R Z400 u80 80) u88 88)⟩,⟨Z1355,Z5477,Z1355,Z1355⟩,⟨Z2249,(R Z6504 u104 104),Z2249,Z2249⟩,⟨(R (R u60 Z3078 60) u64 64),Z7208,(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R u16 Z576 16),(R Z4874 u126 126),(R (R Z7811 u64 64) u104 104),(R u16 Z576 16)⟩,⟨(R u93 Z1488 93),(R (R (R Z5710 u96 96) u100 100) u106 106),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6713,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3458,(R Z7361 u64 64),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3817,(R Z7575 u88 88),(R u65 Z71 65)⟩,⟨(R u20 Z991 20),(R (R Z5146 u96 96) u126 126),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1832,Z6066,Z1832,Z1832⟩,⟨Z2731,(R Z6859 u104 104),Z2731,Z2731⟩⟩,⟨⟨Z287,(R (R Z4218 u15 15) u79 79),(R Z7668 u88 88),Z287⟩,⟨(R Z1198 u88 88),(R (R (R Z5271 u15 15) u79 79) u100 100),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2083,Z6392,Z2083,Z2083⟩,⟨(R u113 Z2921 113),Z7029,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z471,(R (R Z4769 u15 15) u79 79),Z7748,Z471⟩,⟨Z1396,(R Z5568 u106 106),Z1396,Z1396⟩,⟨(R (R (R Z2292 u100 100) u106 106) u124 124),Z6552,(R (R (R Z2292 u100 100) u106 106) u124 124),(R (R (R Z2292 u100 100) u106 106) u124 124)⟩,⟨Z3244,(R Z7256 u64 64),Z3244,Z3244⟩⟩,⟨⟨Z605,(R (R Z4928 u15 15) u79 79),Z7840,Z605⟩,⟨(R u29 Z1505 29),(R Z5746 u96 96),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2507 113),Z6761,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3536,(R Z7391 u64 64),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3861,(R Z7597 u104 104),(R u65 Z118 65)⟩,⟨(R u20 Z1007 20),(R (R (R Z5212 u15 15) u79 79) u100 100),(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨Z1930,Z6178,Z1930,Z1930⟩,⟨Z2783,Z6887,Z2783,Z2783⟩⟩,⟨⟨(R Z323 u39 39),Z4314,(R Z7689 u104 104),(R Z323 u39 39)⟩,⟨Z1215,(R (R Z5298 u15 15) u79 79),Z1215,Z1215⟩,⟨Z2189,Z6432,Z2189,Z2189⟩,⟨(R (R (R Z2998 u106 106) u124 124) u126 126),(R Z7099 u104 104),(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R (R Z2998 u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R Z510 u106 106),(R Z4803 u100 100),(R Z7770 u104 104),(R Z510 u106 106)⟩,⟨(R u60 Z1420 60),(R Z5608 u100 100),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 Z2319 109),(R Z6604 u104 104),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3317,Z7285,Z3317,Z3317⟩⟩,⟨⟨Z696,Z4997,Z696,Z696⟩,⟨(R u29 Z1568 29),(R Z5809 u126 126),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2527 49),Z6799,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3633,(R Z7505 u88 88),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3691,Z7532,(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z5064 u15 15) u79 79),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1737,Z5988,Z1737,Z1737⟩,⟨(R u49 Z2588 49),(R (R Z6828 u64 64) u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z194,(R (R Z3984 u15 15) u79 79),(R Z7636 u88 88),Z194⟩,⟨Z1117,(R (R (R Z5236 u15 15) u79 79) u96 96),Z1117,Z1117⟩,⟨(R Z1974 u104 104),Z6254,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u103 Z2832 103),(R Z6975 u88 88),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z363,(R Z4553 u100 100),(R (R Z7711 u64 64) u104 104),Z363⟩,⟨Z1329,Z5448,Z1329,Z1329⟩,⟨Z2236,(R Z6480 u88 88),Z2236,Z2236⟩,⟨(R u60 Z3056 60),(R Z7150 u104 104),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R Z564 u79 79),Z4848,(R Z7799 u104 104),(R Z564 u79 79)⟩,⟨(R u29 Z1468 29),(R Z5673 u106 106),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2359 109),Z6660,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3384,(R (R Z7342 u64 64) u88 88),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3761,Z7550,(R u1 Z42 1)⟩,⟨Z934,Z5122,Z934,Z934⟩,⟨Z1820,(R Z6028 u64 64),Z1820,Z1820⟩,⟨(R u60 Z2645 60),(R Z6847 u64 64),(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨Z269,(R (R Z4196 u15 15) u79 79),(R Z7655 u88 88),Z269⟩,⟨(R Z1147 u88 88),(R (R (R Z5256 u15 15) u79 79) u126 126),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2042,Z6364,Z2042,Z2042⟩,⟨(R Z2865 u64 64),(R Z7009 u104 104),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),(R Z4716 u126 126),Z7735,(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1359,(R (R Z5492 u106 106) u126 126),Z1359,Z1359⟩,⟨(R u60 Z2254 60),Z6514,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7225,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z580,(R Z4896 u126 126),Z7818,Z580⟩,⟨(R u93 Z1492 93),(R Z5719 u96 96),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R Z2456 u64 64),Z6725,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3496,(R Z7369 u64 64),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3822,Z7579,(R u1 Z90 1)⟩,⟨(R u20 Z995 20),(R Z5158 u106 106),(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1836,Z6080,Z1836,Z1836⟩,⟨Z2750,Z6863,Z2750,Z2750⟩⟩,⟨⟨Z291,(R (R (R Z4228 u15 15) u79 79) u106 106),(R (R Z7672 u64 64) u88 88),Z291⟩,⟨Z1203,(R (R (R Z5276 u15 15) u79 79) u100 100),Z1203,Z1203⟩,⟨(R u109 Z2128 109),(R Z6404 u88 88),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u113 Z2934 113),(R Z7060 u104 104),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z481,(R (R (R Z4773 u15 15) u79 79) u96 96),(R Z7753 u64 64),Z481⟩,⟨Z1406,Z5580,Z1406,Z1406⟩,⟨(R u45 Z2299 45),Z6562,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3258,(R Z7264 u64 64),Z3258,Z3258⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z4933 u15 15) u79 79),Z7846,(R Z612 u80 80)⟩,⟨(R u29 Z1509 29),(R (R Z5768 u100 100) u106 106),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2511 113),Z6770,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3570,Z7491,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3868,(R Z7604 u64 64),(R u65 Z128 65)⟩,⟨(R u20 Z1015 20),(R (R Z5217 u15 15) u79 79),(R u20 Z1015 20),(R u20 Z1015 20)⟩,⟨Z1943,(R Z6188 u88 88),Z1943,Z1943⟩,⟨Z2787,(R Z6909 u104 104),Z2787,Z2787⟩⟩,⟨⟨Z332,Z4356,Z7694,Z332⟩,⟨(R u20 Z1219 20),(R (R Z5303 u15 15) u79 79),(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨Z2204,Z6444,Z2204,Z2204⟩,⟨(R u60 Z3009 60),(R (R Z7110 u88 88) u104 104),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z522,Z4808,(R Z7774 u104 104),Z522⟩,⟨Z1425,Z5621,Z1425,Z1425⟩,⟨(R u109 Z2323 109),(R Z6612 u104 104),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3321,Z7309,Z3321,Z3321⟩⟩,⟨⟨(R Z720 u80 80),(R Z5007 u96 96),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R (R Z1604 u79 79) u96 96),(R (R Z5845 u106 106) u126 126),(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨(R u49 Z2532 49),(R Z6806 u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3641,(R (R Z7511 u64 64) u88 88),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3710,Z7537,(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z5069 u15 15) u79 79),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1762 u100 100) u106 106),Z5996,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u113 Z2602 113),Z6832,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z226 65),Z4016,(R Z7641 u88 88),(R u65 Z226 65)⟩,⟨Z1127,(R (R Z5241 u15 15) u79 79),Z1127,Z1127⟩,⟨(R u103 Z2016 103),Z6272,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2841,Z6982,Z2841,Z2841⟩⟩,⟨⟨(R u16 Z367 16),(R Z4566 u100 100),Z7716,(R u16 Z367 16)⟩,⟨Z1341,(R Z5459 u96 96),Z1341,Z1341⟩,⟨Z2240,(R Z6488 u88 88),Z2240,Z2240⟩,⟨(R u60 Z3066 60),Z7165,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z568,(R Z4855 u96 96),(R Z7803 u104 104),Z568⟩,⟨(R u29 Z1474 29),Z5679,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2383 45),(R Z6672 u64 64),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3413,Z7346,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3765,(R Z7556 u64 64),(R u65 Z63 65)⟩,⟨Z979,Z5132,Z979,Z979⟩,⟨Z1824,Z6048,Z1824,Z1824⟩,⟨(R (R Z2676 u84 84) u124 124),Z6851,(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨Z275,(R (R Z4206 u15 15) u79 79),(R (R Z7660 u88 88) u104 104),Z275⟩,⟨Z1158,(R (R (R (R Z5261 u15 15) u79 79) u96 96) u106 106),Z1158,Z1158⟩,⟨Z2046,(R Z6372 u104 104),Z2046,Z2046⟩,⟨Z2871,(R (R Z7015 u64 64) u104 104),Z2871,Z2871⟩⟩,⟨⟨(R u65 Z440 65),(R Z4740 u96 96),(R Z7740 u64 64),(R u65 Z440 65)⟩,⟨Z1380,(R Z5521 u96 96),Z1380,Z1380⟩,⟨(R u60 Z2258 60),Z6536,(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨(R Z3181 u64 64),Z7241,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u16 Z584 16),(R Z4911 u100 100),Z7825,(R u16 Z584 16)⟩,⟨(R u93 Z1496 93),(R (R Z5733 u96 96) u106 106),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R (R Z2483 u80 80) u104 104),Z6742,(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3505,(R Z7374 u104 104),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3827,(R Z7587 u64 64),(R u1 Z100 1)⟩,⟨(R u20 Z999 20),(R (R Z5176 u106 106) u126 126),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1844,Z6090,Z1844,Z1844⟩,⟨Z2764,Z6869,Z2764,Z2764⟩⟩,⟨⟨Z295,(R (R Z4236 u15 15) u79 79),(R Z7676 u88 88),Z295⟩,⟨(R u20 Z1207 20),(R (R Z5281 u15 15) u79 79),(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨Z2152,Z6412,Z2152,Z2152⟩,⟨(R u60 Z2958 60),Z7085,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z491,(R (R Z4778 u15 15) u79 79),(R Z7758 u64 64),Z491⟩,⟨Z1410,Z5593,Z1410,Z1410⟩,⟨(R u45 Z2306 45),(R Z6568 u64 64),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3263,(R (R Z7271 u64 64) u104 104),Z3263,Z3263⟩⟩,⟨⟨(R Z616 u80 80),Z4957,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1534 93),(R Z5779 u100 100),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2515 113),Z6776,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3614,Z7495,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3876,(R Z7609 u104 104),(R u20 Z158 20)⟩,⟨(R u93 Z1076 93),(R (R Z5222 u15 15) u79 79),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1948,Z6196,Z1948,Z1948⟩,⟨(R u103 Z2816 103),Z6948,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u103 Z345 103),(R Z4426 u96 96),Z7698,(R u103 Z345 103)⟩,⟨(R u93 Z1281 93),(R (R Z5309 u15 15) u79 79),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2212,(R Z6454 u88 88),Z2212,Z2212⟩,⟨Z3041,(R Z7127 u64 64),Z3041,Z3041⟩⟩,⟨⟨(R Z537 u15 15),Z4821,Z7779,(R Z537 u15 15)⟩,⟨(R u60 Z1429 60),(R Z5637 u106 106),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u109 Z2328 109),(R Z6620 u104 104),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3333,Z7313,Z3333,Z3333⟩⟩,⟨⟨(R u16 Z789 16),(R Z5016 u100 100),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5864 u126 126),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2552 113),(R Z6810 u104 104),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3647,Z7515,Z3647,Z3647⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3660,Z7522,(R u1 Z12 1)⟩,⟨(R u16 Z794 16),Z5042,(R u16 Z794 16),(R u16 Z794 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5974,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2557 113),(R Z6818 u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z178,Z3881,Z7618,Z178⟩,⟨Z1095,(R (R (R Z5228 u15 15) u79 79) u106 106),Z1095,Z1095⟩,⟨Z1967,Z6218,Z1967,Z1967⟩,⟨(R u103 Z2821 103),Z6953,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨Z356,(R Z4474 u100 100),(R Z7704 u64 64),Z356⟩,⟨(R u93 Z1299 93),Z5427,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2223,(R (R Z6464 u88 88) u104 104),Z2223,Z2223⟩,⟨(R Z3046 u124 124),(R Z7137 u104 104),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨Z548,Z4829,(R Z7786 u64 64),Z548⟩,⟨Z1442,(R (R Z5653 u96 96) u100 100),Z1442,Z1442⟩,⟨(R u45 Z2333 45),Z6632,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3352,Z7323,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3729,(R Z7542 u104 104),(R u65 Z31 65)⟩,⟨Z926,Z5096,Z926,Z926⟩,⟨Z1789,Z6008,Z1789,Z1789⟩,⟨(R u113 Z2613 113),(R Z6840 u104 104),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z247,(R (R Z4056 u15 15) u79 79),(R Z7646 u88 88),Z247⟩,⟨Z1140,(R (R (R Z5247 u15 15) u79 79) u96 96),Z1140,Z1140⟩,⟨(R (R u103 Z2024 103) u104 104),(R Z6353 u88 88),(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨Z2850,(R Z6993 u104 104),Z2850,Z2850⟩⟩,⟨⟨Z372,(R Z4596 u106 106),Z7724,Z372⟩,⟨Z1349,(R Z5474 u106 106),Z1349,Z1349⟩,⟨(R u60 Z2245 60),Z6500,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R (R u60 Z3074 60) u64 64),Z7205,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨Z573,(R Z4863 u100 100),(R Z7808 u104 104),Z573⟩,⟨(R u93 Z1485 93),(R Z5700 u126 126),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2411 109),(R Z6705 u64 64),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3427,Z7356,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3810,(R (R Z7570 u88 88) u104 104),(R u65 Z68 65)⟩,⟨(R Z986 u84 84),(R Z5142 u96 96),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1829,Z6058,Z1829,Z1829⟩,⟨(R u49 Z2682 49),(R Z6856 u104 104),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z284,(R (R (R Z4214 u15 15) u79 79) u100 100),(R (R Z7665 u88 88) u104 104),Z284⟩,⟨(R Z1195 u88 88),(R (R (R Z5267 u15 15) u79 79) u96 96),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R Z2053 u39 39),Z6384,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R (R Z2891 u88 88) u104 104),Z7024,(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨Z455,(R Z4757 u96 96),(R Z7745 u104 104),Z455⟩,⟨Z1393,(R Z5546 u100 100),Z1393,Z1393⟩,⟨Z2275,Z6546,Z2275,Z2275⟩,⟨(R Z3234 u64 64),Z7250,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z599,(R (R Z4925 u15 15) u79 79),Z7833,Z599⟩,⟨(R u29 Z1502 29),(R Z5742 u96 96),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2498 49),Z6755,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3528,Z7386,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3858,Z7592,(R u65 Z115 65)⟩,⟨(R u20 Z1004 20),(R (R Z5209 u15 15) u79 79),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6146,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2779,Z6876,Z2779,Z2779⟩⟩,⟨⟨Z300,(R (R (R Z4248 u15 15) u79 79) u126 126),(R (R Z7686 u64 64) u88 88),Z300⟩,⟨(R u20 Z1212 20),(R (R (R Z5294 u15 15) u79 79) u106 106),(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z2159,Z6426,Z2159,Z2159⟩,⟨(R (R Z2994 u124 124) u126 126),Z7090,(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨(R Z507 u106 106),Z4799,(R Z7767 u64 64),(R Z507 u106 106)⟩,⟨(R u20 Z1415 20),(R Z5603 u96 96),(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u109 Z2316 109),Z6580,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R (R Z3314 u96 96) u126 126),Z7281,(R (R Z3314 u96 96) u126 126),(R (R Z3314 u96 96) u126 126)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4984 u106 106),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1557 29),(R (R Z5800 u106 106) u126 126),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2521 113),Z6796,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3619,(R Z7502 u88 88),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3679,Z7528,(R u65 Z19 65)⟩,⟨(R u16 (R Z798 u15 15) 16),(R (R Z5061 u15 15) u79 79),(R u16 (R Z798 u15 15) 16),(R u16 (R Z798 u15 15) 16)⟩,⟨Z1734,(R Z5982 u88 88),Z1734,Z1734⟩,⟨(R u49 Z2578 49),(R Z6822 u88 88),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),Z3886,Z7625,(R (R Z191 u84 84) u100 100)⟩,⟨Z1111,(R (R (R Z5233 u15 15) u79 79) u126 126),Z1111,Z1111⟩,⟨(R Z1971 u104 104),Z6240,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2828,(R Z6971 u88 88),Z2828,Z2828⟩⟩,⟨⟨Z360,(R (R Z4526 u96 96) u106 106),(R Z7708 u104 104),Z360⟩,⟨Z1322,Z5439,Z1322,Z1322⟩,⟨Z2230,(R Z6472 u88 88),Z2230,Z2230⟩,⟨(R Z3050 u124 124),(R Z7147 u104 104),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R Z560 u79 79),(R Z4836 u126 126),(R Z7795 u64 64),(R Z560 u79 79)⟩,⟨(R (R Z1463 u84 84) u124 124),(R Z5658 u96 96),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u45 Z2337 45),Z6654,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3373,(R (R Z7335 u88 88) u104 104),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3758,Z7546,(R u1 Z37 1)⟩,⟨(R Z931 u84 84),Z5115,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u103 Z1810 103),Z6016,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u113 Z2617 113),Z6844,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z263,(R Z4164 u106 106),(R (R Z7651 u64 64) u88 88),Z263⟩,⟨(R Z1144 u88 88),(R (R Z5252 u15 15) u79 79),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R (R u103 Z2028 103) u104 104),Z6358,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨Z2859,(R Z7000 u64 64),Z2859,Z2859⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (R Z4666 u106 106) u126 126),(R Z7732 u64 64),(R (R Z402 u88 88) u104 104)⟩,⟨Z1356,(R Z5479 u126 126),Z1356,Z1356⟩,⟨(R u60 Z2250 60),Z6508,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7209,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u16 Z577 16),(R Z4884 u106 106),(R Z7815 u104 104),(R u16 Z577 16)⟩,⟨(R u93 Z1489 93),(R (R Z5711 u96 96) u100 100),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2435,(R Z6719 u88 88),Z2435,Z2435⟩,⟨Z3469,(R Z7362 u104 104),Z3469,Z3469⟩⟩⟩,⟨⟨⟨Z87,Z3818,(R Z7576 u88 88),Z87⟩,⟨(R u20 Z992 20),(R Z5147 u96 96),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1833,(R Z6070 u104 104),Z1833,Z1833⟩,⟨Z2734,(R Z6860 u104 104),Z2734,Z2734⟩⟩,⟨⟨Z288,(R (R Z4220 u15 15) u79 79),(R Z7669 u88 88),Z288⟩,⟨(R Z1199 u88 88),(R (R (R Z5272 u15 15) u79 79) u100 100),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u45 Z2084 45),Z6396,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u113 Z2927 113),(R Z7035 u64 64),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z472,(R (R Z4770 u15 15) u79 79),Z7749,Z472⟩,⟨Z1401,Z5576,Z1401,Z1401⟩,⟨(R (R Z2293 u100 100) u124 124),Z6554,(R (R Z2293 u100 100) u124 124),(R (R Z2293 u100 100) u124 124)⟩,⟨Z3245,(R Z7257 u104 104),Z3245,Z3245⟩⟩,⟨⟨Z606,(R (R (R Z4930 u15 15) u79 79) u106 106),(R Z7841 u64 64),Z606⟩,⟨(R u29 Z1506 29),(R (R Z5748 u96 96) u126 126),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2508 113),(R Z6763 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3564,(R Z7394 u64 64),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3863,Z7598,(R u65 Z125 65)⟩,⟨(R u20 Z1008 20),(R (R Z5213 u15 15) u79 79),(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z1936,Z6180,Z1936,Z1936⟩,⟨(R Z2784 u126 126),(R Z6889 u88 88),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R (R Z325 u15 15) u39 39),Z4316,Z7690,(R (R Z325 u15 15) u39 39)⟩,⟨Z1216,(R (R Z5299 u15 15) u79 79),Z1216,Z1216⟩,⟨Z2197,Z6434,Z2197,Z2197⟩,⟨Z2999,Z7100,Z2999,Z2999⟩⟩,⟨⟨(R Z511 u106 106),Z4804,(R Z7771 u104 104),(R Z511 u106 106)⟩,⟨(R u60 (R u20 Z1422 20) 60),(R (R Z5610 u100 100) u106 106),(R u60 (R u20 Z1422 20) 60),(R u60 (R u20 Z1422 20) 60)⟩,⟨(R u109 Z2320 109),(R Z6606 u104 104),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3318,(R Z7291 u64 64),Z3318,Z3318⟩⟩,⟨⟨Z714,(R Z5003 u96 96),Z714,Z714⟩,⟨(R u93 Z1590 93),Z5810,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2528 49),Z6800,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3635,(R Z7506 u88 88),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3696,Z7533,(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z5066 u15 15) u79 79) u106 106),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1759 u100 100) u106 106),Z5990,(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,⟨(R u49 Z2589 49),Z6829,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3991,(R Z7637 u88 88),(R u1 Z195 1)⟩,⟨Z1118,(R (R (R Z5237 u15 15) u79 79) u100 100),Z1118,Z1118⟩,⟨Z1975,Z6256,Z1975,Z1975⟩,⟨(R u103 Z2833 103),(R Z6976 u88 88),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u16 Z364 16),(R Z4556 u100 100),Z7712,(R u16 Z364 16)⟩,⟨Z1330,Z5453,Z1330,Z1330⟩,⟨Z2237,(R Z6482 u88 88),Z2237,Z2237⟩,⟨(R u60 Z3060 60),(R (R Z7151 u64 64) u104 104),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z565,(R Z4850 u96 96),(R Z7800 u104 104),Z565⟩,⟨(R u29 Z1470 29),Z5674,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2364 109),Z6664,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3385,Z7343,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3762,Z7553,(R u1 Z44 1)⟩,⟨Z936,(R Z5125 u126 126),Z936,Z936⟩,⟨Z1821,Z6030,Z1821,Z1821⟩,⟨(R u60 (R u20 Z2646 20) 60),(R Z6848 u104 104),(R u60 (R u20 Z2646 20) 60),(R u60 (R u20 Z2646 20) 60)⟩⟩,⟨⟨Z270,(R (R Z4198 u15 15) u79 79),(R Z7657 u88 88),Z270⟩,⟨Z1148,(R (R Z5257 u15 15) u79 79),Z1148,Z1148⟩,⟨Z2043,Z6366,Z2043,Z2043⟩,⟨(R Z2866 u64 64),(R Z7010 u104 104),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z406,(R Z4730 u126 126),Z7736,Z406⟩,⟨Z1360,Z5498,Z1360,Z1360⟩,⟨Z2255,Z6524,Z2255,Z2255⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7231 u88 88),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z581,(R Z4899 u126 126),Z7820,Z581⟩,⟨(R u93 Z1493 93),(R Z5720 u96 96),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2467,Z6728,Z2467,Z2467⟩,⟨Z3498,(R Z7370 u104 104),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3823,(R Z7580 u104 104),(R u1 Z91 1)⟩,⟨(R u20 Z996 20),(R Z5163 u126 126),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1837,Z6082,Z1837,Z1837⟩,⟨Z2754,Z6864,Z2754,Z2754⟩⟩,⟨⟨Z292,(R (R Z4230 u15 15) u79 79),(R Z7673 u88 88),Z292⟩,⟨Z1204,(R (R (R Z5278 u15 15) u79 79) u106 106),Z1204,Z1204⟩,⟨(R Z2133 u106 106),Z6406,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u113 Z2939 113),Z7082,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z483,(R (R (R Z4774 u15 15) u79 79) u100 100),Z7754,Z483⟩,⟨Z1407,(R Z5587 u96 96),Z1407,Z1407⟩,⟨(R u45 Z2301 45),Z6563,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3259,(R Z7265 u104 104),Z3259,Z3259⟩⟩,⟨⟨(R Z613 u80 80),(R (R (R Z4935 u15 15) u79 79) u126 126),(R Z7847 u64 64),(R Z613 u80 80)⟩,⟨(R u29 Z1510 29),(R (R Z5769 u100 100) u106 106),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2512 113),(R Z6771 u104 104),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3572,Z7492,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3873,(R Z7605 u104 104),(R u65 Z129 65)⟩,⟨Z1042,(R (R Z5218 u15 15) u79 79),Z1042,Z1042⟩,⟨Z1945,Z6190,Z1945,Z1945⟩,⟨Z2796,Z6918,Z2796,Z2796⟩⟩,⟨⟨(R u103 Z333 103),(R Z4364 u126 126),Z7695,(R u103 Z333 103)⟩,⟨(R u20 Z1220 20),(R (R (R Z5305 u15 15) u79 79) u126 126),(R u20 Z1220 20),(R u20 Z1220 20)⟩,⟨Z2207,(R Z6448 u64 64),Z2207,Z2207⟩,⟨Z3018,(R Z7111 u88 88),Z3018,Z3018⟩⟩,⟨⟨(R Z533 u15 15),Z4809,(R (R Z7775 u64 64) u104 104),(R Z533 u15 15)⟩,⟨(R u60 Z1426 60),(R Z5623 u126 126),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2324 109),(R Z6614 u104 104),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3323,Z7310,Z3323,Z3323⟩⟩,⟨⟨(R Z721 u80 80),(R (R Z5010 u96 96) u126 126),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u16 Z1620 16),(R (R Z5848 u106 106) u126 126),(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨(R u113 Z2549 113),Z6807,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3642,Z7512,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3715,(R Z7538 u64 64),(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z5071 u15 15) u79 79) u126 126),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1763 u106 106),(R Z5998 u104 104),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2603 113),Z6833,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4025,(R (R Z7642 u64 64) u88 88),(R u65 Z227 65)⟩,⟨Z1128,(R (R Z5242 u15 15) u79 79),Z1128,Z1128⟩,⟨(R u103 Z2019 103),Z6284,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2843,(R Z6984 u104 104),Z2843,Z2843⟩⟩,⟨⟨(R u16 Z368 16),(R Z4568 u100 100),(R Z7717 u64 64),(R u16 Z368 16)⟩,⟨Z1342,(R Z5460 u96 96),Z1342,Z1342⟩,⟨Z2241,(R (R Z6490 u64 64) u88 88),Z2241,Z2241⟩,⟨(R u60 Z3067 60),Z7174,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z569,(R (R Z4857 u96 96) u126 126),(R Z7804 u104 104),Z569⟩,⟨(R u29 Z1475 29),(R Z5688 u106 106),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2385 45),Z6674,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3417,(R Z7352 u64 64),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3767,Z7559,(R u65 Z64 65)⟩,⟨Z980,Z5137,Z980,Z980⟩,⟨Z1825,Z6050,Z1825,Z1825⟩,⟨(R (R Z2677 u84 84) u100 100),Z6852,(R (R Z2677 u84 84) u100 100),(R (R Z2677 u84 84) u100 100)⟩⟩,⟨⟨Z276,(R (R (R Z4210 u15 15) u79 79) u96 96),(R (R Z7661 u88 88) u104 104),Z276⟩,⟨Z1161,(R (R (R Z5262 u15 15) u79 79) u96 96),Z1161,Z1161⟩,⟨Z2047,Z6376,Z2047,Z2047⟩,⟨Z2877,Z7016,Z2877,Z2877⟩⟩,⟨⟨(R u65 Z441 65),Z4745,(R Z7741 u104 104),(R u65 Z441 65)⟩,⟨Z1381,(R Z5536 u96 96),Z1381,Z1381⟩,⟨(R u60 Z2259 60),(R Z6538 u104 104),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R Z3182 u64 64),Z7245,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z585,Z4916,(R Z7826 u64 64),Z585⟩,⟨(R u93 Z1497 93),(R (R Z5734 u96 96) u106 106),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R Z2484 u80 80),Z6743,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3506,(R (R Z7376 u64 64) u104 104),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3829,Z7588,(R u1 Z101 1)⟩,⟨(R u20 Z1000 20),Z5179,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1871,(R Z6098 u64 64),Z1871,Z1871⟩,⟨Z2770,Z6870,Z2770,Z2770⟩⟩,⟨⟨Z296,(R (R Z4238 u15 15) u79 79),(R (R Z7677 u64 64) u88 88),Z296⟩,⟨(R u20 Z1208 20),(R (R (R Z5283 u15 15) u79 79) u126 126),(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨Z2153,Z6416,Z2153,Z2153⟩,⟨(R u60 Z2959 60),Z7086,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z496,(R (R Z4779 u15 15) u79 79),Z7760,Z496⟩,⟨Z1411,(R (R Z5598 u96 96) u100 100),Z1411,Z1411⟩,⟨(R u45 Z2312 45),(R Z6570 u104 104),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3298,Z7272,Z3298,Z3298⟩⟩,⟨⟨(R Z617 u80 80),(R Z4964 u126 126),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R (R Z1552 u96 96) u126 126),(R (R Z5781 u100 100) u126 126),(R (R Z1552 u96 96) u126 126),(R (R Z1552 u96 96) u126 126)⟩,⟨(R u113 Z2516 113),(R Z6778 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3615,Z7498,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3877,(R (R Z7611 u64 64) u104 104),(R u20 Z160 20)⟩,⟨(R u93 Z1077 93),(R (R Z5223 u15 15) u79 79),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1949,(R Z6202 u104 104),Z1949,Z1949⟩,⟨Z2817,Z6949,Z2817,Z2817⟩⟩,⟨⟨(R Z347 u79 79),(R Z4432 u100 100),Z7699,(R Z347 u79 79)⟩,⟨(R u93 Z1286 93),(R (R (R Z5312 u15 15) u79 79) u126 126),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2217,(R Z6456 u88 88),Z2217,Z2217⟩,⟨Z3042,(R Z7129 u104 104),Z3042,Z3042⟩⟩,⟨⟨Z541,Z4822,(R Z7781 u64 64),Z541⟩,⟨(R u20 Z1430 20),(R Z5641 u126 126),(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨Z2329,(R Z6622 u104 104),Z2329,Z2329⟩,⟨Z3335,Z7314,Z3335,Z3335⟩⟩,⟨⟨(R u16 Z790 16),(R Z5017 u100 100),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5954,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2553 113),Z6811,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3649,Z7516,Z3649,Z3649⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3672,(R Z7523 u104 104),(R u1 Z13 1)⟩,⟨(R u16 Z795 16),(R (R Z5058 u15 15) u79 79),(R u16 Z795 16),(R u16 Z795 16)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5976,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2558 113),(R Z6819 u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z188 u84 84),Z3882,Z7620,(R Z188 u84 84)⟩,⟨Z1102,(R (R Z5229 u15 15) u79 79),Z1102,Z1102⟩,⟨Z1968,Z6224,Z1968,Z1968⟩,⟨Z2822,Z6956,Z2822,Z2822⟩⟩,⟨⟨Z357,(R Z4486 u106 106),(R Z7705 u104 104),Z357⟩,⟨Z1304,(R Z5432 u96 96),Z1304,Z1304⟩,⟨Z2224,(R Z6466 u88 88),Z2224,Z2224⟩,⟨(R Z3047 u124 124),Z7142,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z554,(R Z4831 u106 106),Z7788,Z554⟩,⟨(R (R Z1460 u84 84) u96 96),(R Z5654 u96 96),(R (R Z1460 u84 84) u96 96),(R (R Z1460 u84 84) u96 96)⟩,⟨(R u45 Z2334 45),Z6636,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3353,(R Z7324 u104 104),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3733,(R Z7543 u104 104),(R u65 Z34 65)⟩,⟨Z927,(R Z5100 u126 126),Z927,Z927⟩,⟨(R Z1791 u39 39),Z6010,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2614 113),Z6841,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z255,(R (R Z4122 u15 15) u79 79),(R Z7647 u88 88),Z255⟩,⟨Z1141,(R (R (R Z5248 u15 15) u79 79) u100 100),Z1141,Z1141⟩,⟨(R (R u103 Z2025 103) u104 104),(R Z6354 u88 88),(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨Z2852,Z6994,Z2852,Z2852⟩⟩,⟨⟨(R u16 Z373 16),Z4608,Z7725,(R u16 Z373 16)⟩,⟨Z1350,Z5475,Z1350,Z1350⟩,⟨Z2246,(R Z6501 u104 104),Z2246,Z2246⟩,⟨(R (R u60 Z3075 60) u64 64),Z7206,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨Z574,(R Z4864 u100 100),(R Z7809 u104 104),Z574⟩,⟨(R u93 Z1486 93),Z5701,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z6708 u64 64),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3454,Z7357,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3811,(R Z7571 u88 88),(R u65 Z69 65)⟩,⟨Z988,(R Z5143 u96 96),Z988,Z988⟩,⟨Z1830,Z6062,Z1830,Z1830⟩,⟨(R u113 Z2708 113),(R Z6857 u104 104),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z285,(R (R (R Z4215 u15 15) u79 79) u100 100),(R (R (R Z7666 u64 64) u88 88) u104 104),Z285⟩,⟨(R Z1196 u88 88),(R (R (R Z5268 u15 15) u79 79) u100 100),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R Z2054 u39 39),Z6386,(R Z2054 u39 39),(R Z2054 u39 39)⟩,⟨(R (R Z2892 u88 88) u104 104),Z7025,(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨Z459,(R Z4758 u100 100),(R Z7746 u104 104),Z459⟩,⟨Z1394,(R Z5552 u106 106),Z1394,Z1394⟩,⟨(R (R (R Z2289 u100 100) u106 106) u124 124),Z6548,(R (R (R Z2289 u100 100) u106 106) u124 124),(R (R (R Z2289 u100 100) u106 106) u124 124)⟩,⟨(R Z3235 u64 64),Z7251,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z600,(R (R (R Z4926 u15 15) u79 79) u96 96),Z7835,Z600⟩,⟨(R u29 Z1503 29),(R Z5743 u96 96),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2505 49),Z6757,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3531,(R Z7387 u64 64),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3859,Z7595,(R u65 Z116 65)⟩,⟨(R u20 Z1005 20),(R (R Z5210 u15 15) u79 79),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1924,Z6150,Z1924,Z1924⟩,⟨(R Z2781 u126 126),(R Z6877 u64 64),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R Z321 u15 15),(R (R Z4250 u15 15) u79 79),(R (R Z7687 u64 64) u88 88),(R Z321 u15 15)⟩,⟨(R u20 Z1213 20),(R (R (R (R Z5296 u15 15) u79 79) u106 106) u126 126),(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨Z2160,Z6428,Z2160,Z2160⟩,⟨(R (R (R Z2995 u106 106) u124 124) u126 126),Z7092,(R (R (R Z2995 u106 106) u124 124) u126 126),(R (R (R Z2995 u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R Z508 u106 106),Z4800,(R Z7768 u64 64),(R Z508 u106 106)⟩,⟨(R u60 Z1417 60),(R Z5604 u96 96),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 Z2317 109),(R Z6598 u64 64),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R (R Z3315 u96 96) u124 124),(R Z7282 u64 64),(R (R Z3315 u96 96) u124 124),(R (R Z3315 u96 96) u124 124)⟩⟩,⟨⟨Z671,Z4986,Z671,Z671⟩,⟨(R u29 Z1564 29),(R Z5801 u106 106),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2522,Z6797,Z2522,Z2522⟩,⟨Z3620,(R Z7503 u88 88),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3689,(R Z7530 u64 64),(R u65 Z20 65)⟩,⟨(R u16 (R Z799 u15 15) 16),(R (R (R Z5062 u15 15) u79 79) u96 96),(R u16 (R Z799 u15 15) 16),(R u16 (R Z799 u15 15) 16)⟩,⟨Z1735,(R Z5984 u88 88),Z1735,Z1735⟩,⟨(R u49 Z2586 49),(R Z6823 u88 88),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R (R Z192 u84 84) u100 100),Z3976,(R Z7633 u88 88),(R (R Z192 u84 84) u100 100)⟩,⟨Z1114,(R (R Z5234 u15 15) u79 79),Z1114,Z1114⟩,⟨(R Z1972 u104 104),(R Z6246 u88 88),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u103 Z2829 103),(R Z6973 u88 88),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u16 Z361 16),(R Z4538 u96 96),(R Z7709 u104 104),(R u16 Z361 16)⟩,⟨Z1323,(R Z5441 u126 126),Z1323,Z1323⟩,⟨Z2232,(R Z6474 u88 88),Z2232,Z2232⟩,⟨(R u60 Z3054 60),(R Z7148 u104 104),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R Z561 u79 79),Z4837,(R Z7797 u104 104),(R Z561 u79 79)⟩,⟨(R (R (R Z1464 u84 84) u96 96) u124 124),(R Z5662 u96 96),(R (R (R Z1464 u84 84) u96 96) u124 124),(R (R (R Z1464 u84 84) u96 96) u124 124)⟩,⟨(R u45 Z2339 45),Z6656,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3375,(R Z7336 u88 88),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3759,Z7547,(R u1 Z39 1)⟩,⟨(R Z932 u84 84),(R Z5117 u100 100),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R Z1815 u100 100),Z6020,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2626,Z6845,Z2626,Z2626⟩⟩,⟨⟨Z267,(R Z4184 u126 126),(R (R Z7652 u88 88) u104 104),Z267⟩,⟨(R Z1145 u88 88),(R (R Z5253 u15 15) u79 79),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u103 Z2029 103),Z6360,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R Z2862 u64 64),Z7003,(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),(R Z4670 u106 106),(R Z7733 u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1357,Z5480,Z1357,Z1357⟩,⟨(R u60 Z2252 60),Z6510,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7217,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u16 Z578 16),(R (R Z4887 u106 106) u126 126),(R (R Z7816 u64 64) u104 104),(R u16 Z578 16)⟩,⟨(R u93 Z1490 93),(R (R Z5712 u96 96) u100 100),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u16 Z2444 16),Z6722,(R u16 Z2444 16),(R u16 Z2444 16)⟩,⟨Z3471,Z7364,Z3471,Z3471⟩⟩⟩,⟨⟨⟨Z88,Z3820,(R (R Z7577 u64 64) u88 88),Z88⟩,⟨(R u20 Z993 20),(R Z5148 u100 100),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1834,(R Z6072 u104 104),Z1834,Z1834⟩,⟨Z2748,(R Z6861 u104 104),Z2748,Z2748⟩⟩,⟨⟨Z289,(R (R (R Z4226 u15 15) u79 79) u106 106),(R Z7670 u88 88),Z289⟩,⟨Z1200,(R (R (R Z5273 u15 15) u79 79) u100 100),Z1200,Z1200⟩,⟨(R u109 Z2121 109),(R Z6400 u64 64),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u113 Z2928 113),Z7039,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z475,(R (R Z4771 u15 15) u79 79),Z7751,Z475⟩,⟨Z1402,Z5577,Z1402,Z1402⟩,⟨(R (R (R Z2294 u100 100) u106 106) u124 124),Z6560,(R (R (R Z2294 u100 100) u106 106) u124 124),(R (R (R Z2294 u100 100) u106 106) u124 124)⟩,⟨Z3246,Z7259,Z3246,Z3246⟩⟩,⟨⟨Z607,(R (R Z4931 u15 15) u79 79),(R Z7842 u64 64),Z607⟩,⟨(R u29 Z1507 29),(R (R Z5754 u100 100) u106 106),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2509 113),Z6768,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3566,(R Z7489 u88 88),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3864,Z7599,(R u65 Z126 65)⟩,⟨(R u20 Z1009 20),(R (R (R Z5215 u15 15) u79 79) u106 106),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1937,Z6182,Z1937,Z1937⟩,⟨(R Z2785 u126 126),(R Z6893 u104 104),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z329,Z4334,Z7691,Z329⟩,⟨Z1217,(R (R (R Z5301 u15 15) u79 79) u126 126),Z1217,Z1217⟩,⟨Z2198,Z6436,Z2198,Z2198⟩,⟨(R u60 Z3005 60),(R Z7107 u88 88),(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨Z512,(R Z4806 u106 106),(R Z7772 u104 104),Z512⟩,⟨(R u60 Z1423 60),(R Z5612 u100 100),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u109 Z2321 109),(R Z6608 u104 104),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3319,Z7307,Z3319,Z3319⟩⟩,⟨⟨(R Z718 u80 80),(R (R Z5005 u96 96) u106 106),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1592 93),(R Z5838 u106 106),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2529 49),Z6803,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3637,(R Z7509 u88 88),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3707,Z7534,(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z5067 u15 15) u79 79),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1760 u100 100) u106 106),Z5992,(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨(R u49 Z2590 49),Z6830,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u1 Z207 1),(R Z4006 u96 96),(R Z7638 u88 88),(R u1 Z207 1)⟩,⟨Z1119,(R (R Z5238 u15 15) u79 79),Z1119,Z1119⟩,⟨(R Z1976 u104 104),Z6258,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2835,(R Z6979 u88 88),Z2835,Z2835⟩⟩,⟨⟨Z365,(R (R Z4562 u100 100) u106 106),Z7713,Z365⟩,⟨Z1333,(R (R Z5457 u96 96) u106 106),Z1333,Z1333⟩,⟨Z2238,(R Z6484 u88 88),Z2238,Z2238⟩,⟨(R u60 Z3061 60),Z7152,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u16 Z566 16),(R (R Z4852 u96 96) u106 106),(R Z7801 u104 104),(R u16 Z566 16)⟩,⟨(R u29 Z1471 29),Z5675,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R (R Z2381 u106 106) u126 126),Z6668,(R (R Z2381 u106 106) u126 126),(R (R Z2381 u106 106) u126 126)⟩,⟨Z3386,Z7344,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3763,Z7554,(R u1 Z45 1)⟩,⟨(R u20 Z941 20),(R Z5127 u96 96),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1822,Z6034,Z1822,Z1822⟩,⟨(R u60 (R u20 Z2648 20) 60),Z6849,(R u60 (R u20 Z2648 20) 60),(R u60 (R u20 Z2648 20) 60)⟩⟩,⟨⟨Z271,(R (R Z4200 u15 15) u79 79),(R Z7658 u88 88),Z271⟩,⟨Z1154,(R (R (R (R Z5258 u15 15) u79 79) u96 96) u100 100),Z1154,Z1154⟩,⟨Z2044,Z6368,Z2044,Z2044⟩,⟨Z2867,(R Z7011 u104 104),Z2867,Z2867⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4734 u15 15) u79 79),Z7738,(R u1 Z408 1)⟩,⟨Z1368,Z5499,Z1368,Z1368⟩,⟨(R u60 Z2256 60),(R Z6532 u64 64),(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨(R Z3179 u64 64),(R Z7235 u88 88),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u16 Z582 16),(R (R Z4904 u15 15) u79 79),Z7821,(R u16 Z582 16)⟩,⟨(R u93 Z1494 93),(R (R Z5723 u96 96) u126 126),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2473,(R Z6736 u88 88),Z2473,Z2473⟩,⟨Z3500,(R Z7371 u104 104),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3825,Z7582,(R u1 Z92 1)⟩,⟨(R u20 Z997 20),(R Z5172 u106 106),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1838,Z6084,Z1838,Z1838⟩,⟨Z2757,Z6866,Z2757,Z2757⟩⟩,⟨⟨Z293,(R (R Z4232 u15 15) u79 79),(R Z7674 u88 88),Z293⟩,⟨Z1205,(R (R Z5279 u15 15) u79 79),Z1205,Z1205⟩,⟨Z2150,Z6408,Z2150,Z2150⟩,⟨Z2942,(R Z7083 u88 88),Z2942,Z2942⟩⟩,⟨⟨Z486,(R (R Z4775 u15 15) u79 79),Z7756,Z486⟩,⟨Z1408,Z5589,Z1408,Z1408⟩,⟨(R u45 Z2302 45),Z6564,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3260,(R Z7266 u104 104),Z3260,Z3260⟩⟩,⟨⟨(R Z614 u80 80),(R (R Z4936 u15 15) u79 79),(R Z7848 u64 64),(R Z614 u80 80)⟩,⟨(R u93 Z1531 93),(R Z5774 u100 100),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2513 113),Z6773,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3589,(R Z7493 u104 104),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3874,(R Z7606 u104 104),(R u65 Z130 65)⟩,⟨(R u29 Z1044 29),(R (R (R Z5220 u15 15) u79 79) u126 126),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1946,Z6192,Z1946,Z1946⟩,⟨(R Z2810 u39 39),Z6925,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u103 Z336 103),(R Z4378 u96 96),(R Z7696 u64 64),(R u103 Z336 103)⟩,⟨Z1221,(R (R Z5306 u15 15) u79 79),Z1221,Z1221⟩,⟨Z2209,(R Z6450 u88 88),Z2209,Z2209⟩,⟨Z3037,(R Z7115 u88 88),Z3037,Z3037⟩⟩,⟨⟨(R Z534 u15 15),(R Z4811 u126 126),Z7776,(R Z534 u15 15)⟩,⟨(R u20 Z1427 20),(R Z5632 u106 106),(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R u109 Z2325 109),(R Z6616 u104 104),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3326,Z7311,Z3326,Z3326⟩⟩,⟨⟨Z722,(R (R Z5014 u100 100) u106 106),Z722,Z722⟩,⟨(R u16 Z1623 16),Z5856,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u113 Z2550 113),Z6808,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3644,Z7513,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3716,(R Z7539 u104 104),(R u65 Z28 65)⟩,⟨Z883,(R (R Z5072 u15 15) u79 79),Z883,Z883⟩,⟨Z1765,(R Z6000 u104 104),Z1765,Z1765⟩,⟨(R u113 Z2604 113),Z6836,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4036,(R Z7643 u88 88),(R u65 Z232 65)⟩,⟨Z1131,(R (R Z5243 u15 15) u79 79),Z1131,Z1131⟩,⟨(R u103 Z2021 103),(R Z6292 u64 64),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2844,Z6987,Z2844,Z2844⟩⟩,⟨⟨Z369,(R Z4572 u100 100),Z7720,Z369⟩,⟨Z1344,(R (R Z5462 u96 96) u126 126),Z1344,Z1344⟩,⟨Z2242,(R (R Z6492 u64 64) u88 88),Z2242,Z2242⟩,⟨(R u60 Z3068 60),Z7183,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R u16 Z570 16),(R Z4859 u100 100),(R Z7805 u104 104),(R u16 Z570 16)⟩,⟨(R u29 Z1477 29),(R Z5692 u106 106),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2394 45),Z6680,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3422,Z7353,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3769,(R Z7565 u64 64),(R u65 Z65 65)⟩,⟨(R Z983 u84 84),(R (R Z5138 u96 96) u100 100),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1826,Z6052,Z1826,Z1826⟩,⟨(R (R (R Z2678 u84 84) u100 100) u124 124),Z6853,(R (R (R Z2678 u84 84) u100 100) u124 124),(R (R (R Z2678 u84 84) u100 100) u124 124)⟩⟩,⟨⟨Z277,(R (R (R Z4211 u15 15) u79 79) u96 96),(R (R Z7662 u88 88) u104 104),Z277⟩,⟨Z1167,(R (R (R Z5263 u15 15) u79 79) u96 96),Z1167,Z1167⟩,⟨Z2048,Z6378,Z2048,Z2048⟩,⟨(R Z2887 u104 104),Z7017,(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨(R u65 Z446 65),Z4747,(R Z7742 u104 104),(R u65 Z446 65)⟩,⟨Z1382,(R Z5537 u96 96),Z1382,Z1382⟩,⟨(R u60 Z2261 60),(R Z6540 u104 104),(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨Z3183,(R Z7247 u64 64),Z3183,Z3183⟩⟩,⟨⟨Z593,(R (R Z4922 u15 15) u79 79),Z7830,Z593⟩,⟨(R u93 Z1498 93),(R (R (R Z5736 u96 96) u106 106) u126 126),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R (R Z2485 u80 80) u104 104),Z6745,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3508,Z7377,Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3830,(R Z7589 u104 104),(R u1 Z102 1)⟩,⟨(R u20 Z1001 20),(R Z5181 u126 126),(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6114,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2772,Z6871,Z2772,Z2772⟩⟩,⟨⟨Z297,(R (R Z4240 u15 15) u79 79),(R Z7678 u88 88),Z297⟩,⟨Z1209,(R (R Z5284 u15 15) u79 79),Z1209,Z1209⟩,⟨Z2156,(R Z6418 u104 104),Z2156,Z2156⟩,⟨(R u60 Z2962 60),(R Z7087 u104 104),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z497,(R (R Z4780 u15 15) u79 79),Z7761,Z497⟩,⟨Z1412,(R Z5599 u96 96),Z1412,Z1412⟩,⟨(R u109 Z2313 109),(R Z6572 u104 104),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R (R Z3311 u124 124) u126 126),Z7273,(R (R Z3311 u124 124) u126 126),(R (R Z3311 u124 124) u126 126)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4979,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1553,(R Z5782 u100 100),Z1553,Z1553⟩,⟨(R u113 Z2517 113),Z6793,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3616,Z7499,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3878,Z7612,(R u20 Z161 20)⟩,⟨(R u93 Z1082 93),(R (R (R Z5224 u15 15) u79 79) u96 96),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1950,Z6210,Z1950,Z1950⟩,⟨Z2818,Z6950,Z2818,Z2818⟩⟩,⟨⟨Z353,(R Z4442 u106 106),Z7700,Z353⟩,⟨(R u93 Z1287 93),(R Z5420 u96 96),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2219,(R Z6458 u88 88),Z2219,Z2219⟩,⟨Z3043,Z7130,Z3043,Z3043⟩⟩,⟨⟨Z542,Z4826,Z7782,Z542⟩,⟨(R u60 (R u20 Z1431 20) 60),(R Z5645 u126 126),(R u60 (R u20 Z1431 20) 60),(R u60 (R u20 Z1431 20) 60)⟩,⟨(R u45 Z2330 45),(R Z6624 u104 104),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3337,Z7318,Z3337,Z3337⟩⟩,⟨⟨(R u16 Z791 16),(R Z5022 u106 106),(R u16 Z791 16),(R u16 Z791 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5958,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2554 113),Z6812,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3651,Z7517,Z3651,Z3651⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34880 ok34880)
