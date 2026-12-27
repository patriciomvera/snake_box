import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s32079 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309861) (lf 9076626827968315326484) (lf 57349)) (node (lf 303139) (lf 1135024766928781398) (lf 303139) (lf 303139)) (node (lf 12819292335) (lf 810734799580200990) (lf 12819292335) (lf 12819292335)) (node (lf 15101321375) (lf 16845488142) (lf 15101321375) (lf 15101321375))) (node (node (lf 40133852274697) (lf 3244369) (lf 130855172161606) (lf 40133852274697)) (node (lf 11068532857727317475340) (lf 1008900880973791248) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 5436416069) (lf 112157702848552) (lf 5436416069) (lf 5436416069)) (node (lf 16040911015) (lf 1130512369261789222) (lf 16040911015) (lf 16040911015))) (node (node (lf 783713206178758790) (lf 734172511369134104) (lf 9003074058645175894072) (lf 783713206178758790)) (node (lf 134702859493557) (lf 6420241640352802766872) (lf 134702859493557) (lf 134702859493557)) (node (lf 44535523106831) (lf 11677581358) (lf 44535523106831) (lf 44535523106831)) (node (lf 62129856913489) (lf 6789077433839769534472) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 118209782145171) (lf 13087146024) (lf 118209782145171) (lf 118209782145171)) (node (lf 106115288719541) (lf 8264916049926136627228) (lf 106115288719541) (lf 106115288719541)) (node (lf 122609976533143) (lf 138551887888456) (lf 122609976533143) (lf 122609976533143)) (node (lf 9445872513900345131196) (lf 135249326424076) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 1089541) (lf 3506477) (lf 6789140491931134230550) (lf 1089541)) (node (lf 125906229436549) (lf 702645106632753168) (lf 125906229436549) (lf 125906229436549)) (node (lf 17248559293) (lf 109961766567966) (lf 17248559293) (lf 17248559293)) (node (lf 1876163) (lf 738672804676984854) (lf 1876163) (lf 1876163))) (node (node (lf 1006739467) (lf 3195235) (lf 134156391448686) (lf 1006739467)) (node (lf 25841409253391) (lf 918839882200645648) (lf 25841409253391) (lf 25841409253391)) (node (lf 128107132035269) (lf 95669054717996) (lf 128107132035269) (lf 128107132035269)) (node (lf 128108541542600) (lf 1071957876786708536) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 14161207443) (lf 10201096216) (lf 9076843028238220197958) (lf 14161207443)) (node (lf 65424767508519) (lf 98966247473176) (lf 65424767508519) (lf 65424767508519)) (node (lf 62127843434513) (lf 112162266251316) (lf 62127843434513) (lf 62127843434513)) (node (lf 9224480056519836713138) (lf 6789140484234552836104) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1677910025) (lf 11678277678) (lf 1677910025) (lf 1677910025)) (node (lf 94905178124558540946620442) (lf 8265006121918684200988) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 598041) (lf 123152819290190) (lf 598041) (lf 598041)) (node (lf 3260675) (lf 1153049057351761932) (lf 3260675) (lf 3260675)))) (node (node (node (lf 11074117765) (lf 3350935) (lf 114360215797796) (lf 11074117765)) (node (lf 1035923583015338118) (lf 774704900767711248) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 11953940561512599404548) (lf 1134993975838375966) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7852630117) (lf 13154607172) (lf 7852630117) (lf 7852630117))) (node (node (lf 42334217707533) (lf 3457393) (lf 7305793448880598712356) (lf 42334217707533)) (node (lf 1425580) (lf 7516831760) (lf 1425580) (lf 1425580)) (node (lf 1053954476615417994) (lf 900814490990870572) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 68727060930605) (lf 1044949473161969744) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 10537345173) (lf 85767142006812) (lf 10537345173) (lf 10537345173)) (node (lf 135801968418967) (lf 1134990677303214104) (lf 135801968418967) (lf 135801968418967)) (node (lf 15034097864) (lf 918834387058524214) (lf 15034097864) (lf 15034097864)) (node (lf 135805995245751) (lf 8707691939896383438856) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 101165338624136) (lf 963875879145463872) (lf 101165338624136) (lf 101165338624136)) (node (lf 9224227824150015983770) (lf 117658213859356) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1826971) (lf 698140414741495816) (lf 1826971) (lf 1826971)) (node (lf 3244301) (lf 135249460641806) (lf 3244301) (lf 3244301)))) (node (node (node (lf 9597689991) (lf 3227975) (lf 114361557975096) (lf 9597689991)) (node (lf 3154485291) (lf 1134993975837704208) (lf 3154485291) (lf 3154485291)) (node (lf 1035945575462789314) (lf 100060793061416) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1892455) (lf 2097307) (lf 1892455) (lf 1892455))) (node (node (lf 17043571204107) (lf 107212987154448) (lf 1153049059096592422) (lf 17043571204107)) (node (lf 31339638464533) (lf 8264843990133075312664) (lf 31339638464533) (lf 31339638464533)) (node (lf 114912724082829) (lf 123156845821996) (lf 114912724082829) (lf 114912724082829)) (node (lf 1135037413930401964) (lf 1130538762373087342) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 47832447049751) (lf 918823944785068062) (lf 47832447049751) (lf 47832447049751)) (node (lf 35737953558553) (lf 7526983236581629083676) (lf 35737953558553) (lf 35737953558553)) (node (lf 120960373522580) (lf 105560633098304) (lf 120960373522580) (lf 120960373522580)) (node (lf 860217) (lf 1153049057083326472) (lf 860217) (lf 860217))) (node (node (lf 990895282651873428) (lf 112163273179212) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12685058221) (lf 6641602572536254922782) (lf 12685058221) (lf 12685058221)) (node (lf 16980386013) (lf 1071941932593037320) (lf 16980386013) (lf 16980386013)) (node (lf 3424537) (lf 8781695092272004923406) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1204357) (lf 3227943) (lf 90170020102166) (lf 1204357)) (node (lf 1351843) (lf 15033172003) (lf 1351843) (lf 1351843)) (node (lf 1581121) (lf 7084369466302363254814) (lf 1581121) (lf 1581121)) (node (lf 141302345490641) (lf 1130512367651176462) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 79791760605869319544422404) (lf 3391835) (lf 129756331606096) (lf 79791760605869319544422404)) (node (lf 11611234445) (lf 819750793317302288) (lf 11611234445) (lf 11611234445)) (node (lf 4899512329) (lf 123151745400872) (lf 4899512329) (lf 4899512329)) (node (lf 9076870068535266164902) (lf 1071947981182058534) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 44531361882121) (lf 810731500307120152) (lf 7674737355146901635140) (lf 44531361882121)) (node (lf 134702859460773) (lf 8264916047727113371672) (lf 134702859460773) (lf 134702859460773)) (node (lf 100948774286038799349235726) (lf 11677859886) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1657386792662138960) (lf 90169080578056) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 118209782145159) (lf 1597480) (lf 118209782145159) (lf 118209782145159)) (node (lf 864792845495992472) (lf 7527082315773431414812) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1108007568553951382) (lf 13690847308) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 141304224555201) (lf 8707691942095406694412) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 4630585349) (lf 3506479) (lf 7305739397988488773654) (lf 4630585349)) (node (lf 1026919682161262724) (lf 783709901133381648) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 581699) (lf 9298077834343338311710) (lf 581699) (lf 581699)) (node (lf 1892547) (lf 747682760361295894) (lf 1892547) (lf 1892547))) (node (node (lf 11476787339) (lf 3211625) (lf 17181884534) (lf 11476787339)) (node (lf 11745452199) (lf 12885426192) (lf 11745452199) (lf 11745452199)) (node (lf 1044949476249747652) (lf 9297969755648862617644) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16040960235) (lf 140749837656120) (lf 16040960235) (lf 16040960235))) (node (node (lf 29139004497941) (lf 89620666974236) (lf 1153049061915164752) (lf 29139004497941)) (node (lf 93696104730989123407855638) (lf 7527136356769936703512) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53331750395921) (lf 8265105214304626065460) (lf 53331750395921) (lf 53331750395921)) (node (lf 7852564533) (lf 9076536749378697986056) (lf 7852564533) (lf 7852564533))) (node (node (lf 3825410069) (lf 1008913530995081268) (lf 3825410069) (lf 3825410069)) (node (lf 1548443) (lf 9298059818845317169180) (lf 1548443) (lf 1548443)) (node (lf 1007709) (lf 917582) (lf 1007709) (lf 1007709)) (node (lf 3416479) (lf 7674521152677973508110) (lf 3416479) (lf 3416479)))) (node (node (node (lf 13221798021) (lf 3473729) (lf 134151425392676) (lf 13221798021)) (node (lf 22542605918217) (lf 918820090991050768) (lf 22542605918217) (lf 22542605918217)) (node (lf 15369576645) (lf 1008900880973791272) (lf 15369576645) (lf 15369576645)) (node (lf 7852564517) (lf 13959913552) (lf 7852564517) (lf 7852564517))) (node (node (lf 112710479093899) (lf 3424633) (lf 8707908128071660404772) (lf 112710479093899)) (node (lf 1466419) (lf 123152819290128) (lf 1466419) (lf 1466419)) (node (lf 59928820162629) (lf 7896125292435443646508) (lf 59928820162629) (lf 59928820162629)) (node (lf 110016382146554406048989228) (lf 1130533264412213352) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 10537312389) (lf 89620667564060) (lf 10537312389) (lf 10537312389)) (node (lf 7010591510958326464662) (lf 9298122867041077215256) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1728659) (lf 1008906379606097974) (lf 1728659) (lf 1728659)) (node (lf 135805928128694) (lf 7674728314962298044424) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 1302683) (lf 12885450816) (lf 1302683) (lf 1302683)) (node (lf 4362575901) (lf 10469900316) (lf 4362575901) (lf 4362575901)) (node (lf 2056395) (lf 747682759421771784) (lf 2056395) (lf 2056395)) (node (lf 3408145) (lf 8560036925811680657422) (lf 3408145) (lf 3408145)))) (node (node (node (lf 10134610055) (lf 3244363) (lf 134152767569976) (lf 10134610055)) (node (lf 11611234443) (lf 98959536488464) (lf 11611234443) (lf 11611234443)) (node (lf 1035945575395639430) (lf 900825483422728232) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7986864231) (lf 828752501791981604) (lf 7986864231) (lf 7986864231))) (node (node (lf 43433863553039) (lf 5235040272) (lf 1153029269094957112) (lf 43433863553039)) (node (lf 93089501971846011145191444) (lf 711652309242986520) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 114912724033677) (lf 819750794927980590) (lf 114912724033677) (lf 114912724033677)) (node (lf 62129856897103) (lf 8559919828922833928200) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 84023517546408279848181766) (lf 89620801781790) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 3825655833) (lf 9297870667660967264284) (lf 3825655833) (lf 3825655833)) (node (lf 134155184144532) (lf 117660629778496) (lf 134155184144532) (lf 134155184144532)) (node (lf 2072827) (lf 81373255860236) (lf 2072827) (lf 2072827))) (node (node (lf 10551816850382935736334) (lf 13691805772) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 16980091053) (lf 774706002561171486) (lf 16980091053) (lf 16980091053)) (node (lf 1810589) (lf 1107970729612066824) (lf 1810589) (lf 1810589)) (node (lf 3473693) (lf 1153052356020912142) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1204359) (lf 3375401) (lf 108861718052886) (lf 1204359)) (node (lf 1351717) (lf 138546787516483) (lf 1351717) (lf 1351717)) (node (lf 175926223028284) (lf 7527136360068471586846) (lf 175926223028284) (lf 175926223028284)) (node (lf 140752589668572) (lf 1107970730014720014) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 110511187370117) (lf 3318163) (lf 129757942218856) (lf 110511187370117)) (node (lf 15906218149) (lf 864790088797028368) (lf 15906218149) (lf 15906218149)) (node (lf 57729796874249) (lf 117655261069352) (lf 57729796874249) (lf 57729796874249)) (node (lf 7047258185) (lf 140748629696550) (lf 7047258185) (lf 7047258185))) (node (node (lf 1225023080250851336) (lf 918817891968114712) (lf 8560226106682844512324) (lf 1225023080250851336)) (node (lf 9002857885867424759972) (lf 8264925054926368129048) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 53331750412365) (lf 100067638165556) (lf 53331750412365) (lf 53331750412365)) (node (lf 7852679219) (lf 108860778528776) (lf 7852679219) (lf 7852679219))) (node (node (lf 7896026202252887867526) (lf 918828892922937388) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 105565532897432) (lf 9297969746852769595420) (lf 105565532897432) (lf 105565532897432)) (node (lf 794711) (lf 1008918474234003532) (lf 794711) (lf 794711)) (node (lf 141304157438144) (lf 8560172032700990390284) (lf 141304157438144) (lf 141304157438144)))) (node (node (node (lf 2483200005) (lf 3391797) (lf 7305793441184017317910) (lf 2483200005)) (node (lf 88858040197222780681601030) (lf 918817891967762448) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1630403) (lf 86868935426078) (lf 1630403) (lf 1630403)) (node (lf 1925283) (lf 1071941933532561430) (lf 1925283) (lf 1925283))) (node (node (lf 1155085) (lf 3309933) (lf 8707610890496253411364) (lf 1155085)) (node (lf 11745419407) (lf 1135017065582231568) (lf 11745419407) (lf 11745419407)) (node (lf 1044949476249747592) (lf 8264961094718503436332) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 16040943787) (lf 1130531062973005892) (lf 16040943787) (lf 16040943787))) (node (node (lf 86321931657363) (lf 819744752848519196) (lf 1153055660595642472) (lf 86321931657363)) (node (lf 105015777091751) (lf 109961363914776) (lf 105015777091751) (lf 105015777091751)) (node (lf 62127843385361) (lf 123157382692916) (lf 62127843385361) (lf 62127843385361)) (node (lf 16980549861) (lf 7674593206973476683784) (lf 16980549861) (lf 16980549861))) (node (node (lf 101715094462613) (lf 1008913531129298998) (lf 101715094462613) (lf 101715094462613)) (node (lf 1564827) (lf 8265060165114212745244) (lf 1564827) (lf 1564827)) (node (lf 1827037) (lf 123159664394326) (lf 1827037) (lf 1827037)) (node (lf 3547567) (lf 91268994875406) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2617319431) (lf 3178821) (lf 108862791794726) (lf 2617319431)) (node (lf 57727112241161) (lf 10469212176) (lf 57727112241161) (lf 57727112241161)) (node (lf 8412634141899923931268) (lf 11677319208) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638241477) (lf 16846258284) (lf 15638241477) (lf 15638241477))) (node (node (lf 112711552835717) (lf 3375485) (lf 8560118003799113007142) (lf 112711552835717)) (node (lf 12148170899) (lf 917520) (lf 12148170899) (lf 12148170899)) (node (lf 100344827939109294114947140) (lf 94565516820524) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 130307900154029) (lf 1108013062084804712) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1237015) (lf 1134992876326379548) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651826838) (lf 123155503644696) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16443400389) (lf 138550679928886) (lf 16443400389) (lf 16443400389)) (node (lf 974965) (lf 7674737322161552801800) (lf 974965) (lf 974965))) (node (node (lf 10478020865789331144716) (lf 13422362691) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 8389107765) (lf 819741997224230942) (lf 8389107765) (lf 8389107765)) (node (lf 6510321741) (lf 1130511267736879112) (lf 6510321741) (lf 6510321741)) (node (lf 3522833) (lf 9002839848374808018958) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13355901063) (lf 3490125) (lf 114362363281476) (lf 13355901063)) (node (lf 15771984011) (lf 5234819088) (lf 15771984011) (lf 15771984011)) (node (lf 57729259987013) (lf 12885426216) (lf 57729259987013) (lf 57729259987013)) (node (lf 7986798631) (lf 1071946881670430756) (lf 7986798631) (lf 7986798631))) (node (node (lf 81605370723237347941498886) (lf 7516741648) (lf 8707800052675719594040) (lf 81605370723237347941498886)) (node (lf 101716973740197) (lf 86871619387416) (lf 101716973740197) (lf 101716973740197)) (node (lf 130305886822541) (lf 8265006131814288850990) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040935654) (lf 6124958618387998687240) (lf 16040935654) (lf 16040935654))) (node (node (lf 87421443301511) (lf 10603749406) (lf 87421443301511) (lf 87421443301511)) (node (lf 31339638497305) (lf 900805692213231644) (lf 31339638497305) (lf 31339638497305)) (node (lf 7986667591) (lf 138551351017536) (lf 7986667591) (lf 7986667591)) (node (lf 14020088513050675347516) (lf 101164465455116) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 86441664369572064459407374) (lf 10939662414) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4362592303) (lf 9297933719155262193694) (lf 4362592303) (lf 4362592303)) (node (lf 1826911) (lf 10403020812) (lf 1826911) (lf 1826911)) (node (lf 3408159) (lf 90169885884436) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1335435) (lf 3326251) (lf 130851950936086) (lf 1335435)) (node (lf 88255274414891845003001860) (lf 1597552) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 141300197744825) (lf 9298023791147809767454) (lf 141300197744825) (lf 141300197744825)) (node (lf 106994141370981130044981282) (lf 1044920335634071572) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 900803497552822404) (lf 3490145) (lf 17181769832) (lf 900803497552822404)) (node (lf 130303739076749) (lf 12080021520) (lf 130303739076749) (lf 130303739076749)) (node (lf 110514274869385) (lf 15033172008) (lf 110514274869385) (lf 110514274869385)) (node (lf 7047028777) (lf 1130517868027969592) (lf 7047028777) (lf 7047028777))) (node (node (lf 10134659219) (lf 963853888912908312) (lf 1153049061109858372) (lf 10134659219)) (node (lf 9002857885867424645268) (lf 7084360455804573614104) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 62127843434569) (lf 900818889037381684) (lf 62127843434569) (lf 62127843434569)) (node (lf 16443662515) (lf 130851011411976) (lf 16443662515) (lf 16443662515))) (node (node (lf 13745439023113) (lf 13087637548) (lf 13745439023113) (lf 13745439023113)) (node (lf 516147) (lf 9297978754052024352796) (lf 516147) (lf 516147)) (node (lf 712729) (lf 138552156323916) (lf 712729) (lf 712729)) (node (lf 3187075) (lf 8707908114877520871436) (lf 3187075) (lf 3187075)))) (node (node (node (lf 10000343173) (lf 3424567) (lf 91270471270436) (lf 10000343173)) (node (lf 100617059360903) (lf 83570400100368) (lf 100617059360903) (lf 100617059360903)) (node (lf 11953940561512800755778) (lf 117658348077086) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 1876069) (lf 11141341222) (lf 1876069) (lf 1876069))) (node (node (lf 42333143932939) (lf 3285391) (lf 8560118002699601379364) (lf 42333143932939)) (node (lf 16040452239) (lf 1135019264605519888) (lf 16040452239) (lf 16040452239)) (node (lf 99740291179273090748661770) (lf 7896071249239915102252) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 68727060930667) (lf 1071965573368102982) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 10537312403) (lf 918823944650850332) (lf 1153056760509939822) (lf 10537312403)) (node (lf 135802102669479) (lf 112160387203096) (lf 135802102669479) (lf 135802102669479)) (node (lf 101553901350691461298454544) (lf 8265006136212335362102) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1135041812513980596) (lf 1153012773199069192) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 84122707067016) (lf 13087719478) (lf 84122707067016) (lf 84122707067016)) (node (lf 2056371) (lf 85769423798300) (lf 2056371) (lf 2056371)) (node (lf 1810587) (lf 15033303136) (lf 1810587) (lf 1810587)) (node (lf 3293449) (lf 127552879132686) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4764852231) (lf 3293509) (lf 135251071254566) (lf 4764852231)) (node (lf 57728185999369) (lf 900806791724777488) (lf 57728185999369) (lf 57728185999369)) (node (lf 98531217821732469624815622) (lf 1008905279020367912) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906676901) (lf 16509747227) (lf 15906676901) (lf 15906676901))) (node (node (lf 918828891447050372) (lf 3473789) (lf 8560181054193896308774) (lf 918828891447050372)) (node (lf 8929043885775664726162) (lf 6420169582758764707864) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 100344827939107644646129676) (lf 963864885774172204) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 139104127393965) (lf 140754334613612) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 47830836387863) (lf 13087506460) (lf 47830836387863) (lf 47830836387863)) (node (lf 31339772813353) (lf 711654505716105244) (lf 31339772813353) (lf 31339772813353)) (node (lf 14832672917) (lf 7896125303430559924288) (lf 14832672917) (lf 14832672917)) (node (lf 974905) (lf 8560226073697495678984) (lf 974905) (lf 974905))) (node (node (lf 103914386137229) (lf 963882483530252364) (lf 103914386137229) (lf 103914386137229)) (node (lf 12953559221) (lf 963857187447570462) (lf 12953559221) (lf 12953559221)) (node (lf 6241755165) (lf 1130517864806744072) (lf 6241755165) (lf 6241755165)) (node (lf 3211543) (lf 7674737325460087685134) (lf 3211543) (lf 3211543)))) (node (node (node (lf 13745036271623) (lf 3457359) (lf 17181474884) (lf 13745036271623)) (node (lf 59927477723173) (lf 864785690750451728) (lf 59927477723173) (lf 59927477723173)) (node (lf 44535120453641) (lf 13422362664) (lf 44535120453641) (lf 44535120453641)) (node (lf 15638257863) (lf 140748495478820) (lf 15638257863) (lf 15638257863))) (node (node (lf 86871016292486) (lf 286736) (lf 9003056044246666379320) (lf 86871016292486)) (node (lf 134702322573477) (lf 918817891967893528) (lf 134702322573477) (lf 134702322573477)) (node (lf 8707854109071898132620) (lf 112161863598126) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16040902830) (lf 1153002877594271752) (lf 16040902830) (lf 16040902830))) (node (node (lf 118207768879239) (lf 98966985670696) (lf 118207768879239) (lf 118207768879239)) (node (lf 4362543145) (lf 10469310492) (lf 4362543145) (lf 4362543145)) (node (lf 135804116164807) (lf 8265105225299742343240) (lf 135804116164807) (lf 135804116164807)) (node (lf 141304224719085) (lf 127552744914956) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 999886538786652302) (lf 1335374) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4228243487) (lf 8264925058224903012382) (lf 4228243487) (lf 4228243487)) (node (lf 6376054863) (lf 1130533258238197772) (lf 6376054863) (lf 6376054863)) (node (lf 3522847) (lf 129752305074196) (lf 3522847) (lf 3522847)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3326245) (lf 1153022669609173012) (lf 77978150488493595035746308)) (node (lf 319523) (lf 14362001475) (lf 319523) (lf 319523)) (node (lf 12819292319) (lf 810734801861902366) (lf 12819292319) (lf 12819292319)) (node (lf 14967038111) (lf 738675560569667598) (lf 14967038111) (lf 14967038111))) (node (node (lf 40134926016521) (lf 3211609) (lf 135253218738246) (lf 40134926016521)) (node (lf 11068532865973856059404) (lf 94565516541968) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 57729796874309) (lf 1135019264605519912) (lf 57729796874309) (lf 57729796874309)) (node (lf 16577781959) (lf 1044926383417786406) (lf 16577781959) (lf 16577781959))) (node (node (lf 9346855575561) (lf 711652308504789016) (lf 1153051259327840312) (lf 9346855575561)) (node (lf 101716973625493) (lf 7527046284777389129752) (lf 101716973625493) (lf 101716973625493)) (node (lf 61028331806735) (lf 117659421818926) (lf 61028331806735) (lf 61028331806735)) (node (lf 62129722695761) (lf 7231799291609604079624) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 100615985488007) (lf 138549404860456) (lf 100615985488007) (lf 100615985488007)) (node (lf 101717107974297) (lf 9297933718055750565916) (lf 101717107974297) (lf 101717107974297)) (node (lf 135804116066455) (lf 1008918473160114252) (lf 135804116066455) (lf 135804116066455)) (node (lf 9445872513900345000124) (lf 17181016076) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 872488965) (lf 3522861) (lf 8560027923010472411158) (lf 872488965)) (node (lf 810742502000967812) (lf 711652306021711888) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 17248559289) (lf 918821190637289502) (lf 17248559289) (lf 17248559289)) (node (lf 1876131) (lf 738675561106538518) (lf 1876131) (lf 1876131))) (node (node (lf 9597722763) (lf 3228003) (lf 135255903092846) (lf 9597722763)) (node (lf 61027123585063) (lf 105558351282192) (lf 61027123585063) (lf 61027123585063)) (node (lf 114912455598217) (lf 810742496161595436) (lf 114912455598217) (lf 114912455598217)) (node (lf 15638249672) (lf 1130534360702631992) (lf 15638249672) (lf 15638249672))) (node (node (lf 7748434236364146507923) (lf 13087473688) (lf 1153049061244076102) (lf 7748434236364146507923)) (node (lf 65424767508503) (lf 7084369463003828371480) (lf 65424767508503) (lf 65424767508503)) (node (lf 62127843418185) (lf 963869282075787316) (lf 62127843418185) (lf 62127843418185)) (node (lf 2007157) (lf 7305649318299359805448) (lf 2007157) (lf 2007157))) (node (node (lf 3825410071) (lf 11677491246) (lf 3825410071) (lf 3825410071)) (node (lf 1564861) (lf 9298023790048298139676) (lf 1564861) (lf 1564861)) (node (lf 1549291054145536024) (lf 1135030259721961550) (lf 1549291054145536024) (lf 1549291054145536024)) (node (lf 3293443) (lf 82472901722126) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13221601413) (lf 3375425) (lf 127554355527716) (lf 13221601413)) (node (lf 1035927981061849222) (lf 810733698323546128) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 13758963909) (lf 10604118046) (lf 13758963909) (lf 13758963909)) (node (lf 7315693637) (lf 16845930564) (lf 7315693637) (lf 7315693637))) (node (node (lf 42334217805837) (lf 3482023) (lf 8560172045895129923620) (lf 42334217805837)) (node (lf 12886327468) (lf 138546787237904) (lf 12886327468) (lf 12886327468)) (node (lf 1679437) (lf 9298059827641410191404) (lf 1679437) (lf 1679437)) (node (lf 62129722466349) (lf 1130531063778312272) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 99516071190661) (lf 107212853329948) (lf 99516071190661) (lf 99516071190661)) (node (lf 105015642742935) (lf 10201186328) (lf 105015642742935) (lf 105015642742935)) (node (lf 1728595) (lf 112162400469046) (lf 1728595) (lf 1728595)) (node (lf 135805189939383) (lf 9076626821371245559816) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 237595) (lf 105564055928896) (lf 237595) (lf 237595)) (node (lf 1548349) (lf 1008892085954936860) (lf 1548349) (lf 1548349)) (node (lf 1728715) (lf 10402988040) (lf 1728715) (lf 1728715)) (node (lf 3293453) (lf 17181032462) (lf 3293453) (lf 3293453)))) (node (node (node (lf 10134560903) (lf 3260743) (lf 127555697705016) (lf 10134560903)) (node (lf 7181017131) (lf 10603446288) (lf 7181017131) (lf 7181017131)) (node (lf 963880284776317062) (lf 1008906378532012072) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7449944167) (lf 2097403) (lf 7449944167) (lf 7449944167))) (node (node (lf 17043571204103) (lf 107214061027344) (lf 7674728341350577111096) (lf 17043571204103)) (node (lf 64325255864357) (lf 9297861658262689251352) (lf 64325255864357) (lf 64325255864357)) (node (lf 130305886871749) (lf 11543642156) (lf 130305886871749) (lf 130305886871749)) (node (lf 1135037413527748780) (lf 140754334629998) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 84022336846697872777953286) (lf 918841536971112478) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 4362543159) (lf 711654508266242076) (lf 4362543159) (lf 4362543159)) (node (lf 134155184259220) (lf 1135012667535769664) (lf 134155184259220) (lf 134155184259220)) (node (lf 1693418338862825528) (lf 1153056753664835592) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 990895282651873420) (lf 1135019264605519939) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12685058205) (lf 7084324430306089467934) (lf 12685058205) (lf 12685058205)) (node (lf 15101304989) (lf 1130534357481406472) (lf 15101304989) (lf 15101304989)) (node (lf 3375389) (lf 9003056021156922195982) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1335429) (lf 3260711) (lf 91269531746326) (lf 1335429)) (node (lf 1368227) (lf 15033720928) (lf 1368227) (lf 1368227)) (node (lf 1441187619047702584) (lf 8264961087021922041886) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 141302345474257) (lf 1044920335231418382) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 79791760605869320014209030) (lf 3473755) (lf 130855843250256) (lf 79791760605869320014209030)) (node (lf 15906218155) (lf 900815587817930768) (lf 15906218155) (lf 15906218155)) (node (lf 57729259970569) (lf 7516831784) (lf 57729259970569) (lf 57729259970569)) (node (lf 1908841) (lf 1098969578946330662) (lf 1908841) (lf 1908841))) (node (node (lf 1224988445433233416) (lf 819744752580083736) (lf 8560181070686570725444) (lf 1224988445433233416)) (node (lf 134702859460757) (lf 774702706307989528) (lf 134702859460757) (lf 134702859460757)) (node (lf 100949364581849158054887438) (lf 7084369478396991160372) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 1657386792527921232) (lf 91268592222216) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 6715326495144419672198) (lf 810742501865848876) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 105565532897460) (lf 810733700068573212) (lf 105565532897460) (lf 105565532897460)) (node (lf 1108003719927611542) (lf 8265105227498765598796) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 17249042656) (lf 9002839847275296391180) (lf 17249042656) (lf 17249042656)))) (node (node (node (lf 1409392645) (lf 3522863) (lf 8560117995003019984918) (lf 1409392645)) (node (lf 8412526040113556504708) (lf 819738698689216528) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 614467) (lf 112160789856286) (lf 614467) (lf 614467)) (node (lf 1892515) (lf 891797948437413910) (lf 1892515) (lf 1892515))) (node (node (lf 13624270987) (lf 3342697) (lf 6789149506826970382372) (lf 13624270987)) (node (lf 11745452175) (lf 918844280247222288) (lf 11745452175) (lf 11745452175)) (node (lf 936859236700815496) (lf 98967589650476) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 15906726091) (lf 140754334187576) (lf 15906726091) (lf 15906726091))) (node (node (lf 29139004465157) (lf 774708756574732316) (lf 8781713156148537688168) (lf 29139004465157)) (node (lf 101717107957927) (lf 864774696573861912) (lf 101717107957927) (lf 101717107957927)) (node (lf 62127843418129) (lf 963869283820683316) (lf 62127843418129) (lf 62127843418129)) (node (lf 16980549875) (lf 1153011673687425032) (lf 16980549875) (lf 16980549875))) (node (node (lf 3825410057) (lf 12080930868) (lf 3825410057) (lf 3825410057)) (node (lf 2056381) (lf 109961632350236) (lf 2056381) (lf 2056381)) (node (lf 778315) (lf 16912449614) (lf 778315) (lf 778315)) (node (lf 3449251) (lf 8559964868217642598414) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1105927) (lf 3506497) (lf 135250937036836) (lf 1105927)) (node (lf 57727112241189) (lf 85767141687312) (lf 57727112241189) (lf 57727112241189)) (node (lf 13490495621) (lf 94565516541992) (lf 13490495621) (lf 13490495621)) (node (lf 6778560549) (lf 15570526312) (lf 6778560549) (lf 6778560549))) (node (node (lf 112711552835723) (lf 3449251) (lf 9076843009546522525732) (lf 112711552835723)) (node (lf 3691421747) (lf 1135030259721961488) (lf 3691421747) (lf 3691421747)) (node (lf 44535388872717) (lf 8265060173910305767468) (lf 44535388872717) (lf 44535388872717)) (node (lf 110016824868412175078228012) (lf 1071984265065775208) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 12147990677) (lf 85769423708188) (lf 12147990677) (lf 12147990677)) (node (lf 9076653869361651925158) (lf 117657945423896) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16309215443) (lf 9298167919530025418806) (lf 16309215443) (lf 16309215443)) (node (lf 1112522164304265398) (lf 8560172030501967134728) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1269907) (lf 13087801408) (lf 1269907) (lf 1269907)) (node (lf 8389140541) (lf 138548935098396) (lf 8389140541) (lf 8389140541)) (node (lf 1663131) (lf 1130494775062216712) (lf 1663131) (lf 1663131)) (node (lf 3440913) (lf 1153012773601722382) (lf 3440913) (lf 3440913)))) (node (node (node (lf 11208351879) (lf 3375437) (lf 135252279214136) (lf 11208351879)) (node (lf 15772000427) (lf 100059182333968) (lf 15772000427) (lf 15772000427)) (node (lf 1646665) (lf 918839882200645672) (lf 1646665) (lf 1646665)) (node (lf 7449927751) (lf 1130512369127571492) (lf 7449927751) (lf 7449927751))) (node (node (lf 43432789794827) (lf 13086867472) (lf 8560181064089500958776) (lf 43432789794827)) (node (lf 93091568025198314593337380) (lf 7895918115857467949080) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 130306155323533) (lf 7896026214343152943150) (lf 130306155323533) (lf 130306155323533)) (node (lf 62129856700463) (lf 5534662808028219293704) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 87421443301523) (lf 107212987826206) (lf 87421443301523) (lf 87421443301523)) (node (lf 35737953542185) (lf 86871887822876) (lf 35737953542185) (lf 35737953542185)) (node (lf 1761367) (lf 9298167925027583557696) (lf 1761367) (lf 1761367)) (node (lf 2056435) (lf 82472767504396) (lf 2056435) (lf 2056435))) (node (node (lf 10551960965571011592206) (lf 117658683621454) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 16980091037) (lf 7895981169550786134046) (lf 16980091037) (lf 16980091037)) (node (lf 16980353229) (lf 1130538755527983112) (lf 16980353229) (lf 16980353229)) (node (lf 3490077) (lf 82473304375316) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1335431) (lf 3424553) (lf 114359276273686) (lf 1335431)) (node (lf 29140078370853) (lf 138551552344176) (lf 29140078370853) (lf 29140078370853)) (node (lf 175926223028280) (lf 864777995108745246) (lf 175926223028280) (lf 175926223028280)) (node (lf 1153045214564942032) (lf 16845537300) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 83572078723204) (lf 3375457) (lf 130857453863016) (lf 83572078723204)) (node (lf 12684992653) (lf 900818886352863248) (lf 12684992653) (lf 12684992653)) (node (lf 7047028745) (lf 14362001448) (lf 7047028745) (lf 7047028745)) (node (lf 7584161865) (lf 140754334040102) (lf 7584161865) (lf 7584161865))) (node (node (lf 1225023080250834952) (lf 918841536568459288) (lf 8707908145663846449220) (lf 1225023080250834952)) (node (lf 9002857885867424759956) (lf 9297942723055982067736) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 62127843434573) (lf 7896071253637961613364) (lf 62127843434573) (lf 62127843434573)) (node (lf 7986896947) (lf 114358336749576) (lf 7986896947) (lf 7986896947))) (node (node (lf 7896026205551489900678) (lf 94568939372588) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 105565532881048) (lf 98966515908636) (lf 105565532881048) (lf 105565532881048)) (node (lf 6510272537) (lf 9298167931624653324364) (lf 6510272537) (lf 6510272537)) (node (lf 17248813248) (lf 9002893890470824935436) (lf 17248813248) (lf 17248813248)))) (node (node (node (lf 4630683653) (lf 3424565) (lf 9076680872263355498518) (lf 4630683653)) (node (lf 88859811084653856798556166) (lf 83568118398992) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1663171) (lf 1134993975838097438) (lf 1663171) (lf 1663171)) (node (lf 1990851) (lf 1107970730551590934) (lf 1990851) (lf 1990851))) (node (node (lf 15944059559947) (lf 3162479) (lf 9076545771971115532324) (lf 15944059559947)) (node (lf 16040452263) (lf 13422362640) (lf 16040452263) (lf 16040452263)) (node (lf 1044949476249731208) (lf 9297978762848117375020) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 15772246187) (lf 1130538759554515012) (lf 15772246187) (lf 15772246187))) (node (node (lf 99516071190675) (lf 864780749122306076) (lf 1153056760107286632) (lf 99516071190675)) (node (lf 105015777091735) (lf 918817892102406168) (lf 105015777091735) (lf 105015777091735)) (node (lf 62128917192721) (lf 12080513076) (lf 62128917192721) (lf 62128917192721)) (node (lf 139104664461493) (lf 8560036922513145774088) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 101715094462601) (lf 107214598438966) (lf 101715094462601) (lf 101715094462601)) (node (lf 2056383) (lf 9298077833243826683932) (lf 2056383) (lf 2056383)) (node (lf 1810643) (lf 14362214486) (lf 1810643) (lf 1810643)) (node (lf 3383707) (lf 101164599672846) (lf 3383707) (lf 3383707)))) (node (node (node (lf 4764803079) (lf 3195205) (lf 114360350015526) (lf 4764803079)) (node (lf 31338833158153) (lf 86864103194640) (lf 31338833158153) (lf 31338833158153)) (node (lf 1630279) (lf 864790088797028392) (lf 1630279) (lf 1630279)) (node (lf 15638241445) (lf 15973179502) (lf 15638241445) (lf 15638241445))) (node (node (lf 112711552966797) (lf 3391869) (lf 8707691956389057855526) (lf 112711552966797)) (node (lf 16308936883) (lf 16912449552) (lf 16308936883) (lf 16308936883)) (node (lf 100344237589254090412032012) (lf 1135001672419491884) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 139104127590605) (lf 1130538761970434152) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 17044108140563) (lf 1135014318951071772) (lf 17044108140563) (lf 17044108140563)) (node (lf 9076653868811560468630) (lf 1134990677303492632) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14161584277) (lf 900825483825446976) (lf 14161584277) (lf 14161584277)) (node (lf 7986913337) (lf 8560181037701221892104) (lf 7986913337) (lf 7986913337))) (node (node (lf 10478164980977407000588) (lf 13423370312) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 4094009373) (lf 864777994169024542) (lf 4094009373) (lf 4094009373)) (node (lf 8389402717) (lf 891797947497889800) (lf 8389402717) (lf 8389402717)) (node (lf 3195157) (lf 9076626824669780443150) (lf 3195157) (lf 3195157)))) (node (node (node (lf 13356032135) (lf 3539277) (lf 127556503011396) (lf 13356032135)) (node (lf 8633859947400709554314) (lf 123151745089552) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 40136939708425) (lf 1008916274136809512) (lf 40136939708425) (lf 40136939708425)) (node (lf 6912794663) (lf 1098968479434702884) (lf 6912794663) (lf 6912794663))) (node (node (lf 96217938911371) (lf 13087146000) (lf 9002947957855609290808) (lf 96217938911371)) (node (lf 101716973740181) (lf 810731499300388888) (lf 101716973740181) (lf 101716973740181)) (node (lf 8707854109071898132676) (lf 105564793733166) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 131407344877742) (lf 8559928836122088685576) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 100615985504407) (lf 13087522846) (lf 100615985504407) (lf 100615985504407)) (node (lf 3825639465) (lf 918820090991149084) (lf 3825639465) (lf 3825639465)) (node (lf 5839052823) (lf 963880277192065096) (lf 5839052823) (lf 5839052823)) (node (lf 14020088513050675216444) (lf 107761535320076) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 105014031999119) (lf 7516831811) (lf 105014031999119) (lf 105014031999119)) (node (lf 4362592287) (lf 94568603549726) (lf 4362592287) (lf 4362592287)) (node (lf 6510338135) (lf 16845471756) (lf 6510338135) (lf 6510338135)) (node (lf 3440927) (lf 101165002326036) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1597579) (lf 3391789) (lf 135249997512726) (lf 1597579)) (node (lf 88255274414894044026257412) (lf 16912769148) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 17248559295) (lf 105563719991326) (lf 17248559295) (lf 17248559295)) (node (lf 1892581) (lf 1130531059751780372) (lf 1892581) (lf 1892581))) (node (node (lf 109961364447366) (lf 3514795) (lf 130857722298476) (lf 109961364447366)) (node (lf 130304812884109) (lf 918834384642424848) (lf 130304812884109) (lf 130304812884109)) (node (lf 128107132035271) (lf 138546787516456) (lf 128107132035271) (lf 128107132035271)) (node (lf 108807456308923179341512744) (lf 1044936279022436408) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 12013707411) (lf 1008913529116033048) (lf 8560226107782356140102) (lf 12013707411)) (node (lf 1499191) (lf 810731501045317656) (lf 1499191) (lf 1499191)) (node (lf 44535523123217) (lf 109963242962996) (lf 44535523123217) (lf 44535523123217)) (node (lf 16577880275) (lf 135249057988616) (lf 16577880275) (lf 16577880275))) (node (node (lf 31337759301653) (lf 819750800632234030) (lf 31337759301653) (lf 31337759301653)) (node (lf 516139) (lf 100066027552796) (lf 516139) (lf 516139)) (node (lf 794697) (lf 1008923970718318670) (lf 794697) (lf 794697)) (node (lf 3195139) (lf 8781695091172493295628) (lf 3195139) (lf 3195139)))) (node (node (node (lf 11074084997) (lf 3277113) (lf 101166076067876) (lf 11074084997)) (node (lf 127005875364007) (lf 10200743952) (lf 127005875364007) (lf 127005875364007)) (node (lf 11953832472922519257092) (lf 1008893185466564638) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 7315726437) (lf 16845684774) (lf 7315726437) (lf 7315726437))) (node (node (lf 15944059559941) (lf 3342703) (lf 8707691955289546227748) (lf 15944059559941)) (node (lf 96218744414351) (lf 13690830864) (lf 96218744414351) (lf 96218744414351)) (node (lf 15772262603) (lf 8265006130714777223212) (lf 15772262603) (lf 15772262603)) (node (lf 62129722712141) (lf 1107994370387132486) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 12147925139) (lf 918820090991370268) (lf 1153056760912593012) (lf 12147925139)) (node (lf 135802102669463) (lf 963853888912998424) (lf 135802102669463) (lf 135802102669463)) (node (lf 123709085556937) (lf 105565330604086) (lf 123709085556937) (lf 123709085556937)) (node (lf 2023543) (lf 7231952413996934955016) (lf 2023543) (lf 2023543))) (node (node (lf 101165338640532) (lf 918839888039215168) (lf 101165338640532) (lf 101165338640532)) (node (lf 1400987) (lf 1134992876326469660) (lf 1400987) (lf 1400987)) (node (lf 1827027) (lf 138553498501216) (lf 1827027) (lf 1827027)) (node (lf 3326217) (lf 129751902421006) (lf 3326217) (lf 3326217)))) (node (node (node (lf 2617434119) (lf 3342661) (lf 17181229094) (lf 2617434119)) (node (lf 10920724715757726105608) (lf 918821190502694928) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 98531217821735768159698950) (lf 1135006070465789992) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16443547845) (lf 16510050422) (lf 16443547845) (lf 16443547845))) (node (node (lf 918828892453707914) (lf 3506557) (lf 8560226090190170095654) (lf 918828892453707914)) (node (lf 1482805) (lf 7084252369413516525592) (lf 1482805) (lf 1482805)) (node (lf 100344827939109294114897932) (lf 117659287601196) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1135037413930598604) (lf 1099009161364930670) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 47832447000599) (lf 774708756708950046) (lf 47832447000599) (lf 47832447000599)) (node (lf 31339772813337) (lf 6346391615862070296604) (lf 31339772813337) (lf 31339772813337)) (node (lf 16443482261) (lf 9298077853035035983936) (lf 16443482261) (lf 16443482261)) (node (lf 958569) (lf 1153035862943596552) (lf 958569) (lf 958569))) (node (node (lf 121506572181645) (lf 1008918477656555596) (lf 121506572181645) (lf 121506572181645)) (node (lf 12953559213) (lf 1008893184392364062) (lf 12953559213) (lf 12953559213)) (node (lf 8389369885) (lf 1044920334828765192) (lf 8389369885) (lf 8389369885)) (node (lf 3277079) (lf 9076689875064563744782) (lf 3277079) (lf 3277079)))) (node (node (node (lf 22541129293831) (lf 3490127) (lf 114362497499206) (lf 22541129293831)) (node (lf 59926403915789) (lf 900814488306286608) (lf 59926403915789) (lf 59926403915789)) (node (lf 7047028807) (lf 112155421147176) (lf 7047028807) (lf 7047028807)) (node (lf 15638257831) (lf 140754334023716) (lf 15638257831) (lf 15638257831))) (node (node (lf 95667109314694) (lf 1335312) (lf 9076843020541638803512) (lf 95667109314694)) (node (lf 134702322573461) (lf 963853888912687128) (lf 134702322573461) (lf 134702322573461)) (node (lf 8707854107422429315212) (lf 963865983540903982) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 131407344877742) (lf 82472499068936) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 118209782161559) (lf 109962102112296) (lf 118209782161559) (lf 118209782161559)) (node (lf 4362543129) (lf 6715389547731715719196) (lf 4362543129) (lf 4362543129)) (node (lf 118211661586583) (lf 117661166649416) (lf 118211661586583) (lf 118211661586583)) (node (lf 141304224719037) (lf 129751768203276) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 999903581552459926) (lf 639043) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12953575607) (lf 783713204097630238) (lf 12953575607) (lf 12953575607)) (node (lf 6376054815) (lf 140754333827084) (lf 6376054815) (lf 6376054815)) (node (lf 3178789) (lf 130851816718356) (lf 3178789) (lf 3178789)))))) (node (node (node (node (node (lf 1106053) (lf 3162407) (lf 9076843000750429503508) (lf 1106053)) (node (lf 352291) (lf 14362894422) (lf 352291) (lf 352291)) (node (lf 12819226783) (lf 9297969747952281223198) (lf 12819226783) (lf 12819226783)) (node (lf 1843297) (lf 828747553117241358) (lf 1843297) (lf 1843297))) (node (node (lf 79791760533807327459983364) (lf 3277145) (lf 17181491270) (lf 79791760533807327459983364)) (node (lf 11068532865973856010252) (lf 1135001672419213328) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 44535120437257) (lf 13690830888) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577781927) (lf 1130531060959739942) (lf 16577781927) (lf 16577781927))) (node (node (lf 44531361898509) (lf 774708756306296856) (lf 9076870042139403075640) (lf 44531361898509)) (node (lf 134702591025317) (lf 774702704026288152) (lf 134702591025317) (lf 134702591025317)) (node (lf 61028197523471) (lf 1008901981559586862) (lf 61028197523471) (lf 61028197523471)) (node (lf 1657386792662171752) (lf 8559964864919107715080) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 118208171532423) (lf 1335336) (lf 118208171532423) (lf 118208171532423)) (node (lf 106115288719513) (lf 94568469331996) (lf 106115288719513) (lf 106115288719513)) (node (lf 1108007568553951430) (lf 112157702864972) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 9445872513899808129212) (lf 8560027917512914272268) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 1409359877) (lf 3359023) (lf 6789149499130388987926) (lf 1409359877)) (node (lf 1026919682631049378) (lf 83565568262160) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1153027620231151800) (lf 8265060166213724373022) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1925351) (lf 738672810515529750) (lf 1925351) (lf 1925351))) (node (node (lf 11476770955) (lf 3342691) (lf 17181818990) (lf 11476770955)) (node (lf 61026049777679) (lf 105560632983568) (lf 61026049777679) (lf 61026049777679)) (node (lf 128106595131529) (lf 7896017206044386557996) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638233288) (lf 1130537659237564472) (lf 15638233288) (lf 15638233288))) (node (node (lf 1220629) (lf 734173611149213724) (lf 9003056057440805912656) (lf 1220629)) (node (lf 65424633159703) (lf 8264961083723387158552) (lf 65424633159703) (lf 65424633159703)) (node (lf 44535388905489) (lf 98963563331636) (lf 44535388905489) (lf 44535388905489)) (node (lf 7852679221) (lf 8560027915313891016712) (lf 7852679221) (lf 7852679221))) (node (node (lf 31337759285257) (lf 13087653934) (lf 31337759285257) (lf 31337759285257)) (node (lf 1548467) (lf 105563585773596) (lf 1548467) (lf 1548467)) (node (lf 778333) (lf 15033172046) (lf 778333) (lf 778333)) (node (lf 3326211) (lf 6789077437138304417806) (lf 3326211) (lf 3326211)))) (node (node (node (lf 11074183301) (lf 3408193) (lf 129753378816036) (lf 11074183301)) (node (lf 8486322024707295297670) (lf 864776894657298448) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 125907840344261) (lf 138549069316126) (lf 125907840344261) (lf 125907840344261)) (node (lf 7315693605) (lf 13288824902) (lf 7315693605) (lf 7315693605))) (node (node (lf 81000834017446539126980612) (lf 3539313) (lf 9076680879959936892964) (lf 81000834017446539126980612)) (node (lf 1573038) (lf 638992) (lf 1573038) (lf 1573038)) (node (lf 44535388921925) (lf 109962706092076) (lf 44535388921925) (lf 44535388921925)) (node (lf 68726792233005) (lf 1130537660848177232) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 10268876933) (lf 963856087936163868) (lf 10268876933) (lf 10268876933)) (node (lf 135802505322663) (lf 8265105198911463276568) (lf 135802505322663) (lf 135802505322663)) (node (lf 1761491) (lf 12214452278) (lf 1761491) (lf 1761491)) (node (lf 135805928259798) (lf 1153022668803866632) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 253979) (lf 105560633008192) (lf 253979) (lf 253979)) (node (lf 4362575925) (lf 9298167905236374257692) (lf 4362575925) (lf 4362575925)) (node (lf 2056403) (lf 16845438984) (lf 2056403) (lf 2056403)) (node (lf 3244303) (lf 6125057700878335901710) (lf 3244303) (lf 3244303)))) (node (node (node (lf 11208302727) (lf 3293511) (lf 129754720993336) (lf 11208302727)) (node (lf 90068884478223274941366282) (lf 94560953106448) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1035937878814244998) (lf 100063074762792) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7047274567) (lf 747687708499165220) (lf 7047274567) (lf 7047274567))) (node (node (lf 25840603766799) (lf 112161125400592) (lf 8560172056890246201400) (lf 25840603766799)) (node (lf 64325255864341) (lf 85772107743256) (lf 64325255864341) (lf 64325255864341)) (node (lf 112713566560397) (lf 138550008840236) (lf 112713566560397) (lf 112713566560397)) (node (lf 1957999) (lf 140754334695542) (lf 1957999) (lf 1957999))) (node (node (lf 84023517438318590189256710) (lf 89620801503262) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 31339772715033) (lf 8264852999531353325596) (lf 31339772715033) (lf 31339772715033)) (node (lf 134154513055892) (lf 12885540928) (lf 134154513055892) (lf 134154513055892)) (node (lf 1024123) (lf 78074720927756) (lf 1024123) (lf 1024123))) (node (node (lf 8117414155484147122316) (lf 13691543628) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 16980091061) (lf 7379472335485979164702) (lf 16980091061) (lf 16980091061)) (node (lf 1810637) (lf 1098963530357309448) (lf 1810637) (lf 1810637)) (node (lf 3391773) (lf 9076842997451894620174) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1597573) (lf 3309863) (lf 101165136543766) (lf 1597573)) (node (lf 1400995) (lf 15033172035) (lf 1400995) (lf 1400995)) (node (lf 1441187619047702584) (lf 100066161770526) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1153045214564942032) (lf 1071941932995690510) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 79791760605869320014209028) (lf 3490139) (lf 135253889826896) (lf 79791760605869320014209028)) (node (lf 12684992677) (lf 1135002771930857488) (lf 12684992677) (lf 12684992677)) (node (lf 7047094345) (lf 639016) (lf 7047094345) (lf 7047094345)) (node (lf 7584161895) (lf 1107976778201088038) (lf 7584161895) (lf 7584161895))) (node (node (lf 10035389073414974177288) (lf 900803493190197272) (lf 8707755023276515573828) (lf 10035389073414974177288)) (node (lf 134702322458773) (lf 94568200896536) (lf 134702322458773) (lf 134702322458773)) (node (lf 100949364644900102929465358) (lf 7527091336166825705524) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1990771) (lf 101164197019656) (lf 1990771) (lf 1990771))) (node (node (lf 7895918115861830975622) (lf 819749701120606252) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 864792845495992472) (lf 7896017197248293535772) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1108007568553853078) (lf 963882477960216652) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 17249042624) (lf 9076626823570268815372) (lf 17249042624) (lf 17249042624)))) (node (node (node (lf 2483134469) (lf 3277107) (lf 9076626829067826954262) (lf 2483134469)) (node (lf 1368103) (lf 864774695634010128) (lf 1368103) (lf 1368103)) (node (lf 680003) (lf 963857187447881758) (lf 680003) (lf 680003)) (node (lf 1990891) (lf 1130512368188047382) (lf 1990891) (lf 1990891))) (node (node (lf 13624500363) (lf 3195245) (lf 7305658340891777351716) (lf 13624500363)) (node (lf 16040452267) (lf 109956397858832) (lf 16040452267) (lf 16040452267)) (node (lf 8560226109437932765320) (lf 7084369473998944649260) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15906726059) (lf 1130512371275055172) (lf 15906726059) (lf 15906726059))) (node (node (lf 83417800140907063963435012) (lf 878296495806578716) (lf 9076870068527682142312) (lf 83417800140907063963435012)) (node (lf 101717107957911) (lf 8265006119719660945432) (lf 101717107957911) (lf 101717107957911)) (node (lf 62128917192777) (lf 117659824472116) (lf 62128917192777) (lf 62128917192777)) (node (lf 139104664576181) (lf 6789149491433807593480) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10330428896601853558792) (lf 12080144436) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1564851) (lf 918820091125661724) (lf 1564851) (lf 1564851)) (node (lf 1007711) (lf 1008923971792142422) (lf 1007711) (lf 1007711)) (node (lf 3482023) (lf 9076473702282449567758) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1006706695) (lf 3522881) (lf 17181212708) (lf 1006706695)) (node (lf 31338833174537) (lf 1008892084880637968) (lf 31338833174537) (lf 31338833174537)) (node (lf 15369609413) (lf 1135001672419213352) (lf 15369609413) (lf 15369609413)) (node (lf 15906709733) (lf 16846225512) (lf 15906709733) (lf 15906709733))) (node (node (lf 95118293049477) (lf 3187075) (lf 1153049058962374692) (lf 95118293049477)) (node (lf 92487031301390908245950482) (lf 15033171984) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 59928820162573) (lf 112161729380396) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104127639757) (lf 1130534363923857512) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 12147925125) (lf 107212853608476) (lf 12147925125) (lf 12147925125)) (node (lf 9076653869361651925142) (lf 1008889886931681304) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14430134419) (lf 123157516910646) (lf 14430134419) (lf 14430134419)) (node (lf 135805122822326) (lf 9076680864566774104072) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 1269899) (lf 109956397858883) (lf 1269899) (lf 1269899)) (node (lf 4094074925) (lf 783713199668396062) (lf 4094074925) (lf 4094074925)) (node (lf 9224371956932425629850) (lf 828747552714588168) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3457297) (lf 8560117990604973473806) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13355835527) (lf 3391821) (lf 17181376568) (lf 13355835527)) (node (lf 11745452171) (lf 109955994943504) (lf 11745452171) (lf 11745452171)) (node (lf 44535120453701) (lf 963875879145439272) (lf 44535120453701) (lf 44535120453701)) (node (lf 7449927719) (lf 1044925283906158628) (lf 7449927719) (lf 7449927719))) (node (node (lf 43433863667727) (lf 117653516083216) (lf 9076689898154307928120) (lf 43433863667727)) (node (lf 93091568025198314593337364) (lf 8264852997332330070040) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 130306960629957) (lf 8264961095818015064110) (lf 130306960629957) (lf 130306960629957)) (node (lf 110620845065368920025317422) (lf 78074452492296) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 100615582834835) (lf 1135014319085289502) (lf 100615582834835) (lf 100615582834835)) (node (lf 35737953542169) (lf 774704900767809564) (lf 35737953542169) (lf 35737953542169)) (node (lf 5839151175) (lf 123158187999296) (lf 5839151175) (lf 5839151175)) (node (lf 2056427) (lf 90169349013516) (lf 2056427) (lf 2056427))) (node (node (lf 10551960982613777399830) (lf 117653516173379) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1564735) (lf 8264916051025648255006) (lf 1564735) (lf 1564735)) (node (lf 14832738461) (lf 140747891343368) (lf 14832738461) (lf 14832738461)) (node (lf 3522845) (lf 6789077440436839301140) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1597575) (lf 3457321) (lf 127553416003606) (lf 1597575)) (node (lf 55528894308389) (lf 1335408) (lf 55528894308389) (lf 55528894308389)) (node (lf 175926223011896) (lf 7896071241543333707806) (lf 175926223011896) (lf 175926223011896)) (node (lf 140752589668560) (lf 828747553519894548) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 900803497552822404) (lf 3408225) (lf 134155988795496) (lf 900803497552822404)) (node (lf 15906349229) (lf 918833285130780688) (lf 15906349229) (lf 15906349229)) (node (lf 114912455614661) (lf 123152819290152) (lf 114912455614661) (lf 114912455614661)) (node (lf 7584161833) (lf 882806692436803640) (lf 7584161833) (lf 7584161833))) (node (node (lf 1204243) (lf 89620398850072) (lf 8781695121958818873412) (lf 1204243)) (node (lf 9002839869819446395028) (lf 95667712540696) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 44535523155985) (lf 105565196386356) (lf 44535523155985) (lf 44535523155985)) (node (lf 7718199347) (lf 127552476479496) (lf 7718199347) (lf 7718199347))) (node (node (lf 7896026205551422750854) (lf 1135014320024813612) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 516157) (lf 7084369465202851627036) (lf 516157) (lf 516157)) (node (lf 712777) (lf 123158993305676) (lf 712777) (lf 712777)) (node (lf 141304157438144) (lf 8560181039900245147660) (lf 141304157438144) (lf 141304157438144)))) (node (node (node (lf 4630814725) (lf 3359031) (lf 8560181045397803286550) (lf 4630814725)) (node (lf 88859811120682653817520134) (lf 963853888912556048) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1728707) (lf 10603839518) (lf 1728707) (lf 1728707)) (node (lf 1990819) (lf 11007123492) (lf 1990819) (lf 1990819))) (node (node (lf 42332338626571) (lf 3211631) (lf 1153012775078117412) (lf 42332338626571)) (node (lf 12819226767) (lf 1008918473160097808) (lf 12819226767) (lf 12819226767)) (node (lf 1663051) (lf 100067101294636) (lf 1663051) (lf 1663051)) (node (lf 9224444023324234301610) (lf 1044943975603830854) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10268876947) (lf 864776894858919964) (lf 1153055660864077932) (lf 10268876947)) (node (lf 135802505339063) (lf 7896125281440327368728) (lf 135802505339063) (lf 135802505339063)) (node (lf 101553310987325458780586000) (lf 138550545711156) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16980549813) (lf 8707610875103090622472) (lf 16980549813) (lf 16980549813))) (node (node (lf 101715094446217) (lf 12215148598) (lf 101715094446217) (lf 101715094446217)) (node (lf 1466539) (lf 112160655638556) (lf 1466539) (lf 1466539)) (node (lf 1810635) (lf 138552827412566) (lf 1810635) (lf 1810635)) (node (lf 3178761) (lf 108861181181966) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1543626759) (lf 3227973) (lf 127554489745446) (lf 1543626759)) (node (lf 57728185999397) (lf 774706000279355408) (lf 57728185999397) (lf 57728185999397)) (node (lf 98530627489893313900199942) (lf 918833285130780712) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16443613413) (lf 16846274670) (lf 16443613413) (lf 16443613413))) (node (node (lf 774704907278172292) (lf 3416479) (lf 9076626837863919976486) (lf 774704907278172292)) (node (lf 12282388627) (lf 702645107438092312) (lf 12282388627) (lf 12282388627)) (node (lf 100344827885064449117683724) (lf 11543363628) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 139104127590573) (lf 140753058881640) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 17044108140551) (lf 10940022812) (lf 17044108140551) (lf 17044108140551)) (node (lf 1515577) (lf 10201464856) (lf 1515577) (lf 1515577)) (node (lf 16443400341) (lf 109964048269376) (lf 16443400341) (lf 16443400341)) (node (lf 974953) (lf 9076689871766028861448) (lf 974953) (lf 974953))) (node (node (lf 10478164998020038606868) (lf 112155421147203) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 8389107757) (lf 918821190502776862) (lf 8389107757) (lf 8389107757)) (node (lf 6510321693) (lf 1130512367248523272) (lf 6510321693) (lf 6510321693)) (node (lf 3277077) (lf 1153022669206519822) (lf 3277077) (lf 3277077)))) (node (node (node (lf 7305658333200028598407) (lf 3359055) (lf 130855037943876) (lf 7305658333200028598407)) (node (lf 1417261) (lf 327696) (lf 1417261) (lf 1417261)) (node (lf 5436416071) (lf 109958679560232) (lf 5436416071) (lf 5436416071)) (node (lf 16040927463) (lf 1107975678689460260) (lf 16040927463) (lf 16040927463))) (node (node (lf 96217938911367) (lf 138546787147792) (lf 9076734934150581715000) (lf 96217938911367)) (node (lf 134702591025331) (lf 864774695634141208) (lf 134702591025331) (lf 134702591025331)) (node (lf 8117504253868195217548) (lf 109962840309806) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 131407344877742) (lf 5534689829625983565832) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 118208171548823) (lf 94568939094056) (lf 118208171548823) (lf 118208171548823)) (node (lf 3825639449) (lf 963856087935942684) (lf 3825639449) (lf 3825639449)) (node (lf 7986667543) (lf 1135017065582280776) (lf 7986667543) (lf 7986667543)) (node (lf 14020088513050138345532) (lf 108861046964236) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 122606218043535) (lf 13087146062) (lf 122606218043535) (lf 122606218043535)) (node (lf 4228309039) (lf 783713201815928862) (lf 4228309039) (lf 4228309039)) (node (lf 6510338127) (lf 828747552983023628) (lf 6510338127) (lf 6510338127)) (node (lf 3473695) (lf 108861583835156) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1597587) (lf 3440941) (lf 17181098006) (lf 1597587)) (node (lf 99517413499013) (lf 16912449603) (lf 99517413499013) (lf 99517413499013)) (node (lf 12953559225) (lf 7896107270340352737310) (lf 12953559225) (lf 12953559225)) (node (lf 1925349) (lf 10403102742) (lf 1925349) (lf 1925349))) (node (node (lf 109961364447364) (lf 3539297) (lf 135255768875116) (lf 109961364447364)) (node (lf 8707709974640019669132) (lf 12214255632) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 114912455614601) (lf 917544) (lf 114912455614601) (lf 114912455614601)) (node (lf 128108541542600) (lf 1130531062167699512) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 14161191059) (lf 10200834072) (lf 1153035867104346182) (lf 14161191059)) (node (lf 34638441930791) (lf 7896017195049270280216) (lf 34638441930791) (lf 34638441930791)) (node (lf 62128917192783) (lf 918833285265195060) (lf 62128917192783) (lf 62128917192783)) (node (lf 16577880243) (lf 17180983304) (lf 16577880243) (lf 16577880243))) (node (node (lf 1677910037) (lf 918829992434565166) (lf 1677910037) (lf 1677910037)) (node (lf 1007679) (lf 864776895597117468) (lf 1007679) (lf 1007679)) (node (lf 6510157849) (lf 117655261069390) (lf 6510157849) (lf 6510157849)) (node (lf 3219847) (lf 9003056020057410568204) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13221568645) (lf 3359035) (lf 107763145932836) (lf 13221568645)) (node (lf 819750800901554310) (lf 711654505045000208) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 97926681079912863791333380) (lf 9298167906335885885470) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047258181) (lf 12349300792) (lf 7047258181) (lf 7047258181))) (node (node (lf 24740957921293) (lf 3375473) (lf 9076626836764408348708) (lf 24740957921293)) (node (lf 8781505959233624260750) (lf 117653516173328) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 13758980235) (lf 105564659515436) (lf 13758980235) (lf 13758980235)) (node (lf 62129722662989) (lf 1130538759688732742) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 86321931657349) (lf 918841536836894748) (lf 86321931657349) (lf 86321931657349)) (node (lf 100617327796375) (lf 1008889885857792024) (lf 100617327796375) (lf 100617327796375)) (node (lf 14027423944) (lf 7896107283534492270646) (lf 14027423944) (lf 14027423944)) (node (lf 7986896951) (lf 7674674271766769500168) (lf 7986896951) (lf 7986896951))) (node (node (lf 828746454143238280) (lf 918839882200670272) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 2056363) (lf 10469621788) (lf 2056363) (lf 2056363)) (node (lf 1827019) (lf 16912449648) (lf 1827019) (lf 1827019)) (node (lf 3178765) (lf 130851414065166) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4764917767) (lf 3162439) (lf 107764488110136) (lf 4764917767)) (node (lf 10920940896786378440712) (lf 86866653331472) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 127008023060679) (lf 12080021544) (lf 127008023060679) (lf 127008023060679)) (node (lf 16443547813) (lf 16509788278) (lf 16443547813) (lf 16443547813))) (node (node (lf 918828892453707908) (lf 3539325) (lf 8707908129171172032550) (lf 918828892453707908)) (node (lf 29140480991253) (lf 7526974227183351070744) (lf 29140480991253) (lf 29140480991253)) (node (lf 114912724082885) (lf 1008900882047959084) (lf 114912724082885) (lf 114912724082885)) (node (lf 1135037413930598572) (lf 1108016360619688046) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 47830836371475) (lf 878297595452440606) (lf 47830836371475) (lf 47830836371475)) (node (lf 3825655861) (lf 6641539521041959993372) (lf 3825655861) (lf 3825655861)) (node (lf 16443285653) (lf 112163071557696) (lf 16443285653) (lf 16443285653)) (node (lf 7852597305) (lf 8707908112678497615880) (lf 7852597305) (lf 7852597305))) (node (node (lf 846763051944411276) (lf 1008918479804039244) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12953559197) (lf 86868935114782) (lf 12953559197) (lf 12953559197)) (node (lf 1843421) (lf 1130531058946473992) (lf 1843421) (lf 1843421)) (node (lf 3293463) (lf 8781587005880947834894) (lf 3293463) (lf 3293463)))) (node (node (node (lf 40133315338247) (lf 3539279) (lf 127556637229126) (lf 40133315338247)) (node (lf 11068316684945203691532) (lf 918828887084204048) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 4899528713) (lf 963882476215304232) (lf 4899528713) (lf 4899528713)) (node (lf 16577847527) (lf 828753601303609382) (lf 16577847527) (lf 16577847527))) (node (node (lf 95668115988618) (lf 548880) (lf 1153049060304551992) (lf 95668115988618)) (node (lf 103916265447589) (lf 1008889885857480728) (lf 103916265447589) (lf 103916265447589)) (node (lf 8707854109071898083468) (lf 1008901980485697582) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 62129856946281) (lf 6051207670890045292552) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 100615985488019) (lf 112161125400616) (lf 100615985488019) (lf 100615985488019)) (node (lf 3825541145) (lf 774704903049543708) (lf 3825541145) (lf 3825541145)) (node (lf 135804116164759) (lf 123158724870216) (lf 135804116164759) (lf 135804116164759)) (node (lf 139104664527037) (lf 130851279847436) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 999903581552459918) (lf 1597518) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12953575599) (lf 95668115193886) (lf 12953575599) (lf 12953575599)) (node (lf 6375989279) (lf 698140415144149006) (lf 6375989279) (lf 6375989279)) (node (lf 3195173) (lf 135249863294996) (lf 3195173) (lf 3195173)))))) (node (node (node (node (node (lf 1138821) (lf 3211559) (lf 1153051256911921172) (lf 1138821)) (node (lf 417827) (lf 123158389456992) (lf 417827) (lf 417827)) (node (lf 864796144030826654) (lf 98966650126366) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1585320401457348688) (lf 891797947900542990) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 79791760605864921497911300) (lf 3359067) (lf 127557308317776) (lf 79791760605864921497911300)) (node (lf 11611234469) (lf 11543085072) (lf 11611234469) (lf 11611234469)) (node (lf 7047028805) (lf 117653516173352) (lf 7047028805) (lf 7047028805)) (node (lf 15503777959) (lf 1130533259983028262) (lf 15503777959) (lf 15503777959))) (node (node (lf 44531361898505) (lf 774702703288090648) (lf 9076897063737167347768) (lf 44531361898505)) (node (lf 134702591025301) (lf 7895981166252251250712) (lf 134702591025301) (lf 134702591025301)) (node (lf 100949364644900102929465414) (lf 123156980039726) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1657386792662171728) (lf 1153003977105915912) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 118209782210711) (lf 548904) (lf 118209782210711) (lf 118209782210711)) (node (lf 106115288703129) (lf 95667980976156) (lf 106115288703129) (lf 106115288703129)) (node (lf 999917328870719638) (lf 1135019264605536332) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 9335178535360133824700) (lf 8560117989505461846028) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 2483101701) (lf 3408175) (lf 8560036930209727168534) (lf 2483101701)) (node (lf 1026915284114751620) (lf 774702701744422928) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 565315) (lf 918821192918990878) (lf 565315) (lf 565315)) (node (lf 1990887) (lf 1130493676490096662) (lf 1990887) (lf 1990887))) (node (node (lf 13624254603) (lf 3178857) (lf 135256305746036) (lf 13624254603)) (node (lf 11142328850567594852366) (lf 1135012667535654928) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 128107132035209) (lf 8264952087519248678956) (lf 128107132035209) (lf 128107132035209)) (node (lf 7449976939) (lf 1130538758749208632) (lf 7449976939) (lf 7449976939))) (node (node (lf 29139004465171) (lf 878288799225069596) (lf 9076843033735778336848) (lf 29139004465171)) (node (lf 93694038668630720082395158) (lf 100065759117336) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 62128917192781) (lf 12080234548) (lf 62128917192781) (lf 62128917192781)) (node (lf 8389566517) (lf 8707601867903835865096) (lf 8389566517) (lf 8389566517))) (node (node (lf 1677893641) (lf 864790095440904244) (lf 1677893641) (lf 1677893641)) (node (lf 1548459) (lf 900805692616146972) (lf 1548459) (lf 1548459)) (node (lf 761931) (lf 138546787516494) (lf 761931) (lf 761931)) (node (lf 3350935) (lf 7305586271203111387150) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221666949) (lf 3440961) (lf 130852890460196) (lf 13221666949)) (node (lf 31338833174565) (lf 900805692213133328) (lf 31338833174565) (lf 31338833174565)) (node (lf 112713432342661) (lf 918828887084204072) (lf 112713432342661) (lf 112713432342661)) (node (lf 7852564549) (lf 16845946950) (lf 7852564549) (lf 7852564549))) (node (node (lf 95118293049483) (lf 3252619) (lf 8560181053094384680996) (lf 95118293049483)) (node (lf 1573036) (lf 14362001424) (lf 1573036) (lf 1573036)) (node (lf 51132727140421) (lf 918828887218683948) (lf 51132727140421) (lf 51132727140421)) (node (lf 110016824881924623630630988) (lf 1130538760359821392) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 12147957909) (lf 963877533110681628) (lf 12147957909) (lf 12147957909)) (node (lf 135801968320663) (lf 963853890657894424) (lf 135801968320663) (lf 135801968320663)) (node (lf 1990867) (lf 117659958689846) (lf 1990867) (lf 1990867)) (node (lf 135805928259766) (lf 7305793433487435923464) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 1286299) (lf 12886237248) (lf 1286299) (lf 1286299)) (node (lf 4362575917) (lf 123155772080156) (lf 4362575917) (lf 4362575917)) (node (lf 1728667) (lf 738675560167014408) (lf 1728667) (lf 1728667)) (node (lf 3375377) (lf 8560027918612425900046) (lf 3375377) (lf 3375377)))) (node (node (node (lf 13355786375) (lf 3342663) (lf 130854232637496) (lf 13355786375)) (node (lf 11745468587) (lf 95660598951952) (lf 11745468587) (lf 11745468587)) (node (lf 8486466154191170060422) (lf 12214255656) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7047274535) (lf 1130494776941264932) (lf 7047274535) (lf 7047274535))) (node (node (lf 43432789811215) (lf 112155286855696) (lf 9076680890955053170744) (lf 43432789811215)) (node (lf 64324987297813) (lf 6346391613663047041048) (lf 64324987297813) (lf 64324987297813)) (node (lf 130306155323589) (lf 98967723868206) (lf 130306155323589) (lf 130306155323589)) (node (lf 62129856929871) (lf 76974940848136) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 84023517546404981246148614) (lf 107212987547678) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 3825655849) (lf 711654510547943452) (lf 3825655849) (lf 3825655849)) (node (lf 1098999269451923604) (lf 8265105220901695832128) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 1007731) (lf 8559928838321111941132) (lf 1007731) (lf 1007731))) (node (node (lf 1302559) (lf 13690830915) (lf 1302559) (lf 1302559)) (node (lf 12684992669) (lf 7527046288075924013086) (lf 12684992669) (lf 12684992669)) (node (lf 2072797) (lf 1130537656016338952) (lf 2072797) (lf 2072797)) (node (lf 3440925) (lf 9003083042754686468110) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1138823) (lf 3326247) (lf 107762206408726) (lf 1138823)) (node (lf 1466531) (lf 15033983072) (lf 1466531) (lf 1466531)) (node (lf 1441187619047702584) (lf 7379562407478526738462) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 123709958095056) (lf 1130534357884059662) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 110511187370119) (lf 3539291) (lf 17181573200) (lf 110511187370119)) (node (lf 11611185293) (lf 11677319184) (lf 11611185293) (lf 11611185293)) (node (lf 5436416009) (lf 1008923970718318632) (lf 5436416009) (lf 5436416009)) (node (lf 7584161893) (lf 1130538757541249062) (lf 7584161893) (lf 7584161893))) (node (node (lf 1225023080250851340) (lf 918823944382414872) (lf 9076689904751377694788) (lf 1225023080250851340)) (node (lf 6936804533563976614036) (lf 7895990173451506008088) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1712209) (lf 8264961099116549947444) (lf 1712209) (lf 1712209)) (node (lf 7986913395) (lf 107761266884616) (lf 7986913395) (lf 7986913395))) (node (node (lf 7896026205551489900690) (lf 864785697394393132) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 101717040857240) (lf 8264952078723155656732) (lf 101717040857240) (lf 101717040857240)) (node (lf 9076798001593970114710) (lf 117661435084876) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141304157438144) (lf 1153022669072302092) (lf 141304157438144) (lf 141304157438144)))) (node (node (node (lf 4630618117) (lf 3375413) (lf 1153022669743390742) (lf 4630618117)) (node (lf 30239724216359) (lf 900803493189845008) (lf 30239724216359) (lf 30239724216359)) (node (lf 1614019) (lf 1008893184392675358) (lf 1614019) (lf 1614019)) (node (lf 1925315) (lf 1044920335768289302) (lf 1925315) (lf 1925315))) (node (node (lf 7453250302387237781643) (lf 3244397) (lf 8560036937906308562980) (lf 7453250302387237781643)) (node (lf 12819226791) (lf 109958679560208) (lf 12819226791) (lf 12819226791)) (node (lf 1044945627757707400) (lf 7527091331768779194412) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16040943819) (lf 1044942876092203076) (lf 16040943819) (lf 16040943819))) (node (node (lf 10182836929063844724740) (lf 783715955829489692) (lf 9076897090125446414440) (lf 10182836929063844724740)) (node (lf 135802102669491) (lf 105563317338136) (lf 135802102669491) (lf 135802102669491)) (node (lf 53331750363153) (lf 1008905280094470196) (lf 53331750363153) (lf 53331750363153)) (node (lf 16443662517) (lf 7305658325498614562824) (lf 16443662517) (lf 16443662517))) (node (node (lf 84122774184073) (lf 100066497511478) (lf 84122774184073) (lf 84122774184073)) (node (lf 1564843) (lf 7896125283639350624284) (lf 1564843) (lf 1564843)) (node (lf 104576584825608356753915930) (lf 9298167937122211463254) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3514795) (lf 90169483231246) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1543577607) (lf 3547567) (lf 101166210285606) (lf 1543577607)) (node (lf 57728185999399) (lf 1134992876326060048) (lf 57728185999399) (lf 57728185999399)) (node (lf 13758931077) (lf 95662746484776) (lf 13758931077) (lf 13758931077)) (node (lf 16443580645) (lf 15838961772) (lf 16443580645) (lf 16443580645))) (node (node (lf 112710479093893) (lf 3219847) (lf 7305739406784581795878) (lf 112710479093893)) (node (lf 12282405043) (lf 138546787516432) (lf 12282405043) (lf 12282405043)) (node (lf 59928551661581) (lf 963864884029276204) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104127639725) (lf 1130537662458789992) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 6641530511650192507012) (lf 1134996726765027356) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 9076626847213796245654) (lf 9298167903037351002136) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16309182611) (lf 12214730806) (lf 16309182611) (lf 16309182611)) (node (lf 1112522164304265398) (lf 1153029265873731592) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1286173) (lf 1135017068199903304) (lf 1286173) (lf 1286173)) (node (lf 4094074909) (lf 810734797835272222) (lf 4094074909) (lf 4094074909)) (node (lf 1810525) (lf 1130504670667014152) (lf 1810525) (lf 1810525)) (node (lf 3490065) (lf 8781478919489890746382) (lf 3490065) (lf 3490065)))) (node (node (node (lf 11208417415) (lf 3457357) (lf 108864805060676) (lf 11208417415)) (node (lf 15772016811) (lf 112155286634512) (lf 15772016811) (lf 15772016811)) (node (lf 4899528773) (lf 1008911876090232872) (lf 4899528773) (lf 4899528773)) (node (lf 7986798663) (lf 1130533259848810532) (lf 7986798663) (lf 7986798663))) (node (node (lf 81605370651179753903570950) (lf 123158389325840) (lf 8560226100085774745656) (lf 81605370651179753903570950)) (node (lf 93091568025198314593222676) (lf 9297870665461944008728) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 121509793800333) (lf 100067235512366) (lf 121509793800333) (lf 121509793800333)) (node (lf 13503516619794991923246) (lf 6051171642093026263048) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 118207768879251) (lf 10940039198) (lf 118207768879251) (lf 118207768879251)) (node (lf 4362543157) (lf 810733698323644444) (lf 4362543157) (lf 4362543157)) (node (lf 6376054855) (lf 12885819456) (lf 6376054855) (lf 6376054855)) (node (lf 2072701) (lf 91268860657676) (lf 2072701) (lf 2072701))) (node (node (lf 10551960982613777399822) (lf 117660831105102) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4362592311) (lf 774706004842872862) (lf 4362592311) (lf 4362592311)) (node (lf 16980353181) (lf 140754333794312) (lf 16980353181) (lf 16980353181)) (node (lf 3359007) (lf 1153003977911222292) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1204363) (lf 3309867) (lf 129752439291926) (lf 1204363)) (node (lf 88255274378863047984037892) (lf 917571) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12953575609) (lf 8265006123018195828766) (lf 12953575609) (lf 12953575609)) (node (lf 140752589652176) (lf 1130504671472320532) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 109960357789828) (lf 3473761) (lf 135255500439656) (lf 109960357789828)) (node (lf 15906218125) (lf 1008905279020367888) (lf 15906218125) (lf 15906218125)) (node (lf 128106595147973) (lf 1135030259721961512) (lf 128106595147973) (lf 128106595147973)) (node (lf 62129453998121) (lf 1130512370469748792) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 1543675923) (lf 107212584894488) (lf 9076843027138708570180) (lf 1543675923)) (node (lf 9002857884217955877012) (lf 6715425574329711493144) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 53331750412361) (lf 7896107282434980642868) (lf 53331750412361) (lf 53331750412361)) (node (lf 16577896691) (lf 129751499767816) (lf 16577896691) (lf 16577896691))) (node (node (lf 1253401) (lf 11544059948) (lf 1253401) (lf 1253401)) (node (lf 499755) (lf 8264961085922410414108) (lf 499755) (lf 499755)) (node (lf 5839069209) (lf 13691125836) (lf 5839069209) (lf 5839069209)) (node (lf 3162371) (lf 8707800028486463782924) (lf 3162371) (lf 3162371)))) (node (node (node (lf 9463472261) (lf 3408183) (lf 9076843001849941131286) (lf 9463472261)) (node (lf 88859811120685952352403462) (lf 1008889885857349648) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1613893) (lf 963857189192777758) (lf 1613893) (lf 1613893)) (node (lf 8929278100447367282850) (lf 16845668388) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 24740957888523) (lf 3244399) (lf 7305739405685070168100) (lf 24740957888523)) (node (lf 16040583343) (lf 112157702848528) (lf 16040583343) (lf 16040583343)) (node (lf 5302231115) (lf 864785691690139692) (lf 5302231115) (lf 5302231115)) (node (lf 1941613) (lf 1130531063107223622) (lf 1941613) (lf 1941613))) (node (node (lf 99516339626131) (lf 900827138327379996) (lf 9076897093423981297774) (lf 99516339626131)) (node (lf 101717107859607) (lf 918817894384107544) (lf 101717107859607) (lf 101717107859607)) (node (lf 101553901283135817486237712) (lf 864791189248278582) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16443547829) (lf 9076545756577952743432) (lf 16443547829) (lf 16443547829))) (node (node (lf 828746454143238280) (lf 12214362166) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1466523) (lf 963856087936253980) (lf 1466523) (lf 1466523)) (node (lf 2056413) (lf 1135030259722092640) (lf 2056413) (lf 2056413)) (node (lf 3211529) (lf 114358739402766) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2617368583) (lf 3260741) (lf 130853024677926) (lf 2617368583)) (node (lf 57727112224777) (lf 864777994168942608) (lf 57727112224777) (lf 57727112224777)) (node (lf 98531217785703672605851654) (lf 98961281417256) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15906676933) (lf 16846323828) (lf 15906676933) (lf 15906676933))) (node (node (lf 918820095354028164) (lf 3441021) (lf 1153022670817132582) (lf 918820095354028164)) (node (lf 16308953267) (lf 6346382606463792283672) (lf 16308953267) (lf 16308953267)) (node (lf 100344827939109294114947084) (lf 8265105209906579554348) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 130307497500845) (lf 140754334580840) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 30238650343447) (lf 10469531676) (lf 30238650343447) (lf 30238650343447)) (node (lf 35737953558581) (lf 138548666662936) (lf 35737953558581) (lf 35737953558581)) (node (lf 16443482309) (lf 918839882334961728) (lf 16443482309) (lf 16443482309)) (node (lf 7986815033) (lf 1153030365385375752) (lf 7986815033) (lf 7986815033))) (node (node (lf 10478164998020038606860) (lf 112163272900684) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 8389107741) (lf 86866653413406) (lf 8389107741) (lf 8389107741)) (node (lf 8389369933) (lf 936833943771676680) (lf 8389369933) (lf 8389369933)) (node (lf 3162391) (lf 8560172033800502018062) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1122313) (lf 3408207) (lf 135253084520516) (lf 1122313)) (node (lf 59926403964965) (lf 810742494416699408) (lf 59926403964965) (lf 59926403964965)) (node (lf 57729796874311) (lf 1135017065582231592) (lf 57729796874311) (lf 57729796874311)) (node (lf 16577798375) (lf 1130538757407031332) (lf 16577798375) (lf 16577798375))) (node (node (lf 783713206178758790) (lf 138551552344080) (lf 8707908139066776682552) (lf 783713206178758790)) (node (lf 99517816152213) (lf 900803493189976088) (lf 99517816152213) (lf 99517816152213)) (node (lf 8707800064226900869260) (lf 918829989012013102) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16040935598) (lf 81372987424776) (lf 16040935598) (lf 16040935598))) (node (node (lf 100615582834823) (lf 107214061027368) (lf 100615582834823) (lf 100615582834823)) (node (lf 35737953443865) (lf 1008892084880736284) (lf 35737953443865) (lf 35737953443865)) (node (lf 65426780905495) (lf 13422411848) (lf 65426780905495) (lf 65426780905495)) (node (lf 114852565098911132447113276) (lf 114358605185036) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 855771350710796430) (lf 138551552344142) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4228309023) (lf 7895990176750040891422) (lf 4228309023) (lf 4228309023)) (node (lf 6510338079) (lf 1044920335097200652) (lf 6510338079) (lf 6510338079)) (node (lf 3490079) (lf 127553281785876) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 7158066364012550996100) (lf 3457325) (lf 6125057705276382412822) (lf 7158066364012550996100)) (node (lf 125906229502117) (lf 16913031292) (lf 125906229502117) (lf 125906229502117)) (node (lf 141300197728441) (lf 9298059819944828796958) (lf 141300197728441) (lf 141300197728441)) (node (lf 1990885) (lf 16845553686) (lf 1990885) (lf 1990885))) (node (node (lf 1138699) (lf 3162467) (lf 17181802604) (lf 1138699)) (node (lf 1433647) (lf 900825483422728208) (lf 1433647) (lf 1433647)) (node (lf 128106595147913) (lf 16912449576) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638249700) (lf 1130533261190987832) (lf 15638249700) (lf 15638249700))) (node (node (lf 12013723795) (lf 10939990040) (lf 8707908146763358076998) (lf 12013723795)) (node (lf 31339772698647) (lf 8264952076524132401176) (lf 31339772698647) (lf 31339772698647)) (node (lf 53331750412305) (lf 9298077846437966217268) (lf 53331750412305) (lf 53331750412305)) (node (lf 16309182643) (lf 6125057697579801018376) (lf 16309182643) (lf 16309182643))) (node (node (lf 31337759301641) (lf 107214061568046) (lf 31337759301641) (lf 31337759301641)) (node (lf 417835) (lf 7896071240443822080028) (lf 417835) (lf 417835)) (node (lf 794649) (lf 14362001486) (lf 794649) (lf 794649)) (node (lf 3227907) (lf 9076842996352382992396) (lf 3227907) (lf 3227907)))) (node (node (node (lf 10000375941) (lf 3391803) (lf 108862657576996) (lf 10000375941)) (node (lf 1035927981531652258) (lf 85764591550480) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 11953940559313576148996) (lf 123155906297886) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7047258149) (lf 16845832248) (lf 7047258149) (lf 7047258149))) (node (node (lf 42333143965709) (lf 3408241) (lf 1153022670682914852) (lf 42333143965709)) (node (lf 12953444525) (lf 123151745400848) (lf 12953444525) (lf 12953444525)) (node (lf 15772246155) (lf 900814488709169196) (lf 15772246155) (lf 15772246155)) (node (lf 68727060930637) (lf 140754334302278) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 99516339658901) (lf 89620667285532) (lf 99516339658901) (lf 99516339658901)) (node (lf 135801968418983) (lf 83570400542744) (lf 135801968418983) (lf 135801968418983)) (node (lf 15034097868) (lf 109963377180726) (lf 15034097868) (lf 15034097868)) (node (lf 7986667575) (lf 8560117987306438590472) (lf 7986667575) (lf 7986667575))) (node (node (lf 101165338640520) (lf 105564055650368) (lf 101165338640520) (lf 101165338640520)) (node (lf 2056347) (lf 963856089681149980) (lf 2056347) (lf 2056347)) (node (lf 2056415) (lf 1130480481410842632) (lf 2056415) (lf 2056415)) (node (lf 3195149) (lf 134149948997646) (lf 3195149) (lf 3195149)))) (node (node (node (lf 4765048839) (lf 3211591) (lf 108863999754296) (lf 4765048839)) (node (lf 10920940896786378424328) (lf 86868935032848) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 118210990497927) (lf 900819985864507432) (lf 118210990497927) (lf 118210990497927)) (node (lf 15369543845) (lf 16846340214) (lf 15369543845) (lf 15369543845))) (node (node (lf 1171471) (lf 3383707) (lf 9076843010646034153510) (lf 1171471)) (node (lf 64324987412501) (lf 702645109988229144) (lf 64324987412501) (lf 64324987412501)) (node (lf 130306155323595) (lf 9298167914032467279916) (lf 130306155323595) (lf 130306155323595)) (node (lf 1067481769849749676) (lf 1108016358472204398) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 47830836371463) (lf 864780749256523806) (lf 47830836371463) (lf 47830836371463)) (node (lf 35737953558569) (lf 7084261378811794538524) (lf 35737953558569) (lf 35737953558569)) (node (lf 134155184259268) (lf 963875879145553984) (lf 134155184259268) (lf 134155184259268)) (node (lf 958521) (lf 9076842994153359736840) (lf 958521) (lf 958521))) (node (node (lf 990878240020267148) (lf 112157702848579) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 16980123837) (lf 10603528222) (lf 16980123837) (lf 16980123837)) (node (lf 15101305037) (lf 1130533257969762312) (lf 15101305037) (lf 15101305037)) (node (lf 3408153) (lf 9076734911060837531662) (lf 3408153) (lf 3408153)))) (node (node (node (lf 22541666230281) (lf 3178833) (lf 129755660517446) (lf 22541666230281)) (node (lf 11068532865973856059428) (lf 94563234840592) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 57729259986953) (lf 1008918473160097832) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040911047) (lf 1130504672680280102) (lf 16040911047) (lf 16040911047))) (node (node (lf 95668115988614) (lf 1597456) (lf 8781713129760258621496) (lf 95668115988614)) (node (lf 103916265447573) (lf 10200875032) (lf 103916265447573) (lf 103916265447573)) (node (lf 61028331806791) (lf 95665028448302) (lf 61028331806791) (lf 61028331806791)) (node (lf 62129856946257) (lf 6124994647185017716744) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 118208171532435) (lf 123158389325864) (lf 118208171532435) (lf 118208171532435)) (node (lf 94298575369917379513745432) (lf 7895981168451274506268) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 135804653068487) (lf 13422690376) (lf 135804653068487) (lf 135804653068487)) (node (lf 9445872513900345131228) (lf 134149814779916) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 8191210140077751713934) (lf 117658683834454) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953575583) (lf 7527082316872943042590) (lf 12953575583) (lf 12953575583)) (node (lf 15101321431) (lf 10403037198) (lf 15101321431) (lf 15101321431)) (node (lf 3227941) (lf 17181081620) (lf 3227941) (lf 3227941)))))))
set_option maxRecDepth 524288 in
private def p32079 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f8207fc4310b061a0c2344079809e0144029804d009601e47da901120a20ac4105921120fa03fc34290830eae417c19b823c81ff484483e820b2412091482f83470eae420a03ec63f042d01e60278051009a012c21880791c3a3e8c80582b10d0e03fc23491c90c06100c0fd407982120144026804b00f23edc82982b10d0e4844904807ba10e1d84830407980f601e403e8051009a012c8ff86872412480c90b9211242a3ee2901c68724120ac490192158ec23eca904c20b2429480e105868705623ee424d92032411485e8e48687086203fc0c38468a42b0cdc1215203a406090a909c49b0d45155e2a885570b994846105867b04810aee05482bb01ed483e327869ea41b0b5c1e0520b8bca13e2904c431093619e42335207859e0d2a893c3cb082143d689390ef0eaa43d2893c7610eb2449a902c27505853f9608c81909fa748047f287611fa5480e0bd8af6a4031d643aa8fcc907722e441d51ff809647d482a8431240211a434191fea403012c8fa90550b0647fe3aa9058a3fb10bc1048049003d47ee273853ea3e715142e64e0f892e47ca3e9c8cf0fa538367078e0d0b9947e632f804908a121664488858a3ef233c3fe51f5893647ce33c91e49007046c1e047a78f4e200a057c1cd015d47c615782a90781221645c8884a3df02ac07c44638862118a8f2c43108c9476e21891e48f631fe430387b111391fbe8ed87eea3db14248f5c7ad0fe947a600b818aa3cf1aa437851e58d0e11928f1c6850485478608f818aa3bf04640c551538bc6454a8eec3e703c121d62fa85d50a12181c43a91db91be224a8ecc1490272007a8ebc135028a007a8eac62d0e7107862f481e0a3a717942b051d18d06473e2188468a39b46e430351cb88621a1c23451b7838e46da8e4c20b0d0e09128e3c5df0a7613d28e2c5450acd1f0646387c0a36b071c8da51c391be21d23eac8b90fa922be46388aea383177c27a51bf8ed21e128dec8cf10a546ee343824290f31f9444a47ad8f5a21e240dc8d5103546e68b088949a37071c68d51b78bda46d61ee81e2a36721644488800a36317ac27d488390a6233c44151558bda455268dc5ef1a3546be42988cf115120c60e481cd01f1047629d811d0dee35fc67a8d770dd60b1421188309a370fac0f14d198e4e0f443b947a98cee1a72352c61b0e8d04763d4811d0f1214ec30486050bbe108c21082bf0d4a2eac660c14b0829273e3ad875f20c51a9635189cf10621a946618d1b0e4e3602352c6a30d4a1ce438b8b7196e2418c3ac909696e31d843aa906a8d4b1a8c30d861f0c72196c32e86550d4a1d84832903b0dfa31d466082131a311a9626190631c9639348398759084e10e484b88530e8a1e742b58545110617342d184e106fa078c5b846a38d46186c3524831a0ce1d7c3b090a11062424a4e7d1a723521a9439c8cc31a361c9c4e74cc3a0d21d8484a49cf939e31dc661822506e646b6109903aa353189c31686f0a34f186c30e86f0a33f1fac46d518d8cfa1d1a3d4c11d0a761e243d48d7e91831eb4460518787a646323d4c50f1b021d942ed83d7057e31e466286950d82458c3ba46f9a2c207f61e7919e823b1e3437c853b0c12177c3d48d55023a071c5d5411d8ed2143c8c98bab22aa0fac0f18415234e469405884e10192173408e801f156607f406f806900c2043c3e687ad1092104c1aa837b037e2cc20fec1fd1aee46a46629187184146ae1da82bca34f033c0f151a5841a083c1e047a98a7635542ef86090a761be43c691a50ef61de43d448318c9e1a923d4c50f234e46943b482c704ce35fc1e48d77156631e48d483790d2a104c42288490f521eb441887cd021e02c414e82110cba1a94725906307820c1416482eb1a3546a606f80e722d230828d3c723234b0b1c8d1c76907d21b643c3517d8eca45f28d0c061012e001c07c519f8eca176c3938772a33b1eb43e6810ea33721143f2c8d50fc91f3e425810f0f5f1ebc3e7519981ea07f28cbc845232b23544185193886610d42e65163a2c61c2a8c8c1250e46158a469c3cb07e61b044695187878e461a8c7c6c1050546362ed86c10ee9462e1679184a313039c8c3c5fd22bd461613383e1078145660e185db03a9234e3b2836f0e4e10343b888bda2c221123d9c76507aa1b0438388bd117e1ecc3d4887511a61dd42d29158a3070f8c8c0c13f082945fe55680ed14b145f62ed8772a2f7051c0e05179839205cc0fd51778c9e1a728bac7fb100b233440246f98a761be4559489f81da45d237cc89f0df210148b7c40905891be62ef8c211aee039c2fe915f078e0f248b746f78dee189437c51758dd63ef244fc41b1aa903f607e800f01fd21363d8884c90571ec441547998f32227c30c5173880a0b0a8b8c177037d45be5d59155198945b60a381ba904b237c412516b8232007a8b4c1c903f9459e2a28562a2cb1c1c3ba9163917e458646a88d2a2bf07141f9841103de4576421915b91be1fba3fbc89b0fed45662d3850ca2af0e6c1415155838e034c8a9c3e703c545461e481c3082202f442581d70fd71ebc3f5514f838602f40eb914d821e452e3f288d50f91452628e91478bea181a0f0c1c70282078220ac1c703c1104e20a8395082545160e185d5079207528a1c1c50bee0fcc0f651418dd61c2289fc4bb09e544f61b083ef0825) (ReplayFast.packedGroup 6 0x10fa9a6c067269719fc8f2534980ca024a96dc65725b5462e200918aa68f0194965480f9082203a9a2c3072687108c1c953418b66161299fc4bd09f10cae19583c0a67b108c1c8533580c24cd299dc67d0e894cde0319336a47b48f434d53398322005c07d533783220024049533581264cce00380faa3c7082c1a391e2a5574aac34d53318f36217a19cc20b06721a1411f42438416090c120832b23e14b2e10592ca887f109c31e843ea65f466c205531f88524c7a996c297058d4cae158926ea4fb01cc8e546fb8df61d122acc55924f94ca6213843e846b080c11a52d78d5a4b5a993c33707214c9619d8748a647040c043424580de082c1a38244a377082c8dd5321804a069c044531f8ae611628ddc33723754c7605385cca6370c6c3a452cb8d0a4b2a98cc717262f1a143a253158d561732989c7790db522ae3dd88ab0d354c46429808882cf045c0ce8166a61306d498452398afe48e2987c43100e2160c233530d8bca158a985c67908cb10c40338464915b233c45648b7918e22da984c039013120f646f883d07414bd628292f526094c1e326808aa60b19ac282845682d303940b453038e2e1d1a980c4310cf2127c23252ff841646ea97ec80901e14bee0d780988ad300e404945658aca16cc2b452f98ce6017c21483690b324af49588458a5ef0a9422b92f581e21f1443052f38bd2077a978c64f25a14bbe2e192ed8b7a1612975c67b25d3129494952e78066045c21f816710a21f5e46687d6a5b710bc02192da8ddb141437642ff85fe0bcc1e0429b85361b72972c6a70d914b8e1589210a5c318a4315801ea5bf0a7c07d52b1a562219296ec0170012035296dc4f108a14b6627784e50b9948e62bc85cc916748e445952d785560a2c05482728cdf014c33752d58e320f02911c7790f190d1619f83450781228646788a10c311df636d86df0efa488a969c64d25a319dc34f52cf8416090a966c679092e4a4a929c8530109023610180510ce2494a045c6a90dbd0006045800101194b2e19c8242a593109c014843e9fcb06c47f246f58cea1bd2963c7e50fe148fe13783c090a748fc42952c580521632961c7170e894b0632792bf8cf61a7a95ec2030ce608d295dc67b241119be214866f0ae2116295cc2b324214ade2b58748a56b0a4c14483c0a56746f442f52b191222032957c5bd09e54ab614b84f101b11bee31686faa55748b445352798526076493c458d884e191c21f458b8b1616ec2c651db80e6476a954c5450b114a9e38b865b0c6d4a96214845902ca1f6c43147b981120d4644887b8869f0d3c1d68350901320243e2c8c70f894a8e004800503154a86002818c88c310c423047db91721f6a18cc06d08c90c5618c83a506294a7e2ee929d8bfe183a8ddc07323754a6e0ba86030b114a660a085e90ac54a5e29d86e2a52b1284949c6510d3932a61e583c5078e32a2948c0370126003c06c41938356069c7f9418f832600440c7528fa51e4a44821825320c54a4612b825920754a3e78a8f0d04aa3c22946c2090082088a945c37d06f22c62944c119029d1b8e2ee860e8dc31b8c30e86e0a50f14ec2ef84fca50b1d942eb80c124061b1414188d9103f230c40f52838f1a1852411c84f10454a0613082a6a4ff197c115527d8aa617323d9c5210f6549ee35486f2a4f3028c06a52778e2e1ce293ac7170cb61ce2939c5e10f193f8e19a832f07813f3620083489f3b3f8c7e64f8b823206327c3cf9d1f163e1a7eec61d0de53f462908fdc9f9b3f343ad8fd09fc71d843af8fe29fbb03a43758fdca4e31484299852b1b0544960608bb0915721044554f9d8ec21d7c7ce4f8b8eb63e2a879d0f3224a1d7c8774217840200b413d8216a1e71d843ad90f2a4df028c07d526d814603623a6c7690f1d1d263a486270e99499609c9264a4d7180c0c842458d0a091230bc0fb04d2028c14e46158c2e16c430a4839919620e2934c73f164d153e2a785e90272158a933c5e90aba1052932c5e90829498e3a38745068e161a930c33b0b0d078e0e381e2a4bf1804307525d8146035a92dc1cd038e035a92cc0a301f1495e179814ea4ab0834134801e9bcb1d446f2523b80a648ea929c321046949460098636a49f19cc22b524d8d021bd222bc42908ad441e3ad8761220d492e0da8392a49319fc37852478852017c22c5245859e0f02921c8050f69490604387fd8ffa48fe46787b6a47b2014453487fa45a21fa91dc42908ae021c42ec85d247323343da52378022005c07c51658eca459238dc6370ed61c6c2e652358cea1a7a919c2012366086a918c3f1081923261e4840e8f571eac464443d884e10f2917c7fb245b233442e522b8402085a3b8c7650ee148a617a83c0a44f396c3aa8e4aa44b109c31e84830879488e14583c0a443099c05480f6a43f1cd43c1521d83f6101437b40dd896e174426940db81b6001c06e5179880645e290dc5e5088613d290cc1c507ee055c0f65217838a0fe407681eea24f0fc489352158e621cac31b520387aa1b143ba45a78c0e104426dc8991136212a0fdc1c903f5135626a85a709b51e162f58784a3ff1da43c187850e2e195431b409d841200ec32e83050451026e04e800501353e8e031809a8f3b005c008860301f11e6e001879d0f35387635784c08fc3029c27080d881ff01c407f44699196)) (q (ReplayFast.packedGroup 6 0x1a14120463984de18da077c0ef0eba4d1c82586390ea220423aec0ef20761d743af8811a58241223aed03b20861d5c3ae904b263241223e2d2b326091e6e31286da883f0c0420f83928c73410c99e8755268e412a2b7c59f0b222d1a29ac5bb0ac1131e8d39234898b19d444d40ef81de3eba0b4c573203d03be81c85351ae611ac820903f26be217c8de850101de129424f856f02d2131481e900926d2131c7f8879b209619dc820869f0c72193421c84c920891e6e3a89049268a4132263c6730852015c1018117033a131a262d0410ade35cc252868b08d601dc262903c82d341049af8867101e218c3ed867300ae40ec804936902d115be031887e8a6b35cc0cb846b208240fc9af885f0ce614042148057040603bc252849f0d1601dc85981b3036a40f42628ff120124da408b84c780661e6c07088de898b0d543e290410a6a29c426384c504be204455e85730ade15b47108e25105942ce077903b0ebe1d6482492f1209540fe6b980ef093e40fa29bd36d0a6d03be07790c51ae610dc25490430eb61d548259389209121fe45c9363271d03be07790391ae6114c254846b20861d6c824855d20824d7c43187db08a60164821875520124da47f8904b2636059a3e2c591157903be9cc80ef215e1d843aa90ab216621fc85a40efa082018c45c93630a0210a46b9846b26be217c43087c501dd4e660d9933da0861d8481d50c59ae64cf425490c300ce1d548e890c4a67b35cc24c903e90ff0cec99e4535a49e21fc29a5397852e4a429cac29f05814e3e031938ea50b108c162411588460b1a077c05704063db405080ef03ce06347c58115250a3fc20b4c1a3063e28d40b48236a7270cb40c85391860e157a9c7c093001206340c8840322d22af451986010b262afa9c6c82d0fc5058e0708162a71717742b053898d064b0a9c3c03326514e1618d8190a70704ec091538187460d4a931c3dd082943061ff81f69ae73ebc9b39263218235cc820537f814e035a674ccfb02c233a29bec065012d4dee33b92c2a6f30b540915263a6ce498a9bbc037012d4dd69598458a6e715842e184f4a6e316f4307536f80ca480a9b6c88110a94dae30081f89ae740fc2808d7326d340fc2b99008a6cf019c231536580ce3462974c67525d1498e9319040a54f12f40575199899610f2860d19900c6430468c935b006e4d94820519980c6430468c935b007a466482050c1a54e41049ad803d006e43049b2d363155a3ebc280903ea6c73ebc0828f6ca183018c86052a780c6118a860c463254e431c24190c0a6b7018c04b534f9086103a97ed1bd26514be63328456a5cf18f434d52a788ee11b486152a58cae1142942c02b0f35498e23a903ea4af46a499d521f88062026300916881e303c44048232a4070acc3408240a333120423a90c0a31f0a9497e8236a30f1f54001514f8d0e119a68cc67908cd1df632a877c9987067497349cf8d0a498a46fc05d254923561e9914e8df719f437d46ed8cd61bb2467c5a125f123361ea928491970f548c748c7939e330a461c42f26b522e601b8092914b018404948a38cea1a8244dc64d0d3d226621792a69123046c92b407d840201f2447c765240522363b4921e81bb144406e41d5838607520f4c1c503d107be0e281ee8eef1d943bb421b8402086a10cc2010431075e0e181d683a3070c0e841d38386074a21cc427087110ee213843a8883109c22041f1838a07c20f6c1c503d907ae0e281ea846f080c11b4231840608c222cc42908b108ce1018232911710148cc48898eca461a443c7651a311dce3b2877288ab10a422a445b8852116a3bac7650ee9213e243934e8ff3213c3fc47ed909e1fb23e8c84f0fa1206644d881890f7226c44c4871913621ea420c89b10e11e8642087a08f4b21043d247bb90821eea3d1c8910f45219644888648fbb22443ee47c391221f0a437c8c310dd205646188148f9b230c3e64833919620ca409c8cb1025205e46a8816874323541d0486d91aa21b2416c8df105920d646f8834859b22e416644b9918e12e2440c8c711011efe46787be8f2f23343cb4619914a1862434c8a30c3116be44785ae907f222c2d7482d910e16ba40cc88d0b5d205e44485ae897321a425c43a1907e0e82166c82d0599099640b82648f43206413240038f42000a3cfc79f00051e5e3cb80028f471e8c00147a58f4a000a9b0c62d0db94d7e339805f0a02115a979c1c725e54d7633f8460a60b016498252bd80be4af2337c47d0cdd0c662188318a4ff082493f42178c8a085a927c05f249d38762198e1c8f0b1da43c252178bfa485a904c06f24110aee03582baa2a7071c8a941238396048a390c76b0e4109ce10682728483082c120423f841608fa260c433098107760e381dc83bf071c0ef41e5838e0792115c209045508a61048228844b082411242278412089a11ec20b04791ad63b686b48f071da43c147818ed21e023bfc7690efd119e218846685b3083c16c42238412088a0fcc1c903f107fe0e481fe83ef07240fb47878ed21e1a8bec3d722f911462178450a3c701bc8f1530f8d064c3a95dc06f25754b5e10692d6a5c701ac97151c980e647228fcc42f23f1468e2f591a2a6b713a42285359876a0ebc1a55357803e18a412053558a8a16129a9c16b003d4d4603391ce887f121c21f534f8066) (q (ReplayFast.packedGroup 6 0x2aae32b803d0946539a37ac6a90de929be0e581cd085e00f400f4a659556291c0618a7a947f28fc53780c314c953be104803b003d47568ea86dca94f0114a5354ed808e4a22a75c05308b14e460e581c70b72171c9c8814ea9d3195ca73c4e708a1538e029825329c5539612694e383560222970c1cb039a4b82a70c21710020d440004e738ea239caa6fc3f3081d53760ac81ea911b179c1f2888ca68b1a1c0399344a9b70c1411254d98186075aa6bc5110ba2030c0eb94252991535632b86550abd1abe3b686af0b99534e2f480ab014617341d581e2a9a31754a1b54cf9a3600fca4e54cd82fe061400f54cb8a8a1582a53c30d294d53262e8946c8e5b1cb43998636a98f01fc08954c58806180c0c381faa98717cc6b454c1896612ac33c91cea97f1754a5754bd880605cc0fb54bb8c0605d40fc54b98c0605d40fd54b78806060c0fb54b58a3e17d4a59c5d5295e52c643c8606850b170c2de858885030a141cb8280a95f0f4c05e81d6a95b17dc60d54ab87d61e0aa38c5ef28e152762f7949ca9530f1ca394f279e4e432412890b0a94f1974115549f8bde527aa40c3e3290152960a08560a94705e40df54a18bc6460aa4fc13f293b0fac20a549b87d6346c275878484ff1c9c1ea86c10ee2235c46c8833103e09faa3ec5e128f95266342823ea92f174c443549584c22332a49c54d024552461fe82c0a91f084c1b98695084642e2a46c51d1559522e01c8096a9130f7c3c4940aa90f0f7c8df548587b20e1c212548380d608f2177c3cd04260dcc1775481827e0772a3fc659044d511e0929446a8fb1e248df547b8bae1dd240ec06f04790ba61e682cb06b2084c174881d050920a632c82248fef1fdc41454798bba50b213fc21304fe0e7e1cf82eaa8ef0f7421254758cba19643c3547384c20a0aa38c3eb237d223e2eb888ea8df0fac0f0481d90662072a36c4b709ad51ae2ff8612a8d31954045546784723f3237dc349069605ec37d543da87a22faa32c5bd09f1518e35f840d28c322f43ba545f8ac651762e184f8a8b72104268545187a2514241cc8390fe5516632d8450a8af1a0411f54558bc61052a29c54902455146176883311ae1dcaa27c6950e15513668d85ef052e46faa25c6b70ee951262a28586a88f1c8c189450d896e1432a22d37109f1510e0a38312a88314f430a543f80e2477aa1ec86d09ad50ee3009178a8731a0c230543782520752a1ac5450abd50ce2d584d6a863178c931542f8b76157aa16c5ff0c2150aea1284d2a853177430854278cf608faa12c86f0fd1508e34184649083210446d54218cba0892a0fc4c10b99507646c886f09ad506e2b1855f2833011c9525417808a088aa0ac7ad0a11504e3298224a823178c8da540f8bc6078aa06c07108c5502e1fd8385084950263e687f4a80f100419582bca80b014423e86730112217422c5403835e3e2aa00ca33145203b451153ff8ca600ec11353fda6ca127c0bd8098a6cb127c9b2516b80d245aa9fdc67304654fe608d82d8904f18fc01387b70f6a47dc402807d04323fc41e6826107e90006044807900010fd633380511fe208d416583f50742209c15353eb8a4214ac9f553f7805206ac988d3110b194fd6329869e887f00949908853087d4fce327923489df010c2778450a7e300942449328a7df010411353ed88360f029f5c43d25674acc92753e98ca648d23fec7fd04314f5602293d4a7cf192c80453e58c0645a238cc71905b14d1632f804926894f8e022865d061a08a29f0cb3f0a222d3270ec0a71c391ac614386b104e54f7e0148088a7bb0ac416053238046013499153db860a08a2455c0230cc60424380c7011156021a955c6630e0213fc95548c38ca2128446153d980924db2461c04311854f5e26b886f107d4ee632893b8a7ab194c9e9c30304514f3e17193cea7a3192c21e53bf8cf24efa9e0c66d0046040c9e053cf8c9208628ccc64b23314f3625d86b4a7970b3c1a653c988d61a8a9e3c66d0465317e1a7831f18bd45de33c849722ed4f160398242a78719b4028810727830a94043924304654efe24d8318a77b4eec121861b0452089c178828723e20f04198823ca7770a3417e8222a773125c22853b78d0e09029dac28707814ece15a841705894ec60118103275d115e3358053004613fc08493ad08ad4ebe0269305275b217404247bd8f2e1ef406252aba556115a8d7c43d235e1a6a9d5c061014635ca9d4c03305c208629d3c05b063e08d29d2c65d04514e8e2d88588a743051c8b3539f82de048a9cec03b00ca4db29cdc653044d4e662ee8561271f16ec3075389806a192c99482e110b61e9c10c53858c9648ac8d99328a6db19ec3299345a59e0904114918b044d4cf632f8228a66300f42518096a63f197c113531b851e089a98cc0630366024a96fc4292662237a912c03b0445463e3d2886708b54316281866d231d42ce033849f012d41260339300a08b130c29e503f807a129404b503d827e0f8c2f68414a01300d49944ff18cce09441194e258f6e1ed48fb8805043248ac1198235079a0b7413083f5074220dc19444fd80a2094499044f789ee16d427e4e21900a35cc95e8017270910ee019843a9ae719cc02f880525be08ca55ec6651152229c8de922d244a145422b48df80ba4c7a43fc57320412046167830e8ebb) (ReplayFast.packedGroup 6 0xf4ca6b547d80a25392a26c47d29c5511e01694e0887f121c21f53c58d0e4f1297ac05925e94aae23b92aaa783015c9e054378a8a5292a01c51129914fee2fd94dc84ff0dcc13f53dd87d251329e8c3cf286d0006011800089fb124c27e445788f2115a8ccc02d23314e1601a9384a727047c9c952ad80864ab2166c2070599099610282648f4308143d044b9885612e2467c37d119d4ea61e992509d530f5c754532b80d64caa73cc0671cf14e4601a93d0a6eb017c9fd531f8cba536a962c48925894c2e0319402998317a46605279807e49e297ec3ff1011441e3aa91069117072444552f787ba078214cc6590531046e17d811aa5a7012498f52cb87be51f2958c5ef2955453e039914ea4ff012493f527b87fe52e2929c5d10a4e181a928c5d929b148f63008610a477078ca6780d8a44f10540f180a323b1478e0a481e4a39b0f5c2ed87e522c20754a23917ca3970f940a387350625461e1e3840a9d2b176474a517f86f6104a8bbc35f08253fc60f7940902213b761f181e09db7028401591869da317ec0ac81ec9d7705cc20183489d53176c0eb4e9b8bda078a3c2c6d90f093a5605f81d68533010414c822a89db138c27685cc9d1b00a431e8e8d1d23022497e87b69d1b1994014863d0b324dd4994412f85ce04ba08dc11b0e313a2e0288ff09cf312749bb4e75a37a4f9a739c4a5261539c60318119035e0642736c8df25624e9a6bcc5a10b3e16646bc4e699be2040c6ff4e6580be4aaa717c443096538ae91e82329c4709d403e4e199c8211bc7224e058c963812545d17f1515381601a8e049c2b01b44184e11802a4942702c43d236648aa701c4a129d11ee670181a50f722002701c64b27513796280923a9b9312546e04dc7a39a1dd26e0c4e723f133a60208ce88043393c5fa80211b82381c6e48dc71bca39e46fbc7791bd3108c3c64de5a5a637047038dc91bca092474587511d1937967398e749bc338d41248e389b934b4c6e486e51c0e0a44a8e800507760ec4418950e9b9313147038dc10c9a3a247388edd049a0a4475094db0ea23b6a6e0c64d257e2fd46f08dc11b9219342e083b1076e171c968858906a637a419285751a8d37865fa8de51bc2371c022951c9bc319340e585c10b8e072496881b11bc24e44002818d2a1216126f0cbf50c9a37826f2cbf50c9a546c6f0d2d11bd237945fa864d25a237a42e085c722ee1a8c2628dd30b0a12846f085711bae13fc6cf4dcd80925472010ce4f1b9a1964148802129b654740248df5808a15926e6cbf51b862fd47418dcd1c0a00140358e031bea040c7088df69beb00845fa8e831bea388c6e68e0500e63ad423e806b1c0639b401381a1275e38bca7a4e0580422fd47418df51c46373473680270342013c2e085c725963b442c48e051c2a1ed4042846b08fa453c75a4e15a45a19bc8e58eb49c0b2fd47418dcd038e38ac7018103020e37dc760829709d6036a6fac1cb0b82171c0e4806f23c60cdc8dd85850329373612b8e3480432fd40108dcd1d7654a26e6cdcd244e376a010cbf51c161964a8e8291008a01040108049044a4f746e18e05009a37d474d8df71d5e386424481ab020602143dd885b0876130c73286e09beb013424982591c2a37d474a81a7109e040c9294e6587520edc18987791daa09647544e0b9cd2376c6e4824f1b99381670582591c09371e7328dc71b92091c6e64e11838e07347084e719d1209247384e799cf209247484e839d0653c46ed4e7d8f261e0a701ce0b04ae380a717c681056649ea711ce2f04ae388a734d2f72a4d39967348253049a3992734ce7d049239a2a94ce9b04ae39a275dc2591d753a0ea948e83049239b2a94c25104ae3992a93ce9b04a239f2a78cdc90496371a97bc259049a3a0a913c25504b2371a75dcddb04a639b2719c17b037538c633d94f29c5707340e482b101ed38a60d780929c230a5c06a4ceb898a0af2674c6590532089a5facceb17ea381c71c4bf597ea38f41238ce899d72fd471e8e4b04aa33a25facbf519d64b2c9138e078cf6226a6fec499012d33ae5fa92f719d61934351809125c21a7a5fad2f70366023c030806500ce2fd4675d52119d3549471a4bf58b82171c2c383bb07620edc32684c50f520af41a98dfd1c722fd47038ebb1d720a94192857519d52fd672981c917ea38442b983251a8d2fd6152850519d22fd26fec5c107760ec415e85c70b0e37f47148e2b1c6238cc2b882a529e1549601d951ca5ef4bdc01c803d2a35547e39a8316a5ef024c04d846b114a547c032951d07760ec4a9184c5057a0b0414b8e4900ce019497b8df1020a37faa91ce352a4338e41258e4aaa3f2aac9c8951aaa3b0a44a3f551b8b8e16e42b0551990a64c829edc65d27b5545e428829f100a08caa8ac6530d4145d68ba922aaa27010c274925aaa2300fc06a550f857a0b02a86c03701ad4906920922aaa170ae407e55098cf21a7aa7fc2b129fd541e1248086a9df072c0e694eeaa0b4f6c11495038606158a078c2a50cda140c07855018c76094434d54ff839a07240358100a9fb018441854fb8bb60f5c3ba54f9a2ba103a97bcdff1be239147298e39014213fc335805925ed4ede03993b69157124431f8257115553de40f8848a9eb39c412b8ecaa30f461c09754f38c9a1a82a78c50519f5539e0d085732809)))) (q (q (ReplayFast.packedGroup 6 0x57ae1b3904eabd30ffc1f08424abcf003c06b430188120c02af2c07f191153d62f694f4abc705440fd55478bd2551aaf0c5d7099a1dd28e4d499239208f4037858a9e573cac1258f60abbf0fbc1b0840eabab0494aea545f8bca517aaeec0e70bfa3fc2aedc039061d0c0612d82db0602576c3c8809b1e39576e5a88301010235f2aecc3cb0ee51d363a68e62abaf210c2095567aace3ebaaeac0b103a1574e99781d0aba3051c18a55cd82063d12719c3831c65572e35b8282a9531484a5454f78a2a36826c5c52b1b1552a6aa78bb181ce208212dcbb1027e096ca4e8dba984b53dca544bb184b62ec41678383184955761e483f12a97567c74a52c7a58e3a525d8cbb1058d47fe8c991fe9763096c6dd879307ca1e14aa58bc32aba2ec2aa5c25b2b9a36ec1f287930f0a0d54aa595caab9b5734ae7c79320d957361b18d4cab970f246a48d9107de4cbc74a55c98a7e4182ac0c3e12b01571e39a954caa5f3654a978412ab8b02fc8a655c38a42043aac0c29d0ef20c528e5cfaf284e3ec28c0c735234530968e58dba9817368c421915b2a9d26c61e48e9486bf16cc2c3425b8ede096c1c183550f2a39842098843108a456c8b082c5058e0d7c8aa89b118160f8420291811cc64692605c3cb18165604612954f28f636821afc2c706be0b125f6c3f32a9d096e12d82c696cb2d945f6552daa5a36e25b2cc3b29ca2d925cbcd4929ca2e5aae0c26d078156fe0bc845f0b1556f6421915b2a9e3692aaac5b30b8613eaa40c3790825512e107957ea3030f8420294812302031c06685b10b6e222cad8801e84b70f8412d83cb0ede0b6c1808d7d1b720d7c09f957b1b2a543c34b8c9886bf36e43b782db060235f4298879104ce0f845e385db2896353464c869701060d7aa25ce611cc6462a1afc3cb22ee0d7c42288492aaa4584a2554658eea467c75451cd8b62519212dc2c307c20f2c6838db9224e21148b0947b1b2a096c09f957a84b7341c89388450fca0f2c8e68bc722b2049412d55bb8eda09ac1e051cd87e20f8416783cb082247344225353aaee04420b8c17126a5096e8938849102a21148b0876f05b60c045e3825b22fa08443918314ab73018404b425b9a9a35f464c835f045e020c12d5591ab223412abdc0d32af556deacf9158ab330f841e0830f043a49528cec5fb2b3120868ce87f48f5f1ebc410535b83824d6c0dd52998a8a4a62adac0b1241556ce1fc81eeab63072c1689184ab0f176c1eb95ab03a9550e07a95869083223c4209542ab5b0d94ad6553581ca0fe4a9a55af9f66520c82755ad845e413aad5d19f22f956a640f87e8ab4f110ca65551ba2d2028cab14d8380de0902612cc251b0617f4a8d55a5a2ba07a2ad1c0bf10de5502ad0c37b06c62c92acfd19b0821554e2f29552ab3b4574208559b87e60deca7c8ed0ab3356542085597862a4b4c2b2551b984a546c6c15595a2ba07baaa1c5d70d8a550aac9c01b01f156460728c3aab1f12f4ab1558da14a426437e909eab170ed41d383bb0c7156261da83a70621561e079801eab0b0c441898045044d560e3608cca940f1484a2749b18796281c4d889dd12fe51ec45e9176ab0330eca3d8c24aaff0b4400f557d8bca110ca84855eaaf717b40f2557999d20c5aabbc7af109555d613682bcaadf1054ab781e28c73469431c83c098170fcc1f78c0aaae701049cd551b87e6546aab8c06d095d55be01f80d8aadb078c20a803f24d955ae8cd84129f5f3ebc7dc825704963bb4aab8fb085a70b4c1e05569878246941358636aacf559467e80e717f1559607280e9185d558e0fd916900d203ea256c09309594ed61f082f12769558600b8190aabf17b484784eb03c55576295955b8a7e423aaacc4eb0a7d4d4625993510951555e032823caaab1f3440a811304be02c4108829caaa7110c2795551815209caaa7c0e70bfa07ba702d0791c0a4132aa6c4430ac9552e29f9271211d552617883c0aa8f052c0f2554585e20a72913c5e9244d550e06095418a2a51b2a9fc5470abd54f6060810eaa7709ac9e65539a2fa0494a9bc7230ac954d62fd81eeaa67456ca98c3f303dd54be42287e51d2954ae073915eaa37039c0f743019ada36ec69883cb060254aca8d552da9ca2f1a466c3cb111e233446e839b109a1042a95c7e50bca365474a85e9178d54a620183c0aa4f3dc4267905c860336ec6b6878f0602549ca8dc8452a35549e35b8d6d079645843ba85db2a4d4c6e020931aaa4f2f1c660c3e31981538e0b083778bf607b2180c30129c61c8c6dc837716a2051c2b28443213e1afc6ca550f8d7e14ac8b1947aa9c735b4a71950f178e45f446e884d2a37104c1bc8c98a9c7538c6dc550f9b72427c35f94f51b295406426917e860336e46b683cb06aa104c42287e522c20c04a3d8d95088654045e3814b0ac954262e184f2aa03110c2ed81d5024a1592a7ac3e10296034c0f2547b8d7e51eaa78c69521310c063918307060245f43b98771178e175c36081e51b2a034c67054e98bb652baa72c8890bb6467ca5754e399c25386360909e86ef35b48368377193153761da829ca39b47345e354db853a099c16254d981d236929f5c53127d52af62368abc9d1b11c4746412f806204baa6bc4a726f939b63398e6c9ccb11dc73240f180ae03c2a69c6672a0153260e394d2a957) (ReplayFast.packedGroup 6 0x337c6db8c972c260d9cb28903d1b261b843619064aca32d946a58db7187a087c5e2963d1b45584e64b8d4b187a2d3cb11961296cb2d94af2564d88d64e425b2c3d916ca0e04b1584011f55579610f82c696cb33045b255a18c4e1a7a5cbcb972b4234e25cbcd6d06c22d425a6d62b07b20ff47d5410b969a0d940854b65843e2e5c5b24c3b8d8a364259ec45d09611fceaf28b3c88d30fbc2054365969a01fc64a410b992a30ec6d083f702ae58dc2fe80e70fe6526408584690a2a02c41b2964d1b212e5e5cb8f2d1b4a58f46dc552daa5a3382b27c5fd01ce1484a4c564d8bda04940f2410b821650240f4564b88d21fcab24c5452c8f110c8e956458caa1b72110c22106291d2e342874a98c70c8c631836915f91976187865d044d590e0309258ac83196436e523f8eda48fa462c823118958fe2a285e50886157ab1ec0e70a422084b1b563b8c4a1b72b1cc18302fa007ab1bc3f72a9d0b4e3b582d29e1717948f94f099e2a3c2c1258f08ac6b001407d51259a9a32641178d06999744945c080bf199558ce003809286030c049585631800e558ab17c4231f05588eb118b4eac5b22e401b800f01a958ae10f82c0964b2c9403f8c62ac53018c45c4c25984a2772892c0bd2249589e2a685cc93bb0f1c20847b38dd603a43d949db93b6277400f53ef8cba4fbc187465d861e19741895529859e54a2a9ec5152a79589618886592b09588e03f8c96ac4316f42c3561f80fe3262b0ed40902155866034818aac1f180c0ff436586ca01fc0d64771917a1dc2a6cd4d91a0d58368cd917eac1722f4208560389924e42afdc3ff22d157e62f284f2abe3180c0c381feab571a0c3a34cb1ab5653a25cbcb97196133c63f68cf096cb2d9461e4f3387f230fa5e2ccdf017a2f12796cbc7017a338278fcf2d1e3e095479955eb8b8a16dc2b055e98fd2207c14055e7ac0e3c34827825120c5576e074810e86030c1ca4e421f8602087cad7c7931119566637e9066a297452c08955818bce1e1aab3c7932561559645c80372bcd53fe2f78d1b052e1e1aa4cc3f71fe15196124904e9f5f092c8274fa5815e16d43c34d0584b635b2399c17728cd087e15f8c99043e0e04180841708461ccc6829483047a4afc0378d0703ee3e9414895651f5d3e9610f841707023414a41823d00de07dc18084230e664afc1f08781060a559a682c21f082e0e04682421f857e087a596c6290c5e1bc2588c3671a99087e10f8c988df70ffc212421f8df60c043b483e1043e07241ff8b2d1f4a51941678b110782582c82782872c1e3c32a32c32328ca3c327d2cfa52bb6018c1da88b90126087401c9580965b57a410f432386ce0df4592421f8df60c043b483e12b32106c19182cf043e57ec596928f050e0a3c1e094ff244339a46e1421f859e0f841a591cb2bb6087c71e92211e1a4ad40818f70843f582410f960686475834116823f2932520c11e95570cf601bc1915599911a0c0237dc6fb07fe3264acc8d4d059e2c4475d55998636341c1178db92b5e566434a836720c556be30d823f2c05566611792bf2bd51cce1f087330daa1e0237dd5af2c3a106c6a68c99187e0b3c180876907c2341c5078db901ca1a5437d8b2d2bf257c47dc46fb859e472c37d817702da5864acc4b2d965a4afab0ed5af07c2502c6a655af987e0c6c64c8d0701ca08bc1b395aeac3708bcad756058cee58143a355fd8b7a031c057433987ae3a52180c301067235b2afac3d722b10ce619c841706720fec6a68c9908360d9c8365591a0b60c84836433986020ce46b6546580fe2d4219cc2bf0671472e16783489e730f5c2ed94649dd702c4afe4def833a3be2678c8dd0eed31be0fd806922d1305e04988b900720772596c3e11bdd15de031818a843f087c9684339abea586c9db833906020f8479c8cf118de472c1678383066e2cb403f8eeb1e363c446e18dc51df615dc1e08d67298a305c15d80e51dd93bae6788fa5182e3bac072878f1f85472e6378cf1045a08f4a41806f03ee305c0728e012bf24ed48e54f398702108c11f823d290619ec03781f71f86426464c86952b213cae7958f38ac3757d4b0d83810589586e64c95f51a0a0b12775c06101ee001c4524d0588463984211905b1cc64ed4826824b0492426478e86a3094e129424f908f20f24214325803527d634141178d489bdf087c327831099db3aac76b82591bdd2c461678b11069a07dc342806b04812c460e482cf07c205cc0c195db24224a3c14383c11b8a38fc12c8e4c86470c8c5888ced00fe0d9478643239a9a559477595af06463f02ae6d5cd1f1d58660e68e391ca603dc1528dfeac2f19dc3a356158d261c22b06cd4d2c1a2c445fc807f2c270d940ab900d1e1a5846951806301255836b06904f06ca2d42b07c249207558361178d4cac17582414383c11b8a093471d5609ac12094c1269038ac133c2c1238f08ac0f581c127824d1e29581e82a82591e15581630f869eac071bdc82b96018dd63692afad5f507c23eae3c584249f4b4cd40fb4eeb9dd63e9412c8faaabb70f8403195db012557fe12a9038abfb1fac75455fb87c24d24aedc21d2bb557e6a7f8dfeabef018c0c855f5860235b2af9c1110e121f463e888c4abe30aec1e0559987c20f04acc814324a9488671e8fb3078201a491055ef80120642af6c065259d)) (q (ReplayFast.packedGroup 6 0x352c8be81250e4655346be86970106097a46bd4e11b72326402b8d3111ae4f748aa8dbb1b2a0f4465dc6952a1d235ea708db900ae34c45e383cf11ae1e146ca852b1d2a02fc3f487cd021e0afca6c48d7978e0ffca7083db1b72326402b8d311b7610942ed83551cfa1a5439388d711b61eac3f5876327a22d4493d940b197553861638f2d9e5a015c6988c9919c2084c6dc83dd1b4a1484b2e947129c2346caac9040acbb015c6988c9919c236e413f8dba9e5b326467080571a62084c796965c97431b045d051e38bd20f9c06691e2acc3092c7ac565f81ca3fc266ecc9504263372a48d42110524a3493f941718792f16a48842497872f0c64c805704262f141ef904d29c350844148780978b32641098057209a597441494e117892f0e64c80571786337405e82132cbb3e0c946904cacb702c468d5659856252f2b2bd47b2cab45546ca42ed878a0bb2b29c0cf03bd563e1e284108e371a0c38d55838b7a563a6dbc3f71a99364e13083cd07411dde1e8877699bf049417647af8f5e0a0a61dcc3b1b26337c3618db6987730ec35f9582987730ec66e478587d21e12b28c36d2ad64f42963d2c72a9d593e1f483c0a6b30f3c9ac4d4b9a96456237cc6f9108a58be1b78412ac2b2304b0a435b8bca13ec1ad84f8ac57032c14e56298032004c07b5625a67a0f02b11c017002203eab09c07703710d6e221854086530d6c19456078c3a1ce2682c3d71a09580601f814eab7b56f4207471f8e3e153416c55f1893a0252af7c541211d57a631586310de1572e00b800901ad570600b80d6ab470f24208554b8792552aa7bc36d265e4f429f7d3ef1a0d538e16a834c92ff176c4bf54a78f9e104a9fdc0e727f5527e35b87230f0d51ce40d95ca8e531764aa0472586de461a30cc7250e521862a32c6790c6d4fbeb008db8a4a3100caf842dda8e656a4928427d85ba09f29acc6f9108a0dbc207533d8a92151c16c412b824e04ac3d251d58caa4752935d5a311b148fe3298228a0bb0aa49ac4faf8fda237473ec1fd1a61359e327869f0c4e1ce24bfc97f03f9352e173917c9a7300e40a74d058672467ca3d4cf187ee538a665c61b0e7132260b582d898c7047c16c4ba1817a57a4a744b978fca07525b2c049267920e60b085fb065220e40f64b4d8c9e1ce2588c0b109ed25fe46d87eb27a1246e004801101251b1e2ed83d719e23aa210fc49d0b0d042e00c800b01ad015e5a6810b0d8e015c1aa83812b81015e10f8b4d0d8e58ac0858057058d04de7d7906280af527416785ef12fe529c1f284010ed2071c1e0826d247604dc91f91a5299e346ca4f88ad23e2472c48d80572076413c12496291e19246e8e582cf0696246c396801f0cee018cb038c988d8f042c10f86c715db0e0416346c7843e2d3408582cf0d8e17ac3f9c73512fd1b1e5a683e52c56042c200821f0ed20b3c5d0836501aa07349f74365808200fc187425b81b63e0a085cb4d04b6527c3638b4d04b658ac0858405115a108c5a6962b0216101412d88ad07ca527c6318d1b293a17bc0e48769043e39f45b28f0d06ca1fcc290906109d61e1c17d94a700ae47c4a32903a915b0f94180842484b72c4412d8b971a0a087c79688ac84b72c44682962b0216101410f94b904b6359c3a48d3915da1cfc7c04ba1843e332c5d04b11843e2c4468295ee96232c446318d05043e3222588cd05043e0e1c6708b111a963dc2682d05d1a0a2e5c5a6821f01b617acb15810b080a07241f287690f261e0cae782f5078209b415580d522d207dc004800524d53416682905da0ba108c4468b4ca0bb2d3482e8c63043e036cb168f0d06ca1fcc290906109d654b282ed62b02161014a5c83870e922c448358cbb9a9a2f6e39f8db096232c4464c48ad87223dc2085c10b169a22b468d821f0f263cb47c14ba18a7e53dc7bb4aed997602f45d048ad82162f6c5a68aed0d8f2e5cae0405789860f943b4876f053e0b6c17d94a70ef247c41e0903b20ca413c15582ad0c8a3ecc83380570d4e19b41198807115a47dc36382190dfe00d483084e920b957063c9830120d939f629f94f720c12bb60858b4d07ca087c06d85eb15da39f2085c10b2b82087c5a68d1b2bdf3cb4b1755c1969a042c68d8bdb043e318c644cf2d1ee1042e5a6810b1912108c1804c89843e042c5a683e501b617ac57684230f052bb639a8b4c82172d345ed83e518c62bb408596131a992bb60588bdb043e58b47868aed06c92f6e682821f169a0e1cae0949f1a9a36e47968f7119120d9c5ed4c899ee258f41b38c88ab8302c46a68db91b4a58f461f53efab824fba6a4d61f2bde0362592c3c705052bb659287f32c7a2bb403f8bda8217042c6a4497f87ca58943c3491b92360df44bf55118626011418853efaa224fbaa7bd27129ee3642b0fc00f000a0362b09cc3f16a232646d2807f2c9d579600d800d01a954b61f287352b012d3e01b937c969b36ec5a6962b169e087caf283d9070e1e2ca968b6516a2587c78e4d6b889e05348e94b65880a2d926a5c0bd178d30f62f284fb0b86159a5a6c21f169a0b1a605c03d09ed2d9660b80f500c607da5a7cb651a9635ac12d8b4f187a087c66f83c707e60dec605840a9f57197401d830e9a970f64b1583fd1a960e047d54d4b96ca30f46a59613070e588c6db964f1b45584e5b28d4b043e) (q (ReplayFast.packedGroup 6 0x5192b74c4310e3520ee3b08e3e9017008c084808686ff133c21e408d811a202c41d83210ed20dfc204878d1dad59063b687692c815b9e3b69248adcb1db43b486fd1bbe59061489640a7bf122c9ef56e388f63a5a772ceab0eae3b92756c47b090e3ab2b70c61b0e895b7e3b6876b041210bc32f8636adbb19042648438adb71d843aa8ea6ad430f7cb5056a38bba5a8a85cc06521715b6632d9166adaf149c35f8dc6adab5b5456786c5156d5b5636186c115715b4e329829104495b4637f86a704f61b22715c6671c555b3e784825704a240e2150c3f3078a0b2c20582a110850e5e1cb82a6ad9b0fcc2fb85a6ad970f543608dc6ad93039c28f9436ad8f0d8c23456c58c020ffc0fd56c38052190c99444418c961102b60c2471cd94bee031803925f54f3e8fb93cead7f15fca1c4ef9835606a477c56bd897613e2b5dc31b100a4af2b5cc0610129541e0139506ad6f0a3c9695573851e55cab5ac56b248d5ace25386a0a48f19cc92356b1a076413c1248f0cad5f00d410d4d2fab3e451266eccdd1a5d5ab62ee855ead570f7479956a98b8616d42af56a78bfe5122919c5e50abd11069198440ad4b0f64b3a8424989b1b0c62656a38abe16ec308478187be1e02b50c7890f05459e2ee9166aa8b0f841da9544a62b535436d876d2629510e167838328855a7e1e586c128c22772b4ec5d514a110361ab840cad3718143c956998cf211829e6c6cd27995a5e36987310f0d5a5630296938f261e12b48c3cf03a95a3e0359210ad1b088c11280050c364b3aa7fc3e929fd571e0a395c6a94b17a4a524e8d80a63a32a26c027289907c61fb81f0ad17177491e54d1879e5342712c0311c490fd612883f4904f09444134e2180d2388296fc05d25bd330e2138cc29b8f174c6e3532f87924cbab44c3f107de33ba573c59f15cd5a1e188855d061d5a161ea8772a6af082c9ab532fa65e075a9cfc133273d5a0e2fb85f318715a068cf888e9da30fcc768567f80de3e2a464c3f3119156ce07295b2acfb101c1e0446780e2119ab3dc00f000a0352857d0af0c0d59e63438636a1b7167c2cd8b308d6b095c12490da84e309c435a567787ca1e1ab3ac3ad07460c4226dc4db082559ce00b800901b159c62678f76acdf17bc3c3566d81520f02b35c00905a204ec32e554787c6551ab34c59b2cd14e0e2a49382acd3167c5175529839254a2b33c1ab15ed59961e481d6a73f15349cf5663a2862f4c209565d82f6472a91dc5ef1a36028c91d56578c9e194c1885655a2ba2772b29cba51aba02fc554564b8bd613cab1ac5610ac61cdc228563394aa28f49d48a5aac3702fc5ad538385a24e0a9cfc2d1273d58661f984109767174c2ea85d1176504de09b903aac174b4c2b0830d0abd575e429947caad30f84ab455cd8e5e158aadec55d062155fe01c8316aaf70d542074bd397a60de41b18bd0aa930f241e383cb17053bb67d99061020a3dc2773ceed1dce3ddc0818f129dcf04140838ee6a1a3019c85cc03b012d42be3f781ec9ddb3edc7b281091dd92d8606080bd16c142ae1f995949e4b0bf4aa44f1f9e4a42bc855824b04ae3c7a857cf2504b2093c78f50ab9e4209448554f259e4a42bc12382531e3d42be86882491e7d3c9685c90af049a3c92ab0c59f0b362bdaaacd15b2bad048e1688133024554be0ba8586a9c3456c90c54d9a34a55fc1e054698bee20b2a28c3cb2c165762a1bc5f707e6302630387ef03dd2f4e5e9836718114d4e9a98412a487003cab0519b83263c32150c3f9038a0a820f8c5fb02c207c28acd3a92336277216ec0c30d860b727f8d2b128d251c27eec5e7242a1e0a41ac6c301860a02193d2350cea3f72150d15b106a20f40f482a1064d337e3918cde83bb4a34a0b81dc867f0cfc8f84fd58796457a7d7ce8b248613f27cbc5e9286d1ee601487b89e6717a40f14a09ac52282431b4f2d80d2063207bc0f72c3104f6066813d03b9235e1a088d69cfb57347ea4e1180c258cc07c4de1800e58d26ddc007000a03e26a5c03b01252f0e6f08dc281ef005c00880f69413384400d80f691af047c465c71d05b120e629f8f9690270fdc41c47cb847a555c03781b68f2f17b409e965286b3206c46542158dee44e20a9c0571a62326446b8c3f02a635b41e283f306d656f20aac3e72af5054e46b8db906b23cb45e192f70f0a3654a3886b7057e015c6988c9916a201fc2958c3f141228346838f3301ca3fc408885ab0b4a1f1c3e487cb22b621b440981e909a2135c0aa8153005e02d43cb885106e21a542d0825f042a4ca25e1cdbb1e5a0d646dc80571a6232641e886952a1e59525d0c1ad2c9607a21acc8d7187e36e402b8d31178e0f3c1ac8ba10f0a36542958e95017e1fa43e6810f01ce36925d0c0571a622f0c6704359978e235c61f8db91932015c6988dbb0bb62e846708d4b06b20d541c28d4d1a0a39f434a872705963654468945122b604946788db10a8a591c351909886b30f6c64c80571a620afca058d071a9a03941ac961a9a97015c6988bc71b76176c5a88faf27a12e861098ba091af53846a593dd29c2352c02b8d311932235c6b6836b078a36e46dd8413108a4584b2b4d4b80ae34c464c88d71ada0dac1e294e1178e352c3c2952e9a97015c6988d6d06d60f146dc8dbb0826341442288491b2a1f948b0881522b2) (ReplayFast.packedGroup 6 0x18a43788431002a10cc21a801b1c52173484290a50c02141407c8fc29c2f427c7288e28926f18bc310800d085e006c0e38e41126e385c29d80d7127a1b6c6f884cf1c9d385e2e086e2935310c421789a91c56386470b4e2b8862391c2388dfb1c99385e70b8e29086237ec3874e29886610d4304860b0b99385e4d4843108de42124d4c9a9086210bc23a906e9bf711ac31486210d3937ae6f595f49bab5a049d449d98706597248bc9630671244e2ed945b29f513d66ea84f48d8f10140fd44f5941e13d42ed89170d8e244c21788950fca4584afa8ea922fa53ec09280b10e461adc61e46c78d8e276444a87e522c23aa426794fa93b313d42ed89178c0e17c42fb85f30bea10c421a896713de167c48b491389ea176c489842f1c2e22524b1c0bf2855245ea9789169227181c2f889128d8f13d44d486c70ede1e2a489c431086a181c2c8859f0bee2764489952f12c526a64d486c7085e18243058e431c82464a4edc1252be926a6217907091df18a4319874489eb3754287842f1c52073c3b78621003a00540068633003613d44ed8dfb11de26a406b80bf00ae1c9c39c8f92935323bc02b89a89c53143c27a89e193c2275c29389f493c3144428e89e09c2f1f948b095392be937ee26584c91e7137ae8cf94fa9bab10bc21a85dd1baa15846f1c723024a561a6eac42f086a5ab26e7c0b11e711b1e217907889eb10cc21784350bca157cafc84f50e461adc05886c68663129c351432b86620caa6e5c61b0c4a1b7a6e4c065261137060298027248136fe31f869a9b0b1cd4a214d3d87ba489a63ac6550ef249da1bfc64306fd261e4c390110aea420a4c3c5730ae2406a3abd08d0eb2418238dc56128b2158a387c70f210e11ec83d470f891a11d483e46ed88da4accb0146418dfe1a9c37643218bc25a82046c71b011a261cb6f8b650c823a641828ec50eb61d4419046418eb21d84190cec70cee3b0a046c98716ca0c841828c75011a1a44351870e811b261c1908b65060a4f8cb6f808d0946128424a8757130e128463a86910c8131d6046898716ca0c849f1830518ea47e424a84a109465b7c3ab87611c991d5e70b8e9d1b9e3a5cb6d86851cfe13f4128875698eb16fc2db8a6b823a1842387ceab0c831d8476b4321930e197c2db85c506422f442b14321930e0c8425086412dde3a72320c98706421284b7886408cdf37ac2b88dd48c831d7c7674321930e2d941d583b90626051c04691f90642320432096db0136023433782592ccd19be4c396df0d0a19f40468dcb1b92378c12786fd18e919063b48a6b1d550c864c38b6507560ee418981471b82026cb6f8661011a519433a86770cf60c846e78e971d3e3a8c7538e7f08521a9c337820310be3a94320870f11410c861dc83b30cee19ec1a583211b0a31e2190c5bf0b8a16146e58deb1baa0c842b88d3c9b0b19ec33b824d0eb23a3a640cecf0ebe3a72632c49926cd21a63ac8ed28e37261c6e6871b1ca11d5e3da96bb256d1c6e632850f130e5b7c43496b70eae1c6c25294650cea37546df8de3099a1bfc27f8d848e37143c2df85b70c1e261c28787572d6e38b438d96df0ed21e2c6fd8e290cfa3b9476b471b930e143c4348c650cbe10bc3b685c9077e16fc2db82090e36126471696db1bb9319603b850f130e5b7c4348e2d18ca1bfc64084b10cfe38aa640c6750cee3b843ac8ea298cb261c28787571c5a5adc4348c812dbe197c21785bf0b6e082463294650cea183c7144c6580ee1db42e483bf0b7e16dc25896790e3631947694c818a1e16fc2db860f190133b65e8930c9903261cb5b85b70b9201dc287868b0e061adc3b484f91c5a1e2c6768c809c5b261c32f80490b6e1714a824dfb8e063b5a640cc81099a37ea715c7030dfe3b32714c7690f1637ec71484cd1b0938a677184ff1d7d37a63b48de89c37018c7144e0984a201447154de7853e3a2a6ecc49d21a10dfe017837e9ba30c6c2b58e7098cb3a1439d83b307723a741a5824d064231926e4d6411bbd2f4602293d294d704743c549878b6e17142af93e32bd502369e4808c8d231da43c5408d9c9a02343488e4708fe3712348c08d00761a4491f8b65130e3ab475b4987811a1a445b2803b247e261c2388e4c930f3ab475848698eae47e2348c08d10d21a449e48eb68d231a44031808d1c5a019474080611c1216fc1d983b9130e07fc1aa824f063e0d245358bd101ce3182434c47b10d1261e04685b70b8a5b8c04e950290d34f247264691807611ac04b408d88d6023486886908eaf17242db8dcd2d6e13e2046c49328ca5bcc75885bf086208242db876d0b920efc32f871b1da659e47428b65011a1d44767408d85b64f8c1828e1b1d3a069c126808c8d931a9c37e86c88d2351946ee86910eae51946ee8699130d1d5e10496f31ba2197cb3c8dcb04065b7c33f8de30b7e10c42db876d0b920efc38d8deb0cc211ac02494651bba12346ec8dc92dca377c45786a710d21c3c6f393db0eae373ab72d6df0cfe378c8fc84c325a609d4a328ddd1b92377cb7292e4ade7121cb7956f5901e08dab79d4650912377423590d0a8cb08243299464ade31d84b77c75b1d4959e63b6876b086259e2b76c85d08a90a661868298868f1dac34283470e9d5bae3b59316a59318f424592c8a56f1ed491692b7248d51963b6876b0862))))) (q (q (q (ReplayFast.packedGroup 6 0x41ec7ba901120fa3ed4082831f0142228c8629080933f003411684bd0b860824345824f1332262404c801f27064e7c0d9940d20bd2666af393db19d92626033905f013a33b24c0c1071bc925de022936c92e754649f849678ce6017c9f58abd1b7d25664ac8f1108de3c3a4acc48908fa41ba1a6c75d069a08f24a6c027009e02224a3c08d1c6d0d1e046856b0ae215cc73b83471c4d24b63b585bf0b8a273cb6d4923a846161a41dc92311d620ea493c76b0b6e1da42e287390cb61582491c6a31c9923fe8cc8853101523de028950691df092c0138e8b00fa0a7c90248eb9bd2398a470cd9f1a061bac6d947b980724df2319c51f228d18be1f983c90baa18a6acf81d68acf0db44a944f58a66169a256c3b5074e0c3a21ac0a125e910c61098280885f403478681991fe50dae1b58af506de2bca1b5c37506f6314a004c00925410a6e1b58412801b23fc006843112e60fcc14d8a0f1d8a12b42178435294a18bc4ac44318c5213d42b384ad086210d42c88e29128d13d60e484f50b2218cc3b485e72326180c5024633895a10c421a8e29140118be00683c90baa073c69785a7024a147c70c88ee8c430f24b634567998212b4310863303c23ab42b346298536283a219c3c506da103a006c00d1395090612987b8801b003447f401d80fe0442006c00d0959006e1fd88f6802b0e04903400d88660afc0068629002a090400d86210d3e262400e842329e2266200ec6290c5e18cc3108a090d3e3a14900401b8e7649ec49389b8801b238421982bf003a0054006801b26ad2386475892308660afc47089a4924718a4319927b0e89238621982bf0c5e18a431086331412238450c8b2d12463ef2470c8e101ca259a491c6eb13f923ae21986290c420afc34f88eb12ee267c34a909691e7416485182a51f8123ae31486210d3e23ac84b8695131123ae4c088f3124e23ac82c48f388660afc31786290c4218cc50488f31f8123de1c093ca91ab3cac124825721c11d3e4fa904c886710cc256c29b141e167c4914433886649ec0068621044e18a400a8633095a037c86094bd259e1d3c4dc898920964164123824920d64c6478d44ad886649ec0068621044e12b4314863311aa1d1447b89271372412c82c89890492092c78d96b3212d249e1c28173069d23de31480152cb24b3a46ad27b0c520054319801b01f652f43a789b91f8110ce256850f0536283c97b88d511ee0ff41ef8927084a18a4310869f141e143c47b95e5086610bc4638779236214fa493c6290c421a7c1c284230c520054967800d0c42089c826909920b6092c4c448f7924e25342fb88f712592666314862f0c66188450488f31f8523564d488d511fd23de2ea84f5296223da46ac95913323a1446a49a98baa2562471c1b30b1512b647184ad2bca10cc90d89a8895b12b42178435294912b625689a99352274a471c00d0036036431786210dbe238c4f4842f215d25762f3948691c70a6c4f08a0e91c3238447180e712b9238607680e911c1159e21784350282159a509c3f313b925364a684f51425467e1f88410895b18a43108431002a003421784aca15f41c4b389088937326e439f8a04895b1a7c2564f93a9624ea216ec3d305b93ce634a8fa09dcb20840f74e8f8d8652aa479ce8f11e53b8e1f995a292a73b448ae94de925b24b4b6589529dc305648094ecd8baa0f24b664ec7859e19724cac86f112d23de47b94bf132925b62888606924f25b44934ec58bea17dc4b34ec3870210924b6c4f512d93afe1fc965e9d63144ca3648bd917a537a756c3eb0e7107961f581e48acf17a42b3431387b20c4a752d47b0d7e236443784d49d3311cc78a48138f26054a338c2cb06ba1cfc40942378ce208da714c6032a5d386621784350bce1582189c2cf07020c4a6fdc3cb2bbd287e167838107f60d224facf1d0492416a4ebd15b03d526ceb0496b092d71704308494390624882475c22f13650a6e14d86210c521a7a378c5ff0b090a6e4d489d30de20a6c50f46f1885e10c42548433086a1da42f086f111e627d4475896b039237ea475c0150036079c07380f91bfe3862378c62f085e10c425486290de217843b4853b095e23ac47f8e19039253f46ff80e712e523ae4eb88eb0ed2003474c8e29038e496c4a18df09d33275c31786212b1a1b7c14b93dd1f06250e05f89429d1f25ac072899e9d0b25cc07289a49d03108c30a4e7f8bfe161a738c3ff27c938b63b4878c9c57180470bc5e30c2137ee30085cc93ef1014a5c49ef8b6210524d4c00d002a11ac04b842f086226a46fd847d092612248854441806a11024d4c6210c5211ac21889ef08de26a24f7c6210c5211ac21784311e8e11ec34e8f4a9353121c34e8f52927b17dc1fb90ae926f1e2c84748ef93ee13d44a1429b89ea1dbc3178621126e0a6c2ef85e30db624f44a686bf2112144c4a1429b926e1dbc27a89a91c5a18bc314860f24be1bc42ff88ef053639c470b90a2853718bc31486f1086210bc25590810536140c7158fb4853718bc310843113ea250c4f786ff130e41fc985829a9ce339c42b889ee8537077c14d84149ce3140427f8e2b1f7938b6218907b0c1e17fc477908d0ae22812715c0152b25385e27f89fc926f24dc4d4c9a913a524de29d89e90ede13d44d489370a7618bc31086db1c2e1afc50c4e198c5e) (ReplayFast.packedGroup 6 0x422c7db907b0ae214144f549ff802618ac8e7801901f257a49f58fbd1f823ed47dd85710dfe27fa9f5c97d27cb0f242088ebb9086456c75d53e18016006406b84e90c1d4f4ea4e860112f20ffc2f7829f0ed20724318801905864554a7f93cd89824f2e2aa85cca7431b6414e536d88361e4a497c6d91375208695080e51041227e4a4892f124a227c49f53638a3a3b32797cf2f04963d4a984c1b30b1126761e485d903a9242e1bd836312152646391930892d702f405f899091cb26744b080e511c916e62dc896a972f04945cb53578ba622f61e5836f117a221a9aac6e30bba50ba9a2c5d32bb14c260929166a5eb02f40e852b78ba651420f2c5ef03c94ace1ea96d6a54317dcad9503989461592784c3ff07be469275dcebb12dd3bb62ef944493575b3c78490550492410a170d04d20da0b8481c446993563bb423489b4a4ab1b044ad494f929e1b04495524181ce570a913c3f312dd40e617195869d3707142fe8e9a9f6324ac06089389edb14ec306410b8016006406a878502153bb64e3835713693aee47d954f13f13a6e25b93d69c6f0f3ca7b4df38a7618524c1d5e9057925e60e3876907d64692482c75b1ef124060e389048e73261439c89010416002c1078209003225e406a80d9038e17b416383fb07ba498c1a491a51c36582471f4979841608247b68f6f048e3dc239cc9010e7237cc6f89255058d1ce6005801901aa0b1c0e386230416002c10680130c6a083c10483fb07ba0e141c083c101261da471b8e3b1b8a1ce41248e5712f21c9c4c14aed8bee17f46d2490f82063c72480c997018224041638aaf07ba243a560d0ab082525f649280e7127d243e0588aaf1d3625f2480cfb1120124161fd83dd23492406482862b041618d4107890f298a100c560922712012b06105800b0026083c1048eba921f24147768901070a0b1a480c0c10016004c0498aed07260fec20e890100fe37146e191a4920302c448091b7121d241600580132072256c77692410126241403f8dc51b864954560898ea4ab0fec20e91a4a4830e0c1c2898b131e0fcc1e2840b1086456caa78992a073082c0058013041e082481c8ebbad623aec049503988065314315820b0c6a083c81c922782e61d141a950398392002c0098093120a01fc6e291a5083a0b1a7d8c20b0016004c107820906aa58240498ebb0016004c104820b2c12025c05880192072002c00982090416582404b8019048e095482a84a720a6041407c8fb0a07340e41279043094e410407c9362a42b100415e4eed8162082c00580130412006409b96b1012e129c07c8eec958310241634aaf92ea02f44944901920202f4482432985960ca2286c5130a1914b639a93a08a2f145ca468aae8a2f14bc29685171581481e299851f19a1481606080bf170944063ac875122012a0eb6a8a7d15061afc54252018a7e150425084fa967f2cfc299851d14652cfe51c851f167d2cce3028b3327c22cda599c51d0a4e2cca8ecc5330a3e30c28ebc00f000a035a8d7d4f903d9464e2ee8443238e170c2b051918bb202fc997517587e65674ad9516b880a20228a3c26f27992ec6aa7851f176143162e885292d9942be08c8414a0231014756500987ba178ca079009082926e68b48c6f13714026b628dbf25f93fd61e5946108213f7635b952c9dcf158ca76855e9db718044454ec5aaee044a756c601101200340fd495386f60f2c4a94e858fca4584afa91910ee5389e013824900a245d411a4e198cee1c7431b4de58122023c00f4dbf814600fc0064d3da2d20e8c0f14d2f862a4b4c61e4ced8bc218041f58415281e533c40481fb014600324a6c12906da55ac0e848538c962534429900898e701b42314c538d5219fc31b4b2da11a3f040838f1a95e70f2cb0c4abdabea3b6c7544a198bfe4d52340c68105660cac11f4a0f8c7a198c37e84cf235d0036006916a940b003469e4a01801a55a24fec00d289527d600694d893d300347ee49e1801a58e20b8c00d02e1274e00695428c73003431c49cb801a562a4dcc00d244d26a600694ee934b0034a66499f801a475a396c00d0e59266600691d89313003492a48f7801a485231bc00d0c6d007e006801e904f1214b01470f852e49b22cec051104e23da078c78b02a502662e191f916ca0264078917b028e0c1498640f18cbe03c496680991e2216748fc84e51eea137483d8109091e28ba2cec1a703563fd45e8905e81e302648fc84bd09ba13942e585bd00924b4c5b2865f01e22f440a3813b23fa1674788870f133e599c82f459d8b7a47e426e86e309ca172c046934500da579c7738a2514da167453940f1813216f48fc84dd0dc613942e585c300924b4c5b2808d261a0c148bd80f1268a579cab08c730b422bf2078cf110e1e267c0c98af6813300348fc84bd0b862d94024865f041203c44c48099003e4e0c9cf81b3281a266482f49899312019c4ccc76120f903c68fc84dd09ca172c024808d1ce64e7483d8f7520a2266404b806101e204147da40f1811a172c739939d20a213947ba84dd20f601847da80a101e24ba4840499f811a41ec7ba8f1120fa096408482510922417c82893bd276a01ac03782af03f22a2c7da4999845a47e426e84e50b8601245b2865f133e26944cc92cd1e22093482f93d527b64c324d2c0970096018c4c4806700c2)) (q (ReplayFast.packedGroup 6 0x424455859c8faf092c31f87d72106017c95590a305721d848358881a50a42a23ebc03d00c237f23d2d08d12b2428a29cc67300be39d4403885f046a374492343098a721d6c853931f28420c2417c906b1f56096478d4539a7c6107e3ad90a682c741dc31e842708d6396c72f86950ec21d6c854906b214e108c04e904b040200d4125905926de428c4ff8fc1141612748dd92ff278a423480d831b083e140c02a8197036a3ff49f38cc3022e214442a885b0b221e943eb888102c614e2505c42313fe3f049b790a320ee11ac841930510be04548de91f704ea213c4b08ffd05b6492a4ffc2b1058927e63b0875b215241ac8538423013a0b1c8258275270927c63b0906a93d723fc1208f811b7e3ff24f2c06900da261a4e5c1a703423ff46df901a938f16f42dd921b2baa591a4e1c7650d7e3a6a4dfc53b2bf126ee1f5966e8eff193c326877e935f0e143a449a780523a424cdc02909124c424bbc48927ed159e1e285668d9302344bb463b8c761b224c9c4812db9263e04693d8931b1774a35420f841e38624bec0391c3525e64bc8cec802b0fec00a496b8bba50d24b4c3e51b0925962f5969692c3192cb57440f8c9e49da1d7c3af081d257e046939c92b71b44a9d4959893a4d324aac08d1ccd25260468e6e927f02347354939811a39da499c08d1cf524c63b491fe9257490c6a4492987e23092492c08d2769247e04693bc8e430234792440f877a272a08ec59f02390b5e16b8720823b227c2ea85d10b2204745b98c7d15f24a6497b873518d631541f9836f078a103c421915b2a9e31ea08ec591113e175408e8afb16ea32440a092f703ca31b405883f32952321a08ec5d5023a2de248ac36f1581047644f8605122a079457f8f9725ee13c408e491582822bfa0aac3eb23461b64069815527c6536a485c3eb2abe51c2472c51f0a66322a44fc5d3193d225e2a485608e730b540b68fcc8de71da4b2746e584124134105905b0c56188c34f90990496261218ec00b0f19074e2ec932e8017002c47d411d8f2651c2005c00b0de6271a005c00b12b1042e1ab82cb05d9002e0058d1b01620fac4bc811d03a60f1c005897907d6047418e851f26da042a18ec00b12f204744c9936d27b9074e1f68411108621248ad87cd03a60c744f889650a66450c08981a103c2245218ec3ed2a9e25ba0e9c8490f9a10144b5400b92aa1bcc1068769113e074c202820f03920f041f487390016006406a83c312b2082c2ea891f0dca3dbc0eb87e5108a225420984110c660c744d746e58baa02f44858993240e0fbc2fa85a683a7074c4ac8933124a17dc49f86e5125625f48af46e5816225642fb89490a66227c106820911ca24e41f485d124a60a74a1b8897113a1adc06f88c1109a1c1c49486e522ee26ec498492b83a60f1c49583c3023a1da43158623041608243c2936d234a1a7ca918928927f24cc4a481d3124a0fcca54893e9267074c4ac85d5079224cc31781d712d21f9444a914912c924ce0e98959041a082405880bf017a24bc4ad8960925f0f241f985f71d9a1044082959483a72564379820d041224cc4af89c30bee14cca59898f07d2074c05880bf125e0a720e9c6f312b217dc4e18533126652cc4c783e90baa181c44a87e5041e08240eb81d3079e0494a8f89a692b7256c1f493a0913f1bcc08e889f2d260b0a44fc6f3131a227c4e3498d93ca271a4acc11d14151bce4ac897907fa1bca085cd1b0c62188c08593dd2abe1b7a4acc6f30ed20afc005801901aa0f7c1fe91a50c56188c10582091c6a37c4557869f2a411bce4ac896f12b21bcc4d0962901ca106c7e146f392b258a41ef87690c6218ac10591a50de6268471c8dff054a394a085d471021525ae50589f91342147caed491f9266263ca5a89be921724c405e898c92030f3c74a411d920204744bc896b123e1014200890b07da266a48fc11d123e4f4c4d0491f920225ac08e897907da247c1bd899b9d76104a4b5d46f023924064808789138d24064e3811d07d625e43b486310c5618d4480895907fa1d1c3799629133523964b58fb0913f0fc44d044698a5657144d8411d88d204743b4800b041a004c10789ff113e0fec1ef94890782024c4a1489f8026006407c95e9137608341048739113e0fa414e86d911c926ee105820d24292396009801901f223947b280bf13d626ea472d5e90416239405f8f6f1efa0a944d049ff8c6a18ac3a395e90026006423480f9041608344ff82bd07da0ff44e393e512a927feaf48013003211a407c876913d6271c3c483df1337082c7308fc32152429482d91a5054a105cac8899a93d757a4009801901f2489c9f2889e93cb27944aa44698c021784234860e92b307243b48f0888d3143c30081c9023a17843b4820d041e18443c4895908d20fa48d183c112aa0fb44e389e58792104442287e513622792234c78903921da4161916b080a037c8d283c307ca1ce44e38955132e11a405e87ce92b307243b4820d041e08243bc877b053a45cc1e0411d8bc21da4005801901aa042c06b83e90db21e244f589ff023a14ec315801323ca002c04b895893ff1da4005801901aa0fa406b86d90bc2042c3c489eb0c1e16f4304964a93d757a4005801901ae18ac10680130c6a083c27493e10b8218042ff83c101f2271c3a283ed13fe004c31591cf211a) (q (ReplayFast.packedGroup 6 0x22478d906b1cb611ac05b908300e64edc364810120964b8c01290770c963c6c0d58fc1009a269a05bc0891e3641ac33d8453016e5a3c9088d83047e3f0480d94b7033e06fc2c58b0f15d603b459d40b7a5c602dc7e041019cb6397c129904b008a4e6c91f82af05ee461205bc0891e36014c235906b004a41dc05b845510be219c8de87bb258a513485393e3209502de28282b3214502264be8e5b12be412c80d87b908d6129c24f908d210601740448099a5c63f02044c02520ee140422a885f237a580c021ce07213900960218f1b0132425c01292eb20b100960128099212e010c78d84a50112420c116805f0ce64bec80d898704ee4ba47e090a311e6026c28281b508b641ac433831f2de902260218f1b1ce6026484b4043804a026484b804320964f54835855d00fb1d7c85340438132425c02192cd2105010e0138099212e01dc23e80430492094c82c906b25c619ec95d8fc1252a406c8468b2d034204241fa40438132425c23e805308a6009c021905900fa406c4c381a101121ed4916845525c63f042808279211901f60219059004a026484b92bb20d604b405b4043804a026484b847d00fa009c0238e5b1cbe539c339901b008642344618e0309ba3e0484e85590c8a085c13d94470ff6389c6e08197100a0c6c08193751f820a7c0fa80f68087009c021407d804e009404c90970ca2011c9dc845121061284846807d20b20924021d4e70ce6406c0808fc100d2010a03ec0250132425c02393b921061574853812d20d6009c95d901b03424b8c084807c825b1924013944d05c6094c3fe40b78aba429a04fcdbf1f010266012855d083d00c632f8bd0804b026484b812d20d602dc04c9097013e420c096906b02ce00c478d8ffd004a396472e863f04ae080482c805109fa38943db87b502a247dc40281b9043208d416d831b071a108c85442018132425c0188f1b04ae18fc04f9083025a41ac0b38ffd034e124c01291bb00e6406c0dc920315ee4edc02790a3092a0ac48468b2d0e01059e333866320b2428c0399202825b02643b09096813f026484b89f10132425c7fe80311e36027c05bd04b00924f6c20f409f86aa014c3328453034e124c0128e591cba18fc12b80890f6e1ed485491f7245a108c10c94eb11be0b6c4c38e2520b20cdc1c540318132425c7fe803d099a412c31f859d09de420c332876120d642a43ce842310be218c43387d323ee1f6c4078031203606cc993839120b20c6c12592bc806300c4100811700ba06742b9816725be0c6c04f838b05b6086c0968275016e073c06a8f808f3b026484b8665007a237c98c901a8c83476c82c44ef807a1264277459d807a026484b846b08f6420c277c067012d133604c84cd212d07ce07d81f32cd913364f88479813a107a22bd1db2105040623c8980813304047e086511ffa026478d8e73007a12944519083214610a402c866b0a0a115c46194d71f02416404b802b0142080c031901b130e045c8c744579f8239cc8418651094a228c8518505211a11d49828861116e115c7c081051559115e8518fc125b62d3c84e88f30c8102660808ffd004a069c04c807d9f82194403e88c30942228c9668f812146420c23e93b080fb3f0403b908d165a123c03e83f5809a02143da922d26be4ebc82c92b9214502667fe81a7004a04047e0804d00ee026480d807100de420c82c847d04f2423459693ad26bd09e632888c30942228c7c093b1214502667fe81a7004a040403b8151037201dc04c904b0212416403a82490cf2125c57b9295091e4232084cfc1009a01dc33d8073252a420c4c3908d165a11f428096ed010902660028fc12ae63e0408180990b16261c51a4099aae654742298679092e4ee494a8099241504067fe8101000a0184036806b1e36420c82c802504f2412c9cd923f13ca11f4277885d248d040672f8e5b07ea412c7079083131e41640248ffd04ee3c6c01281a708fa5474ab9939b247e42747c08275051a0a1c27787b70f6a1efc9169247130e1674846810908ae133485180c50572027c08081f313e9167625086a289df396ca3e906b276624921facffd07ea4b8c82c43f587ea420c9df804321190fd613b8f1b0062010c84688c31f02069c23e824900a20224a2387b5213a35cc0038e0284f309dc78d8249004e01a4036901b29ce420a03ece0f2105010e03e909704ee3c6c1248051091e010c24b908304f215ac9238867101e1eec9ba880b053e49bc7c0427980fa425c13b8f1b0492009c02184972106539c80d848f04f23ff408c80511cb6397c1fa87b5101602247c08197139649e47c58191080646921fac07d212e09dc78d8249004e010c24b908329ce406c2478805245a35cc7109375249e028c0cb829f09fe3e0485194470dea427213cc07d212e09dc78d824900a2194499087b5245a493c27f92352145010e03e909704ee3c6c124848f004e01443288e5b1cbe29b44bd81091f02010c05184ef08a2007c27285490b9a1e7468c90831ae61ed44e5808884ef018481f407d8b3a3e0405192ad213a1c0c03e8f1b091a0184021824b0cce18fc34d88a7275637f4841407d8b3a3e0405192ad213a1c0c125863f01be396472e80270922534c70488a9114e0a7c8fb880500fa086413c827707ea3994841806d24dd167606f8e591cba1f5c78d80510922) (ReplayFast.packedGroup 6 0x91c043849f21065b0429c901a810f010c825803320b241ac12380851ffa4f240148f1b25f6317c80d408580664164021904b2792009483b808520d6091c9c4408580664164021904b279200a478d802520ee4f9c428922d0d46129c24f908d21064d7c923924f1f8215ac4c384ff00c206cc851931912364cdc0c682b9000e0ccc0fa956280fb1f14851404380863ff49ea807c808700a478d804327ea19d485180291e36412484193c900664164012907709fe493c42f91bd016e10ea03ed06b27c601f2021c331211900a60129077091200cc82c802520ee02140148ffd00864fa4825404380a2192c124897280530214021906b006641649ea904b27e600a4262909c8053092401290770c9601440148e5b1cbe429c962899b270a214442d8197034209d413d88050f4e406c7c08219023200fc16d814f058207640ed829f056e0ab42af82310782151c18d93f8810b010c835803320b201440129077010a4274043809f27aa188c327904b214e0924962899b270a21440d0827b100a406c7c08dbf0111027e8518085213a1a9c01290770c8600cc82c866d008641ac02880290406109c72c8e5d010e4f548258249013e429c962899b270a214442d81a1100a1e643d38233046a1c4410c82a31b2620dc194409f80664164021906b010e4f548258249010a427401290770c860144ad08307169a156c4d381970726108ca434087808641ac8518085213a1a9c01290770c8600cc82c866d00a2080c2138ffd12e64fc4124885110aa412c3cc88af2ae61c347c084cf010e429c182931f169a09d43b786ca810f0094a9b4085808641ac0199059004a0214124904b27aa5b4c1828564810b010c835803320b201440129077010a412c9ea8ffd12e6191c85383052da502160199059214619b4021906b00a2009483b80291cb6397c32589731ffa021484680871f024f047e093bf25ae420ca73901b0362031413a922b0ff648b404f40c580d20b04163829f056a107411983c1101a4e4c43296b4810f0a5c01f82c709d60b0493683fd2aea0362042c03320b2014401290770c9625cc7fe866d11fe3e0414b80872a2e0b02021c03320b2009483b802900860214406835128f9010e021904b004a41dc2358473210619e4a8a40858066416401290770052575c042409fa48e15ac71040858086412c012907700520214841809f203601c48fa92c5211a429c0628643213a5b4c1868ffd087655cc2658f80818b009483b843d270e13242658ffd213a0a647c0409f8086412c0199059049a01440129077063e4e9c118866d053e428c37a909d06fe55cc7c040858066416401290770052021443387bb28f9026603481f301ed02160199059049a4dd414f924f010a427437a90a30dd63272042c0252d8641da021c02520ee010c04c80848113416485188f3278d021e01290772722130c019905900a200a447f88271f02427401f93070e1e428c9e18fc0810b00cc82c802520ee010c014947c80bb200442c90452721010e012848920ed00ce012907700863ff40438f1b0066412c9718fc1009a017483593c904810176019904b0112021c78d80431ffa4aec02e92c12036215c85381170faa04ba019c033010e3c6c97195731f82040c7c040338112021c78d802520ee010c7fe803325c63f0402680850f6e46f402e4085a7920212044c0871e36010c7fe81a5033241ac95d901a810f009483b80431ffa00cc72d895f00ca412c908829f010e3e049718fc101420cc484684cb020a4dbc8518089018a09ec84e8e3108d6127c21a90828113132c32587c30f8222c442a96d1233242742358e30810f019404492e3010d02262539376810f3f04032908d010e022498090828113406c02a802520ee396c4af904b0c9619ecaf6831b00863ff4229846d130e330a043c037004a41dc72d895f2096192c33d95ed00ca010c7fe93fd210611b49c38851245a4c149b790a28087010c2b580871e364d944be8986810f0224846802520ee396c03b8029090a021c80d804f013e412c9ea86c927c641ac03590a7033e2cb432380850f6e46f421e80b78992132c84e8ce91f01027e043901b0112423404f906b25c63f040848880813f009483b8485033e094c4294087808615ac33d806f010e473c84140879cb601bc364904b257641ac33d8d830202009483b8089211a121401480770416014c4f58b2d010e026673a87b68113010c33d802520ee022478d80990936420c4c380532576360c835810112ee483c853409981123c6c0129077008615ac8a7908308e619eca79909d0416396c4c392bb00de360c83586c9016e04040d5904b1f82511c04f4089808615ac253936525f6261a021c0890086026478d84a71b91026601290772576406c02e8857110a4b0424481a10b461814854811508461e548d1853e80bb009483b92c1258a429a021c02520ee02249ea904b211a0174b479211276e3f0402580652106140478d847308aa217c8de882700850176846802520ee02249ea904b006a4aec80d80991e363724235849f210601749718fc10a02115442f91bd0b1a4b04853409981124f548258099211a0426083802520ee121415990a30a06010c26496030dfe14da044c0890d4502de835810108ae19ec0129077005211cc159951521461a8482593050c9e217c9e790a68113)))) (q (q (ReplayFast.packedGroup 6 0x250227ec4290856142407388fc899b17f44fd44cba82a20fa264c6bf29f511e635f891288e7050494b85bb2c8d115e301944888ab0f64922443f887e03a40728c30887f33fc0738bfa887b192c24489a688771cbc0b144398e465a1221ac20303fd107ea9687352af10fd643c8900875b10ac216881686ff0f5c6e343518bca561c8be812511b63bac9b943438d9a058a19bc36306d20d7458c43298bc21e1a18fc601041207ea18ec8c1102a1f3434a807f298e0df4a27827b04bd0c263ca908e85fb0fac91d42f18aea15c481442e3803e053c0638f3285c3011491f42b987ce078a151c26705790a661d691aa84f315c48404273a05215c4816400b801636fa120c00b1bc908fe0058c52846b002c808423380163ab2118c00b137108b60059008801b002c006422580162812106c00b13d1082e00596e88413002c4f04171801605c2101c00b13a50806005893083eb002c53741f3801626920edc00b133d0766005872c833f002c4cc4199801622620b3c00b11ed058e0058636803f002c00f412da5aa1e0a084c5b103f5040639f800081ef3c9c07b90dd04923d7207bc25704963cd2062d21922ba44f205bc7830bd61b7a04fd04d2132092c82d4089848e4382043d0fd21ae092c85f408591aa3cac85a8251219901f689e81572b4901ae2e9863280a317f400cc0e71fa9004e29996ca80172854009800b1435004e372831d0016004c1ed83dd07b2108420e86230c621b74104909f0d82253c170898a802701ac03e91a50b7e014400980192ac625ba03ec013039225ba028c013001618c431182bf0dba01440e492551c9d014600586230c620afc36e806b04164694028898500fa252474382471d3d014600586230c620afc36e842300a23b6436089748027021403581e70026006407c820b041a260a042c1e700d623ec318862b0c4618d450489a101ca37fc70091a480fb1b044cb406b8c6a188c31883ff0c560ff450483fb083623ec10589b512de26844c280e5045e3f2a028c62b0c46082c749893304961a7c76b404f8ba63fd2026c4050de5010e7e1890f1f0500ce9698df4805f17ac3c34029843a27f2012c343067a0f02000c029212e009483b8487005200040128051095e00ba000c029212e059c012907700a23c6c01490970002013c40340018052425c01980511e361d6c853804d1f8201b4035807d1f0200040cb81ab0342069c835901b1ffa010c18391bb20b23a2c11a829f063603ec07e8fe5000e07d42bd94c9251101f60288f1b0052425c995926f1bce4162035c02520ee014478d8029212e013c3db404d8052425c012907700a23c6c96480511e3600cc0149097004a41dc026843f1ffa1d6c853885b0f761e9c99193df1f0206ac0d0803f20d6406c85493db2376108c82588ef20b1017e4f781fa80bb46f421c40518052425c012907713f200ce028909d0066017c78d403380ba416401490971cb6397c12c825720d600cc825405f805e00a484b802502c50176014909704a2092c78d95252095014601780250052425c028905904a20172028c02f004a00a484b80512096095c02ec1631e35014602e802520ee00a484b863d1cb6014490190a30dfa247c0208f8106fe133c42a88af25ca09d4184405d805227c484b40518052425c01290771cb6397c007800500d601940398fc11e36420c12c906b2776014414782871f021a0403e837e80a34eec111822705e2186c30e91f1047e09cc19540338cb20a44a8e8225000e001417e82f1048647c43128273065608f2017c02f1e36009483b8029212e00cc027d1bd259100ce0178f1b0052425c72d8e5f100e217c027825904a2095c83590592096476c84180512146480c019800f000a515c9dd86b10655014672d93051f820ac40359333123d013e40387b7005e3c6c01290770052425c31e8e8d0eb61d8484190a720d642a40b3842300864f7c4b9819703423ff480d830723760e3482c831b0469010e028804f20b246ec80d40338052425c14f82b31d164162017c0430052425c0199059004a41dc9b78b4f21463e040178a0f213a1d6c853876120d637dc854404380664164014909700ba412c12a906b1b923ff402190830cca009483b884f10a248b446f901b03663e8a02ec03321724162021c0330c8100d616a9492806700cc8258029212e00d4127847920d500d6019904b006a549484e40358066412c01a90d1210500d601290770052425c333863d006a1a6c45491bd06fe3e04453922d100a017c9ba92f927563f040748a6c806b00cc825803b0052425c01290770e0642346ec809b2b72420c53680971f8200d48de837f1f020a3cb0f967b207a088a01ac05f100e217c9ba80e925f100ce01490970cce009483b824b0066420c01a88a925ce010c84e87030dfa1e92021c029212e092c02190a70d6e1d8483590a90ef2108c63b8c6908260f2c3b8404380521d6c84b4035804a39d483b4033804a41dc01a8029212e092c019908d1cea201c9ba829f058201747114033804a41dc01a8029212e092c31e896714d900a60148f1b010a3ff404381b5013600cc82c8043209600a478d80851ffa00e404381b5114a3f049e4802520ee129c24f908d21064d7c280885f0dda46f484e93912332130c9cb8f80810f02147fe804320964f240148f1b00664164012907720d6) (ReplayFast.packedGroup 6 0x70c216842b105a13f43f1889311a20494754860722fa1dd4058850f0e461adca2f439d873a25c21d6c3ad073a25c493d86f514050eb62138396873b0e741cb85f7033617540e1842d085628743b283d709fa16bc40c83ad024a1fb446d889503ae45f43ba86070162578439186b70a1e517c4f3439d873a1c041cb85f70b36179c0cd83970baa274450b84790c0e22543f281d5024a569c4f38e9511f911e623c83968e03179c1cb819b079e167c490852d13591bfe2f584f88deb16441cb439d83360e5c2ea81c311fa16444f6851f073908361ef820c89fb066c0e1842d085613f2376c3c902c217ec8d746e587e64cba1e1c6ab237d066e0cd83c3141918ae1ff86030c5639c236ec575221d07fe30181f303fd042e8cb810a87870f0c4ab46cd878a5b1a365c6770d931a9c34f46b18192033c00f46a78c9e19344dd44d9932a0372239c1e1074652e21e1c3c308e505260a4949c88e7109ca378a1c884f167c49043c3884e10ac2e983c30bd233042cf890908e6166c2c8888725e61054486891911b202c41f395a710de241c26c891088e733042e98765085a10ac484859b0b22221c486891911a2052448181c528d10f0e97b89c903c20f0c0a085d30eca10b421586a7038a17dc1f98473105a0544421957b03751a9e0f083a30d4e52e44b846a78b22280a0a4c6030a8a04e40a486a1299207cc00f845f08ad1a8630185450bd2071c0fc91691a7a07cc1d9931c8c8f180c73883ff1a365274315c00b03f5142e2f785450e6a052c2b145018bea27ea0fbc405040607da26cc6c509b113360cf92f289970f741ff823082130ffc084926288f314744fd4397941a066e0cd89d1072e1a821e8c7890f090e762168429085618ac07385fd073a132a1cbc50b139217fc0cd8427099a0e5c2f194110c1e173c058850f142e274450e8ea507a226b42d0918312410e5e26684c30bfe14042e783970c8e255c23c8a1c8c8f23c4508894b084e10ac48b4397899a066c1cb85250a2a27321cbc4cd03360e5c47846378976058a266c4cd28f113f6afa85db271913364f385df033627443c48a1d0bfe183c4fd850f0b42248431b92f712e2255c26684fd0d0221da2e7c5e10f121842280c5cf0c22142c2808789126a17644de45018a0225442ec89e28a171a9c2ff850b033623f432385a10c6e2482353c50b0d431654501469b8bbe29ac3074681a2c21f94afa899122f919d62ff92a88ce7076c00f844f0ac1191e4fd89d10a36191a231c83b0b99118623084630c360014228464792e227ec1f9862a8c6f52ec0ba92a90a8a0c662c38683063108d61f39153018e105406682348c57039c31b458d8e92000229bc03d00ce0252285c19b13a1141e2898506872f148c1cb4479884e10ac23c43978a2627320cdca1711fa27ec323819b0b1a18ac29b850f085210ac4ab897907da100c20289b713460d8c07486eb0a1621f4426882b072e48c229bc58d0c8e14ec29b462b8c8e14ec4f3858d143a0f2c2eb862a8c83112ca6545378a6e19044f3466d8886569cb1f81250ef22c440e846638e920402315c427085614ac35f945b28f50d4622183510e4655f4b5486b71b9e486a2c6c9c9033618d431588f50b1a109c21586470a1e14ec478847911cd16362c689c88c5718ac323c19b0c871804371419b833625c22c6c19b0b1a25c2309c6010bc6184a315c19b0a1e14ec31589c912e218d63c485e1247918ae4e489e7084e10ac4b8858d0bb202fc26988730fda0ce450e458d845a255a0cdc6430a76143c0cd862b11fa17840e284270c6a27244f384cd13f60e7496584fd0d6e21dc2c6886d12ae135405891b48c87066c31589c90f121852320c427085626c42ec89628c6f10a421585fd23da07ba31ac4290856143c26689fb11fa039c8f6954e8c5727ec26683f3085210ac50b88fd01ce553c29091ec8b1b10b421585d9017e4f5a239c1c5085a10ac2d787f903d9066e0cd8a1c8627039c560419b899a11cc21683130336178c8da80b1142e27ec2c689e70bae144c4e1419b8336255a189c4730336272418986350bae18ac49d46358eca0714216842b105a18c642186308c570f2c29d85dd253a566c4a2431393920f2c3b281c50c6e0eb42eb83130c560564473863511d90c4e0e28765139218dc1d685d707e60f2c315815903460c4c421915b2a9e279c31a89ec8c6f0fcc3f8884503da068c18946358a76178c94e463186f60c4a315c3f306f646ba189c3cb29bd066e3b281c5085a10ac2ed83d7105a205c3f1884311a21fc4afa93d10ee648640928723062618ac0ac819b29be459c4e0462b83da0fcc4e44313824a26b418989b68c47175c2cec6bf1fe9156e1bd934e89ff177c7b64473943a11cc27f92970b7a17c42ad858da2aa4a5c2de853b1982110caa991d526a9156e29d8765038a10b421589570bb620b446894fb0d6e554a27fc4cd09fe14de29b855b13be1484473455b8a2a144c478453793aa27cc29588e889ff13fc4de8537122113fe3b281c5084e10b421585d7105a21ac26884d30d7e02c44e2941109fd11ce2668a1d0ab6176c2eb84728ab70f2c3b281c5085a10ac416884311a2537c3af95d888e724844ab847313cd14e61e492c68a6f4bdc27fc4ff0a03176c2eb893a89ff1d940e2842d085616bc41f87ed0f5a13f44ea88e90672)) (q (ReplayFast.packedGroup 6 0xf9c09e805f03ee080c0b895fd22d1017e0b5813100bd0d66b09811285a30f3c0eb404f9b6a013c31887d50f221f6c1fe8359158e0b44a42880685a3108421182d1100f215c403882685a3051c1684857900e32c466c48558c3e4d82407c5df0c1214ec23142d183823eac16782d1037607043fdc06303291f6e31882bf0fa91e5e8eb9258809f36cc02786310f221f543cb8601252e0afc3fd8ac68fab1f6c3ea4807a9ca336a3edc04f0f2e1e4456386010fb636cc94b87fb99b635ec44486930d8214c48b147db86b2013c31887970c024a5c41d92fd07fe0f6c3ed943b0c0207242ef9563015602a4b1285cc8fb7180494b92fd07fe0e1c8bd96312b711f0606d87bd8ff63e0a3cbcdb30f220f5c5638d8f1976324a3c8cbc106b24bdc318c04f06b22b1c3c88d69079618c43db87970bb60f2c3008405287645a40fd882b01e605c4a2884110e4621143f295f5024a113c2b247978f6a20143cb47b5a87620ac3cbd54b1b1d18c66b48359009e1e4456386310f2e2f0456394a11b3e30e43da8d2c8f2f1804202916903f603cc0b88797178118c65e091dd0c611ede6cf918918711ed607385fd12291e661eb85db0d7e49aca3d47918f1a1ed2380c363246116be29587c0809f013c20485ae809f36c46b483cb158e174c3809683100a169c02792b70a1e14a429786b70f7a363a380c701039235a456385d307961e443868e630f5a423c6cf8799112a227429f85f50fca458442691550b4e2f04afa9345082620ac17287b68f7b1c8cabe8d7a8e2321ec31947019b6235a456387bd109621ec380413d87ce04f2358c3dd22f2201ca5e46138d6246da2d7c7db1ad22b1c30982bf0b5d184e56382bf101e1c342e98359158e184c388863310aa52d444a83d70fca45843b98775110e3aa4afa87230d6e32940588125070e34ba42ac5f5177e0e5c5bf48538bda46dc3cb9263019204c40b881f68c271b8429f90890c2636343628cd88fdf18cc3f7963690a31e8c132483f8ba6181c8dc888e906f413ca139062904f1c9c695428d850e0a341e0480fa5ee0d62403c5b12ad91fee3fd80c1017e2dfa3fdccc9017a2eba3d8c5f70f624a823edc78b0f69184e370861321111eee2998d8a8c271afc3608cc88ab714fc280d2710dee2384845407d87e601f21accdb5169614041ac8ac70ab6201466d882713b9156e3d385010fb60d645638cdb0ab645fc42287e529d22f022adc6011982222c8b580df01e6156c42487cd0812184c266c0b10999184e087850f0f1a184a318cd8f119a336a2adc7bb0825140656387a706b21f6c31883cb0a021fec402880f0ab51fee8aa8bc10392176cb2887fb10761eda280cac706b214044038dfb1a8d14061ac87a70fb618c44158500900f201c421482b87de351a280c4090f1a0dec1e58ac7082221148b087e5080a45542048bc10bb63aa4afa917d29f6140405881250e461adc61e87fb089e20ec04d83912b62080c73e480b8ed64832403d15b100e30e23fec045045114061e58411108a45842808e370ff6168468b463186b21ff44028ac71872202c31848279086203e61c880ba2b6553c6cf480587e630e23fec7db06b22b1c3d3823517821cb46c742358bc608d23edd16f06b1066e0cd8abc8c33066c30c412b833604aa3cfc19b0f3d000e0cd80028f8b066c45047a383361e8a396d60d13610d661ac8b4a89fb02fc3e0435986b235a45e0872d1b662b1ca7284fc8e5b20145638bc10f4e1cb407e87fb11c21bdc3e28bf7186e307461680e90ff91cb656381c90c020ffc97e96c501be558c00380a924861bdc4708e5508aa1cb49448ffb0252348c29092970fb6345a403cd472c6e367a402cac7178236cc6828d8e8ffb14c43ed47fb8a760d423edc0810d2657ca3dfd14d1d510d663df8d690f4e1f6c5638c391b6650448aa80b119b6367ca54924107360d643e447f98942157a3edc7d5158e363c6cf884109f91f5e0d0901c8fab2b1c61c80fd0dee23843e2cfbd01ca039c67d47c389521a0c9a847c181ca043c3e387c922b621b4a1995b28f7f1efc3d343e387c60c7a3dfc22d1ad11ef68938d028f770db469647b987e2340a3dbd18b1a591ed637b88e121491eb63198d9e8ee31dc45e047a78e1e36c23d2cbdb00011e762fa8b3a8e231c445db47999b3e336c6d985f500251dc66cf94b519b51cb64bf8d2a8e233674a728cce8e1f167c5a5470d8a3e367a381c5330a523632380c06b1b3d1bd6286904c857317a415c462f925e18ba2d7cdaf00ae34a46d68cd704fe323a286c423207514064438b8c89fb0afc66d4479a90608f403790c0885b006cb3f8014885710148b581fb02d6080a18fc5e3281e105401f8403063e028c4044429a93a002c68d43ad8bfa0eb2213c0b103c90eb637580ed242e47ac286439da2b21b0c06193a9073656a459243978a3a5b2a111c7e522c2066c1eb85db2bea075ca3d811700561ef2019c223284200ca0cdc39d03920e5c1d687690bce066c4f386f51406180c2a285cd0976167c2cd892113a24a6cb1f8e290d06059a0cdc39d03360e5c214842b0b3e24842c88a0313f6144443a80df29750eb60cd83ad13920f241cb85d5038610b42158a1d0eca109c4f384790a020e5a213ca1d072e14042134479905a1f8c44988d11d525784303442783360f5c3b283970baa) (q (ReplayFast.packedGroup 6 0x18cc44a9161110e2f2a459c1e1172522a62e896931759229e0f08bbc914758fc6f196488e3b1c74442871d0a2e078438e969d114617dc1f98607113a2134ac78ecd1485228e38e8a63114e078438e88a32d3a22a42fa8607112a22743f2884d29a2151436688ab063222c6a628a2a9157494454e48a98b362ab2453c71d0b362a4a451c59b148d22862e985d51745226606881f28e3b18142a087bb0e390c660ba860306324a6a184c7bb0c0a1504184404d84ce0132440c401110122162cd8a9e91030e34412906c90fb112c2574879807a4a9243bc16f02f21c0c4c4962a88ff11fc43b84711d3121de83e848b1e2111fe837907308fe3c3a433d2510e8d21960e5962690c70e3441295ce83e707cc065801e90c3034c36c84f690bb0fccac7485b9586144455c485780d2477a429c5f7181120ae05584c0904b20ac19bc337104920ae19b882a906f06240c0801e8463163c118482b86f60dbc58b482596460dd468542318f2a556a0f0c23107ce167c0f08a3a9043167c51142d985b2189c96746d78b664e8a1a9c2cf06a51b4636b86d102c5201e0cc84ae83e707cc00f4805a47e2d9425746dbab761b6a3eac9890de5033606380cc8f9f0d84593835716411eee297851f1aed163e28f858e886b101421a436da05e06847a2436186c20db468847b9889a48ca0f9c989254d033606681f28f6f00e40f247a7802e1534a0f474b913a2134ac7470382f21c0a2adc0c70ab508c6118874b23ba45543d387b58ba21eb62cf8b388f4f5b243c8c59f16851d5e0bc858700ce06e23a5c6050e9a08c42fb9155038e357429485d10c0e224c8ad92a119e6477459792191a76462c68a83750726573a396c2d50de517a603395f08b1f14a46c44231a3ba08c418ec59f15e108c68ee94c50c0645541f381c70a8a17a4660926523c60c7411894c9082a0b8c00683b300da17342c78719898218b4312874682ff180c202916903f605fc101470f8a3e14a46ab470d8a3a2972381c16f003d1ac655d86a18a222b12346c01f0482528a2d4c45f0b0d14e62888aa2873f1bac5a1431da3c61a82180c06d003d0a9e02f8ac7045e013c3c2808b054e1a344ae422f809e017c3c48db1045e022c1cf422f80be0afc027805f0f122b1c6d8870f045e0e146d98c930a661a544b48d2d06e641848318331038206fc1708177242226ca117cdb31a06108c6a38c9306ce08bc34a8836854f2f0405f8d8e8117017c97b804f0bde017c8da83df158e0a9c18e9487256219545e28301071e0b0429c81530116526c30a408b8bde071c3b4808a8a730a9c18e805f009e0f7c5e28301071e0b042f79487256219548da81c70ed22b1c2b785331216022e17e956f01160294a03431d854e013ca4e805f158e1e2429c8b45191e335c1be8057282e0c74694453980be013ca4e82a71982505c2cf8b1d15f62c1c286c373063b084c28642a7809e4f74027805f22aa17bc8da82a7158e1e2418e82bf1b6202c428088210b3e2c3a280c59f15d50c763dd87031b590a9e02f82a7063a140442982c08a03017c027831d158e08b42f792630a020a9c8da82fd2c3e14fc35890c10e923f943ab45018e1a1e446d6431d80be330402794cf054e0c741ef8965045617bc8da80c924c6067c93282c1040607dca5b806300de0e3c4d98c92863b0a9c02787690bde017c1ff91b5045a071c1ef82fd2ade4304052892b004a0f0422a832d252207744d98c8f0b3e2bea153c05f045a2b1c8aa853f057e14046d9405f9b6635a4563874b00be2f041e487b683a302f4a54416b8bfa1f5202fc74b1ad22b1c29c805f009e2f040b58cdb017a0f246cf81d10a420a9c5a5943b22d620ac06f87cf08210a9e1bd841310920c74649416ba3461cd439186d90c0207246cf8d2d0b522d2c153943b1a06101413386f303f605ac38c45a9879225342d080b10e5a35ea130c53b088612aa0e8c0bd0792070c3dc8d0322a2277449485a9108a1adc3f2952d03a20984696472d88864a1a29ccdb31ad2017c563874b1b1e1cb429c8bc10f6a2d2a396c72d17811d2e6b48ac700be013c162868f100a367c61c965b29511a3e20289788d1b0a5c7c145399782201461c85391b3d18a64ca84d4873f1dc4563427d879218a202fc05f1b61098640d83c507e2098413e8d92854f0fc41b78413109223043e68845232a210c41283c50a4203a437591412bb61c1c08882a70d2a1a4ca23839e8ab7033400f413f8d1a1bbc45993de80bf36cc02f804f158e14cc09f87712d261a3c6c78bc113621f9444a87ac827f017c0278ac7173e530ca598cb9027e5a4c6ac413f80be2e7c563804f100e357a02fcdb3158e013c3c9805f0a66242a02fcac700be35a466d874b1b1d017e6d9804f02aa017c2e88d8e80bf013c3d3855b1ad21e4c02f947110ae04fc14b81e480bf017c61c4857958e017c402968309ea5b241e28d228ab70b0c6d98ac722aa156a413c6c309ad201e2ea8633112a1f9443680bf1202500c7ee8d128fb71a54a27949f0ec51f561e3952a8f2314846cd474b878e14cc2e880c10d861e4492985ab09ae21cc42688230e951e461e38895113a206c426874b85060e6c4ee428381821b0c141471d8f26423a347c5d50ba22eba318c6d50d9e058a176c723024a0bb209ec68f0d7a1c2a098c3450e3a1d2a02fc40504ce) (ReplayFast.packedGroup 6 0x10c8e4828f09d21d3a04cc23d037a008c37f8785013203f41c7889f1e3a010c8368253051e41321c7c41722aa39840218e6301a24ad44489648813308f423581bd00461bfc3c284c307b618141ff91551ce2201c847842507fe180c0e483db04ea546c73181fb298a520c04c838f2a8a24948fd874f8e9e3812403c51f0a66369c4518bb8847b1eec302854104791d7693a94ca8dff163c302853f047b008c847416f91da1a7a08ec3fb1015008e0de82bf004501ee11d88e6804706f411e927b00f6008c302878b023a49ec07e853f0dfe468c211816f037e06ec24e808f27c6162c3ae808882df14fc0bd817902de47240f9809111511a36b248145026a1a3400781f28a1303a45eb424583b6070211ec02300f606f430284230836226412280fd266a180c63794c5047a22a43c542458a7e106c2118e7111561bdc3c5895b11ca4edc122850900ca1d742c54509a346162c34292f1100d09169db86d90a12091406884472aaa4bb48d848e58a7e468c45484a710660224002806323964e92455c4230f16472429f86d91152128c24e84a72c22022414795552c4246c2454c53f0bd6468c36c89b32bce0a3c909920125e24bba44cc0230c0a14fc34881bd083622a407e81c90c06558c0558f0a9067129c6a580888dff17ac8d186d90936128497895bf25de162c27d816f1131008e0de860511d203f430183ff24f64cd4ab1951b03f6531405594830846008c45589b310660a4437f878a8047239478990611eee414c011856b035650143ac907b0b060002476c45d0cee162a474c1bd11d223bc47648f18b624aba477c5330a3e06f4738807b084610fc2c78fb306fa0dcc59f84531a4923b67db8e7110cd23a60de88a99ce2047645488e922aa0472454c8e5115104762e8811d17a920ce2948533166e20ccad68d408d4b187c35248e98baa04745ac407b837a181421186a30a821eec03d48e78e860d3a04ac54511be235404a48df807a00e42b048d580c6019ca2448c38e82058a2a5c54b11852346122858680eb117c03a48cba3b6508c1a74035830200d2461c74105ad116e917845a916f4a8c8eb88b690cf230c0728866918730d40748bfc8e3f0f0438f88cb0b1122deae0818a91670704458c55d095d04de7e188b1211d022609b8089049e57fa044d043048e4152043c0870112093c12a90b4914f3be44538f4481130224866419383263bdc0d48f0c916314cc21f489f91ca227a3cdc61b0f3522ae8308f13049a414a44fc89f11532f7c3d88c509007072c40148a7834e400a443cb1501ca03a4574487580c6305a38fc5c50e3e0f02433c0e71a0120ce299852919ed1f9e04683db050e4fb2296c493090e3d22268c59f165d0e6628f852f1aa50c262f3852c846312a401e84b0837b5a6c1cc81bd04621344229969b073206f411883088e3b16cca844509831206040f944d18c0a145caf74453828e5922184c4c305b609d4b34963f08860c24b24444187de0fc454443c38b362aca1ccc2310c0a1e4c302853f0d62423a176c5450b0a01c49544231837a08c48c084c30a8a06f416d82750c0a1e541764309861a41e4220904c85db0c24b1f844320f21104b23830d209908c60de86050f262234118420187de30320fec30529b507862cd8ba8837b078438e82012d3a06f45488a4515460bb444a87e510da4584b4881252c922a8425b851103fa2a9c1f485e7299610dc26886b72d3646fa176d149154906f610082ed078a06f41cc889d109a0dbca6f8a6287331c7410081e12d3a0e6417681bd0c0a0f0c2fa914912da114c56796931575114e2fa896d11464d5c52d41bd85da0e6438e85450402078430281c90c060f0c229876907d2179c2e696930a12225444e87e5109a4514a6886cd1156049445880ab0ac6532c0ba8e292536130439584990d0609ac3a38fe3037914262fa969d229225b455b445387860bb41cc854503c20804b4e871d1066224c44a889d23861f94426914529a21b3445581251162037cb248e2908a614243f38ab88a1317d425b85110a1120ce2fa914912da2b3c3f3c8a315750f0e10081e114a10e661008ac485db2a64100c71d03c20804176839907862e942ea8633112a1f944809691024a59246ae43c398262e742fb85d507861f9444a86070a6635821e1c9012d22218c6ab43998e3a151417682010392180c1e1851f0732175431988950fca4584480969129a20494b248b291c524a6c229868303fa356c3b485e70b9a158c25a872b10ea037c43343c3840235921ccc1e104022e92176cd150403078438e82010a3e2ef41e1836f110e1f9c3f28833108a563c1cc858f2c7e0bb4b244887a28a0494b24858e8787080428f8d2684031c740f082010786175431788870c6622543f289b1228a0494b248c2a910f18bc61a4863824a59221e1c3c3078a0dbc44388631086456c5f68b6a910f0f141b7860516c617dc9ab94df1776212c43d88a90c0d218ea6f8b6a878718145c58b5d2d92174c2e88b912d262e22100c71d078617541008633112a22743f2884d1362451409296492c5e1884a628d0c84030f0c30181c90e3a18146938545040236ac0fe88a311b636243f589008787180c0e481e10c0a229c4598545110e08063b483e90bce17344318e2925361a0c3c983c30401218ea628862910f221c2e98bca910f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e1c35e83930e5a0c145e146bd93661d6498d952720c9012e291860904ce0fa42f08769009607248b5888b0e5a037c15886bd1066579a35eca2515aa11a457a404b84ce0fa43b48aff0d2a392c396891f07d21e1c57f82670ed21cb448c804b23161a54486906280971da41f482670e5a2bfc025849d25fe579a025c76907d2099c396846b095e5594b08829d0076352c9d293e32692012c17c86f3056e1af42b586ce8d7b1af4848869515fd1af635e89251fee4054831907d20e6415466183671cd924963b09598924300043a887552129247e3bc88c692330fa43c383e90ed2112ca968557274a4dfca6d491787d21b54327878691cf2c545978ae52aba28ea291c6a30a462cc4349853d210d220688884891eb11cb61c988e707211b3e3a48986825b16bc9ee812c8a47148c2958a2e873f099c200872c825b04b411dc6f7214a07661cf8b14825b16bc1f485e1237e1e0c13a812d03b2220411d829111021adc48b423b853e157425084a31ffe1b3c84c8f1d04763ebc82d4881a11e144c2958a328d9f184430085ff00be1d240c780010aea40720ecc5e107d246fc148904d0d46026c84c8f1d04ae1a4c57b412d84ce39841f491bf0d9e1e0c3b4863103b2220409649178a1e16bc29e846b122e2b6c5168af51656176405f944f096e50f248bc91508262124460870b111a0e4c85f90e90d2a4e1248ac37915fd244e2598679095524361b9928a89fb176427e45af96a22ce44868b570b5e2c3451d88411685244648880c1017e2b5a488ca210186289a2d7cb3916aa16bc488822d15e124464888b568b5f0afc5ab86bf0bae244ca0880b1162a16bc51d491395ca341451483ad1465244651d8d0515c9066e08b819a921b24345a88b2f16722d545ab83cb28f623744269127162a188c1f98af1046a28ec4668b0c921f156c8a9490d96722b945aa8b571a0a28ea485c3c72b351fce2f387f292132a6c05e8cae8c7b18f45ce49078a7e3922481c38110211f0616e808b0f8112b61ca8e94883f0b3c0a5841f2a8d0a1e14384ac91ff09b447348fd8e7e319a3e0cac7045e0a9c3e048fb8cc63512080c749020234ea47bc15b02b2303247ac8f515751eb629994b285bb0b743d648f5999a52d46c4431d842629d216ec31d0b3e0b7447a817f0f2228eca5a884115ca533c5ab48f580462c3226dc4db22911c3e39a8562863b1c3c18e48f397622d0a387c5f70b3e1744011870f0c0e22545aa8a3b161a21b436180c12a822d0a477c3c7218920be294883e85df0bbc0a889d7105d23a65f786c51881239e2009244913f28f40618a548a231744288889e91cb2d8c6198dd517d123461c9906d06d70dac1b8928a90cb2304a27482190ca007a288c51118691ec61098afe8d431b146de468d8bea3352323c3ad168511062ea8bb485bb1eb416e85290d410b7632382dd0f62110406084cb0b3e2c4a265c5d10d1911063d882dd0c8e11042658a8c8f630b74011859f16010b762e884410c8e20843d888d1292a0b74454859f15dd0b76220864710422344a4a859f16a60b7457148d19042008c67285d10f6223444548ae691a32344682859f161523462cf8ad69043234456984cb9baa20fc2f885f71042132c2cf8a2091a3008c54348ab8182586a454c6030995227e3a786068f771eec26042218e6e053411048998d7e1b0c5f848918276053400f487791a21612323c58f0c8d201e9028a5101862a1a323c6050a7e191c07e82a51f6d191e30284410a7e008c32380db0dee201c43b8d08900f22448458f77100e0304671489194a22a1c16e8ad090ef34045c38e8f1941201e3758bbd05ba33523ddc6b3078119062f386408f6f17d43db470f8a4e14a451c45a78a26169a29cc70f0a710a9643382a48ddb0fdc376441f87ca107a3dbc5d112d9145e3dd8516872f17d41cb445587f611523dac443137d08061f98200854f008c1534537893214da1abc06111710a861ab82a08d630fcc8d744418f6a11022c7c58f0d6111066c484410a3e1ac23dac4410a521ac231ed3a9196d1106220863c8e9f17d461a44418b3e11042e88b3888832cbc2208af1286e03b45a1426b84d209ac26046ff862e1adca6e468d907e223c36285ab283918f62cf8b1487e30fc44ee45a78dd6169a220d4c50881169e361870689a3338c35f8ce48883008c26886b11552110431e85f50b4e174455d45a78b4e181c1e3889d2a02289a31ec59f146513462c7802309a21ed4b4487910bea18cc2d3889d078e2134586913d196914e629c8aa084e312fc138422b8456011402081e4837b00dc3db4023837a0afc011438f8a222922152ca8f14c603b45624137a2b60e3c5474023837a0f6c31e8137281649ec01180fd0dee2a3c7e190a5054a472482d4665836626aa09bc1bd0c7a49ec01180fd14ea199409b84230d19199607e86050d46145c2a08fb7210e1a64545463d8046167c51d445987f63b0a1c7cac5242e298a11ec8d511be024a09bca8f15a22b1453183ad15750266353869c804706f415f802280bb1794226856080470e3c07e8099047a1bfc011856b08d6130c09b8fc3093a128c198908520f2426402c863d0cca116402e885e871f02640de927b266a39c204cc23d08d606f401186ff07b6026493d80fd071e010c0df828f052e034443b438fa4f6130c13a8385026e) (ReplayFast.packedGroup 6 0x2fb42c8804f028e2314aa490c50c5e5b34297843917591e86204861902fe1e940a385451c662f4c209884510961f948b0887b0fed14e64558b6117cd0e660bf87f3061233043f9817f0f820e0c1c383550f4217dc0a381b902a2214c1cc8935110a114c550439982fe051c0dc81511142224444983f7127a147c287853907322e741a88d6291272e54a5a8d36912332b43f78cb690a7552435847a18fe605fc3e083870c32166c3d08c1917c62d7c6078dd508a630423d0c17f0c321f041aa8387028e06e40a887f30a8a0e0c20987a1108a1f948b087f792824d14391930d2c6601ac4728c228fe71f0449781151119147e28f80e710a51f068bd817e8f432274426889322b6598a099c2cf0e6604cc3a6c1cd11fd186630c840502fe52e43d2461982fe49ec202891e8b2702fc484417f8b3e24a40bf86050c32164c15f874d23162ccc483461982fe24a430287a10e9a164c8c58e6102fe181430c459382fe164c15347a182fe1e5615f89288c3346043ca4501912a1f945b58a63295e2fca185c3f7164d05fe18586190b3e05fc28085f316661fda280c59f05ba140459a8931160e2d242fb92b28c331e841858619059e0e043f946198b261f02185c619111a164402789572c7e59241858307178a0b1a41fd2371e59186630288910f16108c3f982cf0c3208bc2c9c593126d1866302878b0e6a18642a085170d4643ca3fbc59f161a167c59c883f0fed25762d9945c92b30d5c60549578c0a150428b908e929b00ecabf49378ad61d249348000912356bc3c7483387322a7a0bfc59102fd10ee16783d923e2287a110d511044210ea0bfc17f05ba25320bfc94d125218140bf889112ae03cc07a88330a2e24da448c9290c0a255c07980f50a8220ceb24895112b105fe0e48603125205fc73880f301ea1da4448883292b304ec00f49579ce205fe494805f05ba05fc4a8c5451ad5147628e8ad11792338ca5a8da88a3b14cc28e8ac4910f221ca00445987b2116232ec08d051a19724a7d01d084640324a6c04f045e22320cdc19b03d910e62a29649261a35d421c8cbe929730d43758c42928b0c24622494194c22fc45b494b5186524ee5ce8dd5196d24d60118a45154e375453c49338ba617545b449318b3e2d1a386d1d90e1a297a497c591009d066e02a819b03a90d361a68a1e9257189c66549298ece0b020ffc0df03fd249639f8a9c923f521448cc591045d244639a952d05225742486c73f1a89239e3758d648c5718ac16e48c58ba62eea315c5ed24c618ac0f14775a2c21f941eb8ea92bea1dd405881250d6e34ba45dc73f1aa122d63a4800119de1cfc68148338bd620ca445ccdb0e7e32d2440cd8f0e7e350a419c7352a5a151427691c48f3b17cc3ce47f78b3e2d5a3edc59f16411f16184805e8f7310243d2c59100bd1e8630295ae8f0f167c57247678b220a9a27ac5d5079213d2339c5e50ce51cf61288fc48e5b05b4a7147138bb65a7a384c6b72b6903ae075805504451c1e27b920b089a18da382c3a527011bbe377870504aa091c86e4705a192093c85846efa1ee42ec12590d28dd31ba4377824f04b23cd2377d0dd049a3d72296c6ef0a5a2202377c481091a123c7a546e9a1ee3d0412890d28dcf3fac0d08ef68d9f3d6423d8f508d7b011c22846bb80e20632354c005029d1a9e13585cc8d1f1b5439889ba88af1d24981868308ad0b5616a813528a519a66e5889a8cc70e0416796570d3e4afc33b80148c8f1a9c91a46198e6a58fa2d7c91302cd169e3a487a51a99148e39887b883e303b437581f10fee4a02281d65503d908ae1f585ef28ea08aa218c5d91c6d0fc600f81db0c810f5634a944f0a061c1213ec5d904f904ce0998143003d0c7e34a82070e121ba43738618862f1c8c103430586c61bb2103c5750ec5081610282071079098e1ea950e843b087400f425b8bba158a121c3d71d0902d605a8afe8477052c590413f874e09b4ab7413d9b765ae2096c84322b62fb45a14113a89e231421840e38bb21b0c06193a9284a3ac2025c04b16a103361678316809716bc066804a81c31bdc7de40cd96aa033415f80e0819b03345aa40e18f1208ea066c7690bc20f7c3c492cb1b960c8432a86df0d521ab407080db019a28c45818add017a1a7c79c8af8819b1da42f083df0f124b2c6e583210caa1b7c35486ad019a0386a08823b038e0ff4212961f2ada090c15e404b8b5e012c5aa8b2f16722c3407080e3073a2b641f888491182169c56f40e381c21b0c68d80b112522c52070cb2f01c22ce4347829f161a2bc451d86c3078e284c1f9852b0182211442494a9103621b43e688c10506135408781130e16513c383826301c604fa070cb39161a0e7457240cd9222096a05ac0831661012e5aa8b39009616bc59788e707d22c5451d852b0c8e2bc418f8b2722a60d8c05894a701be4dac06686630115012e5aa8b390b5e012c59781c7046a178414f83e904ea1da448e8af114762bfc48a94810d2a07141f9852b10862114424884722b623043d58bed289e1c2409e87db0d7619a437788b511761f143b3873d0e262c9c8c58b21078a0e843d080e1016a529a025c5af025a1784025925f165e2b945788a3b07e6552a025c5230bc2012c25384a1122e1a7c95f86770002099c1f4876915fe0c1435b829100421cb44d943058ed2)) (q (ReplayFast.packedGroup 6 0xa321e1c3f309950e7e0e5839e809b0724026429b8bce19b2098c3b5026107860e587a6828b2e1c3758bbc80bb14a4a5883388027004c97b81e100ba0f0c2fb845280bb166c14d814503c201742c88cab089e17dc2ea8a87240e331430388950fca336c4319690889f175402e8be114aa2fa45f58be5079e18cc26c964887870784227429b83c2004c97b8b8483c30a6c0f08da9296a2b420f0c29b03c217dc3d6801300ba2a6401983c314e90a6e009805d25ee2e4c22b803305362de226ccb971129078600992f7028a136400981450e9e4bdc0f044d996ce297ca5a8c3089ab09048b8801e89a3440484e44738d2a084ca4790cc88a72e142688452884f14cca5843c384260dcc37a429b8a1a41320a0c94b17f9037633d86c880270a6c65e829b08e6004c26d85d10bee05042c8805f1f2e10dc1e180c10a52181c44a886d01ba13543618d6087872a9436185272d960f0c2138aa6802711cc14d8013028a304452b80c10b22017c7cb84371826136428844db80260a6c6ae43c38a4e18a4929429b8786136c2fb829b0ba213c428b83f30e9513c62e884db053613c228bc7b70c0e14a453f44f180ba29dcb648ca289b7113c14dc29b0bee0f0c2e8801300ba136c42e884b10f6163c30344db91de2a6214dc05d028a11cc3d283c3180e174414d80c10a5258bc422884b10da21ec30385ab09a610dc7cb429b80ba05141e18c0714a60a6c425887b0f6e29721e1c7a5002611cc0a2805d078630ac2fb83f325321c8c95b8d1f15720dbc26d8ac08787004c239805d078617dc1f9814103ca02c4278958f1086456c0f785019b12039c55d44f187e62a545d88d1c8787004c0a28c2a8217042c1e144db81ce361a206d1570e490f0e1f7840c872f1b046cc4013872e32f41cb8d6f028a0e5ca5684db0786004c6b8439789e20e5c0a28bf309b60174280884322b62fb4655935719a5140602e8ca92c3113c65438397872e11cc1e18a131086456c5f687a5028259242cd8d76878711cc0a087a52c920f0a1cbc473028a017426d839706de1644209805f108a4584a4b859b0282592460f44db88e618142c8805f0f2651c40a08f9709e207921cbcc0318020e5c60244cb87f233ca16ac16d05a90fd629483f488e7051423994ad174a32f42658d610f5a2a8a265d4b5155111ce0a284730996136c3178ac489b718bc9b18ad0899717540a2870d0e9e1404303447396d62e145288a131086456c5f68bbc88af2e4c1098b78874707341d1444f828a2fca21cc63d1aad10d6aaa91d287ef113c21a43f182e632221d1c5e50b9a12f433943198a8a180c0ba858725521a0c0e487691e1612ec0b3963f24660c64276960f074600ba0a2c59107ee05141f892f724f6036c11787bc87e305142c8805f0b1e11cc1fb84570872180c0ba92a90a8a161c0e487690bce48e4265925105aa0c6403680ab07e1132e3018175255207242a285870bce1da491c86830e8e18b426080ab2975115e3468453170910e621c94b5017a23d42658daa828b051497b83f70b22051493d8770828b164402f94c50b22017c30181752552151422b930d028a04d421a82c287ef1644563847314a249ec554805d15322b141b783f715a1134654385291999114e2ea805d150e333465583f587ea181a220c807157510e65c28bbd176a21045e541d5a96207521fbc5d509b50e6639f8b9a871f17442204143828602440e041e194c61eb45b5405d80ba24a204fc4d1199901760bf805d06122464446405d9982027c30c817f2d3a051c0f08591009e0e642fb805d149e166c55896491572216c7c9405d82fe051c02e809f0b22013c1fb83872b2e1c8c30c81e1073217dcb4e968511b621ec303859b02fe051c21c8a47149659241c744398a1e163c1a8851687ef221449a964915410e660bf8a61147a37542cd8a5b08a629620f0c17f028e027cb4e805d150a29e452083d7070e16442cd9597009e29ec39184530ee629f453f88db10f61eda04fccc102fe051c02e809f087217dc1fb83870732565c3918591009e147c2fb817f0a5e07843488453176514bea59852f0b251a465dd87ef1731164ea5a94b31aea14a42298d868a3f05fc2e9882f2d0a32c446d887b0c66181c2978ba708a62eb21fbc17f028e24bc71988a10bee224c1fb851f173a358c49d94b30b36355c2878351106510e604f817f028e017430c8439070e565c391893312825a1465888db0e222d8a21ccb5f296a304a04fc17f028e017404f8439070e0e64348817f028e565c39185910b36164c02746918ba617545c145938b26334c3f78cb28b27164c5be8cbf22fa228c46d8cc70fd60ce22c9c51f0c660fdc2c98894887305fc4508591009e38cc448409f80ba18640bf893317c62d6c5f88387013e22543198be8873305fc1cc860508721a447314593a2c21f945bd8ea922fa1dd42c9409f8fca4584754809f0a721dd6391877488730e1c1ec82cf02663eaa04fd17d2d0a2d6a02eccc108120e640bf860508721e843dc939f028e15143e089510bca114c02e960b012e05e403380650376238c3c78a750f52027a3e0c3f30bee5a74aa496cd0822166c421884522b645840f780df0f82293c520888f14911f063f280db0a8a5a74b328a650482216c13680af0b6a090a21cd54902fe1e841f9862f0822210c422915b22c2) (q (ReplayFast.packedGroup 6 0x215429f83af057a11549674619a2c653ea309cff31e1a246c69c460787361eba2b4cf171ef6040c7dd453f8c3658ea0d4c53f035606a477a453f9e02069c7f64397900e02f45da409f813e14fc36183968a7f1a846cb430f91322f9c3608c28845b23a4613422595064b2c0ff42098ad23eaa036c1cb0b82171c0e6801f0e0601b42c342038772023418741a5837a4d22006c8a90019060e21181a482fb0c0c0ef400d801a1e9a0b7c4230213054c0ff400d82fa4554160816f21820ffc0fd85b1236a028c084803f04060aac006417d82de43041ff81fb0b6246d40518109007e0f74ab6817d0406099c006417d845a0ffc0fd853f07ba43042d8956d236a1bdc00986190e9e1d343038513211505be21383dd0306305c1ee83ff0306071c11295fb0b7e16c48da9263007e0824052802502fa156c309822d0f5a372c8f382bd02de07523d6c17d0306184c1168427044a0f74afd85b1236a156c29f804b0f5a1dcc4dd9267298235e23d6c183044a05f4309822d1e2e14fc7dd9089020e1eb2112c183044906968328f17034a3fe23d6c74f0e9a144c30347a7845a169a006c3ff07ba071c3d395fb03f6047c00683c10b6e498a3d3c3ff07ba16c42df880324c5186606985f50a7e0afc37b8013211517d693886190a2a17d2168c0bf0bb214ac16847a580ae1c423d0c05703fd1e762fe81ec8f2b214441e4791894e14f213bc79120ce00e43ca909304ee4b8c83a905712fa56e4859901908d6129c84096c10ae6422c82392472a3a4f8c42f909b214246f44c947958f221d848334791807206d445245a3890e213c44185a28f1f15cc83e401380264fba3c5c0132249012e009804a8b4f004c2d340f1802603c23c3c01319b9054e00981528eeb004c6db4773802630ea191c01306451dc60098b088ecf004c5fc474f80262b223a6c0131569168e00985a28e97004c6874747802636c2399c013194d1c960098a968e23004c58f470f80262d42386c01315c11bd60098a808d93004c57e469180263162346c013189119ee0098c968ce7004c5c0466d80262e3a331c013149918f60098b768c67004c63f462f80263252315c01314e518a60098da28c33004c6d0460780262afa302c013146d17de0098aca8beb004c6c845f3802630ba2f6c0131b7117560098d948ba70f4c97a45d1828e1c3a2d5c5ab0ba2092c815857321d517468678573204916ae43f90b680c30184ab8459f8f1a50c43c5459b8fae3c722c9d2170dd658543fa45918bfe4a5a2c7c76b0eda058a26bc4d716da03045b944d7817a02fc623440d815615621e3c0131a9a0d7469840eb81d607b2061c3c70bb2144c06186c3096e135c439884d104610322b7c013178d14ce22195530ef2157a189c5fd062514be297910721f21d64897452f8e461d44883875f21f514760098d7c89eb1e3430842639a4234cc655869504c511ce6028be1180221045ff442b8c0210aa16cc3c127f20b648d48298884f4bdc8ee82c687ef004c64c43f5802630fa1e6c01319c10dfe009881303fd0d6e0098d3080af004c02b431d80263532161d15505850bbe009881285bb004c07380e519f90a9e0098d0683ff004c56641f78bf645d20f2d3f92cf9078e6d48ac50a6235da0eac0131b4905fe18e8a8682df004c37b853f1b722b347e88d06819f004c6b6406b859e0f6ca058385102206ec0e087e702ee26a202ec2bf170d004e009859302fd008e3b4839f0439004e02e8013004601ac54c8b931a6653943ca8caa80bb033c29785f30026174c011806b1252181454c8b931a66345402e853306fe18bc27a8d210c0e1adc60383ef112a34443f2916105aa05ccafa8ea922fa0494058872306b630f42de83f68027004c067c0230fb5004e06780230fb614bc2f9801302de17540118a991a66109c54c8d351a2a26c4b4a8d2082df01ac5c980238b2607541e790db0b22008c153816e83ab01ac3c3416f82de17d43c8416f8baa01ac0b79649024a14740ea416f958e336c3d6856e804701ac2cf802282170afc58640cf8f2a004a064d64919be58fa035c59f0b2607fc0358593125207fc2c7844f161a0324204817f16420f340b78af1080a18145aa85330b22022c0f18b270d9a21243e680cf03ca049408587232acd078e2c8808b0b2624a42c7816f15e2494407a80f321b6067cb2440c98b1e164c0b78af112522cbc8db94cf293a0fd4064808b126e082409c81f682df164c0ff816f00d705fc5ab82dd11b621ec0358b4282df163c2f6859303fe0fac0b78b2f03c60fcc05888f282df07fc2c989290b1e113c5868b5502fe08ac1f585f71642164404589651686039c57f84730d4658fcb24872302de0494177444f857e05520ffc1ff14750fd693d844e871f108c8334023871e008c5728b3914761e741fa45938ece004a2c7c0230b22022a16ecb57292e2c8210ec3e107061d3409982cf10221ccc10e41ffa3ba004a067c0b1019e03240ff810e80470b7401180128a5f0a9c009413182620a62294d63717da34ea293c5751dfa408c128901e8a3f0e645e0451781ce1446087940903d50b468a682d089e33f7c2b88fd889b7018c0c644d9879e4b1a0efd28d282e077a265c73f1a7511ce57f84731619115e1e5946287470e8c3394133870604ca229c3d90cc504c6b758130889f0f74315428d811a) (ReplayFast.packedGroup 6 0x2bca180c925158d015e02b838a85bf12c430280d484f711fc06a424381560c0210ec5a101a9075e2f285db07ae1f948b0824303ae53ec2e1870883ab56c410e40d58a3a075413d853d253d01060468041051e03540e680a508a90b3605f8728840b572cb0040eb87e61c4c421884522b603aa0cdc41110861d940e182050bb61be442287e522b6254c0cd816e84f717fc34d40eb8bfa0fcc075953084cb09948988755227509963ad87512265088e29584fc83ab35ec11182cd04ca2eac13d8ab30a3a52246c0943b184235fca728cc5057e31e435181d519e90b365598d7b0a3a09945d5827b287630842fd8d550792457c0738d7684cb35ec21382238b322cc210bc393235907de29c889f14b5071679b85751dfd057e267821682bb0ebc02540a18b7a1842001c5db0bf60fcc0e283cb0eca05bc311841106ce3fd4a288843108a1ae48ad82050fca07b4754815f02ba0284015800304461e8c3cf81f701ce099425c83a1102e1c5416f82cc85df5b6422842dd853e00ba13dc58d1af61cfc69f42778126026c03384a8842f092c10b827b0ffe22bc31d41998cb606642ab84bb08a10756072869501fa3ee20b9c1ff02e60afc07e80e185ba004c07041738212108c15f81d502e652f437b8013037e09dc0dd41d5857e11e400986f70f16415a0d6c2cf07f60d32064c31d03fe0bbc0ea81ff07fe15bc1ad86b50e1e0f1c30195e3078e04a41ae82cb0b42147406487df035a01fc1fb40c9879e1f948ca8901019217521e3c5990e8d0d6e93d85a683ab15bc1fa831d0d8a07fc0ea877515da07bc8ad88430c4200bc06741d580ae0d6c338874705960f3c1e3877515da07540f792c70fe217548ca80c90a3a17b429885928d8b07fc07381d48be70f6448142dd85ba1d9c07485f28d6b015c1ad46a7815a0f02348c8f724d11a3630f96e08cf724ac96146398b1e18e21b9c67b06ea0dcc364467b8d220df438846738ce619ec6268c828cf71b0435f8c468ce7365c62586c519350e5e13a8397088119b60b3866392d6011c8b34659a6821842327c64f20420684790464f834606ac77e43438da60d0a31ec3e128a23fd439186fe8c671a7c48986a28c5f18bc7798fc904923f1a317c62f1de2092c777462f84ae1cf2128c25121b20924863425184ae0944856462ba0821ad4b308f308c0b1814247848d08ea3d4a302c6cf092611f488d45f7867e365a2fac29507810c8e1918d6e8bd73c640d090188b5b419c0d58f188a1b40640d1906689e716cc9c740cd87c20332178c2f121d911962b88573206d0f368d1878c877723f4649402980520a321d7c6e7034e067477d4367879656da194c65b06510cfe67c86eb1b110c8e4738cf285cb0a5436d42a787761a9a150c5b526e109be36b929c84b317fc2e74213893a1192107c3f326b1066e2fd819a83bb1bac6a241b7899635a20d2c61524e6183a0c1c57d0e3217320b7c3f32339054e2fd95351d7e1fc403b87e513b60702081c1c92a52173415586b32aa1037696b83c0816f055c36682a1108616b4a70402f805e03c40ff402f854e07fc06e83f70306040c0d2802f02de054c210876906e602dc1ad41a582060dcc3d24103830605bc01782bf036e1c3c0b781dd034a00bc0b786a3041e02444d98f0d1ee20ac40818fb2841f054c35183fd02de10843b48213005e096426a826d02a61a8c3b483fd039a0f042638299015609bc2f582e5228e1de4369820f069e55344be89b285cb480499f426f8bea572212cc2b11c0e4afc15482390c9e3e9400f421383961ce419f872c83bb05bc21382bf034a4b740a986a3057e036c2f58769084205bc1fe81dd042603540e6826d097a096419884a509e6381c6754259837e009426382bc842700fc01b81c083bb00bc0b782b1014609044d941a58d2a418a0c1c2bf005e05bc0a9805703060dcc399850d06ce1d2a0c1d03b03060f3206ec2a703fe05bc01782bf01ba06941e641b780ae1e1c81d41a5832e0fdc19180572076060e109835a81bb0a9c0ff816f057e03741fb807f039e065c1be8f0d2c5a3dc405e83cc81bb0a9c0ff8057032e054c0b7802f057e0fdc06e866d0a1a19ca06ec183136603749474183a93a06944be80890d960d3a099c3b90ed21db474f9645062102de0998810805f0afc1fe808d005e108c20e931f02a61d3c3158183004206dc414865928fe1c8400282ab055a09bc05b83ae836f1bd431592d304221e042fb81b70e9a330433141b78dea18ac13f872483071adc302402f857e1e84414942105ca054c210802f2b0252443b9402f857e1e8491294131052096431782e502a60afc3d0928d10521084a0b9225030606dca0982592842077433d802f0f4e18ca12ccf1720ca096484841b79052393c91294172826023434687710dd206dcb468629855200920eec76f03ba4894a09882904221c3437486290c791c364148e4f03ba4894a0b808d2d1a0aa401294e5036e1c32172c2bf0f42508441482e50c0b1bd43a782250d8217dc1ef802e85cb1e84392862b057e50849129417282620a404686e92d1a0aa43029103200e0b9489a46059c9e10840c18025036e18123a6c6c129f6236440f88c1050220d4058874d09ee143ca2747a78a56130c36180c110711a8634a86188c5302f4140881b103e22fc46c88890cf6281c31443af87fa)))) (q (q (ReplayFast.packedGroup 6 0x146c75f41b38a6205920ccc40103a905961e3870a82bf110c3b485330746157c25d808f0b5d016e29d921a80af0f6ca05403580ae00d40da805b084604be30a9429094616ec9c540c98f120f7c2f080c8822f127424c939880b706cc02b805b2d4e17fc244803500ae016c2d9809d884650b202dc09d006a015c02d89af036a06cc351936705d2177c027822f07be03262178614813b0f1c28b85931921016e01a84232882015a01ac057036600d402d936b0b4256e202dc035040e032402b81b3036a0d540cb80771076169c7258ff7202a06642c98bd9182a045ca408849108e20543d582c504be097414f805b02ca016c08b87d90fba1f4c406812f0ec60c9411b40358122015c01a842b058900d604e80570bfe06cc0da84270192081c2c8808f06be069424e85870a9a09042e1850f0f1a17542b5809106aa065c03b815f006a26240fa80b11836080414a8a5b03a628f214acec5082507d62b585910b4602bc06f81f514ae2d7c05f8c1083eb4d4c531415f83ee036c2d1409d80ae06cc0da805f013a261c24e849909e606942d88560813b015c04e943b0e910276173809d0e91048e0e681cb0481027602b81f5013a50a402b81f5013a16e41038335070606cc02f80cf268e023c04881b50b7616fc09192570d1a09041149369093e49640548fe3058e0a540af41f5866a0cbc9a3808f00ae06cc0da84a303ea13cc09182412506495c24f80a90c0b1bcc163409d866a0e0c0d9820700be033c9a3808f00ae06d4254860b24ae40e444b809d18ea09049b4849f24b2057e302857320323dac805900f02be405a302d06f1eea414483f815f2101127eaba82c4840f015c0d986a3093e129c2798e7f00be261c0bfc68d25a10326302803d02fe4df40d9817f040e4d9c02f898703ce4684162820724ae1d2419a80c8879b0f3416346058c0a05fc3514605840e05fc301d36706ed081e0bf80570bfe06cc2da82070bf72354998420780ae17fc0bf86a306ee508c98481b30b6a39e4103942d0a7a55543c68df723460b1a1bbc37720fa11bc83945a39ed23de42d18f728bcb0fa431894da86ef11ec243906e840f16cc36b94231cfd05fe2138207174a01dc21385e50122023c0bf8207179206cc1f9805f06aa104c189884322b6180c1bb4207840e0f2403b84270122023c2f2817f00be17ec0d9835511921ac4421915b17da36a4301c05f0aea0004173868d191a4b4434a80ce840f081c6b742e7893a126424f87c2840f179402f81b318e2081c4c38001093e1a542ba9014840f31c42f2808f01221d24346832f066a4b4434a8e4b21320b14163878d073e1f520bfc05f14a22aa453a8ad10bf60f241f983550816210c8ad953101be0ddc67888470f56212440a88450fca1a5412f820702fe0e0c54e417f87162a640bf82e705aa07cc4ce8aba8bcf2eb45dc8623177512b6256954e86bf17fc30a8611093a0d7a2f2c1b50366015c04785e488af175c22b45e58bba532c2eac5ff266212642ea40358122023c0da8035131209040e681b30ed217841f4929d1fc612742c545d589e6161a2e8c03d0bba1c6a2dac5ff09e6248c13740a18b6a0282091c12326f20e2a0ccc5ff033251222d3c517078e2f722d0c1b300ae18040fd84051bc24daa067c78f2029032615e8267058d015e02b838506fd015e0648057019d032697b80c880af07fc20480568913508c984446b88d64ca206ac48901a9165e34b80d48917122c06a4487890e0352041c08301a9149629280d48a37146c06a45198a320352298c53101a9121624280d48907120c06a448f891e03522cac59701a9164e2ca80d488fb11f406a447b88f6035223bc47701a911d623a80d488e311c406a446f88de0352236c46d01a9124e24980d48923124406a448d891a035228bc69901a911962fe851682630edc09842e988ca0ba21cbc807072d06b61c081ac8b1304649c142a7877a0a9a112c6b7044904fe133813e86d7065c1b545818bce17421d0c5e70741080e1d58202869b0d34b3b456f832e234229cc58f140114d69b3969906b514b627996468a13194435e401180221aa20ccc5dd0bfe19d42a291670d0615848f280050331120624080d488ff4554025430b845e017ca43804e85d340d42ba9120856b11fc568422b8f7617320f8c1f10a122f320f8c0e501ce313a0b0c5ff0cb1020604080d481bb2d5406e8a3b0a422d0a06ec22b06360034578830b009645545868a3b0bc60f74a1881c705d21da496587890642526ca35811b16aa2d0c045818f01ce05840f88fa9162a0ad406e42e996ae2bfc0259155161a504411580b12862049411d8b2105d21b045aa423b829650c2115c04b22aa50c45aa8b0d04562d5c57f827f047508ae59383fb16aa2d0c0258a3b0a4245545868789115a08aca4d8b210f624102187c4e11e1508b6187822c8a3b1b8404f8f7b240a0e5a27ed02b03423cfa25cc95d239a13e42c484bb118512ce2bd858109d912c634380730bfe473a1cbc397199911fe56286eb151d11e63a4852e831b018cafb921f031910be8df8611155614d21fbc1c10326012a0d4c42f034606a21fac0d50b0a1ea423f415d837205721e3c69301a90e86395953e86cf18cc1ad435d82820564470435b8a5a12cc06a4329a54a0ca4228434d8bc21e8218ec08d23f2137478540eb81d6) (ReplayFast.packedGroup 6 0xa1c7cd8f851f2a3d9c335896100b30164282845a850f133c55d4103a76e0432076c459059e0e041ec88111c961f9a032c2cf07020f6403281ad01d90196032838108b20fdc1c083d91022080c167803b1f560a1c3f395290396048c26d9349143d03b6229810306ed0196167838107b203b40d6806484d71b8454180cc80cb040c351827b29164bec0328a1e84173ad42378eae835b47e4b434103a29e0432076c1ff0bba07fc22c810308a60afc1ec823b07020fec1678789008206b456886f7056a082c0e485c70b82172c76580fd1c1a1a545338a7101da294a105c45908a60afc16783fb07020f641e0828d04d209acac482770aba20249e5860906b61f0c985801a82070f6411d838107f60b3c0ff84590f1201040d686e11506393c1e0810304165612115c1d70455082e346820a8207157422982cf07b20fec1e084590702040c105d05d0581040e96186850d06051c09d8555239612bc254930b031a182408141ad877e0ef40468311035a1b8454183971bf106b614e865505c9010616783fb07020f648eb80db2b960d94020801f13120afc92d85f30622029c22a8453035a56ec2ae85b70b7e20ec4be84af276e00542c1868d041508ee11d81fe86c30a942d1433786c20cda0eac5ff0a8a4e2c25186e2819b03340ea847b221911b629885251b2d118e24f80d508fa41ba205c40b1e9211f4884440b81aa11bc7a84403a47250e21fac60b08c5078e28c81e287c70dbca6f88bd10861694a9943258d7a156430d812d001e4792175c75521ed09ce8b0888f04e50b2e17582cb090a120c79f42eba1c63cf424590ee85973cec24890e485930decaac8ed0858750340dc42819c8203540884217a0463c1412490268423495c15e41dfa81a09ea0ecc7792835075e35385cc83ab033488941b58d4a15f42c183f482d71d2400089ab077505561928db282a70e342d6412d8c3a1134260412788f63c42088c5171e29043650f930f002903ee2d885b301f502d605a810d20e611b483e410d890611dc83740fba4c2161207ad53502a61fc428781d681e742ac46440cd890e11bc88f40bb8c5a4fe4add40b5a0f641c4238908681674e540174079831e490c1ff86012ac500a626e8558803303ec5978aff06f202cc586807916ae00a451d801915e2012c38785df290221143f294e915ca0f8c0ef8217164102ce07d807916ae00a451d8b2f0e1e012c8aa8ae50df22c8457f83792902211442487e522c22054afa8ea922fa04940588723019a464c10881d480f304b400c8af101762c54059807901f62cbc51d80290ed2037c0e480f3161a462c590836f016a4d4a079c079025a006457880fb165e28ec01484030e1e25e457280df017a0434a5340bb81f62cbc059807900322bc401484030e1e25e457283c9233e21244608b4305862d52059c0790e1e012c29d8b5501661bdc0ec908a816703ec5978a3b00f20064578802908061c3c4bc8ae5025a037c02580f301ea0434a5380b1017a2c3413386d907d20e7c94391fd053901e651d8b430a422d52014cb55147604b400c8af102aa2d0c29080fb165e03d407980df00522b9466087cf099a529a014ca3b025a006457881551686148407d8b2f01ea03cc14f8b2707de037c48e81c3079205ac5ab87650e26176c3df8411161a3fd405880bb0166210c42288490d721f943e695f50222049403c802916420b2c0938794805310140e480290c7905ae07d8b2f07922c9c1f7816b06c6102a0b5c0fb165e0f2451d812d00322bc40aa8b430a4203d40798405164e037c0e4804b108a21248ca87cd021e02c405e8b0d009a099c36c91a307d20b2414e8723042200a41b181b482ab2c9c51d80fb165e2c540aa8b550a6205ac57283c9050221244608b4305870f1c8a0428181f61c04597416b81f60b0c02541558e1e012c29d80190c862bc2096cb5500322bc4387916b162a28ec5a181d90dee03a47de410b8ef21c7200cc0fb165e28ec00c8ae5025a3b8a00cc01916ae03ec0858b0d02aa012a00cc0fb165e2d0c2fe80191475043607d8915165d042e5a180fb165e05ac51d40fb94762d0c0858af101f62c340868b5481f70afc07d41b585d62c8207dcb4301f62bc42fe8b150e1e012c5aa86f7147603f457f8fd10a7606d2086c70f01ba2b941e9852101ce02f43df94a924822d5c1cd87c928e64b2a085c70f01ba2b9431a8b5716aa28ec97e80fb16861484085861929f6236440f87cd01be0afc58680bd021a0a0412b8afe82171c3c31a8b5716aa1b0408540fb8e1e012c5aa8a3b01ba2b9431a8b5707ae176c1ff860118de4bf40e485df162a16bcac18b4303b2546c07d85210f6645940548b0d0d6e0f6c30b84fb011a11545b245af8b5e1c3c1ff860118de5b1499c92fc8b5f1c3c30081c900960ffcac1859110763c2a2d3c5dd0eba459a2d1c5a30aea15c47d345a39fb615cc7d645a1891a3ba22b0cf61090e3d3a28bc4871e1d13867b0847b1ead127e788846f1e1d122601a803726b510be352852e86bf000419ac7510eb241a2178c0a705e10cbe4828f7e848717742a2944904861732192c73f1a9d0bc627084c085cf139c98942958bfe3c2a13bc0fd01f601a4b6242738d022e1212fc41724510976139857305e108de1e495d2840f3c340d0900c83eb09dc1ad41d58106145c12f41b58106)) (q (ReplayFast.packedGroup 6 0x4c68d9846a821304240d640f78b56095412390268177455405d40d984c2004a063c0130bfe090a05dc2bf23ba012c3c6856e814b1e6c44d409d805e029497b80dd001602742ca804e813b002c05292f70136027405d915508da14f478940bb813602746e29431282200fc2f180bb0316036205dc09b0d4617fc30784e90221002e05292f701ba178c04e83dd001a03c415f800b017617fc30886f70282108c28688751e3102ee017804f00160294a0880f105120afc97b80dd286200fc04e83dd001a071c1098423082e385c2df82ff256a200c17180bb065a063a05dce170b7e1854006814101fa1bdca1883dd038e17ac03384a709465a8c08d8fe317be168c1748695087d002e66080a501e20afca0880b1013a00bc07b800b009e082c45a400b814a504407880c7057e45542f1943107ba00340e385ff0a8a1844005841b017613044338e010b9903de05292f701ba504407880c7286200fc2f1809d005e07fc94e85ff0a8a20dc3088e7f084612740d640f1814a4bdc06e941128620274017800d01e2013c0b980f702b20b0409f92912862504401f83dd041204c209fcefb02323e2c35d82612c3d03de0528173005e03c497b80dd2862504401f809d07ba003416080f70262330409f8bde82634d2460b88a512fa0d3ca339257026104fe09f853b0542086a09fc6e1027d086e22187b502fb0d6c3268366827f08b423983711e8103de05285e3038e00341ee802f282250c497b8173058200fc211817d17be37cc70b86e124da4a4409f822d0b7e501c19591a7246a03da109c6f701fa05042868119031a3c62105c0e52c3a54d20b9c2c107fa0294a189411007e178c1ee81c702e651dc6f98e1724da59ccb0f813f0b7e0bfc16c417381e24bdc006818f005e013c05280dd013a0f742118749035a305c033898681e3029497b9431282200fc2f1809d253a16443f080f102e506b677d81a3040d03c69488dc4814706bc10f409d805e03c404e92f701b902762f19431282200340e3819700fe020404e80a30bfe164430884230836042442b91df001e587c0c092b5057e060c08d81f101f300047d987531f7d028e0518e81010214ec051809d005e013c03f807701f20afc33986e10e9223f484e40f9832e0d54006818f0dee17ac1ae894e814702740cb800d031e042204ec1ad0bc600bc04e81fe8017028c07c800b0b5108262118df283ff166402741ad821206041ee83fb084a06b40eac599045d06b6a089431007e20dc0c5c0a702e506060d58e3e82e717fc2f181c723e5042603b81ab040d0296078802f805e51c468d8109014a13ac30a40e190ce3ef2052c02f1a3603842f7876907ba071c17e956f1fe202940b983fb28ee501c1604173805e04242138d1b01c259cc2f783dd28e2372cb0f8783001a062c98186750116473c4c340e1a7ba00be0708789005e0a7c00680fc81c31e2416e8789001a0382099d14b1d5104b62a68e7e819b0e143c64065802605ec2ff8065006a232ca244065819a14f4096817b037e0e1403283cc825b0334a3c8540821b124c06a9118819b0334076c615021103360bd80cd0b1603b416f874300ca1514a2485b12526157a081c48f08ea12047a340ed82f616d40ff803500ca17b4351853121e503360bd80cd006a232a066c17b23b603341a7838504de1e4a066c83b00ca152c0bd87430afe15e48f2800f000a1a8c1ad80cd037203b427692d90e0d03b6228812d0ab103360668ec10926375a066c48f091a376a032c01300ca02cc3c680130bfe1784307853d107605ec16a85450cea5124395873107461d0ca1181630d3a1d5c25d855d05023c2a059d479021101e61f9850280cb4a7c2ff817b070a5a9c95481bf0d06084a020d205198e02f45d6401386fe004c0b980b280271e841bf810906e6004c017837e80270a7c00986f7071d00b6020802d07b201942c4855d028e59d4b528311076e0ee403c86bd0a1210ba03cc1ff0aa617740668609092a173407680790b0a060c00780ab1012477a03cc079031e3b6c0c840ed83fe5a9c02c40cd83fe4a7402c406583fe0104016831507ee15442e881d500b31d241808000808307fc8fc804105ee0be41fb825b094613ca020c02d23f24b4c15f81ff0dee0ad4020881d00b251e494f84a3092a45ec02587e71d423ae44678e8880b30f640d692d3057e07fc01686f7056a010403c814722f604bc09187e6808314348b6804a805b0f640ff845907f60b3c3c480650bfe00b4066808d008217742a286e11506393c1154041859e0fec1c083d9057e010402c91cb030206243f381cd23f90336167838107b256f42f94059a76e21da020c5c30b8a171c1e0828d0aae5622016c1ff00ca17fc0168041057e114c02c93b70a8a21da02cc3fb07020f648e5801513b206242c184af12fa352c408404188a607fc22c87890dc22a0c7278065005a0b3c1c083d9008201648f8808d02661d847644059859e0fec1c083d9239600544ec81890b06082425740418dee0ad4895876121fd00b60ff84590f120b3c1ec883b0d4600b43708a8304d6393c08691f1276d00b6351883b00ca53142b5823b00822b4416783fb07020f6416d8275057e0f1c076810304160f04add828d0516033401691cb25f609ea016c2bb249a0a1c861911522163e447eb8645005a086c3358058850f) (q (ReplayFast.packedGroup 6 0x6360c6801286cb16d4009435da382004a12dc25b002502860508012869f16e4009434989fe004a0b0c16100250d1e3368012866f198c00942ef85de004a195c6350025096612c8012865313cc00942a18542004a190d429002506960d28012862b50b400943118856004a183c80f00250bf62e7801285ef1a0400942e58cea004a16ec7b500250b66776801285ab263400942cba6aa004a15dca19002508ce1198012857337cc009429fa2d6004a146ce2b00250a264b58012850f459c0094281ad8a004a13dc321002509beb51801284d74bf40094261ad16004a12bd29d0025094ea448012849b4b2c0094239a882004a11ad283002508b6a1d801284534dac009421fa53e004a10dd2970025086694380128427497c00942118dc6004a105d1c7002508262ff801283fb177400941f78c02004a0fac789002506f629d8012835b184400941ab8c1e004a0d4c60d0025069e305801283471824009418f8bc2004a0c0c5df0025056e83d848d20f904e623a847b210d03c65828b2b15d22c6c4698b4081771bc4009405397e65394622401787c207f41a6400b802616dc2df86110ed21e3400985b70b7e18442118013002e16fc1df85c90b8a16dc30883f5101e014c07891dd009604e437b80bb00160ad41be8ea2827303c415f80ba81e3004c02985b7002e16fc1df85c90b8a18441fa880f0ed21b843c680f11506252474f825504a63b242538dde80a7004c2df85b70c2217241df85c507ea005c02980bb80261da42df85b709e9014e0058a74802f004c2df83bf0b9217142db861107ea1dac3b48017032e1e3405d84a70942126c6f4805308a60262029c5bf0b8a58142c2822f0cde04b409c83bb12723af47598053087904e6129824d127e0d1c4aa412d9d2e15c475340bb80261da42df85b70c220efc2e485c507ea1e3405d812d00ee108c45996f1190104b600980bb0ed216fc2db8611077e17242e283f50f1a108c09684a302b63a743b585bf07661da41dc85c50ebe1d647678ed3139e04e20adc3b30ed20ee4b7896db125a04e609c834902f606bc101867a82731da435295eb028e49da096c8b32de2377205dc0130b7e0efc2e485c50b6e18441fa849d1bd206fc07f96db10d23a7204ccb4d0ff100e66998b6f14d2316c62a879918ad009e75b85711da5005e00985bf077e17242e285b70c220fd44078017004e1274475804b040600e49a48e471c76233c71f4027802617241df85c50b7e16dc308880f0096005c00980991c260b6c2df83bf0b9217142db861107ea37144a3818103420c1c70f8e57004e095c1248e4d257638ea013c9470c92009c10c880110b24b1472184a10eb6393200bc0130b920efc2e285bf0b6e1844407804b011a0ef43b480bb002e02647098205262a0a7428e4099834e371200bc0130b920efc2e285bf0b6e184440783f5093a128caf58013009616fc2db8611011a0ef41df83b30ed217141028d3900724c5400b8119025a0a74119822f013207dc1168df88177004c2df83bf0b9217142db8611101e16dc2e280bb124e158a05dc08d077a0efc2df85b70ed217141029315053a2a0c728409982b2387a03dd1f525dd01be00985e307ce1054009809900de0f9c133807b0802200c487407b813201bc1f3807b038e4b3c31393f923e102668ee82bf07ce071c1dc83b3013101ce2ad82b880df004c8ee82bf00f608e4412838900e601bc11a815a80df004c1f385e3082a004c03d80bb00e601bcb5340bb802604e448740998726099c37983c10f1a00641b58eaa80f7477423f801323ba01ec15f838d017608d404c81a328f2063a04cc2bf01321e320d1c36d0356068c783418b831637bc783418b834e06847f740bb80f647741f380bb0316305c03391dd057e01ec1c4805f22aa012c19b819fa01a15cc82f418b802601ec05d91dd0bc617fc0c580390a8a161c2f4929c8317004c1f394548177004c8ee83e7046a178c8578576813301ec04c8013046a02ec00981bd23ba584404980672d4d02ee00981bd23ba0afc1c68825046a024c033815a8133004c04c91dd00f60afc1c68825089e08d405d815b80be063c3a4825c8177004c2ff876923ba178c0e38a192d4e060c00791e88133004c8ee807b057e0e34227804b046a09d42f1809901764b34224849516ca3c7c94e838d104a017c0c787490776056c27e866721a902ee009809923ba01ec15f838d104a113c025823504ea02ec330861b0cf21a0c22e805f031e056e0d487fd09fa3c7c32788fd0c7e40b47a190d502b6389a05dc0130132477403d82bf071a2094227804b046a02ec22f80130bfe1da42f181c70d1e15141d094cb0b9a058c25f819e817747740c782068133477403d82bf071a209422780bb035a02640c541ad817647741c688250cf2062e29e82ca8177004c1f391e3065101ee05d949d0802099c05d807b0316191c21482bc831701ec4be91dd01760e7c1f391e305c653fc03881738aba04fa03dc0bb299e004c05d91dd057e0e4c1a786cb089e012c1b583e7038e099c200880b063608d413a868f045205cc2f286610cfa01ec15e805f114a3c7c5ef8159204a40ac78090210c7e389a0b9c013017647740b982bf07260d3c365844f00960dac1cf840104ce156c9ee94ff0aba07d41038609114a23541084173a93a02ea09fc4af04f5) (ReplayFast.packedGroup 6 0xb5c22982e1009e08b4052847109a203d415f845b03fa026425740258842484470392bf05520afc32884ab001606f401280db09a2250c1124043826201ac1c286a3084e094c1fd805728160ae41d280db0dc20d2c971804302c20894268406b81761a8c06c86a300d603b4250826101f619a4126842880d7108c0e0812503ea02d411780bb084e04c403582bf013d01ae09884c7016a01ac13c8000826302d40bf409f845e000445d809f1bd6147a097c629242102ee3518497093611d40b082ca816b02d435180b504b207f4015821f0a8a126c250809901761c5c144411789a203d64d986728193036c370867314ea135c7cc87611f1102d605180b5084602ca05ac1bf02f6070407a813f0b0614bc08d857b02f202d410481fd016609140e680c9083602ca07ac1bf03821574023852f0afa07f40a380b311ae106c0df8703039a02d410480c98842075a05ac5b70016095a035c749000200f6470873f02aa0774677402b9dba0b6c0a3803d01ea08e405a83d9070e45ec101814308e204bc0478123022e032410393312072129c0d1813b07661cbc39b84b104820b0c13a82bf00d6262437b87cb0e921fec344826b07fe058c92e83c104e20be435b802b11fa05541cc86a1117500ae098876120023e34873802b090504c68028f9f222e432c015c02b02610b0e1c383d91d8e1fec18882c0840f00f405a8387028645ec1ec814701ea08e40fe821304ae081c763966b0ff5081e01e80b5070e45ec047814706520e3c81f81fd0ac61cdc23f82570426045c091812f01ea08e415f806b0dee1f2c3a487fb0d12106c08f8538816b081c05a423982ba08d601a81ba840f07f418a83090f1902d602f803d028e03d42388edd016a01643a48001099623f40aa820703820d5411a826107e908d63c684132a5a212435b8864840f00f40a3812f006a1e3448882c6816b00f40a3896907061e34097917a807b00f405a8147040e00d40ad403d816a00f4a96858109ce0ca2103c14703820e1c3c68206824f049c78a847d20f9081e351814703fa0c5411a80350586081a11ac1fd062a1a8c8bd9367040f426423d9084816b051c1c78329016a0cc40a383b30c0602d20efc78d035902d60a383b303721a8c0ef403d8a7a07f411c80b52a5a051c11a8329070e58d41c7803d22f503d60de836c819b03345de92f70b320372066cac5040e13342cc8b43045a30d40fa80cd1b5636a468294e51b12335415f80f51a01081e1038bbd158a133425f84cf8b320062266c56b11f512fe6d4805704a63354a728daa840f0274562419fa01a067c2ba904918ca12fa0eac207043a075424e819f074608bc83641d581da087c0ea44bf8f860002258c05f05fa013a257c2a509e103e615280f8895b2de464280bf14e9002e1d5800a893f30ac05f8b6a89231a8c12f448b831e093448b82c6890b16943724483a17a15c485b4481a43a542a098c64b026225820cdc3f3033511fe0fe81472b9911ae1528fd2864f0c9c249821684a30944235444f891e113c24685751e09041631581050c5d056e0e0803d26b504e609c815a820f23c40d54105820a041c2d0447789ae28fa1fac8810a3e0fd4265446f831e095a1dfc46f077e2aea23ac1f501d911ce0aa800088e311cc23784711b5111ce55d8d970a423622238c52b158911be289851515a111b62b9907a88d73cbc79141fb8232011400f41f983f207ec2028de088c3049c78a43279e06121c782425f86b606f406a413b83fa04ec44b40978a8a07f410488df11aa025a07dc0ed06621a8c1ed84a104be484c07d8327009d10a60b0826e864f1664137804b02c3359c1c3917a81f708240b081ad2c0a0fec07d842485171664025425f8d4603b41a784a10662484c1ed800b057e0c9c22d818f05fa4f743bf827b049a16ec10492bf0d3e4dec148828b0c4e118420b825f0de60e3c9fc940b065a012c21485ea88c310941f683fb08c211ac180913888d726cc0f88fbc88c30ad447081410bee11840004145828a2f22230c51f02aa243405f94a888b70afc07e4459ac9a46cc4b042a3858e0a8c162444181363d82192c08b17810106020844085df5afc201868328720c948f2800505dd100e0c084dd0805115622a8f5508f63d7a22ac47d09264482227c48d091e3d7a224c3c90d610d4e1c98353072110fe3c6952d072510f621e8f5708ea3d6a21ec48f08fa4472217c54b02c510a64c388e083b311ec722410d821a158205ac6a3016a14f421440b583b214f405a41d9885e108c29e81fd046a0ca40ec442fa83221e41fb442b8926392a205c40b0ae215cc819440b8dba40c2088c42905bd0356088849301aa41ca093c493024d025610481fd0129040e081840a8853087c2308534882b164c0274307843e02cc2a2853d09ba0c1a1fac2012321028e1fa820903fa087c2a288d511be0e3c051809687eb08242fd821e87cf18143c643d19f1e1d847d043cd8d5e09c21dfc5211b2d0ee62fe807915510ede28c851b15a10b36166886b10e6456c3f684ac876715141c7427380ca0e2a009c2730025045e08b8012825f04bc00940c98192004a1d1d6a700250e7e73f801280b7016c009438fa716004a14ac2950025090e121801284ef09dc009438987a2004a1bfc5a700250dce258801286db14b4009436b8b22004a06ec0dd0025))))) (q (q (q (ReplayFast.packedGroup 6 0x1401881bd030219e424b865302c612ec89f8ce906b900c6002803100ce126401d8d4b0146473c30d8021044d00c600281bd06b61114223931b2a3a0b62010c291051e0862002c0210d460014868825e804300143518021012e001435180d48043476c9b39439281a00c4010805e8063005410e801880430c9c0358575090e124c7a64005a59a13bc8ed80210cfe4d74052800500623a0c104844d0e0e15142c792d88063197c98d8706800b4d2c002935d041213bc8ed8049063a382c9ed8031050d012627496e7269601c49ae820909de476c0c08e831e3e100c056808d29b60f84382838a804313bc8ed81810042139c02480b528725034185806b0926071412585271e5102d68ed84ef1d063c7c27484e709ba060410480ad011a536c1d58294815b0b1c046c4230359012601084dd011a197c0248b65044e256c0b18683015a082414a82ed25c102b62738181061602b400a8595003102b6a068c7309de476c15183b1015a068c015859b003102b626e855903720ebc00c4021804202b432f80afa6360b62056d1db09de26aa010c4ef23b637343158f1f0d6e008496d848d091e377405780ad18e650e4082844f158d02b624784ef091a377405784e3030248e416a81150db202b2057c4b3281902b6227821f009d029632b823e814312ac0814085813a00540258bb51a42024400a804b190a34841b8809d00fe2ed4094861306560afc0428c2a812325fc6cc4085802a012c1aa8bb5190a348467c807f025203941fc8ba1084605640598d8e80ef06bc02b406b842e15d47af90df0492432a02bc01500ae023c048803500d6028c0de805f033e01dc5b890b3130d01de8e8868d25a21d84067406b810a028c00a8057012211c403b80350376231c9f18b71024601ac05080150f1a488c3bd94da81431c5c2aa855d002a109c06b80a70f1a1d143b4818f0d0617340d184a8810b00541634077894e42cc1949013073e11b402f405780ae028c9b3405780d620ec00a8057034614f4051805f0d46033c1bb81d9005208d202bc3650d46015a035c077014603b424e801500d6017a03bc0150146017c9b3806ba10a15cc80e4025803e12f429e4015816a00540128475006a01ac03b833502fe000203bc02b1acd01ae0128475002a00d405a88c716e200ac33d4057a6ce04e2023c471006706040d54025808e005401a80770a1e00940fa82fd04a609341ef832b0be2549421283ed07fa03f45e2955707121e4401986f7011257740f881411f7900ce04481f117ae52646304025802a109c01a806b037a129c012803307b60e5c06d83d08067009400a806b094e005401a86fb178a0afca0580b501fa1d2423540258842106c00a806b0246002c0198549004a09041e0826904da0b02019c02b034e0054035849d094602d4027838f0abe06bc33d8986804b0ed4015803304d6108400a806b094e06f4091800b008e109c01a85c30a924cf412080af01b60afc14780570aaa00941a2852e80af09ac00a803503760d0423540258aaa02240124033834e068c210841b002a01ac25381bd0122048c0058427006a02641e0808501fa0afc15886e1005600cc02b86ef01910216116828102e202ac2e6802b267901ae05a841480af02243394047816a005402383010e9200d402b81f507be2f1415f82b50429015e02b80b5002a011c1808749006a0afc15a86f7005644143af8761226e359c896404784a6011c15f805780562a1c53a8a9915a209fc5694047802a2b44129802b045a1bdc07e8a750d2a0ad401a82a51f9e3f843af8d671fcd00960f88f9c802b009400a80470846043405a8047002a108c076853d135e0e141c3802509ce2d9412680570aba24ac0dc84672412115404283ba80af011c21180b5135e00941324047802a009405a81bf281a04fc0e0855d118d00560128015027e015c21181c1008e00ac402806a813f011c0e4826b081a08ca035c025002a04fc02b8423038202d40df8119008e0b7c0de84210346069c459802b0aa6106c0fa800b08f213540e6855904564c5405380ad067a235c268829d01e9015e01582610142009400a82df037a04fc213806b070a015ca0588b3038206fc06d927f074e011c0b684d5015e03f41588f1f08ee3e1a035c0b50e920d3c012801505be06f400580b500d607040dc841d082e099404f824d0e56318c1e086ad0ef9027e09f8b6504ca24ac904816a80d700944588264802b02d4012801501da0ae424a806b070e0e1404f8239014a046c13740a5a4fa02948e7800504de4f6c0b540bb8c5a581a054c24d0d5a0832052c41701da002c1a7862504de24ac3be824c813f105c20e8385070e03b4005834f016a06c403891cf0c4e318c1e0809904d60654090838e813302a4155827680d7005405a927d038206fc08c807101fe01ac130819480d70fec1a583a5281500560128015037a38ba00ac0b5084606fc03891cf0c4e03fc0e081190842106c0fa927d004a01ac1ad800b002a06540e4826b0056076c9fc966c802b009400a892b0a5d01ae21181bf08e203fc012849521e9009601285b30b7606b421181bf0382155421082fd0b8e1714351821b0262029401582e100d608b40bb812f022e0afc30b80f88087187cad0402581761a8c06c806b070a02ec0988253037e02d4213817703821a8c0218161004a) (ReplayFast.packedGroup 6 0x2a6442e836f108a211c22481d30fca1eac4ce84ad024a1a5418b825a81df03d4001805107920824016805f0b7e0c1454e819915322174077884481eb000c02883c9150e27741ce8845157603be3f280ab815608242c9805e800701441e48209005a017c2f88ee32a96457c42188451092039c280915b0fca1f3467881ed02a2000c66a80bd0ba60494055853106b1000e6a284010b8209d41338003191a36ac00283e910150146104802d084e017c2dd8a51174a2ef4073805102de2f2c1e28581172502ae0de89c680e30c8c7de40318b32017a016c209099e017a012c6791136483c1a6401f83fa00ac1048545043e002c07780f500e200b42e6802506d6007c007818305d9007e08c91df003e02ac13540258a8a07f410485cd023200c417680248063082435281b500521142016c07101de03d401581c910ae50fc01686a3006100b60fe820905761a941b5925b005a4b4409f402d811a4884016407181de03d410f8209016615140fe83b3050e1cdc07b81cd0396172c00f82ed00e24c0c312867705ce00c416e808d07ed03de00583d903fa173426e83f708320bd411540f580564a8c0a681c90766112c18340ef843e002c2a2820907b207f41c083fb059e03bc41b8951029a0fda077c1cd03ad03a62a385530e8a19dc09f40df87b209ac04c952880b300ac06f80e9045e00ec02c83810211016601d828100b216343488efb00fe0eea074c0df05ca0e8c10f800b01ca1a8c06a82ef0856370a072c21f00160b941d186830a8a08249c183d903fa117c1b5849502ba0a240a6930305f6007c1fd81cd0455037e01581fd01be0e8c04a849d04ad037e06f8cc1045e00ec072801b0002261c02c80831176147c6828595110212741a840e587b200ac3a48a1f07020b3c98b8685269218b411040df83ea223206cc2090ed207240ba89f7297607e4b11824281af11a406f829f2aba33ba068c32b1a8a350c69d846901be03a414f8cee819f157c2b2854900ee34e2065c91b09b5032620281f703920af414c83a7077a08aa05ad1ef0b9902be0fe85450479029629e8110814307d413a82c6811f12dc283408983024cfc27c883709721d0c1424087890a1122041c74908e501e60ac807880d707dc0fc4037806e01ac0cb809a80d700dc02b8018806f01ac21e8037010644a42478f608107124c2468f5a80d71a8c035808309c2124c23e91228107020c086883b05dd020e6f684931da901ae10e86a3203a01ac2ba82e500cd01ae7b184932265019e02f803b802a006201bc2d52d3100ce1048348806300cc23d80308067376c23e8eb48063124c6e940278a920e3a010c05f04f6013a002c0310d46009c00c8021000a0b7c0de821c8063008400280d88043060401380490062246c010933504ae06341144031804e0014018809b0092110c2544031804e00ec0248089000a009c010803100920d5c076803325a2246c11784db06c100ce013803b0092060432681068063082401380490065008601380490302095c0108027009206041094021804e3844013809b009200c401d8021006e13dc1ae82c70db216f4033403783024cb40834021804e00ec010809b00920afc1fe82a1041657e401b962d0c9a2fd4262934907ba51dc14c863903ea14fa018c0271236136c010809b009200142548231269201ac15f92d3006208bc043406b800a0084013891b09b6012404d84a904624d24222805f006254940574021804e012405a82c7004e01240c08213004e3844010804901490086013891b09b6012405a800500420adc9b7933b06a5008602480b500be09d404d84c312b601ac01d802107220e4c077840105b611641519347081501ae02480b5013612a411884452692058c151868908021d22024c1bd013500ee252809a804f0014013803b037a012425480a100424ffa024c03b037a009c0248dcd05b10126b5b80268077009c01d802b16c900ee00280270d4604fc01d803500ee4d6a013c083004e01ac02484a50d45012600a82c700920a5c044c2a106b9020e00280d90d46009a035c1bd0d45009e002802700d60b7c274813e80d7009c00a8181006e00d403b805700c612240de81230436084c2df9643058a0b1c14981f3023e47c404440318b56020c0354027800a00c401a80270111020e12a824f02d242b2035c06b01ee091c2b990d880d7431c2b99022804f020c00281bd095211140188123011e08c400a80a300be00d416282c705520abc15881f300d603bc342802704aa097409680c8804f0054051805f05d2009c064c11f0bea0b62041c005006201dc01a815b06ed00c616f81bd00622b4404184608063005416f813f09ce0b1ca6d83a9074a00c416f81bd0b2e005416282af2132005416382c504ce0f9a018c2df037a04fc273801504a20b1ca6d83e107d200c400a82df037a3c7c139804e806311ec78f85730cca085a002c005088600c205ac42301d9019e3c68348806300140188066814b060412b4067837a0a841054031806202941634031802a00c403388b8806302d401880050572086c1b984231e3d02d600286790d3e125c0de864d016902960528005037a0a5c05ac8f1043502962778031000a125c0c081bd01a2032c22284e5014a49f44d540ad802a133a052c209167a117c2c7882080d706040b186d12d7901260c081068063)) (q (ReplayFast.packedGroup 6 0x16148c689cf01920ad433b8211094603dc849873500b501e60018545255256ac2c3407180061024015805f00aa015c00780290046012c2a2821d07d207240c782a70c5a189c1a3872b050e05243b481e1029e0b4c20282b523520e8410892952126016e3ad90a0801f1024015805f00aa015c18d802300e2142c0378407038e0fa42a28769031e00a402d862d0e56153c00185cd054e1304115871f001e4782038c0290046012c1bd8a6302ae294456285fd0891016e2a2850b000601bc0e383e90ed2063c01482a703ca527202bc003150e2b440148abb07de008c025837b230e2124460839d081200ac02f854500aa1da40c78057063629440e3850b0b9a0e34238870b0d16016c35580e30dbd016e1f582eb2b02427487893030c4a0bc468d405587de0154569405780522aec56886c3150e1024015805f07de008c025805700b62a642188a51043a01bc0a48a8f016e298a02dc02915762b4435f8ad280af00a455d8ad10d7e1adca968ad280ab00a4011804b06f62b4422b8aba805700a41458023804608b454e8023081200ac3b7878d04c100ae204802315a600ac06c805e8057008c02b83c9045a2b440148abb0ad624943a4802b151e1c044258ac50dee0ad42fc8edf00e100ae569805500562a6202ac0030812008c0d280290a7a2b1418886c700ae2aec56882db01862a1c225804d07420fc2011c0790812016c2138ad100522aec528839d150e031402a836306de2a740118a9880ab10242138a5100522aec5688a6300b60e7454380c500f2015454c8023153a1bb43e240558812109c528802915762b445318ee3108a1f944ce8125108e1eac42488c11086456c02d827d017223e42388ac50bfa1e74079815100aa04ac06e8ac7063e29d206ec003043e0ecca2484950a7903160148abb14a21764568859d15a501e602b83c90812016c20881371085015e2138a50806f143c385402d873a2942014c0f9020e00a401684090b26087402f8319003100a603c8ac5000600b452880eb1532298c2fe810906de03cc22481510052006410d821c8053000c01b802d10ba2124460876915a2031408883c70226037402b86a30051044e10f8593158d04460018181037a110c38e815f026a0e3a062cad10d6e0312086c3b702c900de0018349006d0426528820f15a503ae531802d021203ac5694109805a298c56884090bfa016c8c0952d150e1adc4ee88431092456c46081ef018b0f5453a4079805a102402d8ac514c617f4084802d29ea2a1c0a585fd084e006420480c5077201e454e815100be107c2cf81028213109c00c81c71532000c01684090866159c421805f22b6151490c81ed153a054495487430e82040c3c687690a4618dc14a4107800600b4204818103bd03ae47c80eb15a100b6554802d002a0064082c36b043900a6725802901a9040e019803682030c1c07dc095092103e6001821a80e321c403840f7832e054a047c08f006503d60de835081df07f47734017849a005a024c04912b100d601a934281db07d46de40e383fa5352070c0351171037602b81b8819b022c5db40bb802a3572056c01501b902a60fe855e811f06f414d405b94c60fcc5544053a2aa3572028c3a305760464944840f1a7221f2027c2870512112c24a9289074500f624a83a28013000c0fe80bb2799000e00482091b6602b4001400980120824001802d8076006e2cc8ac6801308240018009019a367a004c003007616f4290802d01ce002400d93fb02b21fd423287cd016200742ca96ab00b612b200dc209009e0c92004c1f70006082401e858d005a00542e085bf0582014c1ec801b0876114c16783810d1a002407f80cb2b0a05cc763402d807a14841048003007607dc2e0858d005a01445f9809d16d62f7c07180bd00fe30ac0998005188a189c08e81f50151014600182bf03ee03f437b814101c1013e00182090b62013c18583890d6e0b346c7403d80a21cec2908209000600ec04e803d00a6006c28f888b017a58f423281591a8d014e10480030076014c042c5990649014e29080530a420824001803b0b62166466d830b192602f435b811280a70824001803b195634b405e815908c900f6001809d00a2039c39d820903ee0afc07e86f71f7a0514375803d00a6006c673405385b6039c104800300760b44042838903fd01461048003007607dc2cc8c38805b000c0fb83db07ba0f7c0298b6a8037000c1fd8015041207dc2e0801b085a0b3c1ec8381001219744084003800607dc5318051011e07dc001802d185626c43f28845015752045ef402d805a082402f85bd0b76164c0de95532c8e110c03b817c811f07dc0018c1a80e3070c2ec84b7011e15b440c4051805a07dc001842716d5000e00181f7005a109c1e185f1054a07bc8ad884300a21bdc07e8fbd1dc60512028c1f7054a1bdc07e807080070824016842700be000c5688da91ade2f2407383c902dd000e00183f31552359429080e7041200b421381f700be16f42d885bb00a2068c3c68fb71b76164c299965324ba3dda028c1f7041200b4213805f01da3f0c2c98dbb037a594c92e8f8280070824016805f0b7e01440018aa91aca074465e80ab03320402055caa91aca553c3f887e51a2a0f3c26c80ab1ab9000e00180ef157603d40288209005a109c02f85f10b7e16ec1828a9d0332) (q (ReplayFast.packedGroup 6 0x17f4038801303d61fd43e6801d16f1004e0178071004617f40098b870342044a009c023005e012c5d2801303ea2f2c03880b5057e2e143608b79003a1f44a2740138046012c5d2808500260544081803f1769004e011802f00962e9404280b50bfa07ac3f887f5118200dc5e5821d00662ed41d6805d002500de011802f049a00fc35b8bb500660432011c037084e00bc05a85fd003201fc04e8d6f004632f403e80411ab901f601780b5025e02943e480d510360e6c1ca810e80a7110c4b2800306cd01060208427003200bc05a85fd1a3602c40908159020a022a011c09d00821da4029809d1ade109c00c802f016a0eb4679802302461fd43e6801d18e101062138019013a00bc05a8041003a31c4025c02f016a17f403f40418f1a109c00c802f016a17f43e387c922b6458408b80c3023e07ac6b78d71072a022c0a8947b0206357201fc02f00e202d42fe83ad170e0afc5c28807022a02541cd83950f92206c087403d9136122c34f402f805e00fc04e8bbc805f359403e8427009600bc3b781e7007a010466080f08083010401ec07d084e071c025802f0ede334400c803d1216365c02f836b020101f6025802f0ede00fc5dc8b85173a1b0450983f30bce212446080f90269012e0438da9084e00bc0f3807d015a2cac02583cb29ea01bc58d888707c501f604e8d65008300bc3b7840907e60b24311878d00be3624019821c805f36ac020803f005e00fc03e80b3007e03341648d6480fb021c03e8cd50a1601ba03fc37b158101f604380bf1b5233540f383c31aca0a941bd841300fa210c6a2915b03d201fc287847110c2034c0f186d9088a111c044407f86f6068406e4041808236ac03f803f019a02fc4858d64817f00fc059cbbd084e0062050d4cf0fc2346a043c03f177901fe05080b2808300fc6d5802f805e2ef201fc0411b5636a401f80bf19a90106084804080870ae40de84430222244c1d083428083010c07c812700fe010c01f81cf026600ac28781bd001601040258df1099e017c0fe854500e612d40438cb71aae10e42ec87e910de209c6b7408787e60dec11b819d010d04ce01f81cf01b603ae07c8042812f1a8c1bb4043805614f40c0883b012e016a01fc0430266012c01f83f306f603aa01fc145008636a46c48d65049a0afc35b803e828b010c6d58da901b2362201fc03f1a0104ce03f8043024f0fcc0798d8881d703ac6c4407f802a3592021c0f9008601fc71680978d46025a05ec18100ae04cc14a830709be10d4014807701f5025e0c080570b2608bc04b8029024e13a426e82951c2a02f46e1407f807603e410e40438f0a36a46d581451aca005400c8c8d0d2a01fc0028043057211020a2c3d71dc6066c42282f71b3d050e0c0805a801f0f4c05b800f0c0e041a09fc18f00b5035e3f280c0818b34845c980d91a6502a62ec809903861d9406287e30fd21fb4416886f11ba150c269917d086e1c8c054400f83a2003a068c0d7001d02be068800e8007000c057413b893e003a09cc0030901027e001809e826f000c258408d8006023204ec09d001d00be017800e826b06cc007413380060c3a098c569001d0206040800e825f54f4007412d80060a9a095c313001d04a6131800e824714a400741218a22003a08fd3fb001d007600e800e823b000c46a411b80060bb208bcbed001d0456772800e82273afc007410f8506003a084c00305f9041e920800e81e7552c00740eba322003a073c943001d038e4d8800e81bb4d4c00740d99a0a003a06ad4a9001d03260018c6e818b0ce400740c3aa9e003a060ce95001d02fea72800e817b39a400740b980061aba05bc0bd001d02d6073800e814b03040074099817e003a04ac10f001d01fe03f800e80e7000c2e640718a42003a02dc0030359015e00181aa80ab000c0d44047800620c405a403f8446003a011c1c7004500f60078da7119a334201bc0030a1e011a016c00304d60f6404c9529043620ea014c46324260352007c0291576003c00d81f515a6175c56886bf005a2a64393877711b221bc01b8a512d5602c47588ac4806f003c00d81f515a600b454c8029002a25fc025402d800600a455d8ad1001e006c0fa8ad30d7e08ec52884c911b2230453a8695006e0842007c00f1551008e8c5806e8037000c190400f8052008c025800f003500ae0018210801f000c007802300521514015802d0b0a1d0c54e402d88ba19e404a80a4805702cc204878d0052008c01580950d460292015c00300561da42a281fd0052008c025837b081202cc237802d0b9a073471e803d244610fa01ec337051220dc01e402d800607f4204802300ae11bc01480b300561da42a2804b06f62b4455d85cb00aa54b4027877b02ce1acc1e6805b031220dc320803f03f60a740168a8680b7000c9548fe303a9015e0018409016600ac3b4854503fa00a40e383eb0b9a0154ac08167079a533c932956f00e620dc2d440558a8a1aac0719223085d00ae54e800f8052008c025840915760fbc015805f00aa015c007821d029201c402d86312a5a29442188a9880b7000c18d84090056017c02a80290046012c2a2821d00e201e40c7800f02921da40e485cd0c4a1304003805b07660a2439a928880b7000c18d84090056017c02a800f0052008c0258545043a063c3b481c90b9a1894415807108ba) (ReplayFast.packedGroup 5 0x231c17f804e808322c49248555017100fe06d82972a5a0812009c00f002a063c0e7805b002600fc09d802e807f17ac09886fd1e2a068480a4037801e1bdc0a085ea806b08a4008c01508de0044163402f8ef20cba012c099016e333200bc017118d004601a802f020a0094008401796e2064c07f88b0802300541f49581031e073c0cb80170326046401f801105c615540228036807f0fa4ac0830d29b5005e00b8392804b00540cb803f0ef2010402583930daa4b4401282ba8097065c490833b0721010646384a1051100fe09f8014806b129c031802f002a063c0cb805b007e00d4163809307220f9416780170ef2253201fc015031e016c0cb80631a9600bc08288c716e21dec3bc857d058e00de096829c805f041400a8769031e073c8eb8023005e129ca8680e1039a029c5b8857d00e500be00a8105039e036c14b802305265604ae591d7032e00bc45b8735040a0ecc0c986412a260ccc19687d4805f005408281cf01b60a5c14995810026061c05783690e6a073c0cb838d040a466a011c46f002900760de8052802b08743c682b90f1a00541bd8413108a1f9407191611b32176caec87230fca57d409281fd05ee159402a84a1094609940c59325114d00566b8801301b2357407a821c802708746b7837b01f2365cab580e2801f0054009800f1add0056025801c8027007410e8015001e03b4017800f0046365c25b83bf002617f40544023802a003c00980f501d9005600981cf03ce005401b81bd00461e5c0078d9701323e0a01bc02f016a00fc7db803708e100fe01b81e7005e003c00981cf077e365c3cb80991eed00de0c08054802b0074040802f032e02d40f38f1d027a3f0a007c01d043a00fc02082b9006e00fc0178015016a079c00782bf01fa0cfc37b8fe8808300fc017801d00960054038908f037a357201fc037003a012c00a81f5008203e46ae4037805e01c400e8197016a079c00d8037007e010610e801c807f06f41b58fb7045e20fc77040378036004c00a801d039e00a46cc8091018a00bc00e8013016a17f402c815103d61fc417b80338b3204da014c78d0035008e01780b51f85003e00a8013005e093466686b7001d0076017801d022e456c4218ee30025007600e803b1add007600a80190176060400e83c70b26019c051805703ce008c0148dbb00da0c1a00ec03b003a1e3400a80190176060400981cf00660444ae380432446033a019c0150032110c05d4023805e02d43518fb8803b006400a814301750056009802f0132041c06a87c9072a035a009c01d0026008c00c801517490076011802f02560de45bc401380462f24011802f016a)))) (q (q (ReplayFast.packedGroup 4 0x54002867b02120042002c011002a1d2438b8005032e4c5c0658a1e802b005400e821d03fa00ac24e805b130e08ba00ec21d000a065c26d930b003a009a00ac21d057612740154005832e0044140897d000a0b6c195801503fd0016008828104d60cac0cb8023013622941b58049266e4cd401682bf10aa001462e4023804a008a017c0df0053002c015402580220ffc0648281032e000c4be8d4b0be64cda011c01104d60cac00681971a6a4cd401c82bf02510076251802a802b0ecc1bf85370575004610e801500220a343c68149006100460148031032e000c0088ba5002a0dec01594c5032e0e4400a94c50ed207240fe854500e6075400b8185094201ec1d09616802b003c60d800f00222dac0fe8057001e00a43b481c703fa00c42a28073043a065c1f5801d0a160dec0508d1b24ca01bc2ad8e1d0282047408d90670bd60cec07b4013837a0ae4221964702161592008c031043a0054008801311da00f2009c011002a063c0098057093a0e8a009c0130022041400a8769031e065c1d781390bd6008c2ae80610aaa1cac03c94c5008d008e00781cf007e063c02d8057118e013c18182f3069a00bc04c80250bee013415889ab17a9004e0088105002a1da40c781cf032e008c01a83af006e00fc00982b705660ab403a80e70082) (ReplayFast.packedGroup 3 0x192005c00f0155002600180050032164c15c878d008601dc009400780060062002c03b000707f40028003002202340c94005843a001401980030022007c0724005802202740198011003607d40018197043e001410e804f00a2108c909801703a90016007800506fa0dd45e740058022006c0fa8003032e07240068281000a0054944802b01f2001c0058009066e03bc00e842306bd007607f80e8802b0044140811904d601a40cb8015005e064200ac0110502000c00f4005907600441ff819703fa027c02b800501f614f2002c01107fe20ec04f826b18e6025a001c02b043a000c25182890b320082001c1970006)) (q (ReplayFast.packedGroup 2 0xa005c427000d00260e48003801e001460d80030032003c2138009072a08040058b6b108a1f94060800c8013003c213800b16d621140798c2b001230e40088c07001e109c5b582f712890046007800b001230e442287e5084e2dac1e48c430df231143b4808f0d460f1c72580bc801b30ac0048c3906d6) (q (ReplayFast.packedGroup 1 0x400389f70005002e000800702ea000a002c001000e52ec0014001800a002c075800d00061d2402f8083000206dc28f873f01a22202006c007045a) (ReplayFast.packedGroup 0 0xe0014014800b00020024063800b00d6000a003c0052c46)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32079 : (runProg 6 (evenMask 217) (s32079,get4 s32079 0) p32079).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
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
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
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
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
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
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6237 := (m.poolC false [10, 17] [12] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6239 := (m.poolC false [10, 17] [60] 0 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6695 := (m.poolC false [54, 58] [60] 0 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h16 h44 h60 h63 h64 h72 h80 h84 h88 h103 h106 h108 h120 h124 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s32079 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3495,Z7246,(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4688,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1590 93),(R Z5239 u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2412 109),(R (R Z6112 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z159,Z3691,(R (R Z7457 u16 16) u80 80),Z159⟩,⟨(R Z1118 u24 24),(R Z4808 u72 72),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u44 Z1829 44),(R (R Z5386 u84 84) u120 120),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u113 Z2614 113),Z6416,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z352 u103 103),Z4050,Z7724,(R Z352 u103 103)⟩,⟨Z1346,Z4952,Z1346,Z1346⟩,⟨Z1984,(R (R (R Z5565 u63 63) u103 103) u127 127),Z1984,Z1984⟩,⟨Z2846,Z6768,Z2846,Z2846⟩⟩,⟨⟨Z554,(R (R Z4300 u84 84) u120 120),Z554,Z554⟩,⟨Z1440,Z5097,Z1440,Z1440⟩,⟨Z2233,(R (R Z5788 u63 63) u127 127),Z2233,Z2233⟩,⟨Z3206,(R (R Z6944 u16 16) u80 80),Z3206,Z3206⟩⟩⟩,⟨⟨⟨Z35,Z3533,Z7309,Z35⟩,⟨Z929,(R Z4733 u72 72),Z929,Z929⟩,⟨(R u88 Z1647 88),(R (R Z5276 u63 63) u127 127),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u113 Z2509 113),Z6237,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3767,(R (R Z7483 u16 16) u80 80),(R u1 Z195 1)⟩,⟨Z1160,(R Z4850 u72 72),Z1160,Z1160⟩,⟨Z1856,(R (R Z5430 u63 63) u127 127),Z1856,Z1856⟩,⟨(R (R Z2677 u84 84) u120 120),Z6518,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4119 u63 63) u127 127),Z7785,(R u65 Z447 65)⟩,⟨Z1369,(R (R Z4990 u63 63) u127 127),Z1369,Z1369⟩,⟨Z2040,(R (R Z5624 u63 63) u127 127),Z2040,Z2040⟩,⟨Z2942,Z6795,Z2942,Z2942⟩⟩,⟨⟨(R u44 Z574 44),(R (R Z4418 u63 63) u127 127),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u29 Z1483 29),Z5143,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u60 (R u44 Z2262 44) 60),(R (R Z5828 u103 103) u120 120),(R u60 (R u44 Z2262 44) 60),(R u60 (R u44 Z2262 44) 60)⟩,⟨Z3323,(R Z7026 u64 64),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3613,(R (R Z7403 u16 16) u80 80),(R u65 Z67 65)⟩,⟨(R Z985 u84 84),(R Z4753 u72 72),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R Z1737 u42 42),(R Z5308 u120 120),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u49 Z2527 49),(R (R Z6310 u16 16) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z263,Z3829,Z7522,Z263⟩,⟨(R (R u88 (R (R Z1250 u72 72) u84 84) 88) u120 120),(R (R (R Z4879 u72 72) u103 103) u120 120),(R (R u88 (R (R Z1250 u72 72) u84 84) 88) u120 120),(R (R u88 (R (R Z1250 u72 72) u84 84) 88) u120 120)⟩,⟨(R Z1920 u103 103),(R Z5469 u120 120),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2749,Z6606,Z2749,Z2749⟩⟩,⟨⟨(R u106 Z498 106),(R Z4159 u103 103),(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1402,(R Z5034 u103 103),Z1402,Z1402⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),(R Z5676 u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨Z3041,Z6834,Z3041,Z3041⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z4531,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u93 Z1499 93),(R (R Z5182 u63 63) u127 127),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2321 109),Z5966,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3375,(R (R Z7080 u16 16) u80 80),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3645,(R (R Z7436 u16 16) u80 80),(R u65 Z115 65)⟩,⟨(R u29 Z1044 29),(R Z4782 u72 72),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1812 u103 103),(R (R Z5355 u84 84) u103 103),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2575,(R (R (R Z6346 u16 16) u64 64) u80 80),Z2575,Z2575⟩⟩,⟨⟨Z302,(R Z3984 u72 72),(R Z7622 u64 64),Z302⟩,⟨Z1321,Z4916,Z1321,Z1321⟩,⟨Z1954,(R (R Z5502 u63 63) u127 127),Z1954,Z1954⟩,⟨(R Z2784 u120 120),Z6696,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z531,Z4218,Z531,Z531⟩,⟨Z1419,Z5064,Z1419,Z1419⟩,⟨(R (R u106 Z2184 106) u108 108),(R (R Z5728 u103 103) u120 120),(R (R u106 Z2184 106) u108 108),(R (R u106 Z2184 106) u108 108)⟩,⟨(R u60 (R u44 Z3072 44) 60),(R Z6873 u64 64),(R u60 (R u44 Z3072 44) 60),(R u60 (R u44 Z3072 44) 60)⟩⟩,⟨⟨(R Z720 u80 80),(R Z4608 u120 120),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1531 93),Z5209,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2358 109),Z6014,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3434,Z7159,Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3501,(R (R Z7293 u16 16) u80 80),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4705 u63 63) u127 127),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1606,Z5247,Z1606,Z1606⟩,⟨Z2469,Z6136,Z2469,Z2469⟩⟩,⟨⟨Z165,Z3735,(R (R Z7463 u16 16) u80 80),Z165⟩,⟨(R u88 Z1124 88),(R Z4814 u72 72),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨(R u44 Z1833 44),(R (R Z5392 u84 84) u103 103),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2626,Z6434,Z2626,Z2626⟩⟩,⟨⟨Z366,Z4071,Z7733,Z366⟩,⟨Z1351,Z4961,Z1351,Z1351⟩,⟨Z1999,(R (R (R Z5583 u63 63) u120 120) u127 127),Z1999,Z1999⟩,⟨(R (R Z2865 u24 24) u64 64),(R (R Z6779 u16 16) u80 80),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨Z558,(R (R (R Z4312 u63 63) u84 84) u127 127),Z558,Z558⟩,⟨(R Z1460 u84 84),Z5118,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R Z2238 u108 108),(R (R (R Z5795 u63 63) u103 103) u127 127),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3306,Z6987,Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3542,Z7344,(R u1 Z39 1)⟩,⟨(R Z933 u84 84),(R Z4737 u72 72),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5283,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2513 113),Z6242,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3794,(R (R (R Z7488 u16 16) u64 64) u80 80),(R u65 Z232 65)⟩,⟨(R u88 Z1175 88),(R (R (R Z4858 u63 63) u72 72) u127 127),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨(R Z1865 u108 108),Z5441,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u113 Z2708 113),(R Z6530 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z471,(R Z4126 u84 84),(R Z7807 u64 64),Z471⟩,⟨Z1383,Z5003,Z1383,Z1383⟩,⟨Z2045,Z5638,Z2045,Z2045⟩,⟨(R u60 Z2961 60),Z6804,(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨(R u44 Z581 44),Z4452,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u93 Z1487 93),Z5155,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2300 45),(R (R (R (R Z5834 u63 63) u103 103) u120 120) u127 127),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3331,Z7060,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3617,(R (R Z7408 u16 16) u80 80),(R u65 Z71 65)⟩,⟨Z992,(R Z4759 u72 72),Z992,Z992⟩,⟨(R u106 Z1752 106),(R Z5322 u84 84),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u49 Z2531 49),(R (R Z6318 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z282,Z3860,Z7552,Z282⟩,⟨Z1254,(R (R Z4894 u72 72) u120 120),Z1254,Z1254⟩,⟨Z1936,Z5475,Z1936,Z1936⟩,⟨Z2757,Z6656,Z2757,Z2757⟩⟩,⟨⟨(R u106 Z503 106),(R Z4174 u120 120),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1407,Z5045,Z1407,Z1407⟩,⟨(R u109 (R u106 Z2116 106) 109),(R Z5698 u120 120),(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨(R (R Z3048 u124 124) u127 127),Z6840,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4551 u63 63) u127 127),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1503 29),(R (R (R Z5189 u63 63) u120 120) u127 127),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2325 109),Z5978,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3393,Z7101,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3665,(R (R Z7441 u16 16) u80 80),(R u65 Z125 65)⟩,⟨(R u93 Z1076 93),(R (R Z4786 u72 72) u84 84),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1817 u103 103),(R Z5363 u84 84),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2586 49),Z6358,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z310,(R (R Z4019 u72 72) u103 103),(R Z7696 u64 64),Z310⟩,⟨Z1328,(R Z4929 u103 103),Z1328,Z1328⟩,⟨Z1963,(R Z5524 u103 103),Z1963,Z1963⟩,⟨Z2793,Z6725,Z2793,Z2793⟩⟩,⟨⟨Z537,(R Z4238 u120 120),Z537,Z537⟩,⟨(R u60 Z1423 60),Z5071,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R (R u106 Z2188 106) u108 108),(R (R Z5742 u63 63) u127 127),(R (R u106 Z2188 106) u108 108),(R (R u106 Z2188 106) u108 108)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z6902 u16 16) u80 80),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z745 u16 16),(R (R Z4620 u63 63) u127 127),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1535 93),(R Z5214 u103 103),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 (R u106 Z2362 106) 109),Z6022,(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩,⟨Z3455,(R Z7169 u64 64),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3508,(R (R Z7298 u16 16) u80 80),(R u65 Z25 65)⟩,⟨Z883,(R Z4715 u120 120),Z883,Z883⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5259,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R (R Z2484 u80 80) u108 108),Z6162,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩⟩,⟨⟨Z182,Z3756,(R (R Z7474 u16 16) u80 80),Z182⟩,⟨(R u88 Z1134 88),(R Z4827 u72 72),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1837,(R (R Z5404 u84 84) u120 120),Z1837,Z1837⟩,⟨(R u60 Z2642 60),(R Z6446 u64 64),(R u60 Z2642 60),(R u60 Z2642 60)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4087,Z7742,(R (R Z378 u16 16) u24 24)⟩,⟨Z1355,Z4974,Z1355,Z1355⟩,⟨Z2032,(R (R Z5597 u63 63) u127 127),Z2032,Z2032⟩,⟨(R u49 Z2902 49),(R (R Z6784 u16 16) u80 80),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z562,Z4334,Z562,Z562⟩,⟨(R (R Z1464 u84 84) u124 124),Z5125,(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R u60 (R u44 Z2248 44) 60),(R Z5807 u120 120),(R u60 (R u44 Z2248 44) 60),(R u60 (R u44 Z2248 44) 60)⟩,⟨(R (R Z3314 u120 120) u127 127),Z6995,(R (R Z3314 u120 120) u127 127),(R (R Z3314 u120 120) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3564,Z7353,(R u1 Z43 1)⟩,⟨Z957,(R Z4742 u72 72),Z957,Z957⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5288 u103 103) u120 120),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2517 113),Z6278,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z247,Z3816,Z7496,Z247⟩,⟨(R u88 Z1180 88),(R Z4866 u72 72),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R Z1869 u108 108),Z5449,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u113 Z2720 113),Z6548,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z486,Z4142,(R Z7841 u64 64),Z486⟩,⟨Z1391,(R (R Z5020 u63 63) u127 127),Z1391,Z1391⟩,⟨Z2049,(R (R Z5646 u63 63) u127 127),Z2049,Z2049⟩,⟨(R u106 Z2989 106),Z6810,(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨Z594,Z4496,Z594,Z594⟩,⟨(R u93 Z1491 93),Z5160,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2313 109),(R (R Z5856 u63 63) u127 127),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3339,(R (R Z7069 u16 16) u80 80),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3632,(R (R Z7414 u16 16) u80 80),(R u1 Z91 1)⟩,⟨Z999,(R (R (R Z4767 u63 63) u72 72) u127 127),Z999,Z999⟩,⟨Z1761,(R (R (R Z5339 u63 63) u84 84) u127 127),Z1761,Z1761⟩,⟨(R u113 Z2551 113),(R (R Z6332 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z292,Z3873,Z7582,Z292⟩,⟨(R u93 Z1286 93),(R (R (R (R Z4900 u63 63) u72 72) u120 120) u127 127),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1945,(R (R Z5484 u103 103) u120 120),Z1945,Z1945⟩,⟨Z2770,Z6666,Z2770,Z2770⟩⟩,⟨⟨Z512,Z4183,Z512,Z512⟩,⟨Z1411,(R (R Z5050 u63 63) u127 127),Z1411,Z1411⟩,⟨(R u106 Z2170 106),(R (R Z5707 u63 63) u127 127),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u60 (R u44 Z3055 44) 60),Z6848,(R u60 (R u44 Z3055 44) 60),(R u60 (R u44 Z3055 44) 60)⟩⟩,⟨⟨(R Z692 u16 16),(R (R Z4587 u63 63) u127 127),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1507 29),(R Z5196 u84 84),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2331 45),Z5992,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3399,Z7125,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3677,(R (R Z7445 u16 16) u80 80),(R u65 Z129 65)⟩,⟨(R u93 Z1088 93),(R (R (R Z4791 u72 72) u84 84) u103 103),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1821,(R (R (R Z5372 u63 63) u84 84) u127 127),Z1821,Z1821⟩,⟨(R u49 Z2590 49),Z6386,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z323,(R (R Z4035 u72 72) u120 120),Z7707,Z323⟩,⟨Z1335,(R (R Z4936 u63 63) u127 127),Z1335,Z1335⟩,⟨Z1969,Z5537,Z1969,Z1969⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),Z6735,(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z543,(R (R Z4251 u63 63) u127 127),Z543,Z543⟩,⟨Z1427,(R Z5078 u84 84),Z1427,Z1427⟩,⟨(R u44 Z2197 44),(R (R Z5752 u63 63) u127 127),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R Z3180 u64 64),(R (R Z6935 u16 16) u80 80),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z750,(R (R Z4634 u103 103) u120 120),Z750,Z750⟩,⟨(R u29 Z1555 29),Z5220,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2382,(R (R Z6042 u16 16) u80 80),Z2382,Z2382⟩,⟨Z3462,(R (R Z7188 u16 16) u80 80),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3525,(R (R Z7303 u16 16) u80 80),(R u65 Z29 65)⟩,⟨Z907,(R (R (R Z4720 u63 63) u120 120) u127 127),Z907,Z907⟩,⟨Z1639,Z5266,Z1639,Z1639⟩,⟨(R u49 Z2505 49),Z6210,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R Z191 u84 84),Z3762,(R (R (R Z7478 u16 16) u64 64) u80 80),(R Z191 u84 84)⟩,⟨Z1140,(R (R (R Z4837 u63 63) u72 72) u127 127),Z1140,Z1140⟩,⟨Z1848,(R (R (R Z5411 u63 63) u84 84) u127 127),Z1848,Z1848⟩,⟨(R u60 Z2648 60),Z6504,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R u65 Z434 65),Z4099,(R Z7758 u64 64),(R u65 Z434 65)⟩,⟨Z1359,Z4980,Z1359,Z1359⟩,⟨Z2036,(R Z5613 u120 120),Z2036,Z2036⟩,⟨(R u113 Z2928 113),(R (R Z6789 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z567,(R (R Z4368 u63 63) u127 127),Z567,Z567⟩,⟨(R u29 Z1473 29),Z5136,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u60 (R u44 Z2252 44) 60),(R (R Z5816 u63 63) u127 127),(R u60 (R u44 Z2252 44) 60),(R u60 (R u44 Z2252 44) 60)⟩,⟨Z3318,Z7022,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3575,(R (R Z7398 u16 16) u80 80),(R u65 Z63 65)⟩,⟨Z979,(R (R Z4747 u72 72) u120 120),Z979,Z979⟩,⟨(R Z1733 u42 42),(R (R Z5302 u63 63) u127 127),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨Z2522,(R (R Z6298 u16 16) u80 80),Z2522,Z2522⟩⟩,⟨⟨Z256,Z3823,Z7516,Z256⟩,⟨(R u88 Z1184 88),(R Z4874 u72 72),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1894,Z5458,Z1894,Z1894⟩,⟨Z2736,Z6586,Z2736,Z2736⟩⟩,⟨⟨(R u106 Z492 106),Z4154,(R Z7851 u64 64),(R u106 Z492 106)⟩,⟨Z1395,(R (R Z5028 u63 63) u127 127),Z1395,Z1395⟩,⟨Z2055,Z5658,Z2055,Z2055⟩,⟨(R Z2994 u124 124),(R Z6817 u64 64),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R (R Z4512 u63 63) u127 127),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u93 Z1495 93),(R (R Z5168 u103 103) u120 120),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2317 109),(R (R (R Z5865 u63 63) u120 120) u127 127),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3357,(R (R Z7076 u16 16) u80 80),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3639,(R (R Z7421 u16 16) u80 80),(R u1 Z101 1)⟩,⟨Z1009,(R Z4774 u72 72),Z1009,Z1009⟩,⟨Z1789,(R Z5347 u84 84),Z1789,Z1789⟩,⟨(R u113 Z2555 113),(R (R Z6341 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z296 u72 72),Z3877,Z7599,(R Z296 u72 72)⟩,⟨Z1304,Z4907,Z1304,Z1304⟩,⟨Z1949,(R Z5495 u120 120),Z1949,Z1949⟩,⟨Z2780,(R Z6688 u64 64),Z2780,Z2780⟩⟩,⟨⟨Z519,(R (R Z4188 u63 63) u127 127),Z519,Z519⟩,⟨Z1415,(R Z5057 u84 84),Z1415,Z1415⟩,⟨(R u106 Z2180 106),Z5719,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u60 (R u44 Z3062 44) 60),Z6857,(R u60 (R u44 Z3062 44) 60),(R u60 (R u44 Z3062 44) 60)⟩⟩,⟨⟨Z714,Z4600,Z714,Z714⟩,⟨(R u93 Z1527 93),(R Z5202 u84 84),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2338 45),Z6000,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3424,Z7137,Z3424,Z3424⟩⟩⟩,⟨⟨⟨Z146,Z3684,(R (R (R Z7452 u16 16) u64 64) u80 80),Z146⟩,⟨Z1113,(R Z4802 u72 72),Z1113,Z1113⟩,⟨Z1825,(R (R (R Z5381 u63 63) u84 84) u127 127),Z1825,Z1825⟩,⟨(R u113 Z2604 113),(R Z6398 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R (R Z4045 u63 63) u72 72) u127 127),Z7720,(R (R Z348 u72 72) u103 103)⟩,⟨Z1342,(R Z4943 u84 84),Z1342,Z1342⟩,⟨Z1974,(R (R Z5558 u63 63) u127 127),Z1974,Z1974⟩,⟨(R (R (R Z2838 u103 103) u120 120) u127 127),(R Z6763 u64 64),(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z2838 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z547,(R Z4262 u84 84),Z547,Z547⟩,⟨(R u60 Z1431 60),(R (R (R Z5087 u63 63) u84 84) u127 127),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨Z2229,Z5774,Z2229,Z2229⟩,⟨Z3195,(R (R Z6940 u16 16) u80 80),Z3195,Z3195⟩⟩,⟨⟨(R Z772 u80 80),(R (R (R Z4646 u63 63) u103 103) u127 127),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1567 29),Z5230,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2393 45),Z6084,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3467,(R (R Z7197 u16 16) u80 80),Z3467,Z3467⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3496,(R Z7247 u64 64),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4691 u63 63) u127 127),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1591 93),(R Z5243 u120 120),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2421 109),Z6114,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z160,Z3726,(R (R Z7459 u16 16) u80 80),Z160⟩,⟨(R Z1119 u24 24),(R (R Z4809 u72 72) u120 120),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1830,(R Z5388 u84 84),Z1830,Z1830⟩,⟨(R u113 Z2615 113),Z6426,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z354,Z4055,(R Z7726 u64 64),Z354⟩,⟨Z1347,Z4957,Z1347,Z1347⟩,⟨Z1987,(R (R Z5576 u63 63) u127 127),Z1987,Z1987⟩,⟨Z2852,Z6769,Z2852,Z2852⟩⟩,⟨⟨Z555,(R Z4306 u84 84),Z555,Z555⟩,⟨Z1442,Z5100,Z1442,Z1442⟩,⟨Z2235,(R Z5791 u103 103),Z2235,Z2235⟩,⟨Z3207,(R (R (R Z6945 u16 16) u64 64) u80 80),Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3534,Z7314,(R u1 Z36 1)⟩,⟨(R Z930 u84 84),(R Z4734 u72 72),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u88 Z1650 88),(R Z5277 u103 103),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2510 113),Z6238,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3769,(R (R Z7484 u16 16) u80 80),(R u65 Z221 65)⟩,⟨Z1166,(R (R Z4851 u72 72) u103 103),Z1166,Z1166⟩,⟨Z1857,(R Z5435 u103 103),Z1857,Z1857⟩,⟨(R (R (R Z2679 u84 84) u120 120) u124 124),Z6520,(R (R (R Z2679 u84 84) u120 120) u124 124),(R (R (R Z2679 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z455,(R (R Z4120 u63 63) u127 127),(R Z7786 u64 64),Z455⟩,⟨Z1370,Z4991,Z1370,Z1370⟩,⟨Z2042,(R Z5626 u103 103),Z2042,Z2042⟩,⟨Z2946,Z6797,Z2946,Z2946⟩⟩,⟨⟨(R u44 Z575 44),(R (R Z4419 u63 63) u127 127),(R u44 Z575 44),(R u44 Z575 44)⟩,⟨(R u93 Z1484 93),Z5146,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u44 (R Z2264 u42 42) 44),(R Z5830 u103 103),(R u44 (R Z2264 u42 42) 44),(R u44 (R Z2264 u42 42) 44)⟩,⟨Z3325,(R (R Z7053 u16 16) u80 80),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3614,(R (R Z7405 u16 16) u80 80),(R u65 Z68 65)⟩,⟨(R Z986 u84 84),(R Z4755 u72 72),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u106 Z1749 106),(R (R (R Z5309 u63 63) u120 120) u127 127),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u49 Z2528 49),(R (R Z6312 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z267,Z3830,Z7525,Z267⟩,⟨(R (R u88 (R Z1251 u72 72) 88) u120 120),(R (R Z4881 u72 72) u103 103),(R (R u88 (R Z1251 u72 72) 88) u120 120),(R (R u88 (R Z1251 u72 72) 88) u120 120)⟩,⟨Z1924,Z5471,Z1924,Z1924⟩,⟨Z2750,Z6608,Z2750,Z2750⟩⟩,⟨⟨Z499,(R Z4160 u103 103),Z499,Z499⟩,⟨Z1403,(R (R (R Z5035 u63 63) u103 103) u127 127),Z1403,Z1403⟩,⟨Z2083,(R (R Z5679 u63 63) u127 127),Z2083,Z2083⟩,⟨Z3045,Z6837,Z3045,Z3045⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4538 u120 120),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1500,(R Z5183 u120 120),Z1500,Z1500⟩,⟨(R u109 Z2322 109),(R (R Z5970 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3378,(R (R (R Z7081 u16 16) u64 64) u80 80),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3647,(R (R Z7438 u16 16) u80 80),(R u65 Z116 65)⟩,⟨(R u29 Z1051 29),(R (R (R Z4783 u63 63) u72 72) u127 127),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R Z1813 u103 103),(R Z5358 u84 84),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2576 49),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z305,(R Z3996 u72 72),Z7689,Z305⟩,⟨Z1322,Z4919,Z1322,Z1322⟩,⟨Z1956,(R (R (R Z5505 u63 63) u120 120) u127 127),Z1956,Z1956⟩,⟨(R Z2786 u120 120),(R Z6700 u64 64),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z533,Z4220,Z533,Z533⟩,⟨(R u60 Z1420 60),(R Z5065 u103 103),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R (R u106 Z2185 106) u108 108),(R Z5730 u103 103),(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,⟨(R (R u60 Z3074 60) u64 64),(R Z6883 u64 64),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R Z721 u80 80),Z4615,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1532 93),Z5211,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2359 109),Z6016,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3451,Z7160,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3503,(R (R Z7294 u16 16) u80 80),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4706 u63 63) u127 127),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1627 u16 16) u24 24),Z5253,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨Z2475,Z6146,Z2475,Z2475⟩⟩,⟨⟨Z166,Z3738,(R (R Z7464 u16 16) u80 80),Z166⟩,⟨(R u88 Z1125 88),(R Z4816 u72 72),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1834,(R (R (R Z5393 u84 84) u103 103) u120 120),Z1834,Z1834⟩,⟨Z2628,Z6438,Z2628,Z2628⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4074,Z7735,(R (R Z374 u16 16) u24 24)⟩,⟨Z1352,(R Z4962 u120 120),Z1352,Z1352⟩,⟨Z2000,Z5587,Z2000,Z2000⟩,⟨(R (R Z2866 u24 24) u64 64),(R (R Z6780 u16 16) u80 80),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨Z559,Z4318,Z559,Z559⟩,⟨(R (R Z1461 u84 84) u124 124),(R Z5119 u103 103),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R Z2239 u108 108),Z5802,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R (R (R Z3311 u120 120) u124 124) u127 127),Z6989,(R (R (R Z3311 u120 120) u124 124) u127 127),(R (R (R Z3311 u120 120) u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3543,Z7347,(R u1 Z40 1)⟩,⟨Z934,(R Z4739 u72 72),Z934,Z934⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5284 u63 63) u127 127),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2514 113),Z6258,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3800,Z7490,(R u65 Z233 65)⟩,⟨(R u88 Z1177 88),(R Z4859 u72 72),(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨(R Z1866 u108 108),(R (R Z5442 u63 63) u127 127),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u113 Z2713 113),(R Z6532 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z476,Z4130,Z7833,Z476⟩,⟨Z1388,(R Z5004 u103 103),Z1388,Z1388⟩,⟨Z2046,(R Z5639 u120 120),Z2046,Z2046⟩,⟨(R u106 Z2978 106),(R Z6805 u64 64),(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨(R u44 Z585 44),(R (R Z4466 u63 63) u127 127),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u93 Z1488 93),(R (R Z5156 u63 63) u127 127),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2303 45),(R (R (R Z5837 u63 63) u103 103) u127 127),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3333,Z7062,Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z88,Z3618,(R (R Z7409 u16 16) u80 80),Z88⟩,⟨Z993,(R (R Z4760 u72 72) u103 103),Z993,Z993⟩,⟨(R u106 Z1753 106),(R (R Z5323 u84 84) u120 120),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u49 Z2532 49),(R (R Z6326 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z283,Z3861,Z7555,Z283⟩,⟨(R u29 Z1255 29),(R Z4896 u72 72),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1937,Z5476,Z1937,Z1937⟩,⟨Z2759,Z6658,Z2759,Z2759⟩⟩,⟨⟨(R u106 Z504 106),(R Z4175 u120 120),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1408,(R (R Z5046 u63 63) u127 127),Z1408,Z1408⟩,⟨(R u109 Z2121 109),Z5700,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z3049 u124 124),Z6842,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4552 u63 63) u127 127),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1504 29),(R (R Z5192 u63 63) u127 127),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2326 109),Z5980,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3394,(R Z7106 u64 64),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3671,(R (R Z7442 u16 16) u80 80),(R u65 Z126 65)⟩,⟨(R u93 Z1077 93),(R (R Z4787 u72 72) u84 84),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1818,(R Z5364 u84 84),Z1818,Z1818⟩,⟨(R u49 Z2587 49),Z6368,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z315,(R (R Z4020 u72 72) u103 103),Z7699,Z315⟩,⟨Z1329,Z4931,Z1329,Z1329⟩,⟨Z1966,Z5526,Z1966,Z1966⟩,⟨Z2797,Z6732,Z2797,Z2797⟩⟩,⟨⟨Z539,(R Z4240 u120 120),Z539,Z539⟩,⟨Z1424,(R (R Z5072 u63 63) u127 127),Z1424,Z1424⟩,⟨Z2189,Z5745,Z2189,Z2189⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z6917 u16 16) u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z746 u16 16),(R Z4626 u103 103),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1536 93),Z5216,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2363 109),Z6024,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3456,(R (R Z7173 u16 16) u80 80),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3510,(R (R Z7299 u16 16) u80 80),(R u65 Z26 65)⟩,⟨Z894,(R Z4716 u120 120),Z894,Z894⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R Z5260 u103 103),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R Z2485 u80 80),(R (R Z6176 u16 16) u80 80),(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R (R Z188 u72 72) u84 84),Z3758,(R (R Z7475 u16 16) u80 80),(R (R Z188 u72 72) u84 84)⟩,⟨(R u88 Z1135 88),(R Z4828 u72 72),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨(R u44 Z1838 44),(R (R (R Z5407 u63 63) u84 84) u127 127),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u60 Z2645 60),(R Z6448 u64 64),(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4088,Z7754,(R (R Z379 u16 16) u24 24)⟩,⟨Z1356,Z4977,Z1356,Z1356⟩,⟨Z2033,Z5602,Z2033,Z2033⟩,⟨(R u49 Z2908 49),(R (R Z6785 u16 16) u80 80),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z563,(R Z4338 u103 103),Z563,Z563⟩,⟨(R (R Z1465 u84 84) u124 124),(R (R Z5126 u63 63) u127 127),(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u44 Z2249 44),Z5809,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R (R (R Z3315 u120 120) u124 124) u127 127),Z6998,(R (R (R Z3315 u120 120) u124 124) u127 127),(R (R (R Z3315 u120 120) u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3566,Z7360,(R u1 Z44 1)⟩,⟨Z959,(R (R Z4743 u72 72) u103 103),Z959,Z959⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5290 u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2518 113),Z6286,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z249,Z3818,Z7499,Z249⟩,⟨(R u88 Z1181 88),(R (R (R Z4867 u63 63) u72 72) u127 127),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R Z1870 u108 108),Z5452,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u113 Z2726 113),Z6564,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z488,Z4146,(R Z7842 u64 64),Z488⟩,⟨Z1392,(R Z5021 u103 103),Z1392,Z1392⟩,⟨Z2050,(R (R (R Z5649 u63 63) u120 120) u127 127),Z2050,Z2050⟩,⟨Z2990,Z6812,Z2990,Z2990⟩⟩,⟨⟨Z599,(R Z4500 u120 120),Z599,Z599⟩,⟨(R u93 Z1492 93),Z5163,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2314 109),(R (R (R Z5859 u63 63) u120 120) u127 127),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3341,(R (R Z7071 u16 16) u80 80),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3633,(R (R Z7415 u16 16) u80 80),(R u1 Z92 1)⟩,⟨Z1003,(R (R Z4768 u72 72) u84 84),Z1003,Z1003⟩,⟨Z1765,(R Z5341 u84 84),Z1765,Z1765⟩,⟨(R u113 Z2552 113),(R (R Z6334 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z293,Z3874,Z7583,Z293⟩,⟨(R u93 Z1287 93),(R (R (R Z4903 u63 63) u72 72) u127 127),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1946,(R Z5486 u103 103),Z1946,Z1946⟩,⟨Z2777,Z6668,Z2777,Z2777⟩⟩,⟨⟨Z513,Z4184,Z513,Z513⟩,⟨Z1412,(R Z5052 u120 120),Z1412,Z1412⟩,⟨(R u106 Z2171 106),(R Z5709 u103 103),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u60 Z3056 60),Z6850,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R Z693 u16 16),(R (R Z4588 u63 63) u127 127),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1508 29),(R Z5197 u84 84),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2332 45),Z5994,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3413,Z7126,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3679,(R (R Z7447 u16 16) u80 80),(R u65 Z130 65)⟩,⟨Z1091,(R (R Z4794 u72 72) u84 84),Z1091,Z1091⟩,⟨Z1822,(R Z5377 u84 84),Z1822,Z1822⟩,⟨(R u49 Z2591 49),Z6390,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z340,(R (R Z4036 u72 72) u120 120),Z7709,Z340⟩,⟨Z1336,(R Z4939 u84 84),Z1336,Z1336⟩,⟨Z1971,(R (R Z5541 u63 63) u127 127),Z1971,Z1971⟩,⟨(R (R Z2835 u120 120) u127 127),Z6742,(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨Z544,(R (R Z4252 u63 63) u127 127),Z544,Z544⟩,⟨(R u60 Z1428 60),(R Z5079 u84 84),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u44 Z2198 44),(R Z5762 u103 103),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R Z3181 u64 64),(R (R Z6936 u16 16) u80 80),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z767,(R (R Z4635 u103 103) u120 120),Z767,Z767⟩,⟨(R u29 Z1556 29),(R (R Z5221 u63 63) u127 127),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2383 45),(R (R Z6044 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3463,(R (R Z7191 u16 16) u80 80),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3528,(R (R Z7305 u16 16) u80 80),(R u65 Z30 65)⟩,⟨Z908,(R (R Z4730 u63 63) u127 127),Z908,Z908⟩,⟨(R u88 Z1641 88),(R (R Z5267 u63 63) u127 127),(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨(R u113 Z2506 113),Z6212,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R (R Z192 u72 72) u84 84),Z3763,(R (R Z7479 u16 16) u80 80),(R (R Z192 u72 72) u84 84)⟩,⟨Z1141,(R Z4840 u72 72),Z1141,Z1141⟩,⟨Z1850,(R (R Z5413 u84 84) u120 120),Z1850,Z1850⟩,⟨Z2651,Z6510,Z2651,Z2651⟩⟩,⟨⟨(R u65 Z440 65),Z4104,Z7770,(R u65 Z440 65)⟩,⟨Z1360,(R Z4983 u103 103),Z1360,Z1360⟩,⟨Z2037,(R (R Z5616 u63 63) u127 127),Z2037,Z2037⟩,⟨(R u113 Z2933 113),(R (R Z6791 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z568,Z4374,Z568,Z568⟩,⟨(R u29 Z1474 29),(R (R Z5137 u63 63) u127 127),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u60 (R u44 Z2259 44) 60),(R Z5823 u103 103),(R u60 (R u44 Z2259 44) 60),(R u60 (R u44 Z2259 44) 60)⟩,⟨Z3319,Z7023,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3585,(R (R Z7400 u16 16) u80 80),(R u65 Z64 65)⟩,⟨Z980,(R (R (R Z4750 u63 63) u72 72) u127 127),Z980,Z980⟩,⟨(R Z1734 u42 42),(R Z5303 u120 120),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u49 Z2523 49),(R (R Z6300 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z258,Z3825,Z7517,Z258⟩,⟨Z1186,(R (R (R Z4875 u63 63) u72 72) u127 127),Z1186,Z1186⟩,⟨(R u109 Z1905 109),Z5459,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2737,Z6594,Z2737,Z2737⟩⟩,⟨⟨(R u106 Z495 106),Z4155,(R Z7852 u64 64),(R u106 Z495 106)⟩,⟨Z1396,(R Z5030 u103 103),Z1396,Z1396⟩,⟨Z2067,(R (R Z5662 u63 63) u127 127),Z2067,Z2067⟩,⟨Z2999,Z6829,Z2999,Z2999⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4518,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u93 Z1496 93),(R Z5170 u103 103),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2318 109),(R (R Z5868 u63 63) u127 127),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3359,(R (R Z7077 u16 16) u80 80),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3641,(R (R (R Z7422 u16 16) u64 64) u80 80),(R u1 Z102 1)⟩,⟨(R Z1010 u24 24),(R Z4775 u72 72),(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z1791,(R Z5350 u84 84),Z1791,Z1791⟩,⟨(R u113 Z2556 113),(R (R Z6342 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z297 u72 72),Z3878,Z7606,(R Z297 u72 72)⟩,⟨Z1307,Z4910,Z1307,Z1307⟩,⟨Z1950,(R (R Z5498 u63 63) u127 127),Z1950,Z1950⟩,⟨(R Z2781 u120 120),Z6690,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z522,Z4194,Z522,Z522⟩,⟨Z1416,Z5058,Z1416,Z1416⟩,⟨(R u106 Z2181 106),Z5723,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u60 (R u44 Z3066 44) 60),(R Z6862 u64 64),(R u60 (R u44 Z3066 44) 60),(R u60 (R u44 Z3066 44) 60)⟩⟩,⟨⟨Z715,Z4602,Z715,Z715⟩,⟨(R u93 Z1528 93),(R Z5203 u84 84),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2339 45),Z6006,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3427,Z7143,Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z147,Z3686,(R (R Z7453 u16 16) u80 80),Z147⟩,⟨Z1114,(R Z4803 u72 72),Z1114,Z1114⟩,⟨(R u44 Z1826 44),(R (R Z5382 u84 84) u103 103),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u113 Z2605 113),(R Z6400 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R (R Z4046 u63 63) u72 72) u127 127),Z7721,(R (R Z349 u72 72) u103 103)⟩,⟨Z1343,(R Z4946 u84 84),Z1343,Z1343⟩,⟨Z1975,(R Z5560 u103 103),Z1975,Z1975⟩,⟨(R (R Z2839 u103 103) u127 127),(R (R Z6764 u16 16) u80 80),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z548,(R Z4274 u84 84),Z548,Z548⟩,⟨(R u60 Z1432 60),Z5090,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2230,(R (R Z5778 u63 63) u127 127),Z2230,Z2230⟩,⟨Z3197,(R (R Z6941 u16 16) u80 80),Z3197,Z3197⟩⟩,⟨⟨(R Z773 u80 80),(R (R (R Z4647 u63 63) u103 103) u127 127),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1580 93),(R Z5231 u120 120),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2395 45),(R Z6100 u64 64),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3488,(R (R Z7198 u16 16) u80 80),Z3488,Z3488⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3498,Z7281,(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z4692 u63 63) u127 127),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1593 93),Z5245,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2435,Z6126,Z2435,Z2435⟩⟩,⟨⟨Z163,Z3729,(R (R (R Z7460 u16 16) u64 64) u80 80),Z163⟩,⟨(R Z1121 u24 24),(R Z4811 u72 72),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1831,(R (R (R Z5389 u63 63) u84 84) u127 127),Z1831,Z1831⟩,⟨(R u113 Z2616 113),Z6428,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z357,Z4062,Z7728,Z357⟩,⟨Z1348,(R Z4958 u103 103),Z1348,Z1348⟩,⟨Z1996,(R Z5577 u120 120),Z1996,Z1996⟩,⟨(R (R Z2862 u24 24) u64 64),Z6773,(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨Z556,(R (R (R Z4310 u63 63) u84 84) u127 127),Z556,Z556⟩,⟨Z1445,(R (R Z5101 u63 63) u127 127),Z1445,Z1445⟩,⟨(R Z2236 u108 108),(R (R Z5792 u103 103) u120 120),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3208,Z6953,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3536,Z7321,(R u1 Z37 1)⟩,⟨(R Z931 u84 84),(R (R Z4735 u72 72) u84 84),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R Z1655 u80 80),Z5280,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2511 113),Z6239,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3774,(R (R (R Z7485 u16 16) u64 64) u80 80),(R u65 Z226 65)⟩,⟨Z1167,(R (R Z4855 u72 72) u120 120),Z1167,Z1167⟩,⟨Z1860,Z5437,Z1860,Z1860⟩,⟨(R (R (R Z2680 u84 84) u120 120) u124 124),Z6524,(R (R (R Z2680 u84 84) u120 120) u124 124),(R (R (R Z2680 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z459,Z4122,Z7805,Z459⟩,⟨Z1380,Z4997,Z1380,Z1380⟩,⟨Z2043,(R (R Z5628 u103 103) u120 120),Z2043,Z2043⟩,⟨(R u60 Z2950 60),Z6800,(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨Z579,(R (R Z4420 u63 63) u127 127),Z579,Z579⟩,⟨(R u93 Z1485 93),(R (R Z5147 u63 63) u127 127),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2297 45),(R (R (R Z5831 u63 63) u103 103) u127 127),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3327,Z7057,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3615,(R (R Z7406 u16 16) u80 80),(R u65 Z69 65)⟩,⟨Z988,(R Z4757 u72 72),Z988,Z988⟩,⟨Z1750,(R (R Z5312 u63 63) u127 127),Z1750,Z1750⟩,⟨(R u49 Z2529 49),(R (R Z6314 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z270,Z3832,Z7529,Z270⟩,⟨(R (R u88 (R (R Z1252 u72 72) u84 84) 88) u120 120),(R (R (R (R Z4882 u63 63) u72 72) u103 103) u127 127),(R (R u88 (R (R Z1252 u72 72) u84 84) 88) u120 120),(R (R u88 (R (R Z1252 u72 72) u84 84) 88) u120 120)⟩,⟨Z1925,(R (R Z5472 u63 63) u127 127),Z1925,Z1925⟩,⟨Z2754,Z6620,Z2754,Z2754⟩⟩,⟨⟨(R u106 Z500 106),Z4167,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1404,Z5042,Z1404,Z1404⟩,⟨(R u109 (R u106 Z2110 106) 109),(R (R (R Z5686 u63 63) u103 103) u127 127),(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨(R (R Z3046 u124 124) u127 127),(R Z6838 u64 64),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4539 u120 120),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1501 29),Z5185,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2323 109),(R (R Z5972 u16 16) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3385,Z7082,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3649,(R (R Z7439 u16 16) u80 80),(R u65 Z117 65)⟩,⟨Z1065,(R (R Z4784 u72 72) u84 84),Z1065,Z1065⟩,⟨(R Z1814 u103 103),(R (R Z5359 u84 84) u120 120),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2578 49),Z6350,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z308,(R Z4014 u72 72),Z7691,Z308⟩,⟨Z1323,(R (R Z4920 u63 63) u127 127),Z1323,Z1323⟩,⟨Z1957,(R (R Z5508 u63 63) u127 127),Z1957,Z1957⟩,⟨Z2787,(R Z6712 u64 64),Z2787,Z2787⟩⟩,⟨⟨Z534,(R Z4222 u103 103),Z534,Z534⟩,⟨Z1421,Z5068,Z1421,Z1421⟩,⟨(R (R u106 Z2186 106) u108 108),(R (R (R Z5731 u63 63) u103 103) u127 127),(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z6886 u16 16) u80 80),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z722,(R (R Z4618 u63 63) u127 127),Z722,Z722⟩,⟨(R u93 Z1533 93),Z5212,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 (R u106 Z2360 106) 109),Z6018,(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,⟨Z3452,Z7161,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3505,(R (R Z7296 u16 16) u80 80),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4707 u63 63) u127 127),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1628 u24 24) u64 64),(R (R Z5257 u63 63) u127 127),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R Z2482 u108 108),Z6154,(R Z2482 u108 108),(R Z2482 u108 108)⟩⟩,⟨⟨Z167,Z3739,(R (R Z7466 u16 16) u80 80),Z167⟩,⟨(R u88 Z1132 88),(R Z4824 u72 72),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R u44 Z1835 44),(R (R (R (R Z5396 u63 63) u84 84) u103 103) u127 127),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u60 Z2633 60),Z6442,(R u60 Z2633 60),(R u60 Z2633 60)⟩⟩,⟨⟨(R Z376 u24 24),Z4083,Z7736,(R Z376 u24 24)⟩,⟨Z1353,(R (R Z4965 u63 63) u127 127),Z1353,Z1353⟩,⟨Z2001,Z5589,Z2001,Z2001⟩,⟨Z2893,(R (R Z6782 u16 16) u80 80),Z2893,Z2893⟩⟩,⟨⟨Z560,Z4322,Z560,Z560⟩,⟨(R Z1462 u124 124),Z5121,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R Z2240 u108 108),(R Z5803 u120 120),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R (R (R Z3312 u120 120) u124 124) u127 127),Z6990,(R (R (R Z3312 u120 120) u124 124) u127 127),(R (R (R Z3312 u120 120) u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3559,Z7351,(R u1 Z41 1)⟩,⟨Z936,(R Z4740 u72 72),Z936,Z936⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5286 u103 103),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2515 113),Z6260,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3811,Z7492,(R u65 Z239 65)⟩,⟨(R u88 Z1178 88),(R (R Z4860 u72 72) u103 103),(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z1867,Z5443,Z1867,Z1867⟩,⟨(R u113 Z2714 113),Z6536,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z480,Z4132,Z7838,Z480⟩,⟨Z1389,Z5007,Z1389,Z1389⟩,⟨Z2047,(R (R Z5642 u63 63) u127 127),Z2047,Z2047⟩,⟨Z2979,Z6807,Z2979,Z2979⟩⟩,⟨⟨(R Z586 u16 16),(R (R Z4467 u63 63) u127 127),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u93 Z1489 93),(R Z5157 u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2304 45),(R Z5853 u120 120),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3335,Z7066,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3619,(R (R (R Z7410 u16 16) u64 64) u80 80),(R u1 Z89 1)⟩,⟨Z997,(R Z4763 u72 72),Z997,Z997⟩,⟨(R u106 Z1755 106),(R Z5325 u84 84),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u113 Z2549 113),(R (R Z6328 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z290,Z3866,(R Z7556 u64 64),Z290⟩,⟨Z1278,(R (R (R Z4897 u63 63) u72 72) u127 127),Z1278,Z1278⟩,⟨Z1940,(R (R Z5480 u63 63) u127 127),Z1940,Z1940⟩,⟨Z2768,Z6660,Z2768,Z2768⟩⟩,⟨⟨(R u106 Z505 106),(R Z4176 u120 120),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1409,(R Z5047 u120 120),Z1409,Z1409⟩,⟨(R u109 Z2122 109),(R (R Z5701 u63 63) u127 127),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R Z3050 u124 124) u127 127),Z6846,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4559 u103 103),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1505 29),(R Z5194 u84 84),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2328 109),Z5986,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3395,Z7122,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3672,(R (R (R Z7443 u16 16) u64 64) u80 80),(R u65 Z127 65)⟩,⟨(R u93 Z1082 93),(R (R Z4789 u72 72) u84 84),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1819,(R Z5367 u84 84),Z1819,Z1819⟩,⟨(R u49 Z2588 49),Z6378,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z320,(R Z4027 u72 72),Z7703,Z320⟩,⟨Z1330,Z4932,Z1330,Z1330⟩,⟨Z1967,Z5527,Z1967,Z1967⟩,⟨Z2810,(R (R Z6733 u16 16) u80 80),Z2810,Z2810⟩⟩,⟨⟨Z541,Z4248,Z541,Z541⟩,⟨Z1425,(R Z5073 u84 84),Z1425,Z1425⟩,⟨(R u44 Z2191 44),(R (R Z5746 u63 63) u127 127),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z6932 u16 16) u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z747 u16 16),(R Z4627 u103 103),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1553,Z5217,Z1553,Z1553⟩,⟨(R u109 Z2364 109),(R Z6026 u64 64),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3458,Z7177,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3512,(R (R Z7301 u16 16) u80 80),(R u65 Z27 65)⟩,⟨Z898,(R (R (R Z4718 u63 63) u120 120) u127 127),Z898,Z898⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z5262,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R (R Z2486 u80 80) u108 108),Z6190,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩⟩,⟨⟨(R Z189 u72 72),Z3759,(R (R Z7476 u16 16) u80 80),(R Z189 u72 72)⟩,⟨(R u88 Z1136 88),(R Z4829 u72 72),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z1845,(R (R Z5408 u84 84) u120 120),Z1845,Z1845⟩,⟨(R u60 Z2646 60),Z6494,(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨Z406,(R Z4090 u103 103),Z7755,Z406⟩,⟨Z1357,(R (R Z4978 u63 63) u127 127),Z1357,Z1357⟩,⟨Z2034,(R (R Z5607 u63 63) u127 127),Z2034,Z2034⟩,⟨(R u49 Z2913 49),(R (R Z6787 u16 16) u80 80),(R u49 Z2913 49),(R u49 Z2913 49)⟩⟩,⟨⟨Z564,Z4364,Z564,Z564⟩,⟨(R u29 Z1468 29),Z5127,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u60 (R u44 Z2250 44) 60),(R (R Z5810 u63 63) u127 127),(R u60 (R u44 Z2250 44) 60),(R u60 (R u44 Z2250 44) 60)⟩,⟨(R (R Z3316 u120 120) u124 124),Z7003,(R (R Z3316 u120 120) u124 124),(R (R Z3316 u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3572,Z7364,(R u1 Z45 1)⟩,⟨Z960,(R Z4745 u72 72),Z960,Z960⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z5291 u63 63) u103 103) u127 127),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2519 113),(R (R Z6294 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z251,Z3820,(R Z7500 u64 64),Z251⟩,⟨(R u88 Z1182 88),(R Z4871 u72 72),(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨Z1871,(R (R Z5453 u63 63) u127 127),Z1871,Z1871⟩,⟨Z2731,Z6578,Z2731,Z2731⟩⟩,⟨⟨(R u106 Z489 106),Z4147,(R Z7847 u64 64),(R u106 Z489 106)⟩,⟨Z1393,Z5023,Z1393,Z1393⟩,⟨Z2052,(R (R Z5652 u63 63) u127 127),Z2052,Z2052⟩,⟨(R u106 Z2991 106),Z6813,(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨Z605,(R (R Z4510 u63 63) u127 127),Z605,Z605⟩,⟨(R u93 Z1493 93),(R (R Z5164 u63 63) u127 127),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2315 109),(R (R Z5862 u63 63) u127 127),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3351,(R (R Z7073 u16 16) u80 80),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3635,(R (R Z7417 u16 16) u80 80),(R u1 Z99 1)⟩,⟨Z1004,(R Z4769 u72 72),Z1004,Z1004⟩,⟨Z1787,(R Z5343 u84 84),Z1787,Z1787⟩,⟨(R u113 Z2553 113),(R (R Z6336 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z294 u72 72),Z3875,Z7586,(R Z294 u72 72)⟩,⟨(R u93 Z1292 93),(R Z4905 u84 84),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1947,(R (R (R Z5487 u63 63) u103 103) u127 127),Z1947,Z1947⟩,⟨Z2778,(R Z6670 u64 64),Z2778,Z2778⟩⟩,⟨⟨Z517,(R (R Z4186 u63 63) u127 127),Z517,Z517⟩,⟨Z1413,(R (R (R Z5053 u63 63) u120 120) u127 127),Z1413,Z1413⟩,⟨(R u106 Z2172 106),(R (R Z5716 u63 63) u127 127),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u60 (R u44 Z3060 44) 60),Z6854,(R u60 (R u44 Z3060 44) 60),(R u60 (R u44 Z3060 44) 60)⟩⟩,⟨⟨(R Z694 u16 16),(R Z4591 u103 103),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1509 29),(R Z5199 u84 84),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2333 45),Z5996,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3417,(R Z7127 u64 64),Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z139,Z3680,(R (R Z7449 u16 16) u80 80),Z139⟩,⟨Z1095,(R (R (R (R Z4798 u63 63) u72 72) u84 84) u127 127),Z1095,Z1095⟩,⟨(R u44 Z1823 44),(R (R Z5378 u84 84) u120 120),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u113 Z2602 113),Z6394,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z343,(R Z4043 u72 72),Z7710,Z343⟩,⟨Z1337,(R Z4941 u84 84),Z1337,Z1337⟩,⟨Z1972,(R (R Z5550 u63 63) u127 127),Z1972,Z1972⟩,⟨(R (R Z2836 u103 103) u120 120),Z6748,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z545,(R Z4254 u84 84),Z545,Z545⟩,⟨(R u60 Z1429 60),(R Z5082 u84 84),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u44 Z2199 44),(R Z5766 u103 103),(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R Z3182 u64 64),(R (R Z6937 u16 16) u80 80),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z768,(R (R Z4636 u103 103) u120 120),Z768,Z768⟩,⟨(R u29 Z1564 29),(R Z5227 u103 103),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2384 45),Z6058,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3464,(R (R Z7193 u16 16) u80 80),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3530,(R (R (R Z7306 u16 16) u64 64) u80 80),(R u65 Z32 65)⟩,⟨Z926,(R (R Z4731 u63 63) u127 127),Z926,Z926⟩,⟨(R u88 Z1643 88),Z5271,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u113 Z2507 113),(R (R Z6234 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R (R Z193 u72 72) u84 84),Z3764,(R (R Z7481 u16 16) u80 80),(R (R Z193 u72 72) u84 84)⟩,⟨Z1146,(R (R (R Z4848 u63 63) u72 72) u127 127),Z1146,Z1146⟩,⟨Z1851,(R (R (R (R Z5414 u63 63) u84 84) u120 120) u127 127),Z1851,Z1851⟩,⟨(R (R Z2675 u120 120) u124 124),Z6512,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4117 u63 63) u127 127),(R Z7775 u64 64),(R u65 Z441 65)⟩,⟨Z1365,Z4985,Z1365,Z1365⟩,⟨Z2038,(R Z5617 u103 103),Z2038,Z2038⟩,⟨(R u113 Z2934 113),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u44 Z569 44),Z4386,(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R u29 Z1476 29),(R Z5140 u103 103),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u44 Z2260 44),(R (R Z5824 u103 103) u120 120),(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨Z3320,Z7024,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3589,(R (R Z7401 u16 16) u80 80),(R u65 Z65 65)⟩,⟨(R Z983 u84 84),(R Z4751 u72 72),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1735,Z5305,Z1735,Z1735⟩,⟨(R u49 Z2525 49),(R (R Z6306 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z261,Z3826,Z7520,Z261⟩,⟨Z1200,(R (R Z4877 u72 72) u103 103),Z1200,Z1200⟩,⟨(R u109 Z1906 109),(R (R Z5463 u63 63) u127 127),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2746,Z6596,Z2746,Z2746⟩⟩,⟨⟨Z496,Z4156,Z496,Z496⟩,⟨Z1400,(R Z5031 u103 103),Z1400,Z1400⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),Z5666,(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨(R u60 Z3003 60),Z6831,(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨(R Z615 u108 108),Z4519,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u93 Z1497 93),(R (R (R Z5171 u63 63) u103 103) u127 127),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2319 109),(R (R (R Z5871 u63 63) u120 120) u127 127),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3372,(R (R Z7078 u16 16) u80 80),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3642,(R (R Z7434 u16 16) u80 80),(R u1 Z103 1)⟩,⟨(R Z1014 u24 24),(R (R Z4776 u72 72) u103 103),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1799,(R (R (R Z5351 u63 63) u84 84) u127 127),Z1799,Z1799⟩,⟨(R u113 Z2557 113),(R (R Z6343 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z299 u72 72),Z3879,Z7618,(R Z299 u72 72)⟩,⟨Z1315,Z4912,Z1315,Z1315⟩,⟨Z1951,(R Z5499 u120 120),Z1951,Z1951⟩,⟨(R Z2782 u120 120),Z6694,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z525,Z4200,Z525,Z525⟩,⟨(R u60 Z1417 60),Z5060,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u106 Z2182 106),(R (R Z5724 u63 63) u127 127),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u60 Z3067 60),Z6869,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R Z718 u80 80),Z4604,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1529 93),(R (R Z5204 u84 84) u120 120),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 (R u106 Z2356 106) 109),Z6008,(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,⟨Z3428,Z7148,Z3428,Z3428⟩⟩⟩,⟨⟨⟨Z148,Z3688,(R (R Z7455 u16 16) u80 80),Z148⟩,⟨(R Z1116 u24 24),(R Z4804 u72 72),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u44 Z1827 44),(R Z5384 u84 84),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u113 Z2612 113),Z6406,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R (R (R Z4047 u63 63) u72 72) u127 127),(R Z7722 u64 64),(R (R Z350 u72 72) u103 103)⟩,⟨Z1344,(R Z4947 u84 84),Z1344,Z1344⟩,⟨Z1976,(R Z5561 u103 103),Z1976,Z1976⟩,⟨Z2841,Z6765,Z2841,Z2841⟩⟩,⟨⟨Z550,(R Z4278 u84 84),Z550,Z550⟩,⟨(R u60 Z1433 60),(R Z5094 u103 103),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨Z2231,(R (R Z5782 u63 63) u127 127),Z2231,Z2231⟩,⟨Z3202,(R (R Z6942 u16 16) u80 80),Z3202,Z3202⟩⟩,⟨⟨(R Z774 u80 80),(R (R (R Z4648 u63 63) u103 103) u127 127),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1581 93),(R (R Z5234 u63 63) u127 127),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2397 45),Z6106,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3489,(R (R Z7200 u16 16) u80 80),Z3489,Z3489⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3500,(R Z7286 u64 64),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4696 u120 120),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1604 u127 127),(R (R Z5246 u63 63) u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6134,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z164,Z3733,(R (R Z7462 u16 16) u80 80),Z164⟩,⟨(R u88 Z1122 88),(R (R (R Z4812 u63 63) u72 72) u127 127),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨(R u44 Z1832 44),(R (R Z5391 u84 84) u103 103),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u113 Z2617 113),Z6432,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z360,Z4063,Z7730,Z360⟩,⟨Z1349,Z4960,Z1349,Z1349⟩,⟨Z1998,(R (R Z5580 u63 63) u127 127),Z1998,Z1998⟩,⟨(R (R Z2864 u24 24) u64 64),(R Z6778 u64 64),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨Z557,(R (R (R Z4311 u63 63) u84 84) u127 127),Z557,Z557⟩,⟨Z1451,(R (R Z5114 u63 63) u127 127),Z1451,Z1451⟩,⟨(R Z2237 u108 108),(R Z5794 u103 103),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3209,Z6986,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3538,Z7326,(R u1 Z38 1)⟩,⟨(R Z932 u84 84),(R Z4736 u72 72),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5281 u120 120),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2512 113),Z6240,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3793,(R (R Z7486 u16 16) u80 80),(R u65 Z227 65)⟩,⟨(R Z1172 u24 24),(R Z4857 u72 72),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1863,Z5438,Z1863,Z1863⟩,⟨(R u49 Z2682 49),Z6528,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z465,Z4124,Z7806,Z465⟩,⟨Z1381,(R (R Z5001 u63 63) u127 127),Z1381,Z1381⟩,⟨Z2044,(R (R (R Z5631 u63 63) u103 103) u127 127),Z2044,Z2044⟩,⟨(R u60 Z2959 60),Z6801,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u44 Z580 44),Z4426,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u93 Z1486 93),(R Z5149 u103 103),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2299 45),(R (R Z5833 u103 103) u120 120),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3328,Z7059,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3616,(R (R Z7407 u16 16) u80 80),(R u65 Z70 65)⟩,⟨Z991,(R Z4758 u72 72),Z991,Z991⟩,⟨Z1751,(R Z5318 u84 84),Z1751,Z1751⟩,⟨(R u49 Z2530 49),(R (R Z6316 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z281,Z3854,Z7533,Z281⟩,⟨(R (R u88 (R (R Z1253 u72 72) u84 84) 88) u120 120),(R (R (R Z4893 u63 63) u72 72) u127 127),(R (R u88 (R (R Z1253 u72 72) u84 84) 88) u120 120),(R (R u88 (R (R Z1253 u72 72) u84 84) 88) u120 120)⟩,⟨Z1935,(R Z5473 u103 103),Z1935,Z1935⟩,⟨Z2755,Z6624,Z2755,Z2755⟩⟩,⟨⟨(R u106 Z501 106),Z4168,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1406,(R Z5043 u120 120),Z1406,Z1406⟩,⟨(R u109 (R u106 Z2115 106) 109),(R (R Z5697 u63 63) u127 127),(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨(R (R Z3047 u124 124) u127 127),Z6839,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4550 u63 63) u127 127),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1502 29),(R (R Z5186 u63 63) u127 127),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2324 109),Z5974,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3392,Z7089,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3651,(R (R Z7440 u16 16) u80 80),(R u65 Z118 65)⟩,⟨(R u93 Z1070 93),(R (R Z4785 u72 72) u84 84),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1815,(R (R (R Z5362 u63 63) u84 84) u127 127),Z1815,Z1815⟩,⟨(R u49 Z2579 49),Z6352,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z309,(R Z4015 u72 72),Z7695,Z309⟩,⟨Z1327,Z4922,Z1327,Z1327⟩,⟨Z1962,(R (R Z5520 u63 63) u127 127),Z1962,Z1962⟩,⟨Z2790,(R (R Z6716 u16 16) u80 80),Z2790,Z2790⟩⟩,⟨⟨Z536,(R Z4224 u103 103),Z536,Z536⟩,⟨(R u60 Z1422 60),(R Z5069 u120 120),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u106 Z2187 106),Z5738,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z6895,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨Z724,(R (R Z4619 u63 63) u127 127),Z724,Z724⟩,⟨(R u93 Z1534 93),Z5213,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 (R u106 Z2361 106) 109),Z6020,(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,⟨Z3454,Z7167,Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3506,(R (R Z7297 u16 16) u80 80),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4708 u63 63) u127 127),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5258,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R (R Z2483 u80 80) u108 108),Z6156,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩⟩,⟨⟨Z176,Z3741,(R (R (R Z7467 u16 16) u64 64) u80 80),Z176⟩,⟨(R u88 Z1133 88),(R (R (R Z4825 u63 63) u72 72) u127 127),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R u44 Z1836 44),(R Z5403 u84 84),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u60 Z2639 60),Z6444,(R u60 Z2639 60),(R u60 Z2639 60)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4086,Z7739,(R (R Z377 u16 16) u24 24)⟩,⟨Z1354,Z4973,Z1354,Z1354⟩,⟨Z2030,Z5593,Z2030,Z2030⟩,⟨(R u49 Z2895 49),(R (R Z6783 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z561,Z4326,Z561,Z561⟩,⟨(R (R Z1463 u84 84) u124 124),Z5122,(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨Z2241,(R (R Z5806 u63 63) u127 127),Z2241,Z2241⟩,⟨(R (R Z3313 u124 124) u127 127),(R Z6991 u64 64),(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3563,(R Z7352 u64 64),(R u1 Z42 1)⟩,⟨Z941,(R Z4741 u72 72),Z941,Z941⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5287 u103 103),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2516 113),Z6270,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z244,Z3813,Z7495,Z244⟩,⟨(R u88 Z1179 88),(R (R Z4864 u72 72) u120 120),(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨(R Z1868 u108 108),Z5445,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u113 Z2719 113),Z6546,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z483 u42 42),Z4134,Z7840,(R Z483 u42 42)⟩,⟨Z1390,(R (R Z5011 u63 63) u127 127),Z1390,Z1390⟩,⟨Z2048,(R Z5643 u120 120),Z2048,Z2048⟩,⟨(R u106 Z2982 106),Z6809,(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨Z593,(R Z4482 u103 103),Z593,Z593⟩,⟨(R u93 Z1490 93),Z5159,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2312 45),Z5855,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3337,(R (R Z7068 u16 16) u80 80),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3620,(R (R Z7412 u16 16) u80 80),(R u1 Z90 1)⟩,⟨Z998,(R Z4766 u72 72),Z998,Z998⟩,⟨(R u106 Z1756 106),(R (R Z5332 u84 84) u103 103),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u113 Z2550 113),(R (R Z6330 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z291,Z3868,Z7579,Z291⟩,⟨(R u93 Z1281 93),(R (R Z4899 u72 72) u120 120),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1943,(R Z5482 u103 103),Z1943,Z1943⟩,⟨Z2769,Z6664,Z2769,Z2769⟩⟩,⟨⟨Z506,Z4182,Z506,Z506⟩,⟨Z1410,Z5049,Z1410,Z1410⟩,⟨(R u109 Z2128 109),(R (R (R Z5704 u63 63) u120 120) u127 127),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R Z3051 u127 127),(R Z6847 u64 64),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z671,Z4582,Z671,Z671⟩,⟨(R u29 Z1506 29),(R Z5195 u84 84),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2329,Z5988,Z2329,Z2329⟩,⟨Z3397,Z7124,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3675,(R (R Z7444 u16 16) u80 80),(R u65 Z128 65)⟩,⟨(R u93 Z1083 93),(R (R Z4790 u72 72) u84 84),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u44 Z1820 44),(R Z5368 u84 84),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u49 Z2589 49),Z6384,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z322,(R Z4032 u72 72),Z7706,Z322⟩,⟨Z1333,Z4935,Z1333,Z1333⟩,⟨Z1968,(R (R Z5531 u63 63) u127 127),Z1968,Z1968⟩,⟨(R Z2813 u63 63),Z6734,(R Z2813 u63 63),(R Z2813 u63 63)⟩⟩,⟨⟨Z542,(R (R Z4250 u63 63) u127 127),Z542,Z542⟩,⟨(R u60 Z1426 60),(R Z5075 u84 84),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u44 Z2194 44),(R (R (R Z5749 u63 63) u120 120) u127 127),(R u44 Z2194 44),(R u44 Z2194 44)⟩,⟨Z3158,(R (R Z6933 u16 16) u80 80),Z3158,Z3158⟩⟩,⟨⟨(R Z748 u16 16),(R Z4628 u103 103),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1554 29),(R Z5218 u120 120),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2365 109),(R Z6028 u64 64),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3460,(R Z7187 u64 64),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3524,(R (R Z7302 u16 16) u80 80),(R u65 Z28 65)⟩,⟨Z906,(R (R (R Z4719 u63 63) u120 120) u127 127),Z906,Z906⟩,⟨(R u88 Z1637 88),Z5263,(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R (R Z2487 u80 80) u108 108),Z6192,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3761,(R (R Z7477 u16 16) u80 80),(R (R Z190 u72 72) u84 84)⟩,⟨(R u88 Z1137 88),(R Z4833 u72 72),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1847,(R Z5410 u84 84),Z1847,Z1847⟩,⟨Z2647,Z6500,Z2647,Z2647⟩⟩,⟨⟨(R u1 Z408 1),(R Z4092 u103 103),Z7757,(R u1 Z408 1)⟩,⟨Z1358,Z4979,Z1358,Z1358⟩,⟨Z2035,Z5611,Z2035,Z2035⟩,⟨(R u113 Z2921 113),(R (R Z6788 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z565,(R (R Z4366 u63 63) u127 127),Z565,Z565⟩,⟨(R u29 Z1470 29),Z5133,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u44 Z2251 44),(R (R (R Z5813 u63 63) u120 120) u127 127),(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨Z3317,Z7011,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3574,Z7386,(R u65 Z62 65)⟩,⟨Z962,(R Z4746 u72 72),Z962,Z962⟩,⟨Z1712,(R Z5299 u120 120),Z1712,Z1712⟩,⟨(R u113 Z2521 113),(R (R Z6296 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z255,Z3821,Z7513,Z255⟩,⟨(R u88 Z1183 88),(R (R Z4872 u72 72) u120 120),(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨(R u45 Z1873 45),(R Z5456 u103 103),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2734,Z6580,Z2734,Z2734⟩⟩,⟨⟨Z491,Z4152,Z7849,Z491⟩,⟨Z1394,(R Z5025 u120 120),Z1394,Z1394⟩,⟨Z2053,(R Z5655 u103 103),Z2053,Z2053⟩,⟨(R u106 Z2992 106),Z6816,(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z4511 u63 63) u127 127),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1494 93),(R Z5166 u103 103),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2316 109),(R Z5864 u120 120),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3352,(R (R Z7074 u16 16) u80 80),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3637,(R (R Z7419 u16 16) u80 80),(R u1 Z100 1)⟩,⟨Z1005,(R Z4773 u72 72),Z1005,Z1005⟩,⟨Z1788,(R (R Z5344 u84 84) u103 103),Z1788,Z1788⟩,⟨(R u113 Z2554 113),(R (R Z6340 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z295 u72 72),Z3876,(R Z7587 u64 64),(R Z295 u72 72)⟩,⟨(R u93 Z1293 93),Z4906,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1948,Z5494,Z1948,Z1948⟩,⟨Z2779,(R Z6672 u64 64),Z2779,Z2779⟩⟩,⟨⟨Z518,(R (R Z4187 u63 63) u127 127),Z518,Z518⟩,⟨Z1414,(R (R Z5056 u63 63) u127 127),Z1414,Z1414⟩,⟨(R u106 Z2179 106),(R Z5717 u103 103),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u60 Z3061 60),(R Z6855 u64 64),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R Z695 u16 16),(R Z4592 u103 103),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1510 29),(R (R Z5200 u84 84) u103 103),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2337 45),Z5998,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3422,Z7131,Z3422,Z3422⟩⟩⟩,⟨⟨⟨Z141,Z3682,(R (R Z7451 u16 16) u80 80),Z141⟩,⟨Z1102,(R Z4800 u72 72),Z1102,Z1102⟩,⟨Z1824,(R Z5380 u84 84),Z1824,Z1824⟩,⟨(R u113 Z2603 113),Z6396,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z347 u72 72),(R Z4044 u72 72),Z7718,(R Z347 u72 72)⟩,⟨Z1341,(R Z4942 u84 84),Z1341,Z1341⟩,⟨Z1973,(R Z5555 u120 120),Z1973,Z1973⟩,⟨(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R Z6749 u16 16) u80 80),(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R (R Z2837 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z546,(R Z4260 u84 84),Z546,Z546⟩,⟨Z1430,(R Z5083 u84 84),Z1430,Z1430⟩,⟨Z2209,(R (R (R Z5767 u63 63) u103 103) u127 127),Z2209,Z2209⟩,⟨Z3183,(R (R Z6938 u16 16) u80 80),Z3183,Z3183⟩⟩,⟨⟨(R Z771 u80 80),(R Z4644 u103 103),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1565 29),Z5229,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2386 45),Z6078,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3465,(R (R Z7196 u16 16) u80 80),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3531,Z7307,(R u65 Z34 65)⟩,⟨Z927,(R (R Z4732 u63 63) u127 127),Z927,Z927⟩,⟨Z1645,Z5275,Z1645,Z1645⟩,⟨(R u113 Z2508 113),(R (R Z6236 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z194,Z3765,(R (R (R Z7482 u16 16) u64 64) u80 80),Z194⟩,⟨Z1148,(R Z4849 u72 72),Z1148,Z1148⟩,⟨Z1854,(R (R (R Z5417 u63 63) u84 84) u127 127),Z1854,Z1854⟩,⟨(R (R (R Z2676 u84 84) u120 120) u124 124),Z6516,(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z2676 u84 84) u120 120) u124 124)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4118 u63 63) u127 127),Z7782,(R u65 Z446 65)⟩,⟨Z1368,Z4986,Z1368,Z1368⟩,⟨Z2039,Z5623,Z2039,Z2039⟩,⟨(R u113 Z2939 113),Z6793,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z573,(R Z4408 u120 120),Z573,Z573⟩,⟨(R u29 Z1477 29),Z5142,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u60 (R u44 Z2261 44) 60),(R (R (R Z5827 u63 63) u103 103) u127 127),(R u60 (R u44 Z2261 44) 60),(R u60 (R u44 Z2261 44) 60)⟩,⟨Z3321,Z7025,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3591,(R (R Z7402 u16 16) u80 80),(R u65 Z66 65)⟩,⟨(R Z984 u84 84),(R (R Z4752 u72 72) u84 84),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R Z1736 u42 42),(R (R Z5306 u63 63) u127 127),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u49 Z2526 49),(R (R Z6308 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z262,Z3827,(R Z7521 u64 64),Z262⟩,⟨(R u88 Z1229 88),(R (R Z4878 u72 72) u103 103),(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨(R u109 Z1917 109),(R Z5465 u103 103),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2748,(R Z6600 u64 64),Z2748,Z2748⟩⟩,⟨⟨Z497,(R Z4158 u103 103),Z497,Z497⟩,⟨Z1401,(R (R Z5032 u103 103) u120 120),Z1401,Z1401⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R Z5671 u63 63) u127 127),(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨(R u60 Z3009 60),Z6833,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R Z4522 u103 103),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u93 Z1498 93),(R Z5179 u120 120),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2320 109),Z5956,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3373,(R (R Z7079 u16 16) u80 80),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3644,(R (R Z7435 u16 16) u80 80),(R u1 Z104 1)⟩,⟨(R Z1015 u24 24),(R (R Z4780 u72 72) u120 120),(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1800,(R Z5353 u84 84),Z1800,Z1800⟩,⟨(R u113 Z2558 113),(R (R Z6344 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z300,Z3881,Z7621,Z300⟩,⟨Z1317,(R Z4913 u103 103),Z1317,Z1317⟩,⟨Z1953,Z5501,Z1953,Z1953⟩,⟨(R Z2783 u120 120),Z6695,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z530,Z4210,Z530,Z530⟩,⟨Z1418,Z5062,Z1418,Z1418⟩,⟨(R (R u106 Z2183 106) u108 108),(R Z5726 u103 103),(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨(R u60 (R u44 Z3068 44) 60),Z6872,(R u60 (R u44 Z3068 44) 60),(R u60 (R u44 Z3068 44) 60)⟩⟩,⟨⟨(R Z719 u80 80),(R Z4607 u120 120),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1530 93),(R (R (R Z5207 u63 63) u84 84) u127 127),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2357 109),Z6012,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3433,Z7150,Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z158,Z3689,(R (R Z7456 u16 16) u80 80),Z158⟩,⟨(R Z1117 u24 24),(R (R Z4805 u72 72) u103 103),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1828,(R Z5385 u84 84),Z1828,Z1828⟩,⟨(R u113 Z2613 113),Z6408,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R (R (R Z4048 u63 63) u72 72) u127 127),Z7723,(R (R Z351 u72 72) u103 103)⟩,⟨Z1345,(R (R (R Z4951 u63 63) u84 84) u127 127),Z1345,Z1345⟩,⟨Z1983,(R (R Z5562 u103 103) u120 120),Z1983,Z1983⟩,⟨Z2843,Z6766,Z2843,Z2843⟩⟩,⟨⟨Z551,(R Z4296 u84 84),Z551,Z551⟩,⟨Z1434,Z5096,Z1434,Z1434⟩,⟨Z2232,(R (R (R Z5785 u63 63) u120 120) u127 127),Z2232,Z2232⟩,⟨Z3205,(R (R Z6943 u16 16) u80 80),Z3205,Z3205⟩⟩,⟨⟨Z776,(R Z4678 u120 120),Z776,Z776⟩,⟨(R u93 Z1582 93),Z5238,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2409 109),(R (R Z6110 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3491,(R (R (R Z7201 u16 16) u64 64) u80 80),Z3491,Z3491⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32079 ok32079)
