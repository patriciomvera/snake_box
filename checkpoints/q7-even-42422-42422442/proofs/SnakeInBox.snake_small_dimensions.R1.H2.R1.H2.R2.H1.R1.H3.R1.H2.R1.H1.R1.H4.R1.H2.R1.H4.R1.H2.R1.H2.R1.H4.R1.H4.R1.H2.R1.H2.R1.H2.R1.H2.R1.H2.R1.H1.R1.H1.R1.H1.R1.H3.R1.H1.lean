import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s32176 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391869) (lf 57349) (lf 57349)) (node (lf 10551960982613777367054) (lf 9297861658262689251352) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1441187619047702584) (lf 117660629778496) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 15503777959)) (node (node (lf 9740205143286557491204) (lf 107212853313564) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 15772000427) (lf 7896017197248293535772) (lf 15772000427) (lf 15772000427)) (node (lf 12249124504285601153092) (lf 127552744914956) (lf 12249124504285601153092) (lf 12249124504285601153092)) (lf 16175194345)) (node (node (lf 11745222795) (lf 1135006073083625524) (lf 11745222795) (lf 11745222795)) (node (lf 16308920467) (lf 963857187447865374) (lf 16308920467) (lf 16308920467)) (node (lf 9076798001593970114710) (lf 108862791794726) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 138554573062336)) (node (node (lf 87421443301511) (lf 6420151563962208682000) (lf 87421443301511) (lf 87421443301511)) (node (lf 4362543157) (lf 7896071250339426730030) (lf 4362543157) (lf 4362543157)) (node (lf 1585320401457348696) (lf 135253084520516) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3359035))) (node (node (node (lf 1335443) (lf 1008895936393117712) (lf 1335443) (lf 1335443)) (node (lf 10773132750418740527108) (lf 6715425574329711493144) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 15369576645) (lf 16107044940) (lf 15369576645) (lf 15369576645)) (lf 13355938164705535279146)) (node (node (lf 13490069641) (lf 1134996726899245086) (lf 13490069641) (lf 13490069641)) (node (lf 130303739125901) (lf 109961632350236) (lf 130303739125901) (lf 130303739125901)) (node (lf 130856783495310) (lf 108861181181966) (lf 130856783495310) (lf 130856783495310)) (lf 139104664576181)) (node (node (lf 9731948684) (lf 963875879145439267) (lf 9731948684) (lf 9731948684)) (node (lf 134702322573461) (lf 783720898263105580) (lf 134702322573461) (lf 134702322573461)) (node (lf 123709622509769) (lf 1605700) (lf 123709622509769) (lf 123709622509769)) (lf 3178765)) (node (node (lf 7896026202252887867526) (lf 711647911062257680) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 499763) (lf 9298167915131978907694) (lf 499763) (lf 499763)) (node (lf 1892547) (lf 135255500439656) (lf 1892547) (lf 1892547)) (lf 3342663))) (node (node (node (lf 13221568645) (lf 878296495538143256) (lf 13221568645) (lf 13221568645)) (node (lf 10847144912193109418018) (lf 8265105198911463276568) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 8486466154191170060422) (lf 91268592222216) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 139104396091627)) (node (node (lf 42334217805837) (lf 1135001672419213347) (lf 42334217805837) (lf 42334217805837)) (node (lf 7449468943) (lf 6420241643651337650206) (lf 7449468943) (lf 7449468943)) (node (lf 14564237461) (lf 129752305074196) (lf 14564237461) (lf 14564237461)) (lf 135805122822326)) (node (node (lf 10182836929063844724740) (lf 13422362691) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 31339772698647) (lf 864785691555921964) (lf 31339772698647) (lf 31339772698647)) (node (lf 1810643) (lf 1998964) (lf 1810643) (lf 1810643)) (lf 3391773)) (node (node (lf 84628054252196339615170568) (lf 8264925050528321617936) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 8389140541) (lf 117659824472116) (lf 8389140541) (lf 8389140541)) (lf 7852564517) (lf 3539291))) (node (node (node (lf 9597689991) (lf 1134996726496591896) (lf 9597689991) (lf 9597689991)) (node (lf 15637880999) (lf 6715389547731715719196) (lf 15637880999) (lf 15637880999)) (node (lf 110514274869385) (lf 129751499767816) (lf 110514274869385) (lf 110514274869385)) (lf 16175194347)) (node (node (lf 1171471) (lf 1008901984982138926) (lf 1171471) (lf 1171471)) (node (lf 7583834157) (lf 810734799445983262) (lf 7583834157) (lf 7583834157)) (node (lf 103367511405016791359471638) (lf 9076626829067826954262) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 1711436585663037532)) (node (node (lf 12147990677) (lf 14362632278) (lf 12147990677) (lf 12147990677)) (node (lf 135801968418967) (lf 8855446056262632734764) (lf 135801968418967) (lf 135801968418967)) (node (lf 2072797) (lf 134151559610406) (lf 2072797) (lf 2072797)) (lf 3260711)) (node (node (lf 1286173) (lf 1080943082922934288) (lf 1286173) (lf 1286173)) (node (lf 16980091037) (lf 12214435894) (lf 16980091037) (lf 16980091037)) (lf 7047274535) (lf 3309933)))) (node (node (node (node (lf 1106053) (lf 3506557) (lf 1106053) (lf 1106053)) (node (lf 122058542669974) (lf 6715326495137909162008) (lf 122058542669974) (lf 122058542669974)) (node (lf 565315) (lf 131954281152576) (lf 565315) (lf 565315)) (lf 7047258185)) (node (node (lf 110510650499207) (lf 1134996726765027356) (lf 110510650499207) (lf 110510650499207)) (node (lf 1417261) (lf 98966515908636) (lf 1417261) (lf 1417261)) (node (lf 100344827939107644646129676) (lf 91268860657676) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 7852679219)) (node (node (lf 11745353871) (lf 864791188308672547) (lf 11745353871) (lf 11745353871)) (node (lf 64325255864371) (lf 10603823134) (lf 64325255864371) (lf 64325255864371)) (node (lf 53332287348761) (lf 129753513033766) (lf 53332287348761) (lf 53332287348761)) (lf 3195139)) (node (node (lf 118207768879239) (lf 9297843639466133225488) (lf 118207768879239) (lf 118207768879239)) (node (lf 106115288719541) (lf 105564793733166) (lf 106115288719541) (lf 106115288719541)) (node (lf 15101321433) (lf 127556637229126) (lf 15101321433) (lf 15101321433)) (lf 3350935))) (node (node (node (lf 1409359877) (lf 1134996725959720976) (lf 1409359877) (lf 1409359877)) (node (lf 88255274414894044026257412) (lf 98966247473176) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1630279) (lf 131955757547606) (lf 1630279) (lf 1630279)) (lf 16040943819)) (node (node (lf 1006739467) (lf 783720896249823267) (lf 1006739467) (lf 1006739467)) (node (lf 846771849111306380) (lf 1134992876326453276) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1990867) (lf 129751902421006) (lf 1990867) (lf 1990867)) (lf 16980549813)) (node (node (lf 3422740499) (lf 1008913531800387648) (lf 3422740499) (lf 3422740499)) (node (lf 134702591025317) (lf 95669054717996) (lf 134702591025317) (lf 134702591025317)) (node (lf 15101272217) (lf 134153572876356) (lf 15101272217) (lf 15101272217)) (lf 3178773)) (node (node (lf 13745439023113) (lf 6641602564839673528336) (lf 13745439023113) (lf 13745439023113)) (node (lf 1414164371881738282) (lf 7084369478396991160372) (lf 1414164371881738282) (lf 1414164371881738282)) (lf 1925283) (lf 3391821))) (node (node (node (lf 11074183301) (lf 878300893584719896) (lf 11074183301) (lf 11074183301)) (node (lf 11745419399) (lf 123155503644696) (lf 11745419399) (lf 11745419399)) (node (lf 40136939708425) (lf 1114120) (lf 40136939708425) (lf 40136939708425)) (lf 132507057823917)) (node (node (lf 95117487743115) (lf 11543085091) (lf 95117487743115) (lf 95117487743115)) (node (lf 1071961176664260774) (lf 774706002426953758) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 990910679371776148) (lf 108861583835156) (lf 990910679371776148) (lf 990910679371776148)) (lf 7986815065)) (node (node (lf 10268876947) (lf 123151745384515) (lf 10268876947) (lf 10268876947)) (node (lf 65424633159703) (lf 9298023798844391161900) (lf 65424633159703) (lf 65424633159703)) (node (lf 1728715) (lf 135254426697816) (lf 1728715) (lf 1728715)) (lf 3522845)) (node (node (lf 101715094462601) (lf 7084360451406527102992) (lf 101715094462601) (lf 101715094462601)) (node (lf 4094009373) (lf 131953475846196) (lf 4094009373) (lf 4094009373)) (lf 15638241477) (lf 3440993))) (node (node (node (lf 10134610055) (lf 10201096216) (lf 10134610055) (lf 10134610055)) (node (lf 15637717129) (lf 8855211860285916020764) (lf 15637717129) (lf 15637717129)) (node (lf 128106595131529) (lf 8560262102494514708488) (lf 128106595131529) (lf 128106595131529)) (lf 16175194287)) (node (node (lf 9961448974183116652550) (lf 1135014320159031342) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 1369155863667130412) (lf 98966650126366) (lf 1369155863667130412) (lf 1369155863667130412)) (node (lf 122610110881991) (lf 135249997512726) (lf 122610110881991) (lf 122610110881991)) (lf 16980549869)) (node (node (lf 30238650343447) (lf 1135030259721961539) (lf 30238650343447) (lf 30238650343447)) (node (lf 9076653869361651925142) (lf 131952938975276) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510338135) (lf 118759604551736) (lf 6510338135) (lf 6510338135)) (lf 3457325)) (node (node (lf 1279072875734867980) (lf 117657408552976) (lf 1279072875734867980) (lf 1279072875734867980)) (node (lf 4362592287) (lf 123157516910646) (lf 4362592287) (lf 4362592287)) (lf 7986798663) (lf 3457393)))) (node (node (node (node (lf 1597573) (lf 774708755769425936) (lf 1597573) (lf 1597573)) (node (lf 319523) (lf 86871619387416) (lf 319523) (lf 319523)) (node (lf 1614019) (lf 123158724870216) (lf 1614019) (lf 1614019)) (lf 16175145191)) (node (node (lf 84122371432581) (lf 783715955963707422) (lf 84122371432581) (lf 84122371432581)) (node (lf 59926403964941) (lf 9297978754052024352796) (lf 59926403964941) (lf 59926403964941)) (node (lf 16040681615) (lf 127552744914956) (lf 16040681615) (lf 16040681615)) (lf 16309182643)) (node (node (lf 1140973581) (lf 1008906383028650038) (lf 1140973581) (lf 1140973581)) (node (lf 64324987297813) (lf 8855446048566051340318) (lf 64324987297813) (lf 64324987297813)) (node (lf 6510288969) (lf 108863999754296) (lf 6510288969) (lf 6510288969)) (lf 3416479)) (node (node (lf 118209782145171) (lf 6715317483540607893520) (lf 118209782145171) (lf 118209782145171)) (node (lf 106115288719513) (lf 1008901980485681198) (lf 106115288719513) (lf 106115288719513)) (node (lf 106994141370981130044981282) (lf 135253218738246) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3506497))) (node (node (node (lf 2483134469) (lf 9664225296) (lf 2483134469) (lf 2483134469)) (node (lf 12148056197) (lf 8265006119719660945432) (lf 12148056197) (lf 12148056197)) (node (lf 12027736550504384708614) (lf 138553498501216) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 62129722712141)) (node (node (lf 11476787339) (lf 864785697394393132) (lf 11476787339) (lf 11476787339)) (node (lf 8707709974640019669132) (lf 9298122869240100470812) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16309182611) (lf 107761669537806) (lf 16309182611) (lf 16309182611)) (lf 7986798679)) (node (node (lf 12013723795) (lf 1135014321366990912) (lf 12013723795) (lf 12013723795)) (node (lf 6936804533563976614036) (lf 8264952087519248678956) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 778333) (lf 129755660517446) (lf 778333) (lf 778333)) (lf 3211543)) (node (node (lf 48929945346057) (lf 8264916043329066860560) (lf 48929945346057) (lf 48929945346057)) (node (lf 1564851) (lf 8265006135112823734324) (lf 1564851) (lf 1564851)) (lf 1876069) (lf 3408215))) (node (node (node (lf 1543577607) (lf 900803493190197272) (lf 1543577607) (lf 1543577607)) (node (lf 15503515783) (lf 7084261378811794538524) (lf 15503515783) (lf 15503515783)) (node (lf 57730333745221) (lf 130851011411976) (lf 57730333745221) (lf 57730333745221)) (lf 9298240007368016167084)) (node (node (lf 95118293082253) (lf 810743601377476654) (lf 95118293082253) (lf 95118293082253)) (node (lf 8781505959233624260750) (lf 9297933719155262193694) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1098999269854576788) (lf 108861718052886) (lf 1098999269854576788) (lf 1098999269854576788)) (lf 7852597305)) (node (node (lf 86321931657349) (lf 138549404860492) (lf 86321931657349) (lf 86321931657349)) (node (lf 93696104730989123407757334) (lf 963864884029259820) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8389402717) (lf 8781397866791225835556) (lf 8389402717) (lf 8389402717)) (lf 3522847)) (node (node (lf 119309428007061) (lf 9297978747454954586128) (lf 119309428007061) (lf 119309428007061)) (node (lf 12953559213) (lf 8855301946572114755638) (lf 12953559213) (lf 12953559213)) (lf 15906676901) (lf 3539297))) (node (node (node (lf 13355901063) (lf 783715955829489692) (lf 13355901063) (lf 13355901063)) (node (lf 127554490237064) (lf 6715398554930970476572) (lf 127554490237064) (lf 127554490237064)) (node (lf 1044945627757707400) (lf 82472767504396) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 1974385)) (node (node (lf 87420906365063) (lf 819754099167117364) (lf 87420906365063) (lf 87420906365063)) (node (lf 3691421747) (lf 8855256897381701435422) (lf 3691421747) (lf 3691421747)) (node (lf 135804250415255) (lf 108862657576996) (lf 135804250415255) (lf 135804250415255)) (lf 1139544861982818492)) (node (node (lf 47830836371475) (lf 1135039058432458864) (lf 47830836371475) (lf 47830836371475)) (node (lf 1515577) (lf 9297969756748374245422) (lf 1515577) (lf 1515577)) (node (lf 1843423) (lf 135252279214136) (lf 1843423) (lf 1843423)) (lf 3391797)) (node (node (lf 120958896808084) (lf 131951059927056) (lf 120958896808084) (lf 120958896808084)) (node (lf 12953575607) (lf 109964048269376) (lf 12953575607) (lf 12953575607)) (lf 16577798375) (lf 3375481)))) (node (node (node (node (lf 1597575) (lf 819744752043212816) (lf 1597575) (lf 1597575)) (node (lf 1368227) (lf 94568200896536) (lf 1368227) (lf 1368227)) (node (lf 42336097181701) (lf 14362001484) (lf 42336097181701) (lf 42336097181701)) (lf 15638241481)) (node (node (lf 110511187370117) (lf 89620801486878) (lf 110511187370117) (lf 110511187370117)) (node (lf 7315234829) (lf 8265006121918684200988) (lf 7315234829) (lf 7315234829)) (node (lf 130856783528134) (lf 81373390077966) (lf 130856783528134) (lf 130856783528134)) (lf 8389566517)) (node (node (lf 79724190736521) (lf 12214362166) (lf 79724190736521) (lf 79724190736521)) (node (lf 101716973740197) (lf 138549069316126) (lf 101716973740197) (lf 101716973740197)) (node (lf 12691792317210438467608) (lf 129754720993336) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 3547567)) (node (node (lf 118209782145159) (lf 85771570872336) (lf 118209782145159) (lf 118209782145159)) (node (lf 12416622745) (lf 8265105211006091182126) (lf 12416622745) (lf 12416622745)) (node (lf 1876163) (lf 135254426697816) (lf 1876163) (lf 1876163)) (lf 3195205))) (node (node (node (lf 4630814725) (lf 734173610880778264) (lf 4630814725) (lf 4630814725)) (node (lf 125905692565637) (lf 109961363914776) (lf 125905692565637) (lf 125905692565637)) (node (lf 118210990497927) (lf 78074452492296) (lf 118210990497927) (lf 118210990497927)) (lf 62129722466349)) (node (node (lf 24740957921293) (lf 1008900880973979692) (lf 24740957921293) (lf 24740957921293)) (node (lf 3154468879) (lf 123155772080156) (lf 3154468879) (lf 3154468879)) (node (lf 16443400341) (lf 101165002326036) (lf 16443400341) (lf 16443400341)) (lf 135805928259798)) (node (node (lf 29139004465171) (lf 109964249628744) (lf 29139004465171) (lf 29139004465171)) (node (lf 9002857884217955877012) (lf 7084369473998944649260) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 778315) (lf 1769560) (lf 778315) (lf 778315)) (lf 3424537)) (node (node (lf 48932092846089) (lf 6715398548333900709904) (lf 48932092846089) (lf 48932092846089)) (node (lf 1548349) (lf 1080962874132234292) (lf 1548349) (lf 1548349)) (lf 7047258149) (lf 3178841))) (node (node (node (lf 2617368583) (lf 963853888912908312) (lf 2617368583) (lf 2617368583)) (node (lf 12416508069) (lf 9297870667660967264284) (lf 12416508069) (lf 12416508069)) (node (lf 12101532535098123534404) (lf 107761266884616) (lf 12101532535098123534404) (lf 12101532535098123534404)) (lf 1135039063399366828)) (node (node (lf 774698310208405636) (lf 900815587818102830) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 4362461201) (lf 8264925058224903012382) (lf 4362461201) (lf 4362461201)) (node (lf 65426915254295) (lf 135249997512726) (lf 65426915254295) (lf 65426915254295)) (lf 1693418338862694456)) (node (node (lf 10268876933) (lf 622659) (lf 10268876933) (lf 10268876933)) (node (lf 105015777091751) (lf 8265105209906579554348) (lf 105015777091751) (lf 105015777091751)) (node (lf 8389369885) (lf 108862791794726) (lf 8389369885) (lf 8389369885)) (lf 3309861)) (node (node (lf 972878684850667668) (lf 8855301925681393827856) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 12685058205) (lf 109963377180726) (lf 12685058205) (lf 12685058205)) (lf 9003074085041038983332) (lf 3211625))) (node (node (node (lf 40133852209159) (lf 864780749122306076) (lf 40133852209159) (lf 40133852209159)) (node (lf 3154485291) (lf 8264925057125391384604) (lf 3154485291) (lf 3154485291)) (node (lf 7181279307) (lf 107761535320076) (lf 7181279307) (lf 7181279307)) (lf 7584194665)) (node (node (lf 10671497359) (lf 107214463926324) (lf 10671497359) (lf 10671497359)) (node (lf 12148170899) (lf 8855301933377975222302) (lf 12148170899) (lf 12148170899)) (node (lf 8191327264458147414166) (lf 134151425392676) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 16175079617)) (node (node (lf 84023517546404981246148614) (lf 16107724912) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 35737953558553) (lf 8264961095818015064110) (lf 35737953558553) (lf 35737953558553)) (node (lf 1826975) (lf 127556503011396) (lf 1826975) (lf 1826975)) (lf 3424567)) (node (node (lf 1288063580368977934) (lf 6420169582758764707864) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 12819292319) (lf 12885524544) (lf 12819292319) (lf 12819292319)) (lf 16040911047) (lf 3539321))))) (node (node (node (node (node (lf 90117) (lf 3416479) (lf 90117) (lf 90117)) (node (lf 105014031999119) (lf 85772107743256) (lf 105014031999119) (lf 105014031999119)) (node (lf 12953575609) (lf 8855446067257749012544) (lf 12953575609) (lf 12953575609)) (lf 1908841)) (node (node (lf 9740205143287027277830) (lf 1008895937198424092) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 11745452171) (lf 8264952078723155656732) (lf 11745452171) (lf 11745452171)) (node (lf 12249052438445024641036) (lf 129751768203276) (lf 12249052438445024641036) (lf 12249052438445024641036)) (lf 16175177961)) (node (node (lf 96217938911367) (lf 12080930868) (lf 96217938911367) (lf 96217938911367)) (node (lf 8929043885775664726162) (lf 1008893184392658974) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1777753) (lf 1359910) (lf 1777753) (lf 1777753)) (lf 16107962560)) (node (node (lf 100615985504407) (lf 6641512492847125954576) (lf 100615985504407) (lf 100615985504407)) (node (lf 3825639449) (lf 8265006131814288850990) (lf 3825639449) (lf 3825639449)) (node (lf 193520556818524) (lf 9076843027138708570180) (lf 193520556818524) (lf 193520556818524)) (lf 3391803))) (node (node (node (lf 1597587) (lf 1008885487811190800) (lf 1597587) (lf 1597587)) (node (lf 10773348927599370608674) (lf 7084360455804573614104) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 13490495621) (lf 16912449612) (lf 13490495621) (lf 13490495621)) (lf 16040960235)) (node (node (lf 13490135177) (lf 10940039198) (lf 13490135177) (lf 13490135177)) (node (lf 130304812884133) (lf 963856087936237596) (lf 130304812884133) (lf 130304812884133)) (node (lf 1071978770662473870) (lf 1163278) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 16443662517)) (node (node (lf 9731948680) (lf 963875884313002048) (lf 9731948680) (lf 9731948680)) (node (lf 103916265447589) (lf 7895990184446622285868) (lf 103916265447589) (lf 103916265447589)) (node (lf 123709622509721) (lf 118760409858116) (lf 123709622509721) (lf 123709622509721)) (lf 3195149)) (node (node (lf 7896026205551489900678) (lf 8855148803294062952464) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 516147) (lf 123156980039726) (lf 516147) (lf 516147)) (node (lf 1892515) (lf 130857722298476) (lf 1892515) (lf 1892515)) (lf 3457353))) (node (node (node (lf 10000375941) (lf 783715955561054232) (lf 10000375941) (lf 10000375941)) (node (lf 10847144907794593103878) (lf 9298122867041077215256) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1646665) (lf 101164197019656) (lf 1646665) (lf 1646665)) (lf 132507057873069)) (node (node (lf 80999653353768227677749252) (lf 1135001675037114412) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 25841409253391) (lf 6641602572536254922782) (lf 25841409253391) (lf 25841409253391)) (node (lf 16443449493) (lf 134150351650836) (lf 16443449493) (lf 16443449493)) (lf 7986913385)) (node (node (lf 10182836931262867980292) (lf 13423370312) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 65424767508519) (lf 7896071249239915102252) (lf 65424767508519) (lf 65424767508519)) (node (lf 1810635) (lf 2015350) (lf 1810635) (lf 1810635)) (lf 3440925)) (node (node (lf 10330573028832560988168) (lf 8855220860888101011472) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 4094074925) (lf 9298167918430513791028) (lf 4094074925) (lf 4094074925)) (lf 6778560549) (lf 3318163))) (node (node (node (lf 10134560903) (lf 1135014318682636312) (lf 10134560903) (lf 10134560903)) (node (lf 15637733513) (lf 7084324429206577840156) (lf 15637733513) (lf 15637733513)) (node (lf 128107668906183) (lf 130851011411976) (lf 128107668906183) (lf 128107668906183)) (lf 132507192090799)) (node (node (lf 25840603766799) (lf 1080959575597105187) (lf 25840603766799) (lf 25840603766799)) (node (lf 7583670289) (lf 8264952079822667284510) (lf 7583670289) (lf 7583670289)) (node (lf 103367511432038939215052822) (lf 107762206408726) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 1711436585662906428)) (node (node (lf 12147925125) (lf 14362001475) (lf 12147925125) (lf 12147925125)) (node (lf 135801968320663) (lf 9298167914032467279916) (lf 135801968320663) (lf 135801968320663)) (node (lf 1810589) (lf 107764488110136) (lf 1810589) (lf 1810589)) (lf 3309863)) (node (node (lf 1279055281468375052) (lf 1134986279256686608) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 1564735) (lf 8265105215404137693238) (lf 1564735) (lf 1564735)) (lf 7986864231) (lf 3162479)))) (node (node (node (node (lf 1138821) (lf 3539325) (lf 1138821) (lf 1138821)) (node (lf 122058542669966) (lf 711652309108768792) (lf 122058542669966) (lf 122058542669966)) (node (lf 581699) (lf 138551351017536) (lf 581699) (lf 581699)) (lf 7584161865)) (node (node (lf 10268778631) (lf 10940022812) (lf 10268778631) (lf 10268778631)) (node (lf 3020251173) (lf 7084369465202851627036) (lf 3020251173) (lf 3020251173)) (node (lf 12249124504285601103884) (lf 101164465455116) (lf 12249124504285601103884) (lf 12249124504285601103884)) (lf 16577896691)) (node (node (lf 6420178585566483398790) (lf 864791194952532022) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 64324987412517) (lf 8265105202209998159902) (lf 64324987412517) (lf 64324987412517)) (node (lf 5973401673) (lf 130853024677926) (lf 5973401673) (lf 5973401673)) (lf 3219847)) (node (node (lf 118209782161559) (lf 83572547584016) (lf 118209782161559) (lf 118209782161559)) (node (lf 12416639157) (lf 900815588086579246) (lf 12416639157) (lf 12416639157)) (node (lf 15101305049) (lf 129755660517446) (lf 15101305049) (lf 15101305049)) (lf 3375425))) (node (node (node (lf 2483101701) (lf 1134986279256612880) (lf 2483101701) (lf 2483101701)) (node (lf 12148121765) (lf 7084369463003828371480) (lf 12148121765) (lf 12148121765)) (node (lf 56630687899719) (lf 138552827412566) (lf 56630687899719) (lf 56630687899719)) (lf 16040943787)) (node (node (lf 9597722763) (lf 783720904101576748) (lf 9597722763) (lf 9597722763)) (node (lf 1062952877763674276) (lf 10469605404) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1728659) (lf 130851414065166) (lf 1728659) (lf 1728659)) (lf 16443547829)) (node (node (lf 10134659219) (lf 1080969474624847936) (lf 10134659219) (lf 10134659219)) (node (lf 134702591025301) (lf 6715425585324827770924) (lf 134702591025301) (lf 134702591025301)) (node (lf 14564270233) (lf 1622086) (lf 14564270233) (lf 14564270233)) (lf 3195157)) (node (node (lf 31337759301653) (lf 6715389541134645952528) (lf 31337759301653) (lf 31337759301653)) (node (lf 1564861) (lf 8264961099116549947444) (lf 1564861) (lf 1564861)) (lf 1990851) (lf 3457357))) (node (node (node (lf 13221666949) (lf 819744752580083736) (lf 13221666949) (lf 13221666949)) (node (lf 15503581351) (lf 131951596797976) (lf 15503581351) (lf 15503581351)) (node (lf 57730333745223) (lf 118756383326216) (lf 57730333745223) (lf 57730333745223)) (lf 139104396091565)) (node (node (lf 95118293049483) (lf 11544059948) (lf 95118293049483) (lf 95118293049483)) (node (lf 1071952929991475342) (lf 7895981169550786134046) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1098999269854691476) (lf 129752305074196) (lf 1098999269854691476) (lf 1098999269854691476)) (lf 7986815033)) (node (node (lf 99516339626131) (lf 123158389325900) (lf 99516339626131) (lf 99516339626131)) (node (lf 93694038668630720082395158) (lf 105564659515436) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 122060556353738) (lf 134155988795496) (lf 122060556353738) (lf 122060556353738)) (lf 3359007)) (node (node (lf 119307280507017) (lf 9297969740255699828752) (lf 119307280507017) (lf 119307280507017)) (node (lf 8389107757) (lf 138550545711156) (lf 8389107757) (lf 8389107757)) (lf 15638241445) (lf 3473761))) (node (node (node (lf 11208351879) (lf 13087473688) (lf 11208351879) (lf 11208351879)) (node (lf 15637880969) (lf 9297933718055750565916) (lf 15637880969) (lf 15637880969)) (node (lf 128107668906121) (lf 78074720927756) (lf 128107668906121) (lf 128107668906121)) (lf 16040943791)) (node (node (lf 87420906365067) (lf 11678277678) (lf 87420906365067) (lf 87420906365067)) (node (lf 1369155862459154448) (lf 7379517371482252951582) (lf 1369155862459154448) (lf 1369155862459154448)) (node (lf 122610110881943) (lf 91270471270436) (lf 122610110881943) (lf 122610110881943)) (lf 16980549853)) (node (node (lf 47830836387863) (lf 15033720928) (lf 47830836387863) (lf 47830836387863)) (node (lf 9076626847213796245654) (lf 138550008840236) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510338079) (lf 127555697705016) (lf 6510338079) (lf 6510338079)) (lf 3178801)) (node (node (lf 103914386137229) (lf 8855446040869469945872) (lf 103914386137229) (lf 103914386137229)) (node (lf 4228309039) (lf 131953610063926) (lf 4228309039) (lf 4228309039)) (lf 7986798631) (lf 3482023)))) (node (node (node (node (lf 1138823) (lf 783715955024183312) (lf 1138823) (lf 1138823)) (node (lf 352291) (lf 6420241640352802766872) (lf 352291) (lf 352291)) (node (lf 1630403) (lf 131954818023496) (lf 1630403) (lf 1630403)) (lf 15638257865)) (node (node (lf 9731907717) (lf 819744752982736926) (lf 9731907717) (lf 9731907717)) (node (lf 4094009381) (lf 100066027552796) (lf 4094009381) (lf 4094009381)) (node (lf 14966907023) (lf 129751768203276) (lf 14966907023) (lf 14966907023)) (lf 1108019665060905138)) (node (node (lf 1140973577) (lf 1080963977066709046) (lf 1140973577) (lf 1140973577)) (node (lf 93089501971846011145191444) (lf 123155906297886) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 53332287234073) (lf 1507384) (lf 53332287234073) (lf 53332287234073)) (lf 3449251)) (node (node (lf 100615985488007) (lf 702640711807500304) (lf 100615985488007) (lf 100615985488007)) (node (lf 12416639129) (lf 1080959575597350958) (lf 12416639129) (lf 12416639129)) (node (lf 1892581) (lf 127557845188696) (lf 1892581) (lf 1892581)) (lf 3522881))) (node (node (node (lf 4630618117) (lf 13087408144) (lf 4630618117) (lf 4630618117)) (node (lf 15369412773) (lf 105563317338136) (lf 15369412773) (lf 15369412773)) (node (lf 14430052551) (lf 138554572243056) (lf 14430052551) (lf 14430052551)) (lf 62129722662989)) (node (node (lf 13624270987) (lf 900827139401121836) (lf 13624270987) (lf 13624270987)) (node (lf 1062952877763625100) (lf 117658213859356) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 14564352197) (lf 118756785979406) (lf 14564352197) (lf 14564352197)) (lf 7986667575)) (node (node (lf 14161207443) (lf 12886237248) (lf 14161207443) (lf 14161207443)) (node (lf 9002857885867424759972) (lf 8855247897879028072492) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 761939) (lf 130855172161606) (lf 761939) (lf 761939)) (lf 3277079)) (node (node (lf 48932092846103) (lf 8855211853688846254096) (lf 48932092846103) (lf 48932092846103)) (node (lf 1564843) (lf 105565196386356) (lf 1564843) (lf 1564843)) (lf 7315726437) (lf 3424599))) (node (node (node (lf 2617319431) (lf 89620398833688) (lf 2617319431) (lf 2617319431)) (node (lf 100617059360903) (lf 7895918118056491204636) (lf 100617059360903) (lf 100617059360903)) (node (lf 48933166948361) (lf 7305658325498614562824) (lf 48933166948361) (lf 48933166948361)) (lf 1080994218402152620)) (node (node (lf 95118293049477) (lf 819750800632234030) (lf 95118293049477) (lf 95118293049477)) (node (lf 4362461229) (lf 94568603549726) (lf 4362461229) (lf 4362461229)) (node (lf 1761367) (lf 1228822) (lf 1761367) (lf 1761367)) (lf 7852466233)) (node (node (lf 99516339658901) (lf 138546787221571) (lf 99516339658901) (lf 99516339658901)) (node (lf 101717107957927) (lf 1008900880974053420) (lf 101717107957927) (lf 101717107957927)) (node (lf 6510321693) (lf 7969822193439333613606) (lf 6510321693) (lf 6510321693)) (lf 3178789)) (node (node (lf 119309428007049) (lf 100065222246416) (lf 119309428007049) (lf 119309428007049)) (node (lf 12953559197) (lf 9298023804341949300790) (lf 12953559197) (lf 12953559197)) (lf 16443547845) (lf 3162467))) (node (node (node (lf 13356032135) (lf 878297595318222876) (lf 13356032135) (lf 13356032135)) (node (lf 127555698213000) (lf 7084333436405832597532) (lf 127555698213000) (lf 127555698213000)) (node (lf 1044953874296258696) (lf 90169349013516) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 62129856946281)) (node (node (lf 96216999387271) (lf 864790095440904244) (lf 96216999387271) (lf 96216999387271)) (node (lf 7717969971) (lf 100066161770526) (lf 7717969971) (lf 7717969971)) (node (lf 135804116164807) (lf 1343524) (lf 135804116164807) (lf 135804116164807)) (lf 16980517089)) (node (node (lf 47830836371463) (lf 1135039060579942512) (lf 47830836371463) (lf 47830836371463)) (node (lf 35737953558581) (lf 98967723868206) (lf 35737953558581) (lf 35737953558581)) (node (lf 15101321375) (lf 8781623057767711047736) (lf 15101321375) (lf 15101321375)) (lf 3424565)) (node (node (lf 120958896808076) (lf 138548129792016) (lf 120958896808076) (lf 120958896808076)) (node (lf 12953575599) (lf 963875879145537600) (lf 12953575599) (lf 12953575599)) (lf 15638257863) (lf 3424633)))) (node (node (node (node (lf 1204363) (lf 864780748316999696) (lf 1204363) (lf 1204363)) (node (lf 1400995) (lf 8264925054926368129048) (lf 1400995) (lf 1400995)) (node (lf 97926681079912863791333380) (lf 1080987063388209228) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 16175145161)) (node (node (lf 13490004101) (lf 107212987531294) (lf 13490004101) (lf 13490004101)) (node (lf 59926403915789) (lf 8855301932278463594524) (lf 59926403915789) (lf 59926403915789)) (node (lf 122059348295822) (lf 82472901722126) (lf 122059348295822) (lf 122059348295822)) (lf 7852564533)) (node (node (lf 79724123619464) (lf 13087719478) (lf 79724123619464) (lf 79724123619464)) (node (lf 101716973740181) (lf 6641611587432091074604) (lf 101716973740181) (lf 101716973740181)) (node (lf 15101272279) (lf 130854232637496) (lf 15101272279) (lf 15101272279)) (lf 3178761)) (node (node (lf 6715326495144419672198) (lf 6346391609265000529936) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12953526425) (lf 8855401021365870575662) (lf 12953526425) (lf 12953526425)) (node (lf 1876131) (lf 129757942218856) (lf 1876131) (lf 1876131)) (lf 3293509))) (node (node (node (lf 9463472261) (lf 711652308504789016) (lf 9463472261) (lf 9463472261)) (node (lf 8412526040113556504708) (lf 963853888912982040) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15503909063) (lf 81372987424776) (lf 15503909063) (lf 15503909063)) (lf 68726792233005)) (node (node (lf 42333143965709) (lf 1008913530458210348) (lf 42333143965709) (lf 42333143965709)) (node (lf 7449468971) (lf 9298239962830412316700) (lf 7449468971) (lf 7449468971)) (node (lf 16443482329) (lf 1212436) (lf 16443482329) (lf 16443482329)) (lf 135805928259766)) (node (node (lf 29139004497941) (lf 1080973874818842696) (lf 29139004497941) (lf 29139004497941)) (node (lf 9002857885867424645268) (lf 819749695282135084) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 680011) (lf 1900648) (lf 680011) (lf 680011)) (lf 3490073)) (node (node (lf 10330428896601853558792) (lf 7084333429808762830864) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 4362575925) (lf 1135006070465986612) (lf 4362575925) (lf 4362575925)) (lf 7315693637) (lf 3211609))) (node (node (node (lf 2617434119) (lf 963877532842246168) (lf 2617434119) (lf 2617434119)) (node (lf 11208532105) (lf 86871887822876) (lf 11208532105) (lf 11208532105)) (node (lf 12101460469257547055112) (lf 108860778528776) (lf 12101460469257547055112) (lf 12101460469257547055112)) (lf 1957999)) (node (node (lf 774704907479523466) (lf 95662612267043) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 7583834159) (lf 8855220868584682405918) (lf 7583834159) (lf 7583834159)) (node (lf 65426780905495) (lf 6789140491931134230550) (lf 65426780905495) (lf 65426780905495)) (lf 1693418338057388088)) (node (node (lf 12147957909) (lf 1597516) (lf 12147957909) (lf 12147957909)) (node (lf 135802505339063) (lf 8855401020266358947884) (lf 135802505339063) (lf 135802505339063)) (node (lf 1843421) (lf 118758396592166) (lf 1843421) (lf 1843421)) (lf 3162407)) (node (node (lf 7969822186296669536392) (lf 105562780467216) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 16980091061) (lf 963870381587398710) (lf 16980091061) (lf 16980091061)) (lf 1892455) (lf 3359083))) (node (node (node (lf 40133852274697) (lf 900809546141335580) (lf 40133852274697) (lf 40133852274697)) (node (lf 7181033515) (lf 8855220867485170778140) (lf 7181033515) (lf 7181033515)) (node (lf 1925323) (lf 108861046964236) (lf 1925323) (lf 1925323)) (lf 1657386792662171752)) (node (node (lf 11745239183) (lf 963869287243235380) (lf 11745239183) (lf 11745239183)) (node (lf 16308936883) (lf 105563719991326) (lf 16308936883) (lf 16308936883)) (node (lf 9076798002144061571222) (lf 135250937036836) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 16913400032)) (node (node (lf 87421443301523) (lf 16912769148) (lf 87421443301523) (lf 87421443301523)) (node (lf 4362543159) (lf 100067235512366) (lf 4362543159) (lf 4362543159)) (node (lf 1843297) (lf 129755526299716) (lf 1843297) (lf 1843297)) (lf 3506487)) (node (node (lf 1288081172555022350) (lf 702645109854011416) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 12819226783) (lf 8265105220901695832128) (lf 12819226783) (lf 12819226783)) (lf 16040911015) (lf 3187075))))) (node (node (node (node (node (lf 155659) (lf 3441021) (lf 155659) (lf 155659)) (node (lf 104464276177038) (lf 6346391613663047041048) (lf 104464276177038) (lf 104464276177038)) (node (lf 12953559225) (lf 123158187999296) (lf 12953559225) (lf 12953559225)) (lf 7584161895)) (node (node (lf 84122371432583) (lf 1080953531236483100) (lf 84122371432583) (lf 84122371432583)) (node (lf 15772016811) (lf 8855247889082935050268) (lf 15772016811) (lf 15772016811)) (node (lf 12249124496039062568972) (lf 134149814779916) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 132507124990184)) (node (node (lf 10671480967) (lf 12080144436) (lf 10671480967) (lf 10671480967)) (node (lf 1482805) (lf 1080950779504328734) (lf 1482805) (lf 1482805)) (node (lf 53332287348809) (lf 118758396592166) (lf 53332287348809) (lf 53332287348809)) (lf 3162371)) (node (node (lf 118208171548823) (lf 7379382255796850196496) (lf 118208171548823) (lf 118208171548823)) (node (lf 4362543129) (lf 8855301942174068244526) (lf 4362543129) (lf 4362543129)) (node (lf 193520556818520) (lf 9076870048736472842308) (lf 193520556818520) (lf 193520556818520)) (lf 3440955))) (node (node (node (lf 7158066364012550996100) (lf 1080953530431176720) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10773348923200854310916) (lf 810731500911099928) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 125907571875973) (lf 9298167937122211463254) (lf 125907571875973) (lf 125907571875973)) (lf 15906726091)) (node (node (lf 7379382255801213173892) (lf 10603749406) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 130303739076749) (lf 1008892084881031196) (lf 130303739076749) (lf 130303739076749)) (node (lf 1728595) (lf 118756785979406) (lf 1728595) (lf 1728595)) (lf 16980549861)) (node (node (lf 9731932296) (lf 1008911880586788928) (lf 9731932296) (lf 9731932296)) (node (lf 103916265447573) (lf 8264925065921484406828) (lf 103916265447573) (lf 103916265447573)) (node (lf 119311441666201) (lf 127556503011396) (lf 119311441666201) (lf 119311441666201)) (lf 3244303)) (node (node (lf 7896026205551422750854) (lf 86871082516496) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 516139) (lf 131953073193006) (lf 516139) (lf 516139)) (node (lf 1990891) (lf 134156257230956) (lf 1990891) (lf 1990891)) (lf 3539273))) (node (node (node (lf 11074117765) (lf 810737553325326360) (lf 11074117765) (lf 11074117765)) (node (lf 10847144912192639614982) (lf 117657945423896) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 48933166964805) (lf 107761266884616) (lf 48933166964805) (lf 48933166964805)) (lf 139104127639725)) (node (node (lf 81000834017446539126980612) (lf 1135001672419401772) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 131403384938639) (lf 6715389548831227346974) (lf 131403384938639) (lf 131403384938639)) (node (lf 16443285653) (lf 91269397528596) (lf 16443285653) (lf 16443285653)) (lf 7986913369)) (node (node (lf 86321931657363) (lf 117660831105100) (lf 86321931657363) (lf 86321931657363)) (node (lf 65424767508503) (lf 8265006130714777223212) (lf 65424767508503) (lf 65424767508503)) (node (lf 1827027) (lf 127557845188696) (lf 1827027) (lf 1827027)) (lf 3473693)) (node (node (lf 10330573028832560971784) (lf 9297942718657935556624) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 4094074909) (lf 123157382692916) (lf 4094074909) (lf 4094074909)) (lf 15906709733) (lf 3375457))) (node (node (node (lf 11208302727) (lf 10200834072) (lf 11208302727) (lf 11208302727)) (node (lf 12416491657) (lf 774704902915325980) (lf 12416491657) (lf 12416491657)) (node (lf 119310502125705) (lf 134149546344456) (lf 119310502125705) (lf 119310502125705)) (lf 16175194343)) (node (node (lf 25840603750411) (lf 1080959579020197934) (lf 25840603750411) (lf 25840603750411)) (node (lf 7583834129) (lf 8855247890182446678046) (lf 7583834129) (lf 7583834129)) (node (lf 119311441748167) (lf 129752439291926) (lf 119311441748167) (lf 119311441748167)) (lf 1711436585126035516)) (node (node (lf 6641530511650192507012) (lf 14362894422) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 7010591510958326464662) (lf 123156845821996) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16980353181) (lf 108863999754296) (lf 16980353181) (lf 16980353181)) (lf 3326247)) (node (node (lf 1279072873654419468) (lf 9664299024) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 4362592311) (lf 8855401025763917086774) (lf 4362592311) (lf 4362592311)) (lf 7449927751) (lf 3285391)))) (node (node (node (node (lf 1204357) (lf 3383707) (lf 1204357) (lf 1204357)) (node (lf 999903581552427150) (lf 8264852997332330070040) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 614467) (lf 13422395464) (lf 614467) (lf 614467)) (lf 13282160193960349040712)) (node (node (lf 110511187370119) (lf 10469531676) (lf 110511187370119) (lf 110511187370119)) (node (lf 3020251149) (lf 819740899189112860) (lf 3020251149) (lf 3020251149)) (node (lf 16040681671) (lf 108861046964236) (lf 16040681671) (lf 16040681671)) (lf 16443662515)) (node (node (lf 1187857) (lf 100060658843683) (lf 1187857) (lf 1187857)) (node (lf 31339638464533) (lf 8855401012569777553438) (lf 31339638464533) (lf 31339638464533)) (node (lf 48934106505241) (lf 134151559610406) (lf 48934106505241) (lf 48934106505241)) (lf 3260675)) (node (node (lf 100615985488019) (lf 5829873768000938803216) (lf 100615985488019) (lf 100615985488019)) (node (lf 101717107974297) (lf 109962840309806) (lf 101717107974297) (lf 101717107974297)) (node (lf 123709958095064) (lf 130855172161606) (lf 123709958095064) (lf 123709958095064)) (lf 3408193))) (node (node (node (lf 4630585349) (lf 9663963152) (lf 4630585349) (lf 4630585349)) (node (lf 11611185285) (lf 8264961083723387158552) (lf 11611185285) (lf 11611185285)) (node (lf 12027736542807803314182) (lf 9298240000213807661152) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 1071986469458493610)) (node (node (lf 11476770955) (lf 810742494416699427) (lf 11476770955) (lf 11476770955)) (node (lf 1062944631225090188) (lf 8265105201110486532124) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16309215443) (lf 134149948997646) (lf 16309215443) (lf 16309215443)) (lf 1135041812513980596)) (node (node (lf 12013707411) (lf 1135012667535654947) (lf 12013707411) (lf 12013707411)) (node (lf 134702859460757) (lf 7084360466799689891884) (lf 134702859460757) (lf 134702859460757)) (node (lf 123709622395033) (lf 118760544075846) (lf 123709622395033) (lf 123709622395033)) (lf 3277077)) (node (node (lf 48929945346069) (lf 7084324422609508073488) (lf 48929945346069) (lf 48929945346069)) (node (lf 1548467) (lf 100067638165556) (lf 1548467) (lf 1548467)) (lf 1990819) (lf 3490125))) (node (node (node (lf 13221798021) (lf 864780748853870616) (lf 13221798021) (lf 13221798021)) (node (lf 12282290311) (lf 138548666662936) (lf 12282290311) (lf 12282290311)) (node (lf 48933166964745) (lf 127552476479496) (lf 48933166964745) (lf 48933166964745)) (lf 139104127590573)) (node (node (lf 86321394720901) (lf 11543273516) (lf 86321394720901) (lf 86321394720901)) (node (lf 1071961176664260750) (lf 8264916051025648255006) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1098997070428668052) (lf 91269531746326) (lf 1098997070428668052) (lf 1098997070428668052)) (lf 7986683961)) (node (node (lf 10537312403) (lf 131952334995532) (lf 10537312403) (lf 10537312403)) (node (lf 93696104730989123407855638) (lf 900814488574951468) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1810525) (lf 134156257230956) (lf 1810525) (lf 1810525)) (lf 3408159)) (node (node (lf 101715094446217) (lf 98965710602256) (lf 101715094446217) (lf 101715094446217)) (node (lf 8389107741) (lf 864791189114060854) (lf 8389107741) (lf 8389107741)) (lf 16443613413) (lf 3490145))) (node (node (node (lf 13355835527) (lf 711654507528044572) (lf 13355835527) (lf 13355835527)) (node (lf 101166211170440) (lf 94568469331996) (lf 101166211170440) (lf 101166211170440)) (node (lf 1044953874296258756) (lf 81373255860236) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 16040911023)) (node (node (lf 96216999387275) (lf 11677491246) (lf 96216999387275) (lf 96216999387275)) (node (lf 1369155863667114000) (lf 819741998700740638) (lf 1369155863667114000) (lf 1369155863667114000)) (node (lf 135804250415303) (lf 101166076067876) (lf 135804250415303) (lf 135804250415303)) (lf 16980484317)) (node (node (lf 47832447000599) (lf 15033172035) (lf 47832447000599) (lf 47832447000599)) (node (lf 9076653869361651826838) (lf 7896017207143898185774) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6376054815) (lf 129754720993336) (lf 6376054815) (lf 6376054815)) (lf 3211569)) (node (node (lf 103364630315148) (lf 123154966773776) (lf 103364630315148) (lf 103364630315148)) (node (lf 4228309023) (lf 138550679928886) (lf 4228309023) (lf 4228309023)) (lf 6912794663) (lf 3178869)))) (node (node (node (node (lf 1204359) (lf 810737552788455440) (lf 1204359) (lf 1204359)) (node (lf 417827) (lf 7895981166252251250712) (lf 417827) (lf 417827)) (node (lf 1663171) (lf 138551887888456) (lf 1663171) (lf 1663171)) (lf 132506789388489)) (node (node (lf 110510650499205) (lf 864780749256523806) (lf 110510650499205) (lf 110510650499205)) (node (lf 3020201997) (lf 864776895462899740) (lf 3020201997) (lf 3020201997)) (node (lf 16040648847) (lf 130851279847436) (lf 16040648847) (lf 16040648847)) (lf 2007157)) (node (node (lf 1140957193) (lf 1135007172595253302) (lf 1140957193) (lf 1140957193)) (node (lf 93091568025198314593337380) (lf 9298239963929923944478) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6510288921) (lf 118759604551736) (lf 6510288921) (lf 6510288921)) (lf 3482023)) (node (node (lf 118208171532423) (lf 8264843985735028801552) (lf 118208171532423) (lf 118208171532423)) (node (lf 12953526453) (lf 1135002771931103278) (lf 12953526453) (lf 12953526453)) (node (lf 1925349) (lf 129756868477016) (lf 1925349) (lf 1925349)) (lf 3547567))) (node (node (node (lf 2483200005) (lf 734172511369134104) (lf 2483200005) (lf 2483200005)) (node (lf 99517413499013) (lf 900803493458673688) (lf 99517413499013) (lf 99517413499013)) (node (lf 15503794375) (lf 76974940848136) (lf 15503794375) (lf 15503794375)) (lf 68727060930637)) (node (node (lf 909820592747806859) (lf 107213927055404) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 1433647) (lf 8855446047466539712540) (lf 1433647) (lf 1433647)) (node (lf 16443449555) (lf 130851414065166) (lf 16443449555) (lf 16443449555)) (lf 135805995245751)) (node (node (lf 945853788350218387) (lf 12885450816) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 9002857885867424759956) (lf 9297969755648862617644) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 761931) (lf 134153707094086) (lf 761931) (lf 761931)) (lf 3375385)) (node (node (lf 31337759285257) (lf 9297933711458680799248) (lf 31337759285257) (lf 31337759285257)) (node (lf 1466539) (lf 109963242962996) (lf 1466539) (lf 1466539)) (lf 7852597349) (lf 3490135))) (node (node (node (lf 4764803079) (lf 83567984533528) (lf 4764803079) (lf 4764803079)) (node (lf 127005875364007) (lf 8264852999531353325596) (lf 127005875364007) (lf 127005875364007)) (node (lf 57729259970569) (lf 91268592222216) (lf 57729259970569) (lf 57729259970569)) (lf 1135039063399415980)) (node (node (lf 6346382602072256233604) (lf 864786790262095907) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3154485265) (lf 6641611579735509680158) (lf 3154485265) (lf 3154485265)) (node (lf 65426915254343) (lf 118757322850326) (lf 65426915254343) (lf 65426915254343)) (lf 7047159865)) (node (node (lf 10537345173) (lf 138551552344140) (lf 10537345173) (lf 10537345173)) (node (lf 101717107957911) (lf 1135001672419475500) (lf 101717107957911) (lf 101717107957911)) (node (lf 8389369933) (lf 107763280150566) (lf 8389369933) (lf 8389369933)) (lf 3195173)) (node (node (lf 828746454143238280) (lf 864770298393133072) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 16980123837) (lf 105565330604086) (lf 16980123837) (lf 16980123837)) (lf 16443547813) (lf 3342691))) (node (node (node (lf 1122313) (lf 810737553593761820) (lf 1122313) (lf 1122313)) (node (lf 127555698196616) (lf 783712102170083356) (lf 127555698196616) (lf 127555698196616)) (node (lf 1044953874296242312) (lf 91268860657676) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 7584211053)) (node (node (lf 9731956871) (lf 878307492533633076) (lf 9731956871) (lf 9731956871)) (node (lf 92487031301390908245950482) (lf 864777994974527518) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 135804116066455) (lf 129753378816036) (lf 135804116066455) (lf 135804116066455)) (lf 16980517057)) (node (node (lf 47832447049751) (lf 16107462768) (lf 47832447049751) (lf 47832447049751)) (node (lf 31339772813337) (lf 7084369475098456277038) (lf 31339772813337) (lf 31339772813337)) (node (lf 1827031) (lf 108864805060676) (lf 1827031) (lf 1827031)) (lf 3359031)) (node (node (lf 990895282651824268) (lf 5829873772398985314328) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 12953575583) (lf 1008911876090331200) (lf 12953575583) (lf 12953575583)) (lf 15638257831) (lf 3449251)))) (node (node (node (node (lf 1335435) (lf 89619861962768) (lf 1335435) (lf 1335435)) (node (lf 1466531) (lf 9297942723055982067736) (lf 1466531) (lf 1466531)) (node (lf 11953940559313576148996) (lf 1135030259721961548) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 1080992019110461640)) (node (node (lf 10268844169) (lf 1008893184392585246) (lf 10268844169) (lf 10268844169)) (node (lf 90673421238057828838834188) (lf 9298023790048298139676) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 130855441318030) (lf 91268994875406) (lf 130855441318030) (lf 130855441318030)) (lf 13724936101522781798452)) (node (node (lf 79724123619464) (lf 900825489529700416) (lf 79724123619464) (lf 79724123619464)) (node (lf 134702591025331) (lf 6715398563727063498796) (lf 134702591025331) (lf 134702591025331)) (node (lf 14564384969) (lf 134152767569976) (lf 14564384969) (lf 14564384969)) (lf 3211529)) (node (node (lf 7895918115861830975622) (lf 6420178585559972954128) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 864792845495992472) (lf 117659421818926) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1925351) (lf 130857453863016) (lf 1925351) (lf 1925351)) (lf 3162439))) (node (node (node (lf 10000343173) (lf 774708756306296856) (lf 10000343173) (lf 10000343173)) (node (lf 1368103) (lf 1134990677303197720) (lf 1368103) (lf 1368103)) (node (lf 14430036103) (lf 6124994647185017716744) (lf 14430036103) (lf 14430036103)) (lf 110016824881924623630630956)) (node (node (lf 42334217707533) (lf 1080958479508570156) (lf 42334217707533) (lf 42334217707533)) (node (lf 3154436111) (lf 131951865233436) (lf 3154436111) (lf 3154436111)) (node (lf 14832836757) (lf 118757188632596) (lf 14832836757) (lf 14832836757)) (lf 135805928128694)) (node (node (lf 29138736029701) (lf 1135017070347386952) (lf 29138736029701) (lf 29138736029701)) (node (lf 1499191) (lf 9297978762848117375020) (lf 1499191) (lf 1499191)) (node (lf 1558297154291384394) (lf 1933420) (lf 1558297154291384394) (lf 1558297154291384394)) (lf 3522841)) (node (node (lf 10330573011789929414664) (lf 783705505100316688) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 4362575917) (lf 12080218164) (lf 4362575917) (lf 4362575917)) (lf 7315693605) (lf 3359067))) (node (node (node (lf 4764917767) (lf 1080953530968047640) (lf 4764917767) (lf 4764917767)) (node (lf 15637733541) (lf 6420241642551826022428) (lf 15637733541) (lf 15637733541)) (node (lf 119310502125765) (lf 118756383326216) (lf 119310502125765) (lf 119310502125765)) (lf 62129856929839)) (node (node (lf 774704907278172292) (lf 95668450983982) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 7583686673) (lf 9297942726354516951070) (lf 7583686673) (lf 7583686673)) (node (lf 103366625961301253300994070) (lf 6789149499130388987926) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 1693417238545760312)) (node (node (lf 99516339626117) (lf 1008923975214694486) (lf 99516339626117) (lf 99516339626117)) (node (lf 101717107859607) (lf 9298122878036193493036) (lf 101717107859607) (lf 101717107859607)) (node (lf 16980386013) (lf 129753513033766) (lf 16980386013) (lf 16980386013)) (lf 3211559)) (node (node (lf 972878684850667656) (lf 109960827043856) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 12684992669) (lf 1008906378532192310) (lf 12684992669) (lf 12684992669)) (lf 7449944167) (lf 3391851))) (node (node (node (lf 9739988966106397196292) (lf 900827138327379996) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11745468587) (lf 9297942725255005323292) (lf 11745468587) (lf 11745468587)) (node (lf 1663115) (lf 1146892) (lf 1663115) (lf 1663115)) (lf 132507192107241)) (node (node (lf 96217938911371) (lf 1008905283517022260) (lf 96217938911371) (lf 96217938911371)) (node (lf 12282388627) (lf 7896107270340352737310) (lf 12282388627) (lf 12282388627)) (node (lf 9076770979996205891734) (lf 101166210285606) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 16913400000)) (node (node (lf 100615582834835) (lf 16912449603) (lf 100615582834835) (lf 100615582834835)) (node (lf 3825655833) (lf 7379562416274619760686) (lf 3825655833) (lf 3825655833)) (node (lf 1585320401457348696) (lf 130855037943876) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3522871)) (node (node (lf 1288081174635470870) (lf 7895909108658213191704) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 864796144030826654) (lf 8855401031261475225664) (lf 864796144030826654) (lf 864796144030826654)) (lf 16577781959) (lf 3219847))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3473789) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 122056462221454) (lf 6641539518842936737816) (lf 122056462221454) (lf 122056462221454)) (node (lf 106115624304824) (lf 9298239982621621616704) (lf 106115624304824) (lf 106115624304824)) (lf 7584161893)) (node (node (lf 9731907719) (lf 1080971123422527516) (lf 9731907719) (lf 9731907719)) (node (lf 8633859947400709554314) (lf 9297969746852769595420) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12249124504285601153036) (lf 9002749775282748817420) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 7986913395)) (node (node (lf 11745222791) (lf 13087703092) (lf 11745222791) (lf 11745222791)) (node (lf 31339638579221) (lf 1134993975838081054) (lf 31339638579221) (lf 31339638579221)) (node (lf 6510288983) (lf 127554489745446) (lf 6510288983) (lf 6510288983)) (lf 3187075)) (node (node (lf 100615582834823) (lf 7895891089861657165840) (lf 100615582834823) (lf 100615582834823)) (node (lf 11511056563710617616408) (lf 9298023799943902789678) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 193520556802136) (lf 118760544075846) (lf 193520556802136) (lf 193520556802136)) (lf 3522875))) (node (node (node (lf 1089541) (lf 1080971122617221136) (lf 1089541) (lf 1089541)) (node (lf 10773348927598900822020) (lf 8264952076524132401176) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1026930679425286276) (lf 123159664394326) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 15906726059)) (node (node (lf 1138699) (lf 13087522846) (lf 1138699) (lf 1138699)) (node (lf 130304812884109) (lf 1080949679992700956) (lf 130304812884109) (lf 130304812884109)) (node (lf 1761491) (lf 127552879132686) (lf 1761491) (lf 1761491)) (lf 139104664461493)) (node (node (lf 1543675923) (lf 1008911876090257472) (lf 1543675923) (lf 1543675923)) (node (lf 101716973625493) (lf 8855220876281263800364) (lf 101716973625493) (lf 101716973625493)) (node (lf 15101272265) (lf 129755526299716) (lf 15101272265) (lf 15101272265)) (lf 3457297)) (node (node (lf 1253401) (lf 6420241635954756255760) (lf 1253401) (lf 1253401)) (node (lf 417835) (lf 138550143057966) (lf 417835) (lf 417835)) (node (lf 1925315) (lf 135255903092846) (lf 1925315) (lf 1925315)) (lf 3375437))) (node (node (node (lf 13221601413) (lf 810731500307120152) (lf 13221601413) (lf 13221601413)) (node (lf 12282355879) (lf 9298167903037351002136) (lf 12282355879) (lf 12282355879)) (node (lf 57729259987013) (lf 108860778528776) (lf 57729259987013) (lf 57729259987013)) (lf 139104396091621)) (node (node (lf 86321394720907) (lf 1135014320024813612) (lf 86321394720907) (lf 86321394720907)) (node (lf 855780147877691534) (lf 7084324430306089467934) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1098999269854691524) (lf 107762072190996) (lf 1098999269854691524) (lf 1098999269854691524)) (lf 7986913337)) (node (node (lf 99516071190675) (lf 123156241842252) (lf 99516071190675) (lf 99516071190675)) (node (lf 65424633258023) (lf 8855301941074556616748) (lf 65424633258023) (lf 65424633258023)) (node (lf 1827019) (lf 134154915053656) (lf 1827019) (lf 1827019)) (lf 3490077)) (node (node (lf 84122774184073) (lf 95667175669776) (lf 84122774184073) (lf 84122774184073)) (node (lf 8389107765) (lf 9298239976024551850036) (lf 8389107765) (lf 8389107765)) (lf 16443580645) (lf 3408225))) (node (node (node (lf 13355786375) (lf 10939990040) (lf 13355786375) (lf 13355786375)) (node (lf 15637880997) (lf 7895981168451274506268) (lf 15637880997) (lf 15637880997)) (node (lf 128106595147913) (lf 135249057988616) (lf 128106595147913) (lf 128106595147913)) (lf 132507192058031)) (node (node (lf 25840603750407) (lf 1135002774548742190) (lf 25840603750407) (lf 25840603750407)) (node (lf 1369129474180087824) (lf 9297969747952281223198) (lf 1369129474180087824) (lf 1369129474180087824)) (node (lf 119311441748119) (lf 134150485868566) (lf 119311441748119) (lf 119311441748119)) (lf 14020088509751603462204)) (node (node (lf 1237015) (lf 1135030262339436640) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651925158) (lf 9298239971626505338924) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1826911) (lf 7969885253729721565240) (lf 1826911) (lf 1826911)) (lf 3391789)) (node (node (lf 1279072875734867988) (lf 8855401004873196158992) (lf 1279072875734867988) (lf 1279072875734867988)) (node (lf 4362592303) (lf 117659958689846) (lf 4362592303) (lf 4362592303)) (lf 7449927719) (lf 3441009)))) (node (node (node (node (lf 1335429) (lf 734173610343907344) (lf 1335429) (lf 1335429)) (node (lf 303139) (lf 9297870665461944008728) (lf 303139) (lf 303139)) (node (lf 680003) (lf 117661166649416) (lf 680003) (lf 680003)) (lf 132506789404873)) (node (node (lf 13490004103) (lf 13087506460) (lf 13490004103) (lf 13490004103)) (node (lf 7315234859) (lf 8264961085922410414108) (lf 7315234859) (lf 7315234859)) (node (lf 13624729743) (lf 118756651761676) (lf 13624729743) (lf 13624729743)) (lf 16577880243)) (node (node (lf 9346855575561) (lf 100066497495094) (lf 9346855575561) (lf 9346855575561)) (node (lf 64325255864357) (lf 117658348077086) (lf 64325255864357) (lf 64325255864357)) (node (lf 5973401625) (lf 107764488110136) (lf 5973401625) (lf 5973401625)) (lf 3326211)) (node (node (lf 118208171532435) (lf 6641530507245635469328) (lf 118208171532435) (lf 118208171532435)) (node (lf 12953526455) (lf 963865983540887598) (lf 12953526455) (lf 12953526455)) (node (lf 843877) (lf 134153707094086) (lf 843877) (lf 843877)) (lf 3440961))) (node (node (node (lf 1409392645) (lf 10939924496) (lf 1409392645) (lf 1409392645)) (node (lf 15369347237) (lf 100065759117336) (lf 15369347237) (lf 15369347237)) (node (lf 98531217821732469624815622) (lf 131956428636256) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 1941613)) (node (node (lf 13624254603) (lf 810742501865848876) (lf 13624254603) (lf 13624254603)) (node (lf 1062952877763674252) (lf 8855401011470265925660) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 14430134419) (lf 135249460641806) (lf 14430134419) (lf 14430134419)) (lf 2023543)) (node (node (lf 14161191059) (lf 1135012670153392192) (lf 14161191059) (lf 14161191059)) (node (lf 134702322458773) (lf 810742496027377708) (lf 134702322458773) (lf 134702322458773)) (node (lf 1008925627905540248) (lf 127556637229126) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3162391)) (node (node (lf 31337759301641) (lf 774698305845559312) (lf 31337759301641) (lf 31337759301641)) (node (lf 1548459) (lf 864790089602433076) (lf 1548459) (lf 1548459)) (lf 8929278100447367282850) (lf 3359063))) (node (node (node (lf 1006706695) (lf 878307490654584856) (lf 1006706695) (lf 1006706695)) (node (lf 15503646887) (lf 6641539521041959993372) (lf 15503646887) (lf 15503646887)) (node (lf 57729259986953) (lf 129751499767816) (lf 57729259986953) (lf 57729259986953)) (lf 1135039063399416036)) (node (node (lf 95117487743109) (lf 13087637548) (lf 95117487743109) (lf 95117487743109)) (node (lf 1071961176664227982) (lf 8855211861385427648542) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1098999269451923604) (lf 101165136543766) (lf 1098999269451923604) (lf 1098999269451923604)) (lf 7852597337)) (node (node (lf 12147925139) (lf 131954482479180) (lf 12147925139) (lf 12147925139)) (node (lf 93696104703966975552176150) (lf 109962706092076) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 6510321741) (lf 135255768875116) (lf 6510321741) (lf 6510321741)) (lf 3440927)) (node (node (lf 119307280490633) (lf 8855256889685120040976) (lf 119307280490633) (lf 119307280490633)) (node (lf 12953559221) (lf 8265006136212335362102) (lf 12953559221) (lf 12953559221)) (lf 15906676933) (lf 3514795))) (node (node (node (lf 11208417415) (lf 774708756574732316) (lf 11208417415) (lf 11208417415)) (node (lf 127555698213028) (lf 6641611578635998052380) (lf 127555698213028) (lf 127555698213028)) (node (lf 972888033719779464) (lf 7231790286609372577804) (lf 972888033719779464) (lf 972888033719779464)) (lf 1080995317913796782)) (node (node (lf 9731956875) (lf 13087653934) (lf 9731956875) (lf 9731956875)) (node (lf 1466419) (lf 8264961087021922041886) (lf 1466419) (lf 1466419)) (node (lf 119311441649815) (lf 107763145932836) (lf 119311441649815) (lf 119311441649815)) (lf 16980484285)) (node (node (lf 30238650327059) (lf 15033983072) (lf 30238650327059) (lf 30238650327059)) (node (lf 9076653868811560468630) (lf 8264952088618760306734) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101321431) (lf 134152767569976) (lf 15101321431) (lf 15101321431)) (lf 3195187)) (node (node (lf 120956816359564) (lf 9298239956233342550032) (lf 120956816359564) (lf 120956816359564)) (node (lf 4228243487) (lf 8265042170506912530496) (lf 4228243487) (lf 4228243487)) (lf 16040927463) (lf 3252619)))) (node (node (node (node (lf 1335431) (lf 819734300642795536) (lf 1335431) (lf 1335431)) (node (lf 1351843) (lf 9297933715856727310360) (lf 1351843) (lf 1351843)) (node (lf 1728707) (lf 1135024762163740748) (lf 1728707) (lf 1728707)) (lf 16175145189)) (node (node (lf 10268778629) (lf 900806791725080606) (lf 10268778629) (lf 10268778629)) (node (lf 7315234853) (lf 7896071240443822080028) (lf 7315234853) (lf 7315234853)) (node (lf 16040845455) (lf 135249326424076) (lf 16040845455) (lf 16040845455)) (lf 7852679221)) (node (node (lf 1224988445433233416) (lf 12215148598) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 93091568025198314593337364) (lf 131951999451166) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5973286937) (lf 127555697705016) (lf 5973286937) (lf 5973286937)) (lf 3514795)) (node (node (lf 118209782210711) (lf 9297861653864642740240) (lf 118209782210711) (lf 118209782210711)) (node (lf 106115288703129) (lf 11677564974) (lf 106115288703129) (lf 106115288703129)) (node (lf 1990885) (lf 130856380121176) (lf 1990885) (lf 1990885)) (lf 3178821))) (node (node (node (lf 4630683653) (lf 878287699444989976) (lf 4630683653) (lf 4630683653)) (node (lf 125906229502117) (lf 7896107267041817853976) (lf 125906229502117) (lf 125906229502117)) (node (lf 13490512007) (lf 76974940848136) (lf 13490512007) (lf 13490512007)) (lf 68727060930605)) (node (node (lf 1155085) (lf 1008900885470511148) (lf 1155085) (lf 1155085)) (node (lf 3154468903) (lf 9298167905236374257692) (lf 3154468903) (lf 3154468903)) (node (lf 14564352149) (lf 90169885884436) (lf 14564352149) (lf 14564352149)) (lf 135805189939383)) (node (node (lf 1220629) (lf 13087801408) (lf 1220629) (lf 1220629)) (node (lf 9002839869819446395028) (lf 98967589650476) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 778323) (lf 135253218738246) (lf 778323) (lf 778323)) (lf 3408153)) (node (node (lf 48932092846101) (lf 94567664025616) (lf 48932092846101) (lf 48932092846101)) (node (lf 104466222563498) (lf 1008905279020564532) (lf 104466222563498) (lf 104466222563498)) (lf 7047258181) (lf 3539287))) (node (node (node (lf 1543626759) (lf 107212584878104) (lf 1543626759) (lf 1543626759)) (node (lf 8486322024707295297670) (lf 8855148809891132719132) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57730333745161) (lf 101164197019656) (lf 57730333745161) (lf 57730333745161)) (lf 1135037413930598572)) (node (node (lf 702640716170477700) (lf 864786796906020910) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 7583686701) (lf 7895990176750040891422) (lf 7583686701) (lf 7583686701)) (node (lf 48934106488855) (lf 130851950936086) (lf 48934106488855) (lf 48934106488855)) (lf 1693418338862825560)) (node (node (lf 99516071190661) (lf 1335372) (lf 99516071190661) (lf 99516071190661)) (node (lf 135802102669491) (lf 11543347244) (lf 135802102669491) (lf 135802102669491)) (node (lf 6241755165) (lf 9076680881059448520742) (lf 6241755165) (lf 6241755165)) (lf 3260709)) (node (node (lf 972861642219094152) (lf 8265006115321614434320) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12685058221) (lf 7896107283534492270646) (lf 12685058221) (lf 12685058221)) (lf 15369543845) (lf 3178857))) (node (node (node (lf 13745036271623) (lf 819740898585133084) (lf 13745036271623) (lf 13745036271623)) (node (lf 1400875) (lf 7895990175650529263644) (lf 1400875) (lf 1400875)) (node (lf 1663051) (lf 101164465455116) (lf 1663051) (lf 1663051)) (lf 7584211049)) (node (node (lf 96217938927759) (lf 98966985867316) (lf 96217938927759) (lf 96217938927759)) (node (lf 12282405043) (lf 8265006123018195828766) (lf 12282405043) (lf 12282405043)) (node (lf 9076798002144061571270) (lf 130852890460196) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 16980385985)) (node (node (lf 84023517438318590189256710) (lf 16107044931) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 3825655861) (lf 819750794793762862) (lf 3825655861) (lf 3825655861)) (node (lf 14967038111) (lf 118760409858116) (lf 14967038111) (lf 14967038111)) (lf 3408183)) (node (node (lf 1302559) (lf 6346382606463792283672) (lf 1302559) (lf 1302559)) (node (lf 12819292335) (lf 1135012667535753280) (lf 12819292335) (lf 12819292335)) (lf 16577847527) (lf 3506553)))) (node (node (node (node (lf 1597579) (lf 107212048007184) (lf 1597579) (lf 1597579)) (node (lf 1351717) (lf 95667712540696) (lf 1351717) (lf 1351717)) (node (lf 11953940561512599404548) (lf 15033172044) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 7449976939)) (node (node (lf 110511187435657) (lf 1080953531370700830) (lf 110511187435657) (lf 110511187435657)) (node (lf 130303739125925) (lf 105563585773596) (lf 130303739125925) (lf 130303739125925)) (node (lf 130856783528078) (lf 101164599672846) (lf 130856783528078) (lf 130856783528078)) (lf 16980549875)) (node (node (lf 79724123619464) (lf 107215269232704) (lf 79724123619464) (lf 79724123619464)) (node (lf 134702322573477) (lf 7084333445201925619756) (lf 134702322573477) (lf 134702322573477)) (node (lf 14564384921) (lf 108864805060676) (lf 14564384921) (lf 14564384921)) (lf 3293449)) (node (node (lf 7896026205551489900690) (lf 6641539514444890226704) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 516157) (lf 8855446057362144362542) (lf 516157) (lf 516157)) (node (lf 1990887) (lf 134155988795496) (lf 1990887) (lf 1990887)) (lf 3293511))) (node (node (node (lf 11074084997) (lf 774702703288090648) (lf 11074084997) (lf 11074084997)) (node (lf 10846928735012479320070) (lf 10201169944) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 15503777927) (lf 7305586267904576503816) (lf 15503777927) (lf 15503777927)) (lf 110016382146554406048989228)) (node (node (lf 24740957888517) (lf 1080971124496269356) (lf 24740957888517) (lf 24740957888517)) (node (lf 7449468967) (lf 138548935098396) (lf 7449468967) (lf 7449468967)) (node (lf 16443449541) (lf 127553281785876) (lf 16443449541) (lf 16443449541)) (lf 1112522164304265398)) (node (node (lf 29139004465157) (lf 13423108168) (lf 29139004465157) (lf 29139004465157)) (node (lf 31339772796951) (lf 100067101294636) (lf 31339772796951) (lf 31339772796951)) (node (lf 1827037) (lf 1949806) (lf 1827037) (lf 1827037)) (lf 3375389)) (node (node (lf 10330573028832560988180) (lf 7895990169053459496976) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 4362575901) (lf 8265105214304626065460) (lf 4362575901) (lf 4362575901)) (lf 7852564549) (lf 3391835))) (node (node (node (lf 4765048839) (lf 1080971123154092056) (lf 4765048839) (lf 4765048839)) (node (lf 12416508041) (lf 6641602571436743295004) (lf 12416508041) (lf 12416508041)) (node (lf 128106595147973) (lf 127552476479496) (lf 128106595147973) (lf 128106595147973)) (lf 13503521126143666995246)) (node (node (lf 774704907479523460) (lf 963865988708352046) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 4362444817) (lf 95668115193886) (lf 4362444817) (lf 4362444817)) (node (lf 103367511432038939215151126) (lf 7305658333195195957270) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 2072701)) (node (node (lf 10537312389) (lf 1135024764781297750) (lf 10537312389) (lf 10537312389)) (node (lf 100617327796375) (lf 117659287601196) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101304989) (lf 130853024677926) (lf 15101304989) (lf 15101304989)) (lf 3227943)) (node (node (lf 972878684850651272) (lf 1008885487811264528) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 16980091053) (lf 1135007169977614390) (lf 16980091053) (lf 16980091053)) (lf 7047274567) (lf 3195245))) (node (node (node (lf 9740205138888510980100) (lf 89620667269148) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11611234443) (lf 95667980976156) (lf 11611234443) (lf 11611234443)) (node (lf 59928551661581) (lf 118756651761676) (lf 59928551661581) (lf 59928551661581)) (lf 16175194349)) (node (node (lf 10671480971) (lf 1080962877555081268) (lf 10671480971) (lf 10671480971)) (node (lf 16308953267) (lf 109961766567966) (lf 16308953267) (lf 16308953267)) (node (lf 9076798002144061472918) (lf 107763280150566) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 16913268928)) (node (node (lf 118207768879251) (lf 16913031292) (lf 118207768879251) (lf 118207768879251)) (node (lf 35737953542169) (lf 864786791067549742) (lf 35737953542169) (lf 35737953542169)) (node (lf 1585320401457348696) (lf 134153572876356) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3277113)) (node (node (lf 1288081174635470862) (lf 8264843990133075312664) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 1581121) (lf 9298122889031309770816) (lf 1581121) (lf 1581121)) (lf 16577781927) (lf 3375485))))))
set_option maxRecDepth 524288 in
private def p32176 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3bf2787c0fb02411196232841309da0db2786c6230c9d3a9e1d883ab1d4d3c2e020846c9e1314fc2a1849a9e0f173c7724dd987ee37623b2c7890ec93c161a983b69e0717dc35c4e6384220afc33b8e629cc339843064f018c4636a2747c5490a011076204841c848b0844122436380de08641b18e8e9dff04040124ec984223b2277ec4090b6e107277dc5e11da53be6057854a9def1e640404ef5824e06b40bc4ec580e23b12779c4b70a95124e249854a9d7f104c03884f508811f7e02d8ebe89431ff43ef449d893a151c250463f853216ec23f863e9de31d6c1754781901a1e041d44ee18be63b82769c2111da53bbe34586b89ddb1714311867d0ca53bae0e784d1807a0292266c4cd0a82134272fc5490a8e13da3adce5f0eb53ba61d782c69dcf0fc41b283ad080d1cbe3fd872e9dcb10440238426864b0c9418d83b68c7f187c31f4ee38d1e1aea762c5f30826118c762435586aa0eda767cecf0f3d3b862e48ee09ad7104c2f884631ad539e610880530bd639e2770c45f0c393b7e2f68e5c9db3102476c4edd81f6048a76dc7410e99399614283b68f3339943cc4ed9805a107276bc2110bd60d241224ed5842217b41224ed3857a090a753c3f91d4d3b4625385009d9f1f0c3b14ecd8bee1fa4765c5a50cdd139e27584e70a953b2615f824289ff10242df841c89fb13f42a284fe8fdf147c6d0475f8d16174c2d7471f8f861c7a1b6c5fd00ce11021b5c36b07620db2392c75f0fde1c92763c5ab0b3e3b1627784409d870034004819a9d8300240ce4ebf8422049c0d58341048a1f960bc87610e671f94399433b8462058c19bc33b075a0cda75ec575086613da75dc55b0ade16320d1c1550ac6132a0cfc1a3002a067a75cc12b02c919662ad85270b19195632c85950ca91da63f587689d6f128424c80b302153ad62eb823a83df158c0f74eb38c4619ba758c0ab01a93abe34586ac9d5b1a2c2e986ac9d5715cc1054ea981fe0092753c33907390d6e1ad8357076d3a962ad858c84af0fe41fd82569d470fdc1b24ea18256067274fc5930b2a19ba74ec56303e53a6e34587e89d33058419a4e978156042a74ac5750a951b0605580d88d7b1af42cf86c09d2705347404e9184323a3e2ff82569d1b0fcc7154e8b8a7e150c24c4e898ab6393a743c57904111e1e1d487950f0d1de63fa87789d0b1acc5174e838ac613140f84e818ac607c273fc2ab056609fc06b4e2587f6389273ec0ab01ad39ee10d827f0049020e2f48055085a1e740414e5d80aa397273cc343048939de1f984069ceb12a43494e73802e16ba738c5ed085b102c2164e6f85ee0eda736c2190bf616ba735c7d30e3539a62b8849a9ccf01847264e658ffa1c72731c60d048639863e987d69cbf1fec3b54e5d881610b403f879d8f3a1fec38d4e5b84fa0b1a400c6e90c9d08a61078e1704511c4640087110f8e160272cc3bf08011fce40286d90e271c4c3f94e578aa21b8220dc409083531be018803918dd39563fd879c844b083c1124e5380c60292728c4b50a95393e2b8858c9c9b09f4058810a81bf31f40888ca281b7036c00580de9b930fe46e44e4b87da05a40fe4e498d4a1a7c2d74535879618ec372448b8f9a1f3c3c84485890a14d42454e4789be1c2e3d9874e8e13001c38587088e731fd439c4e458b7208926d0c4a709f535ae27684409ad30bfc1db46d585ee0d9a366c6cd1ad235ac3648d708d9b1b546c986cd1b411b5636a86cb1b311dfe3f2877e8e571ff439547e38ff61f8a721c5d7009a109a3cdc7c30f351d563fe87549c3704b41db474b9c361d2a720c22d00491c663a885830e321f42718ce310e9538fe2e886529c7b086412b4e3b8262066a71cc12b033538de2af87469c6b04241664e3387ba36ba718c80d0f8938be0af814d004938b60a48159004938ae13e82cc9b5f158c6d74e299c3a160a713c39b1bf138962bc81090415388e10c860104ad1cb63f2872c9c431ff43cc47af901a1eba70fc7410f8d1d9e40187669c3b37043e34e1b901a1ffa3dac7cf0f691ece38987b29c330f4c0f94e178f361f0c3ac4e1587a237ba709c7990ffa1eea708c7730fea1d0a706c5651c19383e13e8de49c1b0f840f94e0b8d320f1c3714e0984fa0b22703c5f10c3938162e386ad0b3e1872701c5930d75352e6a586cf0da234526a5cd170da635126a3cd1d1a8e1b546a54e0185de0c526ffc717101137f605b862f1bdd1fa62fb86ba8e2b1c543f44ddb8792376a6fdcdc11bd937e61e884069bdb0f146f64df78736101a6fac3971b6d37ce1da82d09be3086c10e83b69bdf09f41574ded8ab21a643714deb87ca373a6f4cdd30801379e3c6874190061d026f2c22b07ae0aa26f1c78d0ee3200c3b84de1882a105c2a54ddf8632375a6eec1370d2a132a6edc5590c6e1b926ecc2f71baf09f41eb83b69bab15640f34dd39b821e326e8c3d902a607c26e7c2f1069937362ac86e29b97056c0ef4dc9830608226e3c7530fa71fec3ad47938e321e4a383c7070fa616426e2c12b0049370e25384ca9b83200c4004dbf8f1636f6406874a9b7702dc1574db9872a36de1e784069b6b0f5c155474787ba07ca38bc7170e8d36ce6498675192936c61f085651b5f05540f84dad8aa60efc0f34dab8ad60fa40fe45878146077a2c2c5870a6216126d4c47b0931) (ReplayFast.packedGroup 6 0x410e2a990332083387c2c0503f8aa640cc81ece1f0b0540ee2a4854709f540e60ff90379c62160281ac51f202d40ce1e480b903d140c62b58afaa05f0fd43814fef8b42168c7f7502d848e0b2a815c0f5087a1272814c0e10241409e0438122a04b130c72750118aca4042811c24704d93fc629f85431fe1408604e8124a03f01b428050138baa08ea167c56520250b2e16783b3059540760aa81eea0070f64801501b81f619a41665019848e0daa80bc155099140560c481dca027054c808c3e103e1403e2a88e0aa01b12bc09a500b87e637da804c3d31b5d401e75f87db06cd1f762fa87dca00b11f405a500382a607b27d5c1371f5540061f98df49d97167c7654fff8aaa1b927fec55f1c9d3fee14583129ff30e841a54ff787a63a027fac4870a7215f27f9c5f70cdd14d62aa85349fe319a407d849e9fdf3a4c0124fd788fa3f5a7f6c15b03a93fae1298ea29fd3192432185ae9e8b0fc47a24fe781f60b1a7f2c6991f953f8e1c784069fc315f43d687f69f7b0bc41bb8fbc9fbf08ac17c83309fb3033c7ec4fdd84560cc27edc5f50c393f6606480249faf03bc05a4fd5845609b27e9c2f706693e167c284809fa3056c2654fcd8abe3f327e7c16703ad3f3671b81f10086032c0a280249f970bc47dec3c71f793f261f6856d02ea1acc100834d1f8f1de43a74fbf87ba3efa7e2c66905913f0e17e8f549f831e4c3fc4fbf8abe3dfa7dec3170ee620143714fbb879a156431786e49f73054c19a4fb784563ecc7dac6e905553ece11583329f63129c27c4faf81a238327d6c43b0b5d3eae34a83349f5303440f645238a46393a7d3c15b06693e962ad8fa38a52393a7d0c06b00493dce2cb8f729f3f15cc6e44f8b87f63e2a7cec5070b093e6e09d81e69f3337047054f9786723e561da82aa9f27101c1d982aa9f2305840f84abb8c762aea7c7c55f1e553e360b6834c86170c2c14e4f879f0e120a7c5c0f71d553e262438f878f561d127c2c78910113e0e40287130db93e0640387ab090d3dfe06881f29efb1d0439b4f7b8b9e3de61548f778502193a7bac4c70096352a7b9c5a50c9d3dc61f883891b6d337e0b386af06d1314e12382c6987f157c70c4c3d8abe07ca02eccdf187e017c02e8c3c987f337c629805b187d337e028805300aa337a018c5c300613dbe0e38ea09e3b119c78e407d809e044c03e4dc580d237127b6c5ed04853bde0968302858b01ac16244ff805a06e477b84fe84430c341104f6b8aee082a7b4c68d06053d9e2dc80308fb30fc46fa45dd8b72177433b87d90061139627484e50a951d5e3ab822688bf172422f4493891e124a764c5e71d913d962e3861c9ec70bdc1b447218256082222fc45f084d0316382872101893d860e58e52806300c414a82249ebf00dc18682269ebb056c6e14f5b82fe04d23ecc7550fb2183274ac4a71d293d6602f85ed1d911e5e01c85b91eae10743cb8e210fa61f6412182d70c193d5e2288e168ffb1ff42174f55895604d2791c5ef1e451d5e3ab872d02813d4e01f82ac9c2f170c1128e1708393d461e884071e9f0ecc1574f4d8eee0d327a5c57b0e053d262f6805f057e37aa162c2c51e8f17ec71e4ef3897a3bca7a2c391080d3d0e3138f349e8316043b787c69e7f0bdc1984f3d850a16ba79dc5450a92127a79cc59d0c9d3cde2ff8eee8c5718ac79ac0ad050d1fae1fa87ea9e671d046d64f31875e07ca797c5710cb12f5e2ad84c8930f1454283898695fb053c09a4aeb95d62bf40b48bd695d705b40b58aea9e5b164c21340e9857a03a2795c3d303e13ca61fc82049e4f02bc06b4f2585f204d2791c6810c393c862f88eee93cf273c0ba89e69e3f0bf409a4f1d80ce1f5278dc0411e213c662bc82069e2f018c3fa4f118b92109a77ec5710a5d28de2838515146d3bee23e849e9ce3016477d4e638b6e1832722c5f9088137ae3fe8e709a97173c2134d478a8a152424d480d87ee0d9a401c47d00491c96063802481d303a439282428ffb1e843b282428ff71cb400347f5833a06841fc87eb8af2082a3eec5c50c391f6e30084408fab17cc22047cf88c23c423e6c5e11cc51f0e6a58d468c7f19d431f47c180a63b4a3afc4110ebd1efe1078e448447083c1114221841e0882113c20f044d107e204841e8f7b0dcc6f5423f842208fa217c40b085d090e1088242848308441204431881610c23cac4511df91df63ca877c8ea31e543a847498f2a1d2239ec7950e791eb63e787cc8f131f3c3d6473b8f9e1cea387c7890e1d1e7e3e1879e8f571fac3d547a38fd61e8a393c7eb0e4d1dce3fa87728f0b200c3c2476f90061dba386c8030e191ea640187a88c4320343104783901a1e0a3bac80d0ee90bd63fe82f48e471ff439147058ff61c12310c7db0c411e163ee86208b231f542c8453d8f8214f23c1c7bd0a791dbe3df853c87531e141d4470d8f060ea217ac76f05e9001e38680068e0b1c14003470f8e1e001a75dc51b1d753b1e0388ec69dab017c76a436d88260db212bc21904ad3ad610b8eb49ce3017c7384c6f806a31ba78ac3f31bf10a1e10d82868477085c11d444188261102181c21d060537361e68dcc884f10442134ebf8bfa3afa711c0731c45390e2088e429e270ed41d98366900305ec01242b38b9a2002156c2ad075e0aca788c0410826174c2134efd806e)) (q (ReplayFast.packedGroup 6 0x11ba8cac38d05ee434a8c9c231066146461188336a31f087c199518b8ac20f6c8c55105a20a0e34882917705ee434c618510597d20f9455c83bf06f610043c68741220946361df90a4a3171aa4378518980c201a40eb518788661272864c3b1076a43228c2c74d03f1460e10e9134a3030954704517f88fe358a8bec559016e45ee37291799bfe42aa8bbcf9107822ae42ac90fd0c5e1b9460f88090e2e42928b9cdc10e820f5c2ac8fab21561b941da80b722e545d614083b69003060440051738c5e0aba8b8c3d7076e0cc411a8e7aa2df05ec7aa4ea9820a3aa28b6c22b04dd068e28f84a7034545ae2ac86e4a2d30fbc0ff51679b821b9277fc1071dfd459617c8dd6a2c715641e6915d03cd458628181dca28b040c8a2515f846a055c19b515d9bfe37328adc15b0661456654790a517b9185653c90a51721108630a82370841455e0a5815d004943c630d90f0945b0e141bd8a2ca2ab060c78d515387d20e1484690b89d330f6474c515182b60cda8a7d05d0411453616c82e5173d452e0b681bea2930ed41d78f3c941b29040ba8a0ca28f0ed41d78332a28b03f40125143828e00928a0ca2d17c605ac577513f85f61a4a45dc8b7117616ba89ec1bf22771cec3c851398c6e2d4a89bc5550ab22a92316c47b0c5944d617c8024a2670f2c2ac90ff1bfe1b92898c695067144be2a4849888eb011c23a512983e244a40f94f3d9be23cf41db512d87d20f94577512b85b20b7c592512187ce4482894c04301b1449e0f981f100861b02892c22b04e1448e7268e971bc944861f28b78a23f02ac6f2511d85f60eda210c4210d56176288dc5970b261afa87bd0f70671276620a89d8a22f0f5c88b5119803606826efc27d07ae377c15442239b8e088a058c0b1050d445e155831986320eda88ac3d705b20b945cf822b21d1444e0b081f4a1af158c86b511187ca37a2886c7930801442e09b86950999405e2959016a21315b40ff510782d207e2321c6431789432e1fc83b692d708ac85783308c8730c460283c112de25ac885910d185e44243c6910705b20b7c5d18b650c36190c32490f1219629241f1910f870a1002884c62f180a0f04884510786e210041f29106a21b0b9460251099b821b942ac9108a21743f4602510995723e461ec8f90a20f0e2c5f45105a14a307a881c1750ada07f2880c3d704563e5a7ffc6351ffd43fe2ac9032a1fb0b6416f8ba316ca08ac13e8db4a1f7376c2ac8dff206543e611985aea1ef0ed415850f58cc219942d750f387b207c2878c0a321df08ac13a50ed8aea127a875c3d7046e43a613e82aaa1cf198c33385ae9cd7014c73550678782419a040c05301013d5e01c8f56844f1704113508785b2421a81ac4a7206943960799026a0e315b48384fb987b23ee27cdc3c51f353ece1eb8fb2844300d41104e178072385a51bc511146d3b4e02c8ed285eb085417a50cf879241ba855c3cd21553db602f8f6c9edf018c7b74f7f87ba3dfa7c8c5631f213da61fa8eaa9e3715e486743518ba20d423edc3211ed111a62348f1a80e701cc3ed4eb5809a3ad2871c3f5209143861258e08a0df155c83750df8aae10046f3906ea1bb154c1e285150b02387c83050db9c863c1c15450d983e6417c06c50d783e207cc0558e2ea1ab057c0fa4fab879a15643a08dc103ce3eac6e650d387b6056c3548334a1a3091c75150a58aae4292867c3fb02120832866c5fd09e611027e6c3dd1f99432e86285af05f6375a864c2f91f41431e0689002a18b092c3338e08a18705a46d550c18ad2154c2c050bf832e3ca2723ce4703f942f61d983ab055542ee1ec8dae8ff702a401787faa17315b40b581fca16f14242c250b58af242ce07c820a98a70fdc62950b183060fe41b250af876a0eb4856c22b05553e8616482cd01563e827cac3d71f2a0cca855c55903d142a60358e90a147428c24f50a78e3207fa852c0bb03d1428e74b806d09310e8e2a7858286a30114152823a869f0d441d1834e8cbf187c32f425784ae08227b4c12d1ed14286031812b038e0682113c311044d39867308242a13f0e6c1364deb80be37aa84ec0390b860892739c0191ce5426e24a82c69bd717b46f54f5f8b863d7a3e0c5ed0f81426671486e4a12f062c0ec50958dd2133a3abc5c106221d5a735c2bd035e0d0403e8e6b047d424e6e38224a123010c06e508f8ab20f34372508d9b7e1002845c2bf1de23b223fdc7fb0281422633b893a81d3016407449d9882612624e1c9c3210e26b416b89d8a10f0b4c16d89b29387269c4e182e1137539762f28e5ca10b1714329859d0c39420e6e38ec8a0b3012482c47cd80be1f32840c04b1d7110be02a842ea0ff188c73640818372020283ec59d0cad1f86020803d0991106e3f0879b083541ee3aa876ca0f315ac81c507780a63b2283ac0a10c3611c2839c3e9080141c60b581faa0df03040f4506d848e0e4c139506b82b60e640ed5069882e104c27c50678aa237a4372506587ca0d2c20087798ef21e3a314c6290a95418e2b180b30a9541862a98f9aa0bf38340219010a0bb063c0ca8024a0b7129c28e84c8a0b30cbc809505785060b3282ac6470c8216ba829c6a10d4e16ba828c3f90aee065c104504f8ad23002826c3f903060812825c577030a081a824c577030a0822823c3f903260812822c5532065) (ReplayFast.packedGroup 6 0xe14513523586f62eaa919c773075148be9178c52a4630fb43ba8dbd069607e411e80e1058d48be1da90d0a45b19a481651e9a3d21d0a907c68f241d37ee6fd878d24570e04200501385fa4342387c0e118a504fe01f9012827304e409f870e86bf0d7c163522985fa0eda913c21f062948963a4880b1c15488e2e582ac8e971d2c7055221831615d43f7520ba41637b290fc78d243b0f942004dfd879a15643a08dc11bf9486e8b88dff1ffd440e1f69102a4331a648ae52178b261ab26fed0ab1bfa1b9290ac277055d484e3a081e6a4231d0c3b983129f8f05d42b6834d1f8e07f2907c00d060548362e386aca417202438b8f9a8dcf15641e686e72155482600e800f01ad481e20b8411098d481602280430661480e5f492018d66309a8fecaf7146205a45e751d18af237828d6d1b1235a0362024c3db0022414c19a8049066546c6009800901b110d6307843508e128b651691fc849b09341ca91d0945b28b48d851ff9d86394a8feca2d179d47468e8824d849a2d9416f8c04a3a347448fdc3cf1ced375688e85ae983718ec60d47fb879a37543fd90aa93ff15d44ff5131821244c2585c16d02d22c2a3a7c7390e9d47e610d8219059147de23d8e94a3eb092c16551f38cd619b42d751858e1a46120c9c193031a00928f8c043008a0cda7c6c6b31f1947be25384cf09961474783519387b205748c951a58af237848d251ed8d523a628f5c74f23d31ce40df4fad893e127423d8fac9297251c4a58024a3b711f406c50cb85ee432a895d12b23b5479e0df91e5826e404287cc1611d320cdc17d90f8a3c70a4438651e184de09d40328e3ca323055c8c851df80d2066a8eec5770419476e5c182d51689476629d84dea3a32e8c16a91d09d633a5c0048eb0a3af374c6e651d587ea082a6dbc3f51b6d37262bc8dc8a3a717fc35d515da2ba43fa8e8c24d16c947261fa8df48dcf1d2437351c387de2c4a126d1c3049a47248e7c64b0e05379e6f38400a39b010c73f4e478ada391a7becf7d0389472e74b80091cf9472612683d70d52468a8e3c1811e31471630786849fd7061c7f5431f876a0c7c15551c387ae09341ca8407072a0f5c1d883b31f6d46e61eb823522b146ce1eb8235235d44562fd866e8c2b02ec0f2424d8c2a093488a83f31809466e2a3917b819602d28b8c3cd214944c633482caa22b185488a8c04a2473aa478c511f879a375288ac3950df609341f8911f1c460fd41d983d7021a08ac15586830cfe09d488a849ca23f09341d983d70df608ac155868304dd18b67f4862d0b5d44560309122849b46cc1ca8f150499444e17b836499fb01ec28b81c2849b09348d94ca7879a44c2373c80b0dcd30e606b82a897f70824034820a97df0f5c0ae80d303d909361ca824c92533aa4102467d80c6066a321c6110b5d0d167268e97055d093e21985750931093630a83d7021a101c4948925170619f4115834505ee09341278fb30662190c13a85c717de2bdc89180e3187204548ba83b718d616bc021868b1cf604ac1b44bef85ee3ecc11583d7066218542038929060a41445f78bfb098628c42878c4b00f646e2321c61504560f5c1a282f7066219f4126840712520c140868ca5076e39ec0a3864301492fbe17b814722e10d16115867d07ae101c5c1834504ea17d471e806b00de081457b80e319450d161eb8407179e08ac33e8b83124a24a40868065068a28c45f78af72246038c0b48c9b2352066a5f7ce87194a08ac1eb91a9236a15dc5f7820a994b08ac601c3d7007a00ec8894befa0ba39ec88f43458cfa01948bd82631c460f5c2038bcf1706043404b80a317de466c57b912301c632846578ca7193e0d142258c9b0396329233ec3d7080e2494494822b04de19f45e782f706ce3ecc2f8868b0b8e45d42d7467d87ae101c5c1822b04de09b4086911514620df467e82dd057a0afc6018c9f1a3619f430d8061233a470601d80a4a22b0f5c2038b83045609bc1368929021a025c045919b15ee448c0718c9d193e0b7415f8341180632ac64d867d235244528cdc9251252466a8bbc57522ed46fe005810aa37b1dd439f51bb88ee121a8dcc64317dd46de09b81daa33715e4104919b041546d603181a0a2e70f348b951b38c2a30128d8c37d146146be01d82a8a2e30f5c1db917102ae39ea11bc2371f2946b600681a0a3570954164517d84ea09bc8bdc0651d213d1e0328f469c6b09f471a4dd787f6375a875c64921d538d61fd8e34a2b3034c154514d82d20d3289bc1670411445673d82aaa22737941da8330a20b01ec28b81c4a1fb158c88949ff9a8e13e230acf9105ca18548a69115185a2ad413e8de50c5e0f048be46158c2a27fc5d0c3f704fa0f5c115838b048e0aac704867d04dd27fe17b82d907ae2e8453c822b07160f0419983310d2a04dc8ae8dd48c2b30c4882861513fe43f41e0862f226e1b94404880b0e2e1e4c8ac8a1b87ca0de420049ff878209f41eb89ff0ab208ac6f282ab016e18bc8bd461585b244148908a1b17422de41bc83c108021e343a08614a26337546e681372261468609b91a0a3530be40958330a34f0f043714e358cd238d28d2cea90415468e2b086f0a34302dc0f1519f8762434a8cec22b0559425e1c69096a33705ec7545199850a18b28bbd12f09f14416882815322ee404461851978866))) (q (q (ReplayFast.packedGroup 6 0x36c4c680b1231203842bd92cb263e47ec37f92f32316140c3419308931b26348c493170dea3dc4139806b260d4c5e7c880b11d624b2c98f898d231203842bd86ff25e6140c984498d9f2202c475892cb263215ec341918b0dfe3dc47c880b1231203846e5861b130a26324cbc5510aa6265a6dbc57513b126362c287c70e8237044c64203879a2d22058d1891b6e04242bc91890af61bfc1ed918b0d52158498886411bc202c496a833b04054c26354931126124b2c6e593171a7143f61ec90fca0df462c37f498da5ae41bc4c6903315a641e41f68b3ea3130e548c453198a0626644db930513c926162888984a5c712ac57e51898af64c647c880e10dfe462c354856126221a0c06d92cb263e4bcc281931725c6056c8c484cb03ae129c25581a4a62f140c2889317130b14544c2531f8aa6153c4c9531d80f6070a98cc57b26324c4497e4e7585f639d298dcd210892385a98cc3951f22042406d92cb25f1080e08280ff1d5244d4255820315f9437e1e490dea62f11cc2199315930e34e2989c6ff2623192c8c5530f882e16ac2d086bb09ed457e8ab81f0863f0f5c11a915f063e0cc2986c3bf03d14c2e10d82aaa61347c4360530784e61a1483e8e3ca0df41bc5365305a19e4c0e3a087c70b0941be5558535157d26364c69079073e27944db906f13314c060c59112a25f44bc28050d98aca383405590d8a5ff16dc3e652fd872a1bfa97dca9f17f202ec4ed52f9936e271c16989daa5ef0fc41f98e22a5eb1c4c36d431f87ae0c7a979c9a52072276a978cc3718c211fc62c52ef87b6414c37852ed876608228c8c3d923060cd4199821722ad3d6e1b184f68653059c1914327864e0ca2351c3ef0645190e1cc92d50462464413a86ab0d46190a4cdc4ab1eb526364c6899a84af17fc1b18256a5ab085c96a49a19c860cda4c6c98d219e2682975c56b0e3207ea974d2e710260b4c40852e785be0b6445552e5a40a0372528cac7219e2942194ce4306512bf617c8afca5c70e346e552e18b3616a432b4f5b85f23d6a83ec59320f94b7e2b5903703f50ca619484ce937f26e488189bea5bb481406b52db8226312296cc6ab06654b5e2a885530a9e2aa273ac6a31ce945fe2a8854f13c539460058009021512ee25d8e508f331e640405143a2fe35b26a4c0a102452bae0219142810728dc0cf8d2d1a46351466a8d491896111c5758082a5ab086413652d38e82433a6c9cd871b26113c62e4f9787ae3e5a968c37108014b3e2b58e28821f328c63e810f189138c671881fc864715ac81b81fc86330c8c18c52cd9a76344c3688d40a59731f408a8c4889e713cc24952c9830a149427c52c79c423b62962c551234d4b0e2a8854f17ed4b061ec91359be244d41db516d873245b295fc2c1057a342a95ec56b0f054aee6ad82bf1b2d4ae62b581fea56f15ac1f490a6a56b42340ff52b387de41e23efc37b1589179e2f387dea5631e043c54d739aa60afc6b952af81a2049281cc56b07d240e2956c7ad0b094aae28a86daa233004c88c51a9845646a2954c0f920954a9e07c904c83f30fbc0fc44a9893e152c25491f2a54b027409152a387f242d2950c3ef217149a612a866d059545ae1e687411b8242ac8b580b724d142ce287816b23d642e2740c1371d010d2e2b18f7e858715e41fa90b283f336f43ba878103f20b0c1a55141848e3f9a1a9c3b706a60b1a506ca0d22814a7e1be81c2a06b158c81a529d871e0e541815297a4d64a5c2d751bf80c246fc052529b8ba208ea585d29923bd28365858a0ca2b308b48ac529181a605440f6523986c24a42513d239144d4a6600d801502154a5e739801f02154a5624a846ca52709bc13680a30c394a46098928ca51f0e64118809704d94a3634783029f8f0fb47e3528b820e0b2a944c561098d404e0be9012a26f15e489b514f8aee453a918c16924611d3e0dd874f03f143562b183dd01a64352037c06f1c753a1e1fa8e86a50f0eec18b5285832e3c6a941c3c10dc94a062e08224a4ff12b42a5527d8ac63a5293dd1b12381471e75491c7004949e61f68be8a4ef09e41e1870ca29b1554705513985e20dd48a64c1b8b2617448f04b6386ea0c5a5b0cb61183a2d8c31c8c2c96c32d8431a913896c3306c5b0524d894e49323bcd21d0ef20d3a93ac3df076d42c61238393216137ee1e28dfaa42b02dc90a5273845e09ba938c6170c8549be15486230ba2193a936c60b1a7549ae00e801702150d361ba834ca4d318bc15652678c0601d4138514b8a1e452a919c13b078a48cc1895211878a04ec9088f9aa4370f3490d51fd80860592348c691095e0c0a54cc373243928c654c8a3123fa04ec6679267197148d69349235176149a61c08377179d499e7618eb8a4cb0bfc1b3431585e20c52931c24707ee3822832c2f120c949862ac9248a0cb0dcc832525f86020eda92ec01b001a035a92dc22d04e149661ba8312a4af09f40848c52a4ab0fc47f152538c361494928c43308e5493e2b084a70a3e124c27c524d8a3e132a925c3c71ffd49261bf8de71f35491e116809704e9491610b821904dd490e01d80d6a483164c3374df787ea37da91fc559241548f61f28be8a47705ac0df413f84de04fc139523987020e0c518523787e63f8a708c68b0d751a6e70881e28d2f1a5c34d8590a44f1a549134a279762) (ReplayFast.packedGroup 6 0x4b1e05b9179a2f2423a885cdcd2216447a845c44d1ae911d601d84748b6f16dc22a92c69e0b19dc845435986b23c129b3c5930b3a194a69bc4430b8a381a306c5b90c1933661e586370aa21b92668c3d321ad13662e686e91d5d135e9b38d3889ab135466884d91a6d135626b84d519b14d9e69d844b1a554d9620383d50df5490631192410c9d4d8e1e68de9211d4d862bd86faa6bb014c9ae535f8b6e115476c52c788364b1c38e535d8cea422a9adc5ed1da6371e6e3909c85d3427483d82e8a6b30a5c11249e38ba6370a2ecc6350bb127864f189ef0c7627824f1c6390c6e278a730c5e11cc10d7e1da835ea6af122c90e5355879618dc2ec535386f648729a8c57307ea08229a7c1691c960dd48f54229805a16ec20e40e98b8608a2001c00301d11d6e02f82bf1d921d6c174534d80c2029231fc02b00fd106e029807e806711fc019841b0c7d4d2e72a8430a693156c263534787a63a72114c229083d4d1628a8584a29f0fd48a7534382d20fb41914dc38ab6146c6e1533f87ae08ac87b52db8ab215f470e8dcca4573b6c0fe50b99f363b6c85c4fa785ee0e347d351f987a23d12864c2fb23e643228ccc40122df4ab43c847f78f6a1fda84cc6110d0941861dd922aa02f15a42838580a0270f140f35007a5b6127230ac5570c293ede2b1901684070efc1014fa18726404a7a1c14922dd089e01a82269bab0f1483049978cd646623cbc02b19e519062f087968c5747e47d045ff87ae3eda2ecc5512131020e0389006804f3e4499f9313004e41bc0414435877e265a041cdd5071615ec99f86ff01060c9e341918a81074cfc013857b024603ec1fe86ff01de049404186850cca198431585d901b9020e99f8dd5064e009c2bd812301f60ff437f83db01de049408686410c8e3d0c06e911d1be20c6400880471d8616bc13884350c0217fc04185751da1020e2bd852f01054cfe1ca8dd4a0df03e40914dd59baa4c442bd86ff004e375483780fb01ea4cfc3088fd51ee238f29a0c411082611ba99fd0ef1ba908de2e38236a40b13bc99851f187ce0f945bd4dd5804e049409180ef1baa3e448c586e923e203726ead2f3004e41bc07783cf1baa101c1d89204a66b0f2c37152059f224b928f1c47d01b9459e1e481e8a25f0f8c1db4dd5824a009a2ecc3db0022003c023804520a617646ea42038792080a837c123004d26fe1e091669337004c00480dc932f379c0f44643828e266a316c5f1225d0c9e0138123024a02ac2bd83270dfe0b3c8c593110c8203740088642864f3e440138125024602ac1e78397080e0ec490280dd02b63f72058c56b0ad22c3a013cf91137e009c3168503064e02c42bd8fd120de1bd47b8899720834cec4d285810f8a36f44c58e4b13a526fe2bd89bf20820b3c37f5041a01226fe316851f004e19fc8c5857b0dfe009c334867f0c5a140c19383cf0dea0e5c7b8933f26764cd44cc89f30aa60f344d285810f8a1f1c6de874120823eac4df90ab136e0bbc1f791e2a67f02c47e8533d81c64aca99dc56b13494cd68bf9334a66f37fc29a5335933227cc1e686e510121eb486089e8a2d30fa485c50418e8242ac05b83d7055e0ed47d54dbb9f5642ac1da8dba804f009c3168503064e02c42bd9041072a009c3168503064e02c42bd916920831bfc3428fd10c963e4498f89a5266a15ac8204e5987d2396299ac9b713324c2e86789e4a2d3009c13980b1079e101c97b849ca15b26fc4ce4fed8aea128a57ec0730939200e0719168804f18b405893331d8a42b47f690ad0c5a02c499984631d8a3cec3418503064e15ec2978f9123162bf437f8fd1079e3dc420391fb25ae20bc4d28e2307c6200c83c8c491a06344c66980271cd542b6341930a9007104c876843d100518b699b862d21de18b41eb9337266a101c1d9868321594ce6342864b0dfd4cde1ca93358c5a4c4e2bd9312a6671a0424e49878aea13e2316c62d1b96261a998c071088138c67188582a65f15ac81e532d8f8e160a4c3c62d016215ec4c3867f0d02462c37f83cf080e3f4499689851a714cb623992f704e5261e0588f91130e34e44c280db021d261e24e84331a723f444c35317899613243558ee4a62b14542888a38a5b743b4220462d872a18b27e8d2db194518b6058857b0dfe462c35485610cfe18b49968d390a8a15d47e88a368c5b3e4406d810f093a10cc1cc9314886f16bc140862c864f02c42bd83270cfe462c2bc932e864f02c42bc91d5016215e499884370af61bfc8c586a90ac21a0c24f849d0a920c9c98b815b1343268426753178af214bc2778206864f15e424f8549093a15841938e25262e09c2998c0b10af210dc996857b265f475437f532da3161aa42b0867f093e15247bacf75265910de058857b086d4cb62a48543099510de2bc91d50af21bfc8c586a90ac219fc24f849d0a9210cc21b932d09961174267532d82b6053c3fa8f18a6570f240f3532987b61bc2993c2d516954c9616c932385be2ca2990c47d09354c661d883ab06654c5e71190bf00e54c2e2bd918b25f94c2623f8c7ca0df19fc8375307842e4c2a8c4c5650de102c605886810cfe46248c592f31ee20b1413952f38af61bfa4c6c52b08e502c68c4857b131a4c4437f8f15131a4624058868321dd02c64c680b1231215ec98886ff1f22472c7a8498d9f22)) (q (ReplayFast.packedGroup 6 0x16cc37a8863006516ce2358965118d11ae467895b08d618ec37a897e88d7007c9874033916624e431c893a803f169c2cc84130022104400f84430b76194c23584710bba33cc12d80a101b2210433985b31af200cc6484673892e325414c86ea8b6716cc008801f01b2104c339894f117e209c05e8c8d0f9a3222420c497082610446c58da31af6366c97f8d5c8bbb177414b88ce8dd7125c2088d7d0022007c45a847f0142036464a45dd8822169c2cc85bb0ca635ec2e1846b1b36125c6d184131b1611c422188411b4a449c375846b0b4e16642dd86531b36125c6d183d50822104c23684430022007c26181f101ba177464948418da235b412f87cd1ab911ae2dd887d12de11ac208841308de09a467985a70b32194c22184970022007c05180a101b2323c42b88411b6511ae2358011003e03642d385990b76194c4ad84110ff911ae2dd846b224e15949de51278b7621f437d446b8022007c06e846a991f125c2088d771b2a365c0198c8e90830a5428a88408b77186c4b240338b7600ca4ecc09f024911ae235812492cb125c2d385990d0a1bd432b493d87a6449a43ec9d9092f125c4b2887d12dd125e4b2896f1d124cdc49e896512de125c2b89384a66f259499b896e927b149c49e530392b6223c05d8832892f25944b784970de64eda857c3911e29259624b895b0a9e104c2089303126e4e5437a86810cfe25fc236850312ca20cc40f888f0cd223bc16a88cf215e4eac48350af87a642bc11583951f66130c1984965892e1a049ca895b0a9e19a49b6896511de0fbc4534965a6da229c2098415082211b42388503013e21ac83c832301c205ac24d857512c94e5624b89430d02218a981c4970d024e5424b907510660b64981539590c6250a9bac411082e05549ca53038cd223ba903c503240d25ce9818dd4910f03dc4434955816e0482463d37512e6231c31c8954a78302dc08f5309a53a0eda3fecd21261234f224bc4970ffa21f44bf53bb92361acc4b253b5813e048a3fec6fb092f169c2d093bb0ae24ed433784970ffa048c3818e5b04be3c523fed3bb0ffa14fc9da93bd092e004400f93bf81ba04829dec5a70b320f847d790110ca6130c37853b58b42169c33793bb0a7e15c424b80230b56007c9da83e1202244a413e870307e63c541a983b7064a0c0a9ddc5a10b4e19bc209841509364e1407d93b4a717105420884171de612ec9c553b987920a640f453b792fe207c4474f6b8ad6229a3fec5a70b4219bc7b582b50ff94ed600f801101ae223c4ad8833017631f2903c563240d216e1e984068ffb34e42098d2b1d1225bc26b841108de11b4051885b04c6134c68185ed00be1ff29cec413082211c299fc3c11ffd36fe8b48dbf20e5218e20984111a424cfc695483790c6207c41b48e987ba4e72439c873103e23a29d9c7ab0f9540de284903722d14ec62458400a75f4b4c3e353ad9f321f1a9d5ce0b255b4ab440453a98aa2153c4aa53a78afe387c6ea50b987de42e29d2c13b037d4e8e2a9854f11014e869a1886a90b71454283885aa73f16642d58f910d594e760688dee9bc315846f0539b8c9643a26e9cdd320e54e661f086aca72f0f840fa53958ac6133a9c9c0d121f94e061e79380a7233ffc31a88070f5612129c7c3db06694e3620884170d524e2e2b084ce989b11246264fc785e20ddc3598fc6a12b1bb484a52c98aee4b229c4c09f03bd4e1e20884170ac213229c2c5651bc14e0e8578fb2a7030bdc1c48334a6ff0f0450d537d85ee0e241f88364a6f703840fd5379a43a246a9bbc8a701c623ba9bad375129e18ec45f53758c6a18dc45a537189aa33527b5c4d712850b9e1fa8f6a80630a541738030a6b30ecc1544e5b87e6396a2dec5bd26b14dbe14b909ca0f714fc0f842e7a0f60b9a074c03901d14a26208841725114da619782aca6af348c6968449189538c62b583ed1c614d261bc83c126ae1612443c3fb041521f640f86df0b4e16649a4887d0abe193c44088870c6a34f243ec81f10fa149c727487da66e21f42af8415082e15c42a55349a6924dbc209841108da1a044ec5349a66e250a4ecc57113b14cde20a841709ae16242c5854a89af104c84184d6903f1044690881f21064cdc99fc4471a754cde2098d2aa107104c69593710892110c2d085990c3a3c8c3418d3f189234f413482630b7633cc681803900be420c9ac530f8b42166430e530198b2111462d4dff9bfe447a885c2f707ae3f72834d337219d25161c6930091f33e1c8b8489b84260854386481f9286207c2939348903f207c4b7485f879e0bdc1c48faa903f207c9b8885f0f8e1d046e090ab08fe423a42fc5590b0a160c281906890af145442f481f9286156444d89430ab210443e287c71b7a1d046e08dcd211e1a54317910b26d214ac28e8e0b10ae251447c933f103e104c987537381c241c299fd11f215602dc09b90ff267e22d27c3c0bb1f0d41d6209841120e9226e2c185670826105c2c285831f3a14542b5894510ae4b2444d5371882234829b7c58b0b1237829b6c413082a15e407c849aa61f3c2407080f920e2226a834c5670ad64db48348413261e065c453536d8ad22592885c7411b82442a6ffcdff211d4d2620884170ab64d24264936b8d2a04dc8b153498822105c9a453698822105c3a08dc1223e373409b8695099d) (q (ReplayFast.packedGroup 6 0x3b7e28490c09d9346d40068f609d834d446e28f689d5315ac4014e7b8866261a20bc27d082d39b613e8e2b082f0b1c6f784170551397613e80cb02024012724c4cb2102131a720c1c522761002717cdbd1b5512069d984809c5b0eec9304de18ae63aac00882089bbb0fa43ced1eb03f910be1c283c11b7d106e3a08dc1223e3774371402b8056014c849824485470a7c15183b6813317b4217879d0835023604c808d00493716055804300211cc610585f9875607ca19fc6a923de462a17ac55d0ae60f840f88c3d20be3aac10480ab002105e631185f90b5d04a6094833f05ea1cc40bc4011802237126dbc011219136ce008914e9af300448af4d6d8022464221bc011086d357600892ee9a6700448c14d0b802244d2680c01125812bae0088aea99ff00448ab44a9802212a20c9c011032533de00891c6900300444004cd18022448a657c01123e5325600890f8992700447d64c91802243d2494c011125132260088efe988300447544bc78022451259ac0111e7925fe008914892f3004486b462b802218aa4b7c01120fd25960088fcc92b700447f4494f8022439a4a1c01120b924de0088e2c9263004482a491f8022414a48dc0111c5d241e0088fd891eb004473d48ef802239b2467c0111c9116be00885ae804b004401244618082118421348b5a602114c84548a780223342447c88f114e2cbc31a8b32914f18ec31b8bb8911f2eec59a8639178d220600892d524e121f62e286830ca120de41b822690e7097c163486b9c8a1a12427c50b184d20de9a58752906700f403181c70149207e2c986b88e4b0eac0f845bb877e154c99781e88b670dfc6df45ab894e146c26345a180220abc15580ab1c81166613e83f7076d13261da83af0661128e00880cd0e49125e6678c43035232e220bc0110ba241fa208c00d1d81007e1f483228033136c69640118022104420b849700323edc9db4019892e006400f88a710fa25bc0088411082e15847db852b0992223c09b8553265e36b224bc5b31285007e00f881f092e25fa00fc01f111d125e2b091d0882b0efc9a9441381ee413200fcf91002216642d58daf27324dd200cc01f126d004625180110af616ec4354011803e24dc008888f1066104c435801912fd104e41983e1270a159c20987d10f2610541728978882b125c435838505b20b7c47788cf24c64e6c9bc822b0776241a209c5a10b01006624b82d905be23bc46792632692246a008c1e1002200642094023a6221c0a008c5030022145441b4011804600449c392890d52059200cc833003e207c3e387410032213c4988dd511ea4e3409b8615123d00662a980190f8e1d040f083bf260607a2209c553092e104c20a88729067006441948738b02159c24c48499e661f1a31fc3bb06fe10022d3c3bd20e5135e2bb8886894721f44b740198032250c00c887d09ae14bc24b8db68033028400c887d1a26128c00f896f004e1c0a251c4a3003e0e141c188f48947007c4278381109100669b6934120ea007c01180190946067429087028947128c130939c8947104c02e939d0886043424b84130822099c2518cff18823404685802d1cb9128e24b84130946169c6238f4918a1169e24b8413005618fc38d87d31dbe3b2469944a3892e104c67b8f4919e1007e251801f10fa25bc24b88731ed6160c3e28dbd0b4e253c45988a711024afc477488183fe0fbc47745a78b4e223c43988a7094621f44b788731ed6160c3e387410f8a36f44358e4b1baa246c7b889068947128c00f887d12de15342a9854f1efe2202439c2c30945169e00f834b094720cc43e896f094616862a7895a8947128c2d0887310fa15e49c286fa8b4321f44b785a11ed622d43e28dbd0b4e229a45ac87d0b0625ba2d3c87d12de15ac24b801f1d1a03840ff83ed24c6246a2d0c4970b4e16842cc84130b564a5c24e44a3894621f49d1896e894721f44b78c891ed62594251801f0b4e16842cc85ab10d6229c447851526864e9c48d890707123c5494b9377116a32ba644c5791bc24eda251c5a10b4e32242d5859919264a5c3578965092e104c0118019082a21ac64884a30aea4eec0ce884187e22102649c96510d6322464986af07ea104c20b8c91192a4eec9db8577271613da64ac3890da9324e1fa801f07a2168400c8fe31c79324643e896f120e223c647c51512e532261f9801f07a2101c13e80230b564c224b2c01f092e25944a788b292cb23bc43982dd12f1253e00f83d12016007c2d0801923f238f245ac4970b42104c20a85ab1fda1ae2459c3f31c1121ce00f83d1116a37dc45a9009116616842d3894f0b56166494b801912ca38f437a801f0ce20a241ff8497082621cc6508c9d0eb632aa4b2c8b523f2007a4a7c01f116a24ee1e8900a90e7125c95f88729273034415448c782d238c245ac8b5003e22fe1e89254916b1bd49db88b5273e481a45ac91b10fa25bc37a93a912fe4e8445383f50b0a36e43e38f99120d22ce00f834b0dea4eda431c7410f8e4d1242bc3830db921061c48f62904f15443e6ce0b0a0e1c42375c69925b519ce07d82ca8bbb1a5417b83891d3116ee28a896e8b67420c431446b8a2a1602019c3d31e89007e0198d3d0b4e166432986830b4e166400f89650ca5007e019801f092e104c2088d8b1b4635ec6cd844712ca4222019c46b003e) (ReplayFast.packedGroup 6 0x87410b8cdb866632869b583308537222c650829a996f087410b915a994316b42d186b912f632dc10c821d042e0dc41c2838106ce219c6508902996f156410d821719b6232c66e87411b8242ac8478e0b016e18bc65b890299bb0efc10c821d0f1a41cc20088a307c63e7c1b38867247e0e2c4814cdb877e0b7c4178cdb0f1a41cc20088a307ce3e2c4754cdb8e82433c4ab429b8b5a168c35c888b077e087410b897b12c2245c66d855907ca1acc20a843526c624ac3c686950d321d04481911f026e0ce41eb88cb053633ea66dc37b122d333607c87f4996f0f5c1584ca98ad63f62650c3ab22b5326e2a88c8787820e046e98e0a98f715449628c359c3a405a4afd05d1906257614c895c917b0f941f388bd1106234a4aec29718e524fe200878f0e26086410b85151c82499c36e492ba3ae100247dc50f0d661b6247bc3bf118522de45b82d311c1230e2b58553080210d43c580b71b7a07fc070811e917b0fa41f28892915f15ac28a889f8aa21602444c95d11f6257c2a88699234d0db6287836c9107086410d83fb18f521fe1dd83bd115d21f64218dd510e1214e43f88531baa23da43dc46f04d611b243ac61d04e1215e10c821b1f8919462b29396875310047e086da868f0d1c328881105c220921a3c81b12560b8c458418b831623c4485837f10950a4e11088ab11ae0b844724221844222c416d88bc84430b4c16b892a838321ec43a822107e60fc41fa83e30756168c2d686bb119623ac45182790432087410b82d5105e0e5496a885701420cc403a887d10ce24fc09b816906fa145c66e8cdb19c207041a382930e720ea243ec0170042071c0cd487b84420fc448b487584420fd4451822107e6232c475887510ae0b54417487584420fcc47588cb04f2240c1e183f1122e0bc41f1886702d221d4070918490eb0fcc47583f1122e219c0b48021002e0fd40cd8219199a0af464d4857813a328241ac699120510162c08e1f22cd088644f8221080a37c2110c8cb080e32a443e83cf07a625ec31b85ad248a483411085a30b36003c10b801d186a187464380a101a908862d69245241a180c0078217003a186c37c822110ea220c43d88890a221544643933501aa201404e871310ae20d2110c903001e085c00e8cb708ce035464388c30172088265bc00f0042059410b8cb710cd321e14c8297190d32de09d8297196d32a610d821d1a020eda63dc0f7058d21f66f88d0107a60f3c20285a90432003c10d85ad042e00749228c7b241a21f406a81191a3233d46848d4d058e32a418782bd11a1340610c8217080a09b2661c0d52595328610c8217213d31ee2d4887d0b5a085c6418d1919ea417490688af061e3532444c699111131be10d821d07a20eda61ac8ff0d3225c247ec8fd0d32259a461c8290d32205245ac3f5113f0f546f8480d916a4d5a3ccd07305ca227a3bfc37308391b4632793068ca30b7c17288bc8b87086410e880c88cf027496a441da2d6487a1c3c3e911450db62b6816b1bb907ae1e292488317062c1ba83731099062e422837911e5036608685a90b3608640078017043a085c00e90551186062c34a81eb06da0d9406c83331ada0cdc1ed83cf01aa071c6398c77014a0e1c3288c83052e41d21c3c61b0da2320206cc0d912050db606c818b0d2a230c10b9319120503660c588c320aa04340078217003a0364110432d87c237c2110cc73061e31da0f5c8c325a9062e461905503160fc41fc83f7021a49ac1d5822125aa4914221810d0b52168c10c81ea8443043410c821704da08640078017003a02946d780d518ea420463541eb8c36119c3378d03210232ac7a48ca0831707ac4619055021a0864007821d042e007419e836706ca330c06a8c7318ea31dc0c584c3097e31b463c8c6f0b863d7c3a987590fa61e6c76a841d18f6110c75f418ba0aa0434007801d03d6330c06a821b067a230c10e821906ce0d941db8c7718ea085c6398c7f065a31b418681b70f32062c2c381df06da31ec76a875d0ec21d543bf822105be0e1a3ccc845106a20f4354915d10c10cb619684c51d7231e40e380390b8630d422987991db1330e10c88c3043a0d9c2cd800f0436005c10e801d1a020edc1f08eae83d7230c82a810d001e086c00b821d042e00746428d1d19f203548298d6d1a1a0edc0f58cc3061a420c4574d0d843234341fc83f724d632b4840d2e9057a235a461c10d001e007482a838b071e0e4c06c88c2a0ff154480b48c38b3616b483f8e0d0d5a321484088af0d32230a840c59b0b5a1ab464290830d320b7c497507f801e00840b28c6d20fe420c84082df1099420e16f88f2a10304ec16f8878a0ff22bc41e813b10dd415682a88caa0eb20f41c288b0a0ab415410b905d85320a5467a490190c224041bf892ea0ab02e405e80b725c2383443f505387e20f4c6f8434d85e20d327f6c3f704fa0b341ee83b705fa0bfc20b80cb01a600927aec097045a09b24f0c6a91eb91b5612386d4936702f405d8a6c935f27844d789b30c6a26d24b7c2cd12de0b1a7f4c0130012035a7f1d1e9223d373e0ba83770d660fb46e74fd9a11a07f27e6c557017610d27dbc16b0a120c8a7d6c0f91e313e661fd80f7040937861fd8de09ed702946214f6987e636e279ec5090b013b061e9855f187a3b040f84f338af23bfe1058bfb12f1))))) (q (q (q (ReplayFast.packedGroup 6 0x8da186c3ed22710c1e17f86928577129c28e8e7a854f4ec42c0421d854e087215bc6991b490a9e1ef8f5e843b086c10e82b683170eac85a40219196086c10e818b00420f4498382a70c960ade1109274854f0f44983821b042e0aa415380d10b52166c32788eb043237c41fa926b0cfe2212153c3d1260e18bc10d8217055202dc4bd9179111500860c588cb0436085c0109307055a36d41dc83df07ba02dc48182b7125e0a9c43c42b7920602dc445829b05760b641f3830711e20dc415b846712010ade05b8219042e42ac39f874910163734184830f0f020adc6754307911620a42ac838108690aee44588e7054f156491290aa8043062c465862f12660a9c1d583e30042088418340218436085c15480b70c5e086400780170c96008415d88e711ba0f042aa86e510161e4c200837104da491430d8381014a32dc46842bb8432003c00b821705b220a440e83c10aaa1b942e1880b0f2610041b8826d014a0e0465b88148043086c10b89390042222c82a917906e2119c1a342a78c5e086c10e821724ea0c1c18689390042222c14d8557054e239c470917922d6423c05b87c710120aa438b83d7120621f464d90171122412446f42a7843a086c93a82171272222c1df83e71be20aec1eb82a7120649248108860861b18bc10e821b24ea0c1c18682d91be220a41ee82ba861b087410d927511ba1e641db83dd10e10c1e183830d11ca3774409430d85b20b6c4124307842e086c49c86d111160ee41eb8903060e0f9c16d89710ab21dfc924881910b90c1e10b821b12720a6c44588e711c2423c3bf880911a61c5c43e839320a50aee1f3888b077e18bc10c8217211e4d8c3ff880906e21c5c67d911f12060c1c1868781056e0aec33f8d508043085c10d89390536222c0078017004200744a888dd129645e484783e720ce02dc40483710e2e379423388528f33239c40980bb22f1170e16c88290782155430d86e5248a202c1b8910c8317062c4998cab1195062e465879903160e144334347870a21820c5c18b042e170c0f0883907be4e6c1a348398b8607840c5800f0436085c00e8839075630e241cc5c30432086c164866903c20ffc14d87008b87168c2cd85ad043a222c1ee8b35031622d444583dd260e18bc1fb83fb0b8632741e0897a8b8720e4450889911264dfc2aa8599937e1e320c5c21b042e24e44458217043624e41df818b0b320fa4839878b0f1a1e446de874122d61eb42e1886112ce154c2b58dab1b5a06b42c045c38436085c1ef894c8b33220c10d821d042e16641ef82a9113202dc2ab912f086916661df82170436220c450841d18de224a0c5c371042e086c49c888307fe166c10c800f002e008410e924525aa212c0c581650b32170c75183df1d5e067427884690999212e10e83d70b32212a3ccc8cb042e1e64441887510ae22c41c388bd06e2119a45ec3bf042e086c49c84010f1a45ac4b388a1013a230a43ac217043624e444548578f32220c10c821b10ae21d41fb8fe690eb21d41bd85a90b36086c10b88bd016e0ab415483df0c9d22f645e83bf08021e343a0843511e2153447f48f1801e005c010801d086a41542a9894a90eb22f410d8217122a0f7c23383990552243c478887490af085c10d87991272220c10c86df22d61b4414d874d07560f5c163890301c21dfc68088bd1221206668089128f33087410b8e3310ae0d1c44583bf20ba45ac3c6907506e2107440c82e50f3242c448948198726206283ac5a30b36086410b92928eff0efc3bf505d90520b944b84857842e086c90482a90756215a64ed0730f1a255c4bd8dc10aaa4a0a49cc3dd127131be1fb91408da316a42cd86d09223224c95c891090df0ef41df886e852715cc149858c929b0aa405b908091ff005c010809d0a460a4c09281a52342075a442d2bf193921d605b90548527168c2cd8219042e0274296887484430f8c1d58c6f116a086c10e8217052608847d782a9016e24cc83a82db06e222144a684670bfe155c42e81eb11fd0a4e6378933075631bc45a85a90b360a4c2b290111f5e194c37890250e050a4e1f18c6f116a086c10e905d06e2420c149887111ba119c2ff8557108607ac468508386e20eac63788b5043a085c1fb9083260e1ba419984670315420e07d800f003a4efa82ec3ab0b52166c10d82171116420c05b82a90ca64174465508387c6420682a8956a0eb0b6c442894d20ab155c21a4c6f98de22d420190538b46166c92292d501421872637cc6f038122d641782b1856222d4499497586e60bc494342b185ca25d416f82b107c2232c7afc64b260d0ac60868347116a085c15888b111960b7c49948b187be4e6a158c10d24120ac445a88b105aa4b9c46b48b191560b6445842b18436085c1ef864b056122d637a88b5038232ae1f98c6e916b22d445188b511d616a42d1866f021a49ac10c80e3193b327415f8caa9db3154c21a4ddd85ca0b7446b4dd3878a4292290c5211c9d34761f388ea908b0e141c08844868f003c00e80d70436085c68e834707be0aa268ec21b042e0f5415481c09a1b0efc2ab81e692cf0a6c4b34cdd99f633741e788b090970e141bd884a91e30e041bd88f085373aec14d4d098a523a92680c5a30b36086410b8393252533ee1eb8cdc8dab0e2c36a4cf58432086c1498fe7068d338642b92e899bb) (ReplayFast.packedGroup 6 0x14f6207840d0a7a1d440fe48fd878241ca3b7c40f081a15b4287876f0f62239a479c959079a10244bb883101764e4208ec09f023923c604f81da91d718d484748e7881e102c0b584dc91cb15dc7d848e1879e39ba46fc385037e337c36c48dd869200aa2d4d2e30b51235e1c58fd291a709f41d682fd055637bc0228024919f158c11084ce91970bdc9c748bb9c3e374a45bc22b22f922d67cd91bd069922ae206840f0edd078e1dd813b1bce078a453c37b06fa0ddc51148a39a1e345c2238d1091430f0488891a6912301b43ea488b8aba1bc2444c4a31e6202d2441c145094521fe2b98193041121e60c1904d03aa03ac078829a90df0f8486c4861804a05940658e9c847f0ec46f94059857a016411f400f801e3cca429c00f10c121360078dc4811b003c0464179801e05e2422c00f1bc1210e0078fec907b003c77f4835801e3b022d0c00f0b41128e00784a28023003c008482f801e229a414c00f1b6d20860078db28f33003c3cc4437801e10da40ec00f1ab9206e0078aea9027003c67f44a9801e12a20c9c00f032520460078cf69003003c400480f801e33423afc00f195d179e0078c948b5f003c40945ad801e32422d4c00f1251168e00791a48b37003c6444523801e3102233c00f178d0e1e0078978865b003c4ad4327801e253a158c00f12850a6e0078936852b003c4984293801e247a110c00f1235087600789068437003c4b24219801e1d7a10bc00f119d070600785ae804b003c01240d980b63b5a010c53f0411007601a8890802f03e4952400f803a036400786fd04420cb2007c021003a085c00783e1043636c47c880d9248a0e741ad8d43065a0fdc1b8821700ea404409b82b1070e0874379893310fe0a4c0e086c51c81003e00e8db101b20ac41c38e0d001e005c135861b014a046434186f30c363e446d89011026e087406c821910fa1a54261868105960a4c479884d123a235c49283830a2635ca10bcf911b62404409b80d905620e1c196821d0432085c1368271073a0fdc341887d0d2a1bcc49982938382237c45588e1077a0e1449f41c190860b4c41e4021803a3e442cd85ad0d5a25ec41a85a90b36085c67c8021052e0a2432b8d4c803b007406cc8dd03810076445893301b20074149829500420a6c1ed8df104420c9c86f8956864f086410b8371064e09ba14dc84500420efc20090df0f1a1d042f342958dfe0a4e499829b0de608741108cf4803b03642d182950536007481088b4803b0a6c10e886f001e007405b80d508ce02741b88123111603841498435080214c43c58dbd03fe228a149c55d05250a562d1852310f2085c4978295016e42ac3a4880b1bda373448186950732454214ac92f042e0a541cc8cdd08ce2574899881a852b24bc2cd85ad042e23cc356869919f2321414a80208b4724cc44180d90b46166c10c8217105e09bc23392931022214c44588291042203c64d8903196e33ec1d58ce09023222c10b82b1043a4824408895d103a1a0c641482f91160e641b885a90b46166c2d6882f1112087445d90df128d22261df896711fa24aa417c3bf07320dc42cd800f0b5a154c200878d0f221d046e087ad1b5a405c09b882f12061ab44448ded0a3e22842668ca9084e059c05181d6905f0ac44178553086a02dc81048838b46166c10c85ad042e220c94983931266232c35f8d43116e234c48948cba092088437f48b78d662582441c0d91266222c37f821d1196207410e88b71105207615880b70182408440e4883801e085c00e888318e522de10e800f003a0a5414b88e51906220e06a846711060dc476c88b691cb1a0c4788371248922563598d428a4708740e082b11036119c1c9890b073223cc178809d06e21574091852301c2248c7e4889505271bcc14948df85a6008206cc8dd01b2237c1f2891691bf070449940d9838203641c3c933070e3474441882e91bb0a2401048d385c20082429c2df00411c6e2a78e308d8f059c7ec468b8c6a4d8a2f3c853128d14b62f0802a89ff36f475444638a5a393a22fc4a70a3613ea12ec22f21d108a6124928a8103308c8528abe806f09cc01f826e805b00b46a08037098a130c040403788be32ec690803704d20974133802d1892340c6898d410102118c7628cd31cd6328c03684950faa34fc26985e6805b09a412e82671892340c68982291d8a334c22f8d21005a39ac651806d1ad61b1c6a1422984d2312412e8d0300a6099c6898d3909fe117c69040818b96085c6908d3904d209741338c491a06344c229802d01021c7438d8e210fa641dc73c8d3f1a861a2c0bc82291a79234683d82088b6f00b42db48bd85fa403244cc5a50ca5224e0e58ec888bf013422f4891824e1d5a3f9c5510d321fcc705487d87c246222fcc207040a14fc2fc44ff88a613fa43ac00d00120682438cdd51c3e3b7a433c27d18a521861fb827d058e094c1ef88612452241a430c3df07ee09f46b48e6c90bb0e0415348578f8a160a0d6c3bf0f161e346de87411b5606b40f3484b8a3e278219fc561067d16ce1dd85b2907300dc20f435f87620d7a17ac32d05e916ae2ad85aa904b0ecc4bf435387ee0d4a40cc575249d205688c91ac902715d4649431f82ae0c7a3ccc3d91af110de64884368eff0eec83246d18b8a306a2e1c37d1f190d1e1be914a8093003c02442378b8a)) (q (ReplayFast.packedGroup 6 0x22ba43fc55f187a07c402183f910fe02ac7554869a02221347064811865a234a010cbef1ba2400c0a985410196200401083b1026a204242ac0cb123521161f8838f10b520c61eb822b05ee336a40ac22b22d51e961fa857910de082a3c1c385054d068681681a1102a04ac32847518e823704062453d8f161f143ff84010917227c36992c4818b0bd41e68559223e07a47ff8127005e0312207c5590e7e1ffc9dc908e82c305847c7440da75e0e8a204c0b708690bd64ac840910aa0bd429e8935077e2114479875110624aa407c8869217e145448c858509164d4a204c40d108a0bd447985530812462c48290dd10d2247c283851112c625042538902881b0bd44798553081e10344be89590f0614f449a88f3120e25dc3d2883105ea41a446683bf108a215471a92a911da21a41f388578a2a0e148cc47838f06215a422c88d114914f629e888d114a438c4b1885505ea23cc2a9840f081a141c7a047a585ea23cc2a987a48a7b14f444688a511e60bd4161883112b216149d988448a7b14f4479488d91e615ac17a855311564cb2204c8f30c5e102242cc52b11e12156479856912c521461c491fa908f2494105483f877e05d42b68fd89077155c06083e908690c4e256913e85eb0bd4189896c841b15dc158820c86270c4c4464807a07643b2240c5c70b8a21f221cc43d130d1026204840d0a9e12041d1431388720c4c29e8db112f914f628a886888730c4c204840d0aa214f42b18f910a2a211c21c8e0b03de07c440380b707ba1eac41f88ff10a910e67c885510a06103c20688470a22141c705885110b21ffc21c92bd1075245e2b588e58aa2160a29ec313201224d46d783b902aa1544281840f081a23942b583e90a7a1e0c0b3878b25a20762472cdaf0756239482488a491cb141c4b1418b831636ba321c1530c86400c2518189010a075a21cc577094e05340af890120c60ac4012843911c924062bb84a70ac6081c3988ef9056123e61ee8fa8918b034415648b99d2a40ac415c47d0441208e2bb889c86270bd4189896c8f4f147475e44898ca215948f7887c8817058419f8650862723e444687a712fa102c446840f081a0c4c2b384891149159e2bb82e707ea3834808884d04110c4e49a840b111a0c4c48f85670ad62294415889d12ee20c435488b88627102c4468823123e15ac48288a510560c4c4bb48b990fa192c16f88cc86270eec1f0901120a2389409b891911da47c490e82f10f161e343c0877124ee09dc18988cd043e192c155489d8aca03e4103873120be031c158482b85ea19c4381482387022412205c40b12c51e9e47987a71f2224123d3c551275512262b58f40890712bc0c7814b1e49102e446840b091236c424188230f4e24ba411d00902aa120c3d382f51046252417a89270ac620ac44e863b1c6622e244ec409081a2404941482b85ea02dc05e81f507ba22e2241c82b12a6055417a89690a9e15a4204840d113a15fc3e387a9090602f446283dd03d9227617a89690a9e15a4204840d016e245a244c40b05ea36c47198daf203a0eb41d580cd018e24a424487a712a6153c4b447a785ea15442aa8948891302dc17a8409081e103449789691292227445c856d0c761e0c3d38488925f15a448f492b813a07520c3c17d030e128a494cf43124a200410245f98bf2249607880eb004921de1fd84670409102e205886890db1ecc1fc8563040a082c0c685470946222447347b381e2411a205c7b302d6102c436816d10ee0fe489b440b8f6605ac4798569124a22940b6816712fa24642058f28924b103c20685511e81102e1f0901108160e1a491c551186a382a48fc40f081a3d0248bc5812766120a205c06d0812102c68f84c11a5923fe31d84888f6723cc2b4840b081e13743d987c90b0223e62a7895891e70bd44b648e7844207ba41ec3f9001d1fde1e983f5001d1dbe6f485348e4b0f4c1fa883c85eb0bd449a8725111a1dbc37b897c8edf156c727852910d23aec4b185590ede229437c82c311e51c9648b81e11e5e40247c886f70e4a25f447f88691282241428583830c161a642b688e70fee1b72422c409081a02ec2ab84828f4b102420688f88e4b1be44bb42f585ea2562385c55f1f45117e2b7845e85eb156c17a8e4e88b70f7471b80cb03e2034c42242f585ea22342af851b12c63cbc4a085030a5221a43858385114a15cc48f883108b61e9439e8cfd220a059c09b87250411247e17a888d0a36258c281852910d21c2c4528fbf1f16233416988ec85eb146c4b182f512ee3cbc2818557077e1d44418852910d21c2c1c288a51f161bcc476897d07ce41a42009363086a23343c6891d8c5e02dc3fe8e4322d5116e204840b00f6116a44bc6bd1a850bd617a8e890a06225c38589179d76258a385c56d11ce1c2c8b448979d1214a443442f5912e223448b88a505ea0fec16d88ec923705144084917920e25f246cc1851031225e46c8f2f112e19c4204840b1a4234ac770926c91b31d444188f2f1f1619c4204840b1a4234ac7708d3b0c160b6c46c49158aba1bf2483c3c10aaa241a489c42320b524461c28fcc921f0e842e1490b8d7a2252483c409081a18d47c28ffe884b10cc4c3917713fe12b42578681252a16b42128522920710cc9644901900e1eac24448ff914a20d44464751881210348c685571f0d) (ReplayFast.packedGroup 6 0x302a2a1c37906fe2eb205ac543016925a613e896892ef00f43284693895a1a4a4b8c4930a0125b6069822d055925a61ee9158922f20243d6891692cb0eec54c49498fa21e4c83048f3831223ca481c0cb120524fe3258dee8d8f25244b28e331f2215ec363854f147e0e1428a893f05ca0b641ce8c21172e259e33492628d8f0fa42bd856b07ba1b1c81c85810646038c3e881670f26129c2b18e9321aa07c4430906114522dcc1c2934304fa15d421e893f175a0d6c28046c787d215ac28185110a2a28e4514843307760e042ba86c71f6125964a4856b07ba2fe42a785830f8a36f47548b8904fa38cc5198e4b17aa3a4c86a859b18a5254e17e9274929b15442a78c22929338cc43b8afb14222c2428a854f05ca161458b82d90f8e1f4456f8dc10f2625247c88ae8929309f41c283dd077618fc705921d07c62c64579864b24c635a412e8326928f01d41364941845622c249fc3dd0ac607c468a87030dfe130c325887c926b473c43e493384fa0aa2494c3b317f623d2483c57707f6082c104818f08cd2406124859b1cb523ce0bf802491a31494012808d202922ae15482ad0b8a3dda43bc87707ba0416082838690ef4354480480fa0920ec40c28f43101d20a6414821b0b7627a437a8876905316ec10d86f7105223cc78a838f126520a62dd88f3105240043fd89e91c4a22aa414c5bb10523dc446887fb156520a647985bb0436389441448f38b76086c4f486f5128d22ae55985530162160c4558c1891a32f046478a4491571f1c3a08dd317810cde2648fb5066d22661158de5055a1ba48a347fb8b7640243fd47dba25202b41db87db1dee21f42cb889890ef30a41718b5e8ff7086c2dd87fb108a20a637b8c27016220a43e28dbd161e24a4522482991a2160a3fdc21b0aca16ec3a5c3f51e56417c390c5790e42168a2ddc21b0b761bcc43b45bb984e23cc600887713d2241c10d89e9105227a449a88ab0e961fec16c8b8f15ae02ec2dd48299832153c42a80b1161e160c95b80e30fa203845ce879304fa19a416683f717ce4d4c1dd8829178123ce479894d180123ce43b88f313d124d671a893491e7291428a88f30b0a38d433487c501622c3c9318dbd1253392c5f3490381a60092476ce25161d23462a78c1890ab40440a888551c191fee53b8a5301c64ada3a5c5530a9e2a8a322c64d0c8a070227fc27f2009086e61589e909fe086c46886f913d21fec27f821b11a21d2c1f9839b10b62504476474b8df224fa10dc7fb04360f4480584ff043627a437c89468437240c43b821b18021d2c455c9e91566253c334926318322f9c1bd8fcc8e973894481421b920613fc43b821b0ff513fe3fd89e90dfe1d2c27f83f312522d641cd885b11562ab2494c9e90ff61bfc3a584ff201224a227fc4ff16b20b545cc44ff973a40244a989490162154427f495394ce0b5453b494987ea36e44a4895314ed252616a8b5e927f24fc5cd82e3164524fe16e82d516b523b64a48aae8e97309c49f86ff07a21fec3a590011c4a02c4476474b927e1bfc3fd89e912ba2c3c5ce8ab31d521d2c40a874c927f1fec80486fe91a3241c600482987ba09f40a990eb073208ac8dc8de510520cc243bc9e9127e30020a2c3fb04fa0f744ac814510ee119c400919b041505160bd814511a1086e334821a92c70f140f449619d5236f43e2856b074525761e88df6843708a410d495b8ae634224acc3dd252125066fa89409253154471280b10b061f1c3a08929156523b62a888ed119a160a476c55114a64b3c47649578aa2160c70e853492a72c8c90c8b6c8e9715445878bc10e963aa24a8c7411b7525065af9219178113fe2c1903f0f8a13fc56548358ad61c6475447fb985629143fd894d106924461f28be68ff720d43fd8941129e27a449f895112222aca4a8c9510aaa30624a8c6691cba0e149318229033e2f9c86a88a1004a1a649718bc0929f0fa45874911922230623fdce251281116e2af845a85eb0bd43fd469785ea1a5a09cc2f50271001e17a80068e0b0bd4382459185ea1642383c2f50e0d1c2617a87089283250441a494d920e27a2446c5a904fe064a41aca45106a2234600494b8c161b6a1aac3f307a209f41aa8f14911b223437c89e9156630a490d8c1892930b8c5334835911a20d460086f9111a25245878f2f111a27a47c7813707e630a460782e310b62d7c1b888451ed209f48828be717821cd41789230929327a44a3cc2905ba2e7241ac88d106a30024a1c5591f35250649a89e8927f0b94614493787ce2e7248dc47d22f5223648d89e9111a3894479493585b22e72499cbe312631af4497d2011a85246e446891b184a1fdc52089e9155a1564126920b177d24a687f917116a1249e1ca90ee923f447435c491b985622344f48a450fee2acc28a85850f8e1d048b88c1892330f1c2ec49058aa62ac2446cc27148a30ac4f4888d12062c3c48280b1120e09f42a88583256e1f140708dbd18a6430c5f3490785be2d7a482c88d1801240e47989e891ff16ec08892b691e72e7416c8c00911b223461348ab849a48645df488d911a2c3c4558a4491e308840f848ab915630aa476ce0b150123366fe87c6911b27a45228b0f18562e744468ea89157154428a9343115e2f9c3e3838f1b82382c8fd8bc0911b36f444648a58aa24eb4457488d8f8a))) (q (q (ReplayFast.packedGroup 6 0xa6c308847d093e1a043e146cd8d8e0f4416284071fa212ec37a81c70aea0fc41fa8cf70d9a140c45b46cd8aea35ca25dc6c707a20b1420381c707e2344c6698ca31a0e4bdc68182bd06822dea1a1c22d235d071e2ba86c707a20b1420383f50686071c728929900d232a433f86831d6e13bc27a86cc838f1b1c1e882c5080e0ec46cd8fd1038e3f7436382c506860f4420383f11b36340447983b3200a02dc48d86f502ce0fd496b84bb0a222a026cdc40707e20fd48ff8fd086871b1c1e882c5080e0fd42bd86fb0686394494c80691952009437680b31d290d0e36382c507a2101c1f883f51fa247fc04b88f308fa43b47a38ecd1946344c6818d4306860af45bd4cf7814a08b401d82ad0d0633dc8be8e231da135e65018a4d1bda28a25cdc8d91af23b42410c4ad0d7518b62ba88d9173601ac0348cfb0cfa18b44104b9b91b22e6c75b85fb0cf935e685482730be220826a8c4a70fc235cc05248b78b0a1f143e38dbd1b8235445ca8a1f15aa4d0c5bd46119c223abc30888b69ad7308c6e98bca88f7147428f84a71ad611ec116803b008200f415982ac898b352c26286f09ae7018c0338fb09ad73d846aec0a500ce341a56ec575130e13ec21d86b5086d2b5656e900f15a935467548b19201e2ba253ec629222929be53e8e0b14dd0c1e2568306897716143e287c71b7a1d0425d433784560cda46cce2311b1347624e8f47188a16b268bc57519fe12746a385010d6e3242683c575093a351c76685009a03491c7ae8e23266533fe2198f08917b064445e4b9b9c7a208246cc8210be609ca41bc575093a126c72f847b1fe50c1e35a8306904309cc46c826c8cfb09cc13685cb1e4512ee5cd90ab03d20f145e542c58d8e12ec33e84030d8e19c428e839b05120b144108e51237e1d6e9658e97087a01ac05586c707fe0a2406b85631d2a12446958d030eb634fa410c39b01be3f4412f8265007602940338f09193a3cac2608820858b15d4338851d071e0ffc14484d305ce082429184ef09e208b46a18d2b19e617a41628d3f0eb6340c130825f16b21a149658e171e0e348225dc4bb0cfa147425386c7071e0e6c2ba8837161646fc9658e9700d601b42808ecd1d1633fc7958d2b1a06312469f84c11e92112469048378aea037c7e8803b1ec202940338d1d0a0112ee33e86c708060e3c2bb820909e2350c27786c705ce03845fd851d094e140c14484d30a4608b42c28d2b19e61f2c2f48727058a36a474584bb016e011c98d811689774b2c1568eeb00820ace15984ce858b124416284bb1de6340c6a08cbb00be20da654c8f50b4130962ba849b08fa490a410cca31a0633cc695935b1a4119f625386c70cfa100c1c7839b195220846808fd1011e309473d4ca98d8e19f42018d070d8e0e6c69c8d170a4639f46544d17851208b468b4d1d9d9a127268bccf31a2e09ac0208d3b1eae348268bd2cb1892011c6908d0f88a6385a683c39b193908be11782708a4715d4104818f0a4520861e8857705ce08240c78d0705ce4b2c0558821008e465a683c09b04ca24a415880ab055121de3648d068cfb1b1c1e883950736158c86a8e9310ee07c443084a70d8e0e3c1cd843900d219f47e84d01961639ea5c7ce15171e0aaa67fcc9d237e472c9654cfb80d601841394cf7845a09ba67acb15211e295a675cdcd0dc22aac31a8abc99c30b9c3634cdf8b263ce266ec3b504fe4b7266dccdb1b3619dc6d14cdb8cea19e46ce4cd19ef20ab265bc62521d932be11591471bc932ae7118e9109f932a68df92ca993b3f4406f8c959fd24702649ca11106a287a51ec5510a9e28f2648c6290cdd322615785d1055131362ba8c4d076d1a4634883b6972b15442a78b94990712b434891750381313634884f709f610f471d4c458c2e49ca292c5251cf50f1e1e383c515392d8e178813b16c5310628a8a32909715844254c3d87ae08ac1c5919d239a25aa61cc51113b930d621980271e1610924b5c3d712d53096761819b0036035c06f46c78d8e4c4c7a54c1b8a2a28fa5f1c3e515e52f1e1bd8a90977f0b6453d4b9b94b63aa453f48ff8aa623fa46cc5cb0c391b1e7a592f30d8e23642ba864b07be158437886a50d3e16b421b843b094e16bc5cd850110321adc4df4b9b886e10ec2d685750b5e2e6c0348eb691b33d2c979864b0ac20f7c37886a50d3e10dc2d6843b093a236482889be97370f7c3258669116237bc24e8b8f808a39f25b6cbf91766374c54f4b599a5634ec223844f1a4201046244425886615d421282b101fe4c82591c0411a952bae10b86f0955b0f9c8304aa3891a139254cca991546111c6264aa39a5e11546234a999a3e34942278c44847308e41554a8195fe38c45ec4a77873243c2533c3e920c105461ee8025120605440fa4a53842e1222520c3dd03e128ae2b590a694473bac21e80611a8e14024dfc6d9073a344a453c07503891b6636c88a7137d28860cc8191004927fe1158db493c3044c62149bf870a0e0451046d9914e28ac1c18ba88d8f1b1c4ed92f321aa27941ee857b126a1b6428a8daf13151b6620589cd07020eec2a786d9267626941f482a68db3102c4e683810d2a129c2b285770a9611ec23e8217056210ec78d8501138e1abc1f386d91f8241824bfc9030e8d25f635b86b51ce525ee2a18a2f06e628a24bccbb3201e) (ReplayFast.packedGroup 6 0x4cec37a900913e627344cc8c390dd5095e4f9916b1331086612b8341094e1b1c01683d10aea009c1ad851d057610cc75e8d731d6e19fc34086650cc210841a2846d038233fc10c86b51c72132a1add1bf04560e5460180a5087a0194999826e81673704059425786821b1c016802706b6147412b435b87ea08ac1ca8c030b5206540524257894e009c61a842508661a0412b4341811600b436386f50682262c4d289f3114a27321a9c51513150d0604586c7005a1bd42bb8725131627cc4e6923f13310c762f984f686070f4417b88e122ea23d40cc897d1ec5026e4d2809b07de271a12bce8b0fc102ce7dd8950813728ac4d2404f9c463d6a016c6c707a2495401640318d6a4992016c09b0d8e0f440168031009e01ac1a2810b1c7a1b44059859d116e193a027c04f0d8e00c404d8e6700c23a5c6f283d106a609a408580b3005a0d14368857504ae0c7475b4257821602cc36383d1068a4a64070808b092a10ec1a0917f0c9e1694181917507c628ac69d8d3f0cee268a027c02d04e6013c3098256868315d41a286450dda49fa12bc09b006210cc2ba92991ca200b436382570026234404d88f10061095e1e883451d663ada027c09b006200b431640318062013c7a38e230939013e016809b0116013a0e3ce4321b60aaa028c4810c39013e6518d131a060af44dc8341009d00c601881c7230e17ec02841c7805a00c4139861300a310cc2ba918719fe351c64840318aea00b436383d1080e00c497b8f091a8e29f424e40318cfa1492016c09b0d8e0f440168265006201841a94031805a00c4363839b01360144219857519fe126c23d883680a347fc6ae402d8d8e0e6c04d802d0aea2c2c36383d109a615ec6248cd300a2129c0e38ed11a563b3469f84fd2152340a0e3c06d09260d1437686fa809f26f44ce871b137100b60e386c70736022c14489851a723124253804f1892341c12b8e23005a390c6818d3b0b6e3482027cca3009e134c27584f109de350c69585e91a56328c784849d086218a43d087651da6445468140318d8e026c04583ff1ca208b41ad825f007601046818c7d1a4233cc65182bd00610d6e363839b01363b0c72886110d8e0e6c04d8ec3045a39440458289130a34e412bcc4919a633cc6838e23087613b41388d030c3a350c2f585b111b9026e82886c707ea0f442038ce10d8e0fd429186c707a233842bb83f50412063c5fd809b0b420e54348857b045a0aa40218047212a1bea04dc5770d8e0fd4104818f21c6022c4948257013609ac4c2862b09de34e212bc08b0d8e15dc1fa8209031e24a45fd835b04ae0984711862b0d27129c3d3462b96b227721adc6c726c2159c8718ce1076a0f442bb83f50412063c494822d05020e54138835b086618643098c83038218ac15680470a3a21ea315c6e90dda1a4c2788e4886b7022c26989851a72312468184f109de014c6a188b71a5617ac248843106b634fa2f2d0c504fa0964124893321d2240c92f832c8a4b236424e44fd8bca10c41adcecf20ed0d6641084fc86ab23cc29243539c9a3a5c154431d916e490218dc3f11ad10bfe1cd82728473094c17f83b681171b1c045893b04710ba672d82531085093e13e83d1171d08e60458e250d8e3c541f9827d07a215ec17481010df60c6c93a8d6906a60d6417e859b116619b43af864504710406334824f02023a3218dc57b0d8e022c17484331c4a0fcc13e86fb24ea129c037c57500de041c71d85010d1e1fa454088b285d31b1c045857505d20c6678a827d07a20d6c1aa835306b23b4424a88b285d3022c3638f1507a20ffc18c8669116619c413e82b50512096487490db19e60ba469043198d8e022c18d8e251e2a0fcc13e83d10af61bec64e83b70c56445c18c8325063a1bb48f782a88c570f441f9827d076e041c71d85750d2215842498971241e204218dc57b06361bec3348e8d020e20ba18dc3d107e609f41db8e251e2a417c2b28e0d20220c6c70d86bb10222a8c315424f886615d41f9827d07a219a4745824f1d1a22cc2a48107076e0bfc71d8a810d1e25c2408c57507e609f41e886910a9601bc08384910b362044459406f8aea3a3472d866d00de3b8c2804811a4be2a0217fc2ff04aa2042540ce3b23a6140235dc575189a1a4434792390d7610ec27c4a238536077a48dc319055123c658582ba916f158474a48078b8a488a3e1c3b5026a23d23adc51d1a71184621986108d9b28fc584934317c1184668b8d068977165c70142c58cee34fa0cdc51f1a71023e74989028117022c36383d1058a101c1fa83b30aea10cc0cd861b011e4a6467d85a10cfe3ada047c6c7086615d41e880df1fa233fc24d8c25011e11f4478419b81161b1c1e882c5080e0fc41fa84bb0c224a6496580610146066c15d46119d2e01a415d44bb8116071e219851d106d022e36383d1058a101c1f883f50aea071c04584bb0dea1b3403091bf068a192434187ef0a3e18443e146cd858a071c04584bb0ce21b1c1e8840707ea39443ad44bb8d8e0f4420383f507e20ecc2bd86fb097601841a28e970dd20aa413492cc897715d45cd408b838e15d436383d1058a101c1f883b3076212ec37a8fd1011608ac7d98db50662173433f86111446201a045c6cd0a3e3f44366808b0d8e0f44162840709761bd40e3857507e232ac0ec8c451b42)) (q (ReplayFast.packedGroup 6 0xfd40c78197116e47dc23e828705620edc2118913251a0c84263497786c600b44bb89c7174a268e1718b2892ef0d8c4bb802d0a9e261499e89f105ae26da4c2c93f134925de2c287c70e820d8c016854f0252159c4b5893f165240cc53f483795be2ca453f856b08190d8e09482c30866153c25382bb0a3a3af40b3883706c603849758a1115be22dc28a8491257525c6149913e92d726644db8353260925464d98999018226da49fc2d505ba2da2489c561122521265bd934315bd20fe6118b090ad61e0a3c3c1ab109119862b582a6898b19843c3404b8096131219fc3ed107d078e1bf81e2835b154c0d6423984720cfa192c2d9064908e6086823882033b2c080408f87ba023a49ac3c516c524a61eb8fde8f4b0b0c3d248e187e223821e3c3bb078d246e1f48be291f70f7c49f4839805a20a236ac3f70da916fe2df883891e33c5413e83f307a2246a20ec3bf0839237e1f48fd88c83114432048dd86fa23ea3abc0350ead23462b69036918b0f7c32586f08b5f1a7c35285ae91730b4c5ab48a7877e1baa452c3e707d22b7a44ec3850a9e07ac86f8ae926222b4a43dc3e707d22b6a42bc3bd054d210e1f389c690430f945f5432f877a0eec1df8a1914520cbc50147838aa21e0a408c55107820a9a3f0c3bd0dd513f62b584fc8f430f041df8aa88f070f04375c5150f051b461f38b968cfb154c27ec3bf054d132e1bc84ca884315948fb878707c240ac1c386ea8657280c8678a18825304a433e832b0842287c27e8ade8d8f18d494144fd87d22e542b585830fa21e4c31f87c51b7a392c3e38dc1172e2dec5b98ba705ee255c8d388fd16521a541b88fb2865f15ec36380d1126a192c3d0432b89fa0f8433e832f07d204a42bd8b97143e145442b854f0b0a4d0c1de83bb0f922dec5948b730e721c4c19546518aa6153c53a44fd825219f419783e909f90cbe094842115bd0cae17b86c701a224d43288695026e0cac197935911bd19f60948b88891308842444309877e36b40d59072825304a433e83e70612153c2a9855118462aac42b840b07762ef2353c4c90d2a04dc46f43098af61bfc21081290cfa0f9c7a586d10ad64adc41a858301c21f146de8e4b03fa0b4c0b38309005a4be2184c5830fa21e4c31f87c90e261ce42bd851510ae0ee41df8309166e102c53643098c960c245d68a89126a034434a8651023e0abc156813704ca0ed41d988de86131a9c1848a928da30f9c42b82d905a60eec1df89a515a62ba452d822b0c962312291c523163119f633e854f17f119f62bd86ff025219f41f784211456038441a86d11e951f3e2b283e11c1a44a43d3c0af116d1e869b486508da340c42c187c90e721f1c3a089db17f21b445a590cf153e15948fb86eb0f0f1994396c2170cfe21f2375c56523ee127445c843b14a51b4662093111766323c1c18a9f01a2194408f8137114d1a9e49a86a70d4216be2d685ae8d770b5c5a546918866345a33ec42115f504a651983e70842284409485530a9e28f44fd840b144a19f48304129884228cc50884d302522934519842114221a447a5868914511a462b585830fa21e4c556468985a64c4450c43098c960bdc4ff822b07160ecc1408f9506d21adc149412987d215ac2c187c51b7a07f43e887930f8e370495b80e707821b8c47e82b90f0e1a2418481288c53038416086288cfb15ac3c587911b7a1eb40fe858502ce144415d8a348c5b2f4c29a8b38800f1cb4003462b824634fc7a38d028c5332d424e82bd1c46357a309c9570a6a18ec29c8f808c232d2c54f906917f1108621092f288f71a543179100884311ec2108611005a4c8c4e346118aee03e444e90bf23e213f650f85e914fd11ee23d802d08420b4c27e447b8aee2274210847b09d617e4241c2d314d911ee07c90bf0aee227421084830bf2184432585150b0a1f443c9847a8c230b6c55e45f987ce17a61df88568907280c1ef83e70aa63d2c3258a3f145e0dec21a8561262202dc378839d023e1a7c8a187cf1a391086241842113b5120e2bb889d153e28cc24185150b0a1f1c3a08bf90b6f433c5a54483890628cc2d48a9f191e2eca2d4d3111e9516961a592d68a4b20543e345238782215a27ec2d9136d13de50990cf13f113ae1698a1888f70f9c31f857709d62a248ce822b019e032485e847a89d70efc88744cb877e4872241cfaf0d8d11ee1588208816b15dc24180b5019a031c49282b1040d02d62bb848302ba17e41588925016905761ec815d03d9109607c90b51f5a0ecc0c78195094640144734421805a0c64016932486b72da431a8b6a8683308466c8c22867f0c945c282e3163d0c9616e82d5168d02d610583b3016a1cc218cd327171108e6172908705be2c9a08ac115188505e601d897682033a7c0bc408b84de09cc01f80a480df09f411c402d8d8e00b449d808b0d8e01bc37a917f005a15d471a8101130a0c64820406f80de00b449d86c680df1b1c01683f304fa15ec03791fb0df6377c192833e80df1b1c0168e2526c201bc2ba831880df158425383f304fa0f441db88b70d7601bc551848f1d19086617f80a30c36388c4c6402d8d8e00b410c851f094e0e6c8fc835b068245b40ad868312d50d0610c851f094e1b1c016835b06820bfe051861b05fd0d6e2ba83459c46013c4c3434181161b1c10c90e3005a) (q (ReplayFast.packedGroup 6 0x2c6e52f82e11509227604c889d1e952c2e2b5854f08d52b5613e8c6e913b2b5404c8b0b113a4bca585cb1b15aa2c2c0254b1b95aa15ec04c8b1b0dfe22765798a5b15f60f9444e4b1b8ad62b5404c854f00964bcc47d80b714fa1f143e38dbd0e82392c549930d17a92c2e2b5813d14f92b56568804a8b6f16dc54f48bd87ee09f41ef88fb10a6033c06480f3004a386c45e4ad181f648b204cc04b01322aee8728a80955b3ebc37d45e587e6216c1e988e90bca19fc4594a8187a64d1c74984a292e714d47058b36921b1f146de8e4b17d504f63e287c71b7a1d047258976813324340258099027a4d14451c7c70e820c82185c863219d04f61f983d104fa2c6428a8aad0cb50266451890d0096153c18589730ad6043455f8abd074614543e487390e26091c1c78c6f076a0a0c1428f1301323a8c35b8a890332064454040998706134c1da8f131d461abc0b384f509e21b6c0df81c31ace354c305813d013125ce28a893e861715ac486804b0a9e25cc1858515268616043e3874112ed0c2e2b5854f061614542c087c70e8229bc470838905ee0a0c14290d10daa06640c886b715030124012430b8ad6153c28a85810f8e1d0418549738ad6012c1f9854f07a209f454089730a2a16045298aada3f6459488b864d1bbe447410e80f312dd25ce0258a810a9e14544b94a8190a22a04546c0fb10a52a062b590dd179529f62a78581262a03ec334918694df3e6c8678b3694a71f143e38dbd0e82392c51acf9b1759289691f9069166e0f3483485150a9e22bc9a187c70e8237040f38dcd026e1a549c08b3e943b24fc4288a88942702dc478490d8dbe15ec37d88a3809620de3c483f301f619a482b879d8242048c01d80dc8f130fcc13e901a8eb71a647de46e7890e11dc45b46a38a9e1eb43c48ff48d2318e455d46138c7630ca2a6ca6d05aa26621abd0ab0617433c5b541ab82d20df43ce4129879618ec86780c10e7e1d1437387810ed20c2a027c09304e1012e0278b97009e012c4f2802d05aa2d5a062c553155501461ca82728097013c5cb812905861d6c02780c5147e2c242a885530a6215342ba81291556308c1e990111c1a3ebc205848923ee3a4c09b8f35177a306c2518383269e2f841f88199076e0aec7688357181a012c35b80511145031609482c3009e2c240278a3f0a2a013c3ad8c210ad64d0c95986a301c203140278be10252013c0b3875b0d223034611860b03562aac7d782d716ad06ae2c087c90e261f1c3a0816721ba2ef41c482f710821abc95586d703561a540f38fb307922d5a062c56b0b021f1c35192b301ce03946e08cd90e8204340278613121a2cec062834b1519184e027861302511d6e09482c3009e1d6c2a885668eb7306c584856b0d9a16043e385670c2737048078f711779159e37a8c2286a740a4959409b8a9e184a027c353009e00b404d8a13255a0c0a1a9c04f005a04a42ba83530e4a0a1a1a9c04f0a9e159c1a9883513f1159e027802d0136153c2c287c71b82159c41a84748acf16143e38dc1009e00b404d84f793e614d44db4475963214d45694303974e14d459442e7816629fa027c5670606026c094804f142620dc56f83f51b7213da027c12901360c0c41b875b0a0628744fc83f50aee0b9c07582090562025409284a708ea013c34082be943b41444fcc51514211d6e3ad8302906f27e441b8a138a2a287a4fcc8370ad607dc4c2c54f0b061f1c6e08ba7143e21247058362906f153c1f78a2b01c2352232dc985142118ae58c8ae924962c5a181d315060513de2c287c71b822b541fa857705ce08240c789250e4a16143e38dc10a9e29bc31584f7045a45aa181c129013620dc32d83031f2216143e38dc10a9e0b0c48ec9f916310c0e094809b106e196c181891d07ea36e248ec5850f8e37043a08a5b16320c84847891d21550c0e2c287c71b82153c6bc87dd06060fd42bb82e717f608240c78925043a268a181c30313f3382c57449a38126049232dc54f03ee196c4248a1e8cb7153c314c3ef14560af6314865b057925ce526934317d924fe549934314050af607082bc906f4c54094884502520e3c2c287c71b820fc404d8f71080e0f446bc87dd9b821d043ee8abf0a6a29b23eed0cf191e2cda315ca1d12e62dc227bc5850f8e1d0486784f712e62c6a2b3c09b26c10af615e862a857f34fc15f8d028607283c573897314b1065e31a863915a1026e04d86f50251026e0cb9315060600b404d89f1127e2e9204dc1970606161401681290fba026c143c95101b631f204dc7cb0e2a00b42a78567050e27744db809b0c720b023eec9a3138d122693e847d0ac247dc21d843d042e1222181c1290a9e16143e385610f520c0c795927d1c1a11dc05b84870c5e21f42618d38860716143e3874102520b0c2a788370fba2af45258b1712e6433c9a18bc916d22fac8c586a927020e241f88302906f153c50f8849106e29fc1f8897316e6462c354938107120c0e326814f02c60c0a4c2ca5b12e62ba24bbca93219e2cfa3eec1970ac222dc8fb87dd1a7e124488a8ca3057a340a3eec6750cee0afc69e8d3b0fba340a160c60b058219ea489ce9f1e450d8e7b88b72832f04a437a819686432b4c8678a5a850f153c41a8984832f0d8c016854f025225dc2818353032e14546494197894e3af415d856107aa) (ReplayFast.packedGroup 6 0xb423580310f9e17ea025c04b09ae13f423580310d1e0e143118faf0d6e0ef41dd840b165d1ade35b84010f1636f45f090c316111ade1f283e915d91a3e2b3857b0e06012c311846b036f404470680c7036d13f62b3803117f111ae23584fd00621a3c4c9802d05be2992347c03108d6012c0d68e25161111ae2b384fd005a00c402589d516822a542a990330e821f1c712846b15e906b61df85530ad60fa40d68581054e1e1c19146619c36059227ec4fd0096198401885670d1e1ada278c4f108011ade5fc8c2105c22d5a347c3fb01ee47740ca818f02ce42fc13e821d058e08f46f28bf917c21dfc5de44fd8ace00c45fc8aab1612306c1f483850aa613f2330c04b09ae00c43308aab1612306c5f0855326851986311804b0062159c45e8bf915562c2460d8b5707d20ef41c285530cc1188e2b380310bf511ae2b5846a8bf72fe458483e9107d159e0188a3f009638942fd85670062308431185fb005a00c41718b568c4700c44f245fb8bf62aec02545fb80622c2401880c5009614542b586cd155643744288bbc8bbb04dc35493808acf17742bb85fb005a00c45ab89e50ace306c2a885850f8e1d048198725155517762fd802d00622d5c4f285671612306c2a8856b0d9a161481f87c71556370480793350bba2ef22fdc04b0cd240ac540883689eb18e460344f386f21de2278c2e1104112b633f881c846308c413a44179c4a012a018c04b1c4a00c21b0d06905c230ca1afc37921bd0cbe10e88fa83230f042ec4031832200c450843099e2a0f4413e8c891c2a334432782590c4622ca143c089024506de1108b5901e621f433f8b8e832300c40db8287036e06442b580310a9e012c5198a4b07464adc3e387d101c21d046e087930d8e0b845268a1910a609f4517896514520c2450180d11bc90c2698680b71bc906de0c88031036e00b4525898b05c628620dbc56b0a9e292c1d187c70e821ea40db8a1912ae433c31c8a4d1406383405b86e6836f012c13e856b14960e8c3e38dc10e820fcc2a7857b155a280c4758a4d151a28bc1f68e311456059c0708e8d036e12b4184868f24e90c262ba8501091a22da0dbce5b1d1a17ec13e83d107e6105c32280b712c628a488b91fa832300c40c881b7050f00b4519898b05be28620dbc04b032215ac01881b7146629f419783e90f8a1f446de87931b5607fc839935302ce03841b8922f145d06de0c8856b0062012c5198a7d149a0fa43e287c70fa20f046de8dc10f264d4c0ff8535145e03844338a188323064401886f5005a15ac52689571431064602580310dea15ac53e8a4d0f8e370429a8a1907a217946fe8a0282f3199c8fa413f959e18ec58a40998dd23502018c03116162caa018c1b7013200b4018813f15a60b8c58b413f806202644d24031836e15ec38181790f8a36f42b58e4b036e02640168191006224341718b3e8063012c016856b0f8a36f49b085750aca0fcc1c7824706be00c435b813f050e13cc78086530902174413742878d6e091c62982cb245e2094776819909e213d42e7846d011504fe43e899705260704240813e83230264016828682f30264016854f1736026418483d300960fcc3ee87c51b7a15ac72589d3071e091c018835f0d6e25ac0c8819906c20edc59a8283090200940bc827292d7091c1c783f321a248bc1da82c9092222da1afc24720320d9c0b3937b06bd0c2604c802d12d506de1848099005a06dc5ca89a515a60b7c57d4b95836e1f1c6e080990dea00b423a41b7813206dc01687cf17292ea61fb8e6e973715ac4ed89b707d21f825cac099173606dc016854f1f221f443c987c71b822e544bc4b9b8dea06dc3e28dbd0ad6392c04c802d108a22765f68957167d1f763e38dc1005a13da0dbc1b706130e8c2b58b2a836f026401687c70e820c843e887930f8e1d043e28dbd013200b40db8dab06121ad64cc852385be29b20dbc099036e1f1c3a0802d0b6d06de04c86f50ad61f1c016813d1ee21f7204cc1b716561f443c980990d6a06dc44e891b0c7e2ba42058522927309f449c45239236148a04cc099036e2bea35ac6b5036e2cae4fc85848f070fdc1ee827d01a237bc6448d69065a0c9c8c046b58f8e37040db889d0132012c2bd86b508421c0a35ac47507ee0f7413e80d1127237bc47482a301da03cc17e90d5004918b607680f30049169e2b5854f0c5906de0db80991e9506de44e8099009606dc3c18b710ad6153c35a846b07d215ac3e287d11b7a1e4c725863f08161b642d38b2a8d6b15ac2a7846b07ee2dc41f0856507d215ac3e287d11b7a1e4c6d581ff02ce03845ca82f71cca204c165836f0cce1ad414a881c90270f841fb82f7076e0a0c732825504a60a4c40988d6972b0fa431f856b0fc22cda3c1c1b707d215ac44e804b172a29f43e28dbd1c961e0c5f64b9587d215ac2a78a7d0f8a36f40ff80e111d21bac3c18b63877a2daa474c3f707ba09f406888e91ad225be644896e8c5b1f143e38b631b7a370487e8e4b01a218b20dbc099036d2e3e1fb82cb20ae094c1104b7181a223ea5b1c7c50f8e36f46e08e4b17a6382c5d441b78096153c6209343036d2d6611086a50d3e03cc1298327059506de5688bd483670b8453041ad877e06dc0d690730e7e06cc71741b79b5a0efc0d681b720e52cee3a08a9f18163e6c6fe83d71765)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x121e1ee8def019609f41fb810300de2bec9b982c6882f0bdc1c591930326434204dc09b163d0cb60818d690c920cb419391aa820709f41fc83dd1bde032c03783b7058e040c469430b87ba20f20dec13d06163e440de43a58aca417c39090108617012c0de87fb0a9e0c2c2b288450d7a1d2c2fd85690a1216043e4873926862eb41c18357a3ca169a185c04b26c23e4437a88450d7a22545f689231759095e48589d2837b012c0de825706ae0e9420b830b16be2da476f921b0f8a1f1c5b587750e821aa48528615073e0e8409b85c3270225da1d2c3a5082f2af41718a6c86af25441ab8ab314da15a44ab841686af218c37a8356882f1bd455f43a58a9e218c53742578a9e06f441c85090ad215fc3e487390f8e1d041e88257117e0e942438a93082e0d1a243c3d10c2a105e1ca8137066d0e962a785090ad215fc3e487390f8e1d043e287af0eea0e945448a9305e20e0c0b686b3069e170c98e84e307d637aa1d2d0a51ba60e7c1d085c31759095e2a781bd107214242b4857f0f8e1d043e287750096095c1d286bd082e2a4c359837d072a35c220bd0a522e20e7c1d085c317d90e960de88390a9e14242b4857f0f8e1d0412b8dc107a20e2417b8c3d04563ecc31783310d2a04dc3708615157d095e12b8abf12462a2212bd1711ad506f62a7804b133227a476f87c70e82370486789b7037a27c447589f31332012c4f48edf0f8e1d047cd89cd0f921c4c39c850904ae274c0b686b306fa070c95580750c06249a12bc04b13d2266476f87c70e823e6c4e6825707a2432c1c48cdd1131095e28489a5208213f442889c6837b266476f87c70e823e6c4e686f50456095a09ec417027a121c60481bd1c4a2e241a586ba837b012c20b813d090e413c60085090a9e30242be87c90e721f1c3b387c51b7a159c57d8fb7268641c41d2839f17aa03842ec88e918162d2c31c816b0a12383480880b7026e0a742d381bd043e0dc403a9022890f0b0c1e9854f009615ec05888450c46199c284857d0f8a1f1c3d787a91b821adc5568e7706e21b345798ad308ea05b431c8e0d016e121c35991d88d9b153c284857d0f921ce42d39343026e404444e46b78a9e211431186670a12212427e834b05ae2b4a333cb0f118e2f9a311cbeb18522c5c28493428b4f142491d436381ee21b209ec417027a0b0c7a5413d882e153c02580b10b4e14242c0813d0f8a1f1c54f8afb0ace30246de87411b8241c49a188eb0b6e03845ea8853181504f60588363027a17964858af2827b153c28485810f8e1d047db84fd127e04f4529839f1092284c0f44363816214241b18f710cb50d8e2a785090b021f1c6e087410f8a36f47db84fd20e20e7c07085e51ffe0d8c55f8a7f07aa48da1b1c54f081a3e6c311836310a63dc459b4623979621445d345e5957a3e6c7b88bc88b4f02c42a78c0115662c3c1d187c50f8e36f43a08e4b1f362f9c7b88bc0895b081c850811a83eb43540fa814d095a088447a8fd6895b03d4044811e882f188c712854f0096105c31185e5209e14542c087c71b821f146de8c010b4e2bec5a58fb7268641c429a83e317aa0384605856507c21adc17b88131cca0b2c33384ac8d6f153c2c087c71b822d2c29a8c0b02d61f2439c8bb30706479a2d3c78316e2169c57d45e58bca03dc4438f990a7e3cac70c812b0946018c09145e587e6216c1b886f507a617942a780b10d6e14242c087c70f92370439c847502d63a040df46b781621bd42f286b70f8e37045af85351855188e20b854f0096188c82785150b021f1c3e48dc10e721b34600834b169614d460590110e4a04dc1a38bd48e4b383406390110f660882366c54f0096159c311c41700960b0c2a780b10d9a14242c087c71b820d2c39286bd0c4621223bcc6b315e51c962a78f710dea247427e83028dcf05b40b58af28d9b02c41a586b70f8e37045af85350dea30aa35bc54f0b0228dc540828781ea0a1a20bc41700961adc54f82c30a9e2acc52d85090dea28744918abe8d6f105c2a7804b0d6e0fec07b86cd209e14542c087c70e823e6c2db8bb304fa38ac87583d7223a0c9a366c2c30d6f105c2a7804b01621adc28a85810f8e1d047cd85b717664c4459d46b7809602c435b8edf0dea1f1c3a090cf1b82153c3c4847514de2dac42f813c8d6f012c37a80b10a9e1e2428a85810f8e1d048678acb144a2d722b3cafb171213f4600446b87623eaa20bc41708d61bd454f446b882e153c02586f5209e14542c087c70e823e6c2db93111765105e02584170d7a11ac5598895152511ae02584170d7a153c2b3846b202e1f1c3a0889512ed159e2a785670d1e405c3e38dc10586302c40a89788d1f0b0c60045678d7a153c28a88490ace188e27e85fb912a2bca2b3cbe726862c3a20bc04b082e159c2a7846b202e1f1c3a085b71ee229ba235cc2b20d22d7a20bc04b082e11ac2b3cab3153e2afc4918f71151111ae1fc854f05863004605901712461f1c5d9916b05ee0f5c11a888d076d105e2a7804b082e2acc53f84fd14b5105e02580b10a9e11ac58c89f915f643742c083d115d2105c3e344fd87de3eda235c04b0162153c2c187c51b7a14542358c0125422e22235c54f0162160c3e387411f360f444c283ef1f6e2f046158417871202ca025c031009628fa205c3e517c1012e20b85670096) (ReplayFast.packedGroup 6 0xe1416f8b3f07ca243c90e40fd836e01dc081804b07fe04342dd90b70f8e37042a788d103ea0c0c190848707b20fdc20b86d501fa0a0c82b85f7123d121e1ec84750aca44a419ac28317510c8603b810300960ffc08685bb0a9e42dc0db83030f8e37040fa82e505be2da44b9846716d50c0e0db8077264a040a0dbc0770206012c1ff810d0b7607d40db83031f2209f485b87d10f261f1c3b887c50eea153c468854305ca0c841fd833524ea0bbc2438bad07ca170a243c565077625945f588b1244e231219ac335175a4dfc5e5433592ca38d45f54321923618fc574430387fe04342dd90b70f8a1dd42a7838523e214242b482a705b20e842e18b7a836f01dc081804b07fe04342dd854f11a206dc92b926305ca19a458b41b783ea3e4403b804b07fe040c08685bb0a9e234485b87d10f2606dc18581f4836f2ba4452863e820707d403b804b020606dc7c883030642150c2a783350ad214241538e2512350cd64888be708021e2c6de90c311d90c0e19085430a9e47c418185690a120a9a190c3bd07762cda181d1f117ce2d7c5e08b9d05e20ef44b28279256106de2a781b706060ffc9c985bb13a615a428483790b020a9c3e283a10eea170a0dbc3030a8606da181c3e307ca47c448d89d304fa03dc06882c71272096c08d41b78a9e06dc2b48509054e0f041dd8bcb1f5e27320dbc34b13d1040e0fa80770a9e012c08181b707b20c0c19085690a1216043e287c71b7a37048b48335134a432c1418416866b121c2b38474864327a45af8321066a121e07b88870f663e6429f8547031a22243cc4335877a153c4a786ea8607040c2a783350ad214242c087c50f8e36f46e0916906ae0c0c1afc9b705a6271a181c7b30606159470680c70f310c0e3d982f706060b4c5b592c50716464c34a8d6d01d621b219ac54f13d22d7c49b83210fc106de025807703ea040c2a783350ad214242c087c50f8e1f446de8dc10f2645a41af81b7138e26dc27b82e113e2119e437824718a60b2c0bc82850e5906de233836308ce2b4c23a82e1036e2c5a233d2a306ad0d7e1f382d30c7e2cda1abcad305a62b7a19ac10313d22d7c19a92a3129d0cd619083bd0a9e1baa081cf91020504f606883dd17de07b43d9814b11ea432a081c13d0a9e15a428485810f8a36f48b487c71b820cd41fb827d06ae26944e683bb020627cc93a82fd12d2119c4334103a4961b9408189f086af1e0c7d788e901ee18aa19ac13d0a9e15a428485810fa21e4c1a589cd108618fa09ec9e901a20c8419a813d21fa2f0219ac937129e03dc4744321a54602c209ec3bb06fe153c1538513027a303a0fac07707fe153c0258321021a16ec85b87c70fa21d043c9918d0a460cd40fa8a930afe4dfc53f82e5157e250455e433587fe04342dd90b70f8e1d048c6854f11a2296c28485691c4a29fc2fc8334864301dc2a7804b06ae0c841af8ab3152629b42b4850906f20f9442b435f877e0d7c76f87c70fa21d043c98a1b12ed0d7e4888be706be2d7a190c04b00ee169c1904049871605e4917804903250c862a78357090e15a4284858114da0b4c53f87c51b7a45a43e3874106420b8412391311579169e03b804b06ae121c2a785690a1216043e3874114de36b409b85a70b530f6c35488d68b4f01dc1ff92f2890f27a45598b5f035a0b4c5878b9d01ee0b4c5ce82e1245a30a21abc54f06ae07d424385690a1216043e287d11b7a1dd43c991690afe169c4cc8a5b14fe2a4c13e83fb01ee0de41f2816d058e487411e8ff88b4f16043e3874107ae0efc0f480b70b4e229c1f183e523e2246c4e9827d01ee462c88e896e8b4f0efc2c087c707ae169c1f291f11bfa2fb22d3c5810fa21e4c3e3840106f206845f6457f8ad214242c087c50eea0f9c2bf83a1077e170c549457f87ce1baa243cab3122217a20fac54303ea15a428485810f8e1d0424383e5146a2a4a243c5810fa21e4c31f82a7077e2a220fac91103e90d5e1ab84870afe0ffc2d4457f8a9e15a428485810f8a36f48b485f905ee15fc52d8dd714fd15fe2a785690a1216043e28dbd22d217e43e382f707ae169c6eb82f70afe2e9a2fcc5810f921c4c39c82f707ae0f9c4538a5b07f2432c115838b0d4e3eca2d3c2f714b62c642bfc38b1f55121e4f48ab3035a2c3c2fc85a717390d5e19a854f06ae15a428485810f8e1d042bf83350a9e15a428485810f8e1d0424387c51b7a45a432d85a781ee219a2bfc9cd1baa2662243cb731baa29fa1abc54f13d22f0455981f5173a3e6c4a780f70e92214c4058c2b249638d461443358a9e0f9c0fa85690a1216043e887930c7e229c54441f5978207ac55941bd876a0ebc19a41a19b820f0496286e5054e1a5431783712705040e3178102827b158c06883dd03e901de0de8f4b0a9e012c09e81bd0b76142482789db0afe1f2438987390f8e1d043e287750ce2169c24385b703420d5c15a856717aa05b4359837d11ba33f40e1834f255616d403b8e608acf0bdc1c591ec86af04f40de89db090e0c620d0c1bd090e2ecc09e89db0a9e012c2dd8509209e15fc3e387410b6e169c3e4873907060c641ab866902123c6c11481a086af0d5c57d44878b4e012c09e81bd0b76276c988864b0a9e1424827857f0f921c4c3e387410f8a36f45b6887d0d2a23745ea84870616159a2d3c1bd25e5)) (q (ReplayFast.packedGroup 6 0x2e8a2eec5dd185d17a604e811a8bbb0b845b241579b622ae20a3c14702ae00922d4c167236d169e1c9922e8b3309fc7eb457f86f6437a2a3c3b307620e642ff427b88f21974318827b0c410cfe1bd833e8a8741cc20083e715b1144e00381408427084c10a8780846b08d40124509843a3d4c092441b8abe15cc85a8fad01f24a8c1d5873103e20334063812b056246d4837433981ea409a11bc27d07e649d4706905f202204b4480890283e708dc52486f9149208dc0f98339146628fc71a8a110de619a45268555190e106c51444f79f22280a20dc3c104fa498c4ff8a2f0c5e16649a94339867228ca205c3cd08350ce619c840b143d0ce65248237067207ca264c22b1bca32bc9b584c886733efc3798a1f149a280c1f38dfb078228a41eb822b22d61e3420a8401145e0dc417b8ca11f6507ce524823703e60ce2251c62f1f1107ce5198a1903e60b7c4c541f3947e28cc50c81f31406433c3a4880b0de614d452641f38de629342aa8f8b1422157c6438a2921ca052e1ec90f30296128c0f94339943e13ac519413d816a04f218dc27d07aa0d3c18d825504a6240c3228e14846f08dc52442a385ee0ce211bc2a30dee08dc5258a3305c22862278c0f9024108de525823714660b944c5423794963efc11b4487843a047a11bc2a31e5e08da22dc3df0c9a171c378440b94660b644c54237846e28e43058d3b081617d42f782bf143d102e1ef861d1eca1934445423787be09f40e38237147234843058d3b06c63c8c30e92630bea17cc4df82cb1a56379473e8449236631221b1c3df06c508de07d8853024628e44df840b24da18741358236881719b48fa43638c9a09721a7c27d07ee254a151ca49147e0d3c5258a4d05460c247c7813707a6155450c82d7143e0fcc73b8371108a36e45178fe514510c2650c906914050a8e51f8a4b06120a8c50f82dd13150c26526855506c63c541b883090816116c7c781371ed2281c34c8fcb108a2822205ce2513e90c26526863522f202dc1844363854629344c5921b140621141b1874d1b82492c7b48a2886c728bc8818362854728fc52582a305862842151ca4d054618d47df8a03143e23ac8bc83ef0ffe02dc6de812101c207fc2b683639d762912151cfbf1e2a0dc413e83f30c6a0f4450183cd11d645e440280b70ee6385447882a91452087c15186991c010d8609382f4869f0d3c5248a3314960b94170898b1f7e2862110d0d504423f0c012434f869e28cc51f8a0314962934834921b1432262c16d8ad5143d0d3e1a78a491466292c172898b1f160b6c50f434f947e0d3c5268a331406292c1b08635143245e416d80b71c1e287a1a7ca331406292c526891b12f61a2a1a0c37503db07b47cd43338a863e6a190c3e50cf908f635987f2836f05b40b58aec818b1544941400f80ee012c0288c19184215a4284800f17f203140db8be1081605b41bc82e513ca19f455583e10aca3ebc5ab81f1077a13c409b913c836f01dc11e8aab009630640078bf900a2308406281b705ca064c4f2423d80ee01440258c19001e03145fc85531dbe0efc3e3874103ce3e6c09b85a9177906de58485b3035a2ef42b38aaa818b30845fc85090ad2308c1e0889f0f8a1f1c3e88dbd1b821e4c8b4834114360b6c5848b5717c2495c5cb400f809601dc0078be112163062007c3f1009601dc00781b7161203141d28aaa818b01dc0258051001e06dc58483d507e230642a98edf0f8e1d047cd80c5177906de60c81b7108a2aaa0dbc5531dbe3edc3e3839f0e823e6c0f385dd1779003e1f8804b00ee30640288c230aa20c843e387411b820d045ab83d1036e2c240078aab19d6447c7cd8695026e4e045de41b787a2154419087c70a1205ac27e92df172e03846fe82e9155503161c482f72196462c354862706660a8c71f405180ee03142a88c230096306428485330a621bd45fc805117c205b435984df0f6e1e4c3be81b680a301dc02880c50aa2308c11e86f517f2064c4f2830b05be2d5a11ec07700a203142a88c23009630642848533161205ac14c823d17c10a661f686b31c8d08f660c8567177a16cc28940c5809601dc60c80c500a20c843e287d11b7a1dd43c9823d17f245a45848299177a06dc5f0872513ca0b7c16c8b5717422e5a14cc63f0da2102c196836316ae0b7c4f2423d8dea031602880770096306461189231f222ef2028c077018a01dc555804b00ee014411e83bf18320c843e387d10e821e4c6d68f9b143604dc5de85a917c108f655587a1035a30642b483210f8e1f443a08dc10f264c347cd8c2316122ef49418a1b17c20bdc37586d10532375c5ab405180ee031403b84870a2613dc5fc8aab06421f2438987390f8e37043a087c50eea1424611911f1b9a04dc34a938117c205b4359837d03860d3c36d8075047a180c028454382760e0c8f445138dea2fe227bc3210f8e1d045558f9b1779121e025807718310d361bf93a483db04ec8f441938f6621b4075838711ce08841d680cd0946064c7aa415d82da1acc1a6413d87ba034409e815d03da3dfc0a5853f124a12b2196c3f907ba09f4196441786f20d3a190c5691e7908e611c89c286072b6c1708ac083eb0b6c53441b787ca243c9a9410385ee37043a08ca681fb0e0c4e44077809601dc1ff8103021a16ec85b87c50fa21dd43c981b701fa) (ReplayFast.packedGroup 6 0xd341af931106a30b6c4f8434d9f220b644f9931f07ce0d7c41c8569202e141c197c1a10f8d0c5e007898a862b2afc5b5904513e50bae05987c685170f045b142778a3e288a128c2f107d649dc7a641f980d612720d2c00d001206920ddcc5f1b26112c62d409580e20672044c0950112009207bd0a11f59012602481bb01ee0e5412882f903f109461ca85ff076636e20fcd18b0d5222647d9821d05f6021c32282511fa906ee38180f72622012208ec6c31a8503de5e2811d009203dc7d7828b157209dc0fc83f304fa307c5f4855705e206ec49841f983f22f12147cd43197a1b2465f41f9823a0a2c13b804901ee3ebc5d18ab9183e2fa42ab82c305e22ae41e28b131f3605a40fc873e851703dc02483df24a90a060048164837704747cd87430ee604ec1e281a700920f7c9088317043e1a5415482ab0ac2033c33091ee81ef012407b82b5023a069c14486df021a1c0c338864b0376289c1ce8d1902ae0d8c17583270eda1dac68d84a10fc6187c31e858f0cbd03de07b8c0483d717cc24e40f7809203dc8908faf03d5081632686a510f907ae140811c81ef3014145811d034e289c07b9051162503de07b8ab9023a2f140f58557183d07ae0f583e307ce2b645cc82050a1e059c0f6428b87d2047407b8281983e2f142f88ab8840f192c4ff809d07320a049c141bb90a603cc1a7832e8297192c2b08157118a1a940a541578ac21a7c462414b886e16b484c411d8296055c08e82c30bed04760a5811d02af1bd4602411d82ae07cc02485f7023a151c6fa411d80922c4c08e80cf019230bc5f483df178a158410386f117d206ec479851f094e15d44c387ef08763842103c049178a158406780c9185e1ba40dd88f30a3e129c8f78439053506ee1bb82f12402309c6e78fc90eea03843f88667276a304208ec049037604741cd8f5083770e5c44c411d97d2047437686e913b2147c2538f75116d04765e2837705e230bc9008c271b9e3f243ba80e1023a1fc43338c1082af01240f9814b07be3d14602414b8092052c0bd81f281e320042a0853f0412081c1d880f1124a206c09a414b829644b41ff80490bee055c60f8be90aae0c541bd840911f5055e2fd8048829707cc60f814b07fe0c520a5c615009103de7d7804996ca012437a81ba809330140ab828f01ee0e1402440f782960a2a024c1bb05160f6c1e183e3247a0f9c17b90cb1746399414180f700910a3e0ab81f3254e188a0abcc0505160d340d382cf02ae2c0c1a8828f06f60fa41e14351a32a0a2a1a6c34d145a0d4489683c3983e437c55c43519f220a2a1a6c2d30bba2e8a1a3c6690ce50bf638387ed0d390a2e0dd86f505150a36076905685170a2c0d3828c853b0bf40a48f54851f2f3c0ab8bdc851b30140ab8c1e851706ec37a8b65178a30141458421053a29241bf8be9051e03dc55c813b07f60f941e1828d23ba059c1a68400851b0bc46138347051a1cda147c2d317450a361e187711ff61c32145c421053a28b41ce8a31053a1084516839d051644b41e1862b05e21e0439f8ab9219e307a145c28d051e0a2c63b8d1906a233b2315ca8f21be2f72210cbc503760a743158b1317d23f1c2108c268c57208c307429d83761bd414e45dd95a206ea14ec1bb15a20a72102c0f904090a763158c04837706ec617429387aa467c203427786ea09da0a5c565016a052c3d9860e837706ec16185dc83772d940dd86a10bba0f5480541bb96ca2c4c2ee86a11ed206ec2ee86a1183e2f145248be902d249e455d8ab9219e155c3a188b506821dcc362893484ef0e0c5d541bb8bba06ec3508c1f07e20e2442d8ab907920bdc1ea8639219e03043a288e11cca03ec3b4827724d20a74149918e8377177434586a1157229245e28383183e04ec1e48639219e03043a2874301f61da439c838f18de091c917827702ce0a740dd821f128d1a8616b8ba28d1721142eec5dd18090d363c5878d0f1e1dd43b88739126a1ef4362834c8ccf142c4a54623a552183e35e892f17d10c4e350831286db0e141b645f18aae07aa2a1c82b1de50c562fb8157062a4c445e24281a1de0a04350888082f705ec0488622862b0c142f8923503e6055c7d785f7062a005c5894315a2420eec32581f7157241542a180b70f1a0ab43b8821f17d20c542b08695118917c60f985f702ae17ec2f892a7162517c61f481f707760f7c325838120aa150c05b878f055e1c4c1408561118a1a5410b86650d0a180c2f8860f0dba48844278c108bf73ebc55c423b8a3e07720abcb6503e618ac11d81570bf607cc3338be906f620ea333c667059e2ae2333cdb11505055e5b28157060a48d404e883b20de2c4a11dc1f30bee08ec315465d826e1a542b0924c8477197411d9195178908ee5b280c1060a0e0404e8393048e41b4136861704760114645465d957215941f081f11c1a220c04280f3024518ae3158ba28cb703ac04e814703a918ae1698b648bef17dc60f462781ea00920c0c0fb276905ee85a8fad076605ec0c08801043a3f5a311cfad01f205ec0c084868bef17dc60245e99f3203dc0bd8181043a17a230ac2471f42219c1c986148c43021401245f78e0217dc61745fb9c4a2c4a2fbc1f30bba17dc7d78ab90aae17ea30ac0f301da3d7401245fb9f5e2ae454680fb17d248f41bd84350bf302dc2f445f785b6))) (q (q (ReplayFast.packedGroup 6 0x32440d448b806201da1a6c293006208e424586f5069a086a245c23900620a4c37a849b0b22003c2458a14893700c47c88ab2891741a45214293847200c42bd80770df6026e1cb829280ef01dc2c840318472126c245854d00620e5c04d454d802e06842c786f50bba00b42a78835136e00b42a788350a9a41a44f9458f80620e5c2c7809b0061163e37a802d0b1e17768048030893708e402583970136012c0d0849b047200b48048aab13ca15ac401874d0e8241145ab448b809615ec24545d7812218822d2cb1714b6269487d8ad28917212c37d447b909a077211cc2391e96068400b85a50bae01dc58785f721761774615847b14ee122a2fbd3110bbb0b4c5af407780ee29122ebc2391801169611c8c188b23003c51d458f96322b4c8348a5a8a830f342b590790646160470f81528a4b226c0a944cda18e20e224dc0171611013633e8371009908e611c92f289171444607447b87de15ac40882d306e22acc0268b5e88df056c28f9096884715442a98a588797154448243c3812200921b0cdab05d702740b3906a85cf069c0074291894e15d4219809f08de108c1aa847d01de126a11cc84b0095086610c82db05a62b3a10ccaf905ae2b1a0d0c01f16e501361eb82eb113d007e1e1801f009a0e5c3ec84090137147c04e8dca809b0f0c2c7801f009a402441c8551202e1f1c1cb83cf05cd013600b83c30b1e007c56f856b0aa2026c804804d134e29741e68b21207a4292026cadf072e0f3c0d090690472140c4de815b072e0f3c8ae86951f4e454426685d7009a08642134239879615ac2a8858120861f1c3a08dc11f5607a437282ef05ee0a444dc83ed0e1906868048adf0ad6255c53a409b802e0f0c2c7801f15be15ac1cb83cf0aa2069c804809b14ba22a41e685830f8a1f1c6de87411f560bdc58e83ed1c62054c0ff409b813641a49aa8b9281374d5453d401f802e163c56f801f0136140c1e1856b07820fa429e8dbd1b56056c0b3839903b1026e2c783c10ad60fa429e8dbd1b5607fc2a883c3034e16043e387411136054c85d8a7e803f0f0c2c7801f0342140c28385110a822df45bf809b14e641a453b8b1e8137190c87e8839016e026a0d0c8d5002e0f0c2c78adf0ad615440d385810f8e1d046e090bb14e60f346e6869503420f5c7d38b7507da0c8c0a9907883432c7c8348b7e803f005c1e1858f15be15ac2a881a72176007c4718b8514f60fa41e0853d1b7a36ac0ff81530e821d243c687c71016122c47e415380ae0d840f3401f802e0f0c2c790bb02a62b7c2b58551003e14440d083e907821c640fe81ff0bb2059c0ad8239071a21645c54239834e015c1e08a7516ee236c9a9816f0f1a1d0417a41a194e60f342ec8b7e803f04342b585510b021f1c6e0801f04720fa40d0423994e623ac5bf401f8ad615442c087c71b8233643a086df0a4a297445483c12072007c0f4805701521d420a9cadf02a611ec2b585510b021f146de87c704720f5c41c8591071a3e9c8b9869518f629ca2c8c839220600b453890ad11fe2dd20a9cadf02a611ee28388390471054e0a9856b0aa216043e38dc10b222e1406292c508f608e22c8c56b0aa216043e38dc102a60f642c8838d1fa61a549628e570c6a2dfa2c8c56b0aa216043e38dc119b21f146de86df0b2220e48818b750d8e2dda2c8c56b0a4a0b944d3458f87862e9c42591950811144e01785128a83141c5c0429982ea0a62292cb870aa21c445c28cd9163d137e0ba8e30804329741708a7a802f005c01084df1712438c275cdc90811137e00b83c2866f167c90b4017802e0b0c26f401789d600b419b80171072372427bc6bd112a2eb2275c4eb002e2732275c4df002e0cdc87184eb09ee20a42928a8889ef15ec3d286fa89d7137c37a84f7066e137c8718017043613ac292c569207e2cda27bc4df20120cda275c2d514bd137e00b8021176510863b28590866f005c1af431f82b60f5c1cc8336827b05b435984de816708cc96c4017827a005c09e8021239202ca18cc6b313a502ce4ed80b305ba3022059c9db0632108441c8553202e1f1c1eb81e1073208ac0598c0b0c960c7c73f4421a39242ec54f413d827a1082250c00f1465108600784f6883b1acc5f6413d827a008400782c3146504f6010800f0096154c4c58a3f146629142b485830f8e1d048b880f10dea003c4c582dd14950146288867c8043008400b835f004201441e1813d2552102635e8d4316f61acc5ce432fa2e61f1a028c051004103368678a1480a30ffc2bd870300a204f4066832f05a605ec536434d813a009a197d2a90d7a350c169834d040e1af46a1855307ce10242b485070d66405c1978bec881330ac5f3837b08390d365af86b3167d0c2660c86b317c104f6826838d03061ecc32d405187fe15ec381813d26220144275413d869a0c2409e85a500a2280c0258a45149a149480b430980a213dc0f08409061228fa20ec22b083910261698a1683eb0b4c0fa434d801e0b6c52540f1801e2932066cdd12006033406380f0859f003c51f4021869a2dcc010834d138d00861a68021264620e41e182cf0ca2405c3e3874114fe46345cb4103a07a4632010c34d264620e40818a7f00420f0e0078a1e8207141c1eb90c10f8e1f443c98415174e2dec1158102869b0b641a689cc86bf003c514434d85b2) (ReplayFast.packedGroup 6 0x20441bd8a9284632a441e58ab084270ef41f4800f217615ac28f828d02ce36ac46f8dbd0a7a2f1a0b7c0b302de003c42582308347003c85d8a6d019b003c05980ed034603340bc80b302de0efc2a983e9060a003c0d38231059a103c1098dbd0a8236ac28182ea859b003c04e82cd0a060a340b38dab0e9a1d048678bdf067e305a166c5530ad6160481c87c701c20a663a093c12619068e00780b301da03340bc83bf0aa60fa4059816f0ad60c1400781a7013a08c446182990a4a068c2fb429989422d72066c1790166003c23780cd001e212c28f83bf07d2027414688c302ce36ac3a68dbd0e82103c867837b17bd0336059800f0a3e05e42b590bb07d2212c0668360851b027483540cd877e36f43c580cc83471ffc4048dbd0e2e068a0edc74102a505e600780b3217640042b5815b073202740768179051a2a2c11983ed0a3e212c0ed8a9d02ce07f43a68dc10a6a2a52146c00f0166400485d8399013a03b40bc816f053208c41469069179a0f2c5f9428d97fe0f2c5e9423181da02741cc83db2316434c33f86830c8e1af41d8828d04610a6600780b3200242ec1cc809d01da05e42b5815b0a3e212c0ed816705320b340fe8dbd081d0a662b58bd307da07f43a68741219e2fda0bcc00f02b62ce453181790aa6147c0ed81671c6108ce54583cb152d06f60ff81fd00ae049c0a087290e0a24240ba8920834707f40a9cdbd03fe084c0a9416f801e15ec0b740ed87320bdc1238fa11fd64a3c01280ed0506314a0bccb3907962d0a0b7d0010e05033629e8a6b082a2cf2059c1bd001e05bc1ec81790ff602cc80b85510a9e141c2588bde8167068c1f4816f02f21fec00783d9019a0e640de856b0f8a1f1c6de8dc1220607fc07086bd1cea02cc1d88fb90d2a4b1459e82df13a1068e0b781790ff6003c1ec9009037a068c11985330aa22f4c2db82988467405c3fd41a382de05e43fd800f07b240243e28dbd22062f520bcc16f21fa003c0ad83d90ac6033428f84a7206a068c02386c1262e05e47088ebc82df06f496b816f0ad6160a0b7c23302dd0b361f68bd484671f1c6e08741037a0c5429a89e5208a2aaa0b7c1bd0b1e15ac2c1800f073206f42b587c51b7a05bc10d823305ee0fdc1238fa11fd60d94947802502ce0a0c38781fa8467440c59f416f837a0c1400781a70bce2dac59f87c70e821f146de856b07da07f40ff88c914da015c0b782f4819b06f406682fb05f208cc1668f9d0ff50b3600781a3059a1a540b38dab0e9a370496282e105be27ba119c1bd019a003c1ec82fb05f215ac11987ff06761fec80b855109430f2c59e433b801e068c34a92c507462d5217cc00f201215ac17c88e516910bee00780cd07b21f146de823305f636ac17082df02ce0b344f342fb8f8a08cc00780cd201206f430f42f9801e40249618620846736f400780cd07b208cc6d58167059a1fec8818beb05ca26aa166d0fd0ac60e640ad851f094e076c0519316819b06f42b580cd25ae160a066c00f073206f42b5815b0f8a1f1c6de82cd07d236ac0ff816703b2038428f84a10436440c0668b3e859b1f1c6e081bd0466159c30a40cd9b821d0416680cd208a376c4e742cd952233645f542338ace2d2a0dec6a9001e056c1cc833b21a645440de83b105f60be411982cc8c47274c81f8a92859b1d7c2cd82cc87b30e641ec82f71f420cd47f5919300490ca60ef81d50a060ca2310c56b0b06187e3e38dc10c290d6e1ad8b568c2b302466c8c0a8bff1d048678b088aff246c579857f161117ee1708b168bcf0fdc2f345f78da61b8a292c3e9079a15ac2c0903906461f1c3a085248bcf091c4a245dd8ad616043e383cd113615022dbc5070ff5163e2a8855314d5159e800800e89f3389456944b187da05d414c85330645126e0ba88de89170bdc7f58335028d0e262db8bf8819b274481f8b3c801f033418282b91bb2003c258432b9a86334c26d8d2a819b0334007850700962912066c04b091602c40078305019a0cac51e85810f8e370427c83891f22003c24d432b819a159c19540cd89163e44066432b8096122c058800f0b1e16043e38741065628fa24dc49b149a28cc4328a0307d215021c4ca3d07120bdc1e7856b0b021f1c6e08a4d14324cd47d586951d32280a2c8ca8b099a2ce227cca0b141e14d450244b18096092e27c8a44819b003c2c7804b0162160400787c50f8e36f43a0824b019a28fc8818976819b012c2c880cd13f9092e50589f5219e2812118c273049208c413980251a66342c1258e65104a12c44b8458f8aa6153c4fd454da4261f1a078c00f1432003c51f895701e108c6049823089f3134c35e8e851a8502ce0bc83d901660b1c166866311de1aac2f340b3876a02cc41244cd8792154c0f344a1871648ba1acc35909f1122e1828e2505730ae47b8848a893715442a98a008917003c11c81a1002e3e445088a030aa6141c1f7832302ea28ba1e5d10305df36f43e28f9c8573068411c8f4b001e128400b8a1105721a2452642b9878215441f385690a0e31ec80b881120720c8c34a87c706e20b4c15c80e702e21d0444d870d05ea0bbc74c8fb313ed0d362a9901684730a4c0188239079e005c1a688390dea122c1cb84cd079602c42038c2b07620f8c5878ab31f561d343e381fd03fe16040b380e10a06077409081d9010a)) (q (ReplayFast.packedGroup 6 0x2cc0bc815b0ad60fa40ff8dbd0f160a641de82df20e60e044c74179800e056c2b580e107d207fc6de878b016603ec0bc8299a0c2297a0bcc2d314fd001e07580b3000e05e414c855305822b1c4d68b41165a15ac13c42c181d6001c0bc829915f615ac81f89da85332a7c0bcc179053223fc07582df15a50a6614c8179000e0a9e2b58212853303ac00389a482f3148c00389988203403c2888710800f001c54f855300a303ac818903d0711001e00380eb114a0144295829101620404160817905a602cc59b829916bd05e659481a101d622940bc410191722e5a028c00701d62294153856b0582040416982cd00a22d3a166c0b3166d0b062418a7e854f001c07583568027293c5618ae120d22b9a003c007276a0d1c334879d093a004c23e8601200d0a6628382a6820315ac07588a503422e34028c38100a102a6160860b08fe116426d842b0d2e1b5a010cf3b0202351a003c0a90042001c5a5856b081a2fe210cc545095102a60038a9e804303ac57d80078152001c2838503185214441488c12800f086405481a70042154c170800705c20fa42b585030a0e144414c8b4d12920e8a14cc09f05222d442a9856b07460a643e340078ad602cc59783a3256e1f143e38dbd0e82001c6d540218ad602cc1708a6514be00841d142858a222a8210cc0eb043203ac05982cd15ca2b3c52b8b0520d2433c58a87410ac21e344b28af1013a091c629906d24d20b2c1d782851dda2baa166c0eb05c22b4a128c0eb15a5056e0758a5a815302a40a0c5530a9e2aaa054c0a907d215ac2c087c70fa21d043c9814104a24184059815b1665094612882cc828302a42b585810fa21e4c3e3874107d20c8c81c81a705c2418400340a981d602a42fd8ace815303ac1708ac91146161202bc51f052100863e287d11b7a1e4c6d58965004100be0598a88800f015c0598b1b115a36b4986802f024e0504054800685f34bd43f342f58ad62172175c37309350b360598b1a8043059c010421984320c0a153c3810cf906ce3a081b284a30fa42b583bb06460a9c0b38373004106ce4aa8962804300842d381b317d508ce05b8962837b141c69c40eb81d606f411990e3105108ce0de80eb0b76061628f84a7030a10e482580ff0536075c04b880e837b06f46d880b3129a08cc1288b36846706f46d882332012389400b82df059908ce0de900901d626dc4ed82d304650b362b4882718150a362a980b3136e2d5c59b82799176160a128c5690f9a2daa11ec92313e508ce71289c6846302cc1188bbd081a2cda118c553207e160c45d8b568427279420689b6840725444f241bd837a15a40758dc9042507d61bb86b30ccd060e14b8cca82e30ddc359825081d74aa40b881831c4a005c49180ea825309e409440eba55205c40758183a5462f9a0bcc38121bd03ae0b88e2502f203ac5f68b3f16f61bd416b8bea81d741343d98183072203ac14e83c310f105e60b8817925462f520bcc1790ad205c40fa904d08261ecc0c180eb053a0a6c012809110f2075c1b885030cfa43041f386d10f8e4b4c59441f58aa62f8459f93af202d05e60b8818b25462a4a0b8c1bd25521a3c1f281bd016605c41b9817925522d7c86f8c18837b0cf4269890a82f3062c9548ab282e3005c26b8bc082b70b848678bb881db141c07641538d662a4a076c377047900860fa8020817f18ec3518808816703b40ad83050166005c0a980bf084608e400f90170f8e1d04169817114a22bd20b8c3050166005c05f8a5b060a003c1cb83cf016608e400b8153017e108c80b87c71bea11ac58c415b860a02cc00b80bf15a5054e18280b3002e02fc00791950472134c2f240bf860a02cc11c8507017d03b685d800e817f003c85d80ed0aa6154405f8abe81db003c85d8305016608e42b485810f8e1d0400f83ef064605c43e2907901ce039407680bf001e069c0ad82d3153e080c0a9932b22ce24b4289415b87de0c1400781a714da080c0a981e703d2230428940ed860a02cc11c8507060a003c80480bf016608e426980ed0aa2154c3ec823081db0c1400783970166007c1f7815b0646059c4958305016608e400f83ef0646059c00783cf201202fc26981a701da3e9c4208f3726f903b61f7832302ea4cf44e88179102e150205fc305016608e40768507017d03b6182800f21760a348ca80b3003e08e4269855304660b4c1e58a60817f0c1400790bb051a4654059801f07de08e42b484d3034e41e42c0832301ca1f143e381751b7a1d0407682d3151616448b380bf037903b600790bb232a03b4530428d801e15ec37a839721a60ec49b242138c462cfa0bcc3ef06464cf40ba899081db0c140598239003e0fbc2a9832302ea2cfa066c5070bb902ce059800f1c4a42ec52d800f042603b40668179016638941468af30aa60f9420a837b21be1e443d6901716010a36253800f0a3e0a340bc8553042602cc71282cd15e610543c68b191fe2102a166c0cd051a05e40598e250aa6003c85d82cd05c22bc2166c4150f1a1d046e082e1277233d2146ce25016605e40079195109615fc56587df158a141c2b48320842705e40598e25019a068e16f89a482f302cc0078e2520022bea0b7d00914b5033627c80b3801e02cc076800f016642ec066816f02f2068c1098231077a0fa42b5853d1b7a36ac0b3828d0a06) (q (ReplayFast.packedGroup 6 0x9e0188007013e026c0bd8149024a02dc013855312c61d043a487c71016405c6f68c2b21c62c620bdc6f50293001c018809f0292009e009802715d10526003803102f62bec003817b01360f142a988a50346015c587405183b61e32018c007029200c4028809b0aa6001c0be91f9171a2f641f582c315fe0f2c6078575094e147c1a28a2b1c624afc0b38ecd09f505f6018805117e22e3416d8c128063001c018814992760522018c0510af61bec04d80510292001c8fc817d033614442a981b30b0a1f143e38dbd0e8200c42b583ef145607f40708167013a046c05b81e5026e0e6c0ea403195e6077c57482930062242a0efc5110b0a1f2438987c70e82182c2a9837703ea404c36e865d161d06ce04d85530c522c5a0cdc511033610220bec2c302933d2c028c0510292001c04d855302fa47e437a81b315fe30545ec856b079601ac5da8e291bd906ce161817d8292026c2a981a703be06cc5f88aff182a229464d85dd02fa2ed20efc1490136001c0d98bf115fe22940ef82071769077e2b583bf0aa60e040d192b5181e158407085af118906ce0bd800682930144003817b03661bd40a481a1000e47e404d85530a22077c1f782bd20f1077e0038b1915d20e5c19785848293026c2a98511029215ac2c087c70e8237044b18ded016e0d4c5d341b38366077c003817b0136154c0d38511009a15ac08090790bba16040708c0b0f8e0efc3a085f903d10136574804d0ad201aa0efc1b3000e192c0bd809b0aa614440ef856b020241e42c080e10f8e1d04100918b176508062fc930c83bf077c00341b3800e05ec04d85530a2208042b581010b0241e43e380e1036508062888afb22de06f20fdc39722e5013657d8b1915d2229402641df840e2ba20dec8a520c1052600391f902f600bc58c8af301da027419c839b04ee2c3a04dc00701360274957409b800e026c0a4809f0c3606f417f8e2725ee26320dec0070136052404f93b50c3615ec99c84951319051e1cc814712510526555800700a205ec2a78a7f050a296c1f7856b0afa1f146de809d254a0ce481080e1043a4adc1008a9f02ce0e6c0a481d482df00bc313409ba6c205bc2b5809b037a0e8c3e287750a9e001c7a58faf23f22a4c6e78e311566059c1cd809d047506f60038faf15550696257835482fb141c035409b800e3d2c7d7809b151105be0038faf02f6296a0adc9d9050e08720acc38d091504f6287813c82030fa40be403189a600c2064c1a116dd02fe18282b880d70c1411c401f860a007a017c0c90b31004e2f48016800f004c00380eb20122b4c05f802f0ad6160c3e38dc11c160b32017c01316d6004c003900901d600bc569856b051900be009802f0a560a440de8b5e805f004c5a7802f0026001c80480bf00d62d3c2b583d50a0a16043e28dbd2206495459f40bf8aa6153c532406b96be14440cd402f81d62b4c009c02f002601ac2b58231054d01ae009800700d640242b58957155501ae0039009157e02fc035402f805e14ac003900901d6027c9da812506060e440d2406b80d61b7c9b0406b800e402455f8007201201ac4cc82e3157901ae00383d5005e14ac009900901660a442b58a8915562acc2a785070afa1f143ba92551b9e2a4a017c06b002615ac017903f042501ae0358551002615ac00390090166160c3e38dc11c162a22035c15900d502fe37a800680d7001c0179009157a40241718998805f004c2b58007005e154c1cd809d204202fc952402f800e402455080130ad600bc0358551020101ae0358159800e1bd48048abe805f001c804802e817f02dc07091670e7e1d046de87c703f616040b3916080d715ec37d809d000e0e6c0099009016615ec1ea856126ca495473b83e300d63ad40ac80bf0aa60f2417d83290a0604dc17a40bf817e2a145f58aaf02b629ea0acc51f094e077c82c84c6817f0b5c53f4013817e05640098007201203ac211816f062a382c4048717208a269218ac15901d62c62009c007201203ac0598012817f001c05f809f0a564ed4092839b060502fe0758aff000e4024075815914b614445848b1908ea030405f4159800e1bd4003900901d60c540ac85a516310c560758b17000e0f54075900b05ae2b7a0b7c0eb02de001a0acc007201202cc2bd839b064214ac2c381590df64d941ea856107e20fcc18a806a86430274003839b201203ac059857b26ca0fc41f988d900d63ad457f880d0a062c249828a5a83eb14442b48fe103e901ae04e827504da17d471e806b1336046a18ad05925361bc2146c28d14d90c0e04f847b2711069604f93b5024a02ac06e8043008e075c8cb81a485f7154c2b5832903ba04dc0b3922b09990bd62b5854d0b010b062b5854f0182101214ec5cd0d590a6631d84f484a3153c12841a38ad2068a128c50707d20bd2003c0071b624bca0d1c50710b905c631b8c2280a303ec952400782e2154c003805082fb0fbc5c44171800e2a7a0adc17502e1001e00380e102b605f40d1856b07d223fc0ff874d0e824c2c0ad81a30ad6001c07083e903fe36f43c588ff02fa02cc83089a8834703ac56980eb034605f6003817d0ad603841f481ff1b7a1e2c07d825120c20b32128c3e905a641840d0417d84a203ac0ad800701f605f445290610bfe1e320bec0b315860b4c0d0417982fa0a720adc00701c2) (ReplayFast.packedGroup 6 0x2fc6ec82e5179102fe1f4815b003d008e07283ff003e001c00b857b017e039c01184df1759039e2b483bb05ca0bac5f540e5800e0f7400b80e501ce03fe72e80eb8cd201ba073c01f20120332037c3f700de3822072d361003e001c00b9009040a02c4066c4df17a902fe0038e5d0aca15ec1a78151020e0ba438140b19cba159413e83dd07ee0d3c6b4927502a21d7c1298107047d027e2b4801713b626944f283bb0a9e0bac95b89d301c2219a013c077004d013600b89cd134a2ea4072402783ba262a00fc007002620e200bc2e7004e134c00b801f09d6287a013c017003e009c086883901d6287a013c017004e004c50f4027802e07644c0401785ce007c00b8027009a02360a080770096280c51f898b033609e2026c077000e20e40a0804b003e01346e4801f00ee001c41c804b002e1af480b8d430f8e054c3a083c5214a0c2202bc077153e4bec2a9903d12c501366e48256804f009c00f801700ee012c49187fa804f007c0ee807713160b642bc802707ea47541d2820901fe29344008959000d009e6058a3310aa001a00fc077003e009c56f401f803e009c035401f803e015c0138a5b004e001c41c85510dbe141c4919017009a2ba40fd87c6803f009c00f89a516320b6437a8afa80af009c02b806b85ce284202bc057004e402416c8afa80af2694013c06b004e001c41c809f00ae001c41c80271d5236f43e2896120fe308a02bc0071072009c02b81a11246271202bc057004e0fbc0038839034e27cc066899880af009c02b808d013f06844918ba680af023402b80070166009c04f8ea91b7a1f1400380b3016228a44578bca8163001c04d84fd0aa20b545b5409f804e08f40d9405780ae402404f8961059d027e05f802705ce069202bc027013e015c035409f92c20b645fc405787ba27cc4ed809f18f60f2c34a8fa713a5009e00f802700ae1bd44e38a7f11fe2e2202bc057000e01aa02bc027003e20e437a931107de015c7548dbd0f8a0b641a68a9e80af26644ed80571399023602587fa804f009c0358007201220e408081a1172e2e242a7815a804f009c7548dbd0f16258400f806b000e40249888bbd14ce2fe2013c01f00d6001c8048839262227944ed89cd0a9e009a035c2e7147e287c4b0898a803f007c58b804b01620b9c035801f16122b7c508808d01ce2c6490d82db14b6402457d40e7863e001a046c2e715d22c2450883a305ca1f1c57d87412012374c52d406b934a007e046801f00d6039c4b08c2081cf27c4035c08d003e01ac0ef800f00d615ac07389f313ca17641e683c1133240244ed40e7801e4654072c9d313ca05d438d40a9a4fa1fea046c08d01520684173856b172e287c1d187c70fa21d043c98dd314fe06840de9009171102a64b082dd1841027e49189cc811b271c18b800703fa0234804931e811b0fbc0fe804b13d20f2c283901720f20c8c3e287c70f961f244f289cd105a27c44e980e101ce039413d87410f461c543898391201226641e282f503d204e405b80a902f22774295808d013d07f64ed8351138d06ce0d9898282b30f5c1c6833502b20bdc79f8feb046907d64e58bbb231a2a1a0efc2ef1d51077671980068097012c016800683b7248c41c41d99072001a0d2c1a51305033649185510199023627f808c8367267c4e5855109f906964918988834717d41b5419b8ad229120c0d051043505ee031819c82e735a414a41498d662f52044c669068e03ec57e4077802601dc009800f05ce28a4044801305ce026e4918a4c8113004c02582e7148a0524173801301120b3c2a784df145d02260bd81490026026c5468013011201de02580768113004c0a482e702e6153c26f8089145d05ce00982ce811306040bd81490ad60b9c009854f143e405c1f787c50f8e1f2c3e48dbd0e821e8c38a871303fa07fc525827b0112026e422819a8113141c009818105ce292c05f8a2910ca0524072817302ce0fbc2a78faf005e280c8098963027204dc0548a3901363f0c044419b85ce28fc2838a03058228620c0c6f502f505f61f4815a82f7004c1738a3300260b9c0a4804b148a003c51483bb04a228fa0adc3bb0345052600982e702922842013c3bb004d0526009804b05ce4a8c125408583b20774042829a80632e241f58bd4802700c40c08012828f006c0a3409f8aa60bd42d48322813715ac2a983a314561f1c07087410466047a013c3e70345004e0188007013e0684009802700d62f04017817b02b5009e1f7809b0aa6141c83c80e12769004e04f800700260524013857b15d237d42a386fa813f001c0a491f90062026c2a9809f005e056c00681a50c52102204fc09f0292001c018802f0586056c587817b801a069204fc09b078a001c0a491f90062027c2a984d30a0e05ec17a8409026e0fbc2958fcf064505ee003814923f2134c35e850700620b0c57986b30a5636620a4c0271e95015e1e285530345009e018809f0136154c013856b00ae1bd40928123016e03840a481a107de07fc83c874d0a0e1d0403590ab179505264b1873f0e9236f440581ff1bda0fbc5d340578062009c0bd80570202027c04d814900d6494c5e041498aa6001c0d385070bba29dc5e5405782f6009c080809b0062027c0a48c0b00ae248c600417b8062001c325856102ae231435284370b5a47120a4c38111ed))))) (q (q (q (ReplayFast.packedGroup 6 0x19042dc85e1042208942de8f6705120a443dd87b90e121f4c39780a7048639c40bb802501aa0ad463581f725310a4611c844b0522136469342919d5a174c23086e91a610a3e14787530b7a3d9c6a68f0719090a3e2f0805b04221f4c3978705048639c40bb80a7056a32b40fb810a8093350c02488771a86016c1a480d90ec21ccc77a828e809332f4682812700b60d243f280d8800f001c02441f3800e07ca146c00714190a1e0038b60850b001c91e427b800e470a13cc007225909de003912084af001c5924253800e2b62128c00713d509360038c2c847f001c60e423d800e2ada11dc00713bd08e60038518846b001c5bc4233800e2a3a118c0071755084e0038c26840f001c52a4201800e2bba0ffc00715c507f60038af683f7001c58841f9800e2fd20f4c0071661077e0038bb683bb001c5d841db800e2f0a0ecc0071491075e0038a46837b001c4d841b3800e2b320d6c00716a506960038b448343001c552419b800e2a0a0c8c0071329061e0038b908303001c53c417d800e2e7a0bcc0071705056e0038ab482b3001c6174157800e307a0aac0071861054680e815502f214a406381870bae075a09cc4bb1c0d03ae1ac866522ed035e93180d712ce04e41e886fc81af219c05580d707ba03ac06b88450df9051637e8f8f0df5035e06b83d112ce1bf20a0c0ab0232490a06bc8670156498c13e83f702820514155825d008a0c9c06b925f0c590516324806e8283498c433824704fa03ec0558fe924ba39f492185a1045a3c342e28270827309f49378dee822b001c541916b1785041e08a8c7682070eac7a7410180ce110207fc00717d20ddc5e240f1800e183a076c0071625039e03980e5891e1392069c0071f4a012437f401989aa00646a140cd800e2ae2048c091016501461f48559077e396446f80510f15031681092a5016e03848558edb221102ce10e81248163001c608409b8136027e003912a8137001c4eb89b105a62702046ce2303f238f2040c3dd11ea240c15440578e16015a03bc555190d015e8048056804f1bec013901080d7001c5f440578046005c71982df009b001c5b2404b800e2f12016c0070499009e70683e10aca1f6a011c00713d9007e0039202802f001c60240138c6e18d45a0400f9746001e00b8e25000e003c00f801701660f5c00980231bfa1f1c02590c08047004c003800f002e02cc13e90010046296c54f891702020312009c0270aa6001c007801f0ad2004c00b9001005a2c244d2810315f500b60138553000e02cc00780172002004c00f827d07ae0c140268dd911fe0332013c007001e007c0598023002e2afc52d802707962a4a013c34f02b1001e03b8007004e0d7a003c02700ae007c003802d07a23d1427b4057804e015c0358515145101ae0258057804e0d7c02b8027003e43043e38741139a2ecc8c68bbc80af008c5448027811a009c025c507003d009e03b8057004e01ac025809b0aa6005c5268bed06824d0c0b38f1b1631012e025806b80d6007c86087c70e820f140038023013e02c404089f2813f01ac00f90c10fa21e4c4918c0b12ca2fb2035c01f00462a4c0768abe804f015c013809f00d502c600b883907a22334860409f813e026e04d8839247e262c90c8a18813f005c1e28553149a21c409d821b05ea4a1458c406b804e012e01180d2804f009c02b80b101ca027c04d88390436012c82888ff00d5026e438809a813f262c4ed809f10e20602072c05701ca02c400f90c10f8e1d0400f8023078e248c04040e5847a007a058c023157e2a7c0ed86b480af02c402b808d000e007c01690c10f8e1d0435e80e51ba60c246a140e58632350a02bc057011b0b9c011808c813f262c0d689a480af005c0588007215e005c0038553003e43043e3874112c602dc47d85690046015c04f8dd305ca308204fc01f000e005c8aa809e8163008c05880d385ce280a058c023000e007c06987c50fa202c46de8793152625948818a9f12ba296a069c01f0ad2008c0a08580816302c400380231332008c00b82e5157a02fe1b1926302ae0c9a058c017000e008c8578a9e8097008c54f89db1696410c00b8e252061009e00b90af000d008e1738023004e28447128016804f15ac011800f1452009c0868017009628fc3fd854f0b061f146de9103145e02c452680f1123203fc52540b18046009c086804b0ff628fc2a7856b0b061f146de9103145e005c0588a1905be28cc17186f5149502c61f08565016228cc3a382e5019608140378a4a81630fdc1f0827d1ad20d3c18d82e911661d7c2cd80d31911008e0118017000e05145848023003e15a400b8007028a09f42a785830f8e37048048afb01622c64062862f017e27fc57440bf9246007a058c023002e001c0a2801f0a9e15a42c1900915f61f443c983dd0aca02c445888c511f61754065806f15e625044b28ae88163008c00b8007028a009c8048afb05ca2c5a011c0270046153c003801f002e253410280b107962f82058c0b1000d008e00b800704fa007c072802301ce03fc05f84df17da2eb41e089170dca040631789fe817f02fc07240ff87ba03fa073c02301ca007c0be83cb002e001c1ee88fb019622c42b288c50baa01bc4a08bac80df09f41fb8d69064e01ba011c0e5003e15a401180e709be2fb45f0819117d5039e0728017000e) (ReplayFast.packedGroup 6 0x28e171804c813f202438b917102ad025e0b38fe280b70cf433882b50886186c1238c8118ea178412087d30fae18347318c731d6a31e2024c10303b205540bb810302b204440868db101e2012402d8fe924ba025c32583df0cd222c413e82590b420b2a04bc39b1b620dc40688105002e0b647e6818080b7192c1ef82af055a09fc116826511e62064087404981e2134c1cd810d073236c406d809f017a19a411492cb03a607240e68097014609ac132825f18fe31c46368c8118ea016c0244111835a05540bb81590dea044205ec10d0179044608681471b6206cc1ef864b022631dc08382af0222399c64f4113821a03c40a38db10366078c7f48e97193e044c62187a72485078e0868669116223ec1168e7d0596327c12d89e08367043406d80bd18ed06b60bb810d02aa015c0d980cd035a0a1408681471f9a055a0d9c155002e06b61ea8df682ef02d40aa410382aa02d40aa81e903f205640d681b3002e0b6408181770402078c11a4103805a07fc08181e3840622c20bbc3e50c960f7c0f1821f02ee081c0c08203845a241c07841e387ca192c45882ad030202dc0f1417785e20dd41e29233242a05da0d9c09f002e0b7c0d941ad835a07f602682df002d06b62b288c50d2a02440fe820104f24044016813703fe25d46f1863e8123024407840bd936602f40d641f983d207e4035814701e2005c011802d00960eec0b483ed0802008c3c5878f005a1dd439c804b061a33f43578693016107e600386ff03d304540ac41df87062f220eec3d5234506de12383f724aa0ebc1ea8fc50df503ce0798f1504fa0fcc0db40f3957603cc14181dc82fb1b9c74240f38ab63e8c0798f8f02fa006c0eec0fb0f3905f675d819b01e60fcc37b86f91ed206dc7c5819f03e619540ee817d092e0e0c44741dda1ca0284049862d004a0b1c09080af00e639a20edcd4f0cea369a0ebc2751fb609b2079cf0f0ab6010c0798a8101ba006c7b48fa302c903ce1f980f304920b1a0dbc0fb10e63b720d2c2bd036e2f6a0d0c597103d066e1f9838f080e0ebc6374195866e3bba0c8c6810df5063e2ae80068183055437c8c32817b02f411d80c1032102f605e80b90341061e144828f040506161ca833082b747047a9411b9d760242084c6c31ac1041600b83e7001d02460488109116e122423e81050236057c106902f098a127208dc09120220422082c09102120f84082410981221fdc37f4091a0a203340c281f30236042404889430e861dcc34c8934821306140f98091023648fc11940918122055a081c0c905b20772068c1f905b2061a048c09102060424068800f023f0b740ac4103812215dc8ea870281230244081804a8237024402541038206005c08ac6f502a9040e0c281f301a238948288277019a0dfc7e640d18122061405a80230586005c08180d103ae076c212823d0be208fa068c023084a034408180230586005c048818503be07cc71681a08207008c161801701f242fc14240d180460b0c00b83c101f242fc04880b5030a15540f98285084a03440cd823106f2286c0c7843526c61e340f480b70c5e0454017811f020600fc10640d1830a07cc01182c3002e03e485f82850be2109406640b5800e008a048c0ff023606140f980ff0586024407f80f9217e0b0c00b8285016a0344003819502b6095c1439362832b03fc07c812101fe065405a80f9000e003c1fd901b0cd2415c1da83af25fa4b920cac0ff0586005c169804c831f0ef43b7410b873a4782068c0d1058638940d240d19c4a0b3c16180d1002e034c08581f2823700bc07c90b51f5a0ecc0c78195056246cc24340d185ce034407c802f1f5a046c04982b085cf3dfc29f80d111f24a8c07c84ac821719c417582e705b6042a175c2db03010b9e2ac83c10dca37fc173880b026e1e4c16d84cb046a0ba61c5910a85cf37fc09d82db01910b3e0038154837706ec6c98457089a3622151c3d705450b362ae845a8583149c72142bd836e05a458042b98d7a0a6c6a141b983723352155c5d31115093654d824d155d0a2e1df9152849b04340fd81f31f4a05620fdc9f105560a2c00381fb085e0932145c2ab13e22af47df828b202204dc1b68b1685172c5c1459152855727c49518beb157a0de40d386b309a61af41ff8f91073a35c2153c3ff0df9095e003824c834b0a9c0d282db04ad0a9e16b82e102f10a6e0a48c00852b02c49518bd91d76242c6074293922a16320d9ce25036505de09d869b02ed0a463d591ba851f254405c8aaa82e30d6c147863902e10a3e3098c2084a3299431b8aa8832f065c5648637160d04fe09f8b04847329a43488aa6837b26bc37b823b037a18e412841b582d605b457841898c1637aa0bfcf830dc105f668c8c4f036a33020bbc2f1027649620a3c01701fe0e0402540ff805a008a048c385002d0216069802f01fe02140c488f302fe0242042c02f01fe05dc04240ff82ee47e400f86bd1ae2027409180f50166051c07f41778736034a093c4491ab1042e0be8635030d029e3e183ad0555021628f808480b716ec02d80a719de042c3678cf88217174c2308fb119e215bc22580b0814f1144053405b824e00d43ab805a814f1e54709823880b7016c32080a7051e34a2053c5e100b6084414887530fa61cbc382824302ee029c15a81f702163a6c442429180b6)) (q (ReplayFast.packedGroup 6 0x552158c52905410abe6c08d910452319a12ccd3b04b23482155c10d25963ac47e842a18e0604340a38d13072619c414dc0490dbe1bfa147c95b051d0a5635e84091a860b6414d429195360b74539428f851e02140868e33052216ec828809e8523134c6e480f0851f389402682d5001d0a2e3598bea850f0d2c01142858c0a1ac436d42839a3631440d78cd68363310c68a81b1199d0a0607f804a84b7013483481568487090c3b1879f04b5084e10981f284ff1a546e14233846634bc6a2821f1a49095e0208110846709fc11982571a3d09fe69682211a4509e61108d7e84ef043404f407f888601fa12dc44308590146229805084b31154028425788a2014212ac51700a1093e20c805080f301e4028423f8a1a014211ec50b00a108ee2278050846b1134028423388960142114c44900a108862238050843f1114028421d8c12014210cc60b00a1061e4a88186842f1a044894185879e0612109c3ff01a508360868056806347c401841c983924ca2103c01505010816034901e8407033491f804a803300649b8420184fa0f441f983b6832f2efc54d407b80f6014209fc197027d07fe892839c83d30a943294187830e2d5a0f3c5f303ab039422040fd870a03f20c7c093010e00920c0c04103c505be28783850385053e0d88d0f19c503de0ea81f30db2125a010c021019e268a010c0f700420482050cc21049a2f242ab8332804305bc00380f709e207a42b886f7005e3efc379818f1c9e0494281807504021ba40108137002204bc09681cf0a9607cc248814f01420dc40e287370e8209ac0c081ff03cd06061628d3a814304946898e4f039e07cc0508fb303bd028672781cf01423ecc02882c50db234ec69b836a829f001c07b818f02de00840978493024a393c10086e903d21bcc1318527029e014412f825b1a260604679830f24da2f220f3cc21049a155c68681e715f22ff41cf90b28043001c10086e90c9a063c0f485710de60082100c00701ee04940f486f3055a07e613481eb8ffa308469e81278cf234ea07bc0070ae21964003818f024e393c08c83df01ee222c0f481eb096a124a0f5c007031e0f7c44586f3021a0a240a88d3d08b63c8c7b285f51a7e31249ae8d02824f048c04e81eb03e6048c093800701ee1bdc7df86f3014208040fc8d3a8403001c379818f08b607920fccd3d0cf232ec5e4813b1d7609320f5c00707be03dc354888a824f001c0c783df01ee409444540f7800e3efc32680f7024e050400386f31e5e07940038f2f031749b402841278dd2001c0f582a5054219340f486f70de6063c1ef8f2f20de0a24028812301f605bc426812f1c36124c1fe818b02a20cf430e85f50bb6017467985c103f235540938c5483f300ac1228dc718b107ae0c780070de615c40f4864d0dd200820f2cf2303d61872010c4cf03ae15240b7802081ef07940b780f7000e1bcc32681e9031e1ba4267854903f1079607b81e9031e1ba40ebc4ab099d0086254802081ef001c0c786f30c9a0a9431781d703e6080409b8c21016e1bdc7df8e4f01ee140c126855703ca1d0c39c820300ea3dbc0e28205010e0872102d2e303bd080e09b855703ca1d143d58571024605bc09791bb0a95075e2318e4f03a2073c0eb40f7a54603dc837420183d2001c0ffc6e90b5507e610c802083d30f7c0038f2f03c7352c155842683a700240068ccd0339073600380fe8393063c2ae80fe818319c40dd86f5247e03020ddc02d009506ce18c89e8835b12ac467418b9b1e35fc2248c648303363c6bf84471b3d05de7cd813b1ef905d623981bb00a105ce12a817282a311c454c80508227138c29b84e08153081486a85630ff602a4253848923ee15d423e8a210a0225f41104103899e233c84840d1a4ba47f2062c18b0835026604c8d3c816314a40f9405181623aec0284097871620c2028c0511472303c0a88aa1012e2fc41c2828b15fe031460a923f176a034408989dc81a3156416f8b4f04560f5c068813705d22f6408188a126c610d434a862f016e43da068cdff05b218bc8748b8c818b303c0288a3902a22a8404b8bf105162bfc05886f318260a5417289dc812f05445508c0f00a228e428780b1018a2ed409d8383012e2bfc0b58fe30dee305204bc051147203145da838302a22a8409d8c0f0a1e02c437b9351012e3052062cf7101a1014602880b102a22a8406886f7182a47e45a79069181901460588051182a03143798c12818b034c4ee82e517e101465f880b1181e054455080d11f3e2bfc1f48dfb00a22ed41b88831169e0b7c06289dc82a303440a8884517e105466078151182a02c40bb80b1085e2bfc43f83dd169e064c16f89dc82a3303c05883e110fe2bfc0a88175147105460a880b082ef054451c4175a3ca0db2028c3c101620fa46df856d1472237c0ba8bd902a22a846fd805082a3054402b4113a5460342088c9e3084d040e1f28bd881a31af46a18c0f0d662f62042d009010a47e404f40bd810a008a04fc091019a03b40358023005a012c081809f001e008c016804b1f8e084c1e286710df61c0c05e80d1116e11dc0ab824f0176155c25190a4820700b40258103013f012404f8dec820719c408f40d1804619c438186fb07aa0f147e382130ac202f4746866b0cda085c378862f02ae02ec2ab90a5116e0a443a240bd8046) (ReplayFast.packedGroup 6 0x358c6b2822918ad01460e584111ec10076130826b0b9617242e2861919e600e400e820f0b7a1d4c3e98e5500a6016430c86170b9209ac13085cb19e6014403c801d0b8e0a6401c85c5041e16f43a987d31caa014c3ac879b045233242df808100ee0aac03e405398b235546ba80531daa0cf416984d322361acc157401d80a201e42e58cf304d617242e38ec5019631646bf8cc7003a338a065c051085201e428185cb19e617142e386190b2601640658da504a6007466540cb80a201642e5826b0b9200e467986190b6216f43ac879b01d2107c03bc0770196008a074c19500fb01ec0f9405980a201e42e5826b19e617142e38c6118ca30ec14b831101d201dc065828080a3172c13585c9007233cc13085c50c2e18642cb85b102c601f40288c610b7a1d643cd841f00ee032c0ac80230cea318c24a8fd080a301f40b180511ab636542de87530fa641dc6cb849519660164769833d0bd61fa46cc407d82c635dc6bd8c591aaa16f414b87530eb21f4c38f90771afa12546588ed300fa17ac6c08ebf029d058e0b18d7718b208d46ba416382c601441148d8682c7316c10f8c5c80f3172c13585c9007233cc13085c50c2e18642d881d102c607cc10785bd0ea61d643e9879b042e056429784d300f2107c03b802300f60b740d64079841e16f43a98e5518b235d403c82d2842f058c2e58cf304d6172401c86190b8a083c2de87530fa609840408c591aaa35d483b87c1037a32c42b884911de502062e58cf304d6172401c86190b8a083c2de87590f3616c4040841e841f0bbc6bd41e79aaa08a46ac41bd85aa35f20d6cc5b1eda31520b1c4bd0c3207440b184e91df9058e13585c904c2171430b86190562036444282cb024634f47e8816313e219d46be416384d6048c7e88023019626f206cc48d1de500760d4801c819701dc06585c90b8a120416680db0ff9032e30b807701021bf42b8826104d617242e285c70c2e18642ca859307360e541c780cb100e0f4412e80d90fee19bc851848f1a7a22147e889f10c6a271206ccfe90b561f52065c1f30b9617242e285c70196036c4af92f100f606f44da82b71351032e61f8f8f0fee46c425d8e3908be1f52040c5cb19e615c403b8619049e098413585c90b8a171c30b82ef08fe0bac04085bd2362036c3a984810fa626bc2d5882900ae07cc03d823f18b6315462e8f6d0a863e3c19240818c3209ac13085cb19e60a2484e87530fa6076c03b85c505de11fc17586170b2a164c0408fe907ba097433740818c3209ac2e585c505de11fc17585c70b9203644b68081019606b206cc61904d609842e58cf3051242743a987d303b60b342e2807705de11fc17585c70b920a6430b85950b26165c92e816301b24a74100866e82c749747cb8db502c623d206cc0d918b6315410f8ed518ba0cf4294839c81b311fc17580510452361c29481f301a201ec06c89f10c6a272a0edc1db18b631547ac8c6283b708a416a90771ab101de30b8077000e1bea03bc2f500ed03661718311045230ea03bc07704c209ac2e2861903b6001c06c826b18c20bbc02881e681b3164c2cb86b9090200842e4847f0c7218c406c82af192e266c3ea40d98b8e1714003888b0b96172433a821719e617ac2c985b1041e42743a987d301b21c1c3438ce726620a6210bcd5f042e03ec13b41db8c2e076c37e42ef9b1608a463042eb986e08a464642e7989208a469541db8c2e1bec03b838f0c32098413585cb0b9217142e3861703f603cc2cb85930d7e16542d8866f03b507ee19c87d483b70a6467981db041e1a1c69e86390c6242743a987070bd6178c6af407784d617242e386170c32056417380770b560baa03bc2ef0c2e0e4c0f9838b17920bfc17d92a318120564086887b0be209340fd807685ff09ac76e42fb82b20bd62e485c70b550bbe173861702b2186413585c90b8e12ec15785ab05150bae1c786bd05160aba173c6170c3209ac2e485c705ce048a0f3c26b1b2a162c091833903cd0b9e0ac85ab11210b4e21885ed18aa08a46aa40c586722a040628c0080ef01dc61486f9180101de03b8c28818b01dc614855f1efe0b845af407783c21bcc5598f91018a30ac5e080771831031616980c515ae15c432c808885a70d2c06282d315950b8e66483111b1d0b561148d8c859f2f2431c8bae8533363c63282291afd00e6679879700723162145c28b1851094611d8c48847308e4536863904a1004e6058013168e18dc14c8c20858f117426081110881096612c8c4884a736546c5920519c908f695180fe8383086411e86da82f304ec0dd40c9847e01ec0e1406f80de003c06486df0ce2119c02440c98e06009e007806f004e0f8492a402787e60734013406f90fa0f840e686df1c66070433886f50092383406581f300de032412981790b6602a2037c8b10baa01ba0e0c703001e21f41f0899707e60804346825d0ebe43840e042c5a58e1322110cd2b1a42088469d42b180da079a13bc3ab1dd100ce150900904ee0ac415083f11bea0aac0198115019a486402542b18542021402642ab85420214051c0a302b10a3e16c800e832b147c29482b1032a0e440784195832a043415880570a52021414780f11e8a0fc41d6836706d2072c12382aa832b14a407882b10a523d141ea810d01fe06546a083d5021a03fc15ec04b0d32))) (q (q (ReplayFast.packedGroup 6 0x5608f80ad00fa005432a86ef011a036204cc099023a34ea06cc655027207c4437912901b23bea09cc00f01b634ec63e8219184226cc4f84015823e02a40f98139002a0a24007811f0c5e1bf4374864502b2058c0808cf301be09620b1c0991a76334c2da8159105201cc080816d1a0614b4624415989da0c4c18389be82af01b40ea4139823e01f4046c08d02ae048a046c0f503a900560428f7307a2003c08f807d117e05640468073088209c41398015053e100c984408d81ca2a8c09c8e8d011a08ba0acc11f02af0064080415580d6008a0a7c4111ca5052e0198d4a828f0f5c65291a9004904e63278f0d196d04a6341805b001d02d605a809f1aa1047e04f8022822b0ab40b14111816a003c0ae831c81ff129c07f4069814601a2003c2c7000d03060608006818b03140034107832a001a082c257000d03fe5eb800681e709fc00340b18162001a078c181000d03b60f1800681d7044400340e181e6001a06fc2c1000d0356149800681a7148400340d19d4a001a066cebb000d02f632c8006816b15bc00340ad8b12001a054c529000d028e2b88006813f156c003409b8de6001a048c573000d023e37c8006810b1bdc003407d8b16001a037c55f000d01ae2ae800680d33424003405ba6ce008466f404d80660542025c3950df9012629380068047393c00340198a36001a00bd09b0591003e00e861c800f001c00c80b50df5001e00b80690ce20124035800f019a012c3ff88051b7a1ce480481d9000e03b400c802301a6038409180751a9202fa025c1570aaa00640118e0b00de4e4c025400f802e01a43388049001e02dc8558749101637b46e6804b0d2a016c12d400f8ce2005c024806900fa003c026825b03c201a404281d90992080a03ec01900460fcc33480fb1c56096a026c01703c201a43388049072a012c10181f3010a013202dc395270618bc07f401780d23dc400c80690046066c007801700b60334025804d800e09ec00c80b502aa0134094815680b72114034401780fa005c7b8805b003202d404780cd057a07cc00c80b5009604ec8b18154811f0064143407d87fe01a2037c04d0a6a055a034c019016a1bfa02dc0190179001e00380908067024c08240198066016c0ec81bb019a026c00c923f0229016e00c90090032211402d8019021a03c49a391b10ac63cac9a387f7021a20bc71c8fd1057649ea02dc1d91f22016c03e80f10096129c04d801901e215d49a390d5011e10f403780eb1ae601a47e8406f8032158c7958137013603c421e85750ce2012400f8503098214740e282210e7a180c3fc806f0d5e1a6436b406f821a08142808f611fa1016e4228018805b002c004803b11cd0066016810d013e026c37f814b003100b602d8fd100b60a8401680a30136076404f810d029e01bc65d816500360e7494c866924c6330a02dc2a1005a028c04d81d9013e04340a7806f1976059400d8207073a033426880a9253219a493180d5009a02e402d40a985420764086814f005a32ec06880de81470a840ec814f197600f402192ca80df0a840ec814f021a051c65c806f008600f4083406f854200b4086809f028e07640a78cb9040e3ae466780a3057601bc2dd40a3821a01ec7b5409f813619c4003829a8137026c38186fb07aa495204dc10d0e061bec013809e80df05ac076401f908a026c3fb810d00de015c0cf828d0d7a007c674407d87060df4118406f80de402428e807c80df0f4c05180a9015a0e3c0378199070d02b6086805703e502a603a8fd08147402404d8075004e07cc03d9251086615d41e987f71d263ec48ef8191230d026e04d900903e5026e03d85271ff901be03a81b1035e06e2013c027046e01ba013c6f70dea1fdc086802707a601bc0e69299202238cc728886101362114078409b80c201b4434901109a615d425382bb0152081409c817480df043401385651279009e08686f70dea1fdc037811f004d01be037864d0dee1bd40ac82dd001e397474682011cb6026c180875e813725a4124802480df1bdc37a80a280330f847498e0d0aca44a48d880af0dbe19c40248023041a006493e819c80330064706856507c221bc894809b015a0ad433483f700de05cc16840199c1a40442b283e10e06231474186a509861a7c25c808f015210dc56e843f00323c842368232832705740d1861c82bb00747034105808e049207fc395058903a61f2815c81a70fb488340c180c603a205fc16904aa4a7a003c0bf0fee001c06680231b9207cc0608159000e02fc01181b705ba003a05fc007004607f40038023002e0a3c00380d301fe012c381832d019a48fc05f815481a7001c011803303e5001e71282c3020a001c0c980cd01a6005c0aa8e2d047a012a069c2c301a607620d6c01d1e4506562ad8527098212cc25f89a082f31af40d98d4282c30584011417582a213040ba41718ba207a20a7c179019903a62ad80a510ea146c6a840cb80ce134200ec5c51a7a00742e585c90b8a171c30b8cf301d2053c37e8481059a058c0e480db02e2032c6894171832a05c46894195859e2cb20b8c3850425058e4af87fd16ad053e0a7861701d21bdc1e88170829f171430b85c701d200742e5888b0dfa3e4c0b840e98b8e171437d81dd0e05032e1878d4081030b9c6904079837a318a03bc1e718a9016614b8da480a7) (ReplayFast.packedGroup 6 0x38ac37e83ff117e388c00c8cf30516353c176876d0eaa16f49b780011b06355c7828d84802309941158bc90706344a006c00b093a048c03380ad093e0484057803b004a05340a2400b81de03ec07c800b001a00440548015044200cc01c814501b900e60f980390249005600a802b80663c4200ac00d028a003c2fa80ef01f6002c00880ad0932152407c807d0012005411c803d016e046406e805300560114610826d06e20e54009887b20a900f609287fd04d2257c15f8b20802b00340778011015a12642a480a901f20024107811904d2063c00a813100fa133c70281850df900e60f7800919b608840828d3d01be308409f82390aae257c5ad8b2716ce42e4217888f00260e54083401180fa00fc03e80e7056203d40778025002201140274011806600240f5400d896e130400580f901de02b403e8009001a00f408c81cf0022124c0f5801583e60574135801d0a02064c3fe81a519a5003607780f5024a010c012814d01b9002e07d80ef01ea01f4004800d004a002c00a8039025e124c0548009098202b4097815102ba140400785f5025a4b8c0258267217a0dbc030405380a601e2030c151001e17d415f8408809707cc0a8800f0b26057400482830326012c029c675041d012e5e4828b070635c201cc00901ea0054006800b01de0094056807d0072037c01f849902a2152478f81350456099c1d88df901ed00fe2558492807312ac0538f54802b046415680df03f100360068508801703d407c80ef00fa002400880250266124c00580151e2200ac025892880573814267401582ce0d2c281800919b6054406f80eb097e3e5c054819f03e622fc050400b82320ab413480df0441002608f807d015a005402e80091a96002c02d8129240a0544031802b08fa00940958071007211f4248879d0042047437e4039802a017400581290012352c08f805b240a054403e80ad005611f43128549093a0044159402b8396152c2738133006d002e0048d4b002a047c7b0800b1d8a0962005c009002a047c7b0805d1a9605440d69085001e17d4144859d19be0214374829900161d743aa803902e2099c11592cb00a603f4058400b80ee01e40ed907718b1002602e8015023e02b400480850caa337c0079205001600ac0a885cf1e02193a015c1cb117e224c08d8ec28017005408f805d0012021466f9205001e19541e8814b00ea033c0e5803d007e33442e6806101e6074a004c05d002a047c3178009240a3b1475f809919bd002608f801500ba02a4004800b00562c8c11085c51c0e421400785f504d6337c68981470dde1b647898342805734ac0548c4905ce08ec6908d3b01be12fc842800f0bea33cc00c8d410512176c68185c110ea0cf4015407580ba005408f805b025248140264071a022290432a405d823e006401740379e2e24940bd403187f20634423402f8d0600bc110811f00d207cc04d8683011e0054056807d0982037c6a585cf1e0e2c8c0a584bf096621d4965854b0c4a195c15180fd24b60d74689402f80d2005408f807d09de01c40178d4b0966003424987f4805f047c03e801500e2026c902907d00d213bc03a86011d7e3b1c317867f011e00dc044802f03a602cc012812b0266075c249829d028e0ba41b8803100ba22145ce405d9a86054c0a49363083900de08f807d002a01c404d920520fa01a427780750c021a0c04780ad105200dc02e4075948205344bf405d912607fc0454037a40a180483e84290c5e059c281805d07f2063410585a30926129425b807524b607cc01f803705d20dc406487350e6e1ebc6e084dd0a62023454f9283157d02363a081ed22d607d45d9407583e6279492d8075007e00dc17483711332070c2ab81ed0e6e45ac4e5405d89de4814300907d00e23b1c20880951d423d8409984cf224a0a7200ac11f0162047c00c811f00fa0054341809b0cfe0174046810d0ce208840398089016604042ed907d051200bc0728493110a102419e8ef10482340a072c4ab031d02ce09180f50926055c25580b320f902360d3805d002a19fc04d8683011e047c056807d044202340728019105201cc44282cb081205047e88138828301cc080806701163cec2cf8eeb07160a7426740e5823e01f400a868300ba088407280150d06017408f822100da01f4056808f0cfe02340d3809b1052124c22090cd20fa350c669825902fa498c8df408d8442082404683fb07f20a540bc4139933a26ec21789c4811b3c6421d815680bb005404d808f023e02b403e84c101be173c7838b23029607bc0548019097e12cc96581f31052152c3128657197605e415180fd1332125c09d8139133e272421789ca802b047c00a805d1646023466941399d4e082202ec01500ba04a4110411d80420384920405d802a0174842822080bb005402e80d9893a06b411040619b3e09e46c7405d802a047c056805d0ba20a94116806102a24b2c70381ad001e17d413382af06d6126474781b280c302a49a6405d802a01743778cdf001e088202ec28900ba047c03e80611dd629040a08015015a088449981ad1d6e4bb4154405d823e00540568f0102a2171470381ad001e17d432782af0932176c02e80770dd2152414c8501007220a43a987d30d66091201cc039250233ca046c2e7189234842608cbb035202c200ac01519be17cc2fe862f0131)) (q (ReplayFast.packedGroup 6 0x1ea43da873b0fe2044c0df816f03821b6c014805500fe1c7471087230e564d7c0a18485000a030a001c001000e1acc01081f30a1e0f941c289f113ca000c29c853b08f204f43d887b70f5e37043be87f1267e03a42e188dd0db60a14179860711360bf2001c001000e27c401081f300621acc28783e5070a000c33b83a88063000400389f1004207cc0b686b30a1e0f941c289e50c6618c433c86db0fe21dd43d785c3082e044c10a82f30bda10847b64003804207cc0b686b309e6000400389f1004207cc0b686b30a1e0f941c280310b861dec3ba87b50fe2044c00181c0806300040038211004207cc0b686b30a1e0e144f889e5074e0bcc178803102261ec43d78dc10f0a1fc499f88dd0db60a1430382fc80630004003802103e61acc287838513e2062417c867a8043028c00380a907fe0352008c0070021007600c80fe8037000402b401587da06aa003c0a3002a001c01b80bd00f600c2003c007011e01a45198007011e2a7c047809b000e302c003808f003648fc5d980970c21006e05180d100320ae2003c0a3002a02f401b807b0062034400c801b070a007405180d1017a001c695401d8146005405e803700f600c40108009003a2aaa018c0a3000202f406880190036027c034802b0062057c25b80330442311c340934d093900ce00080690926032c7e88014806300040348a4103de46c493d80810faa0962015c0a3000212cc2608046804b0db41dc8e808043028c05e80cd003634ac00080a300420efc04d821b00d207cc8a9801500f60e14004811f00360784003801d004a2c243ea83f917f5001e00080a3000e0112012c25900ce21aa010c0a3017a0334034824b002a01ec1ff802100d231241c28d13073a097c1358265060a340c69d8cf305b20b7c2f08241043a088a00ac0a300020054068801902f10056051801500d2023c01280d1000207cc4ed89a5085e00642dd401581460004012802b061626dc05e89e50c760052015c0a30002414403481f3011e276c1c283f9004a266491f80bd139a006c1c5804b1a210096000809b13e50086000833d01360334485821a803b000403487fd1892344c93d801304d600ea009c001002500560048d3c8027056c052400b8002129c00c81a700f6095410c8073022231a2000c06d0001000e2f6805f0485000608f80030016024c043807d004a063c00a803f019a07ec00e810100020084009879c804b002c08f807d0006028c077847d002a127a005c02b0006048c24a811f00160024012402b800603340fd40139c1a0f840638fee8007004c018800f00b60034001849d005609a408c81148063000c1104013800608840018683002602540924013802600ae0018080802704649994003800600c408f84c1006603ac01a84268007000c08f84c1005600cc0a580eb084e336c2c98595007a19bc71290e50882004a018ce43005600c413a8003023e1304019800b01d61bf41c7828a8063000c08f84c10056028c0348041020a001c03e8427051612cc018854b002600f407080851fee22fc8f180388007010c020811f0056130408284bf000e109c0d08d43000634d43618d2e808700ac051811f00fa01740918685096612442a5403780d207ca009c013006e088401980a903e613046a58d3d024e0934021804f179204ec65d404f898212fc1c588cb0df9010e0cf804f19a5004e01b8221006602a40f984c106963e4403a90111a9634f4009813f0b66223a01bc0a9044216ec030805100824d34213832b0b2e3c0c24e40358342350a017cc2100ee2f2200dc03510520174214802f003600d401b822100d2325404a4037805e006c01a8069005a4d3404c402f803601a401a8041084e06846a184db014a018c669401b8036014c2e48ee51c8600d401792cb12be0ab44db4035885200d40018060806b00ac01a82291a4100d60018c48803710a40404003812211a404880931a9601a404f811f015a0244259854b011e34ec26084bf012604342138e43011202342d881a119e600dc0908d430036010c001825f0d861b2c6b74003811e177c034826f073a0cf404e80350306331464c80030f7d00d601a8225044e016204ec7530fa63b540844091885202443408220812310a4048849c813310a49998220812310a408c809104421a0c04ac2690229024608f80ad013e12cc2a5808d80ba11a424886848113024c034805d08d2109c72186850b26124409080af0112063c0218f1f021500c6048803081173dec156408387a222aa008c0810022096203cc779161d01de2ab817680eb03143fd4073803202d2038c049004501b605180bc80c334ac029c2511a75013e0da8be502d22c32018c3f900620822026c0671e3a01cc045404b85ee01cc0419112808f027c0f78a410a96011c8ed40458966027c6238493021e011c259809f1e4e152a021cf911f2e037201ec5950b260384337403b80ce0882012c6850001007672280090d0900560338aa31c89001e0338041000d00462f9800e801b17bc007400b804201ac09281230156002c26084b70986054403681028017006409281230156008480880dd009a0114039804e8003002c0918121093a019c01d8007000200740f240079e5a001a000c00b024602b424f8121015e00ec004800d01ba000404e81f28003048c24e828919b611940868011217a) (q (ReplayFast.packedGroup 5 0x2bec0108003006500260048055001900260308c49034e002c0f08087031609a40048c7d055a011c0278b56801701b400580470031002e03081e1034e31240438c7c8007002c001806f00e1000e005801b03e6002c00d81f700c2000c269816b1892000466940038022002c001807480170044005806d0316003c2fa81ad0042017c54f8013116629fa008c00b002207cc00d80228023002c011801500de00140698075008a00948a9400580c201bc00281a7002200b4028806300ce00341f080ed01b10046625802b0021005601380431fee04dc0378005003e00541f88f7110b600a41b881c50e6e37048a68018802b3fdc09b806f000a007c01c837d02d20fb400a874f0a62012c3ad803f1ed200a2005c00b03c2004e01e807718f9002e036800b04aa00da005c037001601740098017005e004c02e800b181500be009800b00a62fe200bc061002e00640178057008e1d143a187270e7200ec05f804b006a3764018402f80fa00ba009c06903e60f4402e81e10026390c0358087011101ae0308c4880270174008806903c2021c035822100ce0024009406b84d2020a02ec08500160f7c02a81e100d207cc0308c490012021c07887fd17f10156035807080170ffc006806900d607cc0388385077e0fa41ff805522a60064001805c800f01fc010807a8007000c003800a805f001c0174083800e020a044c00701150006000814e80e70004039404d8002013200fc01f0005009e0138002801f001c007408780023252040c0010146030203fc0070522000a03ec00703bd01ee0038197000501de000818680c700049a6406180f6000a02fc2dd0005017600085ba80b700044194059800e057202bd171000501567e6800280a7486c001405180020292027c0b90005012e0718002808f02ec0014045800e3022021c007186500fe0038ba4807b000406d403b822e000a01cc00717d500d60038bd08067001c58b4031800e2e12014c0071791008e0038abc80430b940014019800e308200bc007180d003600386fc8007001c00089e5000602144f9855513e218d403481f3013e005c4e6869907060014006817e802f001c00089f1000602144f989e502c2266431a83951ed2271c16b82c5136d000e000800313b500360388218800b140c0114003800e000400289f100060b8416d89b713a6035c4e340058002001c4f8811f0092000c17082db136e0f7c000800713a6271c13e824707ee498c00b81c7001a0882001c00107fe000c2dd801902aa001c1534003800e00044f882db0002001c01081f302da1acc28783e5070a27c44f282e10062000c1d083bb077e170c3bb877b0eea) (ReplayFast.packedGroup 2 0x1b811f00920184624806d034e001c0398003034e001c0398001000a0e3c0268ee7034e0194131805100820882001c897000601e2003c1a700da00147438081071e1fac031804100b600741fa9255009a0eb4110805904c60d9a002c005001600247128006800b01b4002400b8006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32176 : (runProg 6 (evenMask 217) (s32176,get4 s32176 0) p32176).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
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
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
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
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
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
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4477 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [12] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  intro h16 h24 h40 h60 h63 h64 h80 h84 h88 h102 h103 h104 h106 h124 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R (R (R (R Z6317 u16 16) u40 40) u80 80) u104 104)
  have u77 := (R (R (R (R Z6318 u16 16) u40 40) u80 80) u104 104)
  have u61 := (R (R (R (R Z6319 u16 16) u40 40) u80 80) u104 104)
  have u125 := (R (R (R (R Z6320 u16 16) u40 40) u80 80) u104 104)
  have u128 := (R (R (R (R (R Z7467 u16 16) u40 40) u64 64) u80 80) u104 104)
  have good : Claims4 f s32176 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3874,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z750 u13 13),Z4919,(R Z750 u13 13),(R Z750 u13 13)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z5742 u63 63) u127 127),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,(R u113 Z2617 113)⟩,⟨⟨(R Z165 u20 20),(R Z4156 u102 102),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u93 Z1077 93),Z5121,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1945 u40 40),(R (R Z6940 u16 16) u80 80),(R Z1945 u40 40),(R Z1945 u40 40)⟩,(R u128 Z2871 128)⟩,⟨⟨(R u103 Z342 103),Z4462,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u93 Z1299 93),(R Z5279 u102 102),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2241,(R (R Z7414 u16 16) u80 80),Z2241,Z2241⟩,(R u128 (R Z3314 u127 127) 128)⟩,⟨⟨Z543,Z4737,Z543,Z543⟩,⟨(R u60 Z1426 60),Z5536,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7746 u40 40) u104 104),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4030,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z904 u20 20),Z4979,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u106 Z1752 106),(R (R (R Z5813 u63 63) u102 102) u127 127),(R u106 Z1752 106),(R u106 Z1752 106)⟩,(R Z2705 u61 61)⟩,⟨⟨(R u84 Z186 84),Z4246,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1131,(R (R Z5156 u63 63) u127 127),Z1131,Z1131⟩,⟨(R (R u103 Z2028 103) u104 104),(R (R Z7073 u16 16) u80 80),(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,Z2979⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z4529,(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1343,(R Z5422 u102 102),Z1343,Z1343⟩,⟨Z2273,(R (R (R (R Z7445 u16 16) u40 40) u80 80) u104 104),Z2273,Z2273⟩,Z3372⟩,⟨⟨Z562,(R Z4775 u102 102),Z562,Z562⟩,⟨(R u29 Z1469 29),Z5579,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u113 Z2513 113),(R (R Z7806 u40 40) u104 104),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4064,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z958 u20 20),Z5042,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1815,(R (R Z6780 u16 16) u80 80),Z1815,Z1815⟩,Z2762⟩,⟨⟨Z267,Z4361,Z267,Z267⟩,⟨(R u24 Z1158 24),Z5208,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u106 Z2177 106),(R (R Z7197 u16 16) u80 80),(R u106 Z2177 106),(R u106 Z2177 106)⟩,(R (R Z3050 u124 124) u127 127)⟩,⟨⟨(R Z483 u42 42),(R (R Z4587 u63 63) u127 127),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1368,(R Z5455 u102 102),Z1368,Z1368⟩,⟨(R u109 Z2314 109),(R (R (R (R Z7465 u16 16) u40 40) u80 80) u104 104),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3452⟩,⟨⟨Z589,Z4821,Z589,Z589⟩,⟨(R u29 Z1504 29),(R (R Z5642 u63 63) u127 127),(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R u49 Z2531 49),Z3741⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4114,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u84 Z1024 84),Z5090,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1848,(R (R Z6858 u40 40) u104 104),Z1848,Z1848⟩,(R u103 Z2816 103)⟩,⟨⟨Z300,Z4402,Z300,Z300⟩,⟨(R u24 Z1216 24),(R Z5238 u102 102),(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨Z2213,Z7351,Z2213,Z2213⟩,(R (R Z3179 u61 61) u64 64)⟩,⟨⟨(R u106 Z504 106),(R (R Z4690 u63 63) u127 127),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1402,Z5499,Z1402,Z1402⟩,⟨(R u109 (R u106 Z2361 106) 109),(R (R Z7609 u40 40) u104 104),(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,Z3503⟩,⟨⟨Z671,(R Z4872 u102 102),Z671,Z671⟩,⟨(R u93 Z1536 93),(R (R (R Z5679 u63 63) u102 102) u127 127),(R u93 Z1536 93),(R u93 Z1536 93)⟩,(R u49 Z2579 49),Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3878,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z773 u77 77) u80 80),Z4925,(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5749 u63 63) u127 127),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u60 Z2642 60)⟩,⟨⟨Z174,Z4182,Z174,Z174⟩,⟨Z1095,(R (R Z5126 u63 63) u127 127),Z1095,Z1095⟩,⟨Z1949,(R (R Z6963 u40 40) u104 104),Z1949,Z1949⟩,(R u49 Z2902 49)⟩,⟨⟨(R u103 Z346 103),Z4469,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1311,(R (R (R Z5284 u63 63) u102 102) u127 127),Z1311,Z1311⟩,⟨Z2249,(R (R Z7418 u16 16) u80 80),Z2249,Z2249⟩,Z3319⟩,⟨⟨Z547,Z4749,Z547,Z547⟩,⟨Z1440,(R (R Z5541 u63 63) u127 127),Z1440,Z1440⟩,⟨(R u128 Z2467 128),(R (R Z7770 u40 40) u104 104),(R u128 Z2467 128),(R u128 Z2467 128)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4042,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z908,(R (R Z4990 u63 63) u127 127),Z908,Z908⟩,⟨Z1765,(R (R Z5859 u63 63) u127 127),Z1765,Z1765⟩,(R u113 Z2719 113)⟩,⟨⟨(R u1 Z195 1),Z4313,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1142 u88 88),(R Z5163 u102 102),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u109 (R u106 Z2115 106) 109),(R (R Z7077 u16 16) u80 80),(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,(R u106 Z2991 106)⟩,⟨⟨(R u1 Z420 1),Z4536,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1348,(R (R Z5430 u63 63) u127 127),Z1348,Z1348⟩,⟨(R u106 Z2281 106),(R (R Z7450 u16 16) u80 80),(R u106 Z2281 106),(R u106 Z2281 106)⟩,Z3412⟩,⟨⟨Z567,Z4800,Z567,Z567⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z5587,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,(R u113 Z2517 113),Z3672⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4072,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z968 84),(R (R Z5050 u63 63) u127 127),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1822,(R (R (R (R Z6785 u16 16) u40 40) u80 80) u104 104),Z1822,Z1822⟩,Z2773⟩,⟨⟨Z276,(R (R Z4365 u63 63) u127 127),Z276,Z276⟩,⟨(R Z1196 u88 88),(R Z5213 u102 102),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u106 Z2184 106),(R (R Z7257 u40 40) u104 104),(R u106 Z2184 106),(R u106 Z2184 106)⟩,(R u60 Z3060 60)⟩,⟨⟨(R u106 Z489 106),(R Z4603 u102 102),(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1380,Z5462,Z1380,Z1380⟩,⟨(R u109 Z2322 109),(R (R Z7472 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3458⟩,⟨⟨Z599,Z4827,Z599,Z599⟩,⟨(R u29 Z1508 29),(R (R Z5649 u63 63) u127 127),(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u113 Z2551 113),Z3760⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4119 u63 63) u127 127),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u84 Z1031 84),Z5098,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1860,Z6863,Z1860,Z1860⟩,(R u103 Z2823 103)⟩,⟨⟨(R Z323 u39 39),Z4416,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u24 (R Z1223 u20 20) 24),(R (R Z5246 u63 63) u127 127),(R u24 (R Z1223 u20 20) 24),(R u24 (R Z1223 u20 20) 24)⟩,⟨Z2220,(R (R Z7375 u40 40) u104 104),Z2220,Z2220⟩,(R u128 Z3195 128)⟩,⟨⟨Z518,Z4703,Z518,Z518⟩,⟨Z1409,(R (R Z5505 u63 63) u127 127),Z1409,Z1409⟩,⟨(R u45 Z2383 45),(R (R Z7705 u40 40) u104 104),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3531⟩,⟨⟨(R (R Z695 u13 13) u16 16),(R (R Z4893 u63 63) u127 127),(R (R Z695 u13 13) u16 16),(R (R Z695 u13 13) u16 16)⟩,⟨(R u29 Z1556 29),(R (R Z5701 u63 63) u127 127),(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u49 Z2589 49),Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3990,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4936 u63 63) u127 127),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5782 u63 63) u127 127),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u84 Z2661 84)⟩,⟨⟨Z178,Z4198,Z178,Z178⟩,⟨Z1105,Z5136,Z1105,Z1105⟩,⟨(R u103 Z2019 103),(R (R Z7010 u40 40) u104 104),(R u103 Z2019 103),(R u103 Z2019 103)⟩,(R u113 Z2939 113)⟩,⟨⟨(R u24 Z356 24),Z4494,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1327,Z5303,Z1327,Z1327⟩,⟨(R u60 Z2259 60),(R (R Z7435 u16 16) u80 80),(R u60 Z2259 60),(R u60 Z2259 60)⟩,Z3331⟩,⟨⟨Z554,Z4756,Z554,Z554⟩,⟨Z1445,(R Z5554 u102 102),Z1445,Z1445⟩,⟨(R u49 Z2505 49),(R (R Z7774 u40 40) u104 104),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3618⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4047 u63 63) u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z923 84),Z5007,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R Z1791 u39 39),(R (R Z5868 u63 63) u127 127),(R Z1791 u39 39),(R Z1791 u39 39)⟩,Z2737⟩,⟨⟨(R u65 Z232 65),Z4326,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1146,Z5181,Z1146,Z1146⟩,⟨(R u109 Z2128 109),(R (R Z7129 u40 40) u104 104),(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R u60 Z3007 60)⟩,⟨⟨(R u65 Z446 65),Z4548,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1354,Z5438,Z1354,Z1354⟩,⟨(R u45 Z2297 45),(R (R Z7456 u16 16) u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3424⟩,⟨⟨Z574,Z4808,Z574,Z574⟩,⟨(R u93 Z1489 93),Z5603,(R u93 Z1489 93),(R u93 Z1489 93)⟩,Z2522,Z3718⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4083,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u84 Z972 84),Z5062,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1832,(R (R Z6789 u16 16) u80 80),Z1832,Z1832⟩,Z2782⟩,⟨⟨Z287,Z4370,Z287,Z287⟩,⟨Z1200,Z5220,Z1200,Z1200⟩,⟨(R u106 Z2188 106),(R (R Z7298 u16 16) u80 80),(R u106 Z2188 106),(R u106 Z2188 106)⟩,(R u60 Z3067 60)⟩,⟨⟨Z496,(R Z4614 u102 102),Z496,Z496⟩,⟨Z1385,(R Z5475 u102 102),Z1385,Z1385⟩,⟨(R u45 Z2332 45),Z7497,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3467⟩,⟨⟨Z607,Z4847,Z607,Z607⟩,⟨(R u93 Z1528 93),Z5659,(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u113 Z2555 113),Z3764⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4134,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R u84 Z1038 84) u88 88),Z5103,(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨(R Z1867 u104 104),(R (R Z6917 u16 16) u80 80),(R Z1867 u104 104),(R Z1867 u104 104)⟩,Z2840⟩,⟨⟨Z331,Z4422,Z331,Z331⟩,⟨(R u29 Z1255 29),Z5254,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2225,(R (R Z7402 u16 16) u80 80),Z2225,Z2225⟩,(R Z3209 u125 125)⟩,⟨⟨Z525,Z4714,Z525,Z525⟩,⟨Z1413,Z5519,Z1413,Z1413⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R Z7710 u40 40) u104 104),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3564⟩,⟨⟨(R (R Z720 u77 77) u80 80),(R (R Z4900 u63 63) u127 127),(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,⟨(R u93 Z1580 93),(R (R Z5716 u63 63) u127 127),(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u113 Z2603 113),Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4002,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4965 u63 63) u127 127),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1725,(R (R (R Z5806 u63 63) u102 102) u127 127),Z1725,Z1725⟩,(R u84 Z2670 84)⟩,⟨⟨Z182,(R Z4218 u102 102),Z182,Z182⟩,⟨(R u24 Z1111 24),Z5143,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R (R u103 Z2024 103) u104 104),(R (R Z7045 u40 40) u104 104),(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,(R u60 Z2959 60)⟩,⟨⟨Z380,(R (R Z4511 u63 63) u127 127),Z380,Z380⟩,⟨Z1335,(R (R Z5312 u63 63) u127 127),Z1335,Z1335⟩,⟨(R Z2264 u42 42),(R (R Z7439 u16 16) u80 80),(R Z2264 u42 42),(R Z2264 u42 42)⟩,Z3339⟩,⟨⟨Z558,(R (R Z4767 u63 63) u127 127),Z558,Z558⟩,⟨(R u84 Z1453 84),Z5572,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u113 Z2509 113),(R (R Z7801 u40 40) u104 104),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4054,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z928,(R (R Z5020 u63 63) u127 127),Z928,Z928⟩,⟨Z1800,(R (R Z6733 u16 16) u80 80),Z1800,Z1800⟩,Z2750⟩,⟨⟨Z261,Z4351,Z261,Z261⟩,⟨(R u24 Z1151 24),(R (R Z5186 u63 63) u127 127),(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨(R u106 Z2172 106),(R (R Z7191 u16 16) u80 80),(R u106 Z2172 106),(R u106 Z2172 106)⟩,(R (R Z3046 u124 124) u127 127)⟩,⟨⟨Z465,(R Z4556 u102 102),Z465,Z465⟩,⟨Z1358,Z5443,Z1358,Z1358⟩,⟨(R u45 Z2303 45),(R (R (R (R Z7461 u16 16) u40 40) u80 80) u104 104),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3434⟩,⟨⟨Z585,Z4814,Z585,Z585⟩,⟨Z1500,(R Z5621 u102 102),Z1500,Z1500⟩,(R u49 Z2526 49),Z3725⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4099,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u84 Z1017 84),Z5071,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z1839 u40 40),(R (R Z6840 u40 40) u104 104),(R Z1839 u40 40),(R Z1839 u40 40)⟩,(R Z2786 u102 102)⟩,⟨⟨(R Z296 u102 102),Z4383,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u24 Z1209 24),Z5230,(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨Z2199,(R (R Z7305 u16 16) u80 80),Z2199,Z2199⟩,(R (R u60 Z3075 60) u64 64)⟩,⟨⟨(R u106 Z500 106),(R (R (R Z4619 u63 63) u102 102) u127 127),(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1391,Z5494,Z1391,Z1391⟩,⟨(R u45 Z2339 45),(R (R Z7597 u40 40) u104 104),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3495⟩,⟨⟨(R Z614 u80 80),Z4855,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1532 93),(R (R Z5671 u63 63) u127 127),(R u93 Z1532 93),(R u93 Z1532 93)⟩,Z2574,Z3794⟩⟩,⟨⟨⟨Z150,Z4146,Z150,Z150⟩,⟨(R u29 Z1044 29),Z5110,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u45 Z1879 45),(R (R Z6936 u16 16) u80 80),(R u45 Z1879 45),(R u45 Z1879 45)⟩,(R u24 Z2853 24)⟩,⟨⟨(R u103 Z335 103),(R Z4436 u102 102),(R u103 Z335 103),(R u103 Z335 103)⟩,⟨(R u93 Z1286 93),Z5264,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2237,(R (R Z7408 u16 16) u80 80),Z2237,Z2237⟩,(R u128 Z3310 128)⟩,⟨⟨Z536,(R (R Z4720 u63 63) u127 127),Z536,Z536⟩,⟨Z1419,Z5527,Z1419,Z1419⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R Z7742 u40 40) u104 104),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3575⟩,⟨⟨(R (R Z745 u13 13) u16 16),Z4907,(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R u93 Z1591 93),(R (R (R Z5724 u63 63) u102 102) u127 127),(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u113 Z2613 113),Z3864⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3875,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z767,(R (R Z4920 u63 63) u127 127),Z767,Z767⟩,⟨(R u128 Z1639 128),Z5743,(R u128 Z1639 128),(R u128 Z1639 128)⟩,Z2628⟩,⟨⟨(R Z166 u20 20),Z4170,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u93 Z1082 93),Z5122,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1946 u40 40),(R (R Z6941 u16 16) u80 80),(R Z1946 u40 40),(R Z1946 u40 40)⟩,(R u128 Z2877 128)⟩,⟨⟨Z343,(R (R Z4466 u63 63) u127 127),Z343,Z343⟩,⟨Z1304,(R Z5280 u102 102),Z1304,Z1304⟩,⟨Z2242,(R (R (R (R Z7415 u16 16) u40 40) u80 80) u104 104),Z2242,Z2242⟩,(R u128 (R (R Z3315 u124 124) u127 127) 128)⟩,⟨⟨Z544,Z4738,Z544,Z544⟩,⟨(R u60 Z1429 60),Z5537,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),Z7757,(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4031,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z905 u20 20),Z4980,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u106 Z1753 106),(R (R (R Z5816 u63 63) u102 102) u127 127),(R u106 Z1753 106),(R u106 Z1753 106)⟩,(R u113 Z2708 113)⟩,⟨⟨(R u84 Z187 84),(R (R Z4250 u63 63) u127 127),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1139,(R Z5159 u102 102),Z1139,Z1139⟩,⟨(R u103 Z2029 103),(R (R (R (R Z7074 u16 16) u40 40) u80 80) u104 104),(R u103 Z2029 103),(R u103 Z2029 103)⟩,(R u106 Z2982 106)⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z4530,(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨Z1344,Z5425,Z1344,Z1344⟩,⟨Z2275,(R (R Z7446 u16 16) u80 80),Z2275,Z2275⟩,Z3373⟩,⟨⟨Z563,Z4780,Z563,Z563⟩,⟨(R u29 Z1473 29),(R (R Z5580 u63 63) u127 127),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u113 Z2514 113),(R (R Z7808 u40 40) u104 104),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3656⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4066,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z959 u20 20),Z5045,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1818,(R (R Z6782 u16 16) u80 80),Z1818,Z1818⟩,Z2764⟩,⟨⟨Z268,Z4362,Z268,Z268⟩,⟨Z1160,Z5209,Z1160,Z1160⟩,⟨(R u106 Z2178 106),(R (R Z7199 u16 16) u80 80),(R u106 Z2178 106),(R u106 Z2178 106)⟩,(R u60 Z3054 60)⟩,⟨⟨(R Z484 u42 42),(R (R Z4588 u63 63) u127 127),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1369,Z5458,Z1369,Z1369⟩,⟨(R u109 Z2315 109),(R (R (R (R Z7466 u16 16) u40 40) u80 80) u104 104),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3454⟩,⟨⟨(R Z590 u16 16),Z4822,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u29 Z1505 29),Z5645,(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u49 Z2532 49),Z3756⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4116,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u84 Z1025 84),Z5091,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1852,(R (R Z6859 u40 40) u104 104),Z1852,Z1852⟩,Z2817⟩,⟨⟨Z308,Z4405,Z308,Z308⟩,⟨(R u24 Z1217 24),Z5242,(R u24 Z1217 24),(R u24 Z1217 24)⟩,⟨Z2214,(R (R Z7354 u40 40) u104 104),Z2214,Z2214⟩,(R (R Z3181 u61 61) u64 64)⟩,⟨⟨(R u106 Z505 106),(R (R Z4691 u63 63) u127 127),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1406,Z5501,Z1406,Z1406⟩,⟨(R u109 (R u106 Z2362 106) 109),(R (R Z7689 u40 40) u104 104),(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩,Z3505⟩,⟨⟨(R (R Z692 u13 13) u16 16),(R Z4874 u102 102),(R (R Z692 u13 13) u16 16),(R (R Z692 u13 13) u16 16)⟩,⟨Z1553,Z5693,Z1553,Z1553⟩,(R u49 Z2586 49),Z3818⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3879,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z774 u77 77) u80 80),(R Z4928 u102 102),(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5752 u63 63) u127 127),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u60 Z2645 60)⟩,⟨⟨(R u84 Z175 84),(R (R Z4186 u63 63) u127 127),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u24 Z1096 24),Z5127,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R Z1950 u40 40),(R (R Z6984 u40 40) u104 104),(R Z1950 u40 40),(R Z1950 u40 40)⟩,(R u113 Z2921 113)⟩,⟨⟨Z347,Z4470,Z347,Z347⟩,⟨Z1316,Z5298,Z1316,Z1316⟩,⟨(R u60 Z2250 60),(R (R Z7419 u16 16) u80 80),(R u60 Z2250 60),(R u60 Z2250 60)⟩,Z3320⟩,⟨⟨Z548,(R (R Z4750 u63 63) u127 127),Z548,Z548⟩,⟨(R u84 Z1441 84),(R Z5542 u102 102),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u128 Z2473 128),(R (R Z7771 u40 40) u104 104),(R u128 Z2473 128),(R u128 Z2473 128)⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4043,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z920 84),Z4991,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1773,(R (R Z5862 u63 63) u127 127),Z1773,Z1773⟩,(R u113 Z2720 113)⟩,⟨⟨(R u65 Z221 65),Z4314,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1143 u88 88),(R (R (R Z5164 u63 63) u102 102) u127 127),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u109 (R u106 Z2116 106) 109),(R (R Z7078 u16 16) u80 80),(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,(R u106 Z2992 106)⟩,⟨⟨(R u65 Z434 65),Z4538,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1349,Z5431,Z1349,Z1349⟩,⟨(R u106 Z2283 106),(R (R (R (R Z7453 u16 16) u40 40) u80 80) u104 104),(R u106 Z2283 106),(R u106 Z2283 106)⟩,Z3413⟩,⟨⟨Z568,Z4801,Z568,Z568⟩,⟨(R u93 Z1484 93),Z5593,(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u113 Z2518 113),Z3675⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4074,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z969 84),(R (R Z5053 u63 63) u127 127),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1826,(R (R Z6786 u16 16) u80 80),Z1826,Z1826⟩,Z2775⟩,⟨⟨Z281,(R (R Z4366 u63 63) u127 127),Z281,Z281⟩,⟨(R Z1197 u88 88),Z5216,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u106 Z2185 106),(R (R Z7267 u40 40) u104 104),(R u106 Z2185 106),(R u106 Z2185 106)⟩,(R u60 Z3061 60)⟩,⟨⟨Z491,(R Z4604 u102 102),Z491,Z491⟩,⟨Z1381,(R (R Z5463 u63 63) u127 127),Z1381,Z1381⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R Z7476 u16 16) u80 80),(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R u109 (R Z2328 u77 77) 109) u125 125)⟩,Z3460⟩,⟨⟨Z600,Z4836,Z600,Z600⟩,⟨(R u29 Z1509 29),(R (R Z5652 u63 63) u127 127),(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u113 Z2552 113),Z3761⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4120 u63 63) u127 127),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u84 Z1035 84),Z5100,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1864,(R (R Z6886 u16 16) u80 80),Z1864,Z1864⟩,(R u103 Z2829 103)⟩,⟨⟨Z328,(R (R Z4418 u63 63) u127 127),Z328,Z328⟩,⟨(R u24 (R Z1224 u20 20) 24),Z5248,(R u24 (R Z1224 u20 20) 24),(R u24 (R Z1224 u20 20) 24)⟩,⟨Z2222,(R (R Z7398 u16 16) u80 80),Z2222,Z2222⟩,(R u128 Z3196 128)⟩,⟨⟨Z519,(R (R Z4706 u63 63) u127 127),Z519,Z519⟩,⟨Z1410,(R (R Z5508 u63 63) u127 127),Z1410,Z1410⟩,⟨(R u45 Z2386 45),(R (R Z7706 u40 40) u104 104),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3545⟩,⟨⟨Z714,Z4894,Z714,Z714⟩,⟨(R u29 Z1564 29),(R (R Z5704 u63 63) u127 127),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u49 Z2590 49),Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3994,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4952,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5785 u63 63) u127 127),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u84 Z2664 84)⟩,⟨⟨(R u84 Z179 84),Z4206,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u24 Z1106 24),(R (R Z5137 u63 63) u127 127),(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨(R u103 Z2021 103),(R (R Z7011 u40 40) u104 104),(R u103 Z2021 103),(R u103 Z2021 103)⟩,(R Z2942 u125 125)⟩,⟨⟨(R u24 Z359 24),Z4498,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1328,(R (R Z5306 u63 63) u127 127),Z1328,Z1328⟩,⟨Z2260,(R (R (R (R Z7436 u16 16) u40 40) u80 80) u104 104),Z2260,Z2260⟩,Z3333⟩,⟨⟨Z555,(R Z4759 u102 102),Z555,Z555⟩,⟨(R u84 Z1447 84),(R Z5555 u102 102),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u113 Z2506 113),(R (R Z7797 u40 40) u104 104),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4048 u63 63) u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z924 84),(R (R Z5011 u63 63) u127 127),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u103 Z1796 103),(R (R Z5871 u63 63) u127 127),(R u103 Z1796 103),(R u103 Z1796 103)⟩,Z2746⟩,⟨⟨(R u65 Z233 65),Z4332,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1147 u88 88),(R (R Z5182 u63 63) u127 127),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u106 Z2164 106),(R (R Z7145 u40 40) u104 104),(R u106 Z2164 106),(R u106 Z2164 106)⟩,(R u60 Z3009 60)⟩,⟨⟨(R u65 Z447 65),(R (R Z4550 u63 63) u127 127),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1355,Z5439,Z1355,Z1355⟩,⟨(R u45 Z2298 45),(R (R Z7457 u16 16) u80 80),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3427⟩,⟨⟨Z575,Z4809,Z575,Z575⟩,⟨(R u93 Z1490 93),(R (R Z5607 u63 63) u127 127),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u49 Z2523 49),Z3719⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4086 u102 102),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z979,Z5067,Z979,Z979⟩,⟨Z1833,Z6809,Z1833,Z1833⟩,(R Z2783 u102 102)⟩,⟨⟨Z290,Z4374,Z290,Z290⟩,⟨(R u24 Z1203 24),(R (R Z5221 u63 63) u127 127),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2189,(R (R (R (R Z7299 u16 16) u40 40) u80 80) u104 104),Z2189,Z2189⟩,(R u60 Z3068 60)⟩,⟨⟨Z497,(R Z4615 u102 102),Z497,Z497⟩,⟨Z1388,(R Z5476 u102 102),Z1388,Z1388⟩,⟨(R u45 Z2333 45),Z7581,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3488⟩,⟨⟨Z611,(R (R Z4848 u63 63) u127 127),Z611,Z611⟩,⟨(R u93 Z1529 93),Z5661,(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R u113 Z2556 113),Z3765⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4136,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R u84 Z1040 84) u88 88),Z5104,(R (R u84 Z1040 84) u88 88),(R (R u84 Z1040 84) u88 88)⟩,⟨(R Z1869 u104 104),(R (R Z6932 u16 16) u80 80),(R Z1869 u104 104),(R Z1869 u104 104)⟩,Z2841⟩,⟨⟨Z332,Z4426,Z332,Z332⟩,⟨(R u29 Z1267 29),(R (R Z5257 u63 63) u127 127),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2229,(R (R (R (R Z7403 u16 16) u40 40) u80 80) u104 104),Z2229,Z2229⟩,(R u128 Z3304 128)⟩,⟨⟨Z530,Z4716,Z530,Z530⟩,⟨Z1414,(R (R Z5520 u63 63) u127 127),Z1414,Z1414⟩,⟨(R u109 Z2412 109),Z7714,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3566⟩,⟨⟨(R (R Z721 u77 77) u80 80),(R (R Z4903 u63 63) u127 127),(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,⟨(R u93 Z1581 93),(R Z5719 u102 102),(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u113 Z2604 113),Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4006,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4974,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1735,(R Z5807 u102 102),Z1735,Z1735⟩,(R u84 Z2673 84)⟩,⟨⟨(R u84 Z183 84),(R Z4220 u102 102),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1114,Z5144,Z1114,Z1114⟩,⟨(R (R u103 Z2025 103) u104 104),(R (R Z7053 u16 16) u80 80),(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,(R u60 Z2961 60)⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R (R Z4512 u63 63) u127 127),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1336,Z5418,Z1336,Z1336⟩,⟨(R u106 Z2269 106),(R (R Z7440 u16 16) u80 80),(R u106 Z2269 106),(R u106 Z2269 106)⟩,Z3351⟩,⟨⟨Z559,Z4769,Z559,Z559⟩,⟨(R u84 Z1456 84),Z5573,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u113 Z2510 113),(R (R Z7803 u40 40) u104 104),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4055,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z934,(R Z5023 u102 102),Z934,Z934⟩,⟨(R u103 Z1808 103),(R (R Z6756 u40 40) u104 104),(R u103 Z1808 103),(R u103 Z1808 103)⟩,Z2754⟩,⟨⟨Z262,Z4352,Z262,Z262⟩,⟨(R u24 Z1152 24),Z5188,(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨(R u106 Z2174 106),(R (R (R (R Z7194 u16 16) u40 40) u80 80) u104 104),(R u106 Z2174 106),(R u106 Z2174 106)⟩,(R (R Z3047 u124 124) u127 127)⟩,⟨⟨Z471,Z4576,Z471,Z471⟩,⟨Z1359,(R Z5445 u102 102),Z1359,Z1359⟩,⟨(R u45 Z2306 45),(R (R (R (R Z7462 u16 16) u40 40) u80 80) u104 104),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3437⟩,⟨⟨(R Z586 u16 16),Z4815,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u29 Z1501 29),(R Z5623 u102 102),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u49 Z2528 49),Z3726⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4100,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u84 Z1018 84),(R (R Z5072 u63 63) u127 127),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R Z1840 u40 40),(R (R Z6848 u40 40) u104 104),(R Z1840 u40 40),(R Z1840 u40 40)⟩,Z2787⟩,⟨⟨(R Z297 u102 102),(R Z4385 u102 102),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u24 Z1210 24),Z5231,(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨Z2209,Z7309,Z2209,Z2209⟩,(R (R u60 Z3077 60) u64 64)⟩,⟨⟨(R u106 Z501 106),(R (R (R Z4620 u63 63) u102 102) u127 127),(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1393,Z5495,Z1393,Z1393⟩,⟨(R u109 (R u106 Z2356 106) 109),(R (R Z7605 u40 40) u104 104),(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,Z3498⟩,⟨⟨Z615,(R (R Z4858 u63 63) u127 127),Z615,Z615⟩,⟨(R u93 Z1533 93),(R Z5674 u102 102),(R u93 Z1533 93),(R u93 Z1533 93)⟩,Z2575,Z3801⟩⟩,⟨⟨⟨Z159,Z4150,Z159,Z159⟩,⟨(R u29 Z1057 29),Z5111,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z6937 u16 16) u80 80),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,(R (R Z2861 u40 40) u64 64)⟩,⟨⟨(R u103 Z336 103),Z4446,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R u93 Z1287 93),(R (R Z5267 u63 63) u127 127),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2238,(R (R Z7409 u16 16) u80 80),Z2238,Z2238⟩,(R u128 (R (R Z3311 u124 124) u127 127) 128)⟩,⟨⟨Z539,(R (R Z4730 u63 63) u127 127),Z539,Z539⟩,⟨(R u60 Z1420 60),(R (R Z5531 u63 63) u127 127),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2435,(R (R Z7743 u40 40) u104 104),Z2435,Z2435⟩,Z3578⟩,⟨⟨(R (R Z746 u13 13) u16 16),(R Z4912 u102 102),(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R u93 Z1593 93),Z5738,(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u113 Z2614 113),Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3876,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z771 u77 77) u80 80),Z4922,(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,⟨(R u128 Z1645 128),(R (R Z5746 u63 63) u127 127),(R u128 Z1645 128),(R u128 Z1645 128)⟩,(R u60 Z2633 60)⟩,⟨⟨Z172,Z4174,Z172,Z172⟩,⟨(R u93 Z1083 93),Z5123,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1947 u40 40),(R (R Z6943 u16 16) u80 80),(R Z1947 u40 40),(R Z1947 u40 40)⟩,(R (R Z2889 u88 88) u104 104)⟩,⟨⟨(R u103 Z344 103),(R (R Z4467 u63 63) u127 127),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1307,(R Z5281 u102 102),Z1307,Z1307⟩,⟨Z2247,(R (R Z7416 u16 16) u80 80),Z2247,Z2247⟩,Z3317⟩,⟨⟨Z545,Z4741,Z545,Z545⟩,⟨(R u60 Z1432 60),Z5538,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),Z7764,(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4034,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z906 u20 20),(R Z4982 u102 102),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1754,Z5855,Z1754,Z1754⟩,(R u113 Z2713 113)⟩,⟨⟨Z189,(R (R Z4251 u63 63) u127 127),Z189,Z189⟩,⟨Z1140,(R Z5160 u102 102),Z1140,Z1140⟩,⟨Z2083,(R (R Z7075 u16 16) u80 80),Z2083,Z2083⟩,(R u106 Z2989 106)⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),Z4534,(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1345,Z5426,Z1345,Z1345⟩,⟨Z2277,(R (R Z7447 u16 16) u80 80),Z2277,Z2277⟩,Z3385⟩,⟨⟨Z564,(R (R Z4783 u63 63) u127 127),Z564,Z564⟩,⟨(R u29 Z1474 29),(R (R Z5583 u63 63) u127 127),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u113 Z2515 113),(R (R Z7809 u40 40) u104 104),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3660⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4070,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z960 u20 20),(R (R Z5046 u63 63) u127 127),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1820,(R (R Z6783 u16 16) u80 80),Z1820,Z1820⟩,Z2769⟩,⟨⟨Z270,Z4363,Z270,Z270⟩,⟨Z1193,Z5210,Z1193,Z1193⟩,⟨(R u106 Z2182 106),(R (R Z7219 u40 40) u104 104),(R u106 Z2182 106),(R u106 Z2182 106)⟩,(R u60 Z3055 60)⟩,⟨⟨Z486,(R Z4600 u102 102),Z486,Z486⟩,⟨Z1370,Z5459,Z1370,Z1370⟩,⟨(R u109 Z2318 109),(R (R Z7468 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3455⟩,⟨⟨(R Z591 u16 16),Z4824,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u29 Z1506 29),(R (R Z5646 u63 63) u127 127),(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u113 Z2549 113),Z3758⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4117 u63 63) u127 127),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u84 Z1029 84),(R Z5093 u102 102),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1853,(R (R Z6860 u40 40) u104 104),Z1853,Z1853⟩,(R u103 Z2819 103)⟩,⟨⟨Z314,Z4406,Z314,Z314⟩,⟨(R u24 Z1221 24),Z5243,(R u24 Z1221 24),(R u24 Z1221 24)⟩,⟨Z2217,(R (R Z7372 u40 40) u104 104),Z2217,Z2217⟩,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨Z506,(R (R Z4692 u63 63) u127 127),Z506,Z506⟩,⟨Z1407,(R (R Z5502 u63 63) u127 127),Z1407,Z1407⟩,⟨(R u109 Z2365 109),(R (R Z7697 u40 40) u104 104),(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3506⟩,⟨⟨(R (R Z693 u13 13) u16 16),(R (R (R Z4875 u63 63) u102 102) u127 127),(R (R Z693 u13 13) u16 16),(R (R Z693 u13 13) u16 16)⟩,⟨(R u29 Z1554 29),Z5694,(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u49 Z2587 49),Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3881,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z776 u77 77),Z4932,(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5760 u63 63) u102 102) u127 127),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R Z2651 u20 20)⟩,⟨⟨Z176,(R (R Z4187 u63 63) u127 127),Z176,Z176⟩,⟨(R u24 Z1098 24),(R Z5129 u102 102),(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨(R u103 Z2015 103),(R (R Z7001 u40 40) u104 104),(R u103 Z2015 103),(R u103 Z2015 103)⟩,(R u113 Z2928 113)⟩,⟨⟨Z353,(R Z4477 u102 102),Z353,Z353⟩,⟨Z1321,Z5299,Z1321,Z1321⟩,⟨Z2251,(R (R Z7420 u16 16) u80 80),Z2251,Z2251⟩,Z3323⟩,⟨⟨Z550,Z4751,Z550,Z550⟩,⟨Z1442,(R (R Z5550 u63 63) u127 127),Z1442,Z1442⟩,⟨(R (R Z2483 u80 80) u104 104),(R (R Z7772 u40 40) u104 104),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4045 u63 63) u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z921 84),Z4997,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R Z1788 u39 39),Z5864,(R Z1788 u39 39),(R Z1788 u39 39)⟩,(R Z2731 u125 125)⟩,⟨⟨(R u65 Z226 65),Z4317,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1144 u88 88),Z5178,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u109 Z2121 109),(R (R Z7079 u16 16) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R Z2994 u124 124)⟩,⟨⟨(R u65 Z440 65),Z4545,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1352,Z5432,Z1352,Z1352⟩,⟨Z2286,(R (R Z7454 u16 16) u80 80),Z2286,Z2286⟩,Z3417⟩,⟨⟨Z569,Z4802,Z569,Z569⟩,⟨(R u93 Z1485 93),(R (R Z5597 u63 63) u127 127),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u113 Z2519 113),Z3677⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4078,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z970 84),(R (R Z5056 u63 63) u127 127),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1827,(R (R Z6787 u16 16) u80 80),Z1827,Z1827⟩,Z2778⟩,⟨⟨Z284,(R (R Z4367 u63 63) u127 127),Z284,Z284⟩,⟨(R Z1198 u88 88),Z5217,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u106 Z2186 106),(R (R Z7294 u16 16) u80 80),(R u106 Z2186 106),(R u106 Z2186 106)⟩,(R u60 Z3062 60)⟩,⟨⟨(R u106 Z492 106),(R Z4606 u102 102),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1383,(R Z5464 u102 102),Z1383,Z1383⟩,⟨Z2329,(R (R Z7480 u16 16) u80 80),Z2329,Z2329⟩,Z3462⟩,⟨⟨Z605,(R (R Z4837 u63 63) u127 127),Z605,Z605⟩,⟨(R u29 Z1510 29),(R Z5654 u102 102),(R u29 Z1510 29),(R u29 Z1510 29)⟩,(R u113 Z2553 113),Z3762⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4123,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R u84 Z1036 84) u88 88),(R (R Z5101 u63 63) u127 127),(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,⟨(R Z1865 u104 104),(R (R Z6902 u16 16) u80 80),(R Z1865 u104 104),(R Z1865 u104 104)⟩,(R u103 Z2832 103)⟩,⟨⟨Z329,(R (R Z4419 u63 63) u127 127),Z329,Z329⟩,⟨(R u24 (R Z1227 u20 20) 24),(R Z5249 u102 102),(R u24 (R Z1227 u20 20) 24),(R u24 (R Z1227 u20 20) 24)⟩,⟨Z2223,(R (R Z7400 u16 16) u80 80),Z2223,Z2223⟩,(R u128 Z3198 128)⟩,⟨⟨Z522,(R (R Z4707 u63 63) u127 127),Z522,Z522⟩,⟨Z1411,Z5515,Z1411,Z1411⟩,⟨(R u45 Z2395 45),(R (R Z7707 u40 40) u104 104),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3546⟩,⟨⟨(R (R Z718 u77 77) u80 80),(R (R Z4897 u63 63) u127 127),(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,⟨(R u29 Z1565 29),(R (R Z5707 u63 63) u127 127),(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u49 Z2591 49),Z3842⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3998,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4960,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5788 u63 63) u127 127),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z2666⟩,⟨⟨Z180,Z4210,Z180,Z180⟩,⟨(R u24 Z1107 24),(R Z5139 u102 102),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u103 Z2022 103),(R (R Z7012 u40 40) u104 104),(R u103 Z2022 103),(R u103 Z2022 103)⟩,Z2946⟩,⟨⟨(R u24 Z365 24),Z4506,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1329,Z5308,Z1329,Z1329⟩,⟨(R u60 Z2261 60),(R (R Z7437 u16 16) u80 80),(R u60 Z2261 60),(R u60 Z2261 60)⟩,Z3335⟩,⟨⟨Z556,Z4763,Z556,Z556⟩,⟨(R u84 Z1450 84),(R Z5557 u102 102),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u113 Z2507 113),(R (R Z7798 u40 40) u104 104),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4050,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z926,(R Z5012 u102 102),Z926,Z926⟩,⟨(R u103 Z1797 103),(R (R Z6716 u16 16) u80 80),(R u103 Z1797 103),(R u103 Z1797 103)⟩,Z2748⟩,⟨⟨(R Z244 u77 77),(R Z4336 u102 102),(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1148,Z5183,Z1148,Z1148⟩,⟨(R u106 Z2165 106),(R (R Z7148 u40 40) u104 104),(R u106 Z2165 106),(R u106 Z2165 106)⟩,Z3041⟩,⟨⟨(R Z455 u77 77),(R (R Z4551 u63 63) u127 127),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1356,Z5441,Z1356,Z1356⟩,⟨(R u45 Z2299 45),(R (R Z7458 u16 16) u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3432⟩,⟨⟨Z579,Z4811,Z579,Z579⟩,⟨(R u93 Z1493 93),(R (R Z5616 u63 63) u127 127),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u49 Z2524 49),Z3722⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4087 u102 102),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z980,Z5068,Z980,Z980⟩,⟨Z1834,(R (R Z6810 u40 40) u104 104),Z1834,Z1834⟩,(R Z2784 u102 102)⟩,⟨⟨Z294,Z4377,Z294,Z294⟩,⟨(R u24 Z1204 24),Z5222,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z2197,(R (R Z7300 u16 16) u80 80),Z2197,Z2197⟩,(R u60 Z3072 60)⟩,⟨⟨(R u106 Z498 106),(R Z4616 u102 102),(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1389,(R Z5479 u102 102),Z1389,Z1389⟩,⟨(R u45 Z2337 45),(R (R Z7589 u40 40) u104 104),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3489⟩,⟨⟨(R Z612 u80 80),(R Z4850 u102 102),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1530 93),(R (R Z5662 u63 63) u127 127),(R u93 Z1530 93),(R u93 Z1530 93)⟩,(R u113 Z2557 113),Z3774⟩⟩,⟨⟨⟨Z141,Z4138,Z141,Z141⟩,⟨(R (R u84 Z1041 84) u88 88),(R Z5106 u102 102),(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,⟨(R Z1870 u104 104),(R (R Z6933 u16 16) u80 80),(R Z1870 u104 104),(R Z1870 u104 104)⟩,(R u24 Z2844 24)⟩,⟨⟨(R u103 Z333 103),Z4428,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1278,(R Z5259 u102 102),Z1278,Z1278⟩,⟨Z2235,(R (R Z7406 u16 16) u80 80),Z2235,Z2235⟩,(R u128 Z3305 128)⟩,⟨⟨Z531,(R (R Z4718 u63 63) u127 127),Z531,Z531⟩,⟨Z1416,Z5521,Z1416,Z1416⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z7733 u40 40) u104 104),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3572⟩,⟨⟨(R Z722 u77 77),Z4904,(R Z722 u77 77),(R Z722 u77 77)⟩,⟨(R u93 Z1582 93),(R Z5720 u102 102),(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u113 Z2605 113),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4014 u102 102),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4977,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1736 u42 42),(R Z5809 u102 102),(R Z1736 u42 42),(R Z1736 u42 42)⟩,(R Z2675 u124 124)⟩,⟨⟨(R u84 Z184 84),Z4235,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1120,Z5146,Z1120,Z1120⟩,⟨(R (R u103 Z2026 103) u104 104),(R (R Z7069 u16 16) u80 80),(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,(R Z2971 u42 42)⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4514,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1337,Z5419,Z1337,Z1337⟩,⟨(R u106 Z2270 106),(R (R Z7441 u16 16) u80 80),(R u106 Z2270 106),(R u106 Z2270 106)⟩,Z3352⟩,⟨⟨Z560,Z4770,Z560,Z560⟩,⟨(R Z1462 u124 124),(R (R Z5576 u63 63) u127 127),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u113 Z2511 113),(R (R Z7804 u40 40) u104 104),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4062,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z936,(R Z5027 u102 102),Z936,Z936⟩,⟨(R u103 Z1809 103),Z6766,(R u103 Z1809 103),(R u103 Z1809 103)⟩,Z2756⟩,⟨⟨Z263,Z4354,Z263,Z263⟩,⟨(R u24 Z1154 24),(R (R Z5189 u63 63) u127 127),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u106 Z2175 106),(R (R Z7195 u16 16) u80 80),(R u106 Z2175 106),(R u106 Z2175 106)⟩,(R (R Z3048 u124 124) u127 127)⟩,⟨⟨Z473,Z4584,Z473,Z473⟩,⟨Z1360,Z5452,Z1360,Z1360⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R (R (R Z7463 u16 16) u40 40) u80 80) u104 104),(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,Z3439⟩,⟨⟨(R Z587 u16 16),(R Z4817 u102 102),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u29 Z1502 29),(R (R (R Z5624 u63 63) u102 102) u127 127),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u49 Z2529 49),Z3733⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4106,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u84 Z1019 84),Z5088,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1846,(R (R Z6856 u40 40) u104 104),Z1846,Z1846⟩,Z2791⟩,⟨⟨(R Z298 u102 102),(R Z4386 u102 102),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u24 Z1211 24),Z5233,(R u24 Z1211 24),(R u24 Z1211 24)⟩,⟨Z2211,Z7321,Z2211,Z2211⟩,(R (R u60 Z3078 60) u64 64)⟩,⟨⟨Z502,Z4674,Z502,Z502⟩,⟨Z1394,Z5497,Z1394,Z1394⟩,⟨(R u109 Z2358 109),(R (R Z7607 u40 40) u104 104),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3500⟩,⟨⟨(R Z616 u80 80),(R (R Z4867 u63 63) u127 127),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1534 93),(R Z5675 u102 102),(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u49 Z2576 49),Z3803⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4152,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u93 Z1070 93),Z5113,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R (R (R Z6938 u16 16) u40 40) u80 80) u104 104),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,Z2867⟩,⟨⟨Z340,Z4450,Z340,Z340⟩,⟨(R u93 Z1292 93),Z5271,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2239,(R (R Z7412 u16 16) u80 80),Z2239,Z2239⟩,(R u128 (R (R Z3312 u124 124) u127 127) 128)⟩,⟨⟨Z541,(R (R Z4731 u63 63) u127 127),Z541,Z541⟩,⟨(R u60 Z1423 60),Z5532,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R (R Z2456 u40 40) u64 64),(R (R Z7744 u40 40) u104 104),(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,Z3579⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z4915,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R Z1604 u127 127),Z5739,(R Z1604 u127 127),(R Z1604 u127 127)⟩,(R u113 Z2615 113),Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3877,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z772 u77 77) u80 80),Z4924,(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨(R (R Z1653 u80 80) u88 88),Z5748,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,(R u60 Z2639 60)⟩,⟨⟨(R u84 Z173 84),Z4176,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z1091,Z5125,Z1091,Z1091⟩,⟨(R Z1948 u40 40),Z6956,(R Z1948 u40 40),(R Z1948 u40 40)⟩,(R u49 Z2895 49)⟩,⟨⟨(R u103 Z345 103),(R (R Z4468 u63 63) u127 127),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1310,(R Z5283 u102 102),Z1310,Z1310⟩,⟨(R u60 Z2248 60),(R (R Z7417 u16 16) u80 80),(R u60 Z2248 60),(R u60 Z2248 60)⟩,Z3318⟩,⟨⟨Z546,Z4745,Z546,Z546⟩,⟨(R Z1434 u20 20),Z5540,(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨(R (R (R Z2461 u16 16) u40 40) u64 64),(R (R Z7769 u40 40) u104 104),(R (R (R Z2461 u16 16) u40 40) u64 64),(R (R (R Z2461 u16 16) u40 40) u64 64)⟩,Z3596⟩⟩,⟨⟨⟨Z35,Z4036,Z35,Z35⟩,⟨(R Z907 u20 20),Z4986,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R Z1761 u102 102),(R (R Z5856 u63 63) u127 127),(R Z1761 u102 102),(R Z1761 u102 102)⟩,(R u113 Z2714 113)⟩,⟨⟨Z194,(R (R Z4252 u63 63) u127 127),Z194,Z194⟩,⟨Z1141,(R Z5161 u102 102),Z1141,Z1141⟩,⟨(R u109 (R u106 Z2110 106) 109),(R (R Z7076 u16 16) u80 80),(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,Z2990⟩,⟨⟨(R u1 Z408 1),Z4535,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1347,Z5427,Z1347,Z1347⟩,⟨(R u106 Z2279 106),(R (R Z7448 u16 16) u80 80),(R u106 Z2279 106),(R u106 Z2279 106)⟩,Z3395⟩,⟨⟨Z565,Z4799,Z565,Z565⟩,⟨(R u29 Z1477 29),(R (R Z5586 u63 63) u127 127),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2516 113),(R (R Z7813 u40 40) u104 104),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4071,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z967 84),Z5049,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1821,(R (R Z6784 u16 16) u80 80),Z1821,Z1821⟩,Z2771⟩,⟨⟨Z275,Z4364,Z275,Z275⟩,⟨(R Z1195 u88 88),Z5211,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u106 Z2183 106),(R (R Z7249 u40 40) u104 104),(R u106 Z2183 106),(R u106 Z2183 106)⟩,(R u60 Z3056 60)⟩,⟨⟨Z488,(R Z4602 u102 102),Z488,Z488⟩,⟨Z1375,Z5460,Z1375,Z1375⟩,⟨(R u109 Z2319 109),(R (R Z7471 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3456⟩,⟨⟨Z593,(R (R Z4825 u63 63) u127 127),Z593,Z593⟩,⟨(R u29 Z1507 29),Z5648,(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u113 Z2550 113),Z3759⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4118 u63 63) u127 127),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u84 Z1030 84),Z5096,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1854,(R (R Z6861 u40 40) u104 104),Z1854,Z1854⟩,Z2820⟩,⟨⟨Z317,Z4414,Z317,Z317⟩,⟨(R u24 (R Z1222 u20 20) 24),Z5245,(R u24 (R Z1222 u20 20) 24),(R u24 (R Z1222 u20 20) 24)⟩,⟨Z2219,(R (R Z7374 u40 40) u104 104),Z2219,Z2219⟩,(R Z3183 u61 61)⟩,⟨⟨Z512,Z4702,Z512,Z512⟩,⟨Z1408,Z5504,Z1408,Z1408⟩,⟨Z2382,Z7698,Z2382,Z2382⟩,Z3528⟩,⟨⟨(R (R Z694 u13 13) u16 16),Z4890,(R (R Z694 u13 13) u16 16),(R (R Z694 u13 13) u16 16)⟩,⟨(R u29 Z1555 29),(R (R Z5697 u63 63) u127 127),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u49 Z2588 49),Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3982,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4935,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5778 u63 63) u127 127),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z2660⟩,⟨⟨(R u84 Z177 84),(R (R Z4188 u63 63) u127 127),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u24 Z1099 24),Z5133,(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨(R u103 Z2016 103),(R (R Z7009 u40 40) u104 104),(R u103 Z2016 103),(R u103 Z2016 103)⟩,(R u113 Z2934 113)⟩,⟨⟨Z354,(R Z4478 u102 102),Z354,Z354⟩,⟨Z1322,(R (R Z5302 u63 63) u127 127),Z1322,Z1322⟩,⟨(R u60 Z2252 60),(R (R Z7434 u16 16) u80 80),(R u60 Z2252 60),(R u60 Z2252 60)⟩,Z3327⟩,⟨⟨Z551,Z4755,Z551,Z551⟩,⟨(R u84 Z1444 84),(R Z5553 u102 102),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u49 Z2490 49),(R (R Z7773 u40 40) u104 104),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4046 u63 63) u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z922 84),(R (R Z5001 u63 63) u127 127),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1789,(R (R Z5865 u63 63) u127 127),Z1789,Z1789⟩,Z2734⟩,⟨⟨(R u65 Z227 65),Z4318,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1145 u88 88),Z5179,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u109 Z2122 109),(R (R Z7080 u16 16) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z2999⟩,⟨⟨(R u65 Z441 65),Z4546,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1353,(R Z5434 u102 102),Z1353,Z1353⟩,⟨(R Z2293 u124 124),(R (R Z7455 u16 16) u80 80),(R Z2293 u124 124),(R Z2293 u124 124)⟩,Z3422⟩,⟨⟨Z573,(R Z4804 u102 102),Z573,Z573⟩,⟨(R u93 Z1486 93),(R Z5599 u102 102),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u113 Z2521 113),Z3716⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4080,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u84 Z971 84),Z5060,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1828,(R (R Z6788 u16 16) u80 80),Z1828,Z1828⟩,(R Z2781 u102 102)⟩,⟨⟨Z285,(R (R Z4368 u63 63) u127 127),Z285,Z285⟩,⟨(R Z1199 u88 88),Z5218,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u106 Z2187 106),(R (R Z7296 u16 16) u80 80),(R u106 Z2187 106),(R u106 Z2187 106)⟩,(R u60 Z3066 60)⟩,⟨⟨(R u106 Z495 106),(R Z4608 u102 102),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1384,(R (R Z5472 u63 63) u127 127),Z1384,Z1384⟩,⟨(R u45 Z2331 45),(R (R Z7481 u16 16) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3463⟩,⟨⟨Z606,Z4845,Z606,Z606⟩,⟨(R u93 Z1527 93),Z5658,(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u113 Z2554 113),Z3763⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4130,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R u84 Z1037 84) u88 88),Z5102,(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨(R Z1866 u104 104),Z6907,(R Z1866 u104 104),(R Z1866 u104 104)⟩,(R Z2835 u127 127)⟩,⟨⟨(R u103 Z330 103),(R (R Z4420 u63 63) u127 127),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1254,Z5253,Z1254,Z1254⟩,⟨Z2224,(R (R Z7401 u16 16) u80 80),Z2224,Z2224⟩,(R u128 Z3199 128)⟩,⟨⟨Z524,(R (R Z4708 u63 63) u127 127),Z524,Z524⟩,⟨Z1412,Z5516,Z1412,Z1412⟩,⟨(R u109 Z2409 109),(R (R Z7709 u40 40) u104 104),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3555⟩,⟨⟨(R (R Z719 u77 77) u80 80),Z4899,(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,⟨(R u29 Z1567 29),Z5712,(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u113 Z2602 113),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4001,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4964,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5805 u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u84 Z2667 84)⟩,⟨⟨(R u84 Z181 84),Z4215,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u24 Z1108 24),Z5142,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u103 Z2023 103),(R (R Z7014 u40 40) u104 104),(R u103 Z2023 103),(R u103 Z2023 103)⟩,(R u60 Z2950 60)⟩,⟨⟨(R (R Z375 u16 16) u40 40),(R (R Z4510 u63 63) u127 127),(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨Z1330,(R (R Z5309 u63 63) u127 127),Z1330,Z1330⟩,⟨(R u60 Z2262 60),(R (R Z7438 u16 16) u80 80),(R u60 Z2262 60),(R u60 Z2262 60)⟩,Z3337⟩,⟨⟨Z557,Z4766,Z557,Z557⟩,⟨Z1451,(R (R (R Z5558 u63 63) u102 102) u127 127),Z1451,Z1451⟩,⟨(R u113 Z2508 113),(R (R Z7799 u40 40) u104 104),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4052,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z927,Z5015,Z927,Z927⟩,⟨(R u103 Z1798 103),(R (R Z6723 u40 40) u104 104),(R u103 Z1798 103),(R u103 Z1798 103)⟩,Z2749⟩,⟨⟨Z247,Z4350,Z247,Z247⟩,⟨(R u24 Z1149 24),Z5185,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨(R u106 Z2166 106),(R (R Z7188 u16 16) u80 80),(R u106 Z2166 106),(R u106 Z2166 106)⟩,Z3045⟩,⟨⟨Z459,(R (R Z4552 u63 63) u127 127),Z459,Z459⟩,⟨Z1357,(R (R Z5442 u63 63) u127 127),Z1357,Z1357⟩,⟨(R u45 Z2302 45),(R (R Z7459 u16 16) u80 80),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3433⟩,⟨⟨Z581,(R (R Z4812 u63 63) u127 127),Z581,Z581⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u125 125),(R Z5620 u102 102),(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R u93 (R Z1499 u77 77) 93) u125 125)⟩,(R u49 Z2525 49),Z3724⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4088 u102 102),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z988,Z5069,Z988,Z988⟩,⟨Z1838,(R (R Z6831 u40 40) u104 104),Z1838,Z1838⟩,(R Z2785 u102 102)⟩,⟨⟨(R Z295 u102 102),Z4378,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u24 Z1205 24),Z5229,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2198,(R (R Z7303 u16 16) u80 80),Z2198,Z2198⟩,(R (R u60 Z3073 60) u64 64)⟩,⟨⟨Z499,(R (R (R Z4618 u63 63) u102 102) u127 127),Z499,Z499⟩,⟨Z1390,(R (R (R Z5480 u63 63) u102 102) u127 127),Z1390,Z1390⟩,⟨(R u45 Z2338 45),Z7595,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3493⟩,⟨⟨(R Z613 u80 80),Z4854,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1531 93),Z5666,(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u113 Z2558 113),Z3793⟩⟩,⟨⟨⟨Z146,Z4143,Z146,Z146⟩,⟨Z1042,Z5109,Z1042,Z1042⟩,⟨Z1871,(R (R Z6935 u16 16) u80 80),Z1871,Z1871⟩,(R u24 Z2847 24)⟩,⟨⟨Z334,(R Z4434 u102 102),Z334,Z334⟩,⟨(R u93 Z1281 93),Z5263,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2236,(R (R Z7407 u16 16) u80 80),Z2236,Z2236⟩,(R u128 Z3306 128)⟩,⟨⟨Z534,(R (R Z4719 u63 63) u127 127),Z534,Z534⟩,⟨(R u60 Z1417 60),(R Z5523 u102 102),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 Z2421 109),(R (R Z7741 u40 40) u104 104),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3574⟩,⟨⟨Z724,Z4906,Z724,Z724⟩,⟨(R u93 Z1590 93),(R Z5723 u102 102),(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u113 Z2612 113),Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4016 u102 102),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z883,(R (R Z4978 u63 63) u127 127),Z883,Z883⟩,⟨(R Z1737 u42 42),(R (R (R Z5810 u63 63) u102 102) u127 127),(R Z1737 u42 42),(R Z1737 u42 42)⟩,(R u49 Z2682 49)⟩,⟨⟨Z185,Z4238,Z185,Z185⟩,⟨Z1128,(R (R Z5147 u63 63) u127 127),Z1128,Z1128⟩,⟨(R (R u103 Z2027 103) u104 104),(R (R Z7071 u16 16) u80 80),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,(R u106 Z2978 106)⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z4520 u102 102),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1342,Z5420,Z1342,Z1342⟩,⟨(R u106 Z2272 106),(R (R Z7444 u16 16) u80 80),(R u106 Z2272 106),(R u106 Z2272 106)⟩,Z3357⟩,⟨⟨Z561,Z4771,Z561,Z561⟩,⟨(R u29 Z1468 29),Z5577,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u113 Z2512 113),(R (R Z7805 u40 40) u104 104),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4063,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z957 u20 20),(R (R (R Z5028 u63 63) u102 102) u127 127),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u103 Z1810 103),Z6770,(R u103 Z1810 103),(R u103 Z1810 103)⟩,Z2757⟩,⟨⟨Z264,Z4356,Z264,Z264⟩,⟨(R u24 Z1155 24),(R (R Z5192 u63 63) u127 127),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u106 Z2176 106),(R (R Z7196 u16 16) u80 80),(R u106 Z2176 106),(R u106 Z2176 106)⟩,(R Z3049 u124 124)⟩,⟨⟨Z476,(R (R Z4586 u63 63) u127 127),Z476,Z476⟩,⟨Z1363,(R (R Z5453 u63 63) u127 127),Z1363,Z1363⟩,⟨(R u109 Z2313 109),(R (R (R (R Z7464 u16 16) u40 40) u80 80) u104 104),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3451⟩,⟨⟨(R Z588 u16 16),Z4820,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u29 Z1503 29),Z5638,(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u49 Z2530 49),Z3735⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4108,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u84 Z1023 84),Z5089,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1847,(R (R Z6857 u40 40) u104 104),Z1847,Z1847⟩,(R Z2809 u63 63)⟩,⟨⟨(R Z299 u102 102),Z4398,(R Z299 u102 102),(R Z299 u102 102)⟩,⟨(R u24 Z1215 24),(R (R Z5234 u63 63) u127 127),(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨Z2212,Z7323,Z2212,Z2212⟩,Z3158⟩,⟨⟨(R u106 Z503 106),Z4686,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1400,(R (R Z5498 u63 63) u127 127),Z1400,Z1400⟩,⟨(R u109 Z2359 109),(R (R Z7608 u40 40) u104 104),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3501⟩,⟨⟨(R Z617 u80 80),(R Z4871 u102 102),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1535 93),(R Z5678 u102 102),(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R u49 Z2578 49),Z3811⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4154 u102 102),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u93 Z1076 93),(R (R Z5114 u63 63) u127 127),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1943,(R (R Z6939 u16 16) u80 80),Z1943,Z1943⟩,(R u128 Z2868 128)⟩,⟨⟨(R u103 Z341 103),Z4454,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u93 Z1293 93),(R (R Z5276 u63 63) u127 127),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2240,(R (R Z7413 u16 16) u80 80),Z2240,Z2240⟩,(R u128 (R (R Z3313 u124 124) u127 127) 128)⟩,⟨⟨Z542,(R (R Z4732 u63 63) u127 127),Z542,Z542⟩,⟨Z1425,(R Z5533 u102 102),Z1425,Z1425⟩,⟨(R (R Z2457 u16 16) u40 40),(R (R Z7745 u40 40) u104 104),(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,Z3585⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z4916,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨Z1606,Z5741,Z1606,Z1606⟩,(R u113 Z2616 113),Z3873⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32176 ok32176)
