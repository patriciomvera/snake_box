import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s27371 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 734173611149213724) (lf 286739) (lf 286739)) (node (lf 352291) (lf 8264852999531353325596) (lf 352291) (lf 352291)) (node (lf 12819226783) (lf 123159530176596) (lf 12819226783) (lf 12819226783)) (lf 1941613)) (node (node (lf 110510650499205) (lf 11677491246) (lf 110510650499205) (lf 110510650499205)) (node (lf 7315234853) (lf 783713204902936606) (lf 7315234853) (lf 7315234853)) (node (lf 630859) (lf 9003083039456151584776) (lf 630859) (lf 630859)) (lf 2023543)) (node (node (lf 1140973581) (lf 702640709391581200) (lf 1140973581) (lf 1140973581)) (node (lf 16308953267) (lf 16107044904) (lf 16308953267) (lf 16308953267)) (node (lf 1108007568620961942) (lf 1359910) (lf 1108007568620961942) (lf 1108007568620961942)) (lf 3473695)) (node (node (lf 10268893319) (lf 6420178589958019465240) (lf 10268893319) (lf 10268893319)) (node (lf 35737953558581) (lf 8264961099116549947444) (lf 35737953558581) (lf 35737953558581)) (node (lf 1925349) (lf 9445615772429915291704) (lf 1925349) (lf 1925349)) (lf 3318163))) (node (node (node (lf 7158066364012550996100) (lf 10940022812) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8412526040113556504708) (lf 7822194192156302082076) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1630403) (lf 9002677715489687502856) (lf 1630403) (lf 1630403)) (lf 925807)) (node (node (lf 1155085) (lf 12885450816) (lf 1155085) (lf 1155085)) (node (lf 3154468903) (lf 900806795214782494) (lf 3154468903) (lf 3154468903)) (node (lf 1728595) (lf 101164599672846) (lf 1728595) (lf 1728595)) (lf 210014640652350)) (node (node (lf 12013707411) (lf 783705503087001616) (lf 12013707411) (lf 12013707411)) (node (lf 101716973740197) (lf 98967589650476) (lf 101716973740197) (lf 101716973740197)) (node (lf 123709622493337) (lf 118760409858116) (lf 123709622493337) (lf 123709622493337)) (lf 3424565)) (node (node (lf 48932092846103) (lf 8855211858086892765208) (lf 48932092846103) (lf 48932092846103)) (node (lf 105565532897460) (lf 131953475846196) (lf 105565532897460) (lf 105565532897460)) (node (lf 7852630117) (lf 134153572876356) (lf 7852630117) (lf 7852630117)) (lf 3285391))) (node (node (node (lf 11074183301) (lf 13087522846) (lf 11074183301) (lf 11074183301)) (node (lf 57727112241189) (lf 8265006121918684200988) (lf 57727112241189) (lf 57727112241189)) (node (lf 15503794375) (lf 7969732104954111623176) (lf 15503794375) (lf 15503794375)) (lf 7584211049)) (node (node (lf 95118293082253) (lf 8322121795) (lf 95118293082253) (lf 95118293082253)) (node (lf 1071961176664260750) (lf 94566321848360) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 102762089264516544363790356) (lf 101165002326036) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 141303352131776)) (node (node (lf 117108257235091) (lf 783705508321542160) (lf 117108257235091) (lf 117108257235091)) (node (lf 9002857884217955877012) (lf 123156845821996) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6510321741) (lf 134154915053656) (lf 6510321741) (lf 6510321741)) (lf 3293509)) (node (node (lf 119309428007049) (lf 810731504132325400) (lf 119309428007049) (lf 119309428007049)) (node (lf 4362575925) (lf 954868679756578880) (lf 4362575925) (lf 4362575925)) (node (lf 7986864231) (lf 130857453863016) (lf 7986864231) (lf 7986864231)) (lf 3359103))) (node (node (node (lf 13355835527) (lf 954857689941966892) (lf 13355835527) (lf 13355835527)) (node (lf 57728185999369) (lf 1008893184392364062) (lf 57728185999369) (lf 57728185999369)) (node (lf 12101532535098123517960) (lf 107761266884616) (lf 12101532535098123517960) (lf 12101532535098123517960)) (lf 16577896691)) (node (node (lf 81604190059559036492267526) (lf 1335420) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 4362444817) (lf 1080969471201902632) (lf 4362444817) (lf 4362444817)) (node (lf 9002984002601856041108) (lf 8707601875600417259542) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3457297)) (node (node (lf 7822230218758660702340) (lf 116557896908816) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 105015777091735) (lf 8855301942174068244526) (lf 105015777091735) (lf 105015777091735)) (node (lf 1843297) (lf 9445561718239270469668) (lf 1843297) (lf 1843297)) (lf 3277139)) (node (node (lf 120958896808076) (lf 83571205832728) (lf 120958896808076) (lf 120958896808076)) (node (lf 1564735) (lf 8265096218100487585864) (lf 1564735) (lf 1564735)) (lf 13282160193960349040712) (lf 13087408144)))) (node (node (node (node (lf 1204357) (lf 878297595318222876) (lf 1204357) (lf 1204357)) (node (lf 1400995) (lf 810733698323644444) (lf 1400995) (lf 1400995)) (node (lf 141300197728441) (lf 1080987064193646688) (lf 141300197728441) (lf 141300197728441)) (lf 62129722466349)) (node (node (lf 7379382255801213173892) (lf 12080930868) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 95119232770189) (lf 98966650126366) (lf 95119232770189) (lf 95119232770189)) (node (lf 59928551710733) (lf 90169349013516) (lf 59928551710733) (lf 59928551710733)) (lf 16577880247)) (node (node (lf 79724190736521) (lf 7084252365015470014480) (lf 79724190736521) (lf 79724190736521)) (node (lf 31339638579221) (lf 6715398563727063498796) (lf 31339638579221) (lf 31339638579221)) (node (lf 53332287332377) (lf 134151559610406) (lf 53332287332377) (lf 53332287332377)) (lf 3195173)) (node (node (lf 12282159251) (lf 86871619387416) (lf 12282159251) (lf 12282159251)) (node (lf 35737953558553) (lf 105565196386356) (lf 35737953558553) (lf 35737953558553)) (node (lf 1925351) (lf 127555697705016) (lf 1925351) (lf 1925351)) (lf 3490145))) (node (node (node (lf 1409392645) (lf 107212853706780) (lf 1409392645) (lf 1409392645)) (node (lf 88859811120682653817520134) (lf 7084333436405832597532) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 55530505183301) (lf 90169080578056) (lf 55530505183301) (lf 55530505183301)) (lf 909415)) (node (node (lf 24740957921293) (lf 13422362659) (lf 24740957921293) (lf 24740957921293)) (node (lf 7449468967) (lf 116558836432926) (lf 7449468967) (lf 7449468967)) (node (lf 1990867) (lf 134149948997646) (lf 1990867) (lf 1990867)) (lf 8658067521)) (node (node (lf 945853788350218387) (lf 9664004112) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 103916265447589) (lf 819749698503360556) (lf 103916265447589) (lf 103916265447589)) (node (lf 761939) (lf 118760544075846) (lf 761939) (lf 761939)) (lf 3277113)) (node (node (lf 48932092846089) (lf 6715398552731947221016) (lf 48932092846089) (lf 48932092846089)) (node (lf 105565532881048) (lf 7822284278442500816950) (lf 105565532881048) (lf 105565532881048)) (node (lf 16443580645) (lf 9003083072441500418116) (lf 16443580645) (lf 16443580645)) (lf 3252619))) (node (node (node (lf 4764803079) (lf 95668450738216) (lf 4764803079) (lf 4764803079)) (node (lf 31338833174537) (lf 1008892084881031196) (lf 31338833174537) (lf 31338833174537)) (node (lf 1646665) (lf 9445471630853560107016) (lf 1646665) (lf 1646665)) (lf 13577380161132323242088)) (node (node (lf 774698310208405636) (lf 14227767363) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 4362461229) (lf 1080959575597105192) (lf 4362461229) (lf 4362461229)) (node (lf 119311307530389) (lf 129752305074196) (lf 119311307530389) (lf 119311307530389)) (lf 3326211)) (node (node (lf 99516339658901) (lf 98965710602256) (lf 99516339658901) (lf 99516339658901)) (node (lf 65424767508531) (lf 6715425586424339398702) (lf 65424767508531) (lf 65424767508531)) (node (lf 8389369941) (lf 134156257230956) (lf 8389369941) (lf 8389369941)) (lf 3408201)) (node (node (lf 7969822186296669536392) (lf 100065759117336) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 4094074925) (lf 8265096213702441074752) (lf 4094074925) (lf 4094074925)) (node (lf 16040927463) (lf 140753461313646) (lf 16040927463) (lf 16040927463)) (lf 3473791))) (node (node (node (lf 7305658333200028598407) (lf 11544059948) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 7181033515) (lf 6641602572536254922782) (lf 7181033515) (lf 7181033515)) (node (lf 119310502125705) (lf 7969885227341442498568) (lf 119310502125705) (lf 119310502125705)) (lf 1108019665060905138)) (node (node (lf 96216999387271) (lf 5829855753602429288464) (lf 96216999387271) (lf 96216999387271)) (node (lf 7583834153) (lf 13422362664) (lf 7583834153) (lf 7583834153)) (node (lf 14564352151) (lf 9003056025554968707094) (lf 14564352151) (lf 14564352151)) (lf 3326231)) (node (node (lf 17044108140563) (lf 9664692240) (lf 17044108140563) (lf 17044108140563)) (node (lf 100617327796375) (lf 954858784151928878) (lf 100617327796375) (lf 100617327796375)) (node (lf 193522637217884) (lf 9445795905419894161444) (lf 193522637217884) (lf 193522637217884)) (lf 3424597)) (node (node (lf 157232243326990) (lf 123155503644696) (lf 157232243326990) (lf 157232243326990)) (node (lf 532543) (lf 1008916276016054344) (lf 532543) (lf 532543)) (lf 132506789388489) (lf 734173610880778264)))) (node (node (node (node (lf 1204359) (lf 900827138327379996) (lf 1204359) (lf 1204359)) (node (lf 88255274378863047984037892) (lf 85767007567900) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 140750441922748) (lf 76974940848136) (lf 140750441922748) (lf 140750441922748)) (lf 132507057873069)) (node (node (lf 900803498022609028) (lf 954863187500105782) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 130303739076749) (lf 864777994974527518) (lf 130303739076749) (lf 130303739076749)) (node (lf 12249124504285601153036) (lf 134149814779916) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 70926889558077)) (node (node (lf 9731948680) (lf 6346391609265000529936) (lf 9731948680) (lf 9731948680)) (node (lf 31339638464533) (lf 8264925065921484406828) (lf 31339638464533) (lf 31339638464533)) (node (lf 1549291054346862616) (lf 118759604551736) (lf 1549291054346862616) (lf 1549291054346862616)) (lf 3326247)) (node (node (lf 12282159239) (lf 83567984312344) (lf 12282159239) (lf 12282159239)) (node (lf 31339638497305) (lf 1008905279020564532) (lf 31339638497305) (lf 31339638497305)) (node (lf 1990891) (lf 8707908139066776682552) (lf 1990891) (lf 1990891)) (lf 3309923))) (node (node (node (lf 4630814725) (lf 819744752982736926) (lf 4630814725) (lf 4630814725)) (node (lf 819750800901554310) (lf 7822230220953321111580) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 117111478853765) (lf 108860778528776) (lf 117111478853765) (lf 117111478853765)) (lf 131957436268774)) (node (node (lf 42333143932933) (lf 116559171977292) (lf 42333143932933) (lf 42333143932933)) (node (lf 131403384971431) (lf 10604216350) (lf 131403384971431) (lf 131403384971431)) (node (lf 48933972369477) (lf 107761669537806) (lf 48933972369477) (lf 48933972369477)) (lf 70926889525345)) (node (node (lf 29139004497941) (lf 6715389541134645952528) (lf 29139004497941) (lf 29139004497941)) (node (lf 134702591025317) (lf 105564659515436) (lf 134702591025317) (lf 134702591025317)) (node (lf 1827037) (lf 1900648) (lf 1827037) (lf 1827037)) (lf 3473723)) (node (node (lf 10330573028832560971784) (lf 8264925054926368129048) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1564861) (lf 109963377180726) (lf 1564861) (lf 1564861)) (node (lf 15906676933) (lf 140750776959046) (lf 15906676933) (lf 15906676933)) (lf 3219847))) (node (node (node (lf 2617434119) (lf 131952334995496) (lf 2617434119) (lf 2617434119)) (node (lf 2751766537) (lf 954848891231698972) (lf 2751766537) (lf 2751766537)) (node (lf 57730333745223) (lf 8560036922513145774088) (lf 57730333745223) (lf 57730333745223)) (lf 141303419347177)) (node (node (lf 1171471) (lf 15033172003) (lf 1171471) (lf 1171471)) (node (lf 3154452497) (lf 1008905279020367912) (lf 3154452497) (lf 3154452497)) (node (lf 121510599237781) (lf 101165002326036) (lf 121510599237781) (lf 121510599237781)) (lf 3547567)) (node (node (lf 117110136316053) (lf 7822284257551779889168) (lf 117110136316053) (lf 117110136316053)) (node (lf 65424633258007) (lf 7084369475098456277038) (lf 65424633258007) (lf 65424633258007)) (node (lf 8389369885) (lf 7305658340891777351716) (lf 8389369885) (lf 8389369885)) (lf 3440973)) (node (node (lf 1279072875734867988) (lf 8855301930079440338968) (lf 1279072875734867988) (lf 1279072875734867988)) (node (lf 8389107757) (lf 8855446067257749012544) (lf 8389107757) (lf 8389107757)) (lf 16577847527) (lf 878288798419763216))) (node (node (node (lf 40134926016521) (lf 94566322036780) (lf 40134926016521) (lf 40134926016521)) (node (lf 11745452171) (lf 8855211861385427648542) (lf 11745452171) (lf 11745452171)) (node (lf 128106595131529) (lf 129751499767816) (lf 128106595131529) (lf 128106595131529)) (lf 68727329169461)) (node (node (lf 6420178585566483398790) (lf 6641512492847125954576) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 11216124835161132302352) (lf 622632) (lf 11216124835161132302352) (lf 11216124835161132302352)) (node (lf 14564253847) (lf 108862657576996) (lf 14564253847) (lf 14564253847)) (lf 3391773)) (node (node (lf 10256632912558071889926) (lf 6420169582758764707864) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 135801968320663) (lf 8855392014166615818286) (lf 135801968320663) (lf 135801968320663)) (node (lf 1153045214564942040) (lf 9002839861568947552294) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3293529)) (node (node (lf 105014031999119) (lf 10201563160) (lf 105014031999119) (lf 105014031999119)) (node (lf 4228243487) (lf 1008922871206674508) (lf 4228243487) (lf 4228243487)) (lf 131957033582792) (lf 83567984533528)))) (node (node (node (node (lf 1335435) (lf 954848888547205148) (lf 1335435) (lf 1335435)) (node (lf 810742502000967812) (lf 10469310492) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 581699) (lf 78074452492296) (lf 581699) (lf 581699)) (lf 131957302050988)) (node (node (lf 13624254603) (lf 105558217089088) (lf 13624254603) (lf 13624254603)) (node (lf 1062952877763674252) (lf 864777998195752990) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 183625824419910) (lf 9003074034455920082956) (lf 183625824419910) (lf 183625824419910)) (lf 14020088509751603462204)) (node (node (lf 5570207763) (lf 7822131135164449013776) (lf 5570207763) (lf 5570207763)) (node (lf 93089501971846011145191444) (lf 810742496027377708) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 15101272265) (lf 134152767569976) (lf 15101272265) (lf 15101272265)) (lf 3178801)) (node (node (lf 31337759301653) (lf 83571205537816) (lf 31337759301653) (lf 31337759301653)) (node (lf 101717107974297) (lf 116560312827956) (lf 101717107974297) (lf 101717107974297)) (node (lf 1990819) (lf 8560181070686570725444) (lf 1990819) (lf 1990819)) (lf 3309929))) (node (node (node (lf 13221568645) (lf 107212987531294) (lf 13221568645) (lf 13221568645)) (node (lf 8486322024707295297670) (lf 8264961085922410414108) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8412670170696942895236) (lf 129751499767816) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 131407344877742)) (node (node (lf 95117487743115) (lf 131954482479180) (lf 95117487743115) (lf 95117487743115)) (node (lf 131404458745999) (lf 94563100622888) (lf 131404458745999) (lf 131404458745999)) (node (lf 48933972254741) (lf 9003083042754686468110) (lf 48933972254741) (lf 48933972254741)) (lf 17248944352)) (node (node (lf 46732801187861) (lf 774698309066784784) (lf 46732801187861) (lf 46732801187861)) (node (lf 6936804533563976614036) (lf 11543347244) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1827019) (lf 2015350) (lf 1827019) (lf 1827019)) (lf 3506497)) (node (node (lf 119307280507017) (lf 6715425574329711493144) (lf 119307280507017) (lf 119307280507017)) (node (lf 1564843) (lf 131953610063926) (lf 1564843) (lf 1564843)) (node (lf 15369543845) (lf 127557845188696) (lf 15369543845) (lf 15369543845)) (lf 3441021))) (node (node (node (lf 11208302727) (lf 13087244328) (lf 11208302727) (lf 11208302727)) (node (lf 57727112224777) (lf 774706000279437342) (lf 57727112224777) (lf 57727112224777)) (node (lf 48933166948361) (lf 101164197019656) (lf 48933166948361) (lf 48933166948361)) (lf 140753663525096)) (node (node (lf 25840603750411) (lf 123156242071648) (lf 25840603750411) (lf 25840603750411)) (node (lf 7583686673) (lf 12214255656) (lf 7583686673) (lf 7583686673)) (node (lf 134704470204565) (lf 91269531746326) (lf 134704470204565) (lf 134704470204565)) (lf 3178765)) (node (node (lf 117110136283269) (lf 8265042144118633463824) (lf 117110136283269) (lf 117110136283269)) (node (lf 93696104730989123407855638) (lf 819750798014988334) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 123160135106716) (lf 9002758795676143108132) (lf 123160135106716) (lf 123160135106716)) (lf 3359055)) (node (node (lf 121506572181645) (lf 109961363914776) (lf 121506572181645) (lf 121506572181645)) (node (lf 12953559197) (lf 12885917760) (lf 12953559197) (lf 12953559197)) (lf 16577781927) (lf 954842291477438480))) (node (node (node (lf 84122371432583) (lf 878307492130979886) (lf 84122371432583) (lf 84122371432583)) (node (lf 1417261) (lf 783713201681711134) (lf 1417261) (lf 1417261)) (node (lf 1044945627757707400) (lf 8560262102494514708488) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 134706416484532)) (node (node (lf 783713206245908614) (lf 8855121781696298680336) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 12282405043) (lf 14227767336) (lf 12282405043) (lf 12282405043)) (node (lf 1108007568621060294) (lf 129753378816036) (lf 1108007568621060294) (lf 1108007568621060294)) (lf 3522845)) (node (node (lf 87421443301511) (lf 8855139800492854706200) (lf 87421443301511) (lf 87421443301511)) (node (lf 9076626847213796245654) (lf 123156980039726) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 140752589668568) (lf 9445777892120896274470) (lf 140752589668568) (lf 140752589668568)) (lf 3440987)) (node (node (lf 122058542669966) (lf 7084261378811794538524) (lf 122058542669966) (lf 122058542669966)) (node (lf 12953575599) (lf 15033172044) (lf 12953575599) (lf 12953575599)) (lf 15906726091) (lf 10201096216))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 878288799225069596) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 417827) (lf 86871887822876) (lf 417827) (lf 417827)) (node (lf 1581121) (lf 131955623329876) (lf 1581121) (lf 1581121)) (lf 68726792478797)) (node (node (lf 110511187370117) (lf 13087653934) (lf 110511187370117) (lf 110511187370117)) (node (lf 7315234829) (lf 7084360459103108497438) (lf 7315234829) (lf 7315234829)) (node (lf 876619) (lf 78074720927756) (lf 876619) (lf 876619)) (lf 7986896951)) (node (node (lf 1140973577) (lf 6346382602065745772560) (lf 1140973577) (lf 1140973577)) (node (lf 16308920467) (lf 131949717749800) (lf 16308920467) (lf 16308920467)) (node (lf 1108007568218308758) (lf 118758396592166) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 3490079)) (node (node (lf 12282175639) (lf 7084261376612771282968) (lf 12282175639) (lf 12282175639)) (node (lf 31339772813353) (lf 100067638165556) (lf 31339772813353) (lf 31339772813353)) (node (lf 1990885) (lf 108863999754296) (lf 1990885) (lf 1990885)) (lf 3375457))) (node (node (node (lf 1089541) (lf 10469531676) (lf 1089541) (lf 1089541)) (node (lf 1368103) (lf 94568469331996) (lf 1368103) (lf 1368103)) (node (lf 1663171) (lf 82472499068936) (lf 1663171) (lf 1663171)) (lf 7584210991)) (node (node (lf 24740957888523) (lf 13087801408) (lf 24740957888523) (lf 24740957888523)) (node (lf 3154468879) (lf 1080950779504328734) (lf 3154468879) (lf 3154468879)) (node (lf 12470512450370236071954) (lf 1163278) (lf 12470512450370236071954) (lf 12470512450370236071954)) (lf 2105473)) (node (node (lf 14161191059) (lf 819734300642836496) (lf 14161191059) (lf 14161191059)) (node (lf 101716973740181) (lf 810742499248603180) (lf 101716973740181) (lf 101716973740181)) (node (lf 119311307448473) (lf 127556503011396) (lf 119311307448473) (lf 119311307448473)) (lf 3506485)) (node (node (lf 31337759285257) (lf 94568200896536) (lf 31337759285257) (lf 31337759285257)) (node (lf 864792845495992472) (lf 1080962874937835572) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 7315693637) (lf 140750642741316) (lf 7315693637) (lf 7315693637)) (lf 3457393))) (node (node (node (lf 13221666949) (lf 89620801880094) (lf 13221666949) (lf 13221666949)) (node (lf 3825541159) (lf 105563585773596) (lf 3825541159) (lf 3825541159)) (node (lf 13490512007) (lf 8560027915313891016712) (lf 13490512007) (lf 13490512007)) (lf 7584194665)) (node (node (lf 95118293049477) (lf 13087244364) (lf 95118293049477) (lf 95118293049477)) (node (lf 1071961176664227982) (lf 864786790262095912) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 102762974708232082422267924) (lf 107762072190996) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 3162371)) (node (node (lf 99516339626131) (lf 7084360451406527102992) (lf 99516339626131) (lf 99516339626131)) (node (lf 9002857885867424645268) (lf 1008900882853265452) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 8389402717) (lf 140751984918616) (lf 8389402717) (lf 8389402717)) (lf 3227975)) (node (node (lf 828746454143238280) (lf 7084369463003828371480) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4362575917) (lf 1008911876090331200) (lf 4362575917) (lf 4362575917)) (node (lf 7449927719) (lf 140753058660456) (lf 7449927719) (lf 7449927719)) (lf 3383707))) (node (node (node (lf 11208417415) (lf 1080958476085649452) (lf 11208417415) (lf 11208417415)) (node (lf 89464347826474012186542088) (lf 1080950779504033822) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 128106595147973) (lf 7969876220142187741192) (lf 128106595147973) (lf 128106595147973)) (lf 16443662515)) (node (node (lf 87420906365067) (lf 1015875) (lf 87420906365067) (lf 87420906365067)) (node (lf 7583834157) (lf 12885426216) (lf 7583834157) (lf 7583834157)) (node (lf 9003002017000365523092) (lf 9002749780780306956310) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3277077)) (node (node (lf 7822230220957683957892) (lf 954842294161932304) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 101717107859607) (lf 105564793733166) (lf 101717107859607) (lf 101717107859607)) (node (lf 1585337444088905816) (lf 8707908128071660404772) (lf 1585337444088905816) (lf 1585337444088905816)) (lf 3293523)) (node (node (lf 990895282651824268) (lf 8855392002071987912728) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 4362592311) (lf 116561655005256) (lf 4362592311) (lf 4362592311)) (lf 108807456308923179341512744) (lf 89619862355984)))) (node (node (node (node (lf 1335429) (lf 810737553593761820) (lf 1335429) (lf 1335429)) (node (lf 1466531) (lf 819740897712603164) (lf 1466531) (lf 1466531)) (node (lf 106115624304824) (lf 15033401440) (lf 106115624304824) (lf 106115624304824)) (lf 68726792429645)) (node (node (lf 900799099506311300) (lf 12080144436) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 130303739125925) (lf 810734802667208734) (lf 130303739125925) (lf 130303739125925)) (node (lf 59928551661581) (lf 101164465455116) (lf 59928551661581) (lf 59928551661581)) (lf 16577781943)) (node (node (lf 79724123619464) (lf 7822122127965194256400) (lf 79724123619464) (lf 79724123619464)) (node (lf 64325255864371) (lf 7084333445201925619756) (lf 64325255864371) (lf 64325255864371)) (node (lf 48933972287513) (lf 140748629475366) (lf 48933972287513) (lf 48933972287513)) (lf 3260709)) (node (node (lf 100615985488007) (lf 711652312329994264) (lf 100615985488007) (lf 100615985488007)) (node (lf 31339772715033) (lf 8265042163909842763828) (lf 31339772715033) (lf 31339772715033)) (node (lf 1990887) (lf 129754720993336) (lf 1990887) (lf 1990887)) (lf 3514795))) (node (node (node (lf 4630618117) (lf 878296495940796446) (lf 4630618117) (lf 4630618117)) (node (lf 100617059360903) (lf 783712102170083356) (lf 100617059360903) (lf 100617059360903)) (node (lf 42336097181701) (lf 91268592222216) (lf 42336097181701) (lf 42336097181701)) (lf 909359)) (node (node (lf 42333143965709) (lf 13422362691) (lf 42333143965709) (lf 42333143965709)) (node (lf 7449468943) (lf 123155906297886) (lf 7449468943) (lf 7449468943)) (node (lf 1728659) (lf 140747018862606) (lf 1728659) (lf 1728659)) (lf 8657969249)) (node (node (lf 1220629) (lf 79173159026704) (lf 1220629) (lf 1220629)) (node (lf 103916265447573) (lf 864785691555921964) (lf 103916265447573) (lf 103916265447573)) (node (lf 761931) (lf 127556637229126) (lf 761931) (lf 761931)) (lf 3359035)) (node (node (lf 10330573028832560988180) (lf 7084333434206809341976) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 516157) (lf 8265006136212335362102) (lf 516157) (lf 516157)) (node (lf 15638241477) (lf 118760544075846) (lf 15638241477) (lf 15638241477)) (lf 3342711))) (node (node (node (lf 1543626759) (lf 98959536488483) (lf 1543626759) (lf 1543626759)) (node (lf 57728185999399) (lf 10469605404) (lf 57728185999399) (lf 57728185999399)) (node (lf 48933166964805) (lf 6789149491433807593480) (lf 48933166964805) (lf 48933166964805)) (lf 132507192107241)) (node (node (lf 774704907479523466) (lf 14228676692) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 3154485265) (lf 11677319208) (lf 3154485265) (lf 3154485265)) (node (lf 117112149942421) (lf 134150351650836) (lf 117112149942421) (lf 117112149942421)) (lf 3416479)) (node (node (lf 117108525703317) (lf 810727106085814288) (lf 117108525703317) (lf 117108525703317)) (node (lf 31339772698647) (lf 8264952088618760306734) (lf 31339772698647) (lf 31339772698647)) (node (lf 6241820701) (lf 140753327095916) (lf 6241820701) (lf 6241820701)) (lf 3457353)) (node (node (lf 972878684850667656) (lf 819738703387082776) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 4094074909) (lf 8855392024062220468288) (lf 4094074909) (lf 4094074909)) (node (lf 16577798375) (lf 9445777919608686968920) (lf 16577798375) (lf 16577798375)) (lf 3506559))) (node (node (node (lf 1122313) (lf 11543273516) (lf 1122313) (lf 1122313)) (node (lf 11745468587) (lf 7084324430306089467934) (lf 11745468587) (lf 11745468587)) (node (lf 128106595147913) (lf 8560181037701221892104) (lf 128106595147913) (lf 128106595147913)) (lf 2007157)) (node (node (lf 96217938927759) (lf 684626310882066448) (lf 96217938927759) (lf 96217938927759)) (node (lf 7583637521) (lf 109959484866600) (lf 7583637521) (lf 7583637521)) (node (lf 14967054535) (lf 9003083047152732979222) (lf 14967054535) (lf 14967054535)) (lf 3408153)) (node (node (lf 30238650343447) (lf 5829873772398985314328) (lf 30238650343447) (lf 30238650343447)) (node (lf 135801968418983) (lf 1008901980485681198) (lf 135801968418983) (lf 135801968418983)) (node (lf 193522637217880) (lf 9445831934216913190948) (lf 193522637217880) (lf 193522637217880)) (lf 3473749)) (node (node (lf 157234323775510) (lf 1008889887736987672) (lf 157234323775510) (lf 157234323775510)) (node (lf 4228309039) (lf 131954818023496) (lf 4228309039) (lf 4228309039)) (lf 1080992019110461640) (lf 878297595049787416)))) (node (node (node (node (lf 1335431) (lf 85767007789084) (lf 1335431) (lf 1335431)) (node (lf 88255274414891845003001860) (lf 954848888546983964) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 140750441922744) (lf 78074452492296) (lf 140750441922744) (lf 140750441922744)) (lf 132507057823917)) (node (node (lf 1006739467) (lf 1080963977066709046) (lf 1006739467) (lf 1006739467)) (node (lf 846771849111306380) (lf 8265006123018195828766) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 100344827939107644646129676) (lf 91268860657676) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 14020102025498824900700)) (node (node (lf 9731932296) (lf 6641539514444890226704) (lf 9731932296) (lf 9731932296)) (node (lf 64325255864357) (lf 95669054717996) (lf 64325255864357) (lf 64325255864357)) (node (lf 15101272277) (lf 127555697705016) (lf 15101272277) (lf 15101272277)) (lf 3424553)) (node (node (lf 6715326495144419672198) (lf 1008889885857480728) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 35737953443865) (lf 1080962874132234292) (lf 35737953443865) (lf 35737953443865)) (node (lf 1925315) (lf 9445777902016500924472) (lf 1925315) (lf 1925315)) (lf 3342691))) (node (node (node (lf 9463472261) (lf 878301993499017246) (lf 9463472261) (lf 9463472261)) (node (lf 1035927981531652258) (lf 8855247889082935050268) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1026937276696404162) (lf 1114120) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 1080995317913796782)) (node (node (lf 42334217805837) (lf 116553870311491) (lf 42334217805837) (lf 42334217805837)) (node (lf 131403384971407) (lf 783720896249823272) (lf 131403384971407) (lf 131403384971407)) (node (lf 46734814781461) (lf 108861181181966) (lf 46734814781461) (lf 46734814781461)) (lf 70926889525313)) (node (node (lf 46731190542357) (lf 7084324422609508073488) (lf 46731190542357) (lf 46731190542357)) (node (lf 134702591025301) (lf 8265042159511796252716) (lf 134702591025301) (lf 134702591025301)) (node (lf 1810643) (lf 1933420) (lf 1810643) (lf 1810643)) (lf 3350935)) (node (node (lf 84122774184073) (lf 8855220865286147522584) (lf 84122774184073) (lf 84122774184073)) (node (lf 1548467) (lf 12214435894) (lf 1548467) (lf 1548467)) (node (lf 15906676901) (lf 8560262136579375169606) (lf 15906676901) (lf 15906676901)) (lf 3375485))) (node (node (node (lf 4765048839) (lf 1335336) (lf 4765048839) (lf 4765048839)) (node (lf 7046766629) (lf 123155772080156) (lf 7046766629) (lf 7046766629)) (node (lf 48933166964745) (lf 8781397851398063046664) (lf 48933166964745) (lf 48933166964745)) (lf 132507124990184)) (node (node (lf 25840603766799) (lf 15033720928) (lf 25840603766799) (lf 25840603766799)) (node (lf 7583686697) (lf 12080021544) (lf 7583686697) (lf 7583686697)) (node (lf 119311307415701) (lf 9002839851673342902292) (lf 119311307415701) (lf 119311307415701)) (lf 3178761)) (node (node (lf 99516339626117) (lf 8855301925681393827856) (lf 99516339626117) (lf 99516339626117)) (node (lf 65424633159703) (lf 7822239238048180518958) (lf 65424633159703) (lf 65424633159703)) (node (lf 15101305045) (lf 7969741127546529169444) (lf 15101305045) (lf 15101305045)) (lf 3457357)) (node (node (lf 1279072875734867980) (lf 105563317338136) (lf 1279072875734867980) (lf 1279072875734867980)) (node (lf 8389107741) (lf 123158187999296) (lf 8389107741) (lf 8389107741)) (lf 16040911047) (lf 89619861667856))) (node (node (node (lf 40134926082057) (lf 107213927448620) (lf 40134926082057) (lf 40134926082057)) (node (lf 15772016811) (lf 94568603549726) (lf 15772016811) (lf 15772016811)) (node (lf 128107668906121) (lf 130851011411976) (lf 128107668906121) (lf 128107668906121)) (lf 134705544077493)) (node (node (lf 711647915559436422) (lf 7084234350616960499728) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 1466419) (lf 8322121768) (lf 1466419) (lf 1466419)) (node (lf 14161600663) (lf 1343524) (lf 14161600663) (lf 14161600663)) (lf 3440925)) (node (node (lf 87421443301523) (lf 6715317487938654404632) (lf 87421443301523) (lf 87421443301523)) (node (lf 7010591510958326464662) (lf 116559910174766) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123709958095064) (lf 9445561719338782097446) (lf 123709958095064) (lf 123709958095064)) (lf 3342681)) (node (node (lf 104464276177038) (lf 711654505716105244) (lf 104464276177038) (lf 104464276177038)) (node (lf 516143) (lf 14227767372) (lf 516143) (lf 516143)) (lf 131957033566408) (lf 954852741401444376)))) (node (node (node (node (lf 1597579) (lf 1080949679992627228) (lf 1597579) (lf 1597579)) (node (lf 1026919682631049378) (lf 85770228793372) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 614467) (lf 81372987424776) (lf 614467) (lf 614467)) (lf 130307833233580)) (node (node (lf 11476787339) (lf 107215269232704) (lf 11476787339) (lf 11476787339)) (node (lf 8707709974640019669132) (lf 7822320294045380313118) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 183623408467982) (lf 82472901722126) (lf 183623408467982) (lf 183623408467982)) (lf 210015311806574)) (node (node (lf 3422740499) (lf 86871082516496) (lf 3422740499) (lf 3422740499)) (node (lf 93091568025198314593337380) (lf 7822230229749414133804) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 15101272217) (lf 140749837434936) (lf 15101272217) (lf 15101272217)) (lf 3195187)) (node (node (lf 48929945346069) (lf 6420241640352802766872) (lf 48929945346069) (lf 48929945346069)) (node (lf 106115288719513) (lf 954862085371232308) (lf 106115288719513) (lf 106115288719513)) (node (lf 8929278100447367282850) (lf 118760409858116) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3342697))) (node (node (node (lf 10000375941) (lf 954852741804097566) (lf 10000375941) (lf 10000375941)) (node (lf 2751782949) (lf 100066027552796) (lf 2751782949) (lf 2751782949)) (node (lf 1026937276495052932) (lf 134149546344456) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 1974385)) (node (node (lf 95118293049483) (lf 1335372) (lf 95118293049483) (lf 95118293049483)) (node (lf 855780147877691534) (lf 1008900880973791272) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 64327403610133) (lf 82473304375316) (lf 64327403610133) (lf 64327403610133)) (lf 17248944320)) (node (node (lf 83418980840614172431630340) (lf 7084333429808762830864) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 9002857885867424759972) (lf 8265096202707324796972) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 122060556353738) (lf 2097280) (lf 122060556353738) (lf 122060556353738)) (lf 3522881)) (node (node (lf 101715094446217) (lf 7084360455804573614104) (lf 101715094446217) (lf 101715094446217)) (node (lf 1466539) (lf 12214829110) (lf 1466539) (lf 1466539)) (node (lf 7986815079) (lf 129756868477016) (lf 7986815079) (lf 7986815079)) (lf 3473789))) (node (node (node (lf 13355786375) (lf 783720904101576748) (lf 13355786375) (lf 13355786375)) (node (lf 3825541129) (lf 783713199668396062) (lf 3825541129) (lf 3825541129)) (node (lf 57729259970569) (lf 8560117987306438590472) (lf 57729259970569) (lf 57729259970569)) (lf 7986913395)) (node (node (lf 2080497675) (lf 16107044931) (lf 2080497675) (lf 2080497675)) (node (lf 4362444841) (lf 105558217064488) (lf 4362444841) (lf 4362444841)) (node (lf 9003002018649834406084) (lf 101165136543766) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3244303)) (node (node (lf 6641530511650192507012) (lf 109960827043856) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 101717107957927) (lf 864786791067549742) (lf 101717107957927) (lf 101717107957927)) (node (lf 1843423) (lf 9445480653445977653284) (lf 1843423) (lf 1843423)) (lf 3408207)) (node (node (lf 103364630315148) (lf 1008889885857775640) (lf 103364630315148) (lf 103364630315148)) (node (lf 12685058221) (lf 1008916274136842312) (lf 12685058221) (lf 12685058221)) (lf 15503777959) (lf 1080943082922860560))) (node (node (node (lf 110510650499207) (lf 1080959579020197934) (lf 110510650499207) (lf 110510650499207)) (node (lf 3020251149) (lf 7822203200455068467230) (lf 3020251149) (lf 3020251149)) (node (lf 8560262138234951729288) (lf 9003056017858387312648) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 1103514964915290292)) (node (node (lf 783713206178758790) (lf 83572547584016) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 12148170899) (lf 1080987063388209192) (lf 12148170899) (lf 12148170899)) (node (lf 999917878626533526) (lf 134151425392676) (lf 999917878626533526) (lf 999917878626533526)) (lf 3359007)) (node (node (lf 100615985504407) (lf 85772107743256) (lf 100615985504407) (lf 100615985504407)) (node (lf 9076653869361651826838) (lf 1008901982364893230) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 140752589652184) (lf 9003074048749571244070) (lf 140752589652184) (lf 140752589652184)) (lf 3473755)) (node (node (lf 999903581552427150) (lf 7379409283991684235292) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 12953575583) (lf 123153624596556) (lf 12953575583) (lf 12953575583)) (lf 15906726059) (lf 13087473688))))) (node (node (node (node (node (lf 1106053) (lf 783712100156727324) (lf 1106053) (lf 1106053)) (node (lf 1351843) (lf 774704900767809564) (lf 1351843) (lf 1351843)) (node (lf 11806492703664705601592) (lf 14228095060) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 68727060930637)) (node (node (lf 110511187435657) (lf 107214061666350) (lf 110511187435657) (lf 110511187435657)) (node (lf 59926403915789) (lf 810734799445983262) (lf 59926403915789) (lf 59926403915789)) (node (lf 15772246155) (lf 81373255860236) (lf 15772246155) (lf 15772246155)) (lf 7986798647)) (node (node (lf 1140957193) (lf 6420169578360718196752) (lf 1140957193) (lf 1140957193)) (node (lf 8929043885775664726162) (lf 1015848) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1777753) (lf 127554489745446) (lf 1777753) (lf 1777753)) (lf 3522847)) (node (node (lf 100615985488019) (lf 8264852997332330070040) (lf 100615985488019) (lf 100615985488019)) (node (lf 31339772813337) (lf 864790089602433076) (lf 31339772813337) (lf 31339772813337)) (node (lf 1876163) (lf 9445624779629170049080) (lf 1876163) (lf 1876163)) (lf 3408225))) (node (node (node (lf 1409359877) (lf 13087506460) (lf 1409359877) (lf 1409359877)) (node (lf 30239724216359) (lf 774704906136551452) (lf 30239724216359) (lf 30239724216359)) (node (lf 1728707) (lf 82472499068936) (lf 1728707) (lf 1728707)) (lf 7584210991)) (node (node (lf 42333143932939) (lf 107215269625920) (lf 42333143932939) (lf 42333143932939)) (node (lf 7449468971) (lf 10603823134) (lf 7449468971) (lf 7449468971)) (node (lf 1745107) (lf 118756785979406) (lf 1745107) (lf 1745107)) (lf 8658067569)) (node (node (lf 12013723795) (lf 864770297587630096) (lf 12013723795) (lf 12013723795)) (node (lf 99517816152213) (lf 7822239236948668891180) (lf 99517816152213) (lf 99517816152213)) (node (lf 123709622395033) (lf 134153572876356) (lf 123709622395033) (lf 123709622395033)) (lf 3408183)) (node (node (lf 48929945329673) (lf 774702707113295896) (lf 48929945329673) (lf 48929945329673)) (node (lf 101717040857240) (lf 12080611380) (lf 101717040857240) (lf 101717040857240)) (node (lf 6778560549) (lf 8560262135479863541828) (lf 6778560549) (lf 6778560549)) (lf 3482023))) (node (node (node (lf 13221798021) (lf 107212987924510) (lf 13221798021) (lf 13221798021)) (node (lf 2751782921) (lf 8265042150715703230492) (lf 2751782921) (lf 2751782921)) (node (lf 15503777927) (lf 8781388844198808289288) (lf 15503777927) (lf 15503777927)) (lf 8657969261)) (node (node (lf 6346382602072256233604) (lf 1080980466318344259) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8781505959233624260750) (lf 95662612267048) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 102762974726248130400518164) (lf 1212436) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 3260675)) (node (node (lf 117108525670547) (lf 810727102864588816) (lf 117108525670547) (lf 117108525670547)) (node (lf 1499191) (lf 131952938975276) (lf 1499191) (lf 1499191)) (node (lf 6510321693) (lf 134155988795496) (lf 6510321693) (lf 6510321693)) (lf 3293511)) (node (node (lf 972861642219094152) (lf 8264961083723387158552) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 4362575901) (lf 12885524544) (lf 4362575901) (lf 4362575901)) (node (lf 7986798663) (lf 130857722298476) (lf 7986798663) (lf 7986798663)) (lf 3408255))) (node (node (node (lf 13355901063) (lf 1080971124496269356) (lf 13355901063) (lf 13355901063)) (node (lf 1400875) (lf 10603528222) (lf 1400875) (lf 1400875)) (node (lf 110514274869385) (lf 8560172030501967134728) (lf 110514274869385) (lf 110514274869385)) (lf 16577880243)) (node (node (lf 96216999387275) (lf 1597564) (lf 96216999387275) (lf 96216999387275)) (node (lf 7583670289) (lf 105561438289960) (lf 7583670289) (lf 7583670289)) (node (lf 9003002018649834291348) (lf 101165136543766) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3211543)) (node (node (lf 7822230220957885309060) (lf 123154966773776) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 135802102669479) (lf 864786794288775214) (lf 135802102669479) (lf 135802102669479)) (node (lf 193520556802136) (lf 9003056033251550101540) (lf 193520556802136) (lf 193520556802136)) (lf 3342675)) (node (node (lf 1302559) (lf 116558433779736) (lf 1302559) (lf 1302559)) (node (lf 4362592303) (lf 8855446071655795523656) (lf 4362592303) (lf 4362592303)) (lf 13282128667113555558440) (lf 734172511369134104)))) (node (node (node (node (lf 1597573) (lf 810733699330375708) (lf 1597573) (lf 1597573)) (node (lf 1351717) (lf 864776894657396764) (lf 1351717) (lf 1351717)) (node (lf 1153027620231151800) (lf 16107143280) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 68726792233005)) (node (node (lf 900803497552822404) (lf 13087703092) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 130303739125901) (lf 8264961087021922041886) (lf 130303739125901) (lf 130303739125901)) (node (lf 12249124504285601153092) (lf 1146892) (lf 12249124504285601153092) (lf 12249124504285601153092)) (lf 135805928259766)) (node (node (lf 79724123619464) (lf 85771570872336) (lf 79724123619464) (lf 79724123619464)) (node (lf 64324987412517) (lf 783720898263105580) (lf 64324987412517) (lf 64324987412517)) (node (lf 53332287234073) (lf 108863999754296) (lf 53332287234073) (lf 53332287234073)) (lf 3162407)) (node (node (lf 10671546503) (lf 810731499300388888) (lf 10671546503) (lf 10671546503)) (node (lf 35737953542185) (lf 109963242962996) (lf 35737953542185) (lf 35737953542185)) (node (lf 1892547) (lf 134152767569976) (lf 1892547) (lf 1892547)) (lf 3539297))) (node (node (node (lf 2483200005) (lf 783715955963707422) (lf 2483200005) (lf 2483200005)) (node (lf 127005875364007) (lf 7822203199355556839452) (lf 127005875364007) (lf 127005875364007)) (node (lf 97926681079912863791333380) (lf 101164197019656) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 132507192090799)) (node (node (lf 42334217707533) (lf 13423370312) (lf 42334217707533) (lf 42334217707533)) (node (lf 91277957943849737030778894) (lf 131951999451166) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 16309182611) (lf 6125057700878335901710) (lf 16309182611) (lf 16309182611)) (lf 8657969217)) (node (node (lf 29139004465171) (lf 6420241635954756255760) (lf 29139004465171) (lf 29139004465171)) (node (lf 134702859493557) (lf 7822284272944942678060) (lf 134702859493557) (lf 134702859493557)) (node (lf 680011) (lf 140750776959046) (lf 680011) (lf 680011)) (lf 3391803)) (node (node (lf 84628054252196339615170568) (lf 783709903146827800) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 417835) (lf 105565330604086) (lf 417835) (lf 417835)) (node (lf 15638241445) (lf 127556637229126) (lf 15638241445) (lf 15638241445)) (lf 3449251))) (node (node (node (lf 2617368583) (lf 98960543219752) (lf 2617368583) (lf 2617368583)) (node (lf 57727112241161) (lf 85770229088284) (lf 57727112241161) (lf 57727112241161)) (node (lf 57729259987013) (lf 91268592222216) (lf 57729259987013) (lf 57729259987013)) (lf 141303419363565)) (node (node (lf 774704907278172292) (lf 116559172304980) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 7583686701) (lf 819754091852234792) (lf 7583686701) (lf 7583686701)) (node (lf 121510599237829) (lf 140747421515796) (lf 121510599237829) (lf 121510599237829)) (lf 3482023)) (node (node (lf 99516071190661) (lf 100065222246416) (lf 99516071190661) (lf 99516071190661)) (node (lf 65424767508519) (lf 98967723868206) (lf 65424767508519) (lf 65424767508519)) (node (lf 8389369933) (lf 140753863966836) (lf 8389369933) (lf 8389369933)) (lf 3375437)) (node (node (lf 972878684850651272) (lf 864774696439644184) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 8389107765) (lf 116561118134336) (lf 8389107765) (lf 8389107765)) (node (lf 15638257863) (lf 9445804950002544263272) (lf 15638257863) (lf 15638257863)) (lf 3539327))) (node (node (node (lf 22541666230281) (lf 13087637548) (lf 22541666230281) (lf 22541666230281)) (node (lf 11611234443) (lf 774706002426953758) (lf 11611234443) (lf 11611234443)) (node (lf 128107668906181) (lf 118756383326216) (lf 128107668906181) (lf 128107668906181)) (lf 68727329415253)) (node (node (lf 96217938911371) (lf 6346364587667236257808) (lf 96217938911371) (lf 96217938911371)) (node (lf 7583834129) (lf 123151745384488) (lf 7583834129) (lf 7583834129)) (node (lf 14967054487) (lf 91270471270436) (lf 14967054487) (lf 14967054487)) (lf 3424537)) (node (node (lf 30238650327059) (lf 702645107438092312) (lf 30238650327059) (lf 30238650327059)) (node (lf 135801968418967) (lf 11677564974) (lf 135801968418967) (lf 135801968418967)) (node (lf 141302345490649) (lf 101166210285606) (lf 141302345490649) (lf 141302345490649)) (lf 3490133)) (node (node (lf 157234323775502) (lf 131951596797976) (lf 157234323775502) (lf 157234323775502)) (node (lf 4228309023) (lf 1080973870054113352) (lf 4228309023) (lf 4228309023)) (lf 131957033582820) (lf 810737553325326360)))) (node (node (node (node (lf 1597575) (lf 107212853313564) (lf 1597575) (lf 1597575)) (node (lf 99517413499013) (lf 1008892084880736284) (lf 99517413499013) (lf 99517413499013)) (node (lf 140750441906360) (lf 6051171642093026263048) (lf 140750441906360) (lf 140750441906360)) (lf 131957302051044)) (node (node (lf 9597722763) (lf 12214362166) (lf 9597722763) (lf 9597722763)) (node (lf 1062952877763674276) (lf 8855301933377975222302) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 7449698319) (lf 101164465455116) (lf 7449698319) (lf 7449698319)) (lf 14020102025498824769596)) (node (node (lf 1204243) (lf 7084261372214724771856) (lf 1204243) (lf 1204243)) (node (lf 64325255864341) (lf 783720901484331052) (lf 64325255864341) (lf 64325255864341)) (node (lf 14564368585) (lf 129754720993336) (lf 14564368585) (lf 14564368585)) (lf 3457325)) (node (node (lf 1253401) (lf 1080947480969150488) (lf 1253401) (lf 1253401)) (node (lf 11511025036863824265240) (lf 12080218164) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1925283) (lf 9445795916415010439224) (lf 1925283) (lf 1925283)) (lf 3178857))) (node (node (node (lf 10000343173) (lf 878307491057238046) (lf 10000343173) (lf 10000343173)) (node (lf 1035923583015338118) (lf 98966515908636) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 954873085387358340) (lf 118756383326216) (lf 954873085387358340) (lf 954873085387358340)) (lf 131957436268718)) (node (node (lf 81000834017446539126980612) (lf 123156241842252) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 131404458746023) (lf 810742494416699432) (lf 131404458746023) (lf 131404458746023)) (node (lf 64327135158293) (lf 118756785979406) (lf 64327135158293) (lf 64327135158293)) (lf 70926889394241)) (node (node (lf 46732801155093) (lf 774698305845559312) (lf 46732801155093) (lf 46732801155093)) (node (lf 134702859460757) (lf 109962706092076) (lf 134702859460757) (lf 134702859460757)) (node (lf 1810635) (lf 1949806) (lf 1810635) (lf 1810635)) (lf 3375425)) (node (node (lf 101715094462613) (lf 95667712540696) (lf 101715094462613) (lf 101715094462613)) (node (lf 1548459) (lf 116560447045686) (lf 1548459) (lf 1548459)) (node (lf 16443547845) (lf 9445777909713082318918) (lf 16443547845) (lf 16443547845)) (lf 3391869))) (node (node (node (lf 9597689991) (lf 1597480) (lf 9597689991) (lf 9597689991)) (node (lf 31338833158153) (lf 131951865233436) (lf 31338833158153) (lf 31338833158153)) (node (lf 57729259986953) (lf 9002758780282980319240) (lf 57729259986953) (lf 57729259986953)) (lf 140753663541484)) (node (node (lf 2080514063) (lf 15033172035) (lf 2080514063) (lf 2080514063)) (node (lf 4362461201) (lf 864791188308672552) (lf 4362461201) (lf 4362461201)) (node (lf 134704738771093) (lf 118757188632596) (lf 134704738771093) (lf 134704738771093)) (lf 3293449)) (node (node (lf 117108525670533) (lf 105562780467216) (lf 117108525670533) (lf 117108525670533)) (node (lf 93694038668630720082395158) (lf 8264961095818015064110) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 15101304989) (lf 8560036937906308562980) (lf 15101304989) (lf 15101304989)) (lf 3490125)) (node (node (lf 10478164998020038557708) (lf 864774699660869656) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 12953559221) (lf 1008911877969543232) (lf 12953559221) (lf 12953559221)) (lf 16040911015) (lf 774708755769425936))) (node (node (node (lf 79791760605864921497911300) (lf 810743593928343587) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 15771984011) (lf 6641611579735509680158) (lf 15771984011) (lf 15771984011)) (node (lf 1044953874296258756) (lf 134149546344456) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 134706416615636)) (node (node (lf 783705509597364358) (lf 684626313297985552) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 3691421747) (lf 1008922871206674472) (lf 3691421747) (lf 3691421747)) (node (lf 16577618071) (lf 118758262374436) (lf 16577618071) (lf 16577618071)) (lf 3473693)) (node (node (lf 100615582834835) (lf 7084252369413516525592) (lf 100615582834835) (lf 100615582834835)) (node (lf 9076653869361651925158) (lf 954858786836348974) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1153045214564942040) (lf 8560181054193896308774) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3359067)) (node (node (lf 122056462221454) (lf 6346391615862070296604) (lf 122056462221454) (lf 122056462221454)) (node (lf 516127) (lf 116556554731596) (lf 516127) (lf 516127)) (lf 7449976939) (lf 954846689523949592)))) (node (node (node (node (lf 1335443) (lf 1080971123422527516) (lf 1335443) (lf 1335443)) (node (lf 1026915284114751620) (lf 6420241642551826022428) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 680003) (lf 6789068426640514777096) (lf 680003) (lf 680003)) (lf 131957302001836)) (node (node (lf 13624270987) (lf 1080969471201927232) (lf 13624270987) (lf 13624270987)) (node (lf 1062952877763625100) (lf 8265042151815214858270) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 183625824419854) (lf 6051207674188580175886) (lf 183625824419854) (lf 183625824419854)) (lf 210015311806526)) (node (node (lf 5570224147) (lf 711647914283483152) (lf 5570224147) (lf 5570224147)) (node (lf 93091568025198314593337364) (lf 8264952087519248678956) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14564270233) (lf 108864805060676) (lf 14564270233) (lf 14564270233)) (lf 3326259)) (node (node (lf 31337759301641) (lf 7084324427007554584600) (lf 31337759301641) (lf 31337759301641)) (node (lf 106115288703129) (lf 123157382692916) (lf 106115288703129) (lf 106115288703129)) (node (lf 7047258181) (lf 127556503011396) (lf 7047258181) (lf 7047258181)) (lf 3178861))) (node (node (node (lf 11074117765) (lf 1008895937332641822) (lf 11074117765) (lf 11074117765)) (node (lf 31338833174565) (lf 864776895462899740) (lf 31338833174565) (lf 31338833174565)) (node (lf 1630279) (lf 6125057697579801018376) (lf 1630279) (lf 1630279)) (lf 62129856946281)) (node (node (lf 86321394720901) (lf 622659) (lf 86321394720901) (lf 86321394720901)) (node (lf 1071961176664260774) (lf 1080958476085461032) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 64327135043605) (lf 82473304375316) (lf 64327135043605) (lf 64327135043605)) (lf 17248813248)) (node (node (lf 86321931657363) (lf 8855220860888101011472) (lf 86321931657363) (lf 86321931657363)) (node (lf 9002857885867424759956) (lf 116559775957036) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1810525) (lf 127557845188696) (lf 1810525) (lf 1810525)) (lf 3547567)) (node (node (lf 119307280490633) (lf 8855247886883911794712) (lf 119307280490633) (lf 119307280490633)) (node (lf 104466222563498) (lf 8265042170506912530496) (lf 104466222563498) (lf 104466222563498)) (node (lf 7047274567) (lf 130856380121176) (lf 7047274567) (lf 7047274567)) (lf 3506557))) (node (node (node (lf 10134610055) (lf 900827139401121836) (lf 10134610055) (lf 10134610055)) (node (lf 7046897705) (lf 864777994169024542) (lf 7046897705) (lf 7046897705)) (node (lf 57730333745161) (lf 9445561702846107680776) (lf 57730333745161) (lf 57730333745161)) (lf 7852679251)) (node (node (lf 2080497671) (lf 16107724912) (lf 2080497671) (lf 2080497671)) (node (lf 3020234769) (lf 954868679756480552) (lf 3020234769) (lf 3020234769)) (node (lf 8117540287063797563540) (lf 1228822) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 3375377)) (node (node (lf 7822122132367603810436) (lf 9664299024) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 101717107957911) (lf 7822284274044454305838) (lf 101717107957911) (lf 101717107957911)) (node (lf 15101321375) (lf 8560118002699601379364) (lf 15101321375) (lf 15101321375)) (lf 3457359)) (node (node (lf 120956816359564) (lf 1080947480969445400) (lf 120956816359564) (lf 120956816359564)) (node (lf 12685058205) (lf 1080973869248512072) (lf 12685058205) (lf 12685058205)) (lf 1908841) (lf 10939924496))) (node (node (node (lf 110511187370119) (lf 11677319203) (lf 110511187370119) (lf 110511187370119)) (node (lf 7315234859) (lf 8264925058224903012382) (lf 7315234859) (lf 7315234859)) (node (lf 1044953874296258696) (lf 9445777875628221857800) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 1103514964915290292)) (node (node (lf 1187857) (lf 684626316519211024) (lf 1187857) (lf 1187857)) (node (lf 16308936883) (lf 15033172008) (lf 16308936883) (lf 16308936883)) (node (lf 1108007568621060246) (lf 140748495257636) (lf 1108007568621060246) (lf 1108007568621060246)) (lf 3408159)) (node (node (lf 10671562903) (lf 702645113075236888) (lf 10671562903) (lf 10671562903)) (node (lf 9076653868811560468630) (lf 131953073193006) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 106994141370981130044981282) (lf 9003083055948826001446) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3490139)) (node (node (lf 303139) (lf 711654508132024348) (lf 303139) (lf 303139)) (node (lf 12819292335) (lf 16107044940) (lf 12819292335) (lf 12819292335)) (lf 16040943819) (lf 89620399226904))))) (node (node (node (node (node (lf 1138821) (lf 783712101566103580) (lf 1138821) (lf 1138821)) (node (lf 1368227) (lf 783712100156768284) (lf 1368227) (lf 1368227)) (node (lf 141300197744825) (lf 131956428636256) (lf 141300197744825) (lf 141300197744825)) (lf 68727060930605)) (node (node (lf 684626317392527492) (lf 954862087988478004) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 90673421238057828838834188) (lf 8264952079822667284510) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 128656485138570) (lf 9002677717688710758412) (lf 128656485138570) (lf 128656485138570)) (lf 1684411689229664310)) (node (node (lf 1224988445433233416) (lf 6641530507245635469328) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 1482805) (lf 6641611587432091074604) (lf 1482805) (lf 1482805)) (node (lf 53332287332425) (lf 130853024677926) (lf 53332287332425) (lf 53332287332425)) (lf 3178789)) (node (node (lf 10671546515) (lf 8855148807692109463576) (lf 10671546515) (lf 10671546515)) (node (lf 35737953558569) (lf 8265006135112823734324) (lf 35737953558569) (lf 35737953558569)) (node (lf 1876131) (lf 118759604551736) (lf 1876131) (lf 1876131)) (lf 3440993))) (node (node (node (lf 2483101701) (lf 85770229014556) (lf 2483101701) (lf 2483101701)) (node (lf 88859811084653856798556166) (lf 6715398554930970476572) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 46734412161093) (lf 9002686722688942260232) (lf 46734412161093) (lf 46734412161093)) (lf 909419)) (node (node (lf 42334217674763) (lf 109964249628744) (lf 42334217674763) (lf 42334217674763)) (node (lf 3154436111) (lf 86869740716062) (lf 3154436111) (lf 3154436111)) (node (lf 14295916691) (lf 130851414065166) (lf 14295916691) (lf 14295916691)) (lf 8658067553)) (node (node (lf 14161207443) (lf 79169937801232) (lf 14161207443) (lf 14161207443)) (node (lf 134702322573477) (lf 100067101294636) (lf 134702322573477) (lf 134702322573477)) (node (lf 1008925627771322520) (lf 1622086) (lf 1008925627771322520) (lf 1008925627771322520)) (lf 3424567)) (node (node (lf 48932092846101) (lf 6641611576436974796824) (lf 48932092846101) (lf 48932092846101)) (node (lf 105565532897432) (lf 864791189114060854) (lf 105565532897432) (lf 105565532897432)) (node (lf 15906709733) (lf 9445705851019532632132) (lf 15906709733) (lf 15906709733)) (lf 3211639))) (node (node (node (lf 2617319431) (lf 107213926793256) (lf 2617319431) (lf 2617319431)) (node (lf 7046766631) (lf 109961632350236) (lf 7046766631) (lf 7046766631)) (node (lf 1035937878814244998) (lf 9002749773083725561864) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 8657969257)) (node (node (lf 702640716170477700) (lf 14228414548) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 3154485289) (lf 1008901980485435432) (lf 3154485289) (lf 3154485289)) (node (lf 134704738771155) (lf 118757188632596) (lf 134704738771155) (lf 134704738771155)) (lf 3293443)) (node (node (lf 86321931657349) (lf 7822230214356251344912) (lf 86321931657349) (lf 86321931657349)) (node (lf 31339772796951) (lf 11543740460) (lf 31339772796951) (lf 31339772796951)) (node (lf 6241820749) (lf 140753058660456) (lf 6241820749) (lf 6241820749)) (lf 3375433)) (node (node (lf 972878684850667668) (lf 8855256894083166552088) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 8389140541) (lf 105561438388288) (lf 8389140541) (lf 8389140541)) (node (lf 6912794663) (lf 140753327095916) (lf 6912794663) (lf 6912794663)) (lf 3441023))) (node (node (node (lf 13356032135) (lf 11543085091) (lf 13356032135) (lf 13356032135)) (node (lf 3154485291) (lf 86869740421150) (lf 3154485291) (lf 3154485291)) (node (lf 128107668906183) (lf 108860778528776) (lf 128107668906183) (lf 128107668906183)) (lf 16309182643)) (node (node (lf 87420906365063) (lf 5756068777307456864272) (lf 87420906365063) (lf 87420906365063)) (node (lf 4362412049) (lf 109956263641128) (lf 4362412049) (lf 4362412049)) (node (lf 14564352199) (lf 118757322850326) (lf 14564352199) (lf 14564352199)) (lf 3277079)) (node (node (lf 1237015) (lf 131951059927056) (lf 1237015) (lf 1237015)) (node (lf 135802102669463) (lf 109962840309806) (lf 135802102669463) (lf 135802102669463)) (node (lf 1585337444088905816) (lf 9003074047650059616292) (lf 1585337444088905816) (lf 1585337444088905816)) (lf 3375445)) (node (node (lf 1288063580368977934) (lf 8855446045267516456984) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 4362592287) (lf 123158724870216) (lf 4362592287) (lf 4362592287)) (lf 132506789404873) (lf 702645109250031640)))) (node (node (node (node (lf 1138823) (lf 864776894858919964) (lf 1138823) (lf 1138823)) (node (lf 29140078370853) (lf 900805692213231644) (lf 29140078370853) (lf 29140078370853)) (node (lf 1153027620231151800) (lf 76974940848136) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 110016382146554406048989228)) (node (node (lf 900803498022609030) (lf 878307492667850806) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 130304812884133) (lf 100066161770526) (lf 130304812884133) (lf 130304812884133)) (node (lf 12249052438445024641036) (lf 129751768203276) (lf 12249052438445024641036) (lf 12249052438445024641036)) (lf 70926889558125)) (node (node (lf 9731948684) (lf 702640715028725776) (lf 9731948684) (lf 9731948684)) (node (lf 64324987412501) (lf 7822203208151649861676) (lf 64324987412501) (lf 64324987412501)) (node (lf 1549287205720621080) (lf 1507384) (lf 1549287205720621080) (lf 1549287205720621080)) (lf 3309863)) (node (node (lf 12282224791) (lf 819738698689347608) (lf 12282224791) (lf 12282224791)) (node (lf 35737953542169) (lf 954862082686812212) (lf 35737953542169) (lf 35737953542169)) (node (lf 1892515) (lf 140749837434936) (lf 1892515) (lf 1892515)) (lf 3195235))) (node (node (node (lf 4630683653) (lf 878297595452440606) (lf 4630683653) (lf 4630683653)) (node (lf 127005338427527) (lf 95667980976156) (lf 127005338427527) (lf 127005338427527)) (node (lf 97926681115941660810297348) (lf 107761266884616) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 132507192058031)) (node (node (lf 24740957888517) (lf 109964250021960) (lf 24740957888517) (lf 24740957888517)) (node (lf 96218744414351) (lf 1080950780309930014) (lf 96218744414351) (lf 96218744414351)) (node (lf 1744981) (lf 101164599672846) (lf 1744981) (lf 1744981)) (lf 8657838145)) (node (node (lf 46731190509587) (lf 6641602564839673528336) (lf 46731190509587) (lf 46731190509587)) (node (lf 101716973625493) (lf 8265006130714777223212) (lf 101716973625493) (lf 101716973625493)) (node (lf 190221686292554) (lf 1769560) (lf 190221686292554) (lf 190221686292554)) (lf 3440955)) (node (node (lf 10330573028832560988168) (lf 7822203197156533583896) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1414164371881738282) (lf 8265042165009354391606) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 16443613413) (lf 134153707094086) (lf 16443613413) (lf 16443613413)) (lf 3187075))) (node (node (node (lf 4764852231) (lf 13086851112) (lf 4764852231) (lf 4764852231)) (node (lf 3825541157) (lf 116558702215196) (lf 3825541157) (lf 3825541157)) (node (lf 40136939708425) (lf 7969741112153366380552) (lf 40136939708425) (lf 40136939708425)) (lf 141303419363561)) (node (node (lf 774704907479523460) (lf 116556554731587) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 4362461225) (lf 954862082686615592) (lf 4362461225) (lf 4362461225)) (node (lf 134705007239381) (lf 7305658332095684329492) (lf 134705007239381) (lf 134705007239381)) (lf 3514795)) (node (node (lf 117108257235077) (lf 864770298393133072) (lf 117108257235077) (lf 117108257235077)) (node (lf 65424767508503) (lf 810743598760230958) (lf 65424767508503) (lf 65424767508503)) (node (lf 6241755165) (lf 6789149506826970382372) (lf 6241755165) (lf 6241755165)) (lf 3391821)) (node (node (lf 1286173) (lf 8265006119719660945432) (lf 1286173) (lf 1286173)) (node (lf 4094009373) (lf 954868682440998976) (lf 4094009373) (lf 4094009373)) (node (lf 15638257831) (lf 9003083094431732973676) (lf 15638257831) (lf 15638257831)) (lf 734173610343907344))) (node (node (node (lf 40133852274697) (lf 94568939749420) (lf 40133852274697) (lf 40133852274697)) (node (lf 15772000427) (lf 8264916051025648255006) (lf 15772000427) (lf 15772000427)) (node (lf 119310502109321) (lf 127552476479496) (lf 119310502109321) (lf 119310502109321)) (lf 68727329300533)) (node (node (lf 96217938911367) (lf 6420151563962208682000) (lf 96217938911367) (lf 96217938911367)) (node (lf 11216124835161132335120) (lf 131948912148520) (lf 11216124835161132335120) (lf 11216124835161132335120)) (node (lf 16577667271) (lf 101166076067876) (lf 16577667271) (lf 16577667271)) (lf 3375389)) (node (node (lf 30238650327047) (lf 6346382606463792283672) (lf 30238650327047) (lf 30238650327047)) (node (lf 135802505322647) (lf 8265096203806836424750) (lf 135802505322647) (lf 135802505322647)) (node (lf 141302345474265) (lf 8560118003799113007142) (lf 141302345474265) (lf 141302345474265)) (lf 3211609)) (node (node (lf 1288063580368977934) (lf 1080947481775046680) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 516151) (lf 13422788680) (lf 516151) (lf 516151)) (lf 128108541542600) (lf 89620398833688)))) (node (node (node (node (lf 1204363) (lf 954852741669879836) (lf 1204363) (lf 1204363)) (node (lf 125906229502117) (lf 1080949679992406044) (lf 125906229502117) (lf 125906229502117)) (node (lf 565315) (lf 6124958618387998687240) (lf 565315) (lf 565315)) (lf 1080994218402152620)) (node (node (lf 11476770955) (lf 13087719478) (lf 11476770955) (lf 11476770955)) (node (lf 1062944631225090188) (lf 105563719991326) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 7449665551) (lf 118756651761676) (lf 7449665551) (lf 7449665551)) (lf 14020102025498287898684)) (node (node (lf 1543675923) (lf 711647911062257680) (lf 1543675923) (lf 1543675923)) (node (lf 64324987297813) (lf 7084360466799689891884) (lf 64324987297813) (lf 64324987297813)) (node (lf 14564368537) (lf 130854232637496) (lf 14564368537) (lf 14564368537)) (lf 3457327)) (node (node (lf 13745439023113) (lf 10200875032) (lf 13745439023113) (lf 13745439023113)) (node (lf 106115288719541) (lf 98964368621620) (lf 106115288719541) (lf 106115288719541)) (node (lf 1990851) (lf 7969885260326791331908) (lf 1990851) (lf 1990851)) (lf 3211625))) (node (node (node (lf 11074084997) (lf 89620801486878) (lf 11074084997) (lf 11074084997)) (node (lf 1035927981061849222) (lf 810733703155580956) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1026930679425286276) (lf 127552476479496) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 131957436235950)) (node (node (lf 86321394720907) (lf 123158389325900) (lf 86321394720907) (lf 86321394720907)) (node (lf 131403384938639) (lf 864785690750451752) (lf 131403384938639) (lf 131403384938639)) (node (lf 64327403610181) (lf 127552879132686) (lf 64327403610181) (lf 64327403610181)) (lf 141303419248833)) (node (node (lf 46731190509573) (lf 94567664025616) (lf 46731190509573) (lf 46731190509573)) (node (lf 134702322458773) (lf 1008900880974053420) (lf 134702322458773) (lf 134702322458773)) (node (lf 1827027) (lf 1998964) (lf 1827027) (lf 1827027)) (lf 3408193)) (node (node (lf 101715094462601) (lf 783709906368053272) (lf 101715094462601) (lf 101715094462601)) (node (lf 1564851) (lf 123157516910646) (lf 1564851) (lf 1564851)) (node (lf 16443547813) (lf 9003083073541012045894) (lf 16443547813) (lf 16443547813)) (lf 3416479))) (node (node (node (lf 10134560903) (lf 10939760680) (lf 10134560903) (lf 10134560903)) (node (lf 57728185999397) (lf 10469998620) (lf 57728185999397) (lf 57728185999397)) (node (lf 57730333745221) (lf 9445480638052814864392) (lf 57730333745221) (lf 57730333745221)) (lf 140753663541480)) (node (node (lf 3154255887) (lf 15033983072) (lf 3154255887) (lf 3154255887)) (node (lf 7583834159) (lf 1008906378532012072) (lf 7583834159) (lf 7583834159)) (node (lf 121510330671253) (lf 9445795896623801139220) (lf 121510330671253) (lf 121510330671253)) (lf 3326217)) (node (node (lf 117110136348821) (lf 864770301614358544) (lf 117110136348821) (lf 117110136348821)) (node (lf 93696104730989123407855654) (lf 100067235512366) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14832803997) (lf 8781397866791225835556) (lf 14832803997) (lf 14832803997)) (lf 3539277)) (node (node (lf 103914386137229) (lf 8265042148516679974936) (lf 103914386137229) (lf 103914386137229)) (node (lf 12953559213) (lf 131954281152576) (lf 12953559213) (lf 12953559213)) (lf 16577781959) (lf 783715955024183312))) (node (node (node (lf 79791760605869319544422404) (lf 819750793317302307) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 8633859947400709554314) (lf 7084333437505344225310) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 972888033719779464) (lf 140746616209416) (lf 972888033719779464) (lf 972888033719779464)) (lf 134706416615604)) (node (node (lf 783713206245908618) (lf 7822104113566684741648) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 92487031301390908245950482) (lf 1080980466318344232) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 16577519767) (lf 127554355527716) (lf 16577519767) (lf 16577519767)) (lf 3490077)) (node (node (lf 10268893331) (lf 8264843990133075312664) (lf 10268893331) (lf 10268893331)) (node (lf 9076653869361651925142) (lf 8855446057362144362542) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 140752589668572) (lf 9003056034351061729318) (lf 140752589668572) (lf 140752589668572)) (lf 3391835)) (node (node (lf 122058542669974) (lf 6420178592157042720796) (lf 122058542669974) (lf 122058542669974)) (node (lf 12953575607) (lf 1080987063388209228) (lf 12953575607) (lf 12953575607)) (lf 16040960235) (lf 10939990040)))) (node (node (node (node (lf 1597587) (lf 10469269532) (lf 1597587) (lf 1597587)) (node (lf 1026919682161262724) (lf 7084324429206577840156) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1614019) (lf 81372987424776) (lf 1614019) (lf 1614019)) (lf 1957999)) (node (node (lf 909820592747806859) (lf 12886237248) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 1433647) (lf 109961766567966) (lf 1433647) (lf 1433647)) (node (lf 1504262753647902734) (lf 91268994875406) (lf 1504262753647902734) (lf 1504262753647902734)) (lf 210015311740990)) (node (node (lf 10134659219) (lf 774698303698042896) (lf 10134659219) (lf 10134659219)) (node (lf 93091568025198314593222676) (lf 8855247897879028072492) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 123709622493385) (lf 1605700) (lf 123709622493385) (lf 123709622493385)) (lf 3391797)) (node (node (lf 48929945346057) (lf 774702703892070424) (lf 48929945346057) (lf 48929945346057)) (node (lf 864792845495992472) (lf 1008905280899776564) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 7047258149) (lf 129755526299716) (lf 7047258149) (lf 7047258149)) (lf 3309933))) (node (node (node (lf 13221601413) (lf 10603749406) (lf 13221601413) (lf 13221601413)) (node (lf 22542605918217) (lf 7822284264148849655836) (lf 22542605918217) (lf 22542605918217)) (node (lf 12027736542807803314182) (lf 6789140484234552836104) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 7584211053)) (node (node (lf 95117487743109) (lf 1597516) (lf 95117487743109) (lf 95117487743109)) (node (lf 1071952929991475342) (lf 11543085096) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 102762974726248130400632900) (lf 90169885884436) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 141303352131776)) (node (node (lf 99516071190675) (lf 95667175669776) (lf 99516071190675) (lf 99516071190675)) (node (lf 9002839869819446395028) (lf 8855446056262632734764) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6510321749) (lf 129756868477016) (lf 6510321749) (lf 6510321749)) (lf 3195205)) (node (node (lf 119309428007061) (lf 98966247473176) (lf 119309428007061) (lf 119309428007061)) (node (lf 1548349) (lf 109964048269376) (lf 1548349) (lf 1548349)) (node (lf 7047274535) (lf 129757942218856) (lf 7047274535) (lf 7047274535)) (lf 3539325))) (node (node (node (lf 11208351879) (lf 107213927055404) (lf 11208351879) (lf 11208351879)) (node (lf 7046766601) (lf 86866519195678) (lf 7046766601) (lf 7046766601)) (node (lf 12101460469257547055112) (lf 7305793433487435923464) (lf 12101460469257547055112) (lf 12101460469257547055112)) (lf 7986896979)) (node (node (lf 3154370575) (lf 131954482577520) (lf 3154370575) (lf 3154370575)) (node (lf 7583670313) (lf 1008911876090232872) (lf 7583670313) (lf 7583670313)) (node (lf 9003002018649834406036) (lf 118757322850326) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3408145)) (node (node (lf 7822230220957885309074) (lf 79173159321616) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 105015777091751) (lf 8265006131814288850990) (lf 105015777091751) (lf 105015777091751)) (node (lf 1826975) (lf 8707691955289546227748) (lf 1826975) (lf 1826975)) (lf 3162451)) (node (node (lf 120958896808084) (lf 10201169944) (lf 120958896808084) (lf 120958896808084)) (node (lf 12684992669) (lf 13422395464) (lf 12684992669) (lf 12684992669)) (lf 62129453998121) (lf 9664225296))) (node (node (node (lf 84122371432581) (lf 11678277678) (lf 84122371432581) (lf 84122371432581)) (node (lf 3020201997) (lf 95668115193886) (lf 3020201997) (lf 3020201997)) (node (lf 1044953874296242312) (lf 9003074032256896827400) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 134705476960436)) (node (node (lf 9346855575561) (lf 5829873768000938803216) (lf 9346855575561) (lf 9346855575561)) (node (lf 12282388627) (lf 123153624596520) (lf 12282388627) (lf 12282388627)) (node (lf 1108004269683425430) (lf 101166210285606) (lf 1108004269683425430) (lf 1108004269683425430)) (lf 3440927)) (node (node (lf 100615582834823) (lf 711652306692849688) (lf 100615582834823) (lf 100615582834823)) (node (lf 1515577) (lf 11677958190) (lf 1515577) (lf 1515577)) (node (lf 1892581) (lf 107764488110136) (lf 1892581) (lf 1892581)) (lf 3539291)) (node (node (lf 319523) (lf 7822131141761518780444) (lf 319523) (lf 319523)) (node (lf 12819292319) (lf 1015884) (lf 12819292319) (lf 12819292319)) (lf 1071986469458493610) (lf 83571205759000))))))
set_option maxRecDepth 524288 in
private def p27371 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x17dc30a46878dae1e6c2f144c9899214ea223c42100b6111a2fac50713c900062e085f50d0e1e9c3d587b10e661e3c374857d000205c278fc2830b46122c78f42f183fe0bc2796c1bd006a0232782c5ab09a63c12395c7c30e560eba795c3db06813ca621085cd08d6111a793c2071c91139601a808689c3138429984e48e870f5c1494439883e10e236dc6db0e853c962ab81dc9d57172c2f6470d87760aea178c22705e23aac3864f2387ee0dcc1d9840a869711c478a4229869608a2790c41f007e10da191c32b06460ef278fc5f50c1d3c762d584769e070d741de47459e061d1278dc18303953c6610382369e2f17342318f158b5617ba789c365046d3c463258e669e0b107c7824f0f9dfe1852786c6f10df93c2e0eb81629e0b010c7824f0983fe171c1144f078b9e3a0a782c46d08713c0e3c0870e89db164431c44e989da13a429d4f018552089a77fc5910ce91406310896689ff13fc29b85009dfb010c0e14e6580ce399277dc517094a13f2217c4b9085d37ee20f8dfa8dab1e0436a437b8372015c046437986f20edc1bd4ef98066042476441fd8b5217ba016c1fd00591ea633a82fd0c391b6e3d486da9def002400281928dcf1e843734ef588e6023a1a1c061088d0cfe1a183b3067d3bce2a98ef18ab615ca724c0671c913bbe0be855f09f93bb60a5855709bd3bae1e383c107862c8a774c6af0d522bfa688cee9198206946884ee9834606a46634ee7871a3b82772cee51dce33dc12a8d129dcf09641308cee9dcb30dc616825718510c5e6a68cfd062e3332771c205007a0862770c9bf07262e2276fcedf198e34440cc8cde9dbf3b7c66081a119753b7e0d3819b19b53b7608f815a8cff19c452746798aa6147c2b9461d8cfe160c33c46198c3a160430c47158f4a1c5276dc6bb0af1132e265853a8c6717dc3194ed9812a031276bc6610ced3b5633085b50ced3b4e1d88ed18aba07e211cc3ff080208e2767c3fd06e53b362bf85810c651e6e399879a9d9717dc30d4ec9812a03223dac2f5075e1ed43d94ec3828a3b0a763c2070bb208e2762c3f91ca515ee20f8553087515e62bd85310af11f1e3e387278f5a1c9a761c55703bd3b061b384fa9d7f15742b94ebd812a031a75dc09501e53ae6104826d00413ade1fc840a9d6b004c2cd4eb385f20ef2758c04302b91b4e10385d50b3518de31b86d29d5f175402c82349d5b178c11387958c6e1e52755c7af0e313aa6008801701e53a9e13582ba8ed31eb43b44ea5883e11bc01c84389d4717242f647b58f861caa365c7b50d961e142b3442d882e10b2750cea11a0a08ec67b4ea184a6091c676421183fa0842109c057011100b6188859f005a084a74fc59d08ae179274ecc8d0202328a74dc11f02b9033e2408541091d032e0658007019d37f61ff8dfc9d330fb40b581ea9d2f0fc406f81ec9d2b0f4430686969d271e243c587389d2314fc2838562882b10545e886a517a9105635686a9181105962b384bb03a1057e0af800902c9104e10280370b6e0cc410f4091882a0ec4209408f812200140474e8f808610d2746c5fd090d3a2e2b48e898d3e3a1e3e087828ddb1eb43764e858b5610ca741c20706c608da740c5a90bd939fe18083bc9cfb0be41ba4e7b9bae292c0568a228e531e843944e798b6210ca73bc5b1087539d613582928edf16e402284368e831e043a047098ede1ec43844e738b9a39ba738c1210779390e04e80f28df7390c37d4e6f8842111a736c2071cd939962108e648da31c142b486d10f1939b611b85cf0bb611ea72cce590df539ae30f82c09cd31b343804df98f0615a23aecdf90eb9399e2fb86309ccb176c2234e638bb208da730c2070471397e09281929cbb047c0c94e5b8aaa1bda72cc7c30f05395e0aa8145004139560a0814f0041394e13582c09bab155c6ea4e519c8a15a2727c2070bb608e2726c3d908211d663e187588dc71e843714e4b8cc219d2724c5db046d391e37887848d9b1b343ae4e459be21e12721c7c30f6539061ec81e08e7f0f5c710450f8a1e1cfc3d8876e9c7f1c843d686f29c7b05f40e547978e7e1ec43cb4e3b8e421eb43dc4e3984d60af22f9c57f0d1917c62f8857f0be538de2c585910c6138d62bf85810c6138ce36787bc9c6302843008e209c5f174434647a38d9a1e8a708c3cf1c2138b63e087b29c57188434d4e2987ae102a713c39d1bbd38961be82c587760b12711c20904160ef2710c26b0531387e02a808b000e03ca70ec05d01e5386e70384049c331cdc378c7b70de1385e07781f88e3f1edc38f4e158846109429d4e13825619ac26f4e118aa2181c34b4e0f85f2383613583db0779382e2a881d09c1304ac0d54e079be21cda702c3dd0292077a701c3db053138060f081dd07ba05826ffc5510d2937f60bd81f69bf716d421c47078e0e18de3d7870c8c6b18d42c4863681f303546f540f781ee003c07c473b8da21cea6fcc7a50f911c5e3d287169bef0fe435d4df5823e00826f9c4a509bd37c63db87b49bdf1cd46f6c7c30df537ae3108de987ea379e34f8de583da378e3e587038f161c0a3e0c7c30f81378605082989bbf0f542054ddd84d6376e1ed82948def0f7c0f046cf8d9e1bda6ecc6f10f6e1b7a6ebcdd7167202ac49b4dd7815202cc4ae4dd58296077a6e9c545078a07426e8c3e703d5) (ReplayFast.packedGroup 6 0xf347e68694a00b1c9c37f50038a3615e2800c5b5086d3ffe2ea82329ff30f7c7fc44a7894e04a27fec22b01d20aea7fdc6210d3d3fe62aa8f9e9fef03040ed82990526051c7f84ff581be07ba7f9c2931fe316cc10f4fef87a6154430086969fdb0f5c7e04feb894a13ea7f4c66b06790d5e11283569fcf03040ed47238aa21c8a7f2c55b0a3615d27f1c48109393f8602f80209f2b160c7ca4fdf80aa03ea199c3330c393f760328e5c9fb739a424e4dfd8aba37f27dbc4011f6d3f661fa8de50d393f5e2408fca8e470bd41e6867102720c7439187210d9e1ee40ea86990142180414c4fd58c561a7a7e9c7c10d393f4609881d09f9f169c30a85890bd53f3671d831c9f971a7c3ae849c9f930d041dd82949f8f1eec3a98491890212427e2c15703bd1cce39987ca9f871d843e54fc187f210427dfc3f90581131e263853a9f7b1554746430d861a0a1a7d8c55b1f613eee7d5848e9f730f242a380b3027207527dbc0eb1da13ed62a985749f6712447d581d49f63144c2ba4faf81d60b027d6c5cf04653eae3a986f49f5300dc0464fa78bae111a7d2c7330f79086e2db821a9f47121c29d4fa18f761d4c2484f9f818207827cec6f10dd53e6e149826f0c293e6602187929f2f16bc33b8f958b2218527c9c3f7072e377a26ac4d50c393e4602082189f1f059c34083769f1b1b3424d4f8b8b5a086a7c4c5551c813e1e2aa81e09f0b0fdc1cd840e9f0716b47c0c0370439076601d816303b214ea6fac05d1be9048609083048bf7017c2fd4f7f8abe07da7bac0611e611c3e01d8f0b02c6388c3c546d587b2102a2dcc5b91ee901d638784490daa01d27bec55f03f13dee002821e9e1700ec7854e8380c63a0a7bcc0410b6e0cdc10f4f77807e10d2343c5b9008a10ea2dec3f71c4d009e2de8455004e167c3434f75808a10e2343c68700e913ae27584e70a75134e2698e8e9eb701147ad44d9808613623d3c7530ec9170e2e187a69ee70cbc10f4f7180ca39ca7b7c5cd06851b662ed8234816b1b0c36c80b4842706e41094f6d88e600dc1bd47758ed21dd27b5c5b7043d3da617c83fd06ed3d9e26d8f658a6213f27b1c57f1cdd3d861ed8e209d3f05dc0944795848e3c7c3ca8e9e9ebf14dc2b94f5d810a2ba27adc5cf0b5a3c6411a821f056a08727acc5b9043d3d5e1eb840b1eab0ee414c4f538b7208722f0c59d0bc13d4602b81b7010d3d3e01b82189e53016c7944f4d8b7e09340ff4025808e093401245fb856e175473044ad895a199409444c989a21322146c39b081509de14685fb04ed3d2e1fb840c8e3b0a1c38a871c9e930be419c4f478bb208d27a2c2730b351e5e2c4861484ef025c13b45e1805e1e5c2f04f4387f61042751ce351d453c462e48f109e83169c2f6422980a208a279fc55309b93c7e15381fe9e131ca40014ee78b9617ba756c5c90bdd3a361ec81de9c4b0fec0f94e1785f604a21a5c5cb06951df63be8d5d048e353a6fdc5390ae51f0e2ae81f489b313646fd47b780721ec62d584368f5f0ff471247ad951e0e0c54447a581323a323a2c7451e111e8613d83090e351e4e2d884368f230ff41ba478b816e00823c4c6b701211e063e28df11c211dfe2aa81dc8efb09741218d548dc71b8c00141658a8a05923bdc5bf1d591de631f8f1e887f100c7734227883210fa0ffc1ff044d1cf62008e16805f115c01747058e7a1c1237cc73d0df11d863c587608edb1e2c3c447558f161db2399c78b0ea91b1639986c48d931ccc364472f8f021cba363c7810d8d1dc63c087708ea71e943a9474b8f4a1d2a370c7a50dc11c863d687208e271eb4389475f8f6e1d7a38dc7b70e351d3e3db874e8ec71f0c3b1472d8f421cb217bc7b105ed1cc63d787308d871ebc361457d8f2615f23bbc7910af914be3bf852e8eeb1de429747658ef614ba3b1c7750a5d1d863be852e8ebf1ddc29744a38eca128a398c75f09451cbe3b184a28e5b1d8425143af8e5e0eba38ec731075d1c6e39683ae85ef1c6c17b46c58e3a0bda001c6c500051b0e36180028d8f1b1c00146c98d92000a79ec5551d7d3cee2898ef29deb070477a4f0980a63c221a1c421068508e610382389d1b108c746402d84ae00b2747c41f1d1d3ce61fc8e289cf3107c73c4e77883e39da742c41f1d0909de1048276846b081c11a4233840e08ca243c423090d08861028220843f081410f421b840a086a10ec205043908c61038230886b107c21a443b883e10ea182c20b0609086610282189bff0f4c6ff4437883e10da219c41f08650dc603183709e0f018c7834e4f80ce393a3b7c41f0edd3cde1d283d5074d3cd625284f89c9305cc010429d88ae392214bc297076a0a72799c12b038d10be2eb8e6e805f00bc21740c5802e0312756c2471d593cc62e98e6e9d5f021c01c84749c1f16c479042b587fa383a11bc059040e3abc2ea82b1056a08da797c05909ad1c4639987108453092c1144f138a6613e211bc2371e030d6c1de4ead83fe0aa43208eac8bc71e542f1446f807211bc1bd4e63813a03d2724c02f1d3e1e5c21747ab810e001c07a4371840e0dc473146e9840e0d942ec823289af081c374442f882e167421744cb89ae132a114c1ff0b7e08a23c7c5af1c9501de103878e804b00940d280768f4f07fc780479b9cca0de23c7c3631c911ba62ec8f128daf)) (q (ReplayFast.packedGroup 6 0x45de2008e0ca1c3184c870517581860a4a8b9cbe70a1630028b8c16706f945be82a8e4f0462018c27f516d87c60e242025115825644528b5c3c70d2945a64f4839315f9459e1cc90aca2cb3c348584d159a2a33bc1428c8aa2c70f14858516185ce2bf28afc05500ba07128aecded22b70f9c87c5159a1da1f328abc181088613fa8aacde303d53e3e34e8f8f03d544661059118a2970fa48a54e6ba08639ac0f65153891635fa8a8ce332165453e6f886f10aa242cc34b80a1229b18047b0514b8f661efc86190ec9c9305e4724514980aa022a37dc6fb0d31451e0b984a6a28b07340e3805701153bb628b84a51dd9450e2a88696a283152489fcdf10d2d44f617d8e0ca26f15441e9913703a144ee28e81caa24303bc8905139a04a3e9487751379c6637fa89acafd070e2eda899c2151d7944060fc8095220144c633a833ca25f19d419f512d867e3d4c270512b9bde07b2877c54d0c1a43ba894c18d03ed449e2fb8294a24b0eec1da8f44a2470eec1da833aa24303b4010511f827e008217ec2fd0cd1447619d833d0082087288dc607166d29262a685511491446617d8020a22f0f6c7068e2305fa166a88ac66b0681444e15e910f0581444601f847ea21b077c88681e09e8b388c7a283bca21f017c78c510d80760322885c1e103be00ec764510985fa0ef2883c0d303d90a6e14d8340a20b0ef4711826f0b3543d61ed90f4a20701b44f4510183ee07e402e80f4a1ff00fc21d50fd85ce0b5456350fb80b208c287cc0d503d943de10a8296a1eb0a54879c321077943c617382ed15f543262ab90c8a1df02b424850ed8e761012875c3e703d943a637890b0a1cf05ac0f350e582ce071a7e2c3dd1f8940e6302903885370eec14d50e387ba077a870c3db042e09ac14a50df8c5a18bc2cd5017a17e405a3cac5bf0f29435635590d4a10f0f1c8435089879e422286ec5b50865404e1f990128473019c11c505f894a417a7e8c3cb1fa1009622e8024804f09640134f1f809a3c7a397c41d0e5d1cc620e87308e5b107439644a3883a128a362c2030d890bde10182f6a1170f3c84550b387a642ca80cc549203140a61e890289f3f0f7c7cf4fc58aae3f1286dc5ad043d43661fd8ed0a1af0f646ea42218b6608827a9c0451ea543461fa8ded0f82434286ad0151d0e15a2869c3fb20e9434634e81eb0d02059c27e50cf8a8215a2845c54f211543362a784051c32422a865c76f1c1e0a4a864c1df03c2025472b50c782aa078a34ec3f50d393fa61e985510de237c40e88fe91bfd43162a4813307a60742861cded0f8207ac1a7869ca163153c85850c18d5e159a85fc0c1207d42f61dc83b1052942ee1ee8dd48277024c014813aa173157435b8576a16f159c85ace870d393f8615e82c1012a3f82859c55103a542c605581d2844300f414882208473176c2af823903ed3d360238f4c982f16cc147821c982b305c11d8c149e1f2b2c16a8ae29d6b16bc78745e3800a39ba0ffc5e303fd1dee02e80fa8423167422b877a806300c42d28210920f005475a48f1a16223c40998906a16304e409a88e6a15f1ac47288696a12700f4849509f8b4e427a086c0fb021942b60c181c6a15706cc04350938b660a4410e47b788e21eda7a8c1b721263d42854c06306c608c2853c00501f5429602f80faa14715441e986969baf37bc20246d980ce1b62371cdd7121904ee371813aa14316142c9861aa13f19442f6509d8b4e17ba493c901124e02cc48f509b88e617ba84cc183039101262e785ec804f012401346d38bee1b4a84bc215052542562c4861a956b1aa45d2479f86222ad23a0c605157110b63cf87410859424e1b18ef6a123173c11a508f878a42361f38404a11702cc0e950898a8202cc0e98fab20f5421e35a85431c361a5a842c209040e0aea841c5451fa106360c3818d004142062a2875ea0ff13fc28184a50a4d41f613882c0a0f71504248507987fe157c0c781f68cf7162c2bf867a82f70ffc0bd81f2a0ef157c0be81f4a0eb157c0be81f6a0e7391c2b350698a8a41a4838ce470ad141be2f3844108e941b60f6906b9cb2159a82fc51720bd41a61e780a903a5419e2bf858920cb186c32950638bf2121a7d0c54d1f4240a2818c3f520611ea63d48338863f38ec18f467d8b2219f2161c0610a050afe16183b9057d40fe1ee903e9d2b15043658e94a0c303440f7505f82961372258c4b10ec541760c081caa0b71cec29750598aaa381282bc55b0a3615ca82ac5d90465414e2fd8110863b19c418e50518d460242827c13d209b12ac094504b87b20a32824c0350115103e1ea839d081d411e02f8230a08b188c821c3f50d3d4106390831aa07f05240ed4fe982563fa281ec3f91c4d40ee1e78fb90ce21be43df9028a073153434b503784560e9281ac665024140ce1ea8fc0a063378c0f74e6b81a239aa817c06304611c9638d872506a940b671d831a9f63154c7d84dcd8c6a3732815c2f5041e0c6a814c60d0a9a1a62813c7c11ff540962a68e94a04719c480350218ab615da80fc22b1d9d407630986110b35406e1f4869c851b0fdc1465019879a19c434a501787be03040ed813d028e01e475c8ff6a02302fc808501587ea3fea809c6230d3d404605c8020a01f0be419e500d8d02059c1bc435986b21f1c34e500b89021232804c2f5200f) (ReplayFast.packedGroup 6 0x417a93fc55703c149de93092770b3549d6061814703b50db61b69274a3a701548e980f2a3ab001c8ea527d800e0014079527b843e00442c18304a4f300dc0435277920e006c0785275824a49ce3328304a4c7035c931522b87360242894c55f225147761eb83f9245545861c68bd2a1e3458487850c78aae0f7c06190c6a2c347747f69160a4e3018c72f510787e6441a734ce691fc548b61fe922c999b04cc666526f99163b8c677526d878e1a5a7e6cfcd223549ae1508354a4d315fc923526784ce0f2438d526580d606ba931c62b1fc5446e1e686989813001c00b816097f737c481c4bf787b23d0a59fcb3f17f62d0c3048c08967f2cfc302911a967f2fdc59f5165a2ca43e28f2c01900264792930c019002603c292fc017002203d292ec601052d138e09584e28cc7198c33b5221879604c490c8fd09c7f0f4c910431d8796489c71f831c8ccf199c2558304a4b71a8c7f64def87ea37ba92cc30106e90c6e17a831aa4af0ff471c515987d24562181c3030779495600b8009018d494e00b80c6a4a337b43e08e6aa00f19c42a48135200d493e35c8feca49b0f3481c524ba44e38cc80c50ed87a643b2924c38f23763f42876c7c50f9a0c5487652478b0218e2922c62b0c422dda921c033018d49061fd904187ae10421d7d041075d46962a784909e170ffc8d240c580760314785523f8cc219ec34648b7916e1bca18ac3d3062948f61da840aa47700ec76c52398b6648ba91bc26b1c4248d614a9233807a436a918cded23d948be01b821ea45b37b43e08f8f077639aa915c26b1c621f1437e8e6aa45316a42f6858b0ced382e2d68296862b1bc46f88e0b062a37fa18ec1390639443e2e7910ea44f0f2c2a5813903a1489639b922387c61012718c3d30aa21bc46f88e309cd70fd47355221a35238cc81c521f8afe19da718d0b31c621a5a90ec3ef1ff5486e75e82929eb301147ac52198de61c8418c52178b5219da206c3f9081948563de86cf1fa1484e0048011010d312e2a883d3189642ca8cac299052a00f47b55161a32a458456352118032002c063520f884a107c26d51c7a38e1cd2906c3e91ff5482e75d806100aa11e2904c00502b9481e16082bd00be3aea902c00f000a0322901c18b0ddd430e1f790c30ddd48061fa81eaa3ff0fd486151ed87ea07b28f1d1e3006e0ce28b9d17313d118b631691eca3fb16a433a858b0bd937be2028def1d3147ee1ea8eb6a3f337b48fbc16703d12fde3068bf6a3eb110423e51f38b5a16a419f51f19f060cfa8f7c61f01a20afa8f6cafd05ba2d028f5c063057d47a606a8fd8a2b3456434f51e78412081c15e5005a00a0d526f2c3f51bc947960799084a3c70ce48e5821c83171f040c5861f2085062e1f68ded0f8207b41a880d10e56099416041858316061401051e1a3b6018c15d435187de1a741a881eaa3bf00ec01e833ea3bb477455d82e515f5477616e82eb167d476e16082bb23b3175478c51d7986e30ac1208c28a3ab001407a51d3800e021a8e8cc0b0d522f4a8e7c6610be619d245bc6ed035522d645a88b7004147363d986969f1f0fd46f687c11f1d472e19c85b70679447619d85b32239472601a815ca38f1f0434e51c580ba064a8e1c03f1db147067038dfea37f0fec0fc51a58abe063c0fd4ddf87f6377a628c3fb1c4d312e37c91a4987b312c61e825718a146f629884dca33b1bbc1f98ded220d462e8c5919d185946ee70c8404a37334bc69b84b71a3d3e767ce81b0a36b152c8da50f1a1e22b7c1758bd0a2fb4664019917ca36f152c1e291b5826607428d9c05500b20aea8d8c17f203d45a68b48bd2a1fb43f456f82d116bd46be2e88502a3470f6c19091a2a32310ec343803f052545d61ed821522e918c62c685930c61460e1ed82152305461e8c38bb6a313172c8c4868ca2c30b441758b768c5b4584316919107f22f4a8d5c6ef1bda43e229cc5390176027a8d4c3d32161467612f82451add46161e98e0aa2ab1ae4048498587ea4554821462da30a26148d491ab040e464413583db233a18b42c685d5227a3f84149832f03b546b678c8059220730cc706c1031945261688191a9073a46ac8c8826b18160f6c07e84110d4618b42ea822f0b9e3b148d680d115fa26140368e0c930b46bc4c2462d87b646448d48411072e46ac1358f192226005431686b8a20746448d591a9072e0e7413580fd15fa46c411785cf235a440c706cc371c1a094c1908c28a35b0f6c8cc91aca3633a0c88781f2a35f0fd40f686fd229e294a813c3ef204d379e1fa8de6a29f0f4c8a751ada12e021a8d5d1a9232238e41ed84110d7209ac32690f4a3533ce48c851a785f20dca8d2c7bf0d31468e14583bca343031c149519f83ee01740fc5191a3222de28cec3db02a6030c0ed519b810e466401a81daa33300cc04351978cea0cea8cac2d905a22bea8c9c057032546461688afca31f0eec14940d381a6304a77bcef700ae021a8c6d18d04aa0924676518d985608f4614518ba316092c1248c36a31734141308c2aa313160c2f65187871627a23d5c0550f55072609581c898af35cc62b82551ab546168b08bd2a30700cc1494de784d60aec71c80d10c3e379a8c0c0591e8d45fe16082bb0baa445e02c8f188c5b4384316862f222d45f600780c68bcb11242f2517b89761a528bcc32f0525))) (q (q (ReplayFast.packedGroup 6 0x20463028d328b4b34ec70a8ef0884734ec69688ad096e108c70a85850842003420f847708ea3e0c10f8825002a003400d8e5b1ff24b72211ce150842107c21185a508ea193c69a45a59a5a22b2211c4211a4e4bfc6968423084a454467985a5102215542ad853a8b4b16942108015001a107c00d847708ea1944699802b191a125c65181091d763cf406344b7896e4c0c696cd2d084610946a1856d0ade14ea6a1c42126124baa696d2ff084234b422591511a854c2e2268d30a61311242c685850bdd17ae2c685850bd54bd697a9184a56b4ad484553018402080c38d44b7a602235c25b91519c2a34ea25bd15125fe34bc25b88caa60f03548f65151915a4c0c28f9150a60b10040fb530391ae4c0645f92ff26021e143788df12166122c85153018aa215a27ddc0ab1f754bfe20f8d1e9c2b15bc2b68e14a5fb1bcc3b484c0a5f70f5420852f987d2101297bc58d0b0a17b297ace332145454620f84250aa6454426e92d78cd604ac89b5151883e109496b5111a2a2428a25bc4b7097244da780c033222117862dd84570bc10d7e1af8f00959f04d40988a12931b2b3c5048133131939b673683fd21214bce1ec8fc0a5e315742ba4ca5986a040c65252ef87a2181c2a18696a5d74bac69752eda5da330c25b8ccaa5db12ec25c8d2489bf137480084dea5d734c42288d26a5d3154c2b952e784a6093c6c452e595fa301c2ef8be69c370f4c70d90a2a5c7158435c52e183820232855c05721554b7e302860716714b760639059010d3dce08491989e3f3ba456f86a715c91e560208f728e0f4404952404d809a1e52018c5c704763c7c383803083ff091c02981fe98b7016462d50af8d5e406a62bc605215d0c961ec81da82430c9409041ff8b7e07fa624d1d704b2093467648b7826622dc8da477981aa4a62216c7370e721bc46f8876d02cb05946ff42498aba0fec0fb423d98ae092411e8c488057122c015842d0ef14b6e6778cff047e30b296cc3870712265296bc55309b54b561ec927ea5a7156c7f552d180b208d2904c01124114b3e3048ac0a2530fec89452cd82d60fb461f52cb8aaa078a6f9c5530a2637ca722c5510ac639146ff52c9a30a3c340f552c7873a4552962c3d705193dee1e581d083df0fd40f74233846608c42bf8f7aa28f05048a34a498a8629227eac3f31fa9420e1e590829fc3479c7f04ff787be3fda857c543215d2d461f78b50a5730f1495c4e899d12159a2fac50d0be9136619d84d906714b0e1e886949053150c2a28828a5830f3c0e952bf87620dda95ed14b204944fe1e3913ea577003c00280cca57346ec0e942fb827e0bea95bc5b508754ad671990249bc33fa485983bb1bc14ace3c28568a56348140f04c7986e213e22ffcd3104be30ca13ac2750bfd31a6022843498c7365c6318c6918f142d685a8568a55f0edc1d8833aa55b005c00480c8a557122c6464c4d84760944626511f840a447a899c3db052a44cc14c52a987d23a2a8efd1df1d79469e1dd82f92225454e22d8d9aa19b0f3c866512b884a165c2c6868d09f136ce21285970b1a1a342814da5878a074a6cbcd971b4a113c6d9511f84120a52634c44d18d1365e22a845b1b2d0bee25582fa943b447c50f82d51439447e1708a29859628a277fc183234d354e2d78eff0c35313e2d485ad06751d562d5843885371d5439c4045808a0a6a620cd53189e08ec6204d5384a209146a94d4f9a9e4232013cc331a62349c0138cf2922f244447f908b122d216e05589f48fab216c3eb82c90fa9216e17082d510b5425623481109d3f16cc7c042fb85f63a7a526c57f2129257e2a185450a822932267c5430a82257a263c4cf098d44161ed910494a3150c2a2853f14a1362e8a98d8aa1ff00ec88f50f38de2422a835cdab1b7211546364fc987b63f2272cc5b121fd1ea61ed87a89abb0edc1d883409aab00d41a04a8f952e2a3c5324d4f878a0f0c1e38a2481ff328c64680ff1865316e01b808a988739640f54c3fa0d607aa61ec0ad015227f2194c3e72255098619490f284ab071419781ca849709541258c3f0482096461e424b84aa09841258c3c987f30fc1268d4e84ab310c62d823d04aa30f262dcd6f047e316a621cd5d1aaa092462152a78b6a19d214dc3db007e010c14d52a5991a041461952a387760ed41a052a18a1214345f152958d0e0d02947c17d0a3a13ea553c5430a822a9a559c5430a822ffa48fc91f1565341e02d811085570aac1538d06956f1db42b44ab395664a3c94a8ab695672c2c56182dd1275247e559891ea53f162c2bf8674a32f08141059196a53b26242848aa8a32f16642c39196a53737c4812529987ce4a5e2b48e5903d92a3e1c38a8e905720e4415902510890d5e1f58356a52b0b1c165892497eb150c2a0853f17e94a4e2998128a5230f9c83651cb87260e244915131867a19848e59130923f247c49682db12412ace17082d505ce2aca49cc3c3078e24e27d0c60d07a23e8248fc2c9059e247a947c2d1058e24ca735c7c11bda09ac1fe8e6aa51b155c7cf528b802200140b15289853201047f8525d82724864913514387a61bc46f890b32286028492e5287a02638b481c52859c5a1a5a90ac551242a3842933c2f524cd4a0e7718f9103b53d361de835b057518de0a581e2804b3d3431b8024a50316dc33b505f8aae) (ReplayFast.packedGroup 6 0x34064802b010e3e4c2c2821f03fe163400d885520f203cc7628235046d032606485050bd61df2064c0f511ae217c99785690f061f047ea88830ff600ac135889701ea235c0ff858d259a21041fd9112803f03d446b802b01924ca47c980c11c8214c43be832502564cbc42f83d70842007c00a8db30226059c0c9806b07f612dc205837f0ac61e0c3c387c10dda06b4211477d8842141489540c981ea032446b46178d4e40922f5c58d0b2e1a342af8421003e00540c984fe8b471df41278253047635ba25bc3fb03fe163407582c11c4a0afc1da8e830815108e7ea87ea883f125c65140c990be2072015c02b214234ca015c02b10062162015c601005603d446b81ff0192195435184231a86141420f40c98bd600ae2c2800d00560874679402b819200ac0ff84b70b463704140862110c9168e25b802b0502190c43244b78b261614015861703fe371431088dc883f239445f8e9510d9032697b802b80564c342c281ff0b2612da015c0f511ae11240ff85930b0a1084006841f0036186c40a80c9105211dc282821d19e620bc423825118e630446308c710b4600aa417c0f510be235a414c00d00362054064801510063e0c0438cf3207e223240ac0f507b2235c2248803265620542398085241e20a43fd8509119520a62c985850c3607fc210841f1b3636ac6dd8dbd0b4600ac24b8c971df232d240ac00d0b0a087467980f511ae20542c68421002a107c23b81110a0a211c62682351e323adc157835e902b1a8c0ff85930b0a186c32a8c6a900707fc2c9858520c918c635c8410884b0fcc31580d71f95108e453885d0c1a22ba207c6cb0d2d03d698793110b1a108400f80150b2e109400d84230a6203d420783d71fda490420880fb01220fdc088868d0382064c281440f884616140ff85550b2618c207ac4230aaa006c00680c71006005400d8fed01ea103a401c1ff0b261614318c61b0caa18c440e47d187361e22211c4230fa21084693442383fe108c85c85930b0a005400d80fb1fda12da3f0c47301191f4665181ff092e34d2211c4230c63237435288e4896f186c32a4237989a33ca0ffc5930b1a18c40ff88d7096e08dc35b93388b3b4c4c45144b78c6207fc46b82370d6e164c2c684b71fda18e225bc2370b261614006801b019a186c25b863103fe235c35b93110122196477a92a50fc112de31881ff11ae1adc988858d0b0a044c84d8658881f3a743f04237914607fc46b9311262645420ffd32f03fe229430f92a91d1615a4414889b111e1e0c785875901a23f8a0ffc2370fc24cec1fc81ff046e187c00a801b081e1a8c25b80f310064d0413591da896f07fc20786310c9a4cec1fc8237001a006c25b83d90daa1674064832503764a9225bd30d081f4cec1fc81ff0b0a00347f6840f268507fe2c9858d0c7207fc1fd885f046e18c42c985850fa212dc32690410c3512de00d800d018e107c4278845096e20523e8c63103fe0fec11b801f001a006c1ec8bf70daa19342ce80c9221a0c94298855703f2058415983228b3b0fec2c2800d04d60a5487a821e83ff217c11b86310c76187c210841f0fa234ec68f8d2707b2193c9978803261634c4745859d07c20fd41f983ef081620bc0ff883304d60d7c680423790be187c9978237267620a4415c4010abe237a414d2a91d160fd441a42378b26163431c82370c62187c2c283f925e61934955880301d63df2401d32f105615a211bc61f265e4aa441485930b1a003400d8e8b07ea200c31c80eb021e044411b80cc905320a430f8e8b07ea0fcc447883510f203ac7855343843e2234679534187363ce2954c6af25514cfe1db8e26911f0fa41f7888ea67b14c42814f4b87aa3d2a841d31b21054cee2c9858d0c714ce69798638a50b03446f445a581d6169246fc0eb03f1230e9429042914b1abc35388a490e70ed41b182ba90bf1a9c472485990be237c43986091185213e20f88451185211e423884f1d2a2162955c3df0182076c14b87950da908de1eb8236908b347c9558d32846f3a9c11b8f38900721144015337875640e2874d071211520e61e7828303a520ae3c187850f8237c4821882a8fa320a4745856907560fd43c287d1100643a441c520f8aae483a985c421083e347c9858d26910b0f1445b4809901212dc4424845896e21127ced1b502663e7299ac6b522d54cce7498404a1e743cc3c25331810a0442446c855111a083c436532f8a861504461532d8aca391c841532b8b0a165c33b8fc50ce9330e2138cc2a653007c00683df01824a340b081daa64f4bb46634f4b872e3d2a992c44f186d4c8e6ac8245188d4c861ce8090a51f157c947531f810a073270cce1903a145b61e3916ca63b0be41cb83f706e54c6e723856aa6333f8c98bc7590ddd4c560b392db8d0213fa0f4cded03d146368c692da9d0f3a1c2b153138d522392988c579261f1a8c211c42311c94c36351881d903a239245cc55b09f1217e42f88b90c1a219242fc6050c0e217a984c55b09f53df61fd8f7ca6070ee41494ea787f23a9a97fc55d25d715542ba52dd8552220a70ac2810061366620090749b2f14c40ef4d2d9b2e114c22e84591b313196225845118c931ae35586a711bd22b622b8c6a904b3484694844f1869207625b88248b4b10040fc4423896e164c2c284230b4a155430a8815103a)) (q (ReplayFast.packedGroup 6 0xcae1f488210faa0f1487f837f080a1cd444386810ab6205c25290d110864414195832d1be5205e41083c5080a1cd46f6901d050a161c103800b003a1664105820502ba19d441d834124020ec48b88816910f208414290ff06fe1fdc86f83e9203a231a3eac82121fe0fa41bf87d490df19ac443486191624ad443047d581ea3f4c39a43e38cee056c6f98f350fca23342a58c4c850b322446385870b3219d43ea88211de60e641f1837f078a152c87f84050e6e1bc40e8812b222a21bc2c385990cea20843ea8ef3078a152c1bf90ff07320f8c20287370de2074409591152572146c102909b1c3612ec434828519e90f8e1f0907507c53bce64490ff1dfe2382644c51b1de51f562c385990faa19dc41088e121fe322489b812b1be63bfe463924b111132263ea85870b3219dc2ad800b1ed2154c3f58679086d1f5664483b120ea0f6c3ea820719120ec477f83db0a36156c2c785870016166410280190d1a415c79d85330cea13f4066833f0366044a19dc3db06753cd679a87e5226d445610582051e551f568f287d48677082c102833b25ae0ce2882c3e9220921be43782db10ad44161e2820b040a1544354909b222a3132644c20b040a322287fc6a911c1437e2a985131d7d432639a8ded0f82405a668c23b04a635da644c33902a2465a141c5190af10a066688c8f05060a04644500785ea401a850c5432669426e8e08404a03b0f148dd91b6a02f47b48f790429123156c27e43e387ce0f8c4184887825637ca40bd08d0e6a1cdc6f686f1236e3a64448480b840e08242008f448fe7142458c47e590161f943f9480b9016205c443464b8c960fe443f8869058e214a469c8e10d4e234a808c6a520253f8631c86549f5f159c72392c08c9721a432588e10c1a22ea7b4c8e11e6b3cd444447ed8fda4c8a7a2c0eb0575192e3258e2299f335941238d588c970f5442988890b1e161c10282071d4217b41048869041e33e432582c7057a21fa79ac671118d3416104820b10db0f5c1de47ed84a208ec62a47e58fda04e43f248178262205a412c86d1049312662491d71a0a08fc67b4ef98c2a447a3c8c20704161e4277ad14324490c7617a831c984301b46104eb987d21aa4703d0191c0e07fa405c133026a202a1acc4f909f61a040b38358905b035c06a882c99a30a0c13f8cf8997b0ec41b94c1f99de08ec67f466187fa09ac16083df077a0bfc18086610176030c01041a3983e309467281a31979307e75c8c1f033a334275cc199032e3162749c2c10da60aea4acc62d12b1317e6328c5e9cfb0b048f388dc818f003c00280c69baf375c0f54def801e00146f74e618a9e02ac95c4e578a921d7a72ac4011da1392698c90b09c33100407581f29c2710046154df5898204ac8714def8aba237c07381f49bc716a47254dbd8da24c1a6a1c3d90aaa3e1c6a181de9b7707e48cf88be9b6712ac0c384fc9adf15148604d4384922c7c86c4c978a7e1a9c638c6cb20311986135866098d709ac7298661857638843308292989b0f1470c80f48e7b157439e4c439bda374261bc3e907821544354924898571574768800d03ed30463788df1230a384c34a4ba39bda3a5a5cbcf0700ee11d25c9c36321f50a3e145828f07792c8e041807d0041170e12285c2963f025401d800c8dcb07e41a3c3b103c10bde2fb85d30b35046e08d834705ee1b940b84b1b87ea1a947fd4b198a7e159a09dd185027642ca567c55b1e6915966218564813317e404c8486801b00346fa4a9b801a44a2518c00d22092636006911891cb003487f4185801a061246fc00d1c912376006912091af00347a248cb801a449245fc00d219122be0068fe08da7003436948a7801a4072452c00d21bd0636006818c9147003472a489b801a395a387c00d0e1d225e0069010911f003480b488d801a3ae22cdc00d0b3500860068020910739bc2c4848690f31ae4878486d90da30c42258c2e90db11642298d1c881f150c2074865807210d242fcf4706ee08c242ec7b310b31f047ea48559c5a1a72427c3812445211e7d384fa90832c6c51880b3171d20ce41988351632181458f48358c1a181c5c94833972e2c8c3048ba2905f0e246f74829806a047c79d8160903b492c54d45bb8b9e445a14ec5bb0539205694d87369013154495c4803806602323fdc3c50a8a41c40e947eb894a144c26d478b801a02f43c5477d932e2b4c1c78ae28ea32b3c4c64661801a16cc36945eb8d5e2f122cec66124b1165e2cb8c37048a34122cbc25f048e30aa2c9cfd51bc63a5a2c6c3991ed116161bf922c82f703ac0bd44b78ed21d42211c54521823a4c07a442181d6100472941ff878207fa20fcded0f82374498a90ae83ff0e3c20241ad88023eba07ac3c525f1032669a841f1a4d0036064930f001a1af2064cd3b001a1672015c795052d006e1cb8e7c802b0fe471c400d801a434c00d858d0b2603242cb858524ee00540158e6103fe03d4155888281eb00542c680c9005639840ff8c9f25ba329a015c00d258a00aa064c00d00560f5c0ff858d002a0fe471c828d1e31006e006802b07ae07fc2c6828d00360fe4135911280370034869802b002a006c06480fb0182043a064c02b105e00341eb828d0192005400d80fb03fe329c3158808819300542c68e6103fe0aac404401f81820a4a006c01f002a) (ReplayFast.packedGroup 6 0x22cc3ec854d01aa3e343b245298c0a428a262c8e30a9a22f2261c4c30a521312469d1d10d5e47443538bd885130a2413048cb84d60ecc17f82951c4200f400c443f887e1df2295c8930a56109245fd0cf1c8e20ea45dc54d0d4e15a245ac41b083a1d7a3f9d0190f7a1db43f948a78c563f2a452c8a5070a0e245c448a5937e0e044e948a3827a192a44fcb9d180219c4605489b8076494c0ae48978aba06160c281f691270fcc3158e8a91134314284931a910f25645c5487f84e2027a43dc01902b6058405d927e90af0bd481142c5876e0b12005c00b163d214e0058dee9093002c59142f780160bda416c00b1c251f760058c2a8f17002c6dd47438016350a325c00b0f150036005800c8b37002c54d4599801623920c2c00b0309165600588de8b1f002c46e4587801622fa1f1c00b114d082600588a4831b002c0c642078016228a102c00b1135077600588968043002c2cd40198042002e00586a30031004e0ed81dd076214c40fb400b90a6161c1038599040a20b400c800b01220e74469867710ae1fb47b485210af1002e00c88d3105a192c1eb8853041216542c78587040e004c2cc820507c6002c0608bf7233649dc3ee801d982a09141288cac801720b432583d710f60f8c67a85950b1e161c2bc841107ee0e94005851f0bde1d0a005c587001600742cc884890f702444164857838215e200cc82d0c9609e400c482d90a6215c00c82db113d1f7641687dc90d3155482b484982ba21223a1c6390cad082610482050e86192a11ec23d1ae6358411f8c5c90c3221c67e4857a1fe227a428c5530a3e15c2426c5430ad1210e3e08ded108607aa425c54318e1212633a91149087403434e483d894a144c27e48379ea6010427048319e4e31e22fbc6570bee1962410c5191de1202e10a898c8d87045c02586c29003365c0fb466185fe41321a3c03900b6119404541d783ea07cc298834683333c2c1fe908504d60aec11581d7077a0f5c5718a65160a0ff4842826b057608ac3308a190d520ff4842826b0576394c15a822b03ae187c1f38345130a410c7c787cb21da1bbc39a870310962134859918501ea47b40498117005206641ca804b1e111ff658286a915c51fde9738cf283af0ff41d982ff0602225c63540c583ae03123f7d0bf1fed1fae2298c648fd31aac80945c3808e170a3f1c03521551f5e2898ace8fab157c6d9440d87ae103200dc3f700351f4e2a987ea8f9f1ab490647cd8772232a3c8c5ad245d0cee35892ee865b0ff47a6432b9cf231a2189c3b7234d0c2e180866886133de414b42a5a45a281a150c54316090a16999856682af2e8c3c1401990d200640ab83d7223e08241028293050a03042ca85870c2a21fc1038e2307f64984150864d102d0a8668582a719550a164708209040a0f5c14980a1223e1804888882082af00644348209040a055c88f82971bb60efc1ef889f11120284410832b10fe0f9416787cd10ae0284103820521661bbc37c87bf1bfe0c2c189872b054233b20abc01910d2227c152815710fe0824102801f059e0a1442b42a5854a0b5c1678850854b21ec1748848850b0f9441083c50c02081c10290a31c361ecc3de837f0d9e0cec8c2888906120c4439582a1054a356c3268d56841702ac888415782ae1f5c173884882af0b5416787d28033006444f83e310d100664348209040a0a143c8801910420f7c88f82930c020284470832d0f761d4c0ab87ef0a9a12420abc37f071e082c1028889232e055c19c40198f221f3c0058209040a00640e787d507b646823eac889071e1fda3c8c791039e1f3c0058209040a00643ea83b123411f563c881cf0f9e081c10482bd0b2a161c1029211052e18543268d3a8f23163c2c38599041620841ef88d710420f7c88f860107fa10043ea8791078e23823eac7e9108620dc418916d0a9a44fc39b47cf8412081400f8821040a082400f83c50f9e1f8c84687350e6e1ce46f686f122861db43fe87d50a8a37446e9819b0acd1f8e1e282051016210c8a1873725f11f3e405885311260e4c3f4428590d20a1442947cd8016004c00e8019257223342a288b48f23081c6bc432da4da153445d4285840e082410282e7050a1f8c1e383e911261f3c20082bd0c3e1a7c3e6873b10c21012142c209040a007c14283c510410a161028209003e202c449880110860a141f49143107a1f1439b90af065a1014340883106fe1e4200fc3df003d224e1748207040a34146bc83b107fa0dfc1c38243049e447c2d188930ca2356a6bcd0c9211934161038209057a0aec30f928499eb16542c38ef891b3149475f48cd8a9e4ae2463c5250af122c6685823b19f9221e11d82531af12186127824319d920ee1e590b0902f0aac65147e5878a153c0e847d5865623621f1c3f91a090cb61e986b5070e1012195c00b003a0a14195851302ba0cb43f285131ed2161c2cc867519950cb6410832d21fe0a1419585130b0e166433a801d0016057488a88610fee43fc142832b0a261f541bf882107d24072196d0ff050a0cac28987d506fe0cb4410432b850a0cac1f18f3b0fab161c005801d0b3208140ae912e87c7238414288210b0e002c00e85990cee056c6f98f690fca43fc89b432b86fe0a144108587001600742cc90ff06560f8a196c32d0ff90cae142832b0fed0cb61f4901d1199)))) (q (q (q (ReplayFast.packedGroup 6 0x1fd610492068fe3154437787b31072428a3f3c783219d1f6635b92f28f4f43cc867478b8a9e0fd446690c31b491dd6366849e88370e5c8fd42fd89520bf214dc29b083623523a5c3fb0abe1d2c7be476b8abe06340fd441b8836238a3b3c76d109910760a482fb207e192c0c080790389004e0099077028e04f425b441b8d4e150c20e841b0ec637e23b0c3df1fcd004e0be907520ee004c1db83b101ce077c949864a8e97002c0fb46b58956061c0a18e1682ff05d40bf864a8a5f451c25b859503e5075e0eb84b781ce038c00c44938802163c0f9448f8a861ad42b3441987b20fec3c544178d5e101214dc7a70a2623243d3829b0832153c28d8505082e10743fc813309821d9c20e841b0ec5106614d87a70a36144c2828417083a106c45987f10a9604cc3ba429b917a208c20c829b0f4e144c2828417083a106c2aa8f891d1a028409584930fb2151c24784b70981124e14d8f890142124c1ec87a70a261d8420b8ff90e921adc30c8d9f11b614bc30488708e9315548104419917a237c14d87a70a36144c282841708361d2c3fa84190e921d3c3b588191f120284467848e8ed7105c20d80ab0a9e123a3a5c29b0f4e146c2828417083a151c3a5876b098204ac7de8823113a1ffa3a5c8df05361e9c28d8505082e106c3a587530832123c05080ab1f121f9a3ffc54b0f4e146c2828417083a130409987fe8f4f0a6c3d385551de11e9e45e8417083a106c409881b11c618143d3848c903715e435b88da90272374413854f11810a6e14d88a0901b37c4378918510de37fa3f2c55b10790a6e14d88bc8fbf154446b47619d1e3ddc965429b9e760a6a297c54d082e107420d880c897f41dc0be8efb094a117e27d85d7068510be1ef8e5b0176077c061882c853712fc14d8ebf0a5e155429984bf0aba0a6c2498823085e117a382c435086600147b1452f8a5e206c25f829b1e7914be25f88c90a5e0a6c249841b0e0a1f7c22f90751046100497f88810d461092297c52f09261c12297c3e91f6e106c440907711c6034435488a6885f214c777817d085e13ea25fc4bf1192124c297855520ae1c16455850b0ff114be14d85790d4620fc411854707d20a6c20e841b0ec21d8c297870512b21bbc0b387f906fe3ccc3f244bf9192151c20b841d08361d8c37787670f6612fc260866b0256204c2aa88e30d524064871888a90270a6c24984171046489c845888b1a420cac435445f90261f7a20cc417083201bc22f48958b02121a14dc51b0a26238c47288b507d214142a688c9082e107441f88c50ff2208c70385551116438c83c812b112a130414d916c916b22d4472c6a911c522d62828417083a106c289898d116a2a6c3b1874d0ece2394260812b0efe028424748e591ca1fd245ac513116a153c2a38818916b144c1f48505083a106c3b188b50a5e1bbc39a87670f8a1a7420b841d104623243f2908b01ea489c25f812b10d60dfc1a7888b0cd60f6c8078894931b144c28281951036144c1f4841d0836263454d87630e6a07fc44548cf8a9a233a4c6c513131a2a6e2a388c8931b144c464841b083a1d8c3b385550a0a105c6fa4959883a106c2a6905b0fb5239629088c891bf124c4554863800e10da3b0c3c507ce107420d87610ec614bc39c86ef02ce42340e891b706fe04ac0e387fe9037231441144938926206c2ae85a50cf2218c20e841b11c6220446486a91faa395c3e248c591921fe420b841d0a9604cc97e91b68927238c249851f118a232443186a907d214942828417083a106c2a487f91046381c2aa888b21c604ac3bac77509812316292851f0a0a232446287f88927124c46f88630fbe204c45e48df907e3cf441148d78d520fa41e38c4d10de426a462c551082e107409992fd218922762a88417083a130409987f890c72284471886307a6227446285790d461adc54d48c58a4a15440e787050ff1227640d855d0cf2232244cc6b72081218e249883f0e86208a40dc493107d204e20b841b22c6153c7dd480f8c423f2a406c7a7091d1d9606a86a51bd51c1620e841b0ec61bbc86288228a5f107420d852f0e0a07aa249c8e309261d944708822900f192c08747db878e42323b2c519083a106c2a887630ebe1bbc37e91852402105c20c819b032e34846948465186913162aa85728927146426284930af21adc450449391c61314472841d08361d943ed853109262264403889c8927107420d8493101a15441e9898c892739047fc80a1117a105c20e841b0a9a1d8c3a687b3092640943028862901b107420d88131036201e2a689588fb7239428c841d083615cc33c853d0aaa1d8c3af87db0f661f1440788c5079a0f4c406881b0fce40f48098806918b2a6c81c88c4901f2274294880e8fb722cc40983d315351d9620e841b0eca22643f888df0fb6235c72b875a91cb14644724765882e107420d854d0ec61d34246848f0c0a028444e8f890ec9131628c84c50af12a6e20e841b0a9226363b187b31535131635188e3131a107420d87f9098a1d8c37787b322d63cec46490190976222c82c918510452b3e04281c49537236c81c88bc940f0f148b2498d8a3234ba4acc3f51f863fea472c6a30af123862aa882091bf435c3b2c76511bb15442a688128ecb107420d87650d9a1f6e20c841b0932126c06a86210fb5235e20e84190836) (ReplayFast.packedGroup 6 0x21c413091332212460c8708e750c9a18443288021007e00542ed890b08f217fc50750c9874a3ce2734c0091cd1393e13583d71c9d21b61fc826b10d9208e180822d1045339e13082928f572c1450c8e3f15e11c1e17582d116f908467fd821101ee157c1fd90d30f561c1a0cec19d19cd382e2d38e0a848711042e584fe84233fec1218210851349a410f424387ae3a748818033219234041218d0f080e0a22864c05921f60a3404342898476091c6798d310b5a0a2410f42119ff63df415086a30421430e1dd8129111942ae65781011929426e61982451a0142161fd90d320f20e9420545f38b0617ca320c6411a6941761ce923284232b2c3688a6480a333746808d1f1a6234d4697805104210a7614e8d38a0b71a2c1bc44a989521a32044c4a5205a408c044502d807200d426e502380ae016c7f5500d92e242cc4db430b89520c2a803c44300d13e6e7328fa706f119860c4866086171a241854f339952040c61d4ec797762ac496689f0935f26bc4d34e4f8e7e3ccc14a476b802e002492f876a9b8b48d414c4dc1a4823fea688c039256d278e4f189ef137a492c4bc4c9784d60f5c7f9873e95d7344460d8c2d034e30d23cbc57f0f2d059637e8ded0de237c43c1816495cf4c9c6a084bd1a41283e5078ae70a722baa31fc63f1b7e19046e2463f8c7e190c6e04b499f360a5a026c04d1a0129ee7278ec709fd29d632b85f70c7126be2b587831bda26bc74c8b4916a61fcc5ac49af94ea29ea4d3c9af134e325c4db4fdd8a66384c7ee84f8a0030a642d982929503199c1de409f80321b9c04f46f784da1bda53aca8114ea1fcc4c04ffb9a0a3fde2b088d29fcf40b488d4c6188ba115c6304fd38d5e1aac5eb4fc3a0de0f8a7ddc1570ad129de06a80d714ed3e9623a803908f9391e723891a8baf175c2e5847c865710cc2da832a9f47031c07f480b90160a4a7cbca470a0e293a728ce5120313e363c286f1244e2aa27bcc52b14fd1fee2a287fa995732ac5584f6b8a8a14fc51f4f698d7a35327b2c5b9052d117e0be855f08be3bba7b1c54114953d365e280ab14853cd69258bee9e6700f475e4f09a44e24326e3c6fd1bda1cd445d4dc380721e4a31ecdc30c7a371a4a3d24b12d1242e4858947089a4c924a3cd2b08b630c2485cd1d1a46115461748f78072010c0e248f191e2242c47b8131128d3c0e1ef86e7111a051c0f14eff80ba397214ecd2f1a3e331414e8d309df73a3c7bb81da8bfb17f404e84869de33bc4452c8a517593be617682d516f93bc64528ef09de706440c480189de327241c78b829da32ffc5ca89df0fe62fca73ecb8917b219c45e64e69860a162c78c485990b21e0a723c593127d388e315893e9c2f0fa43c1878d23fe1cec20b4919923240644894e079c0e417a709c5331ec937e64b089690ce225226f7cdef1bf1381e8008eec9bdf37bc4b04df992d2252464b89609beb0be41be4def8a1223ea483c68b0d12241a6f5d0db1eb211ea6f0d26d160937663158b6296a30fa41f98b5089b73d647b584da9b77220c29d4db38a6a027a6cbce651eea38e2334c4a90cd135e600b84ab1f45213e05d8c788b1b060c2c643c18782213a63cc18118f135ce91887b28dcf02ec3734d61887a13fa000c7c10d3a37b46e890a124da1f6c32d85a123fe00026adc4870b2216243464d4385ce3c3a682c56119eb1af469d458f8abe10040fc81f7030e163a656c51d22ad0d56112835489631204258848c99572aa43388a8898f305dc00c4c7181760a4a635c6a712d131a63538ab098cb110c23b4c5d90ba406262bc3f11857037c40d4c1582ee04f40e34bfba67e44c2424c51d0032212482e4ba38ce2279237bc0bb013e14d437b4b23870a401a58fc06100312a6e1e591648da31b44883498d86be39fc10482bc92b30044002816091cb0bfc1be46e7818600620b8c1710dce000a471c389257122ee1e383152119200618a80f48a7346a472388ba8927100413583df119a2004249858f0b2a14e40fc480182e604f440048df8796074a46ec26b07ae1cfc14985b30f2a3d6427048db818e3aea46bcf97232923567168b1a919f148497448cd87be49d2465c6b91c99232671690188d8f1b1c3bb48c58de23782460d19d235122f60a481c6916b051c0618324916701bc08348ab87124562361c129003110be2aa842e85370a6c361413b853604ea001c29b00051b2614d86c880030a6c000477785361dda2bec29b0af91b1e14d86c6914f0fe41eb826b1e063ce2450c5490ce2446a44ec62109023f8c407875b07562fea44bcdd9020d222e1f6816b02664b22440c0d519451d36302854d0d4a12443a687530f821eec99b8ffa906f3ddc747877e8d370f7441b46298aa23f422e2c6290d36171424c487184d60f7c20090e1221245d4104913d1cf91d76931875d1fa921be1e68c5690d7150c6de47fb8ff6040494c463187b20fe4318484d8dde37b4983483f82d6159241ed2510fcd20de2aa8f8703be00ec416c3ff112e025476848279f4a41ea411c3e31195206e3158fd690331bf437f871b0e4e49aa312c62501be39a474b481389023a5c06f862b1fb51fe62a187f88fff18ac95440d98096036405ac6f11be202d23fcce51204902d614d83d30aa246140e99039022e00a405a435187ea37b43e083510e55086e10c821b106d)) (q (ReplayFast.packedGroup 6 0x3a8208cc11917fe04645b68543112514265268a7482d3268c2848b3c8233046401381690cb62c4c89c8b7e8cb725043fc892c8ad72dfc8128b128a73288c29c8b468a1b25a4812893089c702b442d430f926e25a495a890c82d305a47fd8f7d05e3034440d4169823205a47bc891a82d315043688e4682af055c558411982323fec1b4830f0a8215a43c286f102d229fc1fd855f1efa038c0fb818d010230cc08980a1017a00ec80681a5198905a62a085690f0e1bb40b48f9305e10da62a08892861f0c3c28285410ad21e0c3e08ded24021a740b3868109fe1e0c3e08ded2402059c821861f23da034408886d908d61194028430f8a8215a43c187c11bda47b482180d1092e349c84a8d2e82af409453941198a8204644498858823304647fd856b0f0e1bb40ab880502d20bc61ea8a7f07f6157c7be81f70816059c1bf8acb1dea49944da41698ad61e1c3768a7f07f6157c8cf81f7030e059c0b484190daa192c4d3837f1c120c920b4ca2f227e1ad20abc54102ae0da42b082f102d23f142938d2e82d315ac3c18ded240247b4025854107ea3a2485b85c10f0a37c437889b5259a05a443b80b1144d0bc62a0836903ca15ac3c28df1135e0bc4946830e86d326dc9668b58861f150481289a3259a2c22178c56b0f0637b490091ed009615041fa8e89216e17043c28df10de226d4517872d02d202c45a741198a8241e408c850510b20fcc85a8e8b0ad21a0430f878305e22a7c286898885e337b48f6920102ce13fc73282aa8233201408c415782ae15aa177c56b0f0a1bc43c183d3230a391439581170cb60c3c36241199ff641e47b9863b01fa04642b590791f2629fc1fb86d50f061f046f6863b01fa100c8f6869d20864804068804b0b8234bc0878111017a03047718dd719e6340411d82f0823315ac3c28df10de215047fd840306d20e5c517908b169e39148519185216612243af82ef096a197408c87310e310da653f856b0f0a1bc43c187c11ff60fdc2b083f50d3a3e3c421868105f20da436c8a2f09fe41fc35a85270a6e14c45a78e4522864614335876f09c52d3e4db9083169d1ad62b587850de2422c35a9083160d3f4e7e283a49ee74b8c69d4875934240944f74859a23626d2402c8590ad51cb6402908310e9000e39680029ecf18847f14ef5a08e426a2fad2a10bea2762743ce97136939d63529286813f223404f4e69800a39a240dc3f31035105e1f484168c071acc30146e98dd245ba45ec39d117910fe201843e9baf016497044238d5e108a20acfd308290da61b492709b6701547b94ce79e7209ac1fc83d719cd0d661f78358941f0f1477a499b87ce375a414c1b3105110b61e9842c881f1a9c2074751832a1d42142c5430509255e2c98b6c850b0f1c14246c78a8a0f14142460b82624b22301c60524d902c66ff865b2166428c05880a50c06182c36345ff804e17fa48cc6610c951ffe2a087fe8bff17fc4a747f587b623123b5c37f11891ad64cd908b12e117fe4ab87f91265106e0c681f683f3157c35a81f9017a02dc25b818d03e907e62af86b50836075c0c684b703f112167438fd488370f740a981da83f307e41dc8db30dc909d6242827486d7041461640279ff61dac0138fec842309ac2ff40279ff61dac013903d21a64b8c35183f904d608441eb841b0736060c8258e7f0fea0f8c7278295077a3a9c940836b1eb2246425285171ecd246626789190ad1106e7fd92e30ed6009c869903d07f209ac1eb841b1d5249f41de8305123b160c2c5826b21be444a20dcffb0ed64b8c013903d07f209ac1eb8ec50c9a21b4864873e804f3fec351876b0422009c48e907908360fe493e891b1bce08ac75d8c96923b283c79c402784223fec971876b0c760fe413583d721e624748fd90e1221209841048e75052a0054328805f1e4e3dcc01350f387f209ac1eb8ec50c9a21b439f829521e609848fd50f384d6432614a803d24f6476a48ecffb21921daa48cc7830f0a49446f889188ed71dac108891c9b8343cc31c476b9b8208443518e47228e1dac7fd48c59be223123b5c3fb0ed6157c1eb8f7d233e102c88091d5111a339a897d12f1235451e8a386a30422391a8a3cffb227f0f5c84251338c56248248ecc6b1c8d246648c891ca25f037c49f512b9d2e24fa374c6d90dd20d8c27f5127807210ea816c15f1995408e69882471a013fbe811902d010d23167f788c4a1971dbc865829484233fec1088fed224d44a635389f0a24f08447fd83d708220fec89380f7194603546345127842234ea892c62b16f944863538b7e8ba314342e8511f8d4e2c1288dc50d16cd12a625484fea233035c06a8a7ea22b090c2f6510794ae4cb45d245d18d4e2fba276ce2f0ba213b2882c6a717fd43fe2848bf2a1e709bc893505b87ee39fa411c509180917fe115882307790846108905b1ff64d042ff505b9ff608442ff903d21a60fe413583d720b649f47548c97240e21b418285831c6e437e10f864d0529416e7628ea70baa46b22ffcffb04220fe413583d70bfe3ce483c8f9325c6283c93e8c9706be26349038ebb0c26193c8d98061052a165c7ac920b12162ba2507cea710e30d6c43647f5845a416a2ffcffb04220fe413583d70ac23ce42ff86b92192098488490e10fea39d22ffc2111ff63ce41fc826b07ae3df42c792e32192) (ReplayFast.packedGroup 6 0x278c4e7497d93aa25f44e08aa7078a0e048ac49bb937a278c4dd8aaf91aa49324f1c54d078e452c30149bd93a225e44de89e307021f7a553c62113dd29c62a68602935f150c93649a784e200624c6c6a714ad24ce1728b3087570eac85849178b12444a1aac3eb06a90d761ae828e911309c42e845eb880217aa41ec93710470b6c494478785b6286239ccab70e711bb6499908b12111b16738816086ab0e2c1aa46b59f2625322f5c0eb23c2386229cc0570221133e35e8656896700d408944199c3203ac2008ea71ca6229c031862f1e310d467ea8b62861f1fc41e3914b06a209f485141e385b62bc208cc119000217ac2b0811919e9055e2a290d48233046400091048233078c2af815702320fe4000830f0d8a10640fb86d502ce0dfc4ef85690f0e1bb400090ff12ba06bc0368af0861f055c013800112ba2ce48348a4a83c700040ab830f0f0637b40f184cf260e2a9a0f1c95d1b7a2a920abc119105600044ef81190002055c18781e311122fd487f8aa5259a2eca187c6b50ad1078e7c980010f062a94000811903c63b420abc0010232257c2b487831bda055c5528e991765055e4af85690f0637b41fc8157154a49448f6827101a219720abce6b1549000618781570002128648b8c6a861f00040ab8027108506ae479913913a900060008157004e20f44d140cf89421d8a000c0cf0002055c013816985c20b9c55f40cf8002055c0138541131a15a43c6873b126e0f0c8e5841680030c3c0ab80010232009c2af81690ff22f642a085690f0e1bb43c2874f0f061fe42af840108321b540fb8823180a0dfc0b38969090206ac05680cf09661d8a0b4c937166215042b487870dda100420c86d503ee05a41bf8167035e01b455f430f82ae009c2a085690f0a1bc418787f92116295a187c539061d263683c800082af00042af85a5023100060ab80011311250679c8ce7074924e688b810a92631bc42ff40018002055c894492d93de49b44e845ff9346422c4bd40018bfe055c2a083f5252e15a43c18ded2402012c3c6873b0f0a37c474589d3000227c22ffc11902ae17fc41ec7f913e117fe41e89a283631abc59841578bfe055c0d880271086245e16e911e90871a9c5a345ff82ae06c4635450d94e2183455741578a8215a428687851be206c401381568ba30ff4759450d8a1a1e0c6f693070f1a1cec0d880270bfe24e420b8393125114362868843036204643c18ded1d321e146f8802707ea245c2e887c11bda47b4068901707b208ac8cd9102922f0fe4928827107b2009c2ab910c8a1b210c3c18ded1d3206c41ec811907f21e146f88783004e14349169251072e09c4013910d0aae37ba421c5410ad206c401387850de224b448b88430a7124b63c181b11bda0fd401390f9061d08be11782be923305540a2885b81ca03a400c45d18a8217448128bba840b2e948128b2083c70ff42ab8ded0f82494480b83b504e208ac102891903c5210e8458a0290270e4c53247f3856a1aaa0d8c1b11ff51aae3be83911dc115961fc83a50da90bbe86a8ba0836306c408c83f905de4b8c72641b182320bbc0d88ab107f2393435185410aca222494e86ab0fe6158a368c26b12621b423f9c3f91c9a1a8c3c28df1151240944988a728d5715941fc892d0da915967c985651511196e1ec92d51d86192a2b2c3f907b21b543558e4d0d461fcc2b2929d102515961fc83d90daa1aac7c98e4d25aa3b0c325822b01d20afc327865b14c906c6177811907f239343518541108606c444488231d8d06c608c83f91c9a0fd436a837f0a823e4c2b28823174a0fd4351856720da1e1c06886ed180a04d40d8806b0221210e1fa83f91c9a1a8c36a854110b622241d2893110863a24836861f01a20afc79380c892630304673492d860e0e92444c3f91fa61b5242dc3f507f21b5472686a307b215047c985650d56210c2b387851be2409459087f31025210e3fc816890270f34207860d16791aae06088428acb0fe472686a307b2150496a8ec30c9608ac07482bf0c3e3a2a177c85b18d20bbc52b885b05de04642b286aa8ba305a4409456587ea1a8c2a084810aca14142e88fed168e422c84486ef0c0237b43ac86590caa3a6490085e90c3e08245dd816709321a246b0485b90b60bbc52b485b85de216c55848778f0a1bc48458a7290b70464177883d0fce37b442d8e99219e1e14378908b1651216e08c883d245a0e5c86785410f0a1bc47e8908b164120f61fc826b1079182e0b583ed0c15212e2e080b085df1a9c08c83f910960bbc3fc88891445216683e865d821e044401980cc85df150424090cf0ff21e0c3c28a2314e637b43e086f11be242041e9818b07ea4944900869d03a237fc32e811d094609940cd82ee90970f5c1fc90cf04d61e0c3c28e3124a2280a421c26b20022632355c6ab181920fe35c9240893b141c4254119823212748904813907e2c9a186c3d10c1a422c05986ef0dea312c39587150619201635187188e63393406083b9012245e4192449d893a441408c45098a121962368c3d90182007c9448324893b04643518ffb093a2fdc36881188e5b0fcc9334719874a02422b2d1070aca3d2c0b58bba893b3fec08c86a30d4e1274368c81318d112769208f7d14ae2d1c06884810c56422c98b849c8d8b157c20c8bf48d6b150c5ff465ba506))) (q (q (ReplayFast.packedGroup 6 0x14dc073813f21850d5e17a86a10f8e0d5a4dec57f1c6a444a2ccd07705f612da0fac5950a6614c40fb81f5076e039c25b8599025126ee8f181c2913b227473749b981ca41f24dbc3b3197926ce17f84a78282129a4d6d1c701e926ae16d82c9158d26967718f4f0215268e39687c484f709ec3954171841e2982097c12f02e12686201893192622e72158c3bd05620df2386c70d06f9267e042913a88bf117c83b499d8f8a3f52144c2890ca5266613587ee8c07153447e45eb84d617aa0ebc54d135a180a04fc0c1096e075c0bc809e822b045400c497ba22a17c233dc67b1d0125be13282bc8bd705ec2f5496d80f20062498d16115f904fe09f814d003107260b381c884070ba416b8ac684030804101872a91fb188446148ef8b0217ba407c54d118510fe2a7843e8fc31aa44f845098902203a21fc0b30921106e31188c286bb157c20d413b827627a421f835d0a121adc7f645098a12277a28fc3d322c9142628f88810a1226241fa87e112f60f4c47e916511dd23f646088fa91031adc92042ad875a0ab23f0c8fd12da26da28fc50907ae1adc2bc924120820ee428f89888bff13b469c451f93e225ec28f90b30dde37b4743451f81420a4c089810f006e015428c808c8a133fe43a1898901ee220447d435d93be10fc4f4813b0a121f6428f835d0196323228fc9df0a123edc4c485090fb2147c37785fe8a3f14243ec86b71f820f541fa83b50f1215e41fc8ded03da034415d865d0222001c6eb851f0fc114264ef85091262268a4b6c2d1133124c64da82cb11f5142635b878912da142479b841107f626223f0c96f13e1142635b857907ea265428487e101a207b449886fc8fc3043c32e81112576001c3f049958d6e1d224c8c267061925b635b8f4b07ee39344b6857912de147c284898b0caa172492385ee9317293484e496f8c3a057c4bd89bf1746332c09c89e492db26dc4d282c7133110fe4f4896d12de274c21f89de8fbf033c868448b83ba0a5a21fc98b1f6e26247fc89f10d520f1c2a6843f074e25ec4cb89c922960e1c3c58a0f24da122c3ef86871afd10fe3548e6b0e6a1f6c15a843e931723ec173899692df25bc4e9498787a630424c1c387139125be4da82cf132d25b64f4896f12da274a4c0c3b504e244324b6c9a312da0b8447d496d92da277a2c2c5850f6525b64e9896d134525ce73c8e850cb125b64b989f10d524ad416d896c92ff422c37783e90b0a43324bcc5cf057d25ce1e18fb70aaa27c41f486a9204a1ecc3df82db1bda1f0439d840512e625c41bf8ef1245a26224b9c0e9022225fc02c901692e30f7487181430c9607824b7c9b513460b244e94775887a1dd24b5cec5240e49f464b494187861aa495e48f98a9e1824059908b1f561242479c2f9068123b62a78da491d736746dc845918dd23a673783431a0d17461d485d1074d239e6318d2d18bd22762e988119cca0afa0d5c43f13a504ee4f489df035627b44f8813b0c3220421aec35d015a02ac4b7435d91ce02cc476413b93be27b44f886a506ba04ec47d82d913690d764f888eb06ba22742178988913b25ac86c80d111390d764f8813b11d63ce413583f90c0a0f5c71f911111d20284124873f12820d7414948eb84d60fe44f892510f6649344758fbd0daa0c8c4df413b93be27c409d86a311e623e44d98635125b18ac69a48f99ff225e47db91dd130d23ce09d86a31ff227c447988f9125a25c44b583f30c4643640688fd6925b14a43d987c10eb23f544c090d901a23d9a47cc9f102761a8c4798ff912fa18944b848f58f661f0480a48f39ff23edc4c488eba3ba25ea09dc9ed13e21a9469d4117822e04ea43ac37f0fb506ae49688f510ea06ac4f588eb13aa3fe447c48eb93aa2784475898b11e623e617189a491e723f4217875d136d23ae07c88fc835721d449688f511f223ac4e789cd11e625cc4c181ab085e0b644d549758dce396a0d5c1ab133925ce07c88f291d723e4475887491f321d449688f511f2273c4e68ff9133a40943d987c11ff2267480a89831f6e0b344d548f990ea24b447a89bb13b63fe4171899e90eb24b447a89dd13a2279c43a88f912ea274243ac973177227bc1e38ff9134221d48a5898705923edc4d9497392e623e44bac2e7132925ce4f783c707d23fe44d088750f661efc39d82c9080a26cc1bf8fb7245a261a47ac92d11ea27b44dc897511d625cc4e649759322273c4e689750a524ad43d9899d0f8226f44c18fb7202626aa4dec7c11cd641144d5499193760ba44c849bb878e40e44d6c7b313531f043e7498f82ce1f92496c92d0d4a1ab44ea492d93a21aa44f748f5925a263c4ed89dd139a26a417688f493533edc16b89ac931f263c4d489bb13aa0bb447e49bb92e623ae17682e911d526a64e888f912f2271c1f492d91cc1263e496898f135227544f58fb705ae26da4d4c98f125a26a44bb89751f6e0b5c4b849a99376270c4e282d71f6e26a24ddc529204e1eca4c7c92d13a2279c7db89b3059e2652496c92d13bd25ce4798e3f12e924b6496898713060ba44bf492d92e624b44e389c305d2263a496c92d13de26e64ea82e9133124b649689e312ea25f658d8e2d0a5124b62a689d112f20f1c95a878b0b26452c4d080a113664534496497387ea25f44e389731386272c4dc90ed163525f64be89bb13ce) (ReplayFast.packedGroup 6 0x24c50790bb1406072408b8164861f0fbc28441c99746045e18781170392046404990bb0f0d0c3e08b8119012642ec511411783920f141838119012642ec25781950a2e045c187841d85b62c12189d08b17fd045e18381190126145c0e483c50a8a0f9c85d84af032a10746e881ed168e0c4c08b441d9bda1f9c59c41c98232024c85d903d1486046481e8b31083a0722187c313061d045e4338116883b4ad45e2430f8a860f9c3f8830f18850c4e08c81510de21be439b87bf1a9e42841bf8b4e861f37b40f68201022d024e08c8093107a40fc17d841d13ba192c0e080e9022105fe1cc817e85370c4c88e4165941e04de3d38aa48237151405ace170ad1024e08d8ba30236288c08d8b3d060e04640ca8a5117ee046c0b28bb301264acc1e986f11be245ec0e8409387ce0f4c2b39291187e1e1402586f11be24c040e881d3022e1a5434b81370126168425a829b016a395c3ce84830902183a0b2cb470237283c0b28a0302ca046c5288a0f061e2aa42168785163110b61e7842c861f05945078ab082cb04640b2811b061e29441e785670f0a10b63788df110721a5a187ca51023607242b383cf0f060f9c363837f1c2e48b45dd41c9823240f45ec411b941e046c501811b141e2ac408d8a0f256a2a9208dc11b0232059681e87871485046e08c811b207a2f645ff80b312fe1e2c5dd411b8232046c5c28bcd0fe20c3c5da83992459046e95a83cf0a0a0c1c08c81950a0e05942168b85107a2f141f387f11ba210140f6804b05b60dfc08d8f5d0391046e1e78dff214619b413e811a97ef03f441e4339827e0ce25e8c90905b6240241ec83d17a22e145ec87f917892f4641e8bb3970a2cc2512c5430a8a289214ed02305392e8e5078a72970b40f408c483d82d220f25acd15d0e692d3e335912c89c7138c61e8a6c93ff0b9c4ff4b299e4e3c642e7847c93c33c9c4f08f1891130be48d88889027d2ade02e91ea954f313c2f748c5a54a05e6422895c82e738640bc817302f603ac200807f118929be0758110941f100483a8118929f0b8459e46ed8dda253a4ffc2db126d08ae1fe822b1be927be1168df493d733cc1288c7693c73c9c88b89e18bb213fa473d17f022122b630284908fd7318c4738d2d0fd622b212fc25b04be344a4eac0371aa9269e7c986bc918b269c8ed422f8c5e08ba3bcc059010d12a625484fa86d309ac1ed909680d313bc0344001918a275409780010ef20da24eac119118a1de4097859313a9277e601850717d5277617d8149207e02dc05e864b18f201e40e146a78d4e2eea4edc6a7180927560d88aa492db01fc4b649bb8016072a462c56111a623142c9812e935f2fcc2838bde918b06c409788c50ffe2a92462c1b1152d05961e9816490bb025400c48198226043c02a808c8ed718e42e486588d63043c7ef81128d5f151429f89fe8ad743946e8411b82361caa0e4c7b30f7a37b436781eb0392461220dc60707a2106a097c12f1699028e02580a2850b1ac474a417f85f20f740a4903f02fe26ea097c119025e0e741ea8b7f0a8606c453f86af0ef20a1485f876b145d0a163bc8b130ad60a123bcc6a3264115ae58983d11c0a14cc2988b6d0c1a4c84351856b0f66103c28290d08d5f009c5898b6d22421fe20f9c51d263d04be0f981b114fe2d8c08c8b7f0d5e2c4c3bc812f145e0f1c43e8543032a2db43f38ded253215a43c686f9022e37423bcc12f145e0f6c2a1842d0fb60dfc3b5c8c525651abe08c8b7f025e0a1651792b516d904be14285050a861074097428587ce150c2b382850f0a1bc46f890a1135e19ac3578a2f0ed620e458946af86fe0f740a4900f0d5e2d5a3b5c3db07ce150c2b386c70ed61e1208bc04b022e0742357c387159504be3bc893e81470f3c96080a303a200a409741f38d5e2d8a0d8c1f3036204645a68c5116c51c962c5921e836306c42118119036207cc86982f1170912167ea87c51be208161028b9485e30bc483b44238d4e2e92151c3d1164107d62d18f4f231506c60f98119084631440fa86c30546276c2828f6b090a06c41638ae2884704640f98c5112aa009c29582cb036107ce21181f31699027e3b08f9f119a04f429a809e884707cc3ff8b948547145c36141f383e60a8c0fc81190b3205f4361807f029a141451781c306fe108a0f9c4030ac2234c39282a3023220640fa895f03e61ffc52541f3878e0f6c1f289d503e6180442e89ae93ab02840e992b90de20dfc3c289d50a0a35ba4edc3db0b3241d405f82152605275605c80bf0b2a071c0e58079027d20663ff8bfe83eb381481f80bd016e07d2392c2c90ffe2ce2361c599029a16640be807f03890a8e151893f0806350a1ffc0331db10a8e16a82cf1251079e0b5881903ce0a9c1518724863f0fc47fa425987b24a0a126c07f03761b0a09cd0190ce204e418f418587fe061211fc23f188e35941268d5884832744636423f847e090412c8c54847f35dc11f8c7a93a3318447549cd9a7e30e40d28cc89397331c65d819f18352726637906b08a2319a4e3c043086d04360038005021905c65378171150d270e00390a68cfb020403d80188c3716bc33e861a9383047c758485f817e43da3e3c85f06e5080e3e3820316ee0b3c57d47c796be2f441698ade8a6f01e428e8c6483e70a5c14c8215077209b42ca81f703e6)) (q (ReplayFast.packedGroup 6 0x31e40e288a30a6e110c21d85e908f902be09c811717ea3014001904b17762ffc0498259160a02bc5f780850a3a4cc4620805f80be2ca2057c383041e0bd41e48e910f0a1c7c0578319090212d43af413981262e940498e951729045e5288003002604e41cd818307ee0a344cf83b3050a045c2b3428581262a241c68ab1093a2aa209cc003002604e4142841d14a2105c18d856724961e145da872d16e5105e1fc83c90636159c925878303162ed218dc3c90cfe28ec50c80af1c761a52142c093146a107c5ca41c98006024c2b0831b0c62186435c8259082e123c0e48285160107261078d690c1a0722247c5610d722c141078cfc882f158435c8619012620cc6a5428586760a143d98ac50f82404218dc0930ac21ae421884170c3a353418d867f0839105e52884168863000c2b086b9002648ac09cc09314062a241e78ab114ca083c3d681391551107e2a080b31f5d10765288a57180a41cc9134417974a2e84365833a871b27ec40e8aa0863729442b387850de2489c0d8c1571805000e00181b116610a965e68427177d06c600181b10ff22f6213dc5af0ced06c60018bc4815f0f2410780ae800706c40018b390a821ce417880931dd60e3484641b1800609ea0a5c14b20be0c6c7928431016e31e2001c00305c2208a001c2a50006105c1f3841d204a06c43d98ded03da0344088810f00f2228a20bc2a500261fe4558431b8296145c2528dd51e4a071c0e283b3016e01e412642a5854a0b844ae42a580060a9404985610c3a2e545f98f690ce22ffa152c14b0a2e417c792803f016e381c63c8ace83630f9c81281b10f7a14143b6848e8393181c5fe41b1a04a18343d990871bda0dfc2b540af87060c6a001c013015e06c43368545000603441fa92968363290c057c0af00060a940688545253105d60098aa8823b05d44d940af8f0e288a001c013000604740e48545015e15a43c286f103621bb20e4c90913f228f42a08dbc823b004c00181c9082e1fec20f811d126d107e049869f125d105e2a2841709c641c46d244178a8a024c4898417122107260e4841f1ec636f220fcbd11205072647f82e113e906c62a28dbc819f033c4c3411d8a8a105a057ca6b20d22452051cfbb16c9000e20f81c90362028c2578b31079e0fd42a28569252e42d474587830f0a037406d84951bda0804378908124024b0432f811d015e000a336ca6b0f4e2a4230bc60d104e185a20fc1b1148507260098a9703630724009866d083e06c44ab441f883e15047dd8a2e8cdb19b436381b18362433a363ca79059229b2336c9fd0ffe27da0d8c7850de2422c0d8441f8b2628aa0f1caa510ee433a0e4d331054a07242a2866d03c61b1c2828b39219e4aa43c1861f1022107a363c3e70d8e0e361c68abe83c7151487481e28cdb024c5908b95016625fc3c58b8283930a9451185a10392292a152c0130cda1b8c15244178ad21e143c6873b082d1b8e04985690f0a1e34378873b0dc629cc20bc6f11b4a105c6e946e394d2422c54246af97ba4ad45f6466d8a8a15044fe427b802629ca051c0a3179a028c7b5827b01260e045c443c19f7604ba13dca4301471abc1e080a305e209ec59e40a38782028c13d82c916e6046c5f9897f1769046e1e2811a84f715141c040a38782151404980a3108219b45c740a3832a028c2a2856881470f142a283e70f061e1413d8ded04021bc46e880a303d90f061e08a228393433c0e4878287830f043c182db219e28421e0c5a114a215a40e4c3c30f1a1cec84682db07820dfc0e446af80261b8c35782a51f1a15a2371c09315110a960098a02839307241528a0a8c1f39ec37140138026183c86b8d048c1f1e843ce860f01262c8449b88bf16711e86511879d8f3a41a42a2860f21d225723cec60f121a292c89c82dd14351a7e8348545128a250c059866da0e223b220bc3c907d21e8420b460f82e6004a241ca4b204a288a0d8c7ff162505ce83b80e701c6081c0be8517159e129422f40139b3205cc009848305962dca009c173002625820b9c0131b3206c486985610d7a024c30e852b02e62f641708b468a5724fc62e8968869318ac310893c82e719c46a64013802605ca178c093164105ce86982f1069205cc4a790691659120e2958b0e82e70d240b98960869305cc29f82f106920e0404990d3128641a458b434985e214fc0b98349070341c4913434981260d241708b208693024c4a4427b87d20f143c187850f1a1f04378873b215e074c07a834904f50bc61788d9902e60e04869860e8703434c48442f19b32100c0b98a1d12060b244824173a0f219b40b982f121a606c41c0848316b90e060d8869f07021e7234fd07507c20edc0be90770a8a3134363812b0a0a413434f81c48f3b2c941648b528cdb05cc1788a21145a434c1648a3e85e305cc0d8866d244e0f2c37786f10f821cdc3c2879d21a60bc23cec53f20ea0f840be9077080a0dfc80d90c10d0214143ea81cb0d3f01fc25b466da1a605cc83b80d1145e19b440d8a3c8cdb05cc51182c9145d183e5148a1e8b43024c51a42f19b3241e42d0860f0cda0bc4585466d96a23ee437787c11bb21a7a307cba716562d6c4d18fd48b4336640d8417382e629ba241c99d165a1cb45d441c985920b3c502416592d24ad44ae4093860e024c00041179f1e1e0a049c1170232) (ReplayFast.packedGroup 6 0x6c60d883cb0a8a15a43c187850f1a1f0439d835107d2101418a8ab118ae2dfa0d8c957154905d68698d048147000c05180b5911e030408940a3949602d499880d10362290c40d8a2f207a06c40ba8003014602d40428113017e4cc4068856103c612040e441e3a662021408980bf10b609ac1eb83f9077a39c4092851d038907264fc83f51f96187c26790db141a1af44f541b182ea150405a933101a24a645014175800602d499880d10bd6206c51740b5948e292c0d881c9016a05d47cb8a43149e40f451a849d083905d6001826b14860f5c9628f39207a0fe48658a3b06fe28d417a851702e902d60e485410006295c50180b5219e28ec73587828393292c5178c57140506c60d890d3148506c600185eb145e0b3c50c417584d6239c25280e501d2365c10391bd06b102d61e380b48147000c2b080a30362295405180030ac205d40d8c6b902ff39341dc87ee82eb05fc0ba8a4b14ae28bc92687b30f821fa20bfc0a30ac24b1c51a417582ea000c05183d71e72266481e826b12be295c46b8a4b0c0a49343d987bb0f7a1d4c3b6907b0ac6028428284b111ba293a0bac0030146266481e8a348147000c0ba809f1f3e42fc4cc853d02fe06c45eb83c1178a21bc05141b195062a5454c886f152105fe0ba800301823e7c29e817f25320344087417f82ea000c04f8aad0006266404f82d714fd05d65218a551496433c3c28df114e2295a0b2c6a50835055e1cc888882730f2c92e41378a92215a009c55f0025047628289d0822b0854734410b8bea45ca057d0bf02fd029e05f8368812704bc5a54001860e0002025c5311fb9004e28b84be8007024c0018013015e435c0538a251672042c2b487830f0a37b43e086f11be20bc45118867230a0fd474591ed24021a74096804b1095042e0498b46814f078c4fa4093812641a40498165026e024c2a280af014e148c00190d7010a4cc408980d1012a028495d92c1040e1bbc8fc81c48127000c0578093026e435c486895f1b79024e05780a70a4604dc00190d701260214998811301a202540d8839b043603340a7803f12be13840e2810b0cd6059c96181e90f65042e998808500be28dc0e48a1a814f042c0538115256a41a44ae4115821641a405389688217055c0538137000602bc86b886b1219029e0538545027202bc0498175021610b4959410b81262e9409b83cf000602bc085839b160a2eec10782c719fa2dfc203818b0dde0c4a085c091160a083c1638cef16fe096c1c1825d1d6e30a45dd8cf7076a01fc08e864f10b63efa053c003015e435c523823d0792000c09b80af21ae055c2a18267103e292c241860d0f661eec46187c10eb21d4c30f869d0b823f5480586170902189c517842b089610a405080a70ec60fe44dc849b0cbe034406e857d02161b2403c807f0229099e001823d02ae02bc86b83c9071a292a11ec003015e435c2d04157800602bc86b8a56827304dc09c823d02ae2c0c95a8aee847b04dc09c823d02ae1aba11ec0af012615842f886b91a8e177c5d0820f19fa05d628b821a8273000c09b80af21ae024c0ba83c90272285c1508a1b0c0e23f209cc003027202ba0baca3305be282209cd0d705be295209bc003002602bc86b8137140502be0578b3d015e14fc1788e51168d02be09c80af02ea21ac6024175827205d2057c0af12c204e60098093027208f418d853f1b7a2ac211ecba50ff22e5209cc003047a024c0578949027219c480c87b90e4214ac1e483d91d6e412c1bf89292056253211ec23d04ce0bbc18dd0190ece1ef2177c23d20d2295a133c09320d228d211ec093015e08f44a490190f7a1b3c78442659e5213fa11ec94b128e243a09cc0af12d1045e7c88f4f039902be0018093015e141409c904b022e08f4042933104b2017c177423d822e000c09c904b015e14140098093173226bc2a08aa907ea0f246028bb5204a183417a87b3118637b4395861f04ca099c5b983f91f7e0af406880e923ee278208bc11702720a140578507135e1fe45f74139800602bc2828093027208f40429331022606c41cd805f1dc60bbe5cc81c915f108f60578f970272301495a89ae83e726ec0e64139800602bc28280930a0e04e40429331022606c41bf839b00be3b8c11e81c903e508f651a8ba5256a2e520f9ca1915b20c7458241c9841e30a41228cec836302144dd931e827307245c641178006024c5fa81b106fe0e6c08b8bb918062ff45d08c0d16020f2417a86710c1a083c7f341178272024c30e82ef0126000c12c861903e6045c303833b0ce20b7c3dd8d6715e21d4c13f907a83e7024c16f8ad28363000c09c8093015e14140f9808507b2004c75b81cb047a2ab46018ba1181a2df41e4901904ce0fc40c181b0847b02bc282800303e602140e5813907b23adc0498bf50026158435c8f8504b240bc11e8a651596106c58241f3815e024c4d789df0c12187430c81f305df0b7c57c41f38a0e2fbc5c686711a9106c63da8bb8827304e421881b1149e04e62188139015e000c049853f0a0e07241c08a5714aa0cec3d98ded03e60e6c18d41f3810a267c0f9816702ee060c0b18a3b00760fb4830810a83933cd452341398126004c5448a5105dd045e16f8b04815f02bc0e48117050a04e41e4838d17be12745f9438d8c1a103a142c0850a3a4cc40898095017a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4468476380022fe2288c0010a211d460008b548e77000451c473980022e02396c001175d1cae0008baa8e3f00045f046f780022fc2376c00117911b8e0008b6e8d97000454e46c980022802363c00115191ace0008a868d5f000454946a78002273a34fc00117a919fe0008bc28cdb00045de466380022c7232fc001172118de0008b868c6300045cf462d80022712313c00113cd185e00089768beb00044f445df8002275a2e0c001166d16de0008b2e8b6b00044c945a180022b422bec001158d15ae0008aba8ad30004530456780022b5a2b1c00115bd15860008afe8a8b00045204543800229122a0c00115e914fe0008a148a730004576453780022bea295c00116d5148e0008b768a0f00045af44e38002301a267c00117d112fe0008be4896b00045ed44b180022e2a257c001166507ae1fa880d0f8a1bf434e81eb0d02263a256c3a90efa1d44660431d97120c745d244a38d763ef435c44a1812a0424921449d87d21aa4404449b8c26009a247c5551c0a0882160c2090f9a0b02215c63b0c1218646cf42d385a60b3c4a940ad885628140568a10885702a40558ab886d70dac645442987623d52211c0010c5910760008a5288371554871438d81a243aa1c1c1dd02250da64d486ee860b000458e8b4320322cea178d07705e241d2110c8690441009661d8d451a8200946844277871a24cc5eb426780021af4133422182420882133c89f0c3a234c6a6424184960e02110c21106d2085208ec241023a454c4754171800205c20e4c001126105d60008be6824304e445a90d307be05d413583f920963fb464b80bb18f208840e48267123a19347178295083a04841de426787f22a0471b86b91c5e2242110c13902ea3fb482583df07f209ac45a90d30a361ae41de891d07060c120bac869027222d4110842b02ea099c82585f3043e106c13b8ee709da195a20dc08b091e04f40bb81c484ef05d409c90d304ce412c10a82210be610ac8b783df002249cc20d8ee7080e0ef407b84ed0ca609dc74e441b916a412c2f9821f07be1b541dc8181886210a20bac0010856088409c88b521a6435c1ef904b247e45bc2f9843b043e227c133818120820edc1dc8293017631e40ba807d01ee401a0c0c42306fe22d41ef86a3080e060420d848f027a05dc25690c31f860a52247c3df111a1b9c1494423916a0f7c60a86d510920ee4638418180020604211807d038a1fb40958aed15ae2b4457f854d201110ae0008221027222d486b851d2096187444f90550be6087c7738429038208fc57e44298002168c57e4221827222d48698221083a04f4214842a89073fcc7ab44298442060427f805b00c210b2110c0010272435c44f861d116a434c1ef851d0852412c24180f70dee31e400c8215027a12ac74e81df0a6208c404585031e620882241c13921a60f7c07b8215037a440a110c3810fda08849198652837b06040de805b03be14cc99e44318ca23712216d103042910ae00c80f70ded10a600092e50be23512211c44300fa37aa20fc8c90d39107646683df03be076c4278e1288370f7c29984ab1e062a0209cc8690002234c35e81391dda227c6a6413987be1874863813920be381c05d8ed50b6a32b43318174882f19dc3099194881f00045af859315250fc60008bb6879f0b7459843c987921aa43528bd6879330343568bd8878309ac4c0438d85da0b845a2435187ea0d421c1c0111d52476a1c0c00115f90da6170835980022d021a8c0d50a110cee0008aaa863b1acc5d0431b800218b44b2431580022e72189c7c303ee0bc61d8910a85df0b544b042a180022de2133c215047b000443c421b8002300210ac00112c908460008bd28403000460541e9876207da0f1c26b07b6202c8bb411985ce2c12014c62114a9009e13583fd1cfe08241fe82111c71000e73986528003046400080030052009a091c12302c107462cb8928839309ac4b541b1a23244ba0b7c5cf06f100060008ff724b605ba000c843000212820b7d12102de0b4488f416f800231aa09cc5570c6d036e1fd8f7e80031a8c7fb800101b6108a000d0330001036e06d90511fed036e08c8ff721a631a4351922b0d4e0fb417a911f06fe0c1c55981b1131a0f2c06d81c9041a1dbc09c816f13b604ac28b821b09c23fb42db9281082608cc2c585ef0b2d07267fb86a31566434c63481b1131a072442183d71fda41041dc82930142237c3778ded1d2e44820e4d11f041e33ca0d8cff70d46447c0bf92f310860b1c890417598f2413c00c416fa4323dea097c3b3257d04b607385391c49046e6f886f107a6428c0ea860101423d5a06ed24b1805036e04293310226034405081ed1e1a237a058c5950ef5028e2948aa48053000c0518545016209ac2f5802907ae0fe42b487830f0a38c49288ab08053000c05885eb014615142b487830f0a00a406d800304d6028c9288e6b076238c45ec811b1775036e558914f151100a63c6873b0f0a1e0c05185450de23dec09688df0052489c1e587c11bda000c2f5812f07ea47b4821869d0402125406e80db0ec61b2432f84a2825f2a5c4008ab0816302c409780a30a8a224a058c0a3000605d40d892c5016215145528fbb16d902c61e585450ad21e0c3c28ded0f821d643788df103a204b42408fd50b8a29fc5ab8b7f10fa480434e816f0161) (ReplayFast.packedGroup 6 0xcec1ac81ef0dfa18c66f8862da04a1d8a286c0b31d6e0ed47df80d107fa0ecc1bb8167035a02443518f390a1a14de53982df14c914368189014877f3e4c18a40b3816602421bac8350c610ade5d0820f168902ce7c983fd1d6e0ecc1ba82b707ae26941df86a30c3e18b429b86b701661434751869e8a1b187c3518eb707660f5c1fe85370d6e3edc1bb81670d7e261428646bfa5be2d1c3048bfe816702cc33fc67f0d7e4b3c57946bf8c0e1d0233fcbfd157a183458140b39f6e02cc5fe8b03101e298a059cfb707fa1b540598a231582215c52c40b39f6e0ff436a867f14ce27cc0598a5e8cff410c3e2874f1be219fc8519039142119fe579843f143514de1fe8eb707ae1a8c36a867f0d7e15842b5853f0a7202cc29b469f8d3e093c12e8d628d7f3adc1eb867f06b20b7c271467f9d6e0f5c7c983fd07660dd415b89a50d461b54327867e8d3f36441298d5e8cff1fdc31d463d87fa3ff231dc5610ad614fc95a85388c5b193430c461787fa1c322f5cb3d041e2e622dbc131026a293a2dac6a917dd166e31e8dc88aeb3c4c2ba45458c3a057c4788df919a5141e6bf8d83089e3162267d1cb12a912e628987d706da3faa258c6370d3e1bb4591872a88430fa41f98506882b12c4336871f1d72133a049c77d01261b8a1e1c3c30d522054202402f897200ba166cbc1015628fa015c2cd0c76080c3d0835900560b3431d840101d6080421085eb0b3609ac30f8e351c6e3d1436985d5082a0ad42a285b5186e0ba42d0454585d214fa20ac3c70c7610542a2861711561cea2a2c26b0aa215143168c370f9e1ce43e290f50fe915161f489390142238c09d402b8f420b3431d8415040216dc2cd854500561cac90e87c51be214a433f402b859a1e842db8563084210041358f450baa08042cd85450aa217ac353863b082a1afc71a8e67056a18dc1c881310cfe18144358d9519ae028401547a184f20b3431d8751882a1e82166c2010ea220fc16f82cd0af91d463a883fb0c76224a3a8c82b0d4a1d42059c551016621aa449c0eb0d5a386241fc63b107e0d623a8c63b0d721d0c920875114460b7c29f4751a4820f4c3a887851cea17023a8ce110f661f04166921d0ea1224604281128c473ec460240d98c4641144c28de901b21f12444ca970b262d8a1becce518b2067c6c3406580ca241c1be488782664bd2313c9c920d611742298dac897f0da425f45b58c4e1a9c17485b490fb14cc7af487994ba164c561486f90de2b8a43bc3db11e521ce79d8821087112b60af84ac901716c4405438b87260e2c5d6486f87260e2456c419b9396066c0cb81a519bd066e61a819b184521ae3028fc70a511fa63f48dcc90cf092c571431f81be3f6c18f48578aa2230a429c3992131213e29a8dfa9097384c82b40cf8aa21cd406787368247129409148418d46492c606481190220ba416f85b68e33386407583fb0d5b1ae48aa88730821169601f87b086d30da40ba8249177d0da60ba82d785ae0da22cdc5a50a623e7a2c8c8530aba15544518147096e1b92284d2fb0e3113d627a8d5b0a75092686c80e301ce03441248369030e164433e811303ba14222c8c63b21b2038c2cd8249030e039c35683d703ba16444208eb510961fe484289d50225212e1fd83d70816468c842484187ae217c842481f9cf23d92356c63b0be218ec30c8fb70c7618d431f45098a120b3459c450987e61424166884086d30da43568591878a154c86c80e301ce157483c84a50a76121c44185910b121a343eb46ad9f6e2dcc1b4884f24823edc356881f109604ec3a18a2f16da12042a4813307a62c4c0598fb2909f3edc1b490d901a21a8c427907916ad213e1878b6c8d5b3edc5bf43c58aba19e21b4cfb716c6212c1b4813b1f6e0f142898b72878b3edc83c83c51e762d4a1e2cfb707123cec79e8579145a1a8c31083c522b10da64258fb7136a215c4278fb720f20fa4356836907124074517436986d2289a42bc84f20f23edc31d8ff903f20f2442b82e31611215e42b8b2305c62c1a42bc2e3162910ae213842a909f3edc5b1484b90963edc4278dfd16ad213e42b90d3109d215e1f786ad0a12034483b484f87de41dc06885090d4a2f621b4c369236d212e7db8b6c909304cc09d47a18c321afc3d08d4a894f05dc25341f3821207ca421cb4510831a945a3483d86b2083c18a48398676209e3a1841c903f181c3028b0c8a1b1434551481d8d6e3f023a1c743103a207c10a4823870a0bd43388fcc903f0f640fc908481271db43a88b23012520761ec87430846421201ac03500660c92165c35905960a82363c6c701be1d42000c001056a0e0416dc2db06b1206e17c814907ba3f147a49131030642b41bc81c30a3a316a408c5630ad60b8c29b480d8b5616c432c480990120842405c043087520261c082cf0541200694f81fc8fff141c112872a8ff712ac82690c307660a52291c8170c7e148a3fcc3b3231d09360db824c846b01e411a450f88e200e421c402f88ae143c01747f187fa1a2c4f747ef8e86123a000c00113411fa600092448407000410147e7800226aa09dc00102751f56000889e8f6b000444347ad80024b923d3c00121e11e860008b3e8f3b000487e478d8002461a3c5c00122d11e1e00091348f0b00045884783800229f23bec00113611db60008b7a8ecf)) (q (ReplayFast.packedGroup 6 0xf5c79d903d0a4a224404280bf0222464442d821f00be11dc181829505ee0af2072c26b01460fe4053903d01ca0126024917e81cb05c4053903d07f2028c13586b7137a3ce41eb8f3b022203a46cb83bd0cce039414381c506da22e2143ce710f2a1c3c14940e581ca09ac2b6856f0a7617f448b8486814f0fe4051826b02e21adc4de8f39074a44f40538ce7115e1b5c87a404980fe042464b401580920052126c079049909664228281167108b615b8b0482e3400c06ec3f901461422059c6a51561028e1fc8f93016605c412c80a30d4648ac726809108220d941da855b0d460af415d85fd01ba04ec2bb85530b6e331206ec15f09923ed2051c28704b202cc34080dd014608b452b83cd0d3a1f146f89039149508b605180dd07f202cc340822d0d3a1f143a782b11e720d946f342b1968e2ffc304843e845b028c06e80b30d0208b43e2869c845b09643788df10c523844294813b26822ce2051c0dd050e05c47db80b30d02280c11681711f6e028c55840dd82e20a1c12c83f91f6e02cc3408f931e761874158839b02be037444c86b704320c5a06ecc0d01ba2952158c789181a2ab420f8c02850f05c47c480a11f7a04ac1fc86d506fe1b443ec8f9305620a1c60642b18da205c412c8fb701661a0418c853710aa0ac212cc1711f6e02cc3408f9304b20c1451a8a890da22154102430584b20fe47c986a31c9a28d212cc1711f6e3e4c54480b30d020c347c9817107f209641b283050d3a1f146f88fd901a20aec1da881d174238445d2430d816609641b283f90d021a8c20883b5057a0aec30f80d107ea379435043059f260c143518fed16410c167c9830504d62c82182c0b304b20d941fc82bb01a209c63408fd884b305c47db80b30d023e4c79c80910f121a8c5d0825916422e84340869d0f022e920f9c525112202140f9811084b32a2c5348e11045b1ecc3e08e2a82e30964116817104023e4c138922b077e3fb420e855106b20e0419d883d0bea0fd418642718ec608b410086a304b20c141d6841d23ba0cea12cc22d04b202cc1fc8271247a1062182c7b30f821a8c059868107f20c141da84190d3a0cea20cce1906e23d12182c7b30f8208b412c820101661a047c983f908160a3413883050d3a1b22116c20101661a041fc8e4d0da2073c1168838875b40941ac4377879a0dd634b854d0ec509661fc88cb249e107438c82010aa20f4c1ad8f930d7248ac2fa84e304b21acc331837511f90d6e35284e282f7193c35c417182e205ec19d837f01223ce410080b30d0208b61ac86a30d3a18c43e241719f2603ae18a85f507220e02059c0b301d60802059c171045a02cc60687d914ad02ce7c980b307360fe40b8822d160a073c6068ba513e222640988219168e083c65f8f3b02bd08b60b88fb701660fe4558822d1fda0f5c3518de704d60d7a116c22d16090c6658286d1045b0b7c5a341719e7608b2075c171039e02cc1cd83fd0bea0c640758e2504e21ab218ccf93062a05c431486ef1bda0cec1fa920123da059c068861701660dfc0b885511f260c541c0887106b220f4186d221075a0c343b14305827615443de86cf1fa20c52138c0eb060a1064138865c84b348541ac422d82e202cc12c822d04363e4c3ea861d039e0e6c0af813319950c161fe80eb1c4a0d8c7a2422d84b23e4c059861d02e2073c1cd815f045a0c140988cca860b18746658133173108b61168fed04b205c40e780b307363e4c0af83d306fe0adc2bc82190a0a0c145cc81331f3a094465f43058ce204c42f58cbe856f2be43388ad284b302cc1cd813a845b05c411686a31f260c54925821a845b02cc0b886b70d46073c1cd8f9302be08b412c8b9913ca04c466242599f6e073c0af8253131226fc46a901884a704cc662422d97422104601417182e208b435b86a31f6e02cc1bf8f9304a61b447c484a3014204ac151828704b214da158d24d15e20b7c59c428785462e845fe8b01168a183481282b70f721eec390871506320eb414342a3879a0a8a12ccf9302e208b435186b704a61b4425182c10562034448c8d7304b10ac67c98171045a1a8c35b82530da20444158865b00ae0dda158c2b1058320cc3018b94856323d412cd24d20322fca129cfb7146a280c52a8aaf149508b69798f93146a3e4c7f6821925e6288c679820f1431086610c8ee3006e044a0fec72503f905c60b892f3083905c60b8841d0da20d6416f838082e3138c7c9817102ce0ddc20e86d104b2196c3ea861d06b20c541c0820f19f505c64138171083a034411681910312201a116c0b307361b447c9825901a210241fe83770c2e196c116835b0faa1874671866905620b0467582530ad614e413f84951f41094e1288253184e33a401a85e9011905c605984091f260c141bb841d0da2096432d87d502e10dde059839b1f2640dc074861682e30ddc1ac81710cbe083c29c4377993a338c07485870c3905c630690290f6637b40f7817119c2327467180e90b0e186a182c41d0da21a8c7c9883903de1bf43818df10f96410c30f8ab70cb61f5418292c3035b40942a486f68167024428680b304021adc60640b38a1a02cc75b83b51f7e03441fe83b306ee059c0d680910d463ce434f86b7168a2ab40f786fd1be240945fe469f812202cc75b83b5035a0ff41d9837702ce3efc3518f3901a2) (ReplayFast.packedGroup 6 0x31441ce80b50d46043c092812b02361f14072411b9492046c20e412581a2292419e866b0d261ecc6f687c103da3f543c140b182da1ae402480b11c4e0f84628903d073a05b43518125231615f42b48c2b0a7104969628049207a3ffc49682a0816302d40248e270402314481e839d02da1944214811101721dec0e1812b14921a8c150841d02362672024d2c502da0f5c0248e291d6e0ee4092817f016210c4119814882ff05b435c80491c520ee41eb8295024a3adc962816d0ca204448238149a3160e02092c0491c520ee41eb8eb7258a02d40b686a300f201fc0428231090602842508149052a06042718fcf0b4604920a4c7912472087c0bf8ecd0a45049629f85610a7204562a8886a80930124058c6b902d901260b68407016209ac1eb8049022a0a4c05f92c5052a193445780b504020dfc73883bd024a0522024c26b258a012208ac0b102da101c96281bd20a609ac1eb91130afe0ef408a821e837b02c413580b5258a08040b6840706fe0f5c75380e9077a0e0c0928e710293071420e83f1062a1c8c28b821a8163052405f817f029202e405f80b502da1074058807912da06ec0db80a104021a8c3fd8601222102c60a480b9017e02849628201016a29240b686a3083a0f4c0889047016205fc0f7860121461ef436781d5025606f40e241ef829202fc0bf80b9022202c496280a1040202d4524816d0d4610741e9840707ae0a541dd81ef038a04ac0ea86ef0df21f043df86950faa14bc103833b00c24b6c34e41ef8222411c0dec5170c3a1f543f6838082ff0a4486d828882930f5c0a48299052648e4089414984da0eec089896d0956093205ac0b5116a435c1eb8121029240fc1ce80bb05f631e400c88bd03862fec0de416d842e05b40bf821482db085c10a83d71f820a841eb8f8507e20f5c20883e1077202441ce837f24823e1420e876706760c541c0820107a61544391862b01be0bd4112821b0a2e1d8c24082530c020d5c34086830d0a05b480281ee82db0bd406f816702da13fc21e849f0eb637c438d875f0d3209a4397866f0eed094e2528517077210a414a80bf0172136c10f8c790be6384a10bc2171fda0a8210bd241042e080419d88c10ec5085e10b821502fe107210bc0fd0846048420e41ff8c26085c3398fc882cb489c71988a081b315440b286a501b1079608c8cab03a61f543a181ff032a057c0f282b7149d07963a180fd026a0b0208cc1d30faa04640ff82530ce2079452b83cb109a46d20f2c6b703ca15547c492f32232028498387010dc222cc4108bee84a704643ea82b7132a293a0ffc1ff054627920ffc1d30ce2094c4f8411981fa074c73e83e7023207fc33889f10442295c8d5922683ff03f43ea82b7149e123c4f241199cfa0f9c0e98119180a1aa40ff411983a619c408c8e7c856f301415b89e501fa074c3ea81cf0aa204c47e8815f0dde37b461b8e7d05824c1c65542c19102032c3078c84856f0a8c73e82b71956366416a8b72856f0a8c73e80fd0442293c60281d30d52371c8ad42a383a61f5435b90d31956156c28d92eb17e6293c1fa8a9a84a71f5435b9002840b15547f241d383a62ad473e841f137e08140af8205146a2e940e9868f0d461f542bc8b990266332428c8e79171a330c5ca420583a61a8c3a487d483a7094c3ea81d30d6e107c3a48a350faa094c0e986b7173211844df41d387ca1f5473e820507d20efc7db8b4d03a628d47fc8484840b39f465582b7146a0f943ea8ff9164208141648b4c840b1f542aa820520ae26fa102cff916420f9c5d283c7105e2e0c5ca82050b0a0f0a129cba517420b5c35282531292121c07c8caa84a70b5c2438cab17422e943ea82531ff20a8c35282c084a70b5c5cc8a35083e26fc0af825285af2e845d28b990faa39f418e82d719560f9c1d689bf087e37e45ca860514e21ef4367842b146a0b8c70d88ed230a146c590837f014212ec25e8d2103e6207a215c5551f3e2c845ca8ba117323b6c2928b8d106e10aa1d6ce7d17421f540ca83ad05c62c847fc849485af1f541df83ad0aaa39f45d082d716423e7c24ac2ed12910b5e3ea8e7d17420b8416b8df8875b26fc1d68a34890f0efc4df8ba10e8628d45d283d3173246d437787c10d4a41e490e8b8288c3057c666441f877e32ac3ea8ba51732152420f8a3507a6146c2bc86a30d6e2e545d086210c0a230a20fc8690fa90efe6cc8b4d21a60efa20cc6b7118d0efe73e8ab50faa15745ca851b20ee05f443e80d10c563f5424084fb0eea1f220e9cb991cfa26fc80e8ef103a60efa15bc2b707cb107c4a442b79cfa0f9c5cc8ba50faa0adc4df91b7203a1bbc1bf8ef103a648b41df42b78ab6146c43e90d10dde461425d8d2e83a72e945cc85491cfa0f1c3ea83e51f6e32ac3548e6b0dde1cd43a382b7230a074c8da908f04ba096c25d84bd014226fc230889117190f9673e8b4d07ca2e643ea8419092a121c65544959bfa26fc355901c890f164c5a6443f85da2e8220fce7d05ce08b220ccab51cf90efe5a68e7d05922c821d6cb991cfa46dc37c87bf174a2e8418e852917290db65d08c0d0ce2300a18ccff914050c5e73984fa861b146c0e243058d5219b2181c0d506750bde211831483ff2d640ff42b1813a1322143c399103503967ea82a0814f029c07283f9014609ac0b886b7137a))) (q (q (ReplayFast.packedGroup 6 0x114c182892505a624ea182c30505b22b0a229cae1060a259a228cb5d12a20b4456e444b837607040db8223025215740fb840123aa1f0a094c55d03ee0edc3e1807f096e21f4094422385ae0854111839b05b70844173838085af0e04111839b0d7a088c1cd88d320f206ec3308079073206dc0e0837f0422080419d82db083a223c16b8f4f107a18743ea8d6a85b7234c4d6908f04ce1a0439b84a508950b5e3258f2484cb334467c42238446085404282d7027206dc0e0826485af088c10a81b7038201e44f082d7073a0e040248f4f1d410b5e1d082fb0446085403f807905b60b5c40442db87020b6c108444f87220842111c44d07020124111444d88460e82225ce13078511262248510844f112411340a988b202a221fc45b015110c622b80a880e301c4054442d88aa02a2215c453015110a622880a8884f113c054441f889a02a220ac44b0151101e22e80a887ff146c425436988da0da2143c55b097102be057828687e7153445643ef832a1aaa09ec13d0b210b4e16882d287d704241ff43e581fa1fba1e5c0fd091d088607e8220850b16ac2874249849200aa0f3c3eb03cd052e0a58284878715444c343bf879a3f9a1c7c6a917fd0e261c7838915990ef62d589c6875b12c435343918fce1e14167856a86fb270c00b815c833b06741be438b8a1602a213fc27f0f3d0b0e02e82c28707107419d83f10c160c521b4c13b0a423a1206bc0d501ae296a1adc55b0ae901be03780a886af073c41c434f8af621ca19cc1811eea195a182c2e706090c76565892905b22c02182c2eb05a22d82174c2cf05d22dc2179c1cd15d604ea0b6c1c502d90b8e004801101190b5e0ee885b021d0b563f981d485931904698409d813a043a136c133179906a63109124833b09b40d4819c858311dc15bc82501510abe28380a8802f005c00880fa823b047423f80a88547191c6c4428988e617c2136cc6d03423092134c5b11d49094e1ad820084670e04111c2dd06b1056e1fb815b20821a8c19d82010702477416882a082b7056c15082d10701056e1eb83f705ee04c421181cf032a03f4135905b01d6088c14a815b077a083403682f3244215442b0422384d6184c24d80ed1d25056e13583d70e7e0a54727917d24aa00f4196815b1839000e798800281bb1adc06e421787e217d41c2831483df25a4354895483ab07541c5898313a50756437899680e701cc05441bd88fa189c054418188f2242c054417f8fd602a20bbc427015105d604e8b1e827317cc77340d981564692054cbef01b22cd40bf8a9f01522efc5ef83e902ee0f0a06cc0a9177e05fc54f85b50b262d9c5f780a9177e16d406c895b02fe2a7c0ba8ff9148e06041358e3107620f6c928813883031f1437e873720861a748f6920101ea187c068834f1ca60ff45d8417f81b2256c0548bbf0b6a0fa40ba8fb716ce2fbc1e382c9166a3fe4523862b1faa45643e290ed06fe1fd45c641398e6a22ec5c640d9815204e45df40a982ea03640bf8beb0152291c3a187d9153e2d9c98387010d9a498c5ef40a982ea05fc5f580a9166a220454f83f517de0f4c06c916517bd02a65f7855101b202a45ef860d09221d5c37c90b282ff2fbc35280d902fe2a7c3a18a471c7e2f7a0bfc76501b305d44ad817f06d22a7c0c086a317de03645b383f9014e3cec0518b3517c62ec41e886070a92062c8e640d982ea06045f786a312b605fc1b48a9f1152411406c87c5148e37c47fc8b35204a2f7a0c0c95b02fe0da454f817502e22d9c3128bde82ff05d45f586b70af205fc54f818107ee2ec428d8fb1204227645f1855517de222c523418182ea2fac35b817116ce0fcc726904125f6291c59a8bef171a26445ef417f97d605d435b83fb0e86220485c92fb148e2fbc5ef8b350aa62e3481d8be282ef1aa41bf9025059225043d98bb1245a2d9a0b6c19b027505260a48393072218da0a4c563071e168209cc2e715d1049e2dc84d88173416409c40779e0e049c03b80b9022605dc0318111012a0064780803f023a0d8c2fd81dd0c963a0c0928543095e12d452688f90ca6138a093c0b902ee05f403b8f0706c6018c111816706fe049c00c8125042a4a94780803f023a1b2c3da872d07ea480417a9004824f01dc0938215254a025405a412786c604962ad887d106102e61b1806301723c6205fc3e9078502e603b8f0706c6018c1bf91f50bb617642ea86270172157c0c384f90a6612940928127237e21f410a84b7022612fc05f9066824f14cc2af81270ae2195c3d3412781fa0fec2af91bf081221f49529101055e0c6c54041258abe15cc2ef866d0e3e04943da8eb90401049639683ef0cda1c7c1008415060a07e480e85428173064c09384f90ab605d203bc36300c606dc5c98077106214c42af91931ea2397c72e83a5074e005c1fc83d51d1a44f41de82af0cb901de1b18063172606dc093819301721294741857f00ee3c1c7d2843b172d02e6415808e816b044421640b186b201260b680b5258a04948698049042a02c41fc80b8824b434c0b686a30676046e2c982a0802b0f5c91b8f110b4e005205cc6a307e20c5419d841d0ec60f2c901883a81630c6c024c0491c4e02c403c80b908520bec0ee40b9816201e40248e27076e0e741eb811b01720a4419c411b82da18040248e2707ae080481e83e1076e) (ReplayFast.packedGroup 6 0x9ac1fe82b50d8909861fc826b07ae3b14903927d1c420a4c1308ff0853b0e1c70d4277864a4b540b0422f8f060b442b441fb87ae10341358e4f0659035606a8fdb260d05d606a8de882d31f844e94119995604646fc412587fa09ac8d9410582d20f3c57140d7a0f2021a013c3db21c2009a043c087089a017408b40878382041414e855b01ae14640ba805d01fa07540fd8087233249e4272812500720ed4135906f2596445c6798d6d192a08ec05641fb80aa015c117805b0951049608280d70a3205d402e80fd010e00e48379117024a0afc15e840124f9049602e817501fa466414e81d5024a0ae4855412582ea035c082851901fa0174043803920de445c14e9279024a3ca42d1919903aa11f479e81fb0c9a0a0a0fdc297015a3252092c519007241bc88b855b1f4a12a477b8401057a193c14141058ab6035c28c817500ba03f413b82d304d60b2c0828087233249e47d282930b763a8c1d882bc820b09dc169826b00aa07ec0828124859709ac79384430882466493c8293052e0ec47338e38853b01741d3417580ba035c28c8175074e440c0ce8aeb00164a920bac05d0275049602e83a703aa32ba08bc1d51a1d01760ba8125091e0b2c06b855b00ba014407e811680bb015402e80610bae12a20bac1752205049606b848f0ab60c7416e82cb220621f409281b309f23ca4232829c863b0b7402880fd00ba045e75d811685bb0ffc24742cd979e28fc16683d3112e42c214fc06f186509fe51f81771479093e4068f2081af035c1d380d7027601bc13f824f185907ee20091e103f509fe06b81d4849f03f406b808e83833c3c17382d116c505d602880fd022e035c03e8ebb036e00946878ca301aa2a3a0a0c64f057d045e028848f004a0f2c08b82e707d229941738a1905ce281c5784117891e014401283cb152e045c24780250796290c24782cb004a0f2c06b8141260e1bf45e386f11e9a42ca0a0c0ab01aa041c03582451906017c64940d78282035c02880fd1c3e3a720a0c0d72549045e5068a5d15ca2b540e08ada81af123c01283cb00a203f446d848f004a0f2c07e80d70066031c04540d7822e123c01283cb0596014407e80c701ad041608282ed05ce0502082c0d505ba2a5206bc0d7113a040c082414181aa298a082c0fd0196041461a8c31082a30ba06bc0d705ce29da08bc2cb182632d4054842b080e32c46598f17196d041613590cb018e0ec48ed4025804a0414247802500a203f43c486b7073a06dc07b8fb10c3a0794799410581fa1c1c18e4025891e322401240c59d52058a012c48f07f2389c30e802508160ed479c878909220b2c07e81170936346467d824f020a03140568c90820b346408b8cfb049e071c0e691e107d6332c13f8c90804b123c1fc8e27053e0b2c0db810507ae09ac44c80150ab62a040a0861d02ea07144188597045a0094665417587ae09ac1fc8a81036a13f481a886c828304141eb826b091e0fe47138a81036e124416580fd02ea128c0a0417584d6071479f91e11eb20f941494105891e3cec0ba81b707f2389c30e849f0596014407e8c3b1e6604148af8ebb192105d60db849107f2389c07e84a30282187461d8f33020a48ec6484141836a06dc24783f91c4e0b2c0a0814f0ab61f942f98ed702ea3cca251c48f07f23cec24fce2700a208b465582eb02320db2248c48f07f2389c07e90d71f7a3e243ec81470daa048430e81b70922126e11682eb06d9124607e8ec91e65117e35e88d31a351156698843f1a3d0f9601f8ebc8443108c11042cb8a36123a12ac033006e1fe2028c2cb0a361244165825520ee01546cc80fd23aa022c46383e5094241d41dc83b121a6247c14c86511bfa05f41ff84ed08aa29ec028425584aa146c1654255893612441658dfd07ca366407e845f0d6e247c1d083db20ea05f483b83b904aa475490d445f8596231c978853308bd126e16584958a3638f2248cd9921a60b4a0bac553094a3fac0ba853a85a703f477c82d28597366416580490f390b2e6cc82ca891f03f405842dd85d62972058c381042a0b9c16e80b10421121e3888772890b1d141134483843605dc3b1447f8dfa37b43fa873510e911f68e9917e88f30654047806f181d11b64ae89370c1a25a222cc96912ba24344b0903b126d11463068762889718341ac438b9faa1b8a177d18d1f5a3b92126c7870421088e1c58bcc83830fb428f41b7844604a422c841900fa0214041839d03763ef40db839b038215e44f083ff0d4617cc4bd821f049a3a843d58928849b3a84580412988b204a41268223036e07040dd887d05de3cfc2258399155211848e783fe889718742308aa885df070411181b708a904a611181b7038206ec2ae8dfd0f8604a40fb84010896452446c86790a663bbc22a91cf08c211441778b7288c34bb4573445b88b634ac69e84151a45117668f84311a5d116e22d8429885210c468e445b9a52107c690424d849a116611181b703820c1222bcfe5075714cc7098fa72611093611181b70382115c12641078156035408386dd0dbe37b437883ab21f1115e41088c71c261a8c34091e8849b07040db8223010a09341bf8821118e384c3518681121a26b44aa44558ab6119443e84fa88a7154c26f43058ab621f442383fe849b088c24781bb0aaa077c1d9877f038202dc43e824c85a7)) (q (ReplayFast.packedGroup 6 0x59430081fb2255013e4ae83d30d4a40e43dd87a30ea61ecc3ac87c10c0a153c2408b1b0c4204542e28fd51fc6402c3248499014a107c02780e10db6089a153c6a5061d097e01f811284b70fb487341e785ea0e140f342218b820b1c29c41c98392364c6c0841f1b0907e62c991dd054107c674b833a83d309ac6cb82ba830b0fd41f486ae82434164090415587661f1a0a9c2c706b10526292813a827b101439a87c1071640747ea877c81cf0c6c13340bda56a0d6205cc1131cb2047205bc44b0ec5027e19f8d1105e5024e35a821520b204ec04f816b0126257424080b7063e24fa05bc2151f1202843ec896706de25a204fc7431235024e71182150fb2140203ac74300ea021c05c855d0aaa0bc409e877f03be02f405b859503d1021e03a8743013e08840a4821480eb039c03a831b0126052203ac0e703f2039c20d81430d360f747c3813b0e86061403a8153085e1b9c0aa87c3208e021c2678c2d19fe336c122892322660d4c2ff8d1682ab10bc0c287430016018c04384cf194233fc1538921048a30b20a9c0e70836054c1ee8f870e86096a03ac0e70d3601d2073c74301ae055415880e7042a07c4494425b923e3b2472a41f181421d0c128825b03e2030c1b241f184b60944416839f04be436c67740e782aa039c05e80b707620d72073c82b02aa0304158806b017a05244168ee30e860e7c17780b70aaa04ec0ef81f10f86039c2c38ebf09aa0fbc1168d1883e315540ef87dd03e204420a4c82b02910ac60aa813b05620304415814901823b8c05e882b0e8615544168309073e30b4177838911490ac610a8185186505561d683910efe396c18982cf023e155409d87431d7e0ac426a815507520fbc6fc8d18875b1d0c06b43918e860c4c06b8214862720ac189809302930e440a443138aba15547c3877f0dca0ec407184b30fb90c266d98ed30f8620a40ef42cf8aaa157418942b19f0e0ec42ae85550dca1dfc3ee82b11c0106160c280570fc646643bf41858aba1f0c0fb80550762466a0a4c7430421027e04982150e86124c3ce40938e864a343b08f9f0182027c09585310a7a04ec0fc81491812061410080930b42159c2a08f1f026d06162598184812707e4415809f01821d84946874304022564118839f029204ac04982cf0d521bb431b87ff0ce20f344118d710c020c22167c6a90e55024e1d682cf012501d63a183a6808f091402380750b850fae329863f09c50eae59c83ab168d0f963028bf2815335fc6c380a918b10f3e1c38d1e85970b2c6d143ab8c0a2d121c7c09107910e1e61984271a4d0dbe1f9873316350d961d4926e86c315fc44a800f1cdd0c5e6bf8c59087e3622166c55512e10a7e6d78c75084e368213fc55b1e4e20c49844223a3e60cfc94f85ee833704744e082f2832310b461941799b1632520aec455186502be5cd8133146d006e00d82470276057411180af0ade023c69d8403053e07ba057c0af0036091c09d815d0aa605e473c832b1d1e3ddc43289cd08da183c23c417983fe0d8400d855302ba088c2018579015e091c09d81ff0322066c44d92a50d7619440bc41918036154c0ae8223080602bc12381ff032209fc739831c84ff15e409d8aeb11363a6c95280411db619441408845052e24d2111c01b048e04ec2a98f9304fe15bc1118d2e84ff3e4c13f801b0aa634ec1e489731a3d09fe7c98bc50036154c057827f02ba091c09d817712a201bc16680d11e16041c55442c3871e2f12136caf1160a2afc05f8ae282bb006c2a983291a3e006c0ae856f0aa60b0c69d8f93048e04ec0578d27084e30cc18b8cc504da0e3c0bb86a90c4509b6136827e862f091c00d8553015e482479642c382ba13c483c82470586016c046800700660c5c08742c382ba13c427790790a6214cc08981110586025418bc8e90fe203ea0aec01b0aa60ca40ff801b048e04ec2a980af0a6214cc1b0836515d6057408f9209062d0d9618e83638b9a23a20aec3610036091c09d8553015e2bac0ae803b02250d86123801b0aa602bc17c85310a660eac794818909f20c748e4836f0d161a246f191f3146247c2194cf7710ca044a123c01b0a36060c1cc83ab039507fe22e8d3080370c6c00d8183073207fc7328f9b06f213bc0e541ff8036060c05785310a6613ec28b855880370e1c0ff801b01461af447485d30b9a195a00dc1ff0db2006c35e824680374c7427b801a848f3d2c46981ff0db20e1c1b09079081e351c685824706510d862e685ef0b02169c7f0431d8a6214cc18e41ff934e07fc1c380af1e9619642fb88d3079e0d84345868906ca0f8c01085b310c218ea1b0c5310a6613e429384cd05a107fe1f28f4b070e02bc298853311a60f3c1b085ef0b5a0d8c1b3836509f6149c26881fe86c70f3c7a588d3070e02bc298853309f2140c29384d106c607fe0ff88b10c750d861f283cf070e14d429885330d16172427c85030caa149c26384d106c229348d1887687cb1af41cb868b0b9e006a1cbc2f90d7a17bc1ea8397189d0f3e7a5878b08bd0e1e1018f930d81080e7a584e304060ad440840af8aae15547c980af0216149c17c838709061af44698da6870f0f7486e8e8f25290ca62b48ee90b2615f218ecec109f10b763b692b50f090b4e194908e802f005c44642d19a4e347c20f8d30859731dc2138db08573) (ReplayFast.packedGroup 6 0x21c05e841d1f8a012c060835908a20f4408180d100b206b434b4059806a085408887b31be237b43e080e7202e01647938078820747b437e91410435012e7e28035042a00ac7208325021e044c2998531028603448e28fd90d02012c28184690a4d02f600080bd0401039e37e91ed01ce3a642fa40e780561b1a072c76b0ca902f603681f9017a1d8a043c00100da0f541008035042a01241ce903d1c4e27741db841d1fd21f1437e904323da187c068811121f6021c15582dc81c3000401a821500da435c0a583290faa18742418d24800300047c9800107ee00d410a80a30542038435183151c9a48ac20e82010bea18a43778ded005607c2070c02b006a000419d82150146046a000c21100560cec20188d300da0384000811a81c3100c10083c711a61af41f4840522b21cdc30f8df10caa18041ba40878b2614aa036c8d300d901e63e0901723b20322036c24d00f200d410a820104220f1c073806d08be0b5c2028735022237b41c6407980560cea036c18500570394282806d006a085401584e3040220ac03c8fc5083a040c04380e107f6377c97d837f0ca2145406d8f7d02ce061c25b83810252217c09d8073035e1bac37890b301422114110852a81c3040c07040e78f160e9c22f40878206039c043410380f200d40b9821481cf01e40728035042a145406d8f7d030e13c425b812905a1021e3c586bd01cd01fe094875480f30394282806d0402021c20e83d300f2147403f8ddf01b60dfc0b3821b116e04ea03fc035042a0804043841d07a620ac21088d30f1604f4108407981ca01b401a82150056138c29390d320ee166435e88d300fe04a403c40e582060394097810b1a5d04be09780e5006a085408180e11efa038c09680db030e0064094867d02261d2c230821a825f039408180e100da0fec97d86a30e861074100866b226e212410d40e5806a085408180e100da3df4071812d01b6061c00c812907f64bec3518743083a0804415815909c219ac6ff87b30f820392094c03904bd040e03680350d860852070c0e101d741e41d340e7810e107401a88d3042a20ac210802b09c6080432c86011c360842070c035042a01b46ef882b1011034e73982b680db00d410a882b00da0384069880881c301b401a8215009205cc13340d3a0f20fec1d28e2880db00d410a882b089e434c01a8215043241e4415812d046203ac1d28c1f070101566d98292806b0b6c2118035227e08ca01ac48f047a00d420e82db0bea08cc0ad803505ee1074100833b0c160fc201ac42305b61d0c02a830301fa03dc150803501c2034c30e90d700d9034e02a848f0bea0b6c150803504021d0c18180fd01ee32a42c983150d22079c1f8406d842e0e94650403585b61d0c02a830301fa03dc1ec83f7051a1044351806d006a1de40708c9f055205d2036c2db0e86015407e80f700da034c117405585b61d0c07e842301ce3aa493e848f04ee3aec02a82db00da30ca073c48f05b64bcc35180fd01c2440c01a8779057e187c0ba40e186ae0b6a05ac3a91a1d02ce0598aac80db02d407380e10a3a0e04073806d0be903860738071070102d605a806d01ce0e0205ac0e100d602d409d40e181ce1d0c247806b01fa04ec03780e11c1a03dc7f68f3904c24a9475d844302f606f2070c13b00d603f495292ad240a064c75d806b194a067c07040e78aaa039c82b813a81cf238403740e18206326a05ac39b1e3502c61a88af080cb16c4893401b8036400c032407985963dbc19c4065803601944698d3a80cb48ac00dc18300ca146c05a801b0d7a0fdc05880790146055414640b180ca146c05840b587361af200dc0650a361af400d80650a2e060c07080b51cca060477e843881c3019428d801b016a39940c085b107d616042bf8639014602c205ac51b0a2e060c1bc84ef030216e4120401b80ca145c28d801b03061af41cd80b501c215fc1cb87d5053e13bc3cd40e18bde3b9c0b740b59e0a070a032c18300ca02d40e5839b063a415c35e40b58306019427f80b501c206dc058807901463d1c79140e18d7a02d60c1830480cb060c03281b71f3501960c18e6500ca0de41cd83ff0d7901963458e6f00ca0d0c05a4065830621a482b8f3b038a091c945401b80ca156c467861d0036019603280b101c218742de86bc81c3060c28b86bd0b7a028c1cd8f2303961c9411a406581c202c4073839b02520e64070861d03fa1c9428b812f0cae073c53a85f7037a3cc42c1830107fa3994032412f91a61eb46e58c7d0fd21d44215826b1b6a18f473740e781c2054430e820302a20384073861d05f248ac469929f030607242c68379025e08d47328127059507267258de30b5e1962073c0e707ee4bec30e415181c207ec73281830a2e3fac29884ff0d161a24252922b11a607240a886730406214c26e8021069617da0e4ced5242e07220fdc0e103060de434481fb04a6138c10192170cee09ec71a859a83f7060c4db83790d121a2c0e782f91d9e2a9c53a41cfa42e09ec32c40e19f6203841cc861c81c3038428d8f1a81c3146c0c184568037006c82b40a5842a013c4b386b72006029402789670276038410a86b7039e246c1fd888125f625247d8845881c3085435b894d11163ec44b040a5809e259c83c891b042a1f4409d86b71e96073c4a486290dde37b47d8896108b2)))) (q (q (q (ReplayFast.packedGroup 6 0x214824414d808a17342f8801b0be605341bf812f0b5216ac79385ad02aa0174113818b01ce089429e86a30c9e06d47e492a31aba444c5a8891f0226028411b8ae308c24ae4509414d825e3dc40e5404582aa0174097814b042a13e46f1814d050a1a1c1408129007e01149528276829b052c097821509f209f42f98155029604bc10a84f91bc6172c0a6827d0d1a19942f78477036e0cfc19e83db1f010536097814b029a085427d81b305820a062d5821884fb04bc0c1827b842a090211ec11b047a090e0038dba83a30f9c50341bf848647d202ec12f01ce06fc0aa805d101604ac0978601023a06cc112878f025e039c3518155044e07448dc8a4f17e6082c60241d1829604bc08e808501ce1a8c113890d25ea25a202ec27d0b5e09ec0e881b702aa01743d48d5284ff0d341ca405d84fa04bc073815504f607440db90ad0296021411383270d4618046a98eb5051e03a41f0805d125224344aa8969053a253213ec1d1025e0554032814b010a180411380e70d4605542308a4f17e63014105896084f704bc07381bf02aa18740e881b7025e42b4032821503fe020c12f8ff10b46118457c41d1825e05540e281cd00ee09ec72c8e77025209f495281d084fb09ec0aa85b11cf204bc07382150296118c3288eab09f109ee09780e7023a06fe3288797213d06ee1cc81bf042a06d40a584fb088604fc197814d037608942eb82270be6086408e909f04ce025c952829704ef0a0449b40978196025c6ed42679122025408842638296021205ec0bd1a5d09862f882d08243366c6d5841f1b710006090800084bf09fc000425b859a0002129c30d000105260a48000840b0814000424da5a60002123c419000109069848000847b114c00042359e7e0002119c495000108c61b4800081bb0374000422f86b60002053c0a70001089e434800083e707cc000417182e20002112c3ff000108868108000843713140004219869e000210bc2830001085643e80008423213c000420f878a0002106c8cf000107ae0f58000840f0f2c000420391020002100c42f000107f6975800083f7226400041f98fb200020f8c8210001079e428800083c31f5c00041df8e7a00020e7ce55000107263e9800083874ba400041af9be600020d6cfbd000106ae85c800083274164000418ba0ae00020c2cf87000105fe7c4800082f73ec400041759db600020b9cdfd000105be7fc800082d71f0c000415b8f1200020accf3d0001055679d800082a715ec00041518cf200020a5c55b000105162b680008287144c000413d8a420002097c51b0001048e28c80008237154c000410b8a4a0002081c55d000103a635b800081cf15e400040e18aee000206fc5730001030e2b88000818315bc00040bb8aaa0002042cd2f0176021400088cf065202f669384151a3d02ee7948001010a233c19481fe816f000418c8a728163190c69840878546363a03cc5cd1cca0d0c15f406d8002154c26d406391720002027c00100763cec41085551d3501264b38901009e24aa008ca6501622c02006c3ef0355002600083df0aaa077c000800d1ff20484004800500ce018c4ac81230a264c22004c00112ea00040068ff902420f7c00480110956051408f80490002156c2ec85db0a05012615c8f18801b00047fc8121001a01241d18ef11a1d003600083df0aaa00340ef405988f605fa025ce5b00010036000800d0186396a006c0011ff2048402483a900020f7c2aa81e1017609ac1fe8ff902420aec006837305fe0ae443d8061050d012600083df04d63ef43ec8f390092012c92b8e350dae1e5414a404b87be09ac024835f1e7101260008f391ff204841d2403587aa0d02000c03500021ae201ac00104a634ea015c7971e81007e35483c71335000601a821500961a8c000806d0092016403c841d07e200ac19d8201264217d40b583f5003e187c74c86fd0e021bfc37887170e4e42cc0508ce70542037c1c08225055a0d5203cc3d50e6101661c0804b00020d64351806d009240cc16382a080930004025802b06760fd41f8806d003e1a8c1008035042a0c5417a8059083a154430585f50122012416b838106fe0d6410c811102260b1c10785fb012a0a847e080e9076601e410380870cd6145c25384e1007e216a043c3cd075e09f41df40798faa18743f640598096000403686a325e60a8402c804902a60e0202cc00100da2014025401f87020004025820100b201b435186570bba195403c808720660a847d688170d4601b428483b90bea01e43c683f100560cec30080d1017a02dc3358331003e10741e985510df6096a00fc035042a3f1400f8d52817b0fc42fa80790d4601b481982a1044a00ac19d816b1dfe336205bc6a3006a085481982a1044a17d46ae820d2126044c035825b04c61c4c37f4087800201b4828804a80f3201403640598002012c015833b07ea0fc40368035042a1a8c32a86010cae0804990809100920c5416b83590222044c1e682f5221e02841c082c7041e0a8438e83f912dd012e015833b000201b4100804b00b2107403c804907e2164c15083f907a6062c1ac87b30c5901e601583830be90166025800100da080402c80e1062a0ddc6f8856501cd016602580e1000200d410a804b0402085c02c928d016d016600087d50c3a0e9468c404b800201b41008035042a) (ReplayFast.packedGroup 6 0x39c0dd82150296089434086a30422089c06281d924aa04440688d371fb232aa062c11303f603fc93e80c483f737e469b401f82aa06dc0858183032e0474343807702fa059c1bf824718922b8c532801f1609065e12380190741064605d81f082df02ec074822082b7349c0c88d30813719140cb40338042029c088810f006616b4849809b01ce11cc14485ef0b12039204dcf2901d23aac2f88473006b08540314033804204440878033014e05bc1eb8259013606dc0fd86a301d217c40ad828900f60a5484883bb006a013c0888f2904f500d614482150f6e08d411891fd006908c614487b7042a08d4794922919e608c40d48cb91b6e36a46be8e151b9d08c6655836d08c2205c5b48a2d12fa2dd20fdc1b701ce05ec208847325c2200490483f71aba0e920adc5a701d208c204dc3d702b6102c01590bc8043008404d85a71e8217bc0abc1230179026e010823d01ee026c04a810901f6018413080bd01d203942c081230bdd008611e80f70136270c04a877b214a042407d8061004215fc2e48157037e17c4091897a837f03a432a415782de0f5c1488797017a056c07484110bce050c1ce83b71002482401a402187ae436c010858b037e37143cb80bd01d2105c2f38143049e055c14f41bf80420ee40fd85f1024606fa010c021077207ec130c5f10bda048c78e402184c20f5c6e285a70c2a008405e815b20b60e9408585ee84c30f5c1378dc50c223d0212cc5c91b8108f604d83d7014e0fe41359207047a3c4491b423d84d60fe48fd8f1121e9026e1eb809b014e09ac93e829319ce436a04dc3d701ee270c3588e0b0226003c04d8299046202f40ad847325c108c63cb85ec80e301c40a2846f186501c6097823d046201cc03888fa846304bc11e8231132d095e93e8434847b051423781431eee044a11cc0e9160108de494839312a9029648680a512d108c6037892884530444087805b1005084e40c8037031507fe08480c883d305e459c41c7838a3b2c7568658838b195c4c58654837302347d480330315038605d80e0832f191c6df416b875200346874157846e08b2057c5b7015d05361de82f2827f052c382811b094a14ec1b08437000e001444140bd81d2039a04ec0bd013a055443240df811604fa05ec09d022602f406f413f8f6206f205ec11b1eed027605e81fe8007000c798809d0cad02f61b180bc81bf052c06f413d9e5202f2079ce6503d1026604c814d027a04fc079814589e20b4209ec099029a13c40a68099013a04f40478d27186610b42f88d30827b04f40dc8e791a3e13c41c3409d813205340608651028a050c2748e7903020274109800720c5051604c84f10299026604c805d0275026604c8157029a0304328816b05a20274275409982d6055c3268651029a051406086a3032e0b440a184eb032a18047328099102e0afc0904197829a03040a281570ca205ac0cb82d100c2390c275419782a60b4204cc5f920c602646bc80071c0105ae0a681431cf1055e0ab814d19ba05ac6e1826082d7349c1c38c331a3e10b42698d31198a065c118409d813202748314157829a050c73c815700b617c40ae41578f2e39ba0a9c16b03ee01842008e6309d505360a9814d0ca207fa0a6c1530f2e03cc0a6844705a10536079814c82a71dbc2d88e0f1b86054c0ab81c508122d2430c41c59b8605d40abc6510299054e7cc8dc305e5053608e81551cf104fe0948792824328bc5bf888716e503ce32885f081170224252814b023614ec1b08437138e001411e40899d0a10cc43284350afe178c0de407d80fa021604782b680fb052c03e81bd10ca046c044407d9d0a05ec07485f080af091c0178083005a10f4097814b042a13ec0c180458296037c10a847502a617cc27c402f805a10f4097814b042a13ec27c8183231100b60a5812f010a06540db814d00ae085403e85dd02ae00bc00d808b209210c412f8037008a03cc0e38cd519e613dc016402f836e343c09785dd08ea052c1138155010a01ac0ca8d2f005e33140d9822519ba04fc6808239020e46e430e81c50241055e0a68d1e824304bc0db81c713c6055c8c0407d80fa34c42358d2680fb04bc0a6801b00fa3ca40ff407d842a052c27c813908b5015e0a6812f00ae016c03e801b0242116a016c311005e095c016870b0e52340c13f8d38838b0cd430e41b5802224a20a6c1550d0e052c0978085068e33c40a6814b025e02141a381b71a190536142814b025e02141a38d2b036a0a140a5812f010a0d1c01c81b7032a167c12b81c5228a42b40e38449042a1dc44188799029a16fc2f241c5829604bc0428347036609ea0dac14b025e02141a38daa829b35d46678d51005a1c24224413f8452121c224410795522fcc4b08107149d048627f85cb029612a2079cd890862361a022c429024100660978175025e039c0a6804508d6118c22182fb00ba193c04b813f0032459c0e282f31e4e05f41bf81b5007a03cc245823704d903ce0799103057e24a400ec1b1003906d608988c4812f04bc073864f029a17a4022846b08c6173402e822704ce09d401081b50376071427b82fd0662025a0dac0450b9a05342f4805d025e039c3278275004211ac1338463044e07340e584f705fa0cdc04bc0970315053602285cd029a17ba0c5c29704b10536022812f029605340db805b23e6)) (q (ReplayFast.packedGroup 6 0x8402c821700f616ec84880a30d7501762e3848480b7015c619802100f6012405e80550022085402d825b1a5e017468783a70482343c10a836700c5017601080810022069c0d08cc519ba055474d405b817a00440b540599866015e024806b037a0b042d5812904310156008813a8093048c010402b842a0084088807b057e135c03b8023829613f2010c0210be200ac02480030c9e07fc01085f10092000c32880110046084a024c02b00460f3a015c3630043027401580490182008c0a582d100b6139c121802080570574011c09d02860ca2001c0490056015432a85c90046085c0088d3b003e05ec03f8003029603842f7858101ca343c42281b9074e049495d4055805601241108533042e34ec0a580e102f6169c01180e70022007c17188010bde3b9c0e391c90b9a140c1bd8f6d04aa3cac05a4023809200ac10b8022809305ec008802b042e219432b82d11eea08a2015c21701ce01240a185f100aa05c443282d100561b647504055879234ea024c217002234ec00f85f11602026c04380e7028609a4008821705c6052c07091c90be20b4475a86190092016c01581dd0ff23caa024c01107520e941fb841107ae1862023c4f102a5007e351817b0d46007c1bf838e803f0dfc3518091029603840b480ff0246141400f87fd0726290c5e68bd9054a152c09990c50dea1bcc3a987690982130c296868f0919010e07f8047156202dc05e8a97008602fc5524047956202f454b801313120fa4021901d1552046c07a8737042a0f0a021c0bd152e004c4098988806f37dc71c403387262222018c2e9179500be2388285011e050c04e402d84d638e415f83b100a900ae02d803700410096232803900430044046401d803a007e00186a3042d000e01082c300021a8c001895d011e007c2e68e73068605bc7d1401f805a174c0b7801e8007008c47484450005008616180010d46008405e80dd02f625cc110814b0a66008c53a802d028a46ba011c0231e22071492080328047000406e81bf01ca172447740218586000409d895d00de023c351807d18ce050c4b981810046195463985a7092e17bc60c8a4d04060082011c6a305860004047813b12ba01bc03e814312e606044008c751e2234cc3478bfe803f111c7ba8fa31e6100765fe86a517fd006e343809e802b2e845818a1702ca2bda008c12f000204f2003c6a3156203e460640018022004c2f881550022004c017812f21a6000407e80e703e6099c448811100ba1a8c1bf839d0736417402f8ea3231219ec112803318f2008c00387ed18820db40e982df167a2d1c59384bb026d001e116867f1b9e35ec0238c7e8003089c0088013005e006c1ce8001005619ec8698007045a00c40108ebd0cfe007a003c011002600bc00d839d0736001c00090db0cf61fb40128df8800f173c7838f192516094a000c0130022006c1ce867b073600bc09790d3000a00047c5801524fa00c40038f0713c100560a381ac800f007475182be8003001400380130022006c1ce867b005e04bc8698001002a1ba40788ea3006201646fc83491afa09146404031845a3ccc024401f803e326200dc013025e004401781cb0306073410a80310b9a006c07386a321a606d200dc5ed04be16b48c64011825e0044131801b040a1a8c000801302fe48140d681b3036e064c869904b13c207d40da401b8022010c02b801a80870044012812f04c60292008c06d00220e740218f59073604bc0a5820d042a187412f80cd1bf2025a066c12f037a089c02190d3013a099c44881110252110c06680a701f501b6008805987360092021c12f0239004609c806d025e072c0c181cd0256434c0098227023e052c0b18043008201642798831014a092c0088b010d4a2c12036c12f0396060c0e6812b21a6004c0a7817b0d4612940a581b5106201b48c64139873a04bc8fd839d025604fc09c80130c6a3df40d88ca6827f004c0d4413d802605d209ccc5101ed04ae0f9809c82330ef40ed410d835e3b540f0408b823a022c0de410b852e34540f440ff8d46039a067c013027503160328e771cb20432056c54d0a8e258a041c489019d011614b8f6121b500b6074865680330adc2d281bc8027089c0168019003604bc04e8083121a02b402286a312d2004c0f5891a815b1dbc4328e8521ba10d42198e791a6600142bf846d065637e478c8097847e24a2041c019005a020c219857f086a00140038f7710ca006c097809d029639bc254817d1c3a03fa041c019005a006c097814b023604fc12681e10be6218c27a404582f6006401684330afe10d40028e6f0032006c01684330be604bc117402d803204bc0168045056e3dc400c801b02720892022c019005a04bc09e402d825e04740b982d0803f02b449340198216089c0a5824702aa085400f8197005a07340e5812b02ce060c00c811d0d0e20c4125886714ca286458283e725910066085802d003e07340e5811f042a065c1088155044e052c12380190c3a07640624031837a11dc0218280805b042c10a801f032e055402e82270296091c041802d04c610f412084f903060dc463c91cf0be6011404b9127043e062c25080cb04f204646928ca919f600c4684419784664a3c0b9c43d0059007e0aa810b036e007c11281bb02e6065c2f9811d11ee10ea0ddc10b02aa06dc00f82530666) (ReplayFast.packedGroup 6 0x1f3400680198006194400480cb1a2a006449b400d8022004c00681d50b3a009200cc65100260dac017810a802f039c00285050206079c008800902924c140b380d70056008a007c1cf0021001600180050026023c0458003000a039c10a8013011e0044327807905823c542e58062800b000c009808f002200140078017079e056c93e8f150c5e25e2007c01320f200d2002c14b002213c49828003002613c42778e650286023c0088019001e0014030802d0c2e045a00cc0031ce6227412b815c802f056c14083ce8013000c0088013017601d40c8808f007e0064135800921c2432c019804301e613c401e83b7002e11142e885ef062d010e00180110322004c047803f003209ac86583ce807b000c0a584e7007a2272019c08b0066034a01fc0030322004c04783dd007e010c0458e73010a02241de810c8087000c1ee81910026023c09d81430752003430e8c591b1a01cc116403f80060644009808f027602ec00880050066050c1d4800d12b210d415784f10345006600180bb25620062019c0050116037c1608e6500c2052c0a080c28033000c0098191011e00cc0458e73010a006408c40338006004c0c8808f00ea00440a18efb030a3aec01f8e651e6239cc27784f1058a1ebc01983a7062d00fe001819102863bec009808f079d00f6721853a806f000c056814b0e6a1f7c48d40338022004c1bf8ecf03a900b60088013074e0ea477980690455005e008801306fe407c0ea4011800600b400b801103dd00b60e080118006005c351801100ea06ac1fd811b25f600b200bc01100ea005c0d580e907f6046c97d8003005b1874052802183ca34da00bc1c10042048c00b802b002201d401640318006046c2528fee805b000c4aa890d12d20fa480e80f51c3612744b0811b01062572015c003046d008e0018955121a22144b040218006004400b80750206004c0478d3b0042008c0a180c103ee41e402383b707620e9c0ea82af024e1512011c021002241e40018013011e0e9c0ce4021800600440108013011e01d4081818f074e07540548013038605340cd40218006004c0478075028613c40389079030e0e9c0ea82af0a8a3ac42dc8222802f000c00988fa8023000c07b8011194500563ed908f1435004600181b0801700fc42e40038006180401e80210022052c09181f1042e055410d853d0d46002c32880e9008602e4032906f002a043c068801725a2008c1bf83a700563a8474f841306160f8a015c3f503da1bf46f8887905a649b450d4023802a043c068803d0042048c0058043042e03a400b83f503da1bf46f8801100061a8c0f8853d0276180468780331bc221e200bc0030042055409182170016194405c808101d2004409d80171d3e305c14582d50ba2343a00bc0030042048c0aa82170016194405c81f1002e3a8402b87f6802f0084001812302aa085c00586510172020400a810f10b60344032906f0c9a00f402180e90d4607c4008813b0296086c2568023005a354c01283a7031209c400b4025a55e448c15e4023a22e06241388e12802b002c01081230006055410b865101720194837864d0296086c0849093002a0afc01591170fee0ff40cc8858802b000c010812302aa085c005865101720424032906f0c9a1a8c008813b0296086c30092d1102e0482005c0210246052c10d8155000600f40088023002a0444005837d02d9005600180210f2e008c319815503e200f40628f95024608540a5821b0c02004404092d100620b240128eb5006e1a347c9836d2472099400a40379c263a6c2308c028063048c2d3846b1d56018a012c0210046000c3cb92d10c66055401e80c50c32085c35181230296086c3008011059200947509093021e34c41be803104ba11842098d0e804b2b245708a1714c62c0c00a847f1d2d008e0108123000618640538174802f0ff4472400b8222044c04a803d0ef6002c073815505e6396403b811d0ca23c4401b86188007000c0898111009234bc6198055033e069466e800b1989000e0248021002201ec00b810f000634bc651802508d6347c0298d3102760164687804f00463cbc0264023842a008a027c021000611ac698807b004a347c008804f09ee33142f08d3880b3008400881a1034e33740278cc480af01dc7978e12802f04240108017108a11940014017802e014c02480d101ce1a8c01e8bfd0ca6010c30f8de8802f008423584710212020403d8049007a062c3c8801f1ec2005c7014053816234ca01ec82b00a600f431a8157004100f6029803d0492008411c8216807b00f4029882b0042085c07481a8807b014c7be80e301b6008401e8081031900f609680db105600f402b90a921223b9201ec1131efa038c06d803d0319015e02b824504a2355a02bcc450476314a029d079002200d60ea83a71a1d000e0018cdd0092015401a80531a1d000e02b80350006016c02a804900b2017c02e8d0e80bf0084040801100be083c0ac8e9a80bf047c01080810022464c0a5821b1dba3e4c35d405d9a5e069c6624053834234ba00fcf831ea60b02001c011000631dc00f8c58806b012401a804900a600847d28475042a08642f983670481014e02d805319e616b4755805c80a7017c02d805300ba0d9c8c4405d809200d2029cd2700a6008402e804909fd01768c483450476017202fcd0100b6))) (q (q (ReplayFast.packedGroup 5 0xf3428088c2802b052c0018013002e048c001801312ba00540a180a512c20f640498efb02ee18746fc8da0802b052c0018013002a005e0fe80a4802b000c002809912ba259c699860512d1004e0018955000a000c4ae896703ae25a2008c0051601003e0008206801b080489c8b30801704043a64009860e0024057861d0002057c665836d060e0bac1164009860e1874000815f0012002c098800d001e44dc00e80ab0c0a321c0018af722fa3082007c30707ca0db2006c5511fa21be43df86f50ea60f3434b80d90039002e52780098ce204d4183861d000240b2002c00b002200140fc80088017004400280e9001640cc30e802080170014074817a8013000c0524005800a085c00580050012004c007800d02460554067819b03390036001800d0026474c909806b001e002400280110296048c01880cf042247248be887f1dbe464c7798039020e118430e82b50c1e04140158c8a801f0554001801706fe002400686a3000a003c4ae84810006246c4ae8123006e25544ff8014802f004c1d483a7056a0042007c0030026002400680cb001e474c952400f800600240658e9c801b004c0758003001200440ef81cf000a040c0a880d70026033c015800f019625749828545001a05e44e081230035003600b83b50022077c081930508021934006401780060024002810302a2004c06780d70056151400881df039e003c065895d260a005c2c1857f003205e43268d53053500667a989c1254e0cfa00bc0030012001408181510026033c06b802b0a8a00440ef81cf001e4c140058011002e09cc1599064802f004420091090412003600682bc801f000c00880ed08020024009826b001e151487083db03c6442433a91de801f004400983a7004e0ea2006c0050246063c7938003001600140098eaf0379002e00b8011001a1004327800b20f23c9c71c8013000a07541d3846b08ce163c0678aeb00820062006c003002e1944005800f00c2001423185e9002249f475d8045043a003200bc2170009003e0018005001611ac231846700120044073864f0ca20afc881895d00ce39b44228e530195002e002812300150036328818a8017000c009800b000a17a4073864f0192474c93e82190581002e00480110026003c00b865100160e9c1d482b5001a007c01180d7000609da011c003002636cc8e182c0801b048c002400b800a048c00180170ca2004400780ef0012004c09d800b001a49e414b801901ae00aa006c009001e0044077800b002604ec00680170ca20b047ad829700324a94015400b8006004c6d9925500160b02006c0170c9e004420080050bd2179c71c82bd003e) (ReplayFast.packedGroup 4 0x660028c0c802f00146014015800a2e82008c0051689003e0028a54801b0b94009400b85d6004a003c2d90025000e001800500262ff41758af08007004c001813b0002003c0288013000e295c5ec81d11561001e0098005000e3d34521811517ad001e00982ed0026001452a81d11559000e0098005000e002c00880030e86080400686bb0c320b841d58d4a800700140058011032a000c35d8d3a800700140a5800301760f040d6817f07b20fe42059207007639c41918e371c6a1e940b0867709960722003c0050026002c00880150e860f641fc8007082100560028013002e3032008c01300220054009913905b22c4c02580a10e99005600980050eba2df2005c005002612040058015003210945be401980260b6471f8a2e802b004c008c481084a2dfa005c0050026002c0088c0d11f22d1c00a801785da2f6200ac0050026052c6068fed000e4c140e788a701a20c3c5dd4011800a004c001800b0156045410592b50c022d14135801117ae0f5c79c873f1c9e031c7628ea7065a4762008c01305ce0042005c0050026295452b8605002a002c1768a4280170014009814b14aa120401480d50016280c1539305114e28ea00ac00500061864065860f191d004e002800312ce257400980150d4602944b48743012618142a6891b1292)) (q (ReplayFast.packedGroup 2 0x2c0148025005a2c12014c0290005009600186a307ae3d0c53f925b0005006e01280028027000c35182208013006c7d5802a800b0014004801280630014059402f800a27b2016c765002500ae06c8012805300144214027800a06a2012c0050791008e724801280434594009401fa1de004a00dd0b10025) (q (ReplayFast.packedGroup 1 0x60038019001e0f4c000802f00061a8c7be817b01a2005c86286f50ea6007400280090046007c00a8601004e00448fd917706423772003c007001a) (ReplayFast.packedGroup 0 0xd80010176004a000c0070032000c00783d3000200c41fa80210039)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27371 : (runProg 6 (evenMask 217) (s27371,get4 s27371 0) p27371).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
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
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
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
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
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
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4133 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [12] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  intro h16 h39 h40 h60 h63 h80 h84 h88 h102 h103 h104 h107 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u43 := (R u107 Z2189 107)
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u39 Z2396 39) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u13 := (R (R (R (R Z6317 u16 16) u40 40) u80 80) u104 104)
  have u77 := (R (R (R (R Z6318 u16 16) u40 40) u80 80) u104 104)
  have u125 := (R (R (R (R Z6320 u16 16) u40 40) u80 80) u104 104)
  have u24 := (R (R (R (R (R Z7426 u16 16) u40 40) u80 80) u88 88) u104 104)
  have good : Claims4 f s27371 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4122,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z5068,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1593 93),(R (R Z5844 u60 60) u124 124),(R u93 Z1593 93),(R u93 Z1593 93)⟩,Z2734⟩,⟨⟨Z180,(R (R Z4411 u60 60) u124 124),Z180,Z180⟩,⟨(R u24 Z1108 24),(R Z5233 u126 126),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u45 (R u39 Z1873 39) 45),Z6878,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,Z2999⟩,⟨⟨(R u24 Z356 24),(R Z4752 u84 84),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R u93 Z1293 93),(R (R (R Z5412 u60 60) u84 84) u124 124),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u107 Z2240 107),(R (R (R (R Z7415 u16 16) u40 40) u80 80) u104 104),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3464⟩,⟨⟨(R u107 Z547 107),Z4923,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1414,Z5593,Z1414,Z1414⟩,⟨(R u113 Z2507 113),Z7696,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4178 u60 60) u124 124),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z934,Z5095,Z934,Z934⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6761,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u63 (R u39 Z2795 39) 63)⟩,⟨⟨Z247,(R (R Z4543 u60 60) u124 124),Z247,Z247⟩,⟨(R u24 Z1149 24),(R Z5275 u126 126),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z2083,(R (R Z7071 u16 16) u80 80),Z2083,Z2083⟩,(R u63 (R (R Z3237 u47 47) u61 61) 63)⟩,⟨⟨(R u65 Z440 65),(R Z4785 u84 84),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1335,(R (R Z5440 u60 60) u124 124),Z1335,Z1335⟩,⟨Z2281,(R (R Z7446 u16 16) u80 80),Z2281,Z2281⟩,Z3566⟩,⟨⟨Z575,Z4962,Z575,Z575⟩,⟨(R (R Z1461 u84 84) u124 124),(R (R Z5647 u60 60) u124 124),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u49 Z2527 49),(R (R Z7745 u40 40) u104 104),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4244 u60 60) u124 124),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z993,Z5143,Z993,Z993⟩,⟨(R u107 Z1799 107),Z6799,(R u107 Z1799 107),(R u107 Z1799 107)⟩,(R u24 Z2847 24)⟩,⟨⟨Z287,(R (R Z4615 u102 102) u126 126),Z287,Z287⟩,⟨(R Z1198 u88 88),(R (R Z5325 u84 84) u126 126),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2158,(R (R Z7191 u16 16) u80 80),Z2158,Z2158⟩,(R (R Z3316 u124 124) u126 126)⟩,⟨⟨Z489,(R Z4824 u126 126),Z489,Z489⟩,⟨Z1358,(R (R Z5500 u60 60) u124 124),Z1358,Z1358⟩,⟨(R u45 Z2331 45),(R (R Z7471 u16 16) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3639⟩,⟨⟨Z611,(R Z4989 u126 126),Z611,Z611⟩,⟨(R u29 Z1501 29),(R Z5718 u102 102),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2586 49),(R (R Z7804 u40 40) u104 104),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4342,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1009,(R Z5203 u84 84),Z1009,Z1009⟩,⟨(R Z1844 u40 40),(R (R Z6840 u40 40) u104 104),(R Z1844 u40 40),(R Z1844 u40 40)⟩,(R u113 Z2921 113)⟩,⟨⟨Z321,(R (R (R Z4722 u60 60) u124 124) u126 126),Z321,Z321⟩,⟨(R u24 Z1215 24),(R Z5369 u84 84),(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨Z2186,Z7315,Z2186,Z2186⟩,Z3395⟩,⟨⟨Z509,(R (R Z4886 u60 60) u124 124),Z509,Z509⟩,⟨Z1392,Z5538,Z1392,Z1392⟩,⟨Z2435,Z7521,Z2435,Z2435⟩,Z3703⟩,⟨⟨(R (R Z721 u77 77) u80 80),(R (R Z5027 u102 102) u126 126),(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,⟨Z1553,Z5769,Z1553,Z1553⟩,(R Z2649 u60 60),(R (R Z4040 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4136,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z5075 u84 84),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1645,(R Z5864 u126 126),Z1645,Z1645⟩,Z2750⟩,⟨⟨Z189,(R (R Z4458 u60 60) u124 124),Z189,Z189⟩,⟨Z1127,(R (R Z5244 u60 60) u124 124),Z1127,Z1127⟩,⟨Z1934,(R (R Z6932 u16 16) u80 80),Z1934,Z1934⟩,(R u107 Z3041 107)⟩,⟨⟨Z380,Z4757,Z380,Z380⟩,⟨Z1310,Z5419,Z1310,Z1310⟩,⟨Z2255,(R (R Z7420 u16 16) u80 80),Z2255,Z2255⟩,Z3489⟩,⟨⟨(R u107 Z554 107),(R (R Z4934 u60 60) u124 124),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1419,(R (R Z5605 u60 60) u124 124),Z1419,Z1419⟩,⟨(R u113 Z2511 113),(R (R Z7706 u40 40) u104 104),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4184 u126 126),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z960,Z5104,Z960,Z960⟩,⟨Z1724,(R (R Z6779 u16 16) u80 80),Z1724,Z1724⟩,(R u63 (R u39 Z2804 39) 63)⟩,⟨⟨Z261,(R (R Z4577 u60 60) u124 124),Z261,Z261⟩,⟨(R u24 Z1155 24),(R (R Z5295 u60 60) u124 124),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u109 (R u107 Z2121 107) 109),(R (R Z7079 u16 16) u80 80),(R u109 (R u107 Z2121 107) 109),(R u109 (R u107 Z2121 107) 109)⟩,(R u63 Z3268 63)⟩,⟨⟨(R Z455 u77 77),(R (R (R Z4796 u60 60) u84 84) u124 124),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1344,(R Z5452 u126 126),Z1344,Z1344⟩,⟨(R u45 Z2298 45),(R (R Z7454 u16 16) u80 80),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3585⟩,⟨⟨Z585,Z4967,Z585,Z585⟩,⟨(R (R Z1465 u84 84) u124 124),Z5656,(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u113 Z2550 113),Z7763,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4258 u84 84),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z997,(R Z5160 u102 102),Z997,Z997⟩,⟨Z1818,Z6805,Z1818,Z1818⟩,(R Z2861 u40 40)⟩,⟨⟨(R Z296 u102 102),(R (R Z4663 u60 60) u124 124),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u24 Z1203 24),(R Z5336 u84 84),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2166,(R (R Z7197 u16 16) u80 80),Z2166,Z2166⟩,Z3327⟩,⟨⟨Z497,(R (R Z4835 u60 60) u124 124),Z497,Z497⟩,⟨Z1364,Z5509,Z1364,Z1364⟩,⟨(R u45 Z2335 45),(R (R Z7480 u16 16) u80 80),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3653⟩,⟨⟨Z615,(R (R Z4999 u60 60) u124 124),Z615,Z615⟩,⟨(R u29 Z1505 29),Z5733,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2602 113),(R (R Z7814 u40 40) u104 104),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3884⟩⟩,⟨⟨⟨Z139,(R (R Z4358 u60 60) u124 124),Z139,Z139⟩,⟨(R u29 Z1057 29),Z5209,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1853,Z6849,Z1853,Z1853⟩,(R Z2942 u125 125)⟩,⟨⟨Z332,Z4734,Z332,Z332⟩,⟨(R u24 Z1219 24),(R (R (R Z5379 u60 60) u84 84) u124 124),(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨(R u107 Z2219 107),Z7385,(R u107 Z2219 107),(R u107 Z2219 107)⟩,Z3430⟩,⟨⟨Z513,(R (R (R Z4901 u60 60) u124 124) u126 126),Z513,Z513⟩,⟨Z1400,(R Z5552 u102 102),Z1400,Z1400⟩,⟨(R (R (R Z2459 u16 16) u40 40) u47 47),Z7560,(R (R (R Z2459 u16 16) u40 40) u47 47),(R (R (R Z2459 u16 16) u40 40) u47 47)⟩,Z3710⟩,⟨⟨(R (R (R Z746 u13 13) u16 16) u47 47),(R (R Z5048 u60 60) u124 124),(R (R (R Z746 u13 13) u16 16) u47 47),(R (R (R Z746 u13 13) u16 16) u47 47)⟩,⟨(R u63 (R u29 Z1557 29) 63),(R Z5781 u126 126),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,Z2666,Z4054⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4152,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z906,(R (R Z5079 u84 84) u102 102),Z906,Z906⟩,⟨(R (R Z1656 u80 80) u88 88),(R (R Z6723 u40 40) u104 104),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,Z2764⟩,⟨⟨(R Z193 u84 84),Z4486,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1140,(R Z5259 u102 102),Z1140,Z1140⟩,⟨(R Z1948 u40 40),(R (R Z6943 u16 16) u80 80),(R Z1948 u40 40),(R Z1948 u40 40)⟩,Z3171⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z4769,(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨Z1321,Z5426,Z1321,Z1321⟩,⟨(R (R Z2267 u43 43) u60 60),(R (R Z7437 u16 16) u80 80),(R (R Z2267 u43 43) u60 60),(R (R Z2267 u43 43) u60 60)⟩,Z3506⟩,⟨⟨(R u107 Z558 107),(R (R Z4943 u84 84) u102 102),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1427,(R Z5620 u102 102),Z1427,Z1427⟩,⟨(R u113 Z2515 113),Z7718,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3773⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4206,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z983 u84 84),Z5120,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1753,(R (R Z6784 u16 16) u80 80),Z1753,Z1753⟩,(R (R Z2834 u103 103) u127 127)⟩,⟨⟨Z265,(R Z4594 u102 102),Z265,Z265⟩,⟨Z1187,(R (R (R Z5310 u60 60) u124 124) u126 126),Z1187,Z1187⟩,⟨Z2138,(R (R Z7129 u40 40) u104 104),Z2138,Z2138⟩,Z3278⟩,⟨⟨Z471,Z4801,Z471,Z471⟩,⟨Z1348,(R (R Z5461 u60 60) u124 124),Z1348,Z1348⟩,⟨(R u109 Z2313 109),(R (R (R (R Z7462 u16 16) u40 40) u80 80) u104 104),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3594⟩,⟨⟨(R Z591 u16 16),Z4974,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u93 Z1484 93),(R (R Z5669 u60 60) u124 124),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2554 113),(R (R Z7775 u40 40) u104 104),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4298 u84 84),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u24 Z1001 24),(R Z5176 u126 126),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1826,Z6812,Z1826,Z1826⟩,Z2877⟩,⟨⟨Z300,(R (R Z4697 u60 60) u124 124),Z300,Z300⟩,⟨(R u24 Z1207 24),(R Z5347 u84 84),(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨Z2175,(R (R Z7240 u40 40) u104 104),Z2175,Z2175⟩,Z3339⟩,⟨⟨Z501,Z4852,Z501,Z501⟩,⟨Z1376,Z5521,Z1376,Z1376⟩,⟨(R u45 Z2339 45),Z7492,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3674⟩,⟨⟨(R (R Z694 u13 13) u16 16),Z5008,(R (R Z694 u13 13) u16 16),(R (R Z694 u13 13) u16 16)⟩,⟨(R u29 Z1509 29),Z5743,(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u113 Z2612 113),Z3984⟩⟩,⟨⟨⟨Z160,(R Z4363 u126 126),Z160,Z160⟩,⟨(R u93 Z1082 93),Z5218,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1860,(R (R Z6858 u40 40) u104 104),Z1860,Z1860⟩,Z2965⟩,⟨⟨Z347,Z4738,Z347,Z347⟩,⟨(R u24 Z1226 24),(R (R (R (R Z5387 u60 60) u84 84) u102 102) u124 124),(R u24 Z1226 24),(R u24 Z1226 24)⟩,⟨(R u107 Z2224 107),(R (R Z7402 u16 16) u80 80),(R u107 Z2224 107),(R u107 Z2224 107)⟩,Z3452⟩,⟨⟨(R Z536 u43 43),Z4907,(R Z536 u43 43),(R Z536 u43 43)⟩,⟨Z1406,Z5568,Z1406,Z1406⟩,⟨(R Z2482 u104 104),Z7585,(R Z2482 u104 104),(R Z2482 u104 104)⟩,Z3730⟩,⟨⟨Z767,(R (R (R Z5054 u60 60) u124 124) u126 126),Z767,Z767⟩,⟨(R u29 Z1567 29),(R Z5797 u102 102),(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R (R Z2679 u84 84) u124 124),(R Z4087 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4163,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z930 u84 84),(R (R (R Z5085 u60 60) u84 84) u124 124),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6740 u40 40) u104 104),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R (R Z2784 u102 102) u126 126)⟩,⟨⟨(R u65 Z227 65),(R Z4519 u102 102),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1145 u88 88),(R Z5266 u126 126),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R (R (R u39 Z1998 39) u40 40) u47 47),Z7028,(R (R (R u39 Z1998 39) u40 40) u47 47),(R (R (R u39 Z1998 39) u40 40) u47 47)⟩,(R Z3183 u61 61)⟩,⟨⟨(R u1 Z415 1),Z4777,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1328,(R Z5434 u102 102),Z1328,Z1328⟩,⟨(R u107 Z2273 107),(R (R Z7441 u16 16) u80 80),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3545⟩,⟨⟨Z568,(R (R Z4950 u84 84) u126 126),Z568,Z568⟩,⟨Z1442,(R (R Z5635 u60 60) u124 124),Z1442,Z1442⟩,⟨(R u113 Z2519 113),Z7735,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4220 u102 102),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z988,Z5133,Z988,Z988⟩,⟨Z1762,(R (R Z6788 u16 16) u80 80),Z1762,Z1762⟩,(R (R Z2839 u103 103) u127 127)⟩,⟨⟨Z276,(R Z4608 u102 102),Z276,Z276⟩,⟨Z1194,(R (R Z5318 u84 84) u102 102),Z1194,Z1194⟩,⟨Z2151,Z7167,Z2151,Z2151⟩,(R (R (R Z3311 u124 124) u126 126) u127 127)⟩,⟨⟨Z478,(R Z4811 u126 126),Z478,Z478⟩,⟨Z1354,(R (R (R Z5478 u60 60) u102 102) u124 124),Z1354,Z1354⟩,⟨(R u109 Z2319 109),(R (R (R (R Z7466 u16 16) u40 40) u80 80) u104 104),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3618⟩,⟨⟨Z600,Z4979,Z600,Z600⟩,⟨(R u93 Z1490 93),(R (R Z5702 u60 60) u124 124),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2558 113),(R (R Z7797 u40 40) u104 104),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4308 u84 84) u126 126),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1005,(R Z5193 u84 84),Z1005,Z1005⟩,⟨Z1833,(R (R Z6831 u40 40) u104 104),Z1833,Z1833⟩,(R (R Z2892 u88 88) u104 104)⟩,⟨⟨Z314,(R Z4702 u126 126),Z314,Z314⟩,⟨(R u24 Z1211 24),(R (R (R Z5360 u60 60) u84 84) u124 124),(R u24 Z1211 24),(R u24 Z1211 24)⟩,⟨Z2182,(R (R Z7294 u16 16) u80 80),Z2182,Z2182⟩,Z3372⟩,⟨⟨Z505,Z4863,Z505,Z505⟩,⟨Z1383,(R Z5530 u126 126),Z1383,Z1383⟩,⟨(R (R Z2381 u102 102) u126 126),Z7498,(R (R Z2381 u102 102) u126 126),(R (R Z2381 u102 102) u126 126)⟩,Z3680⟩,⟨⟨Z715,(R (R Z5018 u60 60) u124 124),Z715,Z715⟩,⟨(R u93 Z1529 93),(R (R (R Z5750 u60 60) u124 124) u126 126),(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R u113 Z2616 113),Z4023⟩⟩,⟨⟨⟨Z172,Z4380,Z172,Z172⟩,⟨Z1095,(R Z5226 u102 102),Z1095,Z1095⟩,⟨(R Z1867 u104 104),Z6863,(R Z1867 u104 104),(R Z1867 u104 104)⟩,(R (R Z2995 u124 124) u126 126)⟩,⟨⟨(R Z351 u103 103),Z4747,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨(R u93 Z1281 93),(R (R (R Z5400 u60 60) u84 84) u124 124),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u107 Z2236 107),(R (R Z7406 u16 16) u80 80),(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3458⟩,⟨⟨Z543,Z4917,Z543,Z543⟩,⟨Z1410,(R (R Z5578 u60 60) u124 124),Z1410,Z1410⟩,⟨(R (R Z2486 u80 80) u104 104),Z7622,(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,Z3737⟩,⟨⟨(R (R Z774 u77 77) u80 80),Z5062,(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨(R u93 Z1581 93),(R (R (R Z5808 u60 60) u102 102) u124 124),(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u113 Z2713 113),(R (R Z4111 u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4124,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z5070 u60 60) u124 124),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1606,(R (R Z5847 u60 60) u124 124),Z1606,Z1606⟩,Z2742⟩,⟨⟨Z182,(R (R Z4412 u60 60) u124 124),Z182,Z182⟩,⟨(R u24 Z1111 24),Z5236,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u45 (R u39 Z1885 39) 45),(R (R Z6893 u40 40) u104 104),(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,(R u63 Z3012 63)⟩,⟨⟨(R u24 Z359 24),Z4753,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R u93 Z1299 93),(R (R Z5413 u84 84) u126 126),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u107 Z2241 107),(R (R Z7416 u16 16) u80 80),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3465⟩,⟨⟨(R u107 Z548 107),Z4926,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1415,(R (R Z5595 u60 60) u124 124),Z1415,Z1415⟩,⟨(R u113 Z2508 113),(R (R Z7697 u40 40) u104 104),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3758⟩⟩,⟨⟨⟨Z35,(R (R Z4179 u60 60) u124 124),Z35,Z35⟩,⟨Z936,(R (R Z5099 u60 60) u124 124),Z936,Z936⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6764 u16 16) u80 80),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u63 Z2796 63)⟩,⟨⟨Z255,(R (R Z4544 u60 60) u124 124),Z255,Z255⟩,⟨(R u24 Z1151 24),(R Z5281 u102 102),(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨(R Z2107 u43 43),(R (R (R (R Z7074 u16 16) u40 40) u80 80) u104 104),(R Z2107 u43 43),(R Z2107 u43 43)⟩,Z3264⟩,⟨⟨(R u65 Z441 65),(R Z4787 u84 84),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1336,(R Z5441 u126 126),Z1336,Z1336⟩,⟨Z2283,(R (R Z7447 u16 16) u80 80),Z2283,Z2283⟩,Z3569⟩,⟨⟨Z579,(R (R Z4963 u60 60) u124 124),Z579,Z579⟩,⟨(R Z1462 u124 124),(R Z5648 u126 126),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u49 Z2528 49),(R (R Z7747 u40 40) u104 104),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4246 u126 126),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u24 Z994 24),(R (R Z5145 u60 60) u124 124),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R u107 Z1800 107),Z6800,(R u107 Z1800 107),(R u107 Z1800 107)⟩,(R u24 Z2853 24)⟩,⟨⟨Z290,(R (R Z4616 u102 102) u126 126),Z290,Z290⟩,⟨(R Z1199 u88 88),(R Z5329 u84 84),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2160,(R (R Z7192 u16 16) u80 80),Z2160,Z2160⟩,Z3317⟩,⟨⟨Z491,Z4827,Z491,Z491⟩,⟨Z1359,(R Z5501 u126 126),Z1359,Z1359⟩,⟨(R u45 Z2332 45),(R (R Z7473 u16 16) u80 80),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3645⟩,⟨⟨(R Z612 u80 80),Z4991,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1502 29),(R Z5720 u102 102),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2588 49),(R (R Z7807 u40 40) u104 104),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4355,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1013,(R Z5204 u84 84),Z1013,Z1013⟩,⟨Z1847,Z6841,Z1847,Z1847⟩,(R u113 Z2928 113)⟩,⟨⟨Z328,(R (R (R Z4723 u60 60) u124 124) u126 126),Z328,Z328⟩,⟨(R u24 Z1216 24),(R (R (R Z5370 u60 60) u84 84) u124 124),(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨Z2187,Z7317,Z2187,Z2187⟩,Z3417⟩,⟨⟨Z510,(R Z4887 u126 126),Z510,Z510⟩,⟨Z1394,(R (R Z5539 u60 60) u124 124),Z1394,Z1394⟩,⟨(R (R Z2456 u40 40) u47 47),Z7552,(R (R Z2456 u40 40) u47 47),(R (R Z2456 u40 40) u47 47)⟩,Z3704⟩,⟨⟨(R Z722 u77 77),Z5038,(R Z722 u77 77),(R Z722 u77 77)⟩,⟨(R u29 Z1554 29),(R (R Z5771 u60 60) u124 124),(R u29 Z1554 29),(R u29 Z1554 29)⟩,Z2651,(R Z4042 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4138,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z5076 u84 84),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R (R Z5866 u60 60) u124 124) u126 126),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,Z2751⟩,⟨⟨(R Z190 u84 84),(R (R Z4459 u60 60) u124 124),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1128,(R Z5245 u126 126),Z1128,Z1128⟩,⟨Z1943,(R (R Z6935 u16 16) u80 80),Z1943,Z1943⟩,(R u107 Z3045 107)⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4761,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1311,Z5420,Z1311,Z1311⟩,⟨Z2257,(R (R Z7422 u16 16) u80 80),Z2257,Z2257⟩,Z3493⟩,⟨⟨Z555,(R Z4935 u126 126),Z555,Z555⟩,⟨Z1421,Z5612,Z1421,Z1421⟩,⟨(R u113 Z2512 113),(R (R Z7707 u40 40) u104 104),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4196,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z979,(R Z5106 u102 102),Z979,Z979⟩,⟨Z1725,(R (R Z6780 u16 16) u80 80),Z1725,Z1725⟩,(R u63 (R u39 Z2807 39) 63)⟩,⟨⟨Z262,(R (R Z4579 u60 60) u124 124),Z262,Z262⟩,⟨(R u24 Z1158 24),(R (R Z5304 u60 60) u124 124),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u109 (R u107 Z2122 107) 109),(R (R Z7081 u16 16) u80 80),(R u109 (R u107 Z2122 107) 109),(R u109 (R u107 Z2122 107) 109)⟩,(R u63 Z3272 63)⟩,⟨⟨Z459,(R (R Z4797 u84 84) u126 126),Z459,Z459⟩,⟨Z1345,(R Z5455 u102 102),Z1345,Z1345⟩,⟨(R u45 Z2299 45),(R (R Z7455 u16 16) u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3589⟩,⟨⟨(R Z588 u16 16),Z4968,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u29 Z1468 29),Z5658,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u113 Z2551 113),(R (R Z7769 u40 40) u104 104),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3857⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4261 u84 84),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z998,(R (R (R Z5162 u60 60) u102 102) u124 124),Z998,Z998⟩,⟨Z1820,Z6807,Z1820,Z1820⟩,Z2867⟩,⟨⟨(R Z297 u102 102),(R (R Z4664 u60 60) u124 124),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u24 Z1204 24),(R (R (R Z5337 u60 60) u84 84) u124 124),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z2171,(R (R Z7199 u16 16) u80 80),Z2171,Z2171⟩,Z3331⟩,⟨⟨Z498,(R Z4836 u126 126),Z498,Z498⟩,⟨Z1368,Z5516,Z1368,Z1368⟩,⟨(R u45 Z2336 45),(R (R Z7482 u16 16) u80 80),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3656⟩,⟨⟨(R Z616 u80 80),(R Z5000 u126 126),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u29 Z1506 29),Z5734,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2603 113),Z7822,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3885⟩⟩,⟨⟨⟨Z141,(R (R Z4359 u60 60) u124 124),Z141,Z141⟩,⟨(R u93 Z1070 93),Z5211,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1854,Z6850,Z1854,Z1854⟩,Z2946⟩,⟨⟨Z334,(R Z4735 u84 84),Z334,Z334⟩,⟨(R u24 Z1220 24),(R (R Z5380 u84 84) u126 126),(R u24 Z1220 24),(R u24 Z1220 24)⟩,⟨(R u107 Z2220 107),Z7392,(R u107 Z2220 107),(R u107 Z2220 107)⟩,Z3433⟩,⟨⟨Z518,Z4904,Z518,Z518⟩,⟨Z1401,(R Z5554 u102 102),Z1401,Z1401⟩,⟨(R (R (R Z2460 u16 16) u40 40) u47 47),Z7565,(R (R (R Z2460 u16 16) u40 40) u47 47),(R (R (R Z2460 u16 16) u40 40) u47 47)⟩,Z3712⟩,⟨⟨(R (R (R Z747 u13 13) u16 16) u47 47),(R Z5049 u126 126),(R (R (R Z747 u13 13) u16 16) u47 47),(R (R (R Z747 u13 13) u16 16) u47 47)⟩,⟨(R u29 Z1564 29),(R (R Z5783 u60 60) u124 124),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R Z2675 u124 124),Z4068⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4155 u102 102),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z907,(R Z5081 u84 84),Z907,Z907⟩,⟨(R (R Z1657 u80 80) u88 88),(R (R Z6733 u16 16) u80 80),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,Z2773⟩,⟨⟨(R u1 Z195 1),Z4498,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1142 u88 88),Z5263,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1949,(R (R Z6963 u40 40) u104 104),Z1949,Z1949⟩,(R Z3179 u61 61)⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),Z4771,(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1322,(R (R Z5428 u60 60) u124 124),Z1322,Z1322⟩,⟨(R u107 Z2269 107),(R (R Z7438 u16 16) u80 80),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3510⟩,⟨⟨Z559,(R Z4947 u84 84),Z559,Z559⟩,⟨Z1430,(R Z5621 u102 102),Z1430,Z1430⟩,⟨(R u113 Z2516 113),Z7722,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3774⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4208,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z984 u84 84),Z5123,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R Z1759 u102 102),(R (R (R (R Z6785 u16 16) u40 40) u80 80) u104 104),(R Z1759 u102 102),(R Z1759 u102 102)⟩,(R Z2835 u127 127)⟩,⟨⟨Z267,(R Z4595 u102 102),Z267,Z267⟩,⟨Z1190,(R Z5313 u84 84),Z1190,Z1190⟩,⟨Z2145,(R (R Z7137 u40 40) u104 104),Z2145,Z2145⟩,Z3279⟩,⟨⟨Z472,Z4802,Z472,Z472⟩,⟨Z1349,Z5468,Z1349,Z1349⟩,⟨(R u109 Z2314 109),(R (R (R (R Z7463 u16 16) u40 40) u80 80) u104 104),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3613⟩,⟨⟨Z593,Z4975,Z593,Z593⟩,⟨(R u93 Z1485 93),(R (R (R Z5677 u60 60) u102 102) u124 124),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2555 113),Z7776,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3873⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R Z4302 u60 60) u84 84) u124 124),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u24 Z1002 24),(R (R Z5184 u60 60) u124 124),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1827,Z6814,Z1827,Z1827⟩,(R (R Z2889 u88 88) u104 104)⟩,⟨⟨Z308,(R (R Z4698 u60 60) u124 124),Z308,Z308⟩,⟨(R u24 Z1208 24),(R (R (R Z5349 u60 60) u84 84) u124 124),(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨Z2177,Z7245,Z2177,Z2177⟩,Z3351⟩,⟨⟨Z502,Z4855,Z502,Z502⟩,⟨Z1380,Z5525,Z1380,Z1380⟩,⟨(R u109 Z2356 109),Z7494,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3675⟩,⟨⟨(R (R Z695 u13 13) u16 16),(R (R Z5009 u60 60) u124 124),(R (R Z695 u13 13) u16 16),(R (R Z695 u13 13) u16 16)⟩,⟨(R u29 Z1510 29),(R (R Z5744 u60 60) u124 124),(R u29 Z1510 29),(R u29 Z1510 29)⟩,(R u113 Z2613 113),(R Z3986 u84 84)⟩⟩,⟨⟨⟨Z161,(R Z4364 u126 126),Z161,Z161⟩,⟨(R u93 Z1083 93),(R (R Z5219 u60 60) u124 124),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1864,(R (R Z6859 u40 40) u104 104),Z1864,Z1864⟩,Z2992⟩,⟨⟨(R Z348 u103 103),Z4740,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1254,(R (R (R Z5388 u84 84) u102 102) u126 126),Z1254,Z1254⟩,⟨(R u107 Z2230 107),(R (R (R (R Z7403 u16 16) u40 40) u80 80) u104 104),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3454⟩,⟨⟨Z539,Z4909,Z539,Z539⟩,⟨Z1407,(R (R Z5569 u60 60) u124 124),Z1407,Z1407⟩,⟨(R (R Z2483 u80 80) u104 104),Z7587,(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,Z3732⟩,⟨⟨(R (R Z771 u77 77) u80 80),(R Z5057 u84 84),(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,⟨(R u63 (R u29 Z1568 29) 63),(R (R (R Z5799 u60 60) u102 102) u124 124),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,(R (R Z2680 u84 84) u124 124),Z4094⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4175,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z931 u84 84),(R (R Z5086 u84 84) u126 126),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6749 u16 16) u80 80),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R (R Z2785 u102 102) u126 126)⟩,⟨⟨(R u65 Z232 65),(R Z4520 u102 102),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1146,Z5270,Z1146,Z1146⟩,⟨(R (R (R u39 Z1999 39) u40 40) u47 47),(R (R Z7053 u16 16) u80 80),(R (R (R u39 Z1999 39) u40 40) u47 47),(R (R (R u39 Z1999 39) u40 40) u47 47)⟩,(R u63 (R (R Z3232 u47 47) u61 61) 63)⟩,⟨⟨(R u1 Z420 1),(R (R Z4781 u60 60) u124 124),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1329,Z5436,Z1329,Z1329⟩,⟨(R u107 Z2275 107),(R (R Z7443 u16 16) u80 80),(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3555⟩,⟨⟨Z569,Z4952,Z569,Z569⟩,⟨Z1445,(R Z5636 u126 126),Z1445,Z1445⟩,⟨(R u113 Z2521 113),(R (R Z7741 u40 40) u104 104),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4226,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u24 Z990 24),(R (R Z5135 u60 60) u124 124),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R Z1763 u102 102),(R (R Z6790 u16 16) u80 80),(R Z1763 u102 102),(R Z1763 u102 102)⟩,Z2840⟩,⟨⟨Z281,(R (R (R Z4610 u60 60) u102 102) u124 124),Z281,Z281⟩,⟨(R Z1195 u88 88),(R Z5322 u84 84),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2152,(R (R Z7173 u16 16) u80 80),Z2152,Z2152⟩,(R (R (R Z3312 u124 124) u126 126) u127 127)⟩,⟨⟨Z483,Z4815,Z483,Z483⟩,⟨Z1355,Z5489,Z1355,Z1355⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R (R (R Z7467 u16 16) u40 40) u80 80) u104 104),(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R u109 (R Z2328 u77 77) 109) u125 125)⟩,Z3619⟩,⟨⟨Z605,Z4980,Z605,Z605⟩,⟨(R u93 Z1493 93),(R (R (R Z5705 u60 60) u124 124) u126 126),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2577 49),(R (R Z7798 u40 40) u104 104),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3877⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4314,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u24 Z1006 24),(R Z5194 u84 84),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1834,Z6833,Z1834,Z1834⟩,(R u49 Z2895 49)⟩,⟨⟨(R u39 Z315 39),(R (R Z4711 u60 60) u124 124),(R u39 Z315 39),(R u39 Z315 39)⟩,⟨(R u24 Z1212 24),(R (R Z5364 u84 84) u102 102),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z2183,(R (R Z7296 u16 16) u80 80),Z2183,Z2183⟩,Z3385⟩,⟨⟨Z506,(R (R Z4865 u60 60) u124 124),Z506,Z506⟩,⟨Z1388,(R Z5533 u102 102),Z1388,Z1388⟩,⟨(R u109 (R u107 Z2409 107) 109),Z7500,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3682⟩,⟨⟨(R (R Z718 u77 77) u80 80),(R Z5024 u102 102),(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,⟨(R u93 Z1531 93),(R Z5756 u102 102),(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u113 Z2617 113),Z4035⟩⟩,⟨⟨⟨Z174,Z4406,Z174,Z174⟩,⟨(R u24 Z1098 24),Z5228,(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z1868,Z6871,Z1868,Z1868⟩,(R Z2996 u124 124)⟩,⟨⟨(R Z352 u103 103),(R (R Z4748 u60 60) u124 124),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u93 Z1286 93),(R Z5408 u84 84),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u107 Z2237 107),(R (R Z7408 u16 16) u80 80),(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3460⟩,⟨⟨Z544,(R (R Z4918 u60 60) u124 124),Z544,Z544⟩,⟨Z1411,(R Z5579 u126 126),Z1411,Z1411⟩,⟨(R (R Z2487 u80 80) u104 104),Z7624,(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,Z3738⟩,⟨⟨(R Z776 u77 77),Z5063,(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R u93 Z1582 93),(R (R Z5809 u102 102) u126 126),(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u113 Z2714 113),(R (R Z4112 u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4133,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z5073 u84 84),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1629 u16 16),(R (R (R Z5850 u60 60) u124 124) u126 126),(R Z1629 u16 16),(R Z1629 u16 16)⟩,Z2748⟩,⟨⟨Z185,(R Z4416 u126 126),Z185,Z185⟩,⟨Z1114,(R Z5238 u102 102),Z1114,Z1114⟩,⟨(R u109 Z1917 109),(R (R Z6902 u16 16) u80 80),(R u109 Z1917 109),(R u109 Z1917 109)⟩,(R u63 Z3017 63)⟩,⟨⟨(R u24 Z365 24),Z4754,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1304,(R (R (R (R Z5415 u60 60) u84 84) u124 124) u126 126),Z1304,Z1304⟩,⟨Z2242,(R (R Z7417 u16 16) u80 80),Z2242,Z2242⟩,Z3467⟩,⟨⟨Z550,Z4932,Z550,Z550⟩,⟨Z1416,(R Z5599 u102 102),Z1416,Z1416⟩,⟨(R u113 Z2509 113),Z7704,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4180 u60 60) u124 124),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z941,(R Z5100 u126 126),Z941,Z941⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6771 u40 40) u104 104),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u39 Z2797 39)⟩,⟨⟨Z256,(R Z4548 u126 126),Z256,Z256⟩,⟨(R u24 Z1152 24),(R (R (R Z5282 u60 60) u102 102) u124 124),(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨(R u109 (R u107 Z2110 107) 109),(R (R Z7075 u16 16) u80 80),(R u109 (R u107 Z2110 107) 109),(R u109 (R u107 Z2110 107) 109)⟩,(R u63 Z3266 63)⟩,⟨⟨(R u65 Z446 65),(R Z4788 u84 84),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1341,Z5447,Z1341,Z1341⟩,⟨Z2286,(R (R Z7450 u16 16) u80 80),Z2286,Z2286⟩,Z3574⟩,⟨⟨Z580,(R Z4964 u126 126),Z580,Z580⟩,⟨(R (R Z1463 u84 84) u124 124),(R (R (R Z5650 u60 60) u124 124) u126 126),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u49 Z2532 49),Z7748,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4248 u126 126),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u24 Z995 24),Z5152,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u107 Z1811 107),Z6802,(R u107 Z1811 107),(R u107 Z1811 107)⟩,(R u24 Z2855 24)⟩,⟨⟨Z294,Z4659,Z294,Z294⟩,⟨Z1200,(R (R Z5331 u84 84) u102 102),Z1200,Z1200⟩,⟨Z2162,(R (R (R (R Z7194 u16 16) u40 40) u80 80) u104 104),Z2162,Z2162⟩,Z3323⟩,⟨⟨Z492,(R Z4829 u102 102),Z492,Z492⟩,⟨Z1360,(R (R Z5503 u60 60) u124 124),Z1360,Z1360⟩,⟨(R u45 Z2333 45),(R (R Z7476 u16 16) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3649⟩,⟨⟨(R Z613 u80 80),Z4997,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u29 Z1503 29),(R (R (R Z5722 u60 60) u102 102) u124 124),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2589 49),(R (R Z7808 u40 40) u104 104),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4356,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1042,(R (R (R Z5205 u60 60) u84 84) u124 124),Z1042,Z1042⟩,⟨Z1848,Z6842,Z1848,Z1848⟩,(R u113 Z2934 113)⟩,⟨⟨Z329,(R (R (R Z4724 u60 60) u124 124) u126 126),Z329,Z329⟩,⟨(R u24 Z1217 24),(R (R Z5371 u84 84) u126 126),(R u24 Z1217 24),(R u24 Z1217 24)⟩,⟨Z2188,(R (R Z7345 u40 40) u104 104),Z2188,Z2188⟩,Z3424⟩,⟨⟨Z511,(R (R Z4895 u60 60) u124 124),Z511,Z511⟩,⟨Z1395,(R Z5540 u126 126),Z1395,Z1395⟩,⟨(R (R (R Z2457 u16 16) u40 40) u47 47),Z7554,(R (R (R Z2457 u16 16) u40 40) u47 47),(R (R (R Z2457 u16 16) u40 40) u47 47)⟩,Z3706⟩,⟨⟨Z724,(R (R Z5039 u60 60) u124 124),Z724,Z724⟩,⟨(R u29 Z1555 29),Z5779,(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R Z2652 u60 60),Z4050⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4139,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z883,(R Z5077 u84 84),Z883,Z883⟩,⟨(R Z1654 u88 88),(R (R (R Z5869 u60 60) u124 124) u126 126),(R Z1654 u88 88),(R Z1654 u88 88)⟩,Z2754⟩,⟨⟨(R Z191 u84 84),(R (R Z4460 u60 60) u124 124),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1131,Z5253,Z1131,Z1131⟩,⟨(R Z1945 u40 40),(R (R (R (R Z6938 u16 16) u40 40) u80 80) u104 104),(R Z1945 u40 40),(R Z1945 u40 40)⟩,(R (R Z3047 u124 124) u127 127)⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R (R Z4765 u60 60) u124 124),(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1316,(R Z5422 u102 102),Z1316,Z1316⟩,⟨Z2260,(R (R Z7435 u16 16) u80 80),Z2260,Z2260⟩,Z3498⟩,⟨⟨(R u107 Z556 107),(R Z4939 u84 84),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1424,(R (R Z5614 u60 60) u124 124),Z1424,Z1424⟩,⟨(R u113 Z2513 113),(R (R Z7709 u40 40) u104 104),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3764⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4198,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z980,Z5108,Z980,Z980⟩,⟨Z1735,(R (R Z6782 u16 16) u80 80),Z1735,Z1735⟩,Z2817⟩,⟨⟨Z263,(R (R Z4580 u60 60) u124 124),Z263,Z263⟩,⟨Z1174,(R (R Z5307 u60 60) u124 124),Z1174,Z1174⟩,⟨(R u109 Z2128 109),Z7082,(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R u63 Z3273 63)⟩,⟨⟨Z465,Z4799,Z465,Z465⟩,⟨Z1346,Z5457,Z1346,Z1346⟩,⟨(R u45 Z2306 45),(R (R Z7460 u16 16) u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3591⟩,⟨⟨Z589,(R Z4970 u102 102),Z589,Z589⟩,⟨(R u29 Z1477 29),(R (R Z5660 u60 60) u124 124),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2552 113),(R (R Z7770 u40 40) u104 104),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4263 u84 84),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z999,(R (R Z5163 u102 102) u126 126),Z999,Z999⟩,⟨Z1821,(R (R Z6810 u40 40) u104 104),Z1821,Z1821⟩,Z2868⟩,⟨⟨(R Z298 u102 102),(R Z4666 u126 126),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u24 Z1205 24),(R Z5340 u84 84),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2173,(R (R Z7201 u16 16) u80 80),Z2173,Z2173⟩,Z3335⟩,⟨⟨Z499,(R (R Z4846 u60 60) u124 124),Z499,Z499⟩,⟨Z1369,(R (R Z5518 u60 60) u124 124),Z1369,Z1369⟩,⟨(R u45 Z2337 45),(R (R Z7487 u16 16) u80 80),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3671⟩,⟨⟨(R Z617 u80 80),(R Z5003 u102 102),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u29 Z1507 29),(R (R Z5735 u60 60) u124 124),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2604 113),Z7839,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3886⟩⟩,⟨⟨⟨Z158,(R (R Z4360 u60 60) u124 124),Z158,Z158⟩,⟨(R u93 Z1076 93),(R Z5213 u102 102),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1858,(R (R Z6856 u40 40) u104 104),Z1858,Z1858⟩,Z2952⟩,⟨⟨Z340,Z4736,Z340,Z340⟩,⟨(R u24 Z1221 24),(R (R Z5385 u84 84) u102 102),(R u24 Z1221 24),(R u24 Z1221 24)⟩,⟨(R u107 Z2222 107),(R (R Z7398 u16 16) u80 80),(R u107 Z2222 107),(R u107 Z2222 107)⟩,Z3434⟩,⟨⟨Z524,(R Z4905 u84 84),Z524,Z524⟩,⟨Z1402,(R (R (R Z5556 u60 60) u102 102) u124 124),Z1402,Z1402⟩,⟨Z2467,(R (R Z7580 u40 40) u104 104),Z2467,Z2467⟩,Z3713⟩,⟨⟨(R (R (R Z748 u13 13) u16 16) u47 47),(R (R Z5051 u60 60) u124 124),(R (R (R Z748 u13 13) u16 16) u47 47),(R (R (R Z748 u13 13) u16 16) u47 47)⟩,⟨(R u29 Z1565 29),(R Z5784 u126 126),(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R (R Z2676 u84 84) u124 124),Z4070⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4156 u102 102),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z926,(R Z5083 u84 84),Z926,Z926⟩,⟨(R (R Z1658 u80 80) u88 88),Z6734,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,(R (R Z2781 u102 102) u126 126)⟩,⟨⟨(R u65 Z221 65),(R (R Z4503 u60 60) u124 124),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1143 u88 88),Z5264,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u39 Z1993 39),(R (R Z6984 u40 40) u104 104),(R u39 Z1993 39),(R u39 Z1993 39)⟩,(R Z3181 u61 61)⟩,⟨⟨Z406,Z4773,Z406,Z406⟩,⟨Z1323,(R Z5429 u126 126),Z1323,Z1323⟩,⟨(R u107 Z2270 107),(R (R Z7439 u16 16) u80 80),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3531⟩,⟨⟨Z565,(R Z4948 u84 84),Z565,Z565⟩,⟨(R Z1437 u60 60),(R (R (R Z5622 u60 60) u102 102) u124 124),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u113 Z2517 113),Z7726,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4212,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z985 u84 84),(R (R Z5124 u60 60) u124 124),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R Z1760 u102 102),(R (R Z6786 u16 16) u80 80),(R Z1760 u102 102),(R Z1760 u102 102)⟩,(R (R Z2837 u103 103) u127 127)⟩,⟨⟨Z270,(R Z4602 u102 102),Z270,Z270⟩,⟨Z1192,(R Z5314 u84 84),Z1192,Z1192⟩,⟨Z2146,(R (R Z7145 u40 40) u104 104),Z2146,Z2146⟩,Z3280⟩,⟨⟨Z475,(R Z4804 u102 102),Z475,Z475⟩,⟨Z1352,(R (R Z5470 u60 60) u124 124),Z1352,Z1352⟩,⟨(R u109 Z2315 109),(R (R (R (R Z7464 u16 16) u40 40) u80 80) u104 104),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3614⟩,⟨⟨Z594,(R (R Z4976 u60 60) u124 124),Z594,Z594⟩,⟨(R u93 Z1486 93),(R (R Z5690 u60 60) u124 124),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2556 113),Z7786,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z4304 u60 60) u84 84) u124 124),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1003,(R (R Z5187 u60 60) u124 124),Z1003,Z1003⟩,⟨Z1828,Z6815,Z1828,Z1828⟩,(R (R Z2890 u88 88) u104 104)⟩,⟨⟨(R u39 Z309 39),(R (R Z4699 u60 60) u124 124),(R u39 Z309 39),(R u39 Z309 39)⟩,⟨(R u24 Z1209 24),(R Z5352 u84 84),(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨Z2178,(R (R Z7265 u40 40) u104 104),Z2178,Z2178⟩,Z3357⟩,⟨⟨Z503,(R (R Z4856 u60 60) u124 124),Z503,Z503⟩,⟨Z1381,Z5527,Z1381,Z1381⟩,⟨(R u109 Z2359 109),Z7495,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3677⟩,⟨⟨(R Z696 u13 13),(R Z5010 u126 126),(R Z696 u13 13),(R Z696 u13 13)⟩,⟨(R u93 Z1527 93),(R Z5745 u126 126),(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u113 Z2614 113),Z3990⟩⟩,⟨⟨⟨Z164,Z4369,Z164,Z164⟩,⟨(R u93 Z1088 93),Z5222,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R Z1865 u104 104),(R (R Z6860 u40 40) u104 104),(R Z1865 u104 104),(R Z1865 u104 104)⟩,(R (R Z2993 u124 124) u126 126)⟩,⟨⟨(R Z349 u103 103),(R Z4742 u102 102),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R u29 Z1255 29),(R Z5398 u84 84),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u107 Z2231 107),(R (R Z7404 u16 16) u80 80),(R u107 Z2231 107),(R u107 Z2231 107)⟩,Z3455⟩,⟨⟨Z541,Z4910,Z541,Z541⟩,⟨Z1408,(R Z5570 u126 126),Z1408,Z1408⟩,⟨(R Z2484 u80 80),Z7599,(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3733⟩,⟨⟨(R (R Z772 u77 77) u80 80),Z5058,(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨(R u63 (R u29 Z1569 29) 63),(R (R Z5800 u102 102) u126 126),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,(R u49 Z2682 49),Z4095⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4176,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z932 u84 84),Z5088,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6753,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R (R Z2786 u102 102) u126 126)⟩,⟨⟨(R u65 Z233 65),Z4539,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1147 u88 88),Z5272,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R (R (R u39 Z2001 39) u40 40) u47 47),Z7054,(R (R (R u39 Z2001 39) u40 40) u47 47),(R (R (R u39 Z2001 39) u40 40) u47 47)⟩,(R u63 (R (R Z3234 u47 47) u61 61) 63)⟩,⟨⟨(R u1 Z421 1),(R Z4782 u126 126),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1330,Z5438,Z1330,Z1330⟩,⟨(R u107 Z2277 107),(R (R Z7444 u16 16) u80 80),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3561⟩,⟨⟨Z573,Z4955,Z573,Z573⟩,⟨Z1451,(R (R Z5644 u60 60) u124 124),Z1451,Z1451⟩,⟨(R u49 Z2525 49),(R (R Z7742 u40 40) u104 104),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3810⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4234,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z991,(R Z5139 u102 102),Z991,Z991⟩,⟨Z1765,Z6793,Z1765,Z1765⟩,Z2841⟩,⟨⟨Z284,(R (R (R Z4611 u60 60) u102 102) u124 124),Z284,Z284⟩,⟨(R Z1196 u88 88),(R Z5323 u84 84),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2156,(R (R Z7180 u40 40) u104 104),Z2156,Z2156⟩,(R (R (R Z3313 u124 124) u126 126) u127 127)⟩,⟨⟨Z486,Z4822,Z486,Z486⟩,⟨Z1356,(R (R Z5491 u60 60) u124 124),Z1356,Z1356⟩,⟨Z2329,(R (R Z7468 u16 16) u80 80),Z2329,Z2329⟩,Z3620⟩,⟨⟨Z606,Z4987,Z606,Z606⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u125 125),Z5712,(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R u93 (R Z1499 u77 77) 93) u125 125)⟩,⟨(R u49 Z2578 49),(R (R Z7799 u40 40) u104 104),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4332,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u24 Z1007 24),(R Z5197 u84 84),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1838,Z6838,Z1838,Z1838⟩,(R u49 Z2901 49)⟩,⟨⟨(R u39 Z318 39),(R (R Z4712 u60 60) u124 124),(R u39 Z318 39),(R u39 Z318 39)⟩,⟨(R u24 Z1213 24),(R Z5366 u84 84),(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨Z2184,(R (R (R (R Z7299 u16 16) u40 40) u80 80) u104 104),Z2184,Z2184⟩,Z3392⟩,⟨⟨Z507,(R (R (R Z4873 u60 60) u102 102) u124 124),Z507,Z507⟩,⟨Z1389,Z5535,Z1389,Z1389⟩,⟨(R u109 Z2412 109),Z7516,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3684⟩,⟨⟨(R (R Z719 u77 77) u80 80),(R Z5025 u102 102),(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,⟨(R u93 Z1532 93),(R Z5757 u102 102),(R u93 Z1532 93),(R u93 Z1532 93)⟩,Z2628,(R (R Z4038 u60 60) u124 124)⟩⟩,⟨⟨⟨Z176,(R (R Z4409 u60 60) u124 124),Z176,Z176⟩,⟨(R u24 Z1099 24),Z5230,(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨(R Z1869 u104 104),Z6873,(R Z1869 u104 104),(R Z1869 u104 104)⟩,(R Z2997 u126 126)⟩,⟨⟨Z353,(R Z4749 u126 126),Z353,Z353⟩,⟨(R u93 Z1287 93),(R (R (R Z5409 u60 60) u84 84) u124 124),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u107 Z2238 107),(R (R Z7410 u16 16) u80 80),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3462⟩,⟨⟨(R u107 Z545 107),(R Z4919 u126 126),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1412,(R (R Z5581 u60 60) u124 124),Z1412,Z1412⟩,⟨(R u49 Z2505 49),Z7627,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3739⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5064 u102 102),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1590 93),(R (R (R Z5811 u60 60) u102 102) u124 124),(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u113 Z2719 113),(R Z4114 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4135,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z5074 u84 84),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1639,(R (R Z5863 u60 60) u124 124),Z1639,Z1639⟩,Z2749⟩,⟨⟨(R Z188 u84 84),Z4442,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1120,Z5242,Z1120,Z1120⟩,⟨(R (R Z1920 u102 102) u103 103),Z6914,(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,(R (R Z3023 u43 43) u60 60)⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z4755,(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨Z1307,Z5418,Z1307,Z1307⟩,⟨Z2253,(R (R Z7419 u16 16) u80 80),Z2253,Z2253⟩,Z3488⟩,⟨⟨(R u107 Z551 107),Z4933,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1418,Z5603,Z1418,Z1418⟩,⟨(R u113 Z2510 113),(R (R Z7705 u40 40) u104 104),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3760⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4183 u126 126),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z959,Z5103,Z959,Z959⟩,⟨Z1723,Z6776,Z1723,Z1723⟩,(R u63 (R u39 Z2801 39) 63)⟩,⟨⟨Z257,(R Z4556 u102 102),Z257,Z257⟩,⟨(R u24 Z1154 24),(R (R Z5283 u102 102) u126 126),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u109 Z2116 109),(R (R Z7078 u16 16) u80 80),(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R u63 Z3267 63)⟩,⟨⟨(R u65 Z447 65),(R (R Z4790 u84 84) u102 102),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1342,(R (R Z5451 u60 60) u124 124),Z1342,Z1342⟩,⟨(R Z2294 u124 124),(R (R (R (R Z7453 u16 16) u40 40) u80 80) u104 104),(R Z2294 u124 124),(R Z2294 u124 124)⟩,Z3575⟩,⟨⟨Z581,Z4966,Z581,Z581⟩,⟨(R (R Z1464 u84 84) u124 124),(R Z5654 u102 102),(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R u113 Z2549 113),Z7753,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3852⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4256 u84 84),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u24 Z996 24),(R (R Z5154 u60 60) u124 124),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R Z1814 u103 103),Z6803,(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R u24 Z2858 24)⟩,⟨⟨(R Z295 u102 102),(R (R Z4662 u60 60) u124 124),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u24 Z1202 24),(R Z5335 u84 84),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2165,(R (R Z7195 u16 16) u80 80),Z2165,Z2165⟩,Z3325⟩,⟨⟨Z496,Z4831,Z496,Z496⟩,⟨Z1363,(R (R (R Z5506 u60 60) u124 124) u126 126),Z1363,Z1363⟩,⟨(R u45 Z2334 45),(R (R Z7478 u16 16) u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3652⟩,⟨⟨(R Z614 u80 80),Z4998,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u29 Z1504 29),(R (R Z5723 u102 102) u126 126),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2591 49),(R (R Z7811 u40 40) u104 104),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4357 u60 60) u124 124),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u29 Z1044 29),(R (R Z5206 u84 84) u126 126),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1852,(R (R Z6848 u40 40) u104 104),Z1852,Z1852⟩,(R u113 Z2939 113)⟩,⟨⟨Z331,Z4733,Z331,Z331⟩,⟨(R u24 Z1218 24),(R (R Z5373 u84 84) u102 102),(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨(R u107 Z2217 107),(R (R Z7370 u40 40) u104 104),(R u107 Z2217 107),(R u107 Z2217 107)⟩,Z3427⟩,⟨⟨Z512,(R (R Z4898 u60 60) u124 124),Z512,Z512⟩,⟨Z1396,(R (R Z5548 u60 60) u124 124),Z1396,Z1396⟩,⟨(R (R Z2458 u16 16) u47 47),Z7558,(R (R Z2458 u16 16) u47 47),(R (R Z2458 u16 16) u47 47)⟩,Z3707⟩,⟨⟨(R (R Z745 u13 13) u16 16),Z5047,(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R u29 Z1556 29),(R (R Z5780 u60 60) u124 124),(R u29 Z1556 29),(R u29 Z1556 29)⟩,Z2660,Z4051⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4147,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z894,(R Z5078 u84 84),Z894,Z894⟩,⟨(R Z1655 u80 80),(R (R Z6716 u16 16) u80 80),(R Z1655 u80 80),(R Z1655 u80 80)⟩,Z2757⟩,⟨⟨(R Z192 u84 84),Z4472,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1139,(R (R Z5255 u60 60) u124 124),Z1139,Z1139⟩,⟨(R Z1946 u40 40),(R (R Z6941 u16 16) u80 80),(R Z1946 u40 40),(R Z1946 u40 40)⟩,Z3169⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),(R Z4766 u126 126),(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1317,Z5424,Z1317,Z1317⟩,⟨(R (R Z2266 u43 43) u60 60),(R (R (R (R Z7436 u16 16) u40 40) u80 80) u104 104),(R (R Z2266 u43 43) u60 60),(R (R Z2266 u43 43) u60 60)⟩,Z3505⟩,⟨⟨(R u107 Z557 107),(R Z4940 u84 84),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1425,(R Z5618 u102 102),Z1425,Z1425⟩,⟨(R u113 Z2514 113),(R (R Z7711 u40 40) u104 104),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3767⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4200,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z981,(R (R Z5112 u60 60) u124 124),Z981,Z981⟩,⟨Z1736,(R (R Z6783 u16 16) u80 80),Z1736,Z1736⟩,Z2820⟩,⟨⟨Z264,(R Z4584 u126 126),Z264,Z264⟩,⟨Z1186,(R Z5308 u126 126),Z1186,Z1186⟩,⟨Z2136,(R (R Z7120 u40 40) u104 104),Z2136,Z2136⟩,(R u63 Z3274 63)⟩,⟨⟨Z466,Z4800,Z466,Z466⟩,⟨Z1347,Z5459,Z1347,Z1347⟩,⟨(R (R (R u45 (R Z2312 u13 13) 45) u47 47) u61 61),(R (R (R (R Z7461 u16 16) u40 40) u80 80) u104 104),(R (R (R u45 (R Z2312 u13 13) 45) u47 47) u61 61),(R (R (R u45 (R Z2312 u13 13) 45) u47 47) u61 61)⟩,Z3593⟩,⟨⟨(R Z590 u16 16),Z4972,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z5667,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u113 Z2553 113),(R (R Z7773 u40 40) u104 104),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4280 u84 84) u102 102),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u24 Z1000 24),(R (R Z5175 u60 60) u124 124),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1822,Z6811,Z1822,Z1822⟩,Z2871⟩,⟨⟨(R Z299 u102 102),(R Z4667 u126 126),(R Z299 u102 102),(R Z299 u102 102)⟩,⟨(R u24 Z1206 24),(R Z5345 u84 84),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z2174,Z7218,Z2174,Z2174⟩,Z3337⟩,⟨⟨Z500,(R Z4850 u102 102),Z500,Z500⟩,⟨Z1370,(R Z5519 u126 126),Z1370,Z1370⟩,⟨(R u45 Z2338 45),Z7490,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3672⟩,⟨⟨Z671,Z5007,Z671,Z671⟩,⟨(R u29 Z1508 29),(R Z5736 u126 126),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2605 113),Z7843,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3982⟩⟩,⟨⟨⟨Z159,(R Z4362 u126 126),Z159,Z159⟩,⟨(R u93 Z1077 93),Z5217,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1859,(R (R Z6857 u40 40) u104 104),Z1859,Z1859⟩,Z2964⟩,⟨⟨Z343,Z4737,Z343,Z343⟩,⟨(R u24 Z1225 24),(R (R Z5386 u84 84) u102 102),(R u24 Z1225 24),(R u24 Z1225 24)⟩,⟨(R u107 Z2223 107),(R (R Z7400 u16 16) u80 80),(R u107 Z2223 107),(R u107 Z2223 107)⟩,Z3451⟩,⟨⟨Z529,Z4906,Z529,Z529⟩,⟨Z1405,Z5567,Z1405,Z1405⟩,⟨Z2473,Z7582,Z2473,Z2473⟩,Z3726⟩,⟨⟨(R (R Z750 u13 13) u47 47),(R Z5052 u126 126),(R (R Z750 u13 13) u47 47),(R (R Z750 u13 13) u47 47)⟩,⟨(R u63 (R u29 Z1566 29) 63),(R (R (R Z5786 u60 60) u124 124) u126 126),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,(R (R Z2678 u84 84) u124 124),(R Z4086 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4162,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z927,(R Z5084 u84 84),Z927,Z927⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6735,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R Z2783 u102 102)⟩,⟨⟨(R u65 Z226 65),(R (R Z4504 u60 60) u124 124),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1144 u88 88),(R (R Z5265 u60 60) u124 124),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u39 Z1996 39),(R (R Z7009 u40 40) u104 104),(R u39 Z1996 39),(R u39 Z1996 39)⟩,(R Z3182 u61 61)⟩,⟨⟨(R u1 Z408 1),(R Z4775 u102 102),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1327,Z5432,Z1327,Z1327⟩,⟨(R u107 Z2272 107),(R (R Z7440 u16 16) u80 80),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3540⟩,⟨⟨Z567,(R (R (R Z4949 u60 60) u84 84) u124 124),Z567,Z567⟩,⟨Z1440,(R (R Z5623 u102 102) u126 126),Z1440,Z1440⟩,⟨(R u113 Z2518 113),Z7734,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4218 u102 102),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z986 u84 84),(R Z5125 u126 126),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R Z1761 u102 102),(R (R Z6787 u16 16) u80 80),(R Z1761 u102 102),(R Z1761 u102 102)⟩,(R (R Z2838 u103 103) u127 127)⟩,⟨⟨Z275,(R Z4604 u102 102),Z275,Z275⟩,⟨Z1193,(R Z5316 u84 84),Z1193,Z1193⟩,⟨Z2150,(R (R Z7146 u40 40) u104 104),Z2150,Z2150⟩,Z3310⟩,⟨⟨Z477,(R (R Z4810 u60 60) u124 124),Z477,Z477⟩,⟨Z1353,(R Z5476 u102 102),Z1353,Z1353⟩,⟨(R u109 Z2318 109),(R (R (R (R Z7465 u16 16) u40 40) u80 80) u104 104),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3615⟩,⟨⟨Z599,(R Z4977 u126 126),Z599,Z599⟩,⟨(R u93 Z1489 93),(R (R Z5699 u60 60) u124 124),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2557 113),Z7791,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4306 u84 84) u126 126),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1004,(R (R (R Z5190 u60 60) u124 124) u126 126),Z1004,Z1004⟩,⟨Z1832,Z6817,Z1832,Z1832⟩,(R (R Z2891 u88 88) u104 104)⟩,⟨⟨(R u39 Z310 39),(R (R Z4700 u60 60) u124 124),(R u39 Z310 39),(R u39 Z310 39)⟩,⟨(R u24 Z1210 24),(R Z5358 u84 84),(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨Z2180,Z7286,Z2180,Z2180⟩,Z3359⟩,⟨⟨Z504,(R Z4857 u126 126),Z504,Z504⟩,⟨Z1382,(R (R Z5529 u60 60) u124 124),Z1382,Z1382⟩,⟨(R u109 Z2362 109),Z7497,(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3679⟩,⟨⟨Z714,Z5016,Z714,Z714⟩,⟨(R u93 Z1528 93),(R (R Z5747 u60 60) u124 124),(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u113 Z2615 113),Z3994⟩⟩,⟨⟨⟨Z165,Z4373,Z165,Z165⟩,⟨Z1091,Z5224,Z1091,Z1091⟩,⟨(R Z1866 u104 104),(R (R Z6862 u40 40) u104 104),(R Z1866 u104 104),(R Z1866 u104 104)⟩,(R (R Z2994 u124 124) u126 126)⟩,⟨⟨(R Z350 u103 103),Z4744,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1278,(R Z5399 u84 84),Z1278,Z1278⟩,⟨(R u107 Z2235 107),(R (R Z7405 u16 16) u80 80),(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3456⟩,⟨⟨(R u107 Z542 107),Z4916,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1409,Z5577,Z1409,Z1409⟩,⟨(R (R Z2485 u80 80) u104 104),Z7620,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,Z3735⟩,⟨⟨(R (R Z773 u77 77) u80 80),Z5059,(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨(R u93 Z1580 93),(R Z5807 u102 102),(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u113 Z2708 113),(R (R Z4110 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4177 u60 60) u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z933 u84 84),Z5091,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6756 u40 40) u104 104),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,Z2787⟩,⟨⟨(R Z244 u77 77),(R (R Z4542 u60 60) u124 124),(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1148,(R (R Z5274 u60 60) u124 124),Z1148,Z1148⟩,⟨(R (R u39 Z2003 39) u47 47),(R (R Z7069 u16 16) u80 80),(R (R u39 Z2003 39) u47 47),(R (R u39 Z2003 39) u47 47)⟩,(R u63 (R (R Z3235 u47 47) u61 61) 63)⟩,⟨⟨(R u65 Z434 65),(R Z4784 u84 84),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1333,Z5439,Z1333,Z1333⟩,⟨Z2279,(R (R (R (R Z7445 u16 16) u40 40) u80 80) u104 104),Z2279,Z2279⟩,Z3564⟩,⟨⟨Z574,(R Z4957 u102 102),Z574,Z574⟩,⟨(R Z1460 u84 84),(R Z5645 u126 126),(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u49 Z2526 49),(R (R Z7743 u40 40) u104 104),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3816⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4243 u60 60) u124 124),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z992,Z5141,Z992,Z992⟩,⟨(R Z1789 u43 43),Z6795,(R Z1789 u43 43),(R Z1789 u43 43)⟩,(R u24 Z2844 24)⟩,⟨⟨Z285,(R (R (R Z4612 u60 60) u102 102) u124 124),Z285,Z285⟩,⟨(R Z1197 u88 88),(R (R (R Z5324 u60 60) u84 84) u124 124),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2157,(R (R Z7188 u16 16) u80 80),Z2157,Z2157⟩,(R (R Z3314 u126 126) u127 127)⟩,⟨⟨Z488,(R (R Z4823 u60 60) u124 124),Z488,Z488⟩,⟨Z1357,Z5499,Z1357,Z1357⟩,⟨(R u45 Z2330 45),(R (R Z7469 u16 16) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3633⟩,⟨⟨Z607,(R (R Z4988 u60 60) u124 124),Z607,Z607⟩,⟨Z1500,(R (R Z5714 u60 60) u124 124),Z1500,Z1500⟩,⟨(R u49 Z2579 49),(R (R Z7803 u40 40) u104 104),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4336 u102 102),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u24 Z1008 24),(R (R Z5199 u84 84) u102 102),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R Z1840 u40 40),Z6839,(R Z1840 u40 40),(R Z1840 u40 40)⟩,(R u49 Z2907 49)⟩,⟨⟨(R u39 Z320 39),(R Z4716 u126 126),(R u39 Z320 39),(R u39 Z320 39)⟩,⟨(R u24 Z1214 24),(R Z5368 u84 84),(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨Z2185,(R (R Z7300 u16 16) u80 80),Z2185,Z2185⟩,Z3393⟩,⟨⟨Z508,(R (R Z4874 u102 102) u126 126),Z508,Z508⟩,⟨Z1391,Z5537,Z1391,Z1391⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7517,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3697⟩,⟨⟨(R (R Z720 u77 77) u80 80),(R (R (R Z5026 u60 60) u102 102) u124 124),(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,⟨(R u93 Z1534 93),(R (R (R Z5758 u60 60) u102 102) u124 124),(R u93 Z1534 93),(R u93 Z1534 93)⟩,Z2647,(R (R Z4039 u60 60) u124 124)⟩⟩,⟨⟨⟨Z178,(R (R Z4410 u60 60) u124 124),Z178,Z178⟩,⟨(R u24 Z1107 24),(R (R Z5232 u60 60) u124 124),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R Z1870 u104 104),Z6875,(R Z1870 u104 104),(R Z1870 u104 104)⟩,(R (R Z2998 u124 124) u126 126)⟩,⟨⟨Z354,Z4751,Z354,Z354⟩,⟨(R u93 Z1292 93),(R (R Z5410 u84 84) u126 126),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u107 Z2239 107),(R (R Z7412 u16 16) u80 80),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3463⟩,⟨⟨Z546,(R Z4921 u84 84),Z546,Z546⟩,⟨Z1413,(R (R (R Z5584 u60 60) u124 124) u126 126),Z1413,Z1413⟩,⟨(R u113 Z2506 113),(R (R Z7689 u40 40) u104 104),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3741⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5066,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1591 93),(R (R (R (R Z5814 u60 60) u102 102) u124 124) u126 126),(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R Z2731 u125 125),(R Z4115 u126 126)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27371 ok27371)
