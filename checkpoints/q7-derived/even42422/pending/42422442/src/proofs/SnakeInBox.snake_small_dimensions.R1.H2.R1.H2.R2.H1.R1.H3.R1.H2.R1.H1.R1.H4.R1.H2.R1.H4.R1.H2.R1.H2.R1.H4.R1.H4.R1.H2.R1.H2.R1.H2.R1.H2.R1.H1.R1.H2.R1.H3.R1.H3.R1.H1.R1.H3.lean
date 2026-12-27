import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
private def s25586 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 810737553325326360) (lf 57349) (lf 57349)) (node (lf 101715094462601) (lf 7527136360068471586846) (lf 101715094462601) (lf 101715094462601)) (node (lf 1564851) (lf 134150821412944) (lf 1564851) (lf 1564851)) (lf 15638241445)) (node (node (lf 11208417415) (lf 918841538044854318) (lf 11208417415) (lf 11208417415)) (node (lf 88858040197222780681601030) (lf 117659287601196) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 112713432342661) (lf 90169885884436) (lf 112713432342661) (lf 112713432342661)) (lf 16443662547)) (node (node (lf 112711552868493) (lf 7379409277394614468624) (lf 112711552868493) (lf 112711552868493)) (node (lf 130303739125901) (lf 963882476215369804) (lf 130303739125901) (lf 130303739125901)) (node (lf 130305886822541) (lf 135255500439656) (lf 130305886822541) (lf 130305886822541)) (lf 3162383)) (node (node (lf 29139004497941) (lf 105563317338136) (lf 29139004497941) (lf 29139004497941)) (node (lf 6936804533563976614036) (lf 738675561106538518) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 1728715) (lf 3359067))) (node (node (node (lf 1335431) (lf 810737553593761820) (lf 1335431) (lf 1335431)) (node (lf 33537050976269) (lf 7379481348182792060968) (lf 33537050976269) (lf 33537050976269)) (node (lf 499757) (lf 9127460872) (lf 499757) (lf 499757)) (lf 7986798631)) (node (node (lf 92919001325703) (lf 963870381587324982) (lf 92919001325703) (lf 92919001325703)) (node (lf 57727112241189) (lf 1008901980485746734) (lf 57727112241189) (lf 57727112241189)) (node (lf 14430036103) (lf 135249997512726) (lf 14430036103) (lf 14430036103)) (lf 2023543)) (node (node (lf 87420906365067) (lf 7527046280379342618640) (lf 87420906365067) (lf 87420906365067)) (node (lf 96218744414351) (lf 891797947497889800) (lf 96218744414351) (lf 96218744414351)) (node (lf 44535388905489) (lf 7231952429390097743908) (lf 44535388905489) (lf 44535388905489)) (lf 3408159)) (node (node (lf 810731505810817156) (lf 7527028272577902870556) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 93696104730989123407757334) (lf 15838961772) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 123160135041180) (lf 3309933))) (node (node (node (lf 2483200005) (lf 963857187447791646) (lf 2483200005) (lf 2483200005)) (node (lf 10551960982613777399822) (lf 7896107275837910876200) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12953575599) (lf 1098953083654373384) (lf 12953575599) (lf 12953575599)) (lf 128108474212521)) (node (node (lf 7379454317793297612932) (lf 112163272949836) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 101716168335525) (lf 963869282075836468) (lf 101716168335525) (lf 101716168335525)) (node (lf 7047028805) (lf 135250937036836) (lf 7047028805) (lf 7047028805)) (lf 860217)) (node (node (lf 6420178585566483398790) (lf 864770298930003984) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 4362444841) (lf 85221547048972) (lf 4362444841) (lf 4362444841)) (node (lf 1761367) (lf 9003056034351061729318) (lf 1761367) (lf 1761367)) (lf 3309873)) (node (node (lf 87421443301511) (lf 100066027552796) (lf 87421443301511) (lf 87421443301511)) (node (lf 35737953558581) (lf 882796796832153638) (lf 35737953558581) (lf 35737953558581)) (lf 876647) (lf 3416479))) (node (node (node (lf 1543577607) (lf 810742495423397932) (lf 1543577607) (lf 1543577607)) (node (lf 88255274414894044227608610) (lf 8264952087519248678956) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 140750441922744) (lf 1098955282677628940) (lf 140750441922744) (lf 140750441922744)) (lf 130307833233612)) (node (node (lf 42333143965709) (lf 6198790635077291409424) (lf 42333143965709) (lf 42333143965709)) (node (lf 3154485291) (lf 900825484228100160) (lf 3154485291) (lf 3154485291)) (node (lf 127556839309448) (lf 127556503011396) (lf 127556839309448) (lf 127556839309448)) (lf 3195139)) (node (node (lf 9731948684) (lf 7379409281792660979736) (lf 9731948684) (lf 9731948684)) (node (lf 1482805) (lf 1071941932995690510) (lf 1482805) (lf 1482805)) (node (lf 712777) (lf 1062957271447371844) (lf 712777) (lf 712777)) (lf 3522881)) (node (node (lf 7896026202252887867526) (lf 774706002963824670) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 101717107875993) (lf 1044942876092203076) (lf 101717107875993) (lf 101717107875993)) (lf 1990851) (lf 810737552788455440)))) (node (node (node (node (lf 155655) (lf 918841536568459288) (lf 155655) (lf 155655)) (node (lf 101165338640532) (lf 109961766567966) (lf 101165338640532) (lf 101165338640532)) (node (lf 1466523) (lf 1071986464089030764) (lf 1466523) (lf 1466523)) (lf 16443547845)) (node (node (lf 40133852209159) (lf 11678277678) (lf 40133852209159) (lf 40133852209159)) (node (lf 100617059377319) (lf 98967723868206) (lf 100617059377319) (lf 100617059377319)) (node (lf 8412634141899923931268) (lf 129752305074196) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1108019665060905138)) (node (node (lf 112711552966797) (lf 6346436645261274316816) (lf 112711552966797) (lf 112711552966797)) (node (lf 846771849111306380) (lf 123158993305676) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1062962225558880396) (lf 135255903092846) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 3490067)) (node (node (lf 83418980732527781374738436) (lf 109961363914776) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 9002857884217955877012) (lf 85222218137622) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 1810525) (lf 3408225))) (node (node (node (lf 1597579) (lf 963856087936163868) (lf 1597579) (lf 1597579)) (node (lf 103914386137229) (lf 8264952085320225423400) (lf 103914386137229) (lf 103914386137229)) (node (lf 12953559197) (lf 135249057988616) (lf 12953559197) (lf 12953559197)) (lf 15638257863)) (node (node (lf 92918464454789) (lf 105558753960000) (lf 92918464454789) (lf 92918464454789)) (node (lf 31338833174537) (lf 123156980039726) (lf 31338833174537) (lf 31338833174537)) (node (lf 4899528773) (lf 7305649325995941199894) (lf 4899528773) (lf 4899528773)) (lf 16577781975)) (node (node (lf 96216999387271) (lf 7527055287578597376016) (lf 96216999387271) (lf 96216999387271)) (node (lf 855780147877691534) (lf 1071941932593037320) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1513262256791027728) (lf 7305793448880598712356) (lf 1513262256791027728) (lf 1513262256791027728)) (lf 3227941)) (node (node (lf 30238650343447) (lf 7379472334386467536924) (lf 30238650343447) (lf 30238650343447)) (node (lf 135802102669479) (lf 16509747227) (lf 135802102669479) (lf 135802102669479)) (lf 1843297) (lf 3285391))) (node (node (node (lf 10000343173) (lf 774711505823563816) (lf 10000343173) (lf 10000343173)) (node (lf 104464276209806) (lf 1008898681950863400) (lf 104464276209806) (lf 104464276209806)) (node (lf 12819292319) (lf 6051207673089068548108) (lf 12819292319) (lf 12819292319)) (lf 1049465172316979368)) (node (node (lf 1006739467) (lf 117658683621460) (lf 1006739467) (lf 1006739467)) (node (lf 128105521160359) (lf 123157382692916) (lf 128105521160359) (lf 128105521160359)) (node (lf 5436416009) (lf 11140726822) (lf 5436416009) (lf 5436416009)) (lf 208914457788476)) (node (node (lf 44531361898509) (lf 900799095949033488) (lf 44531361898509) (lf 44531361898509)) (node (lf 11215908652483279650832) (lf 1098963530625744908) (lf 11215908652483279650832) (lf 11215908652483279650832)) (node (lf 7986667543) (lf 7305793459875714990136) (lf 7986667543) (lf 7986667543)) (lf 3424565)) (node (node (lf 118207768879239) (lf 109961632350236) (lf 118207768879239) (lf 118207768879239)) (node (lf 4362543159) (lf 1062940781927301158) (lf 4362543159) (lf 4362543159)) (lf 1892581) (lf 3539325))) (node (node (node (lf 2617368583) (lf 900827139401121836) (lf 2617368583) (lf 2617368583)) (node (lf 99517413531813) (lf 100067101294636) (lf 99517413531813) (lf 99517413531813)) (node (lf 614467) (lf 9530114062) (lf 614467) (lf 614467)) (lf 1067481769849749676)) (node (node (lf 81000833945388945089052676) (lf 7895891089861657165840) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11745452171) (lf 963875879145603136) (lf 11745452171) (lf 11745452171)) (node (lf 15772246155) (lf 17181474884) (lf 15772246155) (lf 15772246155)) (lf 3318163)) (node (node (lf 1543675923) (lf 7895963151853741735960) (lf 1543675923) (lf 1543675923)) (node (lf 64325255864341) (lf 10403086356) (lf 64325255864341) (lf 64325255864341)) (node (lf 794709) (lf 9003074065242245660740) (lf 794709) (lf 794709)) (lf 3227973)) (node (node (lf 13745439023113) (lf 7379481342685233922078) (lf 13745439023113) (lf 13745439023113)) (node (lf 106115288604825) (lf 1107993270875504708) (lf 106115288604825) (lf 106115288604825)) (lf 7315726437) (lf 79170474893328)))) (node (node (node (node (lf 77978150488493595035746308) (lf 10939990040) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 237595) (lf 117658348077086) (lf 237595) (lf 237595)) (node (lf 4362575925) (lf 7231754255613330292744) (lf 4362575925) (lf 4362575925)) (lf 7449944167)) (node (node (lf 79791760533807327459983364) (lf 98966985932852) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 6715398561535624495238) (lf 100067235512366) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12027664485213765386246) (lf 9003074038853966594068) (lf 12027664485213765386246) (lf 12027664485213765386246)) (lf 7852433461)) (node (node (lf 7527046286980976582794) (lf 7527028265980833103888) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 8707709974640019669132) (lf 698134917183275016) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 13624729743) (lf 6789149506826970382372) (lf 13624729743) (lf 13624729743)) (lf 3277079)) (node (node (lf 99516339626131) (lf 10201235480) (lf 99516339626131) (lf 99516339626131)) (node (lf 34638441930791) (lf 11007123492) (lf 34638441930791) (lf 34638441930791)) (lf 761941) (lf 3178857))) (node (node (node (lf 1089541) (lf 810737553727979550) (lf 1089541) (lf 1089541)) (node (lf 990895282651873420) (lf 8264961092519480180776) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1564735) (lf 828737103596027912) (lf 1564735) (lf 1564735)) (lf 16040911015)) (node (node (lf 110512261111941) (lf 12885450816) (lf 110512261111941) (lf 110512261111941)) (node (lf 2751766537) (lf 8265006135112823734324) (lf 2751766537) (lf 2751766537)) (node (lf 57729796874311) (lf 101166076067876) (lf 57729796874311) (lf 57729796874311)) (lf 7986913385)) (node (node (lf 11745239183) (lf 7084360451406527102992) (lf 11745239183) (lf 11745239183)) (node (lf 1071961176664227982) (lf 698139315498287116) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1089988771729391762) (lf 8560181053094384680996) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 3162407)) (node (node (lf 47832447049751) (lf 94568469331996) (lf 47832447049751) (lf 47832447049751)) (node (lf 135801968320663) (lf 882795697320525860) (lf 135801968320663) (lf 135801968320663)) (lf 17181712604) (lf 3252619))) (node (node (node (lf 11074117765) (lf 900827139132686376) (lf 11074117765) (lf 11074117765)) (node (lf 417827) (lf 123156577386536) (lf 417827) (lf 417827)) (node (lf 1564831) (lf 129751768203276) (lf 1564831) (lf 1564831)) (lf 16040960235)) (node (node (lf 11476770955) (lf 123158389325908) (lf 11476770955) (lf 11476770955)) (node (lf 128104447385737) (lf 109963377180726) (lf 128104447385737) (lf 128104447385737)) (node (lf 110514274869385) (lf 107764488110136) (lf 110514274869385) (lf 110514274869385)) (lf 17248936127)) (node (node (lf 1140957193) (lf 918813494458548240) (lf 1140957193) (lf 1140957193)) (node (lf 1466419) (lf 738675560569667598) (lf 1466419) (lf 1466419)) (node (lf 118211594469526) (lf 1062950674377605176) (lf 118211594469526) (lf 118211594469526)) (lf 3359035)) (node (node (lf 118209782145171) (lf 123155772080156) (lf 118209782145171) (lf 118209782145171)) (node (lf 3825639449) (lf 882806692436803640) (lf 3825639449) (lf 3825639449)) (lf 1876131) (lf 711647910458277904))) (node (node (node (lf 4765048839) (lf 94563637682220) (lf 4765048839) (lf 4765048839)) (node (lf 99517413499013) (lf 7527172396562072010796) (lf 99517413499013) (lf 99517413499013)) (node (lf 1663171) (lf 6789140487533087719438) (lf 1663171) (lf 1663171)) (lf 1648378493627318318)) (node (node (lf 95117487743115) (lf 6346382602065745772560) (lf 95117487743115) (lf 95117487743115)) (node (lf 3020251173) (lf 117660629778496) (lf 3020251173) (lf 3020251173)) (node (lf 59928820162629) (lf 135253218738246) (lf 59928820162629) (lf 59928820162629)) (lf 3178761)) (node (node (lf 14161191059) (lf 94568200896536) (lf 14161191059) (lf 14161191059)) (node (lf 93091568025198314593222676) (lf 882790749048438804) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 696345) (lf 3211591)) (node (node (lf 3825410071) (lf 7084360459103108497438) (lf 3825410071) (lf 3825410071)) (node (lf 864792845361676440) (lf 1062958374113345606) (lf 864792845361676440) (lf 864792845361676440)) (lf 7315693637) (lf 10939924496)))) (node (node (node (node (lf 1335429) (lf 878294296783290396) (lf 1335429) (lf 1335429)) (node (lf 1302683) (lf 7379472340983537303592) (lf 1302683) (lf 1302683)) (node (lf 4094074925) (lf 90169080578056) (lf 4094074925) (lf 4094074925)) (lf 7986864231)) (node (node (lf 79791760605869320014209028) (lf 12080930868) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 8486322024707295297670) (lf 109962840309806) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15503794375) (lf 108861718052886) (lf 15503794375) (lf 15503794375)) (lf 16443654324)) (node (node (lf 25840603766799) (lf 6420241635954756255760) (lf 25840603766799) (lf 25840603766799)) (node (lf 3154436111) (lf 738675560167014408) (lf 3154436111) (lf 3154436111)) (node (lf 15973564558) (lf 8781397866791225835556) (lf 15973564558) (lf 15973564558)) (lf 3440925)) (node (node (lf 99516339626117) (lf 6420178592157042720796) (lf 99516339626117) (lf 99516339626117)) (node (lf 93694038668630720082395158) (lf 13154607172) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 761885) (lf 3342697))) (node (node (node (lf 4630585349) (lf 918841536971112478) (lf 4630585349) (lf 4630585349)) (node (lf 52228882882575) (lf 7896071247040891846696) (lf 52228882882575) (lf 52228882882575)) (node (lf 4228309039) (lf 9002893888271801679880) (lf 4228309039) (lf 4228309039)) (lf 1908841)) (node (node (lf 110512261243017) (lf 13423370312) (lf 110512261243017) (lf 110512261243017)) (node (lf 57727112224777) (lf 8265042163909842763828) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729259986953) (lf 127554355527716) (lf 57729259986953) (lf 57729259986953)) (lf 974905)) (node (node (lf 96217938911367) (lf 7379517363785671557136) (lf 96217938911367) (lf 96217938911367)) (node (lf 3154485265) (lf 747682759690207244) (lf 3154485265) (lf 3154485265)) (node (lf 5704818709) (lf 1153049058962374692) (lf 5704818709) (lf 5704818709)) (lf 3326247)) (node (node (lf 84023517546408279848181766) (lf 810733700471226396) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 9076626847213796245654) (lf 1071946881670430756) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 876645) (lf 3187075))) (node (node (node (lf 13221798021) (lf 11275624488) (lf 13221798021) (lf 13221798021)) (node (lf 1466531) (lf 95669054717996) (lf 1466531) (lf 1466531)) (node (lf 141300197728441) (lf 9002749775282748817420) (lf 141300197728441) (lf 141300197728441)) (lf 7315497005)) (node (node (lf 1155085) (lf 14362001443) (lf 1155085) (lf 1155085)) (node (lf 1044928033423917192) (lf 12214501430) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 110514207752328) (lf 134152767569976) (lf 110514207752328) (lf 110514207752328)) (lf 17248821441)) (node (node (lf 79724190736521) (lf 9664364560) (lf 79724190736521) (lf 79724190736521)) (node (lf 12148170899) (lf 891797947900542990) (lf 12148170899) (lf 12148170899)) (node (lf 6510272597) (lf 9076897063737167347768) (lf 6510272597) (lf 6510272597)) (lf 3350935)) (node (node (lf 118209782145159) (lf 7084306415907579953182) (lf 118209782145159) (lf 118209782145159)) (node (lf 101717107974313) (lf 1071957876786708536) (lf 101717107974313) (lf 101717107974313)) (lf 1892515) (lf 774698305241579536))) (node (node (node (lf 13355786375) (lf 810743601377476654) (lf 13355786375) (lf 13355786375)) (node (lf 8412490009117514285188) (lf 7896125292435443646508) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 97926090784102505085681668) (lf 9002749776382260445198) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 16040911023)) (node (node (lf 95117487743109) (lf 85771570872336) (lf 95117487743109) (lf 95117487743109)) (node (lf 7315234829) (lf 1008916274136907848) (lf 7315234829) (lf 7315234829)) (node (lf 100344237589254090412032012) (lf 16375513168) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 3293449)) (node (node (lf 7748434236364146507923) (lf 8264952076524132401176) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101716973625493) (lf 1071941933398343700) (lf 101716973625493) (lf 101716973625493)) (lf 12765570287955020955674) (lf 3457357)) (node (node (lf 3825410057) (lf 7379517371482252951582) (lf 3825410057) (lf 3825410057)) (node (lf 1564861) (lf 140750777180230) (lf 1564861) (lf 1564861)) (lf 6778560549) (lf 878294296514854936))))) (node (node (node (node (node (lf 90117) (lf 810731500307120152) (lf 90117) (lf 90117)) (node (lf 101715094446217) (lf 864777995511398430) (lf 101715094446217) (lf 101715094446217)) (node (lf 1564843) (lf 135250333057104) (lf 1564843) (lf 1564843)) (lf 16443613413)) (node (node (lf 13355901063) (lf 95663149137955) (lf 13355901063) (lf 13355901063)) (node (lf 88859811084653856798556166) (lf 123156845821996) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 125907571875973) (lf 107762072190996) (lf 125907571875973) (lf 125907571875973)) (lf 16443662515)) (node (node (lf 95118293049477) (lf 7526983229984559317008) (lf 95118293049477) (lf 95118293049477)) (node (lf 130304812884133) (lf 1008918473160163404) (lf 130304812884133) (lf 130304812884133)) (node (lf 130306960629901) (lf 134156257230956) (lf 130306960629901) (lf 130306960629901)) (lf 3211535)) (node (node (lf 46731190542357) (lf 900803493995544600) (lf 46731190542357) (lf 46731190542357)) (node (lf 9002857885867424759972) (lf 747682760361295894) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 1728667) (lf 3490139))) (node (node (node (lf 1597575) (lf 864780749122306076) (lf 1597575) (lf 1597575)) (node (lf 10478164998020038606868) (lf 8264925063722461151272) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 499741) (lf 127552476479496) (lf 499741) (lf 499741)) (lf 6912794663)) (node (node (lf 110511187370119) (lf 12215148598) (lf 110511187370119) (lf 110511187370119)) (node (lf 3825541159) (lf 11677630510) (lf 3825541159) (lf 3825541159)) (node (lf 8486466154191170060422) (lf 6125057705276382412822) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 7986667575)) (node (node (lf 96216999387275) (lf 7895981161854204739600) (lf 96216999387275) (lf 96216999387275)) (node (lf 131403384971431) (lf 85221278613512) (lf 131403384971431) (lf 131403384971431)) (node (lf 53331750395921) (lf 7305739405685070168100) (lf 53331750395921) (lf 53331750395921)) (lf 3522847)) (node (node (lf 810733704834072708) (lf 8264898035527627112476) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 101717107957927) (lf 15973179502) (lf 101717107957927) (lf 101717107957927)) (lf 6510338135) (lf 3342701))) (node (node (node (lf 4630683653) (lf 10940039198) (lf 4630683653) (lf 4630683653)) (node (lf 855771350710796430) (lf 109962437656616) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12953575583) (lf 9003056017858387312648) (lf 12953575583) (lf 12953575583)) (lf 128108541542600)) (node (node (lf 7379454317793767399558) (lf 963882476215304259) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 92919941079177) (lf 1008905279020630068) (lf 92919941079177) (lf 92919941079177)) (node (lf 4899512329) (lf 17181212708) (lf 4899512329) (lf 4899512329)) (lf 1693418338862825528)) (node (node (lf 1187857) (lf 8265006115321614434320) (lf 1187857) (lf 1187857)) (node (lf 3020234769) (lf 1044920335097200652) (lf 3020234769) (lf 3020234769)) (node (lf 5839151175) (lf 1153049059096592422) (lf 5839151175) (lf 5839151175)) (lf 3162419)) (node (node (lf 100615985504407) (lf 8265006121918684200988) (lf 100615985504407) (lf 100615985504407)) (node (lf 31339772813353) (lf 891803996086911014) (lf 31339772813353) (lf 31339772813353)) (lf 843843) (lf 3441021))) (node (node (node (lf 2617319431) (lf 819749701120606252) (lf 2617319431) (lf 2617319431)) (node (lf 88255274378863047984037892) (lf 98967589650476) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 140750441906360) (lf 6051207674188580175886) (lf 140750441906360) (lf 140750441906360)) (lf 130307833233580)) (node (node (lf 42334217707533) (lf 6346364587667236257808) (lf 42334217707533) (lf 42334217707533)) (node (lf 11745468587) (lf 8265042170506912530496) (lf 11745468587) (lf 11745468587)) (node (lf 1679563) (lf 129755526299716) (lf 1679563) (lf 1679563)) (lf 3219847)) (node (node (lf 9731948680) (lf 86871619387416) (lf 9731948680) (lf 9731948680)) (node (lf 31339638579237) (lf 1098963530759962638) (lf 31339638579237) (lf 31339638579237)) (node (lf 5839069209) (lf 1071964470836330564) (lf 5839069209) (lf 5839069209)) (lf 3547567)) (node (node (lf 7896026205551489900678) (lf 94568603549726) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 106115288703145) (lf 1062957274601717828) (lf 106115288703145) (lf 106115288703145)) (lf 1990819) (lf 864780748316999696)))) (node (node (node (node (lf 548871) (lf 83568521404440) (lf 548871) (lf 548871)) (node (lf 101165338640520) (lf 112160789856286) (lf 101165338640520) (lf 101165338640520)) (node (lf 1400987) (lf 1099009161364930670) (lf 1400987) (lf 1400987)) (lf 16443547813)) (node (node (lf 22541666230281) (lf 13087653934) (lf 22541666230281) (lf 22541666230281)) (node (lf 96218610196615) (lf 819750795330633774) (lf 96218610196615) (lf 96218610196615)) (node (lf 1026930679425286276) (lf 134150351650836) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 2007157)) (node (node (lf 6346382602072256233604) (lf 6420223621556246741008) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1062952877763674276) (lf 14362001492) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1062970472097464460) (lf 135256305746036) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 3277077)) (node (node (lf 83418980840614172431630340) (lf 112160387203096) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 9002857885867424645268) (lf 1044920335768289302) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 794717) (lf 3514795))) (node (node (node (lf 1335443) (lf 10940022812) (lf 1335443) (lf 1335443)) (node (lf 846763051944411276) (lf 98967321215016) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12685058221) (lf 9002749773083725561864) (lf 12685058221) (lf 12685058221)) (lf 15638257831)) (node (node (lf 110510650499205) (lf 963875879145463872) (lf 110510650499205) (lf 110510650499205)) (node (lf 57728185999399) (lf 100067638165556) (lf 57728185999399) (lf 57728185999399)) (node (lf 57729259987013) (lf 8560027923010472411158) (lf 57729259987013) (lf 57729259987013)) (lf 16577781943)) (node (node (lf 9731956871) (lf 783705505637187600) (lf 9731956871) (lf 9731956871)) (node (lf 1071961176664260774) (lf 1098963530357309448) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 5839167571) (lf 8560172045895129923620) (lf 5839167571) (lf 5839167571)) (lf 3260709)) (node (node (lf 47830836387863) (lf 7527046286976412385308) (lf 47830836387863) (lf 47830836387863)) (node (lf 135802102669463) (lf 16510050422) (lf 135802102669463) (lf 135802102669463)) (lf 6510338129) (lf 3309935))) (node (node (node (lf 11074084997) (lf 878296496611885096) (lf 11074084997) (lf 11074084997)) (node (lf 303139) (lf 11274977320) (lf 303139) (lf 303139)) (node (lf 1564855) (lf 90169349013516) (lf 1564855) (lf 1564855)) (lf 128108541313192)) (node (node (lf 2885787659) (lf 117653516222531) (lf 2885787659) (lf 2885787659)) (node (lf 128104447402121) (lf 105565330604086) (lf 128104447402121) (lf 128104447402121)) (node (lf 57729796874249) (lf 127554489745446) (lf 57729796874249) (lf 57729796874249)) (lf 1711431637323710524)) (node (node (lf 1140973577) (lf 7896107262643771342864) (lf 1140973577) (lf 1140973577)) (node (lf 1369119578441187344) (lf 1107970729880502284) (lf 1369119578441187344) (lf 1369119578441187344)) (node (lf 65426780905495) (lf 882806687403638840) (lf 65426780905495) (lf 65426780905495)) (lf 3359031)) (node (node (lf 118209782161559) (lf 112160655638556) (lf 118209782161559) (lf 118209782161559)) (node (lf 35737953542169) (lf 1071947981182058534) (lf 35737953542169) (lf 35737953542169)) (lf 1925349) (lf 3383707))) (node (node (node (lf 4764852231) (lf 918828892922937388) (lf 4764852231) (lf 4764852231)) (node (lf 95119098552453) (lf 7527136367765052981292) (lf 95119098552453) (lf 95119098552453)) (node (lf 680003) (lf 129751902421006) (lf 680003) (lf 680003)) (lf 130307430383788)) (node (node (lf 81000834017446539126980612) (lf 83572547584016) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 15771984011) (lf 1008911876090396736) (lf 15771984011) (lf 15771984011)) (node (lf 1679437) (lf 13288210502) (lf 1679437) (lf 1679437)) (lf 3350935)) (node (node (lf 82814444134824463330082835) (lf 8264898033328603856920) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 64324987297813) (lf 738675560972320788) (lf 64324987297813) (lf 64324987297813)) (node (lf 6510256153) (lf 1044943972181082182) (lf 6510256153) (lf 6510256153)) (lf 3293509)) (node (node (lf 1677910037) (lf 783713202218582046) (lf 1677910037) (lf 1677910037)) (node (lf 864792845495992488) (lf 140750642962500) (lf 864792845495992488) (lf 864792845495992488)) (lf 7852597349) (lf 107212048072720)))) (node (node (node (node (lf 1106053) (lf 13087473688) (lf 1106053) (lf 1106053)) (node (lf 253979) (lf 123155906297886) (lf 253979) (lf 253979)) (node (lf 4362575917) (lf 9076428662987640897544) (lf 4362575917) (lf 4362575917)) (lf 7986815079)) (node (node (lf 79791760605864921497911300) (lf 98961684193332) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8486322024707362447522) (lf 864786791604420654) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 12027736542807803314182) (lf 1153055654958497812) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 7852433461)) (node (node (lf 7527046286980775231620) (lf 756683907872915472) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1062952877763625100) (lf 698136016694919176) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 16040648847) (lf 7231871364596804927524) (lf 16040648847) (lf 16040648847)) (lf 3408153)) (node (node (lf 86321931657349) (lf 117657945423896) (lf 86321931657349) (lf 86321931657349)) (node (lf 31339772698647) (lf 11141341222) (lf 31339772698647) (lf 31339772698647)) (lf 6241820701) (lf 3211625))) (node (node (node (lf 872488965) (lf 810734798842003486) (lf 872488965) (lf 872488965)) (node (lf 8117414155484147122316) (lf 100066832859176) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4362592311) (lf 882780299124572168) (lf 4362592311) (lf 4362592311)) (lf 16577781959)) (node (node (lf 92919001391241) (lf 918844280247222307) (lf 92919001391241) (lf 92919001391241)) (node (lf 7046766629) (lf 105565196386356) (lf 7046766629) (lf 7046766629)) (node (lf 44535120453641) (lf 107763145932836) (lf 44535120453641) (lf 44535120453641)) (lf 974965)) (node (node (lf 96217938911371) (lf 810727103401459728) (lf 96217938911371) (lf 96217938911371)) (node (lf 8781505959233624260750) (lf 698140415009931276) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5704933445) (lf 9076689887159191650340) (lf 5704933445) (lf 5704933445)) (lf 3211559)) (node (node (lf 84022336846697872777953286) (lf 783712102706954268) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 7010591510958326464662) (lf 891802896575283236) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 17181712604) (lf 3408249))) (node (node (node (lf 13221601413) (lf 918841537642201128) (lf 13221601413) (lf 13221601413)) (node (lf 1351843) (lf 7379481350381815316524) (lf 1351843) (lf 1351843)) (node (lf 1581121) (lf 134149814779916) (lf 1581121) (lf 1581121)) (lf 16040943787)) (node (node (lf 13624254603) (lf 1335380) (lf 13624254603) (lf 13624254603)) (node (lf 128105521160329) (lf 8265060179407863906358) (lf 128105521160329) (lf 128105521160329)) (node (lf 128106595147913) (lf 12348686392) (lf 128106595147913) (lf 128106595147913)) (lf 17181884606)) (node (node (lf 44531361882121) (lf 112159850332176) (lf 44531361882121) (lf 44531361882121)) (node (lf 3691421747) (lf 747682759824424974) (lf 3691421747) (lf 3691421747)) (node (lf 135254360342678) (lf 9003056044246666379320) (lf 135254360342678) (lf 135254360342678)) (lf 3440955)) (node (node (lf 100615985488007) (lf 6420223629252828135454) (lf 100615985488007) (lf 100615985488007)) (node (lf 4362543145) (lf 891813891691561016) (lf 4362543145) (lf 4362543145)) (lf 1925351) (lf 756694357259911184))) (node (node (node (lf 9597689991) (lf 963877534184423468) (lf 9597689991) (lf 9597689991)) (node (lf 125906229502117) (lf 900814489111822380) (lf 125906229502117) (lf 125906229502117)) (node (lf 1728707) (lf 7231862345302922264590) (lf 1728707) (lf 1728707)) (lf 201218077802542)) (node (node (lf 95118293049483) (lf 6641530507245635469328) (lf 95118293049483) (lf 95118293049483)) (node (lf 4094009381) (lf 123158187999296) (lf 4094009381) (lf 4094009381)) (node (lf 44535388872717) (lf 15570108496) (lf 44535388872717) (lf 44535388872717)) (lf 3211529)) (node (node (lf 12013723795) (lf 783709903683698712) (lf 12013723795) (lf 12013723795)) (node (lf 101716973740197) (lf 891797948303196180) (lf 101716973740197) (lf 101716973740197)) (lf 794697) (lf 3227975)) (node (node (lf 31337759285257) (lf 7379508364282998194206) (lf 31337759285257) (lf 31337759285257)) (node (lf 516147) (lf 1071965573368102982) (lf 516147) (lf 516147)) (lf 7315693605) (lf 13087408144)))) (node (node (node (node (lf 1597573) (lf 774708756574732316) (lf 1597573) (lf 1597573)) (node (lf 1269907) (lf 7527046293573482151976) (lf 1269907) (lf 1269907)) (node (lf 4094074909) (lf 91268592222216) (lf 4094074909) (lf 4094074909)) (lf 7449927751)) (node (node (lf 84122371432583) (lf 864791194952532022) (lf 84122371432583) (lf 84122371432583)) (node (lf 1384489) (lf 918829987132964910) (lf 1384489) (lf 1384489)) (node (lf 13490512007) (lf 10066984982) (lf 13490512007) (lf 13490512007)) (lf 134706416615604)) (node (node (lf 81604190059559036492267526) (lf 6641602564839673528336) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 7449468967) (lf 747682759421771784) (lf 7449468967) (lf 7449468967)) (node (lf 15973531790) (lf 9002758795676143108132) (lf 15973531790) (lf 15973531790)) (lf 3490077)) (node (node (lf 6641530511650192507012) (lf 8264852999531353325596) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 93696104730989123407855654) (lf 13288824902) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 15101305037) (lf 3178861))) (node (node (node (lf 1409392645) (lf 89620801552414) (lf 1409392645) (lf 1409392645)) (node (lf 10551816850382935736334) (lf 105564391079976) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4228309023) (lf 891787498379329544) (lf 4228309023) (lf 4228309023)) (lf 7047028777)) (node (node (lf 6198790635083801870468) (lf 112155823800355) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 3825541129) (lf 109963242962996) (lf 3825541129) (lf 3825541129)) (node (lf 5436416069) (lf 129753378816036) (lf 5436416069) (lf 5436416069)) (lf 958569)) (node (node (lf 10671480967) (lf 7527091316375616405520) (lf 10671480967) (lf 10671480967)) (node (lf 4362461225) (lf 828747552983023628) (lf 4362461225) (lf 4362461225)) (node (lf 7852433429) (lf 9003074047650059616292) (lf 7852433429) (lf 7852433429)) (lf 3178801)) (node (node (lf 87421443301523) (lf 8264952078723155656732) (lf 87421443301523) (lf 87421443301523)) (node (lf 9076653869361651826838) (lf 1098968479434702884) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 942181) (lf 3219847))) (node (node (node (lf 7231862348606289805445) (lf 783720904101576748) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1351717) (lf 7084360466799689891884) (lf 1351717) (lf 1351717)) (node (lf 106115624304824) (lf 7231952416195958210572) (lf 106115624304824) (lf 106115624304824)) (lf 13429720636300764741676)) (node (node (lf 24740957888523) (lf 14362632278) (lf 24740957888523) (lf 24740957888523)) (node (lf 1044936279962468488) (lf 117659958689846) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1044945627757707400) (lf 135252279214136) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 17248813248)) (node (node (lf 79724123619464) (lf 117657408552976) (lf 79724123619464) (lf 79724123619464)) (node (lf 12282388627) (lf 85221681266702) (lf 12282388627) (lf 12282388627)) (node (lf 712789) (lf 891820483728162884) (lf 712789) (lf 712789)) (lf 3375425)) (node (node (lf 6715326495144419672198) (lf 7379454321087469649950) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 101717107974297) (lf 1098979474550980664) (lf 101717107974297) (lf 101717107974297)) (lf 1990891) (lf 878296495001272336))) (node (node (node (lf 10134610055) (lf 864786796906020910) (lf 10134610055) (lf 10134610055)) (node (lf 8412526037914533249156) (lf 112161729380396) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 97926681079912863791333380) (lf 9076536752677232869390) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1958063)) (node (node (lf 112709673787525) (lf 6198817656675055681552) (lf 112709673787525) (lf 112709673787525)) (node (lf 59926403915789) (lf 13422461000) (lf 59926403915789) (lf 59926403915789)) (node (lf 130305886871749) (lf 16509747280) (lf 130305886871749) (lf 130305886871749)) (lf 3326217)) (node (node (lf 1220629) (lf 98966247473176) (lf 1220629) (lf 1220629)) (node (lf 134702591025317) (lf 1098963531162615828) (lf 134702591025317) (lf 134702591025317)) (lf 1810643) (lf 3178833)) (node (node (lf 10330428896601853558792) (lf 819741999237611550) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1548467) (lf 127553751547984) (lf 1548467) (lf 1548467)) (lf 15906709733) (lf 774708756306296856))))) (node (node (node (node (node (lf 548869) (lf 819738699561877528) (lf 548869) (lf 548869)) (node (lf 828746454143238280) (lf 105563719991326) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1564827) (lf 1062977065811017832) (lf 1564827) (lf 1564827)) (lf 15906676933)) (node (node (lf 13356032135) (lf 95663149309998) (lf 13356032135) (lf 13356032135)) (node (lf 88859811120682653817520134) (lf 810743596075876398) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1026932878649893058) (lf 9932767252) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 16577880243)) (node (node (lf 112710479093893) (lf 711647911599128592) (lf 112710479093893) (lf 112710479093893)) (node (lf 130303739076749) (lf 13690896460) (lf 130303739076749) (lf 130303739076749)) (node (lf 1062970472097464516) (lf 135255768875116) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 3244303)) (node (node (lf 46732801155093) (lf 7896107267041817853976) (lf 46732801155093) (lf 46732801155093)) (node (lf 9002857885867424759956) (lf 882790749182656534) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 1663131) (lf 3539291))) (node (node (node (lf 1204363) (lf 864776894858919964) (lf 1204363) (lf 1204363)) (node (lf 10478164998020038606860) (lf 95668786282536) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12953559221) (lf 129751499767816) (lf 12953559221) (lf 12953559221)) (lf 16040927463)) (node (node (lf 110512261111943) (lf 900825489529700416) (lf 110512261111943) (lf 110512261111943)) (node (lf 2751782921) (lf 8265105211006091182126) (lf 2751782921) (lf 2751782921)) (node (lf 1646665) (lf 6789140491931134230550) (lf 1646665) (lf 1646665)) (lf 16577880279)) (node (node (lf 9731956875) (lf 94567664025616) (lf 9731956875) (lf 9731956875)) (node (lf 131403384971407) (lf 1044920334828765192) (lf 131403384971407) (lf 131403384971407)) (node (lf 53331750363153) (lf 8560118002699601379364) (lf 53331750363153) (lf 53331750363153)) (lf 3178789)) (node (node (lf 810733705035423876) (lf 92369446043676) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 105015777091751) (lf 16375513115) (lf 105015777091751) (lf 105015777091751)) (lf 6510338079) (lf 3162479))) (node (node (node (lf 4630814725) (lf 10603749406) (lf 4630814725) (lf 4630814725)) (node (lf 87421510402190) (lf 918826688598081576) (lf 87421510402190) (lf 87421510402190)) (node (lf 1581247) (lf 9003074032256896827400) (lf 1581247) (lf 1581247)) (lf 128108541542568)) (node (node (lf 7379454317793767399556) (lf 963882483530252364) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 128104447402149) (lf 12080283700) (lf 128104447402149) (lf 128104447402149)) (node (lf 57729259970569) (lf 101166210285606) (lf 57729259970569) (lf 57729259970569)) (lf 208914994790460)) (node (node (lf 9346855575561) (lf 105562780467216) (lf 9346855575561) (lf 9346855575561)) (node (lf 4362444817) (lf 1062934733606715404) (lf 4362444817) (lf 4362444817)) (node (lf 7986667591) (lf 9003074048749571244070) (lf 7986667591) (lf 7986667591)) (lf 3375413)) (node (node (lf 118208171548823) (lf 105563585773596) (lf 118208171548823) (lf 118208171548823)) (node (lf 31339772813337) (lf 91269867634726) (lf 31339772813337) (lf 31339772813337)) (lf 843811) (lf 3473789))) (node (node (node (lf 4764803079) (lf 864785697394393132) (lf 4764803079) (lf 4764803079)) (node (lf 88255274414891845003001860) (lf 7527091331768779194412) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 565315) (lf 90169483231246) (lf 565315) (lf 565315)) (lf 1067481769849749676)) (node (node (lf 42334217805837) (lf 6420151563962208682000) (lf 42334217805837) (lf 42334217805837)) (node (lf 11611234443) (lf 109964048269376) (lf 11611234443) (lf 11611234443)) (node (lf 15772262603) (lf 134153572876356) (lf 15772262603) (lf 15772262603)) (lf 3260675)) (node (node (lf 9731932296) (lf 7379454317788934766616) (lf 9731932296) (lf 9731932296)) (node (lf 31339638464533) (lf 1107970730014720014) (lf 31339638464533) (lf 31339638464533)) (node (lf 712729) (lf 1098986069003206724) (lf 712729) (lf 712729)) (lf 3178821)) (node (node (lf 7896026205551422750854) (lf 6715398556030482104350) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 106115288703129) (lf 1071964473856475204) (lf 106115288703129) (lf 106115288703129)) (lf 8929278100447367282850) (lf 918813493921341456)))) (node (node (node (node (lf 155659) (lf 107212584943640) (lf 155659) (lf 155659)) (node (lf 101165338624136) (lf 963857187447930910) (lf 101165338624136) (lf 101165338624136)) (node (lf 855787295240175770) (lf 1108016360619688046) (lf 855787295240175770) (lf 855787295240175770)) (lf 15369543845)) (node (node (lf 40133852274697) (lf 864790095440904244) (lf 40133852274697) (lf 40133852274697)) (node (lf 127005338443943) (lf 7896026214343152943150) (lf 127005338443943) (lf 127005338443943)) (node (lf 1026932878448541828) (lf 135249863294996) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 958549)) (node (node (lf 7526974222789667537028) (lf 6641584550441164013584) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1062944631225090188) (lf 15033172052) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8707854107422429315212) (lf 17181868148) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 3293461)) (node (node (lf 86321931657363) (lf 963853888913047576) (lf 86321931657363) (lf 86321931657363)) (node (lf 1499191) (lf 1071941933532561430) (lf 1499191) (lf 1499191)) (lf 6510321693) (lf 3539297))) (node (node (node (lf 1597587) (lf 13087506460) (lf 1597587) (lf 1597587)) (node (lf 990878240020267148) (lf 7379517376979811090472) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12685058205) (lf 1153011673687425032) (lf 12685058205) (lf 12685058205)) (lf 16577847527)) (node (node (lf 92919001325701) (lf 1008911880586788928) (lf 92919001325701) (lf 92919001325701)) (node (lf 57727112241161) (lf 7527136372163099492404) (lf 57727112241161) (lf 57727112241161)) (node (lf 40136939708425) (lf 882787995705966614) (lf 40136939708425) (lf 40136939708425)) (lf 16577650871)) (node (node (lf 96217938927759) (lf 7895990169053459496976) (lf 96217938927759) (lf 96217938927759)) (node (lf 1071952929991475342) (lf 1107970729612066824) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 14430134419) (lf 9002893903664964468772) (lf 14430134419) (lf 14430134419)) (lf 3309861)) (node (node (lf 47832447000599) (lf 774704903452196892) (lf 47832447000599) (lf 47832447000599)) (node (lf 135801968418983) (lf 747687708499165220) (lf 135801968418983) (lf 135801968418983)) (lf 1585320401457348688) (lf 3342703))) (node (node (node (lf 13221568645) (lf 783718705078321192) (lf 13221568645) (lf 13221568645)) (node (lf 319523) (lf 8265105207707556298792) (lf 319523) (lf 319523)) (node (lf 12819226783) (lf 107761535320076) (lf 12819226783) (lf 12819226783)) (lf 128108407095464)) (node (node (lf 5033271307) (lf 117660831105108) (lf 5033271307) (lf 5033271307)) (node (lf 101716168319113) (lf 7896107283534492270646) (lf 101716168319113) (lf 101716168319113)) (node (lf 7047028745) (lf 129753513033766) (lf 7047028745) (lf 7047028745)) (lf 17249001711)) (node (node (lf 44531361898505) (lf 8265042144118633463824) (lf 44531361898505) (lf 44531361898505)) (node (lf 1369129474180087824) (lf 698140415144149006) (lf 1369129474180087824) (lf 1369129474180087824)) (node (lf 135804116066455) (lf 8707746009480191049784) (lf 135804116066455) (lf 135804116066455)) (lf 3408183)) (node (node (lf 100615985488019) (lf 10469670940) (lf 100615985488019) (lf 100615985488019)) (node (lf 4362543157) (lf 1098969578946330662) (lf 4362543157) (lf 4362543157)) (lf 1990885) (lf 734170311808974864))) (node (node (node (lf 2617434119) (lf 918841537910636588) (lf 2617434119) (lf 2617434119)) (node (lf 125905692598437) (lf 864785692092792876) (lf 125905692598437) (lf 125905692598437)) (node (lf 1614019) (lf 135249460641806) (lf 1614019) (lf 1614019)) (lf 1957999)) (node (node (lf 81000834017453136398098436) (lf 5829873768000938803216) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 8633859947400709554314) (lf 12885590080) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 44535388921925) (lf 127556637229126) (lf 44535388921925) (lf 44535388921925)) (lf 3514795)) (node (node (lf 10134659219) (lf 92369177608216) (lf 10134659219) (lf 10134659219)) (node (lf 93091568025198314593337380) (lf 747682760227078164) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 696393) (lf 1098987168514834502) (lf 696393) (lf 696393)) (lf 3342661)) (node (node (lf 31337759301641) (lf 8264925058224903012382) (lf 31337759301641) (lf 31337759301641)) (node (lf 864792845495992472) (lf 108862053679174) (lf 864792845495992472) (lf 864792845495992472)) (lf 7047258181) (lf 963849490866397200)))) (node (node (node (node (lf 1138821) (lf 711654507528044572) (lf 1138821) (lf 1138821)) (node (lf 221203) (lf 6420241649148895789096) (lf 221203) (lf 221203)) (node (lf 4362575901) (lf 78074452492296) (lf 4362575901) (lf 4362575901)) (lf 7047274567)) (node (node (lf 79791760605869319544422404) (lf 1008905283517022260) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 8486285992611741450374) (lf 105564793733166) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 98531217821732469624815622) (lf 90170020102166) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 16443654372)) (node (node (lf 7527046286980976582788) (lf 7895963147455695224848) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 1433647) (lf 698139315229851656) (lf 1433647) (lf 1433647)) (node (lf 15973564614) (lf 7305658340891777351716) (lf 15973564614) (lf 15973564614)) (lf 3375389)) (node (node (lf 99516339658901) (lf 123155503644696) (lf 99516339658901) (lf 99516339658901)) (node (lf 65424767508519) (lf 12349300792) (lf 65424767508519) (lf 65424767508519)) (lf 761933) (lf 3228009))) (node (node (node (lf 1409359877) (lf 819744752982736926) (lf 1409359877) (lf 1409359877)) (node (lf 1302559) (lf 7527136365566029725736) (lf 1302559) (lf 1302559)) (node (lf 4362592303) (lf 8560172030501967134728) (lf 4362592303) (lf 4362592303)) (lf 16577781927)) (node (node (lf 110511187435657) (lf 918844288233209928) (lf 110511187435657) (lf 110511187435657)) (node (lf 31338833158153) (lf 7527172400960118521908) (lf 31338833158153) (lf 31338833158153)) (node (lf 7047028807) (lf 108862657576996) (lf 7047028807) (lf 7047028807)) (lf 974953)) (node (node (lf 10671480971) (lf 98965710602256) (lf 10671480971) (lf 10671480971)) (node (lf 3154485289) (lf 10403020812) (lf 3154485289) (lf 3154485289)) (node (lf 46734814781461) (lf 1153030367264423972) (lf 46734814781461) (lf 46734814781461)) (lf 3227943)) (node (node (lf 84023517546408279848181778) (lf 8264925057125391384604) (lf 84023517546408279848181778) (lf 84023517546408279848181778)) (node (lf 9076653869361651925158) (lf 1044925283906158628) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 2097377) (lf 3449251))) (node (node (node (lf 11074183301) (lf 107213658685480) (lf 11074183301) (lf 11074183301)) (node (lf 1368227) (lf 7527055302971760164908) (lf 1368227) (lf 1368227)) (node (lf 1441187619047702584) (lf 135249326424076) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 1071986469458493610)) (node (node (lf 11476787339) (lf 688195) (lf 11476787339) (lf 11476787339)) (node (lf 828755251310133384) (lf 112162400469046) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 128106595131529) (lf 127555697705016) (lf 128106595131529) (lf 128106595131529)) (lf 17181819070)) (node (node (lf 5435957261) (lf 963849490866536464) (lf 5435957261) (lf 5435957261)) (node (lf 92487031301390908245950482) (lf 828747553117241358) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 135254360244374) (lf 9076843020541638803512) (lf 135254360244374) (lf 135254360244374)) (lf 3506491)) (node (node (lf 118208171532423) (lf 6641584558137745408030) (lf 118208171532423) (lf 118208171532423)) (node (lf 4362543129) (lf 101165472284728) (lf 4362543129) (lf 4362543129)) (lf 1990887) (lf 878294295977984016))) (node (node (node (lf 10134560903) (lf 11544059948) (lf 10134560903) (lf 10134560903)) (node (lf 6641602578041397330052) (lf 109962706092076) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1613893) (lf 7305649321597894688782) (lf 1613893) (lf 1613893)) (lf 1958119)) (node (node (lf 112710479093899) (lf 7084252365015470014480) (lf 112710479093899) (lf 112710479093899)) (node (lf 3020201997) (lf 112163608428616) (lf 3020201997) (lf 3020201997)) (node (lf 59928820162573) (lf 15838576720) (lf 59928820162573) (lf 59928820162573)) (lf 3227913)) (node (node (lf 14161207443) (lf 8264925054926368129048) (lf 14161207443) (lf 14161207443)) (node (lf 134702591025331) (lf 85222083919892) (lf 134702591025331) (lf 134702591025331)) (lf 794649) (lf 3293511)) (node (node (lf 1677893641) (lf 810734799982854174) (lf 1677893641) (lf 1677893641)) (node (lf 417835) (lf 1098987171132375110) (lf 417835) (lf 417835)) (lf 7852564549) (lf 702645109250031640)))) (node (node (node (node (lf 1138823) (lf 783715955829489692) (lf 1138823) (lf 1138823)) (node (lf 1269899) (lf 774711500521963560) (lf 1269899) (lf 1269899)) (node (lf 499765) (lf 107761266884616) (lf 499765) (lf 499765)) (lf 7449927719)) (node (node (lf 92918464454791) (lf 100066497560630) (lf 92918464454791) (lf 92918464454791)) (node (lf 2751782949) (lf 112161863598126) (lf 2751782949) (lf 2751782949)) (node (lf 118210990497927) (lf 127553416003606) (lf 118210990497927) (lf 118210990497927)) (lf 134706416615604)) (node (node (lf 9961448974183116652550) (lf 7084324422609508073488) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 7449468943) (lf 828747552714588168) (lf 7449468943) (lf 7449468943)) (node (lf 130855441318030) (lf 9076545771971115532324) (lf 130855441318030) (lf 130855441318030)) (lf 3522845)) (node (node (lf 702645114753925252) (lf 86871887822876) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 93696104730989123407855638) (lf 1269840) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 15101304989) (lf 3195245))) (node (node (node (lf 2483134469) (lf 86867056287774) (lf 2483134469) (lf 2483134469)) (node (lf 10551960965571011592206) (lf 7527172394363048755240) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4228243487) (lf 8560181037701221892104) (lf 4228243487) (lf 4228243487)) (lf 13282128667113555558440)) (node (node (lf 7379382255801213173892) (lf 112161125466188) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 7046897705) (lf 918833285667848244) (lf 7046897705) (lf 7046897705)) (node (lf 57729796874309) (lf 130852890460196) (lf 57729796874309) (lf 57729796874309)) (lf 7852597305)) (node (node (lf 11745222791) (lf 100065222246416) (lf 11745222791) (lf 11745222791)) (node (lf 3154452497) (lf 882790748511567884) (lf 3154452497) (lf 3154452497)) (node (lf 51132995510293) (lf 1153055656032239652) (lf 51132995510293) (lf 51132995510293)) (lf 3211569)) (node (node (lf 100615582834835) (lf 98966515908636) (lf 100615582834835) (lf 100615582834835)) (node (lf 9076653868811560468630) (lf 1107975678689460260) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 827459) (lf 3375485))) (node (node (node (lf 1105927) (lf 878297596391964716) (lf 1105927) (lf 1105927)) (node (lf 29140078370853) (lf 7527082324569524437036) (lf 29140078370853) (lf 29140078370853)) (node (lf 1153027620231151800) (lf 828739302619283468) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 130307900154029)) (node (node (lf 42333143932939) (lf 14362894422) (lf 42333143932939) (lf 42333143932939)) (node (lf 1044936279962452104) (lf 123157516910646) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 1044945627757707400) (lf 108864805060676) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 3162371)) (node (node (lf 79724123619464) (lf 123154966773776) (lf 79724123619464) (lf 79724123619464)) (node (lf 16308920467) (lf 1044920335231418382) (lf 16308920467) (lf 16308920467)) (node (lf 5839167513) (lf 9002902928456405270596) (lf 5839167513) (lf 5839167513)) (lf 3408193)) (node (node (lf 7895918115861830975622) (lf 92369580261406) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 106115288719529) (lf 891820488761327684) (lf 106115288719529) (lf 106115288719529)) (lf 1925315) (lf 783715955024183312))) (node (node (node (lf 11208351879) (lf 900815593925050414) (lf 11208351879) (lf 11208351879)) (node (lf 8412526040113556504708) (lf 1008900880974118956) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 97926681115941660810297348) (lf 1153011674090078222) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 1990771)) (node (node (lf 95118293082253) (lf 6420178585559972954128) (lf 95118293082253) (lf 95118293082253)) (node (lf 95119232770189) (lf 117661166649416) (lf 95119232770189) (lf 95119232770189)) (node (lf 130305886871693) (lf 2097232) (lf 130305886871693) (lf 130305886871693)) (lf 3195149)) (node (node (lf 15944596496403) (lf 8264961083723387158552) (lf 15944596496403) (lf 15944596496403)) (node (lf 134702591025301) (lf 1107970730417373204) (lf 134702591025301) (lf 134702591025301)) (lf 1810635) (lf 3211601)) (node (node (lf 84122774184073) (lf 100066161770526) (lf 84122774184073) (lf 84122774184073)) (node (lf 1548459) (lf 129752774836304) (lf 1548459) (lf 1548459)) (lf 16443580645) (lf 774702703288090648))))) (node (node (node (node (node (lf 90119) (lf 864780748853870616) (lf 90119) (lf 90119)) (node (lf 84122707067016) (lf 7896107270340352737310) (lf 84122707067016) (lf 84122707067016)) (node (lf 1466539) (lf 1071984265065775208) (lf 1466539) (lf 1466539)) (lf 15906676901)) (node (node (lf 1122313) (lf 1008913530592428078) (lf 1122313) (lf 1122313)) (node (lf 88859811120685952352403462) (lf 8264952088618760306734) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 918844288368394372) (lf 127553281785876) (lf 918844288368394372) (lf 918844288368394372)) (lf 16309182643)) (node (node (lf 112711552835717) (lf 86871082516496) (lf 112711552835717) (lf 112711552835717)) (node (lf 130304812884109) (lf 117661435084876) (lf 130304812884109) (lf 130304812884109)) (node (lf 990904631520952460) (lf 17181802604) (lf 990904631520952460) (lf 990904631520952460)) (lf 3293455)) (node (node (lf 46732801187861) (lf 8265042148516679974936) (lf 46732801187861) (lf 46732801187861)) (node (lf 9002839869819446395028) (lf 891797948437413910) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 120960373571738) (lf 3318163))) (node (node (node (lf 1335435) (lf 85767544659996) (lf 1335435) (lf 1335435)) (node (lf 85837127663780156267462668) (lf 7527082322370501181480) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12953559213) (lf 134149546344456) (lf 12953559213) (lf 12953559213)) (lf 16577798375)) (node (node (lf 84122371432581) (lf 105564055699520) (lf 84122371432581) (lf 84122371432581)) (node (lf 7046766631) (lf 117659421818926) (lf 7046766631) (lf 7046766631)) (node (lf 44535120453701) (lf 7231862349700968775702) (lf 44535120453701) (lf 44535120453701)) (lf 16577880247)) (node (node (lf 87420906365063) (lf 7379481334988652527632) (lf 87420906365063) (lf 87420906365063)) (node (lf 131403384938639) (lf 1062934733338279944) (lf 131403384938639) (lf 131403384938639)) (node (lf 1513254010118275088) (lf 9076626836764408348708) (lf 1513254010118275088) (lf 1513254010118275088)) (lf 3195173)) (node (node (lf 1237015) (lf 6641602571436743295004) (lf 1237015) (lf 1237015)) (node (lf 101717107859607) (lf 16375832692) (lf 101717107859607) (lf 101717107859607)) (lf 6376054815) (lf 3244399))) (node (node (node (lf 9463472261) (lf 13087522846) (lf 9463472261) (lf 9463472261)) (node (lf 104464276209814) (lf 8265060171711282511912) (lf 104464276209814) (lf 104464276209814)) (node (lf 12819292335) (lf 78074720927756) (lf 12819292335) (lf 12819292335)) (lf 1049465172316979368)) (node (node (lf 1138699) (lf 13691805772) (lf 1138699) (lf 1138699)) (node (lf 101716168335497) (lf 117659824472116) (lf 101716168335497) (lf 101716168335497)) (node (lf 7047094345) (lf 107763280150566) (lf 7047094345) (lf 7047094345)) (lf 208914994659388)) (node (node (lf 1140973581) (lf 7527172381168909221904) (lf 1140973581) (lf 1140973581)) (node (lf 4362412049) (lf 1071941932861472780) (lf 4362412049) (lf 4362412049)) (node (lf 5839052823) (lf 1153055656166457382) (lf 5839052823) (lf 5839052823)) (lf 3391797)) (node (node (lf 100615582834823) (lf 7527172387765978988572) (lf 100615582834823) (lf 100615582834823)) (node (lf 3825655861) (lf 1044926383417786406) (lf 3825655861) (lf 3825655861)) (lf 106994141370981130044981282) (lf 3506557))) (node (node (node (lf 1543626759) (lf 900814494413422636) (lf 1543626759) (lf 1543626759)) (node (lf 88255274414894044026257412) (lf 8264961094718503436332) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 581699) (lf 107761669537806) (lf 581699) (lf 581699)) (lf 130307833036972)) (node (node (lf 80999653353768227677749252) (lf 7379382255796850196496) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 15772000427) (lf 112163071557696) (lf 15772000427) (lf 15772000427)) (node (lf 1663115) (lf 135253084520516) (lf 1663115) (lf 1663115)) (lf 3293443)) (node (node (lf 1204243) (lf 756688305919426584) (lf 1204243) (lf 1204243)) (node (lf 64325255864357) (lf 698140415546802196) (lf 64325255864357) (lf 64325255864357)) (node (lf 6510256201) (lf 1107993268392165444) (lf 6510256201) (lf 6510256201)) (lf 3195205)) (node (node (lf 1253401) (lf 7084333437505344225310) (lf 1253401) (lf 1253401)) (node (lf 101716973658265) (lf 1098986071620747332) (lf 101716973658265) (lf 101716973658265)) (lf 1876069) (lf 918841536031588368)))) (node (node (node (node (lf 548883) (lf 963853888912908312) (lf 548883) (lf 548883)) (node (lf 1269787) (lf 10603888670) (lf 1269787) (lf 1269787)) (node (lf 1548349) (lf 76974940848136) (lf 1548349) (lf 1548349)) (lf 1892455)) (node (node (lf 79790579942186610048679940) (lf 918841538447507508) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 100617059360903) (lf 8264961095818015064110) (lf 100617059360903) (lf 100617059360903)) (node (lf 1630279) (lf 17181081620) (lf 1630279) (lf 1630279)) (lf 958517)) (node (node (lf 7527046280383705464964) (lf 7379454313390888255504) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1062952877763674252) (lf 123159664394326) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1062970472097415308) (lf 17181884534) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 3162391)) (node (node (lf 99516071190675) (lf 1008889885857841176) (lf 99516071190675) (lf 99516071190675)) (node (lf 31339772796967) (lf 1098963531296833558) (lf 31339772796967) (lf 31339772796967)) (lf 6241820749) (lf 3162467))) (node (node (node (lf 7158066364012550996100) (lf 774708756708950046) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 990895282651873428) (lf 7896026211044618059816) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12684992669) (lf 9002758780282980319240) (lf 12684992669) (lf 12684992669)) (lf 16040911047)) (node (node (lf 110511187370117) (lf 12886237248) (lf 110511187370117) (lf 110511187370117)) (node (lf 3825541157) (lf 864790090139303988) (lf 3825541157) (lf 3825541157)) (node (lf 5436416071) (lf 91270471270436) (lf 5436416071) (lf 5436416071)) (lf 1112522164304265398)) (node (node (lf 10671497359) (lf 95667175669776) (lf 10671497359) (lf 10671497359)) (node (lf 1071961176664260750) (lf 698136016963354636) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16309182611) (lf 9076680879959936892964) (lf 16309182611) (lf 16309182611)) (lf 3326245)) (node (node (lf 30238650327059) (lf 7895981168451274506268) (lf 30238650327059) (lf 30238650327059)) (node (lf 135802505322663) (lf 828752501791981604) (lf 135802505322663) (lf 135802505322663)) (lf 1843420) (lf 3482023))) (node (node (node (lf 10000375941) (lf 810740302842593320) (lf 10000375941) (lf 10000375941)) (node (lf 352291) (lf 117659019165736) (lf 352291) (lf 352291)) (node (lf 1564847) (lf 9395896332) (lf 1564847) (lf 1564847)) (lf 7449976939)) (node (node (lf 9597722763) (lf 123156241842260) (lf 9597722763) (lf 9597722763)) (node (lf 128105521160357) (lf 8265042165009354391606) (lf 128105521160357) (lf 128105521160357)) (node (lf 128106595147973) (lf 135251071254566) (lf 128106595147973) (lf 128106595147973)) (lf 17249001663)) (node (node (lf 5435957263) (lf 109960827043856) (lf 5435957263) (lf 5435957263)) (node (lf 1369129474180055056) (lf 10403037198) (lf 1369129474180055056) (lf 1369129474180055056)) (node (lf 135254360342726) (lf 891813886658396216) (lf 135254360342726) (lf 135254360342726)) (lf 3424567)) (node (node (lf 118208171532435) (lf 117658213859356) (lf 118208171532435) (lf 118208171532435)) (node (lf 3825639465) (lf 1107976778201088038) (lf 3825639465) (lf 3825639465)) (lf 1876163) (lf 684626312694005776))) (node (node (node (lf 4764917767) (lf 94568939421740) (lf 4764917767) (lf 4764917767)) (node (lf 99517145063557) (lf 105564659515436) (lf 99517145063557) (lf 99517145063557)) (node (lf 1630403) (lf 6125057700878335901710) (lf 1630403) (lf 1630403)) (lf 1648378493627318318)) (node (node (lf 86321394720907) (lf 6198808649475800924176) (lf 86321394720907) (lf 86321394720907)) (node (lf 1417261) (lf 8265105220901695832128) (lf 1417261) (lf 1417261)) (node (lf 59928820162635) (lf 134153707094086) (lf 59928820162635) (lf 59928820162635)) (lf 3547567)) (node (node (lf 12013707411) (lf 7527046284777389129752) (lf 12013707411) (lf 12013707411)) (node (lf 93091568025198314593337364) (lf 828747553519894548) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5704851481) (lf 9076897090125446414440) (lf 5704851481) (lf 5704851481)) (lf 3162439)) (node (node (lf 1677910025) (lf 95668115193886) (lf 1677910025) (lf 1677910025)) (node (lf 833265998702641304) (lf 1044943975603830854) (lf 833265998702641304) (lf 833265998702641304)) (lf 7047258149) (lf 1008913528579162128)))) (node (node (node (node (lf 1204357) (lf 756694358065217564) (lf 1204357) (lf 1204357)) (node (lf 1286299) (lf 6641602578033813061672) (lf 1286299) (lf 1286299)) (node (lf 532541) (lf 82472499068936) (lf 532541) (lf 532541)) (lf 7047274535)) (node (node (lf 79791760605869320014209030) (lf 1008913530995081268) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 8486322021408760414342) (lf 900815588623450158) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14430052551) (lf 91269531746326) (lf 14430052551) (lf 14430052551)) (lf 134706416615604)) (node (node (lf 1171471) (lf 92368640737296) (lf 1171471) (lf 1171471)) (node (lf 3154468903) (lf 10402988040) (lf 3154468903) (lf 3154468903)) (node (lf 13557612686) (lf 8560036937906308562980) (lf 13557612686) (lf 13557612686)) (lf 3391773)) (node (node (lf 99516071190661) (lf 6346391615862070296604) (lf 99516071190661) (lf 99516071190661)) (node (lf 65424633159703) (lf 13153894427) (lf 65424633159703) (lf 65424633159703)) (lf 6241755165) (lf 3309929))) (node (node (node (lf 2483101701) (lf 819741998096760862) (lf 2483101701) (lf 2483101701)) (node (lf 34636696838159) (lf 864783493069537320) (lf 34636696838159) (lf 34636696838159)) (node (lf 4362592287) (lf 8707745983091911983112) (lf 4362592287) (lf 4362592287)) (lf 15503777959)) (node (node (lf 110512261177481) (lf 13422362691) (lf 110512261177481) (lf 110512261177481)) (node (lf 57728185999397) (lf 900818887158333492) (lf 57728185999397) (lf 57728185999397)) (node (lf 4899528713) (lf 11006509092) (lf 4899528713) (lf 4899528713)) (lf 7986815033)) (node (node (lf 11745222795) (lf 7084369458605781860368) (lf 11745222795) (lf 11745222795)) (node (lf 4362461229) (lf 738675560435449868) (lf 4362461229) (lf 4362461229)) (node (lf 7852433477) (lf 9003056033251550101540) (lf 7852433477) (lf 7852433477)) (lf 3309863)) (node (node (lf 84023517546404981246148614) (lf 95667980976156) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9076653869361651925142) (lf 1062939682415673380) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 843877) (lf 3539321))) (node (node (node (lf 13221666949) (lf 1008913530189774888) (lf 13221666949) (lf 13221666949)) (node (lf 1400995) (lf 783720898799976492) (lf 1400995) (lf 1400995)) (node (lf 141300197744825) (lf 17181016076) (lf 141300197744825) (lf 141300197744825)) (lf 1941613)) (node (node (lf 7453250302387237781643) (lf 1597524) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1044936279962468516) (lf 1008906378532257846) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 127556839325892) (lf 129754720993336) (lf 127556839325892) (lf 127556839325892)) (lf 16510730430)) (node (node (lf 5435957257) (lf 1008885487811330064) (lf 5435957257) (lf 5435957257)) (node (lf 12282405043) (lf 882790748645785614) (lf 12282405043) (lf 12282405043)) (node (lf 1108003719927611542) (lf 9003074058645175894072) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3522875)) (node (node (lf 118209782210711) (lf 6715371534432717832222) (lf 118209782210711) (lf 118209782210711)) (node (lf 106115288719541) (lf 1044936279022436408) (lf 106115288719541) (lf 106115288719541)) (lf 1892547) (lf 774708755769425936))) (node (node (node (lf 11208302727) (lf 11543273516) (lf 11208302727) (lf 11208302727)) (node (lf 8412526040113757855906) (lf 918828887621337132) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 46734412161093) (lf 8781388847497343172622) (lf 46734412161093) (lf 46734412161093)) (lf 16040911023)) (node (node (lf 86321394720901) (lf 7379400270195359711248) (lf 86321394720901) (lf 86321394720901)) (node (lf 7315234853) (lf 963880277192114248) (lf 7315234853) (lf 7315234853)) (node (lf 59928551661581) (lf 15972810832) (lf 59928551661581) (lf 59928551661581)) (lf 3260681)) (node (node (lf 14161436819) (lf 95667712540696) (lf 14161436819) (lf 14161436819)) (node (lf 103916265447589) (lf 1044920335634071572) (lf 103916265447589) (lf 103916265447589)) (lf 598041) (lf 3342663)) (node (node (lf 3825410069) (lf 98966650126366) (lf 3825410069) (lf 3825410069)) (node (lf 11584834534455200006170) (lf 1107994370387132486) (lf 11584834534455200006170) (lf 11584834534455200006170)) (lf 7852564517) (lf 711652308504789016)))) (node (node (node (node (lf 1204359) (lf 878297595318222876) (lf 1204359) (lf 1204359)) (node (lf 1286173) (lf 94569274638376) (lf 1286173) (lf 1286173)) (node (lf 4094009373) (lf 108860778528776) (lf 4094009373) (lf 4094009373)) (lf 7986798663)) (node (node (lf 110510650499207) (lf 100061195821110) (lf 110510650499207) (lf 110510650499207)) (node (lf 22542605918217) (lf 963865983540953134) (lf 22542605918217) (lf 22542605918217)) (node (lf 15503909063) (lf 134150485868566) (lf 15503909063) (lf 15503909063)) (lf 16443539636)) (node (node (lf 9961448981879765196806) (lf 7379472327789397770256) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 61026049777679) (lf 882790748243132424) (lf 61026049777679) (lf 61026049777679)) (node (lf 53331750395977) (lf 1153012775078117412) (lf 53331750395977) (lf 53331750395977)) (lf 3359007)) (node (node (lf 810733705035423890) (lf 6346436651858344083484) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 93696104703966975552176150) (lf 15570526312) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 14832738461) (lf 3244397))) (node (node (node (lf 4630618117) (lf 107212987596830) (lf 4630618117) (lf 4630618117)) (node (lf 10551960982613777399830) (lf 900812290088566824) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12953575607) (lf 1044909887320621064) (lf 12953575607) (lf 12953575607)) (lf 128108608430249)) (node (node (lf 7379454313395251101828) (lf 112155823800387) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 7046766601) (lf 112162266251316) (lf 7046766601) (lf 7046766601)) (node (lf 44535120437257) (lf 134151425392676) (lf 44535120437257) (lf 44535120437257)) (lf 958521)) (node (node (lf 11745353871) (lf 7527136352371890192400) (lf 11745353871) (lf 11745353871)) (node (lf 4362461201) (lf 891797947766325260) (lf 4362461201) (lf 4362461201)) (node (lf 64327135043605) (lf 882796791798988838) (lf 64327135043605) (lf 64327135043605)) (lf 3244337)) (node (node (lf 118207768879251) (lf 8264961085922410414108) (lf 118207768879251) (lf 118207768879251)) (node (lf 1515577) (lf 828753601303609382) (lf 1515577) (lf 1515577)) (lf 827427) (lf 3391869))) (node (node (node (lf 1006706695) (lf 810742501865848876) (lf 1006706695) (lf 1006706695)) (node (lf 88253503491431971867082756) (lf 810742496564248620) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 140750441922748) (lf 8707691942095406694412) (lf 140750441922748) (lf 140750441922748)) (lf 130307497500845)) (node (node (lf 24740957921293) (lf 15033172035) (lf 24740957921293) (lf 24740957921293)) (node (lf 1400875) (lf 7527172407557188288576) (lf 1400875) (lf 1400875)) (node (lf 127556839325832) (lf 13153992772) (lf 127556839325832) (lf 127556839325832)) (lf 3187075)) (node (node (lf 79724123619464) (lf 85772107743256) (lf 79724123619464) (lf 79724123619464)) (node (lf 8929043885775664726162) (lf 1062934733740933134) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 794711) (lf 1044942872669454404) (lf 794711) (lf 794711)) (lf 3440961)) (node (node (lf 7896026205551489900690) (lf 7084324430306089467934) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 106115288719513) (lf 107762542051396) (lf 106115288719513) (lf 106115288719513)) (lf 1925283) (lf 878297594512916496))) (node (node (node (lf 13355835527) (lf 918829992434565166) (lf 13355835527) (lf 13355835527)) (node (lf 1368103) (lf 11543412780) (lf 1368103) (lf 1368103)) (node (lf 97926681115943859833552900) (lf 882783597659455502) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 16577896691)) (node (node (lf 112710479126669) (lf 7084261372214724771856) (lf 112710479126669) (lf 112710479126669)) (node (lf 130303739125925) (lf 123158724870216) (lf 130303739125925) (lf 130303739125925)) (node (lf 130306960629957) (lf 134155988795496) (lf 130306960629957) (lf 130306960629957)) (lf 3244301)) (node (node (lf 46731190509587) (lf 100065759117336) (lf 46731190509587) (lf 46731190509587)) (node (lf 134702322458773) (lf 10403102742) (lf 134702322458773) (lf 134702322458773)) (lf 1810587) (lf 3244369)) (node (node (lf 101715094462613) (lf 7379562407478526738462) (lf 101715094462613) (lf 101715094462613)) (node (lf 1548443) (lf 130852286480464) (lf 1548443) (lf 1548443)) (lf 15638241477) (lf 783709902542848024))))))
set_option maxRecDepth 524288 in
private def p25586 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x25e04b800101313a7e26786429d3b0ea414b4e9b88ca00e423e4dfb83fe37ea74cc6231c3d3a5e38b87209c5338a43b34e958452068a749c0391cf13a4612686230509380e3158e029c6f09340f683931c6e025a747c31905053a3637d8e8b8eb21ddc71f4115809e0452744c45108c53a1e6ee87709d0b1e1c39b4e838dbe1d92740c6c50f2139fe18d82829cfb198c73dc5db0d2939e623285f50a6e11f235bc46f09a21ada73bc53908f9362e2368d8a87170e5c1c5461f8c3e152c24a46f98f0e1be21ddc63300f2128a1dcc3b908020eea73ac04702b2396a739c5fd0c91384e1258e12871709341c54e71888a36e2737c7350e0b1ec43824e6d802e004c0ed4e6b849a0aa41418e3501290e2e30b806d05090e1e1c583fb070d379624b854e9bb702146ed4d95889e37920f1c4170842296a0efc1e3003e077a647cd0d19860dac647469f84a6014413a469989c6145a335c69f0b9a1a62333c02501ea36522e5c66b0b96199a734c0cf021504d609a802e9ccf19b428a42998892113414c4e65888e0eca731c5e3005d39860b681dc8f331d643cc42fb8dbe1e42131c24b007a0bec1314e5f8432110c6c0824702da068272ec0cf0281396e067810e9cb319fc34d4da5843236942c34e5788da1814280848c9cab0954729c635053139462cd85ae9c9f11046f34e4d8b5e392e2be85149c9311b42cd848c8eaf0fdc3b187568e9f1ed43a74e4788da18242464249889a0922118c21704613916067810c9c87087410b810c9c83095c172802e9c3f019470f476f9b020fa40cd4395872a0a1236fc6df0ede124a71fc6230927119c249448588da12126acc6bb0d82356271ec46d009a123271dc3ff08160c2271cc2550c62179271bc2851c6b1e3c3784e3389aa190a718c2c70c6201dc14a4e2f80e63842609c15502ae304a716c68f0d1a24ca715c0930e4f1c9c714c7bb0de51cfe3d8873e9c4f18f41418e258f1e1e42711c7b90e753886362877a9c3f119c2498e1d8126386e3b787b90de11ade026848a89f7096c18443018c06198418085010cc61b3427d869f08160ffc1848da906f638645d58b950d6e2e7a70cc6250c89259e1258dd504cd1b4620a845488f7119423d46c58f721dba341c68319960a7465c468385660a9c65746818afe161428345d58496098a27fc07300f2145a27ec41d0d890dd631286428603180c36686d1060215fc2d786db0d3e360434a85d50c8a0c1e5d586b5173d0c0636886030cc6198427f84fd0a060c0418385af0b0e103436d868108b60dd434b44ff8da21b3430186610cc613fc2ea85e30d061c8c2cd86db0d3e109c6ce840d05fe116c6c08db906fa0f5c322829312cd385e23285ed097a11ea70ac6ff0e51259e4b38ce70d6a33824b3c9670d6a333c64682a70a72292a4b3cccb1972321c14e853912ce15d452444ff8c061a5227dc60309f613fc34a86810b0d384e1b285ef00820992708c2e301aa0502707ce0f02aa051c6344e0f988e053c627411582da0672088c111002a04526c6c4491b19383635686d29c17108432c86c888c7086412341a5842214ec111419f833e005c0d2446184a6012c305837b059a09ea062c46307f21182061c0c50026030a704c057090d1b8e37986e180221b8c3704e07889e1b5a702c5ff0909380e12a83a705920a5a386c5ef04c51ba6374870c9c03035419081409bff17f43224dfd8c6619fc1d586ae9bf705b40f04df988da094c02c802e9bef181427f848c9beb1e443d2c7b90f492d865b085869be7183402c84888ed71e1c3b54df18f761c9a4c1c67f0d5d1e361b083ec8e5f14e44c146eb8dd61cba06bc21d01ad1c8e27185068ddf1c8c2d686ef0f1937be01281e49bdb0a6431886350dad37ae12a829882e705cc0ed4de982da076a38dc59d0e35379e171832e8493086409f82489baf085c6eb4de58cf61b526f1c2550c6e0a626f0c42908bd1bfe3d886fe8e171ea4385479f8f621e7a6efc67f0d2937763dd87669bb718dc14b400b801600042f8865b08f61e7c3d887689bb31c5c3c44dd78b3e10a41184dd58ed61e1c3964dd3884e36ca6bdc59f1af51c663a487b50e3137463b387bb0f25373e347841d0d8d373632886629b971d243da87c29b930b8c1954dc78c4e190a136c2e30cbe09b4185464d8d761afc66a464b8c9617243264dc599b21b0467f4dc38612103412d835106d9370637687c69b7f1efc6d74dbd884e116a6d7c41b1b5d36ee1f4845a9b730f946bf4333880e0cca6dbc105046136d612b8259081936ce171830e9b63253c1a28a749b5f166434786c69b5b10cc6c94dab9b3211523e0c75d0e2f1f0438b4da984d210ac1844da7827209226d2c175048d1d1e3e087469b4711c423985869b430dcc6ce4d9f86ae3676171842b0819366e1088599044536663df875c9b2f10b40ca822e9b2b08c4116842d0341364e1a9839c9b230f841054d8f8b321b1a6c6c2190386091a6c5c60909151e3e3dc87308ec31bbc3b045c78dbe1e3c2e34d8982da00ba6c3c21904911efe3e087be9b0b1d6c38fc7cb0e3d360e06c830e9b030f8c6bfc42508b535f6215830a9af7085c084871b885e08c2376c6ed0e3535e62ed85d30432091c0e281c30d5d08be10b822e9aef08442c68415044535d610985a5086e08fa6b9c0b9041935c632a840b0b0d) (q (ReplayFast.packedGroup 6 0x3c4622482429da72ecc2c34e3789e611ea6d6ced308f50da671b8f2300ea3c446db8369008e36b465b4f2380ea3c446db8369009a34a465b4f178dba1d92788cf111c6f01d41b480171c6d3c467888cb706d201340238ded1b5b029c4a4894d98ca05246254949929636b44a6855912913c461b4801700ea38dc76f82011a4f3c5c6934e219ba23c826f6c4c7097634aa690cf210bda010c3c98ddd08f90da61b480751e4601d46f68db706d232dc14d82cb05a634446388d2300d23ae42538d210bfe1a642444d179a2e31d46378e211c7d345e294877b0f1e1b147888d311c7e345a788cf251a2a3c447794f2580d20c6430b82829e4317b431e44a3894617242454ded86d201d47908ded1e45388671085289bdb32dc6f6829b19620b1c78d4f23818208046584f219dbe3c7e65c86b519813c762638cb89a4f349c35a8d249d9f13cc70b436980ea32dc76780c103fa3c5c6db851b1dd618943238c81077e17fc2fe8cb3070e32fc29c8369156d3b3e03a829b1d9e3c5c1658db71e37319465a8caf1e3301ac75c4eab9d5638fa78bc6c119713c062c085169d9f0efc03a8cb71d9e36dc775c4af19693b3e16b8dc51bd93aee077802e9d7338fc31183191d5539be08e8e6f05053aae3bb873905053a3e15e82a31a2d3a1631882949a5312ec2578d289cef0e340ef4e6b88a2361a008c70b002138de0ee81e10892361a713c5fb0c8537b626384af1a61371631b84a29b6f18a42514dad9e1216ba6d3c1eb1d7506962c681a48f9701c478047bb80c639aa3dcc2a91c6d1ed630b8e268f6317a475c429984320a623d7c0711d090c0632883008f1709546f6464d8c9a37123c3c05f1dd51e160318e8e8f0701c4755461f88ce187a3c0c0711d9d1c36125870c84470844111423b842608ea120c21304811dfe2cf8db684c3092c13042678496099a12fc24b04bd09961258264844b084411242278422089a23cc46508f111fe232847e8ef30f046d6423f842608fa11ec21304790a1e126828685030934140449588ce1252141c24d05051d8e2268da68eb3130473b471d8ec61c72384c78b0e1105ae3c5816a8df71d6437d46e78f0e1b9a3bac7870ee91c1e3c387068eab1ebc3bc47498f6a1d223a1c7cb0e851d2e3e5874a8ea71ec43bf46fd8f761bf21aac7b906a91b763dc86dc8af31e142bc47438f0215e2384c7830af10fde3aa83f68dcb1d4c1fb43558e860d520b5c70902d5004637280108dbb1b7400846e78dce004273ec6031cf90ebe03583ae9e2b16742d74e9180e23a421ddc46f077538c612a8e3084c717cc1314e3f80e238fa709c2b71c2538262368e089e2711046de4df788da37da702c46d1c09380603e8e008e37085c38d4179843605e2176c25705d90a5612a829485270954149422b842e08aa116c217045908ce10b823284fb094c13e427b84a609ea13bc25304ed09e6129827885230954148448788da121a246c46d0919128e23784a286bf09641af453188e614c213ac25304e9091610c8244848708641214d8f8846363a244c46d09113b7e3198ede9c0702047014e0d889638326f1c0851bc537ce2368df29e2301ac0388c6e9e1f06ec0174f0d824200ba2dcc5b90ce10c4e1638dda861b0c341fe83129e17182435b4f078af20fdc78387829cef010c73b4e27854e389a784c57d0a2d3a9e3028ea69b3f111c6cf4f078f161d52782c36103413c0e03b82c71d391ce63ac87389d730af431e42ab85563ae21d1c3a308193c061268615054e0c6c71382830b721ea277fc4e30a15389e126831b1c4d3896712863c8533095414c82429dfb3a0431e4efb8b02155a77cc255075218d414946678b3e199a74ec2551d3939de23285ed1ced11f6232847c850b09341424eb9849a185c75c4ef7828a024a729c08104aa0ec47294ef58c06377a779c61509253bc62dc863c9bb709546ed4eef806a07d404a4eed826e00ba73fc24d1cfd376e1d38dda9dd7185c74740d381a6161a774c5ed0c2218f2750c67f0c123a8274ec6351d393b9e32886608f331bec3cc863c9dcb1e6437d4ee38cf6381a3d6c2030f593b8671a808e9dbf11bc041854d09450036006811c8f3b1eec3ce4edd89c6161a380c7b90e011e9e3d887a69db70be42f884f71d653b66398834a8f5b012406047a98ce21ce43ac87ac8ea3031c08e47118f961d441fb46f78e221ea437b4e9f8c523a7a76bc42b07113a3e12682a51d1d3a162a38e849dab17ec32886649da716dc2494ed18df61d643bb849188ce1242742c4670552188c7428ecf87263a42766c6af071a3a2e0388e8b1d213b2e12a8dda9d9307f40604e8b9d161ce2763c42706113b162fe8e189d87189c4c14ec18a722522245c46d09153a1674284949d7f124c75ec11d0e0a1dca711c5fd0ecf189c32243958ece1eec03883948e63388c3984ea38c560b2c26a8ea29d77010c29c816908fa06dc3b2870f8f721c3a75cc39305093ade2c0854e9d4f11b40298ea69d1b3a3404a4eb589c6146204cc24d01313ace327865a9d630df40cf4eaf8bfe1912123c2471cb93ab62eb85d9005d3aae23383970c3e3a44742ce850ee93aa623785fb00a6133c753c50109113a7e2ff8e9e875f186c24943ad875a0ebc2064ea58b6e387a14bc255052d3a8e2ff86489d430df434d43958ee238fa04cc6210729) (ReplayFast.packedGroup 6 0x329e1628ca68b0f17fc73b45118a22161a73fc61d1cfd3c7629387530de93c6e17a80ea9e2f0b3c3008f1186f209ea77ec3671df93c362fe86429e1313ac782c5f908f53bf62fb82649c6f17e471b4ecf8c3600cc0a98e1e89cb139432a470b8e16062a766c629099e39ca761c62b0c913a160408ca69cef133c2444e218c6e0a526fec61b00ca00cc0a984931c3602426fac4b10c7937b63a98526947b13cc51e4dd188f6374431e4d35807a0bd42ea4d33808634c61b28264850b01b41c982849a5f182c13d4d2d86ae111c1db4d2b885636ca694c60109a6348e31486489a3b06fc0bc4d1980ea08040604d1785a2012c03b8ca69a2b180413c4d139be21e4c31e4d118bfe1ada65ec0450bf232d41b2876d0dd6099265ac53908f932c61b48724995f0acc2608ca98bf217546ea847c994f18ac3008ca5852e0a5413d8d9f04f1252e306827a9203252c47381ab1201328e306827899030134243472b80f2134c05f470b8e161caa63ec04d09aa02fa517c3bf07720e4c5174c7b832a10b42cf822e98f301142f7863d0f2637746f8847b0baa13ac1778e7498ef01147828264930b185c4c24c758c2e0ab4141450f8db6115c36b45098a1215f42874c738c4601c418d8eaa91d3010c4744c718c6e04c414a4c6f864e18c46f54c6582da3c347304c63864e3a12566ce211299276e1ef845a930713ac330463f807e13cc1d7c5270efa1dec6ee86c51b590c7e03583af063a3af20d6c6350529047e08f81ad058e3c0c660831f0c561acc6ff8cbe835b06b42478cb10d7218fa4b0c5850a2d1ce6247851a872f174c33040d181a20bb20d6c397035a32d218fc31f197119ce4a684f30ce506b60d684d319710e5e08f8639063f3cb435a8f0319810a1e1dd8f20846b15d42af8992823f31946578cb7029e258418f81ad094a08d426a8cb300d638fc3bb87390c460c64143838d0ee61c1408f811d00061dc46ee8e79192a0e5c6314235835a12944b08f19054e32e208fc235023d258665781ad159a06b425289610d0632e430b8f250f1e1e447908cb292ab110c6c34235846a39dc143431f995e32dc0a781ad016a129418f84d3196a38fc3b9875312a9179e31287ca863f260c65b814f035a02d42f3831f12c234ac15389da92ab32dc294855f0ad2255231fc63f1985318e6608ec3197d2b362698cb4945b13c470b4a079c2e19ce6f68526863f32bc65c86170d6a3cb46608cc304061b346408cbd0eb20c7c3b287a50ce5276e48a855b1225260e2478cb919861ad431fc63f0a3525860d684d11a621ad44b08d3291d314e423c47cb8bf6191231fc6cd198118ce302848c855701b415545e7835a129414d85e709a618fc16987cb1a221ae468e86331a3d1f2e3e58c7118ea1afc35c8c7918f619fc76647cb9e32348c35c896113b5179e65c81ad053612943e585e718de01b44748c750f0631ec3198c7c91d312942688c730d6a17b463d8c7d0f6a1b3463b45e7996e06b416b87cb017202dc25280670bce260c68a814f0c2a124c3b987530a52151c2ba88e8930706b414d84a50d6a276c79287370eea38fc4b0cd350c671b3428d45e78536129426885e71a261ad468e8d1f0d9a3464308831d0ce637d479045e78c2e0a6c35a86bb1e4a1e3c3c88f210c7a34bc69685e70c66260c33f83d90d2d1f2e16b81ad094a25845038c6f18ea1ad463d8c7d0d9a1f2c63b4a07996e06b416b8961017202dc14d84a5029e345c2ba855f11d1276e0348eb91a65258614d84a509a2276c4b08c630d6a1aec63d8dfd18f1276e65186b50d7634746fe8d1a92c3185c35a86bb12c226162f6863d0f221e3c7924961994e34bc6fe8d2c89473bf424943bb8f220da63628e3e835b31940d6807709460da416583ba86d306b403b84a306d20eee06180c1008e05821b4ccb706d2128c69481ad077601dc6e282c7196a25840f88cb092c3151c4c2494d807e3b3a1ddc0771b8a0eec060804d008e25321ddc2c7194906b66328caf0776128c1b48d29192a38fc3bb87390c4601ac4b08245035a0e344ed49f98bea11f24b0c98512c206c44edc319050d0eee1dd8f29196906b60d68a0703522b320d6c1ad035627e21ddcc6506d234a41dd8ca9094628b434189da945b0eec694829b1e352586122896093b728b4788896592ca29040d589da945b259452081ad14593bc618c82829dd70a0c39a878f0f4e1e4477886709cdf0c647374db78c4e1922694ccb71dd601e46db8f1c995710a41174ca5994a1b0465544a39a52128c1b48f089953328c0348ca919560a9c75c4f099e562bf2745c3931d1534a603c8db707770eec78f44a3996e128c6944e8f859601dc05f4e87927a06c44ad494984aa00ba251c4a31292011c34c84869d070d6c0bc44a39292011c2514d259d1e34941538d109a4f16dc23d494992923192624ce870929252665b89491e1234a4797494d989232ac6548ca70c2a01ac01f8e831d9d25267848d27196e25346948161129137b63a987689a4f3c241b48079077637146f682031a4d37b664a8067197232046598c4b195e1d640b4803b08ca03241268f169a5334a403c8db71bd93cbe65b894d1e520da40b0894b1e5732d42a38c949e133cac0268f090916121c3028efe9e5b32e43608cb09e570134251c07909453ca603c8db69e4f0134791c5ff0915))) (q (ReplayFast.packedGroup 6 0x17442c2857f0a16145c435902b2065345680f85850afe34542859038a07711bc28b50358436087481a4d158536345236fcbfd07fe102c187901f0b0a15fc28586df053640e468acb39053a0a9c59b8d15168540e610d821d05f221ac81984f51bf22f1414e8cb68dbf144c10d821d20720be4435903309ea11b46fc8bc517da00bc65b862300e2174413184890e4a129436f50398436087481c8b3705ee21ac819846d10ea00ba81cc21b043a094c6fc802f2066231a81bce35012540d613c82530b9e00ba436c43708a921ae10d821d10d621b40175033a06613d42788b3ca0672d0427b8bdea063409426a902fa05e0a741588b1aa05f2eb41528b18a04b409415982a7175940965da829d178d2ff61ff840b061e407c10d821d168a2f245fe802f04a617445db82f5053a21248128be320562fc43118b4504a62edc17a8849042e206c01e85d1205a21ac24480e1094a1f5c70f80b7164d40b62c2857f0a1540ae2c2857f204e142c244502789a2133c16c502587fe102c1878253176e2d1417a85850afe11d4286902110d52ff61ff840b061e407c5a285850afe11b42868be317fa40945db4bfd979211bc5f8862308da2f8c01f85cf04f20a6c5fe8c0505a22c9c0a884ad1c3d2ff614d8bc908de2fc4038862308da2f8c25585ed17fa1dd42494bfd8c461e5c6fa8bfca03f161410d857f043a0954017846d08de173c286901f168a2f8c5f8803f204e2edc13c829b05860b145938c0502a21314814c6151c3d409e2368be3204b0bd4436902189e62ff2434c46d17c617e417a803f08de2fc442582cb164e12b481047db8fb611bc5f8846d17c612ac159870d10d2212c39680b70df22c9c0328092a03f15fc2c2846d0a1a407c80e50239a261c3280fc57f0b0a11b428682f710da407c59e84f11681407e236901ea04301947ba501d8b9e11bc236901d05f221b480fc4f709ea2f7a80ec21b042e2cf459f8b370be209e414d82c105860b1459d8b11168600e426280650c2a18f43cb86f9012a079c0f9819d1661217610d821d10ba216c017501b85ee2cda7a8c637010a3d4213bc37b04ed40660728224a02f15a44ac475f8b1636ac364474f8e9e1d7a80ac25704aa0ca20eac1cf03aa00ba802c37f2009141623684710a09404e22481d708c540460e28462a01f1634805500d8b1a402c6ec85ac9df73bec28e500b883e037c1125009813a058a803c195070d0dc66e58370a00b182c13e43318cf60cb6198840306593fb62168feca0070a241dc4fef8d5a3fba36ac44f0da940062ce8d969fff03fc1164fe18d1e3f843de87c30e221d241fa4ff3888a1b647f942938c6a0a4a7fec58b1b9d3fee7b681629ff314b40bc4ff7888236ea7fac57b0aa53fce21283e508b93fc603e82909fdf072c1db44e78e920db206bc4e701ad3fb60ca822a870b05ec1c24feb888236e27f4c3a7010237a27b7c6851edd3f9e6e5836c844f3f846e082269fcb0d4c1e3836c9fc703fc6eb4fe18cb216543654e0b8b2a382a7efc4e30a090fd61fa82f106d90a2e145802e9fbb02cc1f3820c824b139c09249db851e399221fc43f13b53f6e3e48f9c9fb30f7422d4fd7885e03f4115818d0326026c0598e411f6d3f56041820a9f9f03e47e74fd385c604c433d844f065d3f4613483809f9f03c40174125824a035a7e6c60509153f2e38487c69f930d4c7e3c6931f613f1608081649f87167438d822f009e03cc0c6802e9f830d4c7d84fbf84fe0e6a7d8c41d1f613ef61498de30cea146a7ddc63105253ee6217859d1f253ede07e822b061e0c240c98fb29f6b0c247d9c60704f53ec61b787490f861b1a7d7c4230b32195c3644fad84d20e0a1c2c68b07093eae03e802e956f1a343478ab69f5316446e74fa786fa19aa7ccc44d1f3113ee06c84fa9f4b06041114fa38712101c1854fa1888a1b6422f4f9f8b221a343634f9d8d1a363a7cdc3530e213e660968d869f2f0fa40624f958db21c4e2228de083f71c4c0fd4f9381fa08c2389c7170e253e461848f8f85ce19827c6c6030d2e176c3304f8b887e0f5c6bf4f8980aa09d27c3c28906513e162ce82309c37018c25b8623012a386c24a4f838bf234d2730c1fd1cc13e061578d349eff3ca426981cb01813ca62698f289efb017c0a5808e9ef707cc6998727012d3de60228efd1baa39e26c4c07b1b113dde31182829eeb34d40a88e2a9ee716dc1414f718df2025a7b7c16f06bd3db603e8c6e9ed700dc0a88e2b1e913da60a880969ecf185c7b2c5ef0c793d8e30086449ec305944884f5f80a205924fcc53f13f1318e03e8c629d2b013c74a81a31b6a3aea7aec1af0dc13d6e01a84c319693d661b2825e9eaf0ac42fb836b011e3d5639382649e2f015478b4c778bf231da7a9c16302213a560278e949ea3183402c8ca49e9f02041d382969e9b0154305837f04f53d2e02984869e9317bc69a4f478c1a01642464f45887e36e2295c52b0af13d0e39f834a9e83185425c80370f3317bc3cc46538ca60bb279fc5ef0c22344c69a4ef78066017c77b4f3d8582376a79dc0330c22054c3ccc79901253ce6306805909151c2e38582649e6f13ac23d4f3583f2025a251c61109453cce2fc8cb49cb717e423d85d509d60bbc72d4f3180b2329a797c0571b153cb617a834a9c0b13ac7024f2b8bee34d278fc4cf0915) (q (ReplayFast.packedGroup 6 0x160c1318877167a0acc1578be117a23c0c7018be9170a154c2a489af14f2038449142638816101404486df00962ff42bf8585009a1434024800b06560c5401883ff061e098c59b84f71242055465b426385360abc81985f10c9e085c4d5865b0f361e843d187a50ed61bac338847f04ce183c30c8187052e2dbc1d48b7c8017102c04483150dbe00c41ff830f0016098c40f887705ee17cc2ea87290f3e2184594804d17c9218643b85f305ee193c32d8881009a40ca40fc3ff08160c3c18a82630b0a15fc23a850d103e2184440cb1102aa2c8a430c04b1721207e2f88031042e0bdc2ea87290e5a1e7c3b58861168e2ca427b80491356286c40f847e90c317c423a864f164d098e018886104c62c44026804b167a2ff459b85f1069617543cecdf10e79098e17c834b0e7a1e746f88edb04c621de43b8059009a2c6243bcb1f00962ec2430c5850afe2d1c59482f9009a14345f284f7143602a4490400b88161014044832b062a1b7c018800b17fa21842f985d50e521cfc3a0834a8017102c202808906561b7c1ff830f0b0a086c2bf821d1bf21434005874182ae05445a0400b80aa087410d8df9062a00c410c800b10ee222c44082f906961cf43a0879d0df23b6c0478b7103ce07a40f98b8517a225be1d38e6c9117087410d8df91116024a43bcb4717ca0be427b8a1b04de0a241608a5d14ca0f1c5ec400b843a086c6fc88770016025c445c6f30dea377439f834b05f22cf42f8903308f5002e0308065043a086c6fc821903ce222c00581db12de0e9c5b981f317a525be030800b1e7a07e44b7400b8c9e2ccc0058b8492df193c59d8bd100170be427b800a911701840328b7917e62e340f98f3d17b121de003887711032cf425f8b4090ef0be41a5873d0dfa40cc075486180622ff459b8bb902a20d2c39e87410f3a1bf437c8edb1762015c5b585e9011e001c07586e789ea32da2f4c21b0432079c0f981e9175e2e041d381da811317a40448b908cfb19f40fc8f688cfb05445fe80310b0a15fc2c184a503f2023c03280611da62e046e281cb0a1632dc27a896e8b8f015c5b54089910217a4044829b205e0ac415982950c562c92044c881162e171c2f48ba30c9e2ff42f982630e521e7c32d84f50e7e1cb40a8834b06362e4c819815104962ff436f803107fe102c1878585042e015c5ba85151bc626c406e8089094a133c79f8bfa811321dc10b89b10df229d46e2867d12e205f404486e68cfb079c0e5808f00c22e222e3c88107fe102c18786df0bd22e8c5fe857f0b0a160c6b88031166e2c442f982b10baa1c943c7888b0b8e2ce40318e7e8b8f193c59b85f300620ac42ea87290f3e196c6f887930e4a2d145a1862b059237ac8198b3b166e092c00c801b07fe102402b85ff16620e042f283650cfa21842e386190d4e2d2a5a2c611099a18f2445c3ff08160c3c50f4881966a15fc2c286df009a14341ff840b061e17a45d1864f17fa220444585f304c61ca43cf8b27a066196a52ac31d028e0d2a445c04d043a08645d884f714aa286c18e80a902822d42440c04d11021f6c5d8488185360134159829d14f613dc5f087311781207e0568b790f53060c4b745e98bd22e8a398c62b052917a62bf8585043a086c6fc850d0dbe012c1ff840b061e193c39885e9167a2c442f887a916720a5431b862b167e2d0c2568065057e128a3d4c2a50f5117a617c85e90fb713dc53d45e985f22c7c3ed8bc1052a18dc3158bdd17c2019425c85e9057e3cec5ef47db86360a9450a473180aa012c10e821b1bf200c414d826f0fb60be440f8b1f16e205444408bc106361874031834b0e620a0a440c29b043a086c6fc82c1058a2f445f081f30c2221a43d88ee51ed121a62658bde903f0be410b84f70be23b6c52a89ab14ba1e8418d876b08f611fc0c38b6d162a0b142628b768fb70a6c327804b043a086c6fc8031167a2c443d48b3905820b1459d8b43098a18443d88b410f26377451647a98636187403187a905051b7e1ff840b061e161410d84050afe087436f87db04a6096c6fc9035005e1434434881f05f240745a38b3906560c6c445481f88de15fc2c2850d0816085c2028b4518122f8c5f88b2706562f2418d888101ca207a593c61b007e0a6c16182c5164e30140a884ad00ca25260498ee51e4121a65d083ff08160c3c2bf8585043a086c3ed8df90a1a21ac129802f04b61b7c202901d0656252468a47db8dbe0ffc205830f0436101410e902d17fa21ac3ed832b04aa00bc236903308da2d148108be28fb72ff4435821b043a086442e8d15129230245db831b063a00f45e48b5f04aa050401781430bae1f6c14a8c05053621a24a4c85d10d6161410d821d09ea2ffc28a831b08de25245e24d1590ba086c10e8b45168e0c6c59c8255005e11b48194bfd97fa406c5a24bfd85ea0be45db4b6196c20c7418c8bca96c316142bf858316a60c6c5b046df87fe102c1878585043610142bf821d203e2ff436f83291a2a40ac1298df9206a00bc286846f20722ce45978b3d167e01a475c84ab095a2d0c1688b10a0730be481f885ca05710141ff840b061e407c36f832917fa161410d857f043a40e417c902b10ba00bc236850d207f21ac27b903d97820c645ab503996722cbc59b831905ee2172815cbfd05f20ffc205830f17fa1b7c80f8d151092) (ReplayFast.packedGroup 6 0x29ee2898b5c94ef01548024a6581923afa52ac4a514aa12b41ba8bee94ab12941ba8be080b7002c52a805b094a086c10e88690c0a37e45328b1116322c8c17a803d05663d24258872916421bfc2898b13011213ac2424a65899a016a52ac05b0436087452a8df910d32994262886894cb2c8c25e8b1e94ab016c10e8219099a2c445948b1916460bd41598f4902aa1ca439f8a5506962c4c18a8a5d82ca050250bce1d03fd26be1938bac93570e9c16e496797ba24845d8492386f619aa490c0651e81222e0498065173521de2c2851490c301c43da481f8192051c18f45298a26057a24ac06b1d7d067e1598f4880b7002c205821b07fe087402d819f16222c7c3028df906122c641598f3f1b9a2ca20cfc2bf0016086c10e86c10d761ad40cf8df9092a3bd45a48bdb17763dac79f806300be302c5e68b63075231ba24ac2bf16962ef47b58f3f00ca017c6068bf70a262d920cfcbe71dea2fa202dc00b0d761ad40cf82bf00b5067e5958ef51659016e00586c1092a016c6ee87931e42002c360849500b637743c98ee90ed21d4c35a86bb0c2a067a1becbf70d9a2fe20cfc00b06fa1f6c0cf851302ae057c80b8528892b1ad435d86f30df237743cb8ee9007217b423d84eb10c2207c4a68b4886fb303477a8c0a83ff019424a419f96822ffc77b851316b5016e15f803908ea1d6473c8b95033e05447b4809303ce016c0318217179a3ac45b6405b833e054404980651ed207bc0f3821b043a095444582c103fe2dcc02d887683ff085c10c8920833f085c5988b4906fa067c0f381ff012a0184599488b842e08640a88f690126079c0f78065111624867f4819f06fa2e3a445cb731bb62d9a440c21b042e01540ce487788de00ba430c0391d2611ec2758c01103f180c77a8ee718191f6e5fb8ef517e91f6610d821703391ea610d821d0bc2398a3d1c4a509151e6e03282b50f351e86154879b83f20252373c21b043a3ab236fc5850cfb1894338c6290a29186629c8a448a1b129433e896708f5142e0aa84f31241002e0058ba084c701840f4808e84970ffc10b8409135629dc50d8187049629741f3838084971ea44d540898192051c075400b87fe102c18786df00162c5c044804d173215fc2c2804d0a1a0be43ed40dd815224840aa8b9c811316142bf8b11009a012c024850d17fa40cc5988b3d0a7229da005cb350112054417c808700161b7c01883ff08160c3c2c2857f0a16037413184f520662fec5f68059057e32dc1258f490e4a1cb437c851302be2d6c02f86e71ef9098e2c2857f0a16054417c808707fe102c187826288ff132c2898bee81bb16142bf850b0112054417c80870dbe0ffc205830f01ba098e0b2892081bb01940a884f520662fec02c82bf1e8232da044c15105f2002c36f803107fe102c1878585042e15fc204808904b6092c2f982b11a6a1c9439686f908fe142c131846700ca3dd404784ad09662f7c600805707122dd41b589a714ba03740be86dc84c716142bf850b08fe0ac42f98d350e5a1be439486ff0e4a092c0a882f9010e00c41ff840b061e19c4131808f0dce057c28986188dcf00c410b892111e21f6427a903301ba015c36e817d16e9098e003805f04c519c615885f31a6a1cb437c87290dfe054417c8f751dee001c131c0eb09ea098a30cc3ff05f2102c1878bf504b60ffc20484c317ba015c1c48b7306d614ec52f447f856217cc69a87290dfe054417c803108fe03ac0038f75094a17f41ba447f856217cc01884f52066381425284cf1eea01945f6426396b6144c5f6408982a20be436f803107fe102c1878585043615fc10e808904c60a6c23f8df900aa180413782cf0a1a186433884f717a22f045b881f300c6023c378878f013239645f4467d842e19f44d54671842e26ac52e86710cfb061c53b467194ba10142048b6f0d2e0f1c33f83b514c918662bf85850a1a085c8198a5d135629dc349818716f511fe17c83ff08160c3c37385850afe142c53d434988f609de714809284c7022417c808707fe102c1878263205e287a131c3490015022600586df07fe102c1878263011209dc1a4c6011c3109de3128295062a0a5c15d83bf02a20be41ff84090cfa1bd4762873f07060d241e68a168113098c005815105f2021c36f83ff08160c3c1628089057605447b6867d0dea144c3a98cb7176613d4259852684c7098c16282c9175d098e005862502a20be47b18c63010e02261ff840b061e16142bf850b02be32dc27a892080171b7c00c801b07fe102c1878585080a15fc20485831ae20224195800b0536098c15882bf0576186423f8bb9180e09dc5ec46198812160c59b8b43167609de300862b1d3a09da23fc57f0b0a1b7c2c18d7108161014044832b00160a6c13182b1057e0aec23f850d065e0ffc187815120660be4098892084ef179413b868888ff006400d84090b06016402b8b37176a2ebc5b5862b0bfe3a742f485e50d1239cc76684a5176637f465b426380160a6c205840501120cac2bf85850b0635c436f801900361024131847f08ea21dc15982af164a2c7431585ff1d3a17943448ecd0a2911fe1318b1105f20ffc205830f080a022419785850afe143458f84f702622204490426388161014044832f02621b7c0258bfd0afe1614026850d07fe102c187840501120cac0058ba3042e)))) (q (q (ReplayFast.packedGroup 6 0x9547018e9d0eee2e042ab8bbd0df6152c048887314f217a401785c70d01032e03280330e8217ec767809317721bc476a86c506a902660be80330e82002c02d852901da161410d857f043a37e4283817f17ba032c14d82c5059e2f0c5e9806301261bcc3788ddd0f1e11ec04c85f50fb5032e10e821b04a6085c0658a1b1342214c017805504e22dcc51381871489032e10e821b1bf22f74019820f054a0aec5e18bd30c560a5414b8e031e2e0c541c68b8701962dca0bfc0330e82016c29480ed001601940bf87770df6024c26dc29b09b50d365f2834d16ad136e2c284798bce14520bfc065043a086c6fc80330e82016c29480ed001605fc15d80930de6377423c82c50a7911e62c2857f0a0e14a4488815f0b0a38fc24985b70a2a11ec1a6cc63178105fe032821d043637e4019817f069a136c23c853d9c7e124c6938bc088f317ec23c44db9e2e05fc032821d043637e43b686fb0126024415285351c063a7426d8b850c3e2fa229ac1f516d9136e03283ae88f318ac322434d80ca087410d8df900662f441a6877d0a4d0d366ee8dac82ff0b141678e3f177d05f6005805b0a5203b417a817d0de21b140bf834d036716142bf85831da62ebc03284790592380c74e8b810c3e2ef20bfc17d0de21b143c786f305ea0bbc019800b00b614a407685fb057606cc0bf8ecf069a2ee476a83558d020d5423cce3f17590d5623686250436087412a802f0902190a1a6c2ef0b0a086c2bf821d1bf2141c110ced50a2905fe6ee82f505de161410d82170afe08745d98df90a0e2f7476a846508f62fcc2df85f51cfe2fd45e18a77058a2dcc4d080db02fd06ce15d874100b614a40768585043615fc10e806500c62f0c5d98df9058a141c7b0417d85ea0bbc3a0805b0a5203b40be806500c601845e18bb3170e0b1481a8e0300aa2f4c5b982bb03e6025a0bec2f500661d0402d852901da024c04882a5057605f45e18bb317a6380c78b8b8703d22dca0bec2bb054a0bd43a0805b0a5203b4005821b043a119c293877b0d8a124c30d817d1bf22eb45dc873d175d05f617a82ef00b614a4076800b0b0a15fc2838ed517ca05f45dc8bd91e2e2de20bec033042e272c06d818302fa11e43b288bb0db903b62c2821b042e15fc10e821916862c945fd8bef00661d04259846700ca06cc07682f5176a094c6fc850709b62f844e388b3116a036c017805516ee05fc379809301220a9415d81e703d22f1c5c78bd682ff3774370817f08f103b65a18b2517f62fbc3a081b300ca12cc01985850436085c2bf821d01da2ed41298df90a0e136c5f089c714e222d4017805504e22ddc55a8181030e0244714847881db0194259803301d906ce03284b30066086c10e84f317c237e45da80ed856203367528f74819701840b481e901221bcc37886f51bba1bf4387873f08f611e407580ed036e06cc1a685bb0b7e14f429a8187019a032c11085a7086e0d54783452980b614a45cf47a5897e2f6c589473d8592179a2dcc4c309922f7a294c5850afe16e4283800b0bf614a431b840b07fe191416283090b951cee0fc8b6e8c8f04c448746199b6e154a2dcc00b0a52133c2fd86370c8514a610d821d12a22c445918b1b02aa297430c852916520c6c30e86471bf22c6401e82f506961cf439d8df10f4a16e42ea4647964612ec58f45298c321294294862908de191c53d86808c3329744a88b23162214a400585fb08de161410d857f043a294c3288b1d04a637e40178507163e015433284f3162a09ac30c4b1d801614a452986510bf6161420583ff0afe0c2474f8a9b8a0e1992529c95116362c44294840b04360ffc202821d06562ca418d8a9b1bf2133c1848b1905ea294a54dcb23162216142bf8507163e13cc54e4a5d92a22c6c5918b110a52002c2c2840b043610142bf821d05360a8c8178b1d1bf23c5c2838b1f162a13cc29c85e706562ca418d8a9a92a314a42c2821b0afe08743a08a5d054a0aec8178b39178a2efc6fc8f170a0e2f045b684f30a7205944a84a5d8e8214a400585fb08de1614205821b07fe15fc10e8a5d1672018c5e48a7b0a0e2e3404986f10f1e39fc5f18b4697fb024c71a8e7e979329745a084bf14f62cf252ecbc908de14a43148a7b094a161420584050afe087410c85070c8e0cac52e851897f33cb45d84bf180c63b8473f4647801617ec205821b07fe087432886650c8e0c241358253005d2f263a08529001617ec23785850816086c1ff857f043a29ec2838bc917c71944332830904a600bc13585e6979300cc5e4806301261bc437a878f0ea639fc5ff8be509e6149a5e4cbc9043a086c2378253005e01545e28bc116da13cc78e81f5012d2f260198bc9178a2f045d68f8317b7375471b4bc98066018c04986f30de237c43c78e7f17723e0c5f24a7b9d3e14a602d840b04360ffc10e8b43164a2fec5e38151054a2f246038a7b17c237e41848bb505b20bd4294890894f72f246038063054a054401984f3097e024c37986f11bba1e3c23d85b70f0a29ea5e4c063054a0544019821b043a0c6c73f87350e6e1cfc37c834b01260bd425f8bb51bf22f825dbc2bb17ad2e3e4b78b8a971b00cc01c8b3c96fb24bc4a28b7b866e24925afc61b1c3d2d1615882bb175d2cb62c2851c9657174c3214b279c2a03aa590c03700662cda589c2b11f05) (q (ReplayFast.packedGroup 6 0xc245da8b7705ea17e428684bb14e10fc681d802e875f114c1f8424b80b6036c12a85c70436085c12583af05360b1c16185290a962cdc5a18b47167a2cec02285ef097a3ba43c98df104ca384c1b08b310092068a2a5c05b01b609542e3824b075e0a6c161852907fe102c18485850afe141c28a8155058609542e385850436085c10e821908de00bc05480b10b7e14640a083150e82142c25e854a8a532d045ef8bff17f632dc2608f3e875f092c2c2857f00b6036c12a85c70a0e102c10d83ff042e087429483af16822fec43b846f1c4200bc18a804b061232dc159819f133e286c39480e11e850ebe02d80db04aa161410d821d075e012c33243af80b6036c12585290b0a15fc12a85c70a0e102c1ff840506121b7c02488771c420c5419783af02aa1d04098850a8e832f845d8870717f21e740cf43af96862cf425e83ae8e0f2f841598bb08dbf161410d821d0ccb00bc23785148a530bbc31f8529044118fe02590348a5309542e3820f0a5212f45a1854b85ea2ed2294c2550b8e083c10d821d01321994237802f006201241d7815505ea13cc5038bb4875f2cdc5a18b4716620acc30885391a41092e2c2805b01b6002c2fd82cb0c5614a428a422196820bd465b420f84422cf2003c4f3000d06ce5c882af1729036e02d800b08160ffc202821d0432083c18480db075e06cc19588770282092c14d90250bf61b7c294c4d30c91092e0a1824b0a962cd2125c63f10b906ce06d805b173a083c1ff840b0612092c29481b28ccb16142bf8583167e0bd476943af81b6092c1ff840b041e0c245ce805b0cca14a41d7466583660ebe5c9831b174506ce2c2857f0b06144c59f8ed317de0bd40cf872d0ed625345ee88750b8d036e1ff840b041e0c245ce800b075e036c5b081b30a7a187c0cf872d0ed619944a6903c8ccb18146e6461f96ba0c645e3453d975a0c645a841b38b0a3b543408e9f0a2d036e5ce83af02aa1014205832904960ffc1078309042e06cc42d881d05ea039406d8bb3175a2d4443f80690d02047438387371d3e2eb48128f25176906ce5ce83af02aa1014205832904960ffc107830900b6002c2c2821b0afe08742e385070a7a06cc017861f204a18fc17a8bb1097a2ed231fc9190152285230fc5850b75171e10d821d08da0134017453d973a0ebc0aa840508160ca412583ff041e0c2402d800b0b0a086c10b857f043a141c0d9802f0a7a40942ddced50a3114f605585bf015228821d7c40b04960ffc1078309173a016c0058585043615fc10e8b3f16722cbc59b846f053a146429e802f009a141c59e83af1daa26145a1453d973a1014205832916722cbc0a7831902c21f721d7c5850afe141c59e8ed5097a2d0a125c24b091e0ffc205820f06122e7402d800b0b0a15fc1d788770a5214f428385bb0962129c5f045bba04a055410b85bb015616fc0548a3d173116fe4a388f701ca247a055c0b1015623bc48880e5121116ee8128155043608742dd802e8a7b40940aa821b043a0134017853d0b7716ec5c882f5019a02dc3eb45bb90ce152e17a8b908a7b12947e6452980160ffc205820f0612016c2fd86df1daa38cc34043af891e161459c8b37053a0ebc3408529168613540be85148a530a74258848187763d9a1d7c21b043a0ebc59e8605009a00bc2ef8664875f129c3118c73168e3b541438b42849717741ff840b041e0c2400585cf0b0a15fc2368a9a84430bd45d8420f973a087410d8df90b0a15fc283825300b6012c01781b3166a087410d8253009600bc6fc8b9902aa13cc25387e7116a02dc4298b93054e0a8c5cf8b951e2e2da429c88c0836711bc5cd40ed8816101410e82190282144c19540cd84360874424884b005d0266247887680b70264591852917da019412587411682016c07685850a2a145c0d98355178a318c107829b019a32da0d9c52900b603b400584a502f90266005805b0a5203b42fd85850816086c1ff821d013213ac0d987410496145428b8ed5061237e452a820f044213cc5ee837597820d561528e9884432cfc59c86230441092e10d821d164237e45c6422180ca387c24982a505620aec3bb8b39166e2cec37d8f171c06024459881e9166506ce04c84eb00b614a4076800b0b0a102c10d83ff043a2c442798b1f1bf20c2411040998016016c29480ed0bf6161410d857f043a02640d98b191bf2141c7738876841f0b146314007894e00fc293863f0efa001c37e80ea836714a42c2851507fe102c12d83090016016c29480ed0bf637320bec5fb06e90266005805b0a5203b42fd8099094a12cc0be837517e505f62c28e6681331d04294821b043a026459f806502fa0ac459b8df9171a0ebc59e417d80ca086c10e817d166e37e45c68b3d02ff024c3798ddd1d4a11ea0bec065006e032e78e80928133016c29480ed0016161420583ff0afe00cc04c825b05621e9418480cb0a0e2f7476a8ecf17c9032e0be809905620ffc205825b06121d04294817f10d6015c12580cb16e505fe23683ff0816096c1848741043608740bf802f02ca1f5a0bfc3ff0816096c18482b100661d04294821700ae12044d48a7301962dcc0c18187012e1c9c12f40cb856200cc03280cc813305f4019874100b614a4076800b0b0a102c10d83ff0afe160c10e809906123b4c03280cb05360aec8178b450366) (ReplayFast.packedGroup 6 0x1f41be85c707162ce45e18bcb1d9e2f121c5c1b30016171403e837d08ee171c1c5807b00ba036c30b847f171a00cc01a8b3f166619f45a38b3110c21ee42f58b3b1d422d2223fc00b00ba036c0d980930de21e3c63a831b0366185c06d8e1f17e50e2e005805d01b62d0c5e38c0700662ff21bec00b0b8a01f423b80db08fe0df45f78b43178e00cc1aa437d88ee171423f800b00ba004c06d81b306fa1cdc37c8093012e00cc01a81e70fb22cc21bec1b308ee171423f8ba10ca2002c02e80db06fa185470f8493171a00cc3b9860516821d4c4c1852686fb06cc23b85c5001601ec03e8bc3170e0e2c1be447f88fe2fec25c8bec8cfb2d0c5998b39169612e43c1463f8bda11ea30cc6230f09171e2e384b909662fea2e3cbef09962fb22e2c96108ef036c00580870366021403f847705b2057c48b44db978e2f2c7748bc088ef002c00980db08ee12940438ba109b63f3443444db89922fea23bc07f0106021402e81b308ee2d0c5c58b5d178e187c3a0447780fe161426d851882372d6c5c48b41178a11dc01980c90632046a26dc0211742194430380230c5e179403f8083010a01740d984db16a62d3459786170066024c37886f90f1e1e5c1c5863d16ca17ac33f8b6289b702140d984770de21e3c7928b9288ef3bdc59a4279978a0c645ad41b397420a6c2e381b308ee136c0ee800b010a0a6c2e381b309b60774005847700fa06cc2c2851d0ca2171c14d84090b0611dc31886191e9e0afc1588bef16ba2e2c5da846700ca052c30381dd00162d0c01180130066032471c827b04f20de41bd82ef16ee1a240f481691df20c5408e87030e0a1bf437087730dea02242e286dd012213ac5f084a51be5186615f8bb68b8f161433e829b0f95077602881dc801b00340db450b8d5a0ef20d9c1b3162d136e5c882b9173d1216302848488f3072c104430783fa02ea0eec607060a09e20d9c307172601dc0ee829b001618fc0d9430783ba0a8c5ca41dd853607742e384db1d3a0c1c10085831d3a154c2c28f2908f1136e0ee82010536160c26d850b0bf6134c30c8f2889b7136c285477d82b2002a2e3c29b00e601dc03c850b0b0a1e720eec29b0b0a171c0ee807300ee01e403a8b83054e1eba0eec5c70536086c10c800b008e0304373863f0f622dfc0ee81db07561df23d8c29b204a3d3c5c082b3171518fe182863e8f5f2e2c3cec5e70a391df62c184d30a9d171e2e3876b8026011c00545c789fe171c3be81a70536160c06080bb001605643ce902509a615443ec876b053a047a3cec5850436087412a83f08b8f1df414d84ff0182171c12a903089ff161427f477d853616143038279060a13fc005476b8b06069c2a88bc317822db42a3853903d6263211cce291ddd08de11b82391e0d1c2e2fb836b0e151d060198ef70192046e08d86f08e0f0a9418c81ed07263df471a82808dbf102c1ff8217043a0434088805106151b762568492872b0e5478246b18436087412a8085005d19ce2fc80451c5617522e1c6290c8906be14f809282370934380878f05060a0408d85c3035e1b72336c319125111fe259847e8ccb21a44a48bde8b7f2ffc73f8bc48a97166421186c88a53361422a450d810a3882285cb9f054e2e4a23bc2a5057e2f1a1b2c5850a310d360cf824b8f3a0d2a110cee50f61062e18d8ed91cfd0046008818a841f12dc3d740dd83de151c70d40db80162cd40a38151169e01cc58b40cd808a17e42948f828157033426080aa819b2f7425a8be0815712a45f7405b80d239ba005c05b0016036c125820f01562fec16585e68157016c06d82550b8e083c5ef8b410496086c10e80dd18c62d6c0a380ab009600bc2378bed0956033415e8bd51d3a118460186b11801033610b88190faa214405a87f910aa060c4408b748157083c5a080db049603746318b5b028e016c12a85c717be16142bf850708160ffc10b8309044232dc15980cd143602ac50c84771439037602d80db04aa171c1078bdf0bda2d042c2857f0a0e102c10d83ff043a0a6c16382c317aa0c241108cb71f0237c43c980dd005e11bc5f684ab0c2a3c8206eccb717aa0ffc10b8409009202a45ba838101ba0d944d380e11235083e2c2857f00b6036c12a85c70a0e102c10d83ff042e102410e8b3502aa0d3414d82cb058e0b0c184850d08de00bc02480a9016202b41c085bf0a1612f41078b7111e2238c0c0891a8a172f845da82f50a1514362868be1176a2fbc279803f05ea17e42ea84a70a53375423d450d8b0a15fc2c1854b0a1a2534566876d0c2a1bac0cf8ed28a1b2f745d88615033e17bc689434d80b6036c12a85c70a1a14a41a6854b896212f45ee434d8a52143406d824b0c620a5418a8b3502aa19b402d82550b8e09fc2a58bdd069a18540358a648a97087410d80db04aa152c017824b18c62cd40aa85850afe016c2e3850709e605843f3454b8a1a002c06d85850afe016c12a85c70a0e092c2f38b3502aa102c1ff804b061219cc2a545298a1a002c06d85850afe016c12a85c70a0e092c2f38b3502aa102c10d83ff043a11bc017804b061214a42a5894d0eda1bac0cf8b908a97012c10b820f0e0e02ac50c4529897a083c3838a1e8a1b002c06d85850afe016c12a85c70a0e092c2f38c63166a102c10d83ff043a2f84279803f12c211bc017804b0092))) (q (q (ReplayFast.packedGroup 6 0x19fc5f486210f0a144c5ab43a983ea1cba1becb9306fa03ec314801300160144027805303662e841d8815707520b243e543b181f6004c005805106fa2e4c029803103660ec423a81f5012e1bcc6ee8df108fe2f447998bae88ff004c0058053009e01441ff8409070200c45d0847f176227e44748bbb09d63e3223fc1b3174211fc7ac8efd05de39f45f344db8bf23dea23fc5f91a6511d600981b31742102c10b840505921cf4765850d065e31c448988ef0306061c47083db12190ec6009800b009e2da21d4cbdf16ea32dc65e8bd486fb004c00580530b7103ee0438ba106fa03ec2528ea710d22e7a1b5c25300a200ba07dc0fb173d0b6e6ee8f37022504563028053063d03ee1be8ba1042e087408a80fb006200e401b838b02260c1465b40fb822a03ec1be82db06d6136c23783a886d70df407d811505b611bc1b583a98d62014c5ef436b81f6045416d83b10366086c10e836b1bf232dc5ff8bc50bde0ea21b5cbc106d6018c5ab814b01262d8423f43b183660174042847485b7045407d81b305b60ec402e847580fe11d45e243b185b6045407d83b109b72f1403181b30a2611d65ad814b206e1e1a1d8c2db0bda11d408a80fb03660dac5b083b100be11fc251c14b012511fe37886f90f1e1e5c63a84da87632d4c5ff83a980c61ed21b5c08701da2ffc0a18611178a018c33242db822a03ec1be82db0752050c23786b100a206cc5d0821706d61e4c6ee8df108fe0444177870d196d0ea6289837982962d6a16dc1b301f611bc358837d009e01442f684a3022a021c5d0821705b61bcc6ee8df108fe0dac2898cb70e1a0bbc7a942db88de1ac402780510bda128c04982db0a260dae7748bfe85b7017c5ad411581f60df40d9811505b6004c029804f00a20de40ab836b0a260ec42f684a31dd23c845dc8b790c263dec6068bd90752395418a87590ed21db439f86fb0dd60d3c04b826508a6079c3c644a3802608643c987971bba37c437c847d0126025c03081e709462d9c4b7873a8947171c2f443b184322ec45b885ef17ca184431e87930f2e37c437c8e13012e098c5e881e712de2e121b5c05302ae0144027846f03662e841d88bb116e22d5c2f7805f01261bcc37c8df10f2e099431e836b0c2618445f38be909462f921d8c15700a2013c237808703662e8410b83b11c2e13ac0b1811105de18bc37986f91be21e5c3868ee91e422dac30989f90a6918be049805f169d0ec610c876d1bba1bec3c98093012e3c8402f806103ce184c5a68b65076239b22e3c18504c914d65dc8bbd1776128e328867f0c0638e21bcc15706fa0b6c027811503660de4049809700c614d21bcc37d05b6014402780530032045407d81b30df21e5c1bc84a30df21e5c3798ddd08de06cc5d08bc109b62db4328862f13f23c845e686130c062f3c33f85e4894706cc37c87971ecd0de65d88bad0bda185c31e42db822a03ec237837d03662e8410d821d0d620b6c275850102ae0de42e380930de61bc46ee878f1c2e2ec45e082530f0e00bc03f84a28b8f086c10e805d00c600bc1298bac86f30df408a82db02ae03ec23786b103660de45d0850109d606cc37986f91bba1e5c70b8f6717810b6e07d846f0d6204541be81b3042e08740898e4305de050c16d870d0e5a1be41bcc09305f7018c5c942db9c86050c5d0821d042e044c18282ef08de1ac40d98bad00c6185c0c5809317721bc437c878f0f2e1e1c79082da822b03ec237837d010e2e840188039006e00d43588e5702290b6e28984a2822b2ec45b8860703ba0c1413e837905b503ee1be8ba1022a03ec0188039006e0bec23bc50117310bee10b821d02260c143198bb081f706cc5d08217043a03ec23b85c702860434085847f05de0c143b682fb196d171e23b85c717d911fe275863f071511de07d81b302ae11dc379888a88ef055c0d98ba10b0a085c2bf8583043a37746f884771732385c275811305de0c1438685c71da511de72b8ba0863f140424640fb974206cc009805300a211fc18f84eb01f611dc6ee863f17ba0e2c5d88157124111fe028801303660bbc07c84771be21c345c8447788ee1dc47798b9a88ef087410c806500c6017c5e18b59064e050218fc051009e014c0d98217043204440a1831f0de6024c04b806500c601840f38bdd16e62ecc5e18b870bda3dec4b78bd2863f06cc4b38df11bba06cc5d085ed08fa171c5b98bb313f209945fa8361030a180c04b869b0df219fc3cb8bf70c263c8217dc6eb0e1904561be81150286055c5f68bff0c2a06cc5d0821705f60e2c72181110062014c02882ef176217bc81142fb8c2a01940d982fb1dd104561be81b30436085c10c847704aa0c7c2e38bf30c2211fc77487970df2024c04b805d00c2079c5c381db074e2f4c0f9811516e511fe0d98ba1043608745ee846d00a600bc23f805d0f31171e0d990288b8b0bbc089438b8a022f7a18fc25503662e8410d821d000200c40018039006e00d42e2847f063e128c03e802f08da259c5b88305200a0e2c5f3447f8b0a085c2bf8583043a3b4c23f8bdc8b8b085c10e8be508fe2ee2251c217043a2d5c5a8847f8a020c14089447788ee2e8c30b806303660c6c775447786fa021c0d98ba117862f2c0328921175a181c0ee830500a20b6c13e837b179a0e2e2f584a286fb06cc00584770b8a) (ReplayFast.packedGroup 6 0x384112417f95322b9419f894e82fb0144182827c823f00e42f68615023e025437986f11bba1b1423e855b03fd047e30a80390bda15c42b28c4908f9046e1d083f3073d03b6327866e8197018c63a40ab9be231da050c0570919027e2ff8f1e813b086c10e836a806338941414023804600c458b409987d20b52018c031013201cc3be40999742026404e807912c10276252800b1d4e2e7425d8b98813300c43b581b30b0a086c10e8099013a0fc45a7840504aa405443e8319172502763b585850436087405b83f1080a095480a884d17260c645a74099881610142c1821900f2027c03b8075013a026c1948551144225941b240318ed606cc5d0821b042e087401884a50142002c721810b050213ac28082ef01560954017846f03160bec16580990fa902ae3b5821d042e0284005810b05de2e84721850109d60a0401884a5036608640558e5d01da0c540bf80fb023502ae050800b0ed62e841408031094a390c280821d042e042c17784eb0366102c10d840506520264055853d0fba1f7c01740ab836600c42528ba10ed6028400582811c8613ac280821d042e042c1778099043609dc23787f1005d026606580fb0131028601884a50ed606cc5d0858300f201dc05280a300e601d42a880a101b6390c140850104ee047a050c40508160ca410c890b11c223ec48a81ab06c900c60d980ab0016036c2028077081601cc194817d006201e42c180750aa2086430f827906ca243c050890086cb2e0c18c8b4c84f3131c13c417d80f2160c03a8551124e242c49680a10ac62392018c0ab00162e840be8079006102ae3b58ba10b060a0475383650dce01e403b807300ea154408f8277015618945964277843a085c08582ef1c8613ac0d980fb04ed0d965d0876b043a085c0858e430cbe3a9c140836509fe1ea405f80bd031611bc35882d707ce1a5c5d386bb173d062e7218ba1043a085c08582ef09d60a040d980ab03162ed45f080fb8bf203ea1b2c76b1c862e8410e82170216197c32143278202198218fc1a916fd0bee2c2877d0b721452140c217043a0c14085427797ba2f0478c8b568317085c10e810d09d6042c1778585043615fc2c18219031600bc13b85ed01f63b4c65b86151bea1e443f980991cba0da44d7851484ef161410c8bdd176218542f7863d0fe61e4406583691cba2f0419385148317086412a89611cba0c540bf85ef01f6046e5ee811b178105fe2c2857f0b063b4c5d6811b80e20df207dc04508fd032e5ef814f16ad026665b814f16a1017602285f90ba900c62c280730a39008e5d080fb004612940be8877004612945d080fb0c52389a011c02301322e6a011c023006203ec0d98ba108de1ac4754817f00ba03b40a182fb173211bc358821d043600bc12980cb0072024c378878f1cfe144c08d40cb81962f0202ec46f00621ac402e806300be2d4a02ec46f00621ac41bc821d043605fc01782530f52008c07d8ba11d5206cc02e818b16ae2f045d8803701261bc45f5878f0d9a3bc43108be88317094c07d8ba11d5211bc01886b1036600e404986f30de237743c780cb031613ac782847b0a7a3dca0c5c1b3006211bc35880fb17423aa412980cb0072024c378878f0c5217ec10b821d02260bbc3218673092e14f414182810c420e343578bbc8197085c10e8bad01960ec4339417f81f62e8431485fb0936190a02ec379023601745ef85bf007240da08dc217043a2ee45f280370ce6024c17786f302263774784405d842e087402e82ef022613ac0658e7f1bda1cd2065cbad178200dc13b8f0480bb062c5d686731781008e04c8031174203ec0d985850016036c08d80cb00ba01fc0118e3b0b7501760d980310132002c06d811b019601745d080fb0bf62cfc01980930de21e3c4b0807d178639fc7738bf2804706cc01880990016036c08d80cb00ba008c5d080fb0bf6021c20584050d62020c03f8e770652057c5c680930de60d940bf8b3916662cbc3838b3a82ff102420283b3043205fc5e08b8316a6119427980c90fca240c7ae893a82ff0e2c0bf8b85063e2d321b2cba1059e179c1b2438b97a22d5418fc4f30cd905fe2028409077e0e4c38383b316ae13cc49d411b80ba008c5f686b1010601fc08d40cb8d0213ac07d8e9f0016017406d809903662cfc01980ca813300c407d821b042e0264019803502fe2c845988f171676068c1bf86bf169105fe5d080fb0062026401b80390bf605fc18f8bb082ff2e8401880990072085c10e830508ee044a04cc17f01310dd616281dc82ff14d42478ba101f617ec0d986510cc2198c275850105de0c14080817f0d3216e41ba8157178a0e541c5437580ca19cc1ba45b9843a0864193807d02810de60ab837882ff019465b8bb102ae05fa29ac00b091e258403d807d00ca06cc06d80930de21b1403283550922151c5c1447f88f637542ea43b189d61712018c0310026002c5d080fb08fe21da1bec6231d5500c6009800b01f60df4031862900a2013c02980310032006c5d085fb036616e41d8853516d62dd40ab80930ce61bcc37882ef1bba1e3c7828e7f09d63b545bc453580a616e403181b31dde1bcc3788ddd0f1e39fc7ad8051174217e45dc847f8bf6194423ac661020e198a1d8c5b900c606cc5d08b7117622f7c0fa81571dde2fc47ab86f117ca2f9c3c786510bca)) (q (ReplayFast.packedGroup 6 0x138c33d8518934318042fe8386933f125c48146af8c6a1aba1dac6cd0769035e17480d6931b095c12a832a851721ac19480d705150ed619183b4930b074c0e6802e8cf329441a18a828ca719e419740d581aa194a3d7cda30f5d260e3de8f9e8e7b0d5c39e496f8cb2341a40ec08b103a2aa24b3c07b03b525460298e68922336646c7488789e216120c1c18312752186222845a8dc71b8c04a481d86722a0a3fcc8610e0d06a638e81a88c4f189431347c18f8211523d4c5930f511df63be8af28fab125c2a847a98306088a3c6c2a1198919e633c829706511e0e0e389da8d5710ac138891088eb108c0c5408b8116111443b43b38846366a045c08b0cf6022c1d983d78db61b521d9c08b07660f5c1f1847505c6174e33d8ee30c6a1ea223ac92101150ece789808a86e70d5c1d9408b86c2207404587d507ca0f8c1eb878d052202043fc896e8117022c3c1881c83f7108c35541a98f921b2a045c81d07ae0f8c1f281fb0ba6022c1b9895114462a3c4ba89ed0352325c14e8c9486e701d44a88a2308ea25d2045c5d308560f5c1f183e506e6221c4a88a23151e25d44f6808b03522dfc60b840d00e60bf4707488780ea25445118975110e022c58b45d388560f5c1f183e50286174c4b38983061238447074983828625944b7c95114462a3c4ba89ed011606a460b496788560f941f183d70ba6050c138837301762544547897513da0c7c44345d3828605cc73681db0176086c4a88a2312ea221c23ac08b18360a7460c41fb83f6091e231807b1b0d07ee10c881d07c6174c21583e5028611d40fd89671b6a103472081910456091c17289670ba625440ea89750aca2a924b3c42b0332040c115485781762594024822a83f7118c40e83e307ca0efc0d38857144625d44da808b03f6060c5504887944625d4045840d05fa303c0aa8c2090af20741f1895088eb20741f1842b04b2101c1ac8373061611d418442478432091c12144758ba6361c06784748ba7221c19e885688eb00bc4b385c90ba611d24b3c7cb0d0629424b2c0470175189e31386d692c3384472e830e92a30cf45284949892e145240ec42b103a25224a6cc1502ae31a24a4c45b15e5251e7dd82930dad24ee2118d9b0e3a3f6a496c073017e00540a049298c4e1abc2e6864483f7108c0fd8d9a91e3118c4788d86924f01d40f049218cf6372248fc01703c1246603b8296903b114c40e49138bf62cac330491182060c22486c1a90739242e0408efa9213167c77f49039e021542355cd9b1b1e05ec35547f388a21fca480c35902da0e0247bc4170d8d19de33b8e0691e306ec09a4581892e16042a848ef892e13623fccfbb0ff21dfa472c4150315238e0e4849d0aa922ee12c87d6916b13dc6a548b39b8209da445c67b0fb12206173840c90ff070478747af826a361a09dc1090f5d04d609d813490fb16643644877903a2bca439c43d048121ae09e8eec90d3086c1ac8d9c8fbb16642118861044504e609c87dc90cf3fc47de48619b82363a42dc9bf03162b4a42ac2711c89214e040829490a3370413c484d83220664017484b880e0caa40ec36b0fc920660ea84628ff3394c3c5807d04891fce3c5807d1b0d1f9e22586d68fcb0cfc55447df81b209da3eec133005d1f6e0c7802e8fb3113c09f8de68faf0d6401747d58f062b223dcc4210b321c1c6e086c88f631ef438f82408f5f167c11946ab8d160e22353c6ab0d4d16062c085148f530cac3d0832e8f4b014c27047a180fa0a5a3cec44f1bcd08ee0d8823a8f3717342e486ae86230c441c44799804a07823c1c78315e51e3603b82908f071e0c3c68657082e0efc19f877d15520f642278add0f3610cc06c84550eba1c5c3df82770d9216543cc479b85c610ac0118da106111e66584810913a11e0e3c1878c85db0354176478d868a2a0a3c3c37308191e0e215833f0efa2aa413486e68eff114436b477d868e2942353c6a70bc9139617384e48edb10cc6d5476b8ec211523b1c33f150d1d7e2d382408e8310dc120473d8892103239dc1a704111cbe0d885a7047d1c1e2cc900a8623101c18846eb885a08ba373c2e306151b861588f748dbb0de47eb411f8956047a1d4c4c307511ac603187068d37105c3af468980c61e82340c4b70f350fd620c83f48cff0acc7b5467d808a32ba337c6151be919b61628e848ccf12f45664665897a2612328c0150ccd193e19f8b7a8c6700dc3d2462f88963fba30fc1292011098e01a82628c27106c7d2460988563eb22f4c0411eb1171e0428c708b8b00f471b45bf808a32a22ddc043196908560348ef082d708540b543a1883e0e8213bc42304ed16e62cd8efe8b0b0114782457f80e23dda2b1c04313f114f603a8e608a6b10bc7c9451d854e3c92076c61b063a03b227fc6b51ab1126e10b877e88ff08643b1417d8c0e05f2050c609014111de23786b0881301646514405810a37121f8c44320210ec62278677051a37221d0c59720310e7e2cb84550f8240621c2c4230b321c5c3df8223070a363a1cac5910306108c111438b851239920c5c59703150df62178fc286f303f47f6436b8db63652008c0c9007600420d5c5a7035608fa1b2c12f02b90bee0978d868507111c7c34281838611241d9427d86560cbc0678faa84f3105c7cf42778b3208920ffc59f046106ce37782408317) (ReplayFast.packedGroup 6 0x1992205c2170ca108ee21d823a864b0f8419240d7826e035a1ffc40b0046195c1ff830e962700dc65b4b1188423f8211bc213046d26360228e5a84fb263413e4ae9885e3eda517c1a7145d2b7e03d8c6495a711946d34a9b882a2a6a561c21b16252ac60978162803b0074009811295371f041124359831e0d62547cdc11c1506ae21b81aa870b0e1413b84071b051b4621b86d0929b046443946558b4a1c5438b871f0f1209040a785ac835b06b44a642eb85d61952087c025002e043a543c4f7189d29e61298a7890ab10ac1858855061d1cf610c873c873f107c1cf4a7d909a08ba53dc415044929e612b830a94ef195c01143598a5a0d62334c6031cf619a20ccc199090d27b602c89ec941b157c2b48a0c833310b40cc8053045529c6729854e8fcf094c3f3435986b234720d6c14b029e30820a0c07d0359005600a8013028122d62918ade90cf22d46a847db809e1f6a3f3c25505a906b643381ad0fcd29562158fa2829305240a68c0e948b01e402580be8f0f1a9c36b437786ee1e1a4f6c42b00a6015c188415193da313c0a88c2093db05540ab8c0e93cf15a457449db86b2063c0bc49d9838a15421b9c07b00fa0dca4e1c58b11ed1f5e21682171b6a1f5c20649bf886e26fa47ec8fd13860cfc1a389d291fb23f447f833b11f5270e4f3833d13b107fe07f81fe937f105c22a49bb84f2105c6d549b58f7e382a0d9c5a5086e06ca4d7c56912091e6600e8798934702cc0b1499b825e39aa1e2cd9515520f145288445066a29e4541487d810215421e2c4451bc20f14564471988461c5c3df827710fa036438c43c592fa1c4c7cb84450da6365435089d114262654554843d13362b741e2874d0e2e29ea4cdc9951c1a2c3c0d58e9714f525f60dc895c92f31a3c4ed471388860bea34fc69f1f1208aa27dcf6f081906e60dc8d950e2613ea4bac68f158525ae70083ac92cf025439385d4921b0f741f1835e8efb24344b347078206064c11541b983720a6c3be836f0e0d248602580ba921b009400f814091170b5c16a80b90c8509be1f3826f015a0b5242dc68506bd08b62cf819304590c960de8324827710bc09d47e58886118a3bcca5104ba2a0a1ccc1a70ef108b6082822c862f0c5c1cc47af8b2a373a1e2c353078a2432365c41d0d95126e4d78a828517085c6da859f0936138c6d287ae83730a2c36d81b88ec719ec58a474f86a610cc50c874f07351d161358b1c837336540dc428185120f8414044fd883629da27dc7e515e50ec60c38c8a83730a2c0dc89b5067e270a0dcc3b101161d8c1d8833f03710ec6145808b15610dbe2228a7885171c1c1b7844511160a2c490870706de222c14589a30b32022c514844512d50a2e2228427011625d414589bb137e266c3478353078e10ec27d841d0e8a1ef41b68ad309f90a2e0458ac912ea111421382e305160ec227dc74b1dc619ec3508fbf1b910ec620d868f1b5e1f1c376885b04ee036406d83c709f50a2e13683b105c6022c6d787c70dda09dc06c80db1b660c246da840d0cba09ac588828b0bc925d62228a7c91171c1c445836f86de29544d1436f8e0e2c7c1b789d089f710746e1830f0e92195c3e184fc86df2914211836f0422109c4ba89ed151e1a3c6d7835308760f1c3de87c30f8e1c443a486ed05be13ea4bacab5084608442228427144e09dc06c80db0d1e36bc3de87c30e922b5c21c8353078e1c4416f8dc28e33195c186461388723e6a1b7c427150e022c1b78a9b12f10dbe2138a87164616644be897506de1c64309497d884e111410c8a71164a0b7c20d8211144e25f4594c43906a6288e3ab8a22964b106c3478daf1b96370a591c0d91643289c13b436f94e2106c4ba836f151d2c7e2228a7d0e0d2b0e3468ac2963b041c1844b1b8d0e14b41af44fb84ee13ec1b64b198782286258bc35306d92c5614484471b910a2e1458b1386ba1032588c5e1005a0d7a0c2c6930b2206147d84ad38cae096c3734a7b883629ec4ca497d883629ec4be41b9956a2a820dac1b9001206d2566c49709bd2ac65588aeb156b28846e08fa8954b0f2c3e08612940f094c12a82d692d72a941ef8a0712d52a966de87069537060c5614a87888636ea53ec4271fb129ee0c08d9a94f3109c22f4a618b32281a3ddc6ad1dc51b9625b86230f75139e27386e4876b0a24141832d080e0ed2383c70713a1212e53c8282847b08f40d3900307161b3442547078e0e022c5308daf0f8e1bb45108a7c94f3101c1c54a779b7e1d74539c3cd08a90c961ad838a81ab0c9406a47078e0e1c743e48daf148929c61e883c712f90dbe1a9868f03020dba52ac08b145236bc3e386ed14422922303c60714a90a3e147832894cb014452ec60104f52956025827a94a71c743e48dce948b022c5644a3d8cae1422513c71d14471f246d74a07940e36ba510c41b0b26061c1114a1d8b32061c7e34a1b8eba2866219845492430b8c490472f88761cba490c5d31241252e02c894a942b17f434b4a078f8e1bb430949f9802e007c05d49db8b323ec20d4c599084606a413b498f80a234ba3c6c78d19a9247e028804f0701207640e891f021d207600e8013021d022e045881c8cf319e42bb857115f119e64c7856d130d022e4ed83e3011619e24edc9db103b1b6c6ca881c93b720744e3c44f1afd26be32c8b089353))))) (q (q (q (ReplayFast.packedGroup 6 0x19ec227832f027a04dc355844f05c619ec197813d026e2e1c21782170fb227f455584fb00e204ec3df87af15a901c63ae8070970f104420a8aab13821aae35587d6970b10dc5c1c3d513752e0636c84450da51e7633d879c96ff1b645658fa9079a1f243b089bf13fa1144808855b15b52dee38f8d7489f713ec77147c19b0e006c23147a9816608321b9c41507aa1f043d44303897e0dca17fc2ff0606103250bc03702ae12cc50b4b79815e028c0174b77854a39fa1a4c039097e018c1a44b73819e013c00d4b7189863cd2034c0691cfd2d662fc853916b1128e02f84a296df07a448f4b6d8a3a38d47be408f80be00cc0474b6b99f631b40a68c2880230ecc0088276968f166454d8b5501b2195c2dc401b803636223c3c01b0f0d2c7600d8b1c9033006c40c4a7d803629f245dc01b11751f5e00d87d68fb7006c3ed484d803621324c2c01b130921fe00d887e91e3006c478486b803621aa09ac01b026904e600d81388d4f006c353427d803609f21bec01b06f9075600d81d4967b006c74a4adf80363f3a36ec01b0db92a3e00d8ade950f006c72045e580361792017c01b005d28f625f888693b30154653423984723d6a48fc03700c2025246ec16d03fa012405548d7829e0472372c1f90dc92346026848a8cab17ec33143738b8a38a45a341af80c606ba147c1470699089e21b84150b1a1954112409d813a0c2a10ec01b088e0b8c1ab8d9f10d208741ff891f005e0dcc14740e58846039411348cd880e0ff41c0434d85660bd41a648c7803603dc75d409d803602740054495892a000c70f48c5918a308c1528cca918b0afc1538c1a91830f6c69648b9882a263a1e5c4110796115236bc4450dad225e2208dc8908f03f4184478d9a4a0abc3c6483f87ca401a41cc429087d20b61ea8a9a90270f7c789480d9a720a9c68f40fb85ee03ea404c0d902c11fbe27984f118a10e1e1f485d68037006c10b83871b451fae2138fa08ed7337c5438cf48bc302d40b145dd883e0be411245d78852116a0d5c1ab1b0a21b200dc01b1059173e69e829d1a8d16c616886488b470f3434784171b9e3ec43e483f30ed514fe6cc886c8a6f114480844f78b3e3ffa255cd1b054a30aa239c0b5041911c6163829688df16742d8446d8be62cf20d4c2f503510ed622583b487433a2c66d4387803617742e785e108da20b446b859f0cc2231c34a868d19ca340c2788cf8833b11346c3401b88da0e1c66f801b070e06741d084ab19e50e861c3846f19d50e1e00d838708de11b41d08cdd096233821d0c4a7097a33b21c3c01b033b12942eb85cf0c8501c61e6886c805b0d5c2158fd080532a3c1d0401b88e6006c46887ef070e24ec46885cf0bc214fc34a8cf88037087c016801b117200a4237846d09b202d40ce80b709ae1fbc1c38537101a175c2378c8519d607dc0f58cd319361f2c7018cf5199217c403886230aca31242dd402988e21fbc1c3821f003600a4086853711821fac0708c4e88e71fbc1c3859909ee16b429b85a50b4611bc239883f119a27645b744f789ee20242368a3c89ef1fbc40987890e2e1efc13b84f70a95204e1c385990b5a16942d1846f08e6237440989d9108d204e2ba881290130e1c2cc88090fde1e245b588c08fdf0e1c3f7480988de11cc2d6855f0aea1694462880913b220e2447c17b07651fbe2368cde870f22e45b8846d08de135c26c85d70b9e191405c82d3016e0b441c387ef156a23421c3c21f0bba173c016801b0bc200a40ce8695070e11c4330810d112e230455a888e88e3166c238489796da2dca3f7c7ef0116225a5b9c46d16e62dd627a8ce296e711b46264b7188da11bc26b84d90bae173c2b48575101a02e43224b6f8aea20325b6c4f309e222ca5b5c7170f7e0ecc29f8d8e8a0b1a2c0bd87dc88e311c423685050a0e259e32b80d9116722cc2a545378a6e14e43ee47a5808e1e921d2c5f312cd0e8e1d283a2828b01dc3d6408f828a023a5b4c05f029a132c0494b6780c200dc0f682b50129249e100892696cb01346c540cd89e6033201fc5f1007d152631d89dc8a8b151464c854919e115162a3854519412d865b08c830a6e322a5b0c53b0a7233925abc5f316ad10266f9810108112d762f782b30cdd2d6e528863b15fd2d66022847c96af0bdc15785d488ef016423b8f5096ab108c6d5854a96930ab430b815716910c1e03a830681970c6c0654b4580d63bca01fc03f16892d4e032803503e602525a8c0551e212d3e768809486ff0dfc0be4b4d8eea3bca5a5c5ed098a3a6a5a4c63d1dca2cb25a3c03302a6024a5a2c4f708f52d0e2528f389683183435b4b3f80ee0b1c05f4b3d85ee1752018c069054e0c640184b3b80ee012c16180be967319644a94b37885208aa018c61700612cd62cd85b28f0f111c3c34b33834a363a4c7c3c91431259e17b82b112cd0dee1bd898e966301d40248ec8965f1c9c77e41af806e06ba596c063054a024a595c2d103b91de63bc8ac895eb29fc32c8b048a3f2bd44a7851f12a52bd6292852315e92c964c889950ace2622046c08d14852c8e080830c811b25b404689169033110c40c4311885609a41884a3d8f121c5c3df82770a96036451e4b1f884e10fa58ec44d1cd6118c0dd81388ceb19d428a4a73882229ca340c07d0e61047e032811e8ccb00dc3404651854e) (q (ReplayFast.packedGroup 6 0x1fc232ac42f108d192612a8257089e2e2a193c5df0ba2095c1298309064e29e22e7c03d164e175229fc5971535141612a87cd053a0acc6a1445f94ee002a1d8c44f081906a62208a768347106c0c5419b87aa0f34400409980322232015c50b08be10944324019804e006444a85691121006601580190346009c4158099156a233a04ccb7f0ba2178c34e83b1079a105422481a9107610cc44e855f03362322013c027105620440c188d2804f009c29f882b0b9e0f6c04c83bf082a17442f186950c92166422a875d0e2e088c0bd850510de00a472888bc8c9320ac013853f0b9e0efc1ed89bb013310c480880988b9f0efc5bf84150b9e06a42188437202220ea2e7c41503522ad42188437202220c229fc2550bb21744129888b0c8a1a0c0d54027804e14fc2e784370866210c6c688a28b9f26ec469453f877e0f4c0d5450b8856117a0d5c8590bb2174412a82531115009e408882b0356009c530850b08562262285c82b0356114c4cd8020835706ac1ea88108357105440888db0356210a282c25904a63b5a22fc25904a60e0e1c183818a0a0e02224c58b07e7105c1e6853f1b9d0f2e5c38c51063f0be417b8c4a830b0f2c1f9818483af0bd433e41a992221152013c219004d066e224825504b2075c2854099886e10cc41a402788a236d2010c8af17361fc2005c4450ba2178c04c876f00421094214845900161a5c0cd8b7f1022324c44c81811055002e04c876f004210a4212800b03520fa45bf85d10bc61a5c2ec801904a6009c22f810b016a192442c889904ba1952010c00b0352095c12c840d04a60bdc5c8400b8ede095c010802b04b2002c1f28f8b084a1fec431840d043220bc0ed831e80171dbc04c85d104aa006412b80210bc609642e7840d00162eb434b8159065221745ca8bcd06322d8a2e7c5d10bc610a422c8697172a066c2e7884907d21f9a0cdc0190056080c0cd45cf84aa094c2e7476f90ea116c3b7825304aa1e363c6829b0bb21744322476f813206a42e885e304a6103c21284290ede205c42785990d2e2e3c6d787e108bd1dbe2f18a07142a17642e8801904a6009c5bf864308be02dc085445f85f20bdc62c409983521f4c22f80c50852109404c876f0ba209542f182530d2e12ac42482f71a791dbe12a8253172a2e3c17b8c2d054a347a04cc5d1003200ac2f1825301321dbc34b880d172a0bdc661480d84a634f44068c9288bf1f4c22f480d85ee206a3e9c1a904ae09643e9840d0fa6116c1298255205e085c2e880190056178c5c882f71092360404c876f172a1a5c3f3c81b19151f4e2148b9308b2109412a85e304a61f4c3c68a1504a609545bf84aa8fa711643f38429084a103c40b884f0fa616640b28daf0fc303643e386ed044912ae5d384aa8353008c6da8a690351195612a82530ca91f3612a82531019195669b82a71a3506a60d4829b0bb2174412a82530c8a1a0a0d4c429084a17442f182530f9a195440b884f10921a5c34781a88cab10a421285d1003200ac2f1865508b21dbc3f08697104119562ef82550032095c2f18253004e281c59c8a150caa042c0ac8cd719763334681832918d60d9c18c88788fc310a42128019005611643b787e110be2e1445941a9835232fa3f0c5d10bc61a5c1298c8e8f9b10a421285d104aa006401585e304a62ec416a809908b21dbc34b882111662ebc3f08bb30f9920861298c8f10412ece2ef85d10302198c6444bb18852109420787d3102e213c2cc8bb10e3a1f2434786ca976316641128baf81b20592534c0231b6a29a42148b938032009c0a1810b02a1026612a8253013129a65d88a689673177c5d74a698852109459c8019004e050c0858a6917252ec62148019004e050c0858bb1140e116462b815519f92ec62148019004e050c08584250bbe0b4c5d7c6550bc6094c6288cd719762e1c50a885f06ce340a5d6c0190042009c10b810b001529de12b8259084e29e453b840c974f0ac414e8c2e974721b44214ba18782286a5cfc5df0ba22e766bd842f0cc229e25cdc34510e92e6605987e694371c6450d43cb9f5236641e54b7f8d1e2dfa5cac68f10bd206e42f87fb0302206a5c9c84f0ba2178c34b868f18a52e3e347884e971b095412b8b8b8cf60caa5c2cb8504a62e1e17c82f519752e162ef85d10cc52dfe346889096730d0c43a4a699092037c40b4a33967224923eccecb112d1a6624b86988b6706c41e386a30876364a294c529047d04de2cb80e1153504ce66d86b519a901c62d98a91170e2b2c038833b146501c6038893d026625fc059813700e2059449e413382661f622d9cb8702660daa038cb8715960cfc1a28a9100e229a223fc12f0489090e226812d048504de5c38acb08fe04dc5c38acb01fa29a419b847f82662e1c1b58a9088df11343e0413388de04cc4bf900115562dfc56c413395b22e1c56582790f921d8420b85b3127a167445183d5137621b419f843107e627f41a28a911b0e0614534847f02662aac2178a7c8b672e1c5658fb914d216cc4bf8ad9170a27f47cc8337152116ce56c9001155616745bf85b2971317f46ef4b8795b23e542b48adc929b19ec72747d98aea2b723d7c4411b011aae0d3899e865f10a42ce8f85065e08ba27dc6a90d4a1792197c7e516e62552145c5a5129904ee221828a826f0cfc49e407185c6) (ReplayFast.packedGroup 6 0x39c6828ea7051e3152073c2b3013f11b417b824a80b301b466782b3009a0a3c62a8ea700b23414678846d05ee1ca4785873f1a160d2c0a18b3f02cd01661598ea71a0a11b439286c501cd00ee0478d01191a027c000803b006a3154614811d0c1a016408b8bab058601dc23b81dd194a33c468286311a1203b412f87ab094a2d3204fc60d00b2045c0478d011756027c61481af058601dc23b8ca519e218c40358d0904be1294779881f0ee631543d381dd01da341212fc2c3167610240b041af813e30a40478d01023b333c28e87370eea2d0467880e78ba633ea04fc60d00b2023c6808c8d02960afc04f81f303d2336c65080e7199e147439b86f90f462cb2073c3a705823cf40408291052e33c418a860f0972125204fc2bf17562db4667809f01bb33c47a882c10155027e79c84a5057e3df437886c500be3bca047cc8d01ba31b40d78cf1011e333c036831b1981023e6888c29029600d402f809f0636014c6608c5505620bd4064808f023a0c5428682c919b607e42f487271ef9023e06480350e061c1437e8df10dea039c12f8181011d06be67d80dd18da01ac2ff8c8d029e0a74312834d05ae06bc667806d0b6233020d7c5ff035d0b5e64680dd18da01ac0a7834d185200d42598355199e03740b18c2918da053c6468bab03ea0b5c4738cc1040e0164336434d891e2eac25284d5185200d41aa81f5199e024437986f11be21b1424984910b6e15140408e031e62336c66082af1a610a7606e8738835f0b2c76140dd991a06bc03d807300fe01f46508c2919e2333c01a82a501b906be0d78cc106360a74678431b899e3ce214ec1af19820a746148bab1e62333c1528c8d03ea00d403184b71d190a7626a8f38835f33ec646806d199e06bc14e82d718520b2c02680be85af021c1588157099207d448788e70592083214ecc8d035e010425284d5099e30a467882b102ae07d45af8d0918c60b246b988ea835f01040d784a509aa133c614816519e207d403283a504c3045468241af835e30a416581310d0106be0a18041010e0ac426481f502ca025c75386f31a0a37c423640bd8d7a342a036c26119e206bc61480bd19ce3444680829d18da144c684831b00da050c0ac834d18a901b605e8ce7035e30a41308cf1053a31b42898d0919f63444680804d098e01b214ec1af1852098467880bd19ce34446808cfb09a20a7418c851d051e053c39a8c550e7e3a9c1a582f71a0902f667d82d718da0984678834905ae31b40d78c2904c233c414e861d0976033462a804702b231e468084d301790eee2898cf08693144c68442d785ae053c67d42d786320a7467d86511a020b5c125805c85af098467881af1852134c31482f71c4e34120d7c2d719ce0e4c1dd8d0105ae339c2fc8063053a33ec0ab81af069219cc68484eb09e20bbc76a8d0487770b5c67385f9006e13141dd42d780c60984678829d0962340430b82d71cfe1474684851318d90b5e01b87330f1e37c416b819f08da129462a8ea71a0912c61308e9f19e10e4e25f8cfa84c309841c98c29096633ea1c9c2610726120667384a719f50e4e13084a51e4e0e4a130c48104c230a2240ccfb006e0ee60ab8354872734042f78393077230a401b83bb969233ea1dcc39304c3098467d43939a0212c467d42d78bde1e4431e4261853a09842408d00850b0eec3374261853a3c646368073050a3154023836902b21c943b2898d19ce13547538c7d1a0a0b4c2f9846d05ee336c0208261191a0d9c7978d0a850b0a746398d09019a339c26a8cb10c4a3cac7868d0a817b0a74142839300ea02fc05e82d303fa0b5c66d439399e20a741c982d3074315542a28a408727328414e83a0850b0a7413f80790e5602f41698cdb0dc232841dc839312720a14684851319f6053c636428599f60a746398cf1035e30a403c861d0286053c0aa8c6d18aa011c0368ce718f23404269872b017a0b4c66d86e119420a143998ddd1be22632370c1fd05af32f4646406d80f2096c13f8d1109a2340405f80bd0bde1ed416b820100da32820d7c157035e1a7671a866080d30a6c1618305199e39d40348c6c82cf1af466d40ab8d82336a004c03902ce002405586f30129078600b801303c11a5610d8adf07fd07ae20a875b0eba1c7c38b8d7503d6088a26dc41109b519f61bc8ae881cb165c072466180c62dda183c049060d051616381448ba712c45a2450b80e22702272c65d09c9136e1e0874e87f31e6440e4327889e174a140c27f145d09662168a7c807b00f437041ab856a136a0cdc5251485026643a8099084e29e432b802304ae0964222840c813321d412b8253033629e41868d7d085e026406c8b21105506a652982768337066c43a81a90356222419f87f08357094c12b8655064e20ac207842b0132222421a833b0b321a5455281ab102106a643a81a90cae177c2e882810cc106a643a825704a60c2443a842f104610ac4468ab5114d066e0cd81a9115d0a0606c81091166208a0d4c1a910e9066e43a85df0ba2095c1298281033620ac217867d14f1066e1fc83bf0a16066a1fcc69d171a0fe42188a790cae2d5234ec5df0ba22e74415467d861204243304281850221d20d5c85911460f840d542818cfa09641298b9f1056105438c875d03560efc50d8ba310b20a044514695882a2e8233ec3471fa6))) (q (q (ReplayFast.packedGroup 6 0x55c5af82290ce633c417785c71cd100f60198ce7097e00e4315814d01261bcc6ee8a3d007900d60198ce70bf212fc01c82b5006a2d9c68586f31bba37c451e85d51a0a0bbc73e403799f618ac12a803319ce2eac0b68e030102214c66d89d9062a0aec66081f9006e31b45b9863318a900de0198ce7097e00e402f814d0606025462a86f1009e1c043a8802e806b2d9c15a8b2e801300cc67380091e2e330401a86810e62143403b8cf1185212b41588036806b33ec0198ce700123c5c6608e03194218ac01a8c29028a12942698cf100de12443b88ddd110e00f63e58d04806b33ec0198ce700123c5c66085f9008a380c650862b1756018425f803518da1e8419083a3056200f40ab80930ce6315437982ef019e013c11482da806b00cc6738cfb097e021c08b814d006a058c1588915006e125c6784035856233ec0a681170066339c25f808700d500260198ce719b600d4614800900ca33ec5b584bf057601ae0b1890e80cb002401a8c2919b61a0415d8cfb0066339c25f81570c8d002601a8c2919b609540198ce7175612940328cf1010a3b2c67d89d9071a0aec0fc8cc100d603340ab8c5516e22dcc02786f11942082c3878061001206da035c03319ce3de46858c2919f631b45b5805f16e219cc37982ef1bba28f473e8d0480cb00d4614806519b62eac15d806b00fa318c4ec8d091982186c50b8cfa80d7336c01a8c290576129401bcc2900ca00cc673803916d63b44049403584aa01dc0248731062a00d4598816d060e1294269802f0286048c67880c718da01ac75e8490806b01dc39883150c5624642238bab1a2e33040248cdb04aa00cc6738ca11a5a0edc1ad802f018e00d425284d319f633c4037803718da033c62a82af019900de24887730e0a235a01ac04904aa01dc315891906b600bc2038731088e2eac7478b3d024900ce0198c29011e340401a8ea3199d00d601b8035011e34040198c2909aa03a459885450aaa32840368cc11e2e336c151828081d3023c68080331852016616880c8806f00cc6148d1109a201646804033811e340401b8cc100660c6c6784033806a023c680803719823c5c66d8bab00ae0474650866d199e0aa4031824d03f2094c0bd8ba908ce12dc0cf8c6d16e6006c62a80c700663da437186e51c361bcc37885430dfa1e3c7488391071e05ac7a384eb19f6054c07480eb083e0b841fb419f806e33040478d01175600d402b811d194219b466784b71e2e336c15481f90c32052c7b88736823b00d40478d01006e330478b8cdb03f2021c0d3820b023a33c42aa8545041e333c16282bb12d1047601a808f1a0200dc6608f1719b6133c79780a18d7e342a01bc035011e34042ff8057006e3c7c6784037856212dc032848f006e0284650854503de2d3a050c06d199e095401a808f1a0212dc05084eb006e021c02b816d1c06020466d802f0cca031c37986f50dfa1d4c67d811d16d6149a08ec25516e631546098f1a8143037401a808f1a02015c2c38cf10142342c08e8cdb0bfe12242528e031942151415881ef00ca3b4448f411d8bee00dc3328367056a3d52064c06d1981023e01a86c10d76336c7d38d0a80b300d47978d0b0d7a016466d808f006a3cbc68585eb00ae0474064806d199e0b1c61480371c123f342758d0508da0bdc3948df10f3e1e4c32d85c10c79032608e80dd058e0324614411d823a30a4064808f006a3cbc685868d147d047601a814501bb01b4667408f806a0a6c0478cdb01ba330415c82a11852051466740dd8c1a2d42047c2b700b33ce46604035811e340401a805919820374230803a81cf38fc66740dd8156340201dc6bb1a1500d602c8cc1007631b40478c8d185200d406e80e719e22d0c6148ccf00c6340415f8cfb02ae024c378878f01960d22073cc2901ba333c0478d01191a00d425c83b919f503760478d0101ce037468440e781ce34140478d0100b2330401d8c6d191a318c1608cdb07760afc25c861504422d4a073c059198200ec636808f1a02039c6848c630582336c35e80ed9a1e0c0468540e7811e340406ec2bf191a00d402c8cc1175633ec265815716be037205ec2bf006a132c0ab8b5f04c6025c6788ca103e63cf466d4059807631b40478d01191a010402c80e71a0a02f43c98df1033e045462a40bd9a0203b46148d010566032428980bc81cf30a40368ccf1a020acc020825b08da1cb46f886f90f2603247b28b6f0c2232846848c6313563db2064c4cb19f5016668085ef00b21ca46f8879f0f26032468282f701ce03b66788b5d19f5039e682804d0a2613446848eb309d6121a064c2b30bde181467d866f0d6e33c202cc2b3033e1c342368c5505de34142808e748077023c680803b198217bc1598059019230a42688cf119f6174c740866e81930164252803b1982023c680805f0cfe039c1308c54817b34243088f6480b300ec660806d199e023c68082b3191a010402c8315063a34240648d0508da37c43c980bd01ce30a205ec08f1a0238c466d80ed19e23c2c05e40ed8c2a12d47b240e7811e340401d8cc105663234020846d0e5a1be426684a2819300ec660806d199e023c6808c8d0082016418e8d090c620c5415985ef0c0a3a9c62a81470192067c17a85cf0e5a13ac37c84890026013414a8deb18520b7413183a71941016602c8c290296) (ReplayFast.packedGroup 6 0x28b400087b5069100de02880071a0200cc6738bab00ee00dc3078cfb00aa00e468284f101f633041618ca50c1600ea01cc0071a0200dc3088d09000e340435d80ec806f00cc6738051000e340401c85ed0c7a33ec3338c551ba213b43c98ddd08fa163c3ca873f1be213ac03b800909ae1aec29985bb0c6e342c64680371982017413288dd18f20bcc1788361194231b414c814f008602d405c820311f6336c1b1823680870174177804718ee043c0b780b71d9614342238315076e0ebc1a74039800e34040198ce7008601146468cc105863d34685803902cd01460038d01057e0acc15e8c291982336c01cc4611a16001c35d8d0080130024614803319ce001c680803900be377431f8cfb09e631545168d0500c2019467884eb169617b40348d090c2218f43c887970f1e1be45b48c6d00fe033c02c8cc104a605f40288305022621340658c8d017a333a02ccdf10066339c0038d010bda099434880591a1501860038d0105360182034c00900ca33c42898b6b02c6253a032c0071a0200cc673800918520afc08f406185720774660405f8f261bcc0198ce7001230a401c80071a0217b415f8ee909463424636851319e219bc67d40599bba37c42c2805d09d60bbc3344009800e34040048ccf00b20b1c055405980aa017c0038d0100b20e8468c80aa80bf001c680805f0566330202fc29b00b2002466780071a0200cc02582bd19b6118468c81450a8a2d842aa8af680b301640048ccf058e336c00386c11a01016602a8009199e10142a0807704aa00cc67380071a0217b45d58ecb0a1a0e3422380c1017e072c46081311942154c63680670a5a2b4c0178c8d167a035a02ac0071a0200cc67380470092012c62a8c8d198214e40eb403f86b63fe201ac049166200bc0b885528013001c68082a7006a0024678403d800e34040198ce70bda0a1201ac06d1982001c68086170066339c02a8c6d007a00d401f40558066339c0038d010ca233ea01ec06d198200f468280071a02185c0198ce70bda144c68487b51dd200043c88dd10f1e13ac034803f98aa199c67d403d80da330412980071a02185c0198ce70bda18f43c987911bba1e3c01f8c55001233c401a82cd19b614741558c6d19422dcc3ac8c8c806b001c680803319ce29140ac8cfb0ca231b2004c03319ce001c6808617050d001e0038ccf019200246468f1700a9002667d8009185200f46948cf1006a001c667803319ce38fc3b88ddd11d213c42798d051656315202accdb007a3d340504035806a00f60048c29000e01646674035894a00d46608601007a348c678403d80661202004c03319ce130c0038ccf054a002466d803319ce001c667805f191a018466082cf007a018c11c85f100a9018603185f9053e08e202fc00919b6001c6678f17019101562f38d04807b001c66782a51a12002466d8007199e018c01a8cc11e2e323434e8eee8013001c667803319ce00e401e80090e6e1be4344403d80660e4c67340378066339c23d85bb09e213cc6468d0506fe3152004c007199e00cc6738039006e31b400486b1194100260038ccf00c60aa40198ce7007200dc043800919e22dac04986f10e0233ec63680351982020c01e8c8d047216dc3c2403d84a6001c667805502da00bc063831911ad00de0048cf1000e333c28986611a11002601a8cc104a6001c66782a900c600cc67380390f0215fc7488ca1062a0e3401b87770df6002404a8093191a079c0a1805502da00f409a877c807b052c6364037800e039a01ac0dd000f00cc6738007059630a41c9803319ce001c1658c2900720b2466d82c519820a6c01a86f31be22d5c02e8efd1a0a0bbc73e8d0a806b00d4646803319ce001c1658c2900720b2466d82c519820a6c12a84a316ce31b46508b7319f6033462a40358066339c00382cb18520b2466d82c5198233ec01e84bf035500262568b52800f00d40038c290066339c0048c8d175633ec25f803d006e336c0d58cc10576018403e8ca700a2059402f406199f6001c01e803719b630a415d8009006a058c02fc20d11c100f667d8157185100de0038c291c063284030803319ce12fc01a8009191a010c04886f31bba158c685803718aa0dec5ac8cc0806f00cc67385c51246330201ac0071852002464681f303d2336c7018ca0800f00cc6738009191a010c5d58d17198200d40038c6d18aa33ec0198ce709e60bd404486ff0ed212ec2e24007806a31545d58d17198201dc3988009191a33ec17a803319ce05540038cf109a604c425d8ec0806b00cc6738bab1a2e33042fc80770e6218ac48c8447071a00246468047006a318c190815904fa1cac74780bb19e212940de8ca100de00da01acc6d19f600d401e8cf109a6192a01ecca100ce00cc6738bab1a2e33042fc862b12320e340048c8d091e129c01bc54515a500d6023803319ce2eac68b8cc10c56246403b8009191a380c66d8f7f19e2129c0198ce7055e32f2004c62b04aa00242a08035185201dc48c80491e521cc4223854503fa0c1c29e8a8f1b0d00d667d803319ce2eac0438039097e00dc6508061006a330478b89d91e9a336c03e8d0b03da2dac2fa80910de6377423d84f109e634141ba8c54806b0ac467d8037194200d466d80610066339c25f80390c562eac1818c55009e00f46368c630d021e841908d090746)) (q (ReplayFast.packedGroup 6 0xee2268171007506761a28af083332a9c19f8af08313106c112418586a628720bec5910b2a2c020afc43502bd012e228804b02e310bc38340cd819a375a0b7c67b064e225a0b6c7170709059e2b48b0a82ab1694377828a829f064c0818b3680fb264c03e814f02aa256a03ec14d1ca201f20a9c347149d01f60a7807d02ce054a0b5c1790031059e4ad8167160e273c508859501c210dc4164167889e0b8c10b842f081a19ec77186850f3a37244b586ae80fb09240a940118b3a01f2002c0050021054e0a9814f9326059c0a7400980121daa0b3caf11f2a05320afc433151905561a28a8082a7256c19f8aa6829f273c0c18b0a828f089c0a381550365053611a8b0e82970a241da8117047900ee0ce8463037600ea09dc42b04d20d5c1c141398eb61ef422a81358d7e270a007c5990e2a1ef42ee854a800b00140a78134800b04d40028451001d041622586ad02710016002884481eb02cc0af4005826a1694002858d042211ac23484230af21c2438e87c71b1e069446a400fa022003a06bc4150362169c29440c9886e2a6a002c0c911be00142b48826819b03d40828018818f12842a84005800a003e2ba813a800b162c2328469019a13ac2b481531fda036400287c502ce1d541098b9709f220f40cc8537029900162b48153032a052c7f680cd09d6079c2c58217000a3d1c41f88a901ae23da002c36108ca003c00285bd190633940c486e90e5a1acc35f8ce91c160004668887104ce1b3c0638cb2829715a40a98fed01b2033427584650d16052c5cb8167138639c445441678b16119423584690f7a1f143a187550b5613e20a9c66b0b1611ac2348893029e373c34785370f8e2e9441e85a50e11052e0298e46819b053c29b80cd0b4a15a441e40cd8a6e079c2c5846b08d215a445f80cd112620f40a58dce829b148c0a680b508fe0d940e081bb00d5053e2af8569119505363f685590fd1052e1098fca828b06541ac8fed00d6072404d8206827715a440541398db61b4a09ac0c911bd04b60de81c700d503ee0938121003103ae0288e8881d31d744c740cd98f6202a064c8d50192033203ec42f0e3603cc117810300f903362b688b680ef1674217871b01e608bc081845100ed032607580c9019a20f42ad8841025a04d2066c99b01d2033407d8f1508a240443fa8571104d03ee0648844819b03ac07d80e9019204b410c84512022235413c868d156a060c3e487f910061ff43b0833f11720332096c83d04f22ad40c187c910661fdc3b088b9106e047e1ab83db0c5d03a6064812d023e03ac09c88cb04f2060c3e480e90ec2363445c88a0827303ac07d82191ca204e41a288e50e2e1c743ae87c9067e22e413c8daf113e21c44428d9f112504e62ad88be826b3c5440a411f9e2a047a096c8410ab620f208fc8290ab6209a08ec3c9137503ee3f480c90fa215c42ad87cf0fda16bc0e280ed8af61f52075c8b101cf1b642da40cd8ffe367c40240c98b6a0334064818311a9032606680c9086e3c541ea89bb104d032678a80c8819b033407340e9901e156c40540e781d216d410986d90b5e22a42ce80e708460322074c5b50b4e16bc2bd857d0db2032c45540cd819a16d2073c46b08d216443a18982819b03342d7859d0b1215f42bd8e51082e035c36387c70dda032c40788c3105211d413b87ed01b2037605a816481af1a3446a40cd8b5e162421b8417042611ac23485a70e861d6c3de88f70d7e1152065c9490d9a3792064c6d91049031e17e837681830f340c240bd9bb2068a019c4170eda23da004c009006502de0c6806a8157013426a8f2281430d84347866b19b10266214813a812b078468c4093885e08c2048c4010665023e096832c806b05644b2400b801600d2044c00b0d29021e0058b72810b002c5bc4083801613ea03ec00b08dd01de00587c080df002c197406d80160872035c00b118d006e005801a80d3002c3c3406580162c72030c00b1031017e005825880bb002c3ed40598016213202ac00b13090146005887e8097002c4784043801621aa01ec00b026900ee00581388073002c353402f80160752015c00b15bd009e005837c8043002c2f24019805e002e00580190c920082005c2550016094c3c64021804221ec00583350131006600c845708bd0086005834101310066005829b0bb2174432285048017006478a825704a6002c32a80268017002c5cf8020804f002c2ef85d10cc61b6c1298d0719860bdc04c4019801620ac00c802704a61b6c66180390131009e01388071046060c45340198032009c4118859084600ac06c82770e3a1f247cf88a68057094c01d83e700562e6418f87b90fc500ee2e885e304a6223434b868f197e314c17a80988033216400c882300760efc1f083e7113622341a98a1d114d00ee456825504a60b5405c85731149006642c85d90ba20954129888b07ce006201cc2f505ee22ca005c00b05de026201bc42d03fd00ce3f78c4c806303fc48440098ed61fbc5ba40078d6600060038d010066339c00084bd19f50006003803300021384004400199f600046828037199e01b4660804b04a6001c680861700a200cc6738667007a194462a8cf118da0564067817d060a01e473a8e690a060962000c0071a0200dc667861700a200cc67385ed0c7a00c43c9879118da37741b48cf119f6) (ReplayFast.packedGroup 6 0x704015815a8463156c575422f8136006210cc33b14a1078e0c78197003106761f0884a816309a41f380b083230b9409240d78792035a0b6c24f04a21c42065c5af0af615f406585b4814b10dc109835303c501e621686eb032201ac11840559abe130c61f4011932a262c00887eb0b961b644b7897080730a0420380a480232654008898a800b05a400240119302004402a819d007205b47cc896280733ee47e9897712c6257c21a803909fa25ea01cc43506ae00e43ae8078833b00440ce85cb043205b60b68976843310dc2ca841712e208bc1f9865900521f244bd895f0ec20d5c1a0859d085a1bac22a896d1a0e3e141df83b5010e0e2a0cec4370b2a105c7dc8fd312be25dc1f9897b06ae01e43ae87bf1f3e264203cc42b082e115419d83bf12da1824134838080ab260402a897e8023262c475834512e201544bf844b00f2258c11e82190022367c4af897b144e239203cc34512e216541f9897b06ae01e46ce823c80ab10cc0ce403986ae00e4215805484d70974625426782822df2110c337150107ee0988289066101563df871703f500e6134842b0e7a0b942258357043222041398271007201543bf82210489098e6fd8462849b0ba414141f78cb2278a094c123025200620f8c3411455055620a81f702aa21b438a81f116f507de6bb841502aa07dc4364239822e1aaa0f5c57503d508be705897083d715a44b940d78876035a04ac201012905562c681ea828305540a1814083f3005403e4079828601e20f1c3cd1621075e21b85288083010438541d1898608e2036c42b00d9073e2ba819a835b26ec50741a5886a10dc4f7419d879226ec4c8419b8ad226420b7c18315d905b619b897081b710ac06d402f805e118a0aaca95067229ba0a3c4e905d50506327834514b1031e20e81e280eb110417180c70aa20a1c3294023804601d41ff40bf9bc602fc2a840db8f7e036a086c6290a9d005600a901681b73ebc0b640c390b6067205fcde314e102ee0d087d4814b180c1c44015802a0dbc0a340739c1a099a010c2e304da1d1414680210085005600a80a5028e204c03940a5828e00540d2807280f3008c06d80758cae1b7a039c147002a110417184270f762534771867b02de1a9435488971e261ebc16082c70dce07e432b821d004610344868f6f002e391411781150afa252428f829880c31a344fa4035880e05e4543401580c2029403a8147017e0054039842707e202bc7178e5d12c20c247388fb2802b029405f807300c2051c21385a9006a02ec490801500920c34184844300f2101c173845b0712180c04183010a1d02fe0a3842710c2051c22b8061011a01d2052c075092e0292046c49709be23bc3138eae80f3110c1f8901307de116a03ac14700c201d4061806100ea01e4325808d118a066a046c06100ea01e40a3864b184233cc462858b011a0434521408d87e2023203ccc63028101d603081ad1c1e011c05f807500f2240a061c92d07e2030a086c54902aa2892083c42710c101860a3842700c22182069c68f0fb902c64668da8807f074401f40a58a36145c3668eb68127130c2df4061828e0fa4049827d08ae0f7403080a50efa125c2c086cd0aa902960a383e307ba109c0d680a50162034c2c1852d150e098a069c1ad0162383c2d486990b42043472180d280c3109c4aa8463039e018405882cd03ae00bc067830880c325542138151019e0184477826b020e0a4a049c14707ba115c1f183e901260a8c13e8d7b1bca1b341268cf7053a3322151c78b1bc621f214ec29b094a125c6398cea84fb15d413e429999be32141d48c20852b0b8c2138fb51ba5008656180208527014c2418280852317241cb428f8b06098a143c5130fb10a1639087170f7e2cca140cf91061909f62d48b2484cf378c7f88fbb05220a4c48542659f9a1c8a131cb1b081909867f386ca84bf13342608c32828f051c12cc56915d9051e0a3901683e70cfc1a38a24828f051c0c9c5a906d5051e0f981930b1a051c19f82578ad227aa0f9c24903e5064e0c985a906d6095619f89b684a70cfc551424d8a462c142b5898a8497137c26c85ff091908ce17183b0844f10dc5394193844e405a0a9c42f02a62a1c0c98232847b0cfc4bb41f3867e07ca11ac5691525089e2d486db044e35ec1b58cfd0a4608d20ecc1d903a2006211bc6db1a1908d619f8a9c844f35ec2d486db044e33f2110cc63044108a6347868d155d089e2918ae6844b241413c88fe84430d5c1de421d8cbe1974010420f94ba252c26e41f985c60c220f9c569154507a607981e883db14442a841e9820600ba0eec525116906be2088b18834307240d7415381e6054a049c42f0af614b4049822f020606820ebc403048e2a1a0eac5691405071e7dd82930dad06be0df8018833b2a1c206419986120c342fd8f8e82fb25447ef41538206006203ec95b00fa06ac0a9817d035e03161f486d9018905f60ce8a8082a706ac3f58199035601f44ad815304922bc4508817d139e10dc0e3867b168e2c541e48ada838f273c21b895b05c62c1c070813711660f3432b879d10aa2b1a0bec59d200210bc6bd822f158e05f40bd85a2836f0f2450d415382a62bc20ccc19912b506ce1a983c7143906be5278343150106ae0b38b0e834b109c7fb816f85c605ba0d1c599028d067e1d686850d5d)))) (q (q (ReplayFast.packedGroup 6 0x64c5078ac50b16373c2af87bd0f8601f438f874900620a2c5258ff71545025e0c98569018e2b142c580971399031e0389016812f294c807408d84420832038c00d032602347f1866b0b9601c41f482450ad22b1457a809680e300340468fe3032608142e5866b016a082c2b48ac515ea1a3c2af8d5716160f1c0e58070811b003409780c70ad227340ca80d307d202d4222808c81a711cc0bd80d2818f157c0b340318d1e108412e83cf00620db4285835107be18ba05ec3df0c5e0fec21f409794961a3c12e8d3a80d711141c3400d801a0962018c41904ba02f2006c031001a031a018c28713c600360c98031001a01ac1a28281044e26d43ae406b82720036018800d00d6169421b8e0b024a1ef438f8241022e058c0b0809b016d01ae0068143006204d42a0828703ce064c0a48e0b066e1f243b08341035e01ac33581550166025c4f589fb0262067204bc68d0ace327c61380970dee06d20aac9d30f76275a035c1bf039607244eb89e500d6093a0a4c341066e275412880e88063064c1438031141611242b48abc824b10dc0924135832604d42af84490ad22b020a2c25312b104d61438a0c824b382c32c87bd0d361c7c1df8134806300c412c40df879e0db2018c031050e278c063c0c70eba1efc0c98a631f5229fa063c437029100c61a280c70062064c2248280818f00c409c40bd87862c5a018c00d001f07fc1fe84f7031a08b407f812503ca0214018400d817a003c1438193001a037c0c9815504521fe411a400d817a003c00681a30b4a04c42c681170326031c0a28229156a2a4c363843d0f61068e00781ac828b169455780e9028a21ca06fc9f1156a280a05ec9c5001f003c05e81d50b4a003408b843704821c7c3ad81a301be064c539891a801f075405e85a5001a045c21b82410e3e003a0eac1d5050e278a0eac0df02730a1c1a289ae81bf003406f85a5022e10dc120871f0eb604c409c814994e6064c2b48a5e827310dc19b8a7301d1037e14380df027215a44f04139850e15a419b89ea81bf04c400640bd801a045c0c980bd0272169421b82410e3e1d6c06f8413068a21b41e688f282730a1c05e8997068a23b205ec00d022e02f42d2843704821c7c20b813881bf29cc4d340bd801a0a1c4cb8131066e2662006c287032600340ea824d0b1a095c06f89df123a29ac52d85a50a4602f206fc287001a075412682570222064c13285a504e6037c8068c4703ba148c0a48aad017202bc51a827504d509ce014893e84cb00a4500425783aa29bc12681d5001a095c2d28155201a1494572869904e5095e0ea81ac849b27140eac1d5049a0a1c1a281a313c509360068925001a0934133834106623b8c48b827f0d420a2426d893c849b064c49a41d583aa0d144d841d5801a23e20d6c28703a9003612c81ad03f204bc0068a7f14421c5438f8d750ab2159c0d38a81133e29d2006c1ad001a07e409784370ad22c141e6839e825f064c2b48ac4801b0034033c56914fd00360d681f9049a079c006812f066e2a8a006c58d09d610dc2d28143144215642b387150e2e1c7c3ae8789066e35d412081af0b5a019c293877b0e021c3c006424d83262b142ac856715761a6456341ad850e06b211cc2d907d502f605e85ac803b004c00e8def0225064e1b081930abe00520b6c7bd0f8e1c7c376816c800b1c5c002416d847e001638f8213048205b4002412387ce0d5c14483250f0609bc00c81230499064e0c981ce846b08d40d185691359064e7f58192845f3b2c1178296846b15a4536422f8c6a155202fc59f0816017a02cc059045503462ed80d0840b15a40cac57315f503be1ac81951fda03bc07b806b0342026c1024015802a39c40e74223814e08ba110c087041506b62b48a0e82ab15a44a0414588460a12018c59f006203fc13241358e7635d200ac01501d205140d685a5087a08844f389cf11b216340aa84150269088607481ad002a051412c81f9082a10f42d285690ae62bec09c871f048208e46ba41f98ad227320d6c28714220a1c07485a90db6281421a8e0d13fa0f240d6414583f205141108af0828b05140e741f986f2073a00ac01500f907ae08080dc81d30a0c0f58e71050e07ac12b85a50b1608d421b8417027215a438f8d750482157c0fc841703ce26cc4418a9f000a047c38b80e9151507e62af8569153e05140fc892b068a295a09ac1390ad21c7c6ba8241000a1c5c38e875d0f9204d44df400580ce00141114015802a099a149c68706bd0a3634689b8850f114417d828681ab39ac22882ed01aa35e43bf4287839e14dc13940519b2e3fb407b80ef00a10a0e2b48a84850315a449942738abe01f212fc55f03f10916214869e82d7029c101816a830f3ea4349818706e10796092815d84e2057200bc245185634dc1568d1a8027005c00981e4848b091415082b9185d09166a0829f18850156122825f00a9091625d84c7099230d20facc2503ea322210ccc3f096a30ea0bccaf304322aa20a6c1e7029903ee0d0855680bb02cc303405180a215ec23182450802049c07d805d02f107060598d90829b15940a6412f826226a2094c1c1014e04ba07ac2e30cfa10bc0b880fd045603d40c6812884e304ac00c426d826217820e0c2fb08fe100c0dd81c100a200ac09242518262268a127c13101e904be23f812f0376) (q (ReplayFast.packedGroup 6 0x73c255815b033500fe32580350016191470c87670932392c29a81570a1e024201ac3e507ce3f4c006400b8016072410081bf0271002e01a800b00e205940b180f901fa04ac00c80890a5a16840f6403580e202d4059822306b214b42a9864b006a01740eb8040806b02d4059807104460d6404d87ad007e029c29680351ff20fec117840106160c3c12d815906521b74059800d163e053c0ca818d025e009c1e180f0801701c40f58fc50136029c059822301f617342ed835d016206847fc8083001502c60388fc5044603ec29780b101360d74098800f020e055a07dc1eb024a3f1405381eb0202172407d848b0e4503ee7e280a7016602c42e4827b0136040400784e300e215ec07d8157084e0c24203840308b604c6100816a81f7127c07d862d0a29049610e810102ce1422058c10102ca01c40808161025604c409280b108560ffc27180b5014e088c0b488bb1f9a141c2bd89db1a32240417f8445001904960388197031e088c09241698202142406e81679e722c8a04bc4d511a101067818683040608040f38cb9193a321c0b4866b19fe14ec0204027804e27dc0bc8935012e059c559409783b216d404b4179804e266c4fb4027804e05e40ecc6d9012d05e60bc8a63012e05dc4de8b3500522afa0bcc7eb012d003600681788023003400841d7801a2d6a0eac00d0ef1073e00689748373003424d41b5801a2b3a0d7c00d15f106b60068a128353003457141a3801a2bca0cfc00d132906760068986833700345264195801a29420c9c00d155106460068b08831b00345864189801a2bfa0c3c00d157105de0068ac91f2a05da0b3c24902cd009e013817782ee061c5594027958a2acc0bb8437004e26f455989bb1276060c1df817b12f611e40934187801a2b2421b859d0a6a298c56289bb07920cdc0f88aab03f62a220bbcab3126a0d1453183471456009c3b18167867e2a22013cab3086e2aac1e489bb1589001e003802682bf16746cb80ba80d31ab4034415d8d5219da0abc00d024e2bbc006823082a70b84594414f801a27420a5c0b50c95049e093814b079a10444e782111b5e1ef43e4874b0ec21b445088d8d1f323a2456d815f154e069c1a983170c25052e093813d1b5e156c3de874b0296363456c8e890d460e620a5c3cd027a36bc3e487610da2051e2ad8a0e827b156c4e64127824e2b1a002c4370b32105436881d7000a1d6a093c55b1589030e366814701050186347806081773c5403540a3814613fc6a986b91add028e34586b309fe1afc6aa40759096099a013c02719fd01ae00689750cd608da013c6b50001008600f814f002a01f4217802105c611047fb8839051e0a5407981a100e9008600f8f95001a01ac010803b0cd625d400a807d0d5a007c2228947029e35ec21782170bae0efc01380c3004a02ea013c00d0392009c0518207095605ec5238a31145216547e0403b801a19ac4ba803a80d701ac00f404b99f2055c6134021801a007c00a807d088a19ac4ba8387107200ec47180211bc900ee0068b5b0c9633fa013c49d0146083a010c42f0af614b40a9828e803f3c540a2800d024e250a00ac01f1f2a005200fc0150232012c2ad801f0041008e2ad8958803f150410b842f004e05c4119801f004500560a5804b08523fdc00a8155027a0d0c0ad40158096052c2a0803b0029056e006855b149105560068a8282970dac025c04b01aa052c8008a88829703547ca814b067e035402590011565052e06a90010096156c49940d5801a156c586408b801a022a068c00d12ad025e0068ac88097025c068806f0096099a068c00d01a2003404b8361042e36347448451037604f40a280990852052c02580d50936172c206885b0d4634120a5c00d0672012c5334145801a21da04bc0970ab6051209ec00d0ab6255a093c00d08a61b6c4be4097812e3e5408cc55b15d9025e006809701a3156c5504097801a0274509800d0372046436d8445027a10a41b08541042e20e4093859f1bae3b746558097031a10340688530824f003409387bd0e3e08ec2ad8ad6827b35ec09387bd0e3e08ec41c812f801a2b72093c00d1b9e3ea42ca8b02813b00344ae4091801a0f12034c1d90aa500c645c88f88047010c771867b012100864ac834514fd00562138ee30cf6005444b8023006208ca00ac2e3084e11144a68ee30cf604f444b84e500420c9c034896b0cbe0272006c575001a005412f400d801a066a048c031012103a62ad8990802b073c093826d024e02d4097814b01d2005421e85e1022e169412087210e2e1f7c0b2401582960a1c2af801513ed052e093812f016a16340b280d9035104a60e28206824f00347e981270ae604a42228db915761694097858d0ad22a5c21e8daf0f7a1f1c38f86ed048206240a4c117101104a6094855f002a2aea002c0050eb904a62b4844915c1049e2b9800d0252109c222845b141200347358e89024e06ec100813980560592094c57302520a1c4f9855f002904a62b9812913fe04e44f441298252003209cc43514e636647fe413582b606340388270817714b405d412f83f2003407e842f045606340b886dd024b01c40ae40f18836061a069c5911f91031e13e8678802b0d8400a409782ee0a4a038c0f10321019e227814a8063101c0cf400d80ce031c00680970852087c2b48071050e) (ReplayFast.packedGroup 6 0x1b6c1f483e5004e1a3c20e835308720efc0d68213001605540ea803480d71b4c222805080cb002c0aa40518326003c028802707ce0032028c1a3006e04bc00783bf06a6063450e8337029e01040aa4005801e00141f383e900d50016002800f006e3be47dd80510356143c039405181a200dc0e38005806e003c002812f1f3206b421d827f077e027402886a106d60f94013835307361d343a387bf00c9027601b800f025e3e640d6843b089e09fc1df83e707d2009c36d83530da61a841cd874d0f7e029a032c037025e009c1a9841d0d1e36bc04e80f5029d01460ae8f4f1d96113c3698e070aae1b6c22c832307ca0a3a002c27f0356014400783bf006e04bc35180050236068c3a683e50f7e0332028c037025e069c0d882430359003e0328145002a003c0a78599014a009c03281a3082e00dc097843300a2263c5aa8a9b0eba0be406d815480a301940d18037079204ba007c0a5004e01940d181e7043e03bc02881ab001e06b2052c0650346105c01b812f08660d4c1e080a5029e01040aa80a70f7a1f0c3a4833703263e640d682130e220fd4349818c808300dc09780fd085e08ac020818c814b068c1b0821f0b32049c29b83f30359019601b812f088a175c0a7842300ca00546de8db9004e0d4c6d7868f078e25e43e1817b0e92029404e4065888a175c0a782110b32108c01b812f028636e401383531b5e1a3c3e187c70f921d243768fe500ca096c03e83f1035a10ec80582770eae055406c82df1d8d019622285d7029e36e40138daf0f7a1d2c01b812f00ca035421c819281ab00dc09786a306a60f1c4bc839d02f61cea032c037025e11142eb814f138e009c1a983c70b6625e40d6817b0ac208340c480af00c9033601380a79f52063201bc0a7006e067c0668839029d03360668027156a0632066c037011600540cf811f03560334068c0050345033601b8f45033d02c601b819e81531d7438b8a210319029e36d8e0d01aa06aa052c3e90f5102860548f5e8093037405a804902c5001e3358006813b06540ea80de8137038407189b0807310ac18680390611026604c84c9098e12bc61e40998432133425b8d6a812315ec2d7408d9a9a35442798c5e8113192c02a4083800a2c2a03ace6b024203aa038c127045101be2be85ae808f3fd42d740378ae20632016c02d0022060c5824031960a00b42b88010805b00c40c8802d1fe6009a018c06f005a009c573811f15aa10cc1e489bb160900b61b0802d03222b9c0388361008e00c401b40719f2a272a023c02d15ce009c1e38ad500de01c40c84031805a2b9c1ef8046805b009c0c88031005a3c544e54031806201be583855b160900de56a81b3160900c60c88453002a057c4e5833f153a113c8088031141500b6013821f024e13f421884372022282a002c0370b4e01bc0f3800f000a164c20a8f9f0f7a1f1c38f86ed0e82052453d400580de079c01b802d001e10542a0812706c2169c21b8599000a05b406b83bf07a6363c56c8a4b0d160d5c091860915460cdc53f406f8aca03a202ec55b15f500de4cd8146805b3c5406a400f801e04f2011c43713762732007c0d5004603a47dc8027001e172c335855b0d1e0f345828a7f15ea02946ab850b06820f845254023a00200dc0084015802a2514011893d079210cc02e4023805a241c74481c311d6404c0414015813a1b6403780270d1e008c47583d1005a241c00a88f90302166403a8fc1127901d603780270d1e008c475802d120e005447c8181088602743f28b8107561174213892501ca01d2011c02d120e0fc4011895a80eb2cd44a9402d813a022403a802d156a2562044c945086e00b41b080bb09fa23e2041c56512b501d67ca88f880e31b64706402d804e00b40378944805b10dc013809d005a23e480088eb07aa0172037c09d00cf10947d0405d93762562016c02d006310dc27e402d8b32108c013802d0e2e1efc13b83b31b1e1b2406c82f902f61a2c32b89251a560c44497833b122d00b6013843708a6017410f87210eba1b444ac83bf00ce08fc12081a7022e00c474383d31276245c0bd802d00e9019e2d3807d00633834018893c80bb1664211809d0db225141f9802700de1c843ae898f0da224f41df83d307aa0d5c48b88eb0c5e256c2d3806704ce01744ac406f8f7e3e744ac405d956a009c04e86d9128a24ec21b89bb02f60efc1e983c9122e00b449e404982b20232023c0a1004d01060bd80d2807f166c0be85b88077166c7ef402f83ee282a00dc9b10cb2272a00ac44305f60054037809c802b110c00a8463048e0fc42148143005e07a4115803b10ae006c72f403b802a00bc221846303d20542017c06f005e0ce40aa402f92aa01bc09f8192803701240238b36802b1c4c03e8015007e1f943cc802f008210a404c83f9003608aa017c4430852116c2148443007e00ec389807d002a35ec008806f005e15740684041807e1c4c03e801508860784231403b848e00ea01fc44308c6074c389807d002a0734066801100de053201dc2630455006e22189550036118a017c10901e6110c081802f028601f400a814d002100d617084e6801700d4005803b01660fa40ab817101fa10bc09a822a807700d47e9803b1df2003458f80911f76143a01dc035007e02d401d403f807e23140ca403f806a002c01f85fd0c02))) (q (q (ReplayFast.packedGroup 6 0x31c0184003801a000c67e400d8c8217f42fd85ff00060034002801f002a00a432085fb0bfe001401d80b300e500a632085fd0bfe000c02d800d0d7e00a200fc0370db200ec00f80bf00622bb44e68415067e239455187170ec61d744c78ad8806f00ec36c803702be01ce05d8010806f050c0888031013600dc35f8c608053352c0148c3080b7016c6b24045812a00a40548cdc801b180400182d30bfe011465b82c90bf6190414d808d001a35846198d3f08da0bdc392872d0f1e1be43308d630a2631fc10a8f7d0c42023c6b38edf00e500360068c330152356a046c64105a6000c0148c2080b700a4620400d98420274675400987ce049a001c641012619042ff800d00060b4c05340038c8217fc00680030596029a001c64101aa00c406386010bf617fc00680030bfe17ec004400399c6331c00a82d502b20a6c66e8cb318ce188c18c805b0006027a006c64101aa00c40638015001a02cc046400d8c82035401885ff0bf617f405880c7002a30e461b84f51822058c067800d011b02ec062400d811a0032053cc1d014e337206ac5ff000a17ec01d406589b2017c2ff8064811b3f741f38fd503c5019e51c855b146d011665b8b13008a30ca01bc08d00ce00da068ca6f0cb200c2066cf4b1902059204bc09701c5031602c8010815f005411e8980815b21441ca4095983e026460e400180021ae4099404b87ce001a01ec095049201e474481bb1b1a1fcc735803d015a09bc006866b009501e60a181f300f102560028249012a03140578a5906862892057c339067a287a04ac7eb0009010e57683471495009605c8007800a039c0688007004a03341018095190e0254507853b0a7233fc5b28ce0800f001410080df016a0094066820100fa010c0008e89000e0f6c35189fc8087080474480b5015e03340028201040601bc2da80910d9a035c28c804311f9009606680050402192c05a84d30122154403e85451252388c1ed8d8d00c2009464f40cd800a03547288c810c96038c00280d51ca2320404bc0cd012e337a071cce1012633ca06ac0b5002a035405a80e3023201f206ac3bf000a03540728e51086e16bc2c4802d153503964e283471349038e002820101bf03b42d740db81b6029404c8d6481b735740498d6c81af276c74183ea812b02544ee40d582be001203cca3b00f20052068c2011d1100a62618028819b130401440c78a4200a205fc56d005102ee2bb80288163132401440a9896e00a2053c4b3005102962578028813b12b40144099895200a204bc4c70051025631d8028812712ec014408f8ade00a2045c2551389022672485ae810716bc00240818b36001203cc347067a2a52039c1ef0562024c656405580aa1384014406d811200a2035c08315d9019e27a886680cb025c24680ff02c9017e26f8099005100de0468c5b09e23172014c02900be019c01b89c900ca06740c181ae80cb00147f9805f80ba19ac55b8d0c80bb1b640024037806e00a60148ae4806f3e540024029806e00a4229817e806f00a40028a99086a0cdc19d841714ea290c7dc89c900ba014413481b715a100a6014803705de36c2014c029006201667288004805300dc1a08a430c3e165402c80291391016600280590b3a01e41f9817680b30924504403794ea0924002845300b227240af8a09006e262202cc24900b2282202ec4fd1575016602e805f082a21b445c83bf00b1017e3ae87bf04f22bea02ec05d0eba1efc55b8d8e80bb089c013405980da2b42028c3d9027500b6070802c806f10dc1ea89bb15f500962a38cee80431ab40e58046803f3ee400f400f801e0e9c0408021006e05742388024806f02043f980bf02ea076a012c037074e02042278021049239b46f481db004a21a4028816300b2001408585af02a2166c00885cb146607d202cc025085a017c087805880a3113c01b8021074e020412481db10d2086c0128de902e639b40078e031eda0c8470387d70a9a137c0288165022639440634051889e10346ce842d000a39442e58011022207d40a88a32806f00dc020c0e7000900de01083a707d900d649b894111ea06144984021801e0e9c04080211bd639546f18eb70ce900861008e03001e2b341d3808104fe0574771867b052e1a842a683e907ce026472681a9030e136c0da400f9c060e9c00783131bc610142708ee30f360014728824900261232007ce030042137c007805d15f900861d38201058e249c0ef899b13f1003e70183a7094a02641638094801b1a3c013400b80fe078c52a40058162001400a800f00160f941f48195001a00841a18154801b00dc097800f00160f940138353077e053c50e818c8017001400a800f077e00dc09781a30866022c01380bb08221154054814e800b00dc097800d004e0d4c01a814f0846084400580050082023c0d6844f08760cac16f8a228083003c0c98065006e04bc0068027006a053c211821102a5003600783e50db60f9c00586d5001900d60078035004e0f9c1f28379032a068c1a08154806b063400783bf00a2010401a405180a2002c07a83d7006b1a4c2c8841d006e04bc1a98361001e0efc1f48fe303aa06e4130400b8cf6064c007800b0d9a00d401383e707ca003201ac00f006a0fa40d1833700c900d61b0800f006e06541f5833506de0552005c06b133600dc0978193001e) (ReplayFast.packedGroup 5 0x1a84013800f09b627f4064850a801f0104041808100120114013800b011e05ec1df8aed01a62b2a005c041010602040048065000201547a3802501ba1e94049816300be01fc00c8045001e06f411c4009804a037403281630002017c02a87a5013a024c0898e471e8e0454005400180ca0094049816301ba0004047804f0012078c03f8059049500260018065004a000400f8127008200e2001c0a70049000603280250126058c02280dd0082021c007807b001204a404180590002072c0df809d000606842c4802b07d600a4050866b0536004c11480d1188a34ec6b48d451922018c2fc81d0802719ac02283bf004a037406c801300c203240234013808a0efc01280dd01b2004c064801b1a05004e507802f1ad214e4648400980de00240098dff1d8a19c2009c04500920f6c04f8009004a03740328163010e020c040803b00b6004c00e8a55049618042e1404980120194022800f004a037402083eb14ca04b4093806700e212aa004c045008202740048038808f1a3c14640458092009201dc065156100e6035855b15e100de1f08ffa804b009402c80cc804b025c0128094802f005c0334035890a244c04b4003806a125c00140358006009631480728007000404880830a9e02045c4800301563d1c01a802900a627b40a883cb1249000e01b80251342000c02584d900d90096048854f01360d6400080c3004a021426c4037832e02442a881fd006a136402240358bfe0222012c073006e0432003c433023900060418081000e00e400080570131001e041800100ae015410181fd008e3bd432640018106020401a8039004a00d40038ef50001009601a80070412020c040803b0072009426b80db0d7e01da01cc2910f9602e403940258a9a028a003c083010200ec003802505a6025a01ac083010202942428acd014a020c6fb80290c0a045404084851e8e08341df820703960714048809d0c72133c2a785cb0d421d9c01c83e902a2066401a8e2d081e1b0c3d987b70f7e1d844368224814b020c0408055013317ec14888ef0c85015e02b8df681270374067816280ef01dc052809280ef352c04c8d4e800b01dc002403f807e0012023c04700090226044800481230244002406f80de0012053c0cb0009027e8008004813b3c54002409b8b6a0012049c0931a91025604a8ceb0132337a04ac0a501263372032c065000a394405a80cd012d023e10482070166001a046c5b9000901ce32580030c850196059814a80b70a443e5404d85b2378c02f4029809a00a201dc6051c79008601080bd020900de32580031b8d00a60298164803f059407b8163040e02dc03f8064801b)) (q (ReplayFast.packedGroup 4 0x2bb2000c001001a016410f8013005a000c627400d8002087c020800d002600440198eb50cf600aa008c967001b029c014800d011a169c21182130062165c00a8019189e314438e84ef0a562bd2006c0590b95000602c8041000200c4012871d0f92108c7cf8aec800310dc00e8001005200440064001803a10dc0008011806a0b8c10f8031003e0f34013801b0f390006008843708a616641f98027154600bc1b9811f000100be0188a910792007a00ec01d014e00a200ec01d086e1d7c08b879d001b007439784530b320fcc006802f00a2009a00ec71f0e2a0074018400d952200445654003801a000a01cc0430005000600080ae806f022c001402d805a000a019c001007d00be0f98002805705040014029800201f2012c4750005007e09b8002803b2394001401b8002215200cc18b0005005e1a28002802b0384001401380020442008c33f0005003e01e800280130924004400b80662d5454d875d0d16195c06c8717111e0c42004c07900070054000c09b000601740008059002215c4035400180ca058c01280dd0002017c02a87a5013a024c0488041010602047a38e470012002c00781c100d2171c0388127002d003e020808301020024032800100aa3d1c2c4802501ba1e9403a805f008a0efc06c83eb204e013413f80371c0e) (ReplayFast.packedGroup 3 0x1800f0001000e00180c4800301040008a05013a00044ce8003018a0004002814700510016000802100b200c44fe801508660f2429f4003808200040058005141e0024001899d000e085c2168b83002e0d5c0d2823313c500260008005141e000c0608026800f000450280070a1500160028249005500160058005001a27340038009006e1d8c285400d801600144e2400b82de002c056801714fd002e0058a61004d002e00580ad0071002e1ea80ad084616640288ad90866002c50c400180020034014809d0279003600680110f76142a008c09d008227141e4809d0082008c4e2400d813a010401b40038ae2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25586 : (runProg 6 (evenMask 217) (s25586,get4 s25586 0) p25586).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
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
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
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
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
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
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4393 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6337 := (m.poolC false [15, 57] [12] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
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
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  intro h16 h24 h44 h56 h60 h62 h64 h80 h103 h104 h106 h120 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u108 := (R u44 Z2242 44)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u103 Z2422 103) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s25586 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4070,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z599,Z5259,Z599,Z599⟩,⟨(R u93 Z1489 93),(R Z6618 u104 104),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u113 Z2552 113)⟩,⟨⟨(R u65 Z128 65),Z4388,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z957,(R (R Z5495 u56 56) u120 120),Z957,Z957⟩,⟨Z1751,(R (R Z7188 u16 16) u80 80),Z1751,Z1751⟩,(R u113 Z2927 113)⟩,⟨⟨Z289,Z4774,Z289,Z289⟩,⟨Z1131,(R Z5796 u106 106),Z1131,Z1131⟩,⟨Z1969,(R (R Z7477 u16 16) u80 80),Z1969,Z1969⟩,Z3382⟩,⟨⟨Z471,(R (R Z5008 u56 56) u120 120),Z471,Z471⟩,⟨Z1354,Z6238,Z1354,Z1354⟩,(R u109 Z2322 109),Z3733⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4138,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z688,Z5330,Z688,Z688⟩,⟨(R u62 (R u29 Z1509 29) 62),(R (R (R Z6785 u16 16) u80 80) u104 104),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,(R u49 Z2590 49)⟩,⟨⟨Z175,Z4491,Z175,Z175⟩,⟨Z993,(R Z5567 u106 106),Z993,Z993⟩,⟨(R u103 Z1809 103),(R (R Z7305 u16 16) u80 80),(R u103 Z1809 103),(R u103 Z1809 103)⟩,Z2999⟩,⟨⟨Z328,Z4804,Z328,Z328⟩,⟨Z1186,Z5994,Z1186,Z1186⟩,⟨Z2043,Z7512,Z2043,Z2043⟩,Z3462⟩,⟨⟨(R Z509 u106 106),Z5079,(R Z509 u106 106),(R Z509 u106 106)⟩,⟨Z1385,(R (R Z6330 u16 16) u80 80),Z1385,Z1385⟩,(R (R Z2381 u106 106) u126 126),Z3816⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4231,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z748 u16 16),Z5376,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1581 93),(R Z6860 u104 104),(R u93 Z1581 93),(R u93 Z1581 93)⟩,Z2670⟩,⟨⟨Z191,(R Z4596 u106 106),Z191,Z191⟩,⟨Z1017,(R Z5632 u106 106),Z1017,Z1017⟩,⟨(R u44 Z1832 44),(R (R Z7409 u16 16) u80 80),(R u44 Z1832 44),(R u44 Z1832 44)⟩,(R u60 (R u44 Z3072 44) 60)⟩,⟨⟨Z347,(R Z4852 u106 106),Z347,Z347⟩,⟨(R u24 Z1212 24),(R Z6070 u104 104),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z2189,Z7620,Z2189,Z2189⟩,Z3550⟩,⟨⟨Z543,(R (R Z5134 u56 56) u120 120),Z543,Z543⟩,⟨Z1414,Z6410,Z1414,Z1414⟩,(R u49 Z2495 49),Z3875⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4319,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z905,Z5438,Z905,Z905⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z7013 u104 104),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,(R (R Z2781 u120 120) u126 126)⟩,⟨⟨Z262,Z4735,Z262,Z262⟩,⟨(R u29 Z1044 29),(R Z5710 u106 106),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R (R Z1870 u104 104) u108 108),(R (R Z7447 u16 16) u80 80),(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,Z3319⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z4927,(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1307,Z6154,Z1307,Z1307⟩,⟨(R u60 (R u44 Z2250 44) 60),(R Z7743 u104 104),(R u60 (R u44 Z2250 44) 60),(R u60 (R u44 Z2250 44) 60)⟩,Z3619⟩,⟨⟨Z562,(R Z5215 u106 106),Z562,Z562⟩,⟨Z1447,Z6546,Z1447,Z1447⟩,(R u113 Z2518 113),Z3998⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4088,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z614 u80 80) u108 108),(R (R Z5273 u56 56) u120 120),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u93 Z1494 93),Z6674,(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u113 Z2556 113)⟩,⟨⟨Z150,(R (R Z4406 u56 56) u120 120),Z150,Z150⟩,⟨Z967,(R (R Z5517 u56 56) u120 120),Z967,Z967⟩,⟨Z1761,(R (R Z7197 u16 16) u80 80),Z1761,Z1761⟩,(R Z2942 u125 125)⟩,⟨⟨Z293,Z4784,Z293,Z293⟩,⟨(R Z1142 u88 88),(R (R Z5807 u56 56) u120 120),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R Z1973 u104 104),(R (R Z7484 u16 16) u80 80),(R Z1973 u104 104),(R Z1973 u104 104)⟩,Z3408⟩,⟨⟨Z481,(R (R Z5017 u56 56) u120 120),Z481,Z481⟩,⟨Z1358,(R Z6262 u104 104),Z1358,Z1358⟩,Z2329,Z3759⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4167,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z714,Z5347,Z714,Z714⟩,⟨(R u93 Z1529 93),(R (R Z6791 u16 16) u80 80),(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R u113 Z2604 113)⟩,⟨⟨Z179,(R Z4527 u106 106),Z179,Z179⟩,⟨Z997,(R (R Z5577 u56 56) u120 120),Z997,Z997⟩,⟨(R u44 Z1820 44),Z7311,(R u44 Z1820 44),(R u44 Z1820 44)⟩,(R u127 Z3042 127)⟩,⟨⟨Z332,Z4817,Z332,Z332⟩,⟨(R Z1195 u88 88),Z6014,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R (R Z2055 u39 39) u56 56),Z7522,(R (R Z2055 u39 39) u56 56),(R (R Z2055 u39 39) u56 56)⟩,Z3491⟩,⟨⟨Z518,Z5092,Z518,Z518⟩,⟨Z1395,(R (R Z6341 u16 16) u80 80),Z1395,Z1395⟩,Z2435,Z3823⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4254,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z774 u80 80) u111 111),(R Z5398 u106 106),(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨(R u93 Z1591 93),Z6918,(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R Z2678 u124 124)⟩,⟨⟨(R u1 Z195 1),(R Z4650 u106 106),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1024,(R (R Z5643 u56 56) u120 120),Z1024,Z1024⟩,⟨(R u44 Z1836 44),(R (R (R Z7415 u16 16) u80 80) u104 104),(R u44 Z1836 44),(R u44 Z1836 44)⟩,(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩,⟨⟨Z357,(R Z4861 u106 106),Z357,Z357⟩,⟨(R u24 Z1222 24),Z6090,(R u24 Z1222 24),(R u24 Z1222 24)⟩,⟨(R u44 Z2199 44),Z7688,(R u44 Z2199 44),(R u44 Z2199 44)⟩,Z3566⟩,⟨⟨Z547,(R (R Z5153 u56 56) u120 120),Z547,Z547⟩,⟨(R u60 Z1420 60),Z6430,(R u60 Z1420 60),(R u60 Z1420 60)⟩,(R u113 Z2506 113),Z3879⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4332,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z920,(R (R Z5450 u56 56) u120 120),Z920,Z920⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z7074 u16 16) u80 80) u104 104),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R Z2785 u126 126)⟩,⟨⟨Z269,Z4745,Z269,Z269⟩,⟨(R u93 Z1082 93),(R Z5732 u106 106),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u109 Z1917 109),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u109 Z1917 109),(R u109 Z1917 109)⟩,Z3326⟩,⟨⟨(R u1 Z408 1),Z4946,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1323,(R (R Z6174 u16 16) u80 80),Z1323,Z1323⟩,⟨(R u60 (R u44 Z2254 44) 60),Z7760,(R u60 (R u44 Z2254 44) 60),(R u60 (R u44 Z2254 44) 60)⟩,Z3635⟩,⟨⟨Z567,Z5225,Z567,Z567⟩,⟨Z1456,Z6562,Z1456,Z1456⟩,(R u49 Z2523 49),(R Z4023 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4106 u56 56) u120 120),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u45 (R u29 Z628 29) 45),(R (R Z5299 u56 56) u120 120),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1501 29),Z6721,(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u49 Z2576 49)⟩,⟨⟨Z163,(R Z4442 u106 106),Z163,Z163⟩,⟨Z983,(R (R Z5528 u56 56) u120 120),Z983,Z983⟩,⟨(R Z1787 u39 39),Z7284,(R Z1787 u39 39),(R Z1787 u39 39)⟩,(R u60 Z2962 60)⟩,⟨⟨Z297,Z4790,Z297,Z297⟩,⟨Z1146,Z5954,Z1146,Z1146⟩,⟨(R u103 Z2016 103),Z7490,(R u103 Z2016 103),(R u103 Z2016 103)⟩,Z3427⟩,⟨⟨Z491,(R (R (R Z5038 u56 56) u106 106) u120 120),Z491,Z491⟩,⟨Z1365,(R (R Z6294 u16 16) u80 80),Z1365,Z1365⟩,(R u62 (R u45 Z2335 45) 62),Z3793⟩⟩,⟨⟨⟨Z35,Z4202,Z35,Z35⟩,⟨(R Z721 u80 80),Z5358,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1553,(R Z6831 u104 104),Z1553,Z1553⟩,(R u113 Z2614 113)⟩,⟨⟨Z183,(R (R Z4539 u56 56) u120 120),Z183,Z183⟩,⟨(R u24 Z1001 24),Z5603,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1824,(R (R Z7400 u16 16) u80 80),Z1824,Z1824⟩,(R u60 Z3054 60)⟩,⟨⟨(R u103 Z336 103),Z4827,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R Z1199 u88 88),Z6034,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R Z2133 u106 106),Z7533,(R Z2133 u106 106),(R Z2133 u106 106)⟩,Z3498⟩,⟨⟨Z531,(R (R Z5098 u56 56) u120 120),Z531,Z531⟩,⟨Z1406,Z6362,Z1406,Z1406⟩,(R (R (R Z2484 u80 80) u108 108) u111 111),Z3854⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4276,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z5408 u56 56) u120 120),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u127 (R u93 Z1595 93) 127),(R (R Z6941 u16 16) u80 80),(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,(R u113 Z2708 113)⟩,⟨⟨(R u65 Z226 65),(R Z4656 u106 106),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1031,(R (R Z5668 u56 56) u120 120),Z1031,Z1031⟩,⟨Z1848,(R (R Z7434 u16 16) u80 80),Z1848,Z1848⟩,(R u127 Z3246 127)⟩,⟨⟨(R u24 Z365 24),(R Z4869 u106 106),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1254,Z6114,Z1254,Z1254⟩,⟨(R (R Z2237 u108 108) u111 111),(R Z7707 u104 104),(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,Z3589⟩,⟨⟨Z554,(R (R Z5183 u56 56) u120 120),Z554,Z554⟩,⟨(R u60 Z1429 60),Z6494,(R u60 Z1429 60),(R u60 Z1429 60)⟩,(R u113 Z2510 113),Z3983⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4343 u106 106),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z926,Z5464,Z926,Z926⟩,⟨(R u113 (R u65 Z1704 65) 113),Z7084,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R (R Z2810 u39 39) u56 56)⟩,⟨⟨Z276,Z4753,Z276,Z276⟩,⟨(R u24 Z1096 24),(R (R Z5739 u56 56) u120 120),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1936,(R (R Z7459 u16 16) u80 80),Z1936,Z1936⟩,Z3351⟩,⟨⟨(R u65 Z441 65),(R (R Z4962 u56 56) u120 120),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1333,Z6194,Z1333,Z1333⟩,(R u60 (R u44 Z2258 44) 60),Z3644⟩,⟨⟨(R u44 Z575 44),Z5236,(R u44 Z575 44),(R u44 Z575 44)⟩,⟨(R Z1465 u124 124),Z6582,(R Z1465 u124 124),(R Z1465 u124 124)⟩,(R u49 Z2528 49),(R (R Z4034 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4128,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u109 (R u93 Z660 93) 109),Z5317,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1505 29),(R (R Z6779 u16 16) u80 80),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u49 Z2586 49)⟩,⟨⟨Z167,(R (R Z4454 u56 56) u120 120),Z167,Z167⟩,⟨Z988,(R (R Z5547 u56 56) u120 120),Z988,Z988⟩,⟨(R u103 Z1797 103),(R (R Z7298 u16 16) u80 80),(R u103 Z1797 103),(R u103 Z1797 103)⟩,(R (R (R Z2995 u106 106) u124 124) u126 126)⟩,⟨⟨Z308,Z4799,Z308,Z308⟩,⟨(R u24 Z1154 24),Z5974,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R (R (R u103 Z2027 103) u104 104) u111 111),Z7497,(R (R (R u103 Z2027 103) u104 104) u111 111),(R (R (R u103 Z2027 103) u104 104) u111 111)⟩,Z3454⟩,⟨⟨Z502,Z5059,Z502,Z502⟩,⟨Z1381,(R (R Z6310 u16 16) u80 80),Z1381,Z1381⟩,(R u62 (R u45 Z2339 45) 62),Z3800⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4220,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z742,Z5367,Z742,Z742⟩,⟨(R u29 Z1564 29),Z6845,(R u29 Z1564 29),(R u29 Z1564 29)⟩,Z2628⟩,⟨⟨Z187,(R (R Z4576 u56 56) u120 120),Z187,Z187⟩,⟨Z1005,Z5612,Z1005,Z1005⟩,⟨Z1828,(R (R Z7405 u16 16) u80 80),Z1828,Z1828⟩,(R u60 (R u44 Z3062 44) 60)⟩,⟨⟨Z343,Z4839,Z343,Z343⟩,⟨(R u24 Z1204 24),Z6050,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R u44 Z2151 44),(R Z7556 u64 64),(R u44 Z2151 44),(R u44 Z2151 44)⟩,Z3506⟩,⟨⟨Z537,(R Z5120 u106 106),Z537,Z537⟩,⟨Z1410,Z6386,Z1410,Z1410⟩,(R u49 Z2491 49),Z3866⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4298 u56 56) u120 120),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z5427 u56 56) u120 120),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1645,Z6956,Z1645,Z1645⟩,(R u62 Z2754 62)⟩,⟨⟨Z247,(R (R Z4677 u56 56) u120 120),Z247,Z247⟩,⟨(R Z1038 u88 88),(R (R (R Z5689 u56 56) u106 106) u120 120),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R (R Z1866 u104 104) u108 108),(R (R Z7441 u16 16) u80 80),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,(R u127 Z3300 127)⟩,⟨⟨Z380,(R (R (R Z4885 u56 56) u106 106) u120 120),Z380,Z380⟩,⟨(R u93 Z1286 93),Z6134,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u44 Z2243 44),Z7730,(R u44 Z2243 44),(R u44 Z2243 44)⟩,Z3613⟩,⟨⟨Z558,Z5197,Z558,Z558⟩,⟨Z1441,Z6518,Z1441,Z1441⟩,(R u113 Z2514 113),Z3991⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4370,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z932,Z5475,Z932,Z932⟩,⟨Z1734,Z7092,Z1734,Z1734⟩,(R u103 Z2832 103)⟩,⟨⟨Z285,(R (R Z4764 u56 56) u120 120),Z285,Z285⟩,⟨(R u24 Z1111 24),(R Z5769 u106 106),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1946,(R (R (R Z7465 u16 16) u80 80) u104 104),Z1946,Z1946⟩,Z3357⟩,⟨⟨Z455,Z4986,Z455,Z455⟩,⟨Z1347,Z6218,Z1347,Z1347⟩,(R (R u45 Z2312 45) u61 61),Z3675⟩,⟨⟨(R u44 Z585 44),Z5248,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u93 Z1484 93),(R Z6598 u64 64),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u49 Z2532 49),Z4060⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4071,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z605,(R Z5261 u106 106),Z605,Z605⟩,⟨(R u93 Z1490 93),(R Z6622 u104 104),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u113 Z2553 113)⟩,⟨⟨(R u65 Z129 65),(R Z4393 u106 106),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z959,(R (R Z5499 u56 56) u120 120),Z959,Z959⟩,⟨Z1754,(R (R Z7192 u16 16) u80 80),Z1754,Z1754⟩,(R u113 Z2928 113)⟩,⟨⟨Z290,Z4775,Z290,Z290⟩,⟨Z1139,(R Z5797 u106 106),Z1139,Z1139⟩,⟨Z1970,(R (R Z7480 u16 16) u80 80),Z1970,Z1970⟩,Z3384⟩,⟨⟨Z472,(R Z5014 u106 106),Z472,Z472⟩,⟨Z1355,Z6242,Z1355,Z1355⟩,(R u109 Z2324 109),Z3739⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4146,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z694 u16 16),Z5335,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u62 (R u29 Z1510 29) 62),(R (R Z6787 u16 16) u80 80),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,(R u49 Z2591 49)⟩,⟨⟨Z176,(R (R Z4498 u56 56) u120 120),Z176,Z176⟩,⟨(R u24 Z994 24),(R (R (R Z5568 u56 56) u106 106) u120 120),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1815,Z7307,Z1815,Z1815⟩,(R u60 Z3009 60)⟩,⟨⟨Z329,Z4807,Z329,Z329⟩,⟨Z1187,(R Z5998 u104 104),Z1187,Z1187⟩,⟨Z2045,Z7513,Z2045,Z2045⟩,Z3467⟩,⟨⟨(R Z510 u106 106),Z5083,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1388,(R (R Z6334 u16 16) u80 80),Z1388,Z1388⟩,(R u45 Z2383 45),Z3817⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4238 u56 56) u120 120),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z771 u80 80),(R (R Z5378 u56 56) u120 120),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1582 93),Z6871,(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R (R Z2675 u120 120) u124 124)⟩,⟨⟨Z192,Z4599,Z192,Z192⟩,⟨Z1018,(R Z5633 u106 106),Z1018,Z1018⟩,⟨(R u44 Z1833 44),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u44 Z1833 44),(R u44 Z1833 44)⟩,(R (R u60 Z3074 60) u64 64)⟩,⟨⟨Z353,Z4854,Z353,Z353⟩,⟨(R u24 Z1213 24),Z6078,(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨(R u44 Z2191 44),(R Z7622 u64 64),(R u44 Z2191 44),(R u44 Z2191 44)⟩,Z3553⟩,⟨⟨Z544,Z5143,Z544,Z544⟩,⟨Z1415,Z6414,Z1415,Z1415⟩,(R u49 Z2497 49),Z3876⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4322,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z906,(R (R Z5439 u56 56) u120 120),Z906,Z906⟩,⟨(R (R Z1658 u80 80) u88 88),Z7054,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,(R (R Z2782 u120 120) u126 126)⟩,⟨⟨Z263,Z4736,Z263,Z263⟩,⟨(R u93 Z1070 93),Z5712,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u109 (R u103 Z1899 103) 109),(R (R Z7448 u16 16) u80 80),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,Z3320⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),(R (R Z4933 u56 56) u120 120),(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨Z1309,Z6158,Z1309,Z1309⟩,⟨(R u44 Z2251 44),(R Z7744 u104 104),(R u44 Z2251 44),(R u44 Z2251 44)⟩,Z3620⟩,⟨⟨Z563,(R (R Z5218 u56 56) u120 120),Z563,Z563⟩,⟨Z1450,Z6550,Z1450,Z1450⟩,(R u113 Z2519 113),Z4006⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4095 u106 106),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R (R Z616 u80 80) u108 108),(R (R Z5281 u56 56) u120 120),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u93 Z1496 93),Z6690,(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u113 Z2557 113)⟩,⟨⟨Z158,(R (R Z4408 u56 56) u120 120),Z158,Z158⟩,⟨Z968,(R Z5525 u106 106),Z968,Z968⟩,⟨(R Z1762 u106 106),(R (R Z7199 u16 16) u80 80),(R Z1762 u106 106),(R Z1762 u106 106)⟩,Z2946⟩,⟨⟨Z294,Z4785,Z294,Z294⟩,⟨(R Z1143 u88 88),(R (R (R Z5839 u56 56) u106 106) u120 120),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R Z1974 u104 104),(R (R Z7486 u16 16) u80 80),(R Z1974 u104 104),(R Z1974 u104 104)⟩,Z3417⟩,⟨⟨Z483,(R (R Z5025 u56 56) u120 120),Z483,Z483⟩,⟨Z1359,Z6270,Z1359,Z1359⟩,(R u62 (R u45 Z2332 45) 62),Z3763⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4174 u56 56) u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z718 u80 80),(R (R Z5348 u56 56) u120 120),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1531 93),Z6803,(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u113 Z2605 113)⟩,⟨⟨Z180,Z4531,Z180,Z180⟩,⟨Z998,(R (R Z5594 u56 56) u120 120),Z998,Z998⟩,⟨Z1821,Z7314,Z1821,Z1821⟩,(R u127 Z3043 127)⟩,⟨⟨(R u103 Z333 103),(R Z4819 u106 106),(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R Z1196 u88 88),Z6018,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u45 Z2084 45),Z7525,(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z3493⟩,⟨⟨Z519,Z5093,Z519,Z519⟩,⟨Z1396,(R (R Z6342 u16 16) u80 80),Z1396,Z1396⟩,(R u44 Z2440 44),Z3824⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4256,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z5399 u56 56) u106 106) u120 120),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u127 (R u93 Z1592 93) 127),(R (R Z6932 u16 16) u80 80),(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,(R (R Z2679 u120 120) u124 124)⟩,⟨⟨(R u1 Z200 1),(R Z4651 u106 106),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1025,(R (R Z5659 u56 56) u120 120),Z1025,Z1025⟩,⟨Z1837,(R (R Z7417 u16 16) u80 80),Z1837,Z1837⟩,(R u62 (R Z3183 u61 61) 62)⟩,⟨⟨(R u24 Z359 24),Z4862,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R (R u24 Z1224 24) u56 56),Z6094,(R (R u24 Z1224 24) u56 56),(R (R u24 Z1224 24) u56 56)⟩,⟨Z2209,(R Z7689 u104 104),Z2209,Z2209⟩,Z3572⟩,⟨⟨Z548,(R (R Z5161 u56 56) u120 120),Z548,Z548⟩,⟨Z1425,Z6434,Z1425,Z1425⟩,(R u113 Z2507 113),Z3881⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4334,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z921,Z5455,Z921,Z921⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z7077 u16 16) u80 80),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R (R Z2786 u120 120) u126 126)⟩,⟨⟨Z270,(R (R Z4747 u56 56) u120 120),Z270,Z270⟩,⟨(R u93 Z1088 93),(R Z5733 u106 106),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1924,(R (R (R Z7453 u16 16) u80 80) u104 104),Z1924,Z1924⟩,Z3328⟩,⟨⟨Z429,Z4947,Z429,Z429⟩,⟨Z1327,Z6178,Z1327,Z1327⟩,⟨(R u44 Z2255 44),(R Z7770 u104 104),(R u44 Z2255 44),(R u44 Z2255 44)⟩,Z3639⟩,⟨⟨(R u44 Z569 44),(R Z5228 u106 106),(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R Z1461 u124 124),(R Z6566 u64 64),(R Z1461 u124 124),(R Z1461 u124 124)⟩,(R u49 Z2524 49),(R Z4024 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4108 u56 56) u120 120),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u45 (R u29 Z634 29) 45),(R (R Z5303 u56 56) u120 120),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1502 29),Z6729,(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u49 Z2577 49)⟩,⟨⟨Z164,(R Z4443 u106 106),Z164,Z164⟩,⟨Z984,(R Z5535 u106 106),Z984,Z984⟩,⟨(R Z1788 u39 39),(R Z7291 u64 64),(R Z1788 u39 39),(R Z1788 u39 39)⟩,(R u62 Z2965 62)⟩,⟨⟨Z298,(R Z4792 u106 106),Z298,Z298⟩,⟨(R Z1147 u88 88),Z5958,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u103 Z2022 103),Z7491,(R u103 Z2022 103),(R u103 Z2022 103)⟩,Z3433⟩,⟨⟨Z496,(R (R Z5043 u56 56) u120 120),Z496,Z496⟩,⟨Z1368,(R (R Z6298 u16 16) u80 80),Z1368,Z1368⟩,(R u45 Z2336 45),Z3794⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4203,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z722,(R (R Z5359 u56 56) u120 120),Z722,Z722⟩,⟨(R u29 Z1554 29),(R Z6840 u104 104),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u113 Z2615 113)⟩,⟨⟨Z184,Z4553,Z184,Z184⟩,⟨(R u24 Z1002 24),(R (R Z5604 u56 56) u120 120),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1825,(R (R Z7401 u16 16) u80 80),Z1825,Z1825⟩,(R u60 (R u44 Z3055 44) 60)⟩,⟨⟨Z340,(R Z4831 u106 106),Z340,Z340⟩,⟨Z1200,Z6038,Z1200,Z1200⟩,⟨(R u44 Z2138 44),Z7537,(R u44 Z2138 44),(R u44 Z2138 44)⟩,Z3500⟩,⟨⟨Z533,(R Z5108 u106 106),Z533,Z533⟩,⟨Z1407,Z6366,Z1407,Z1407⟩,(R (R (R Z2485 u80 80) u104 104) u111 111),Z3859⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4280,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z5421,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1606,(R (R Z6943 u16 16) u80 80),Z1606,Z1606⟩,(R u113 Z2720 113)⟩,⟨⟨(R u65 Z227 65),(R (R (R Z4658 u56 56) u106 106) u120 120),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1035,Z5675,Z1035,Z1035⟩,⟨Z1854,(R (R (R Z7436 u16 16) u80 80) u104 104),Z1854,Z1854⟩,(R u127 (R (R Z3260 u111 111) u125 125) 127)⟩,⟨⟨Z366,(R (R Z4872 u56 56) u120 120),Z366,Z366⟩,⟨(R u29 Z1255 29),Z6118,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R (R Z2238 u108 108) u111 111),Z7720,(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,Z3593⟩,⟨⟨Z555,Z5194,Z555,Z555⟩,⟨(R u60 Z1431 60),Z6498,(R u60 Z1431 60),(R u60 Z1431 60)⟩,(R u113 Z2511 113),Z3986⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4348,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z927,(R Z5466 u106 106),Z927,Z927⟩,⟨(R u113 (R u65 Z1705 65) 113),Z7085,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R (R (R Z2812 u39 39) u56 56) u63 63)⟩,⟨⟨Z281,Z4755,Z281,Z281⟩,⟨(R u24 Z1106 24),(R (R Z5743 u56 56) u120 120),(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨Z1937,(R (R (R Z7462 u16 16) u80 80) u104 104),Z1937,Z1937⟩,Z3352⟩,⟨⟨(R u65 Z446 65),(R Z4972 u106 106),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1335,Z6198,Z1335,Z1335⟩,(R u60 (R u44 Z2259 44) 60),Z3645⟩,⟨⟨Z579,Z5237,Z579,Z579⟩,⟨(R u29 Z1473 29),Z6586,(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u49 Z2529 49),(R (R Z4036 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4130,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u109 (R u93 Z663 93) 109),Z5318,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1506 29),(R (R Z6780 u16 16) u80 80),(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u49 Z2587 49)⟩,⟨⟨Z172,Z4470,Z172,Z172⟩,⟨Z989,(R Z5552 u106 106),Z989,Z989⟩,⟨(R u103 Z1798 103),(R (R (R Z7299 u16 16) u80 80) u104 104),(R u103 Z1798 103),(R u103 Z1798 103)⟩,(R (R Z2996 u106 106) u124 124)⟩,⟨⟨Z321,Z4800,Z321,Z321⟩,⟨(R u24 Z1155 24),Z5978,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R (R (R u103 Z2028 103) u104 104) u111 111),Z7498,(R (R (R u103 Z2028 103) u104 104) u111 111),(R (R (R u103 Z2028 103) u104 104) u111 111)⟩,Z3456⟩,⟨⟨Z506,Z5068,Z506,Z506⟩,⟨Z1382,(R (R Z6314 u16 16) u80 80),Z1382,Z1382⟩,(R u109 Z2357 109),Z3810⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4226 u106 106),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z745 u16 16),(R (R Z5369 u56 56) u120 120),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1565 29),(R Z6848 u104 104),(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u60 Z2648 60)⟩,⟨⟨Z188,(R Z4593 u106 106),Z188,Z188⟩,⟨(R u24 Z1006 24),(R (R Z5613 u56 56) u120 120),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R u44 Z1829 44),(R (R Z7406 u16 16) u80 80),(R u44 Z1829 44),(R u44 Z1829 44)⟩,(R u60 (R u44 Z3066 44) 60)⟩,⟨⟨(R u103 Z344 103),Z4840,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u24 Z1206 24),Z6058,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u44 Z2152 44),Z7558,(R u44 Z2152 44),(R u44 Z2152 44)⟩,Z3545⟩,⟨⟨Z539,Z5122,Z539,Z539⟩,⟨Z1411,Z6390,Z1411,Z1411⟩,(R u49 Z2492 49),Z3868⟩⟩,⟨⟨⟨Z87,Z4314,Z87,Z87⟩,⟨Z883,Z5432,Z883,Z883⟩,⟨(R (R Z1653 u80 80) u88 88),Z6982,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,(R Z2757 u56 56)⟩,⟨⟨Z255,(R (R Z4678 u56 56) u120 120),Z255,Z255⟩,⟨(R Z1040 u88 88),(R (R Z5694 u56 56) u120 120),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R Z1867 u104 104),(R (R Z7442 u16 16) u80 80),(R Z1867 u104 104),(R Z1867 u104 104)⟩,(R (R (R Z3316 u120 120) u124 124) u126 126)⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R (R Z4890 u56 56) u120 120),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u93 Z1292 93),(R Z6138 u104 104),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u60 (R u44 Z2245 44) 60),(R Z7733 u104 104),(R u60 (R u44 Z2245 44) 60),(R u60 (R u44 Z2245 44) 60)⟩,Z3614⟩,⟨⟨Z559,Z5198,Z559,Z559⟩,⟨Z1442,Z6522,Z1442,Z1442⟩,(R u113 Z2515 113),Z3992⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4378,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z933,(R (R Z5477 u56 56) u120 120),Z933,Z933⟩,⟨Z1735,Z7093,Z1735,Z1735⟩,(R u127 (R u103 Z2833 103) 127)⟩,⟨⟨Z286,Z4768,Z286,Z286⟩,⟨Z1114,(R (R (R Z5770 u56 56) u106 106) u120 120),Z1114,Z1114⟩,⟨Z1956,(R (R (R Z7466 u16 16) u80 80) u104 104),Z1956,Z1956⟩,Z3359⟩,⟨⟨Z459,(R (R Z4987 u56 56) u120 120),Z459,Z459⟩,⟨Z1348,Z6222,Z1348,Z1348⟩,(R u109 Z2314 109),Z3689⟩,⟨⟨(R Z586 u16 16),(R Z5251 u106 106),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u93 Z1485 93),(R Z6606 u104 104),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u113 Z2549 113),Z4062⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4075,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z612 u80 80),(R (R Z5264 u56 56) u120 120),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1491 93),Z6654,(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u113 Z2554 113)⟩,⟨⟨(R u65 Z130 65),(R Z4395 u106 106),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z960,(R Z5514 u106 106),Z960,Z960⟩,⟨(R Z1759 u106 106),(R (R (R Z7194 u16 16) u80 80) u104 104),(R Z1759 u106 106),(R Z1759 u106 106)⟩,(R u113 Z2934 113)⟩,⟨⟨Z291,(R Z4777 u106 106),Z291,Z291⟩,⟨Z1140,(R (R (R Z5798 u56 56) u106 106) u120 120),Z1140,Z1140⟩,⟨(R Z1971 u104 104),(R (R Z7481 u16 16) u80 80),(R Z1971 u104 104),(R Z1971 u104 104)⟩,Z3385⟩,⟨⟨Z475,Z5015,Z475,Z475⟩,⟨Z1356,Z6254,Z1356,Z1356⟩,(R u109 Z2326 109),Z3741⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4147,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z695 u16 16),(R (R Z5336 u56 56) u120 120),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1527 93),(R (R Z6788 u16 16) u80 80),(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u113 Z2602 113)⟩,⟨⟨Z177,Z4514,Z177,Z177⟩,⟨(R u24 Z995 24),Z5572,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1818,Z7309,Z1818,Z1818⟩,(R u127 Z3037 127)⟩,⟨⟨(R u103 Z330 103),(R (R Z4809 u56 56) u120 120),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1190,Z6006,Z1190,Z1190⟩,⟨Z2048,Z7516,Z2048,Z2048⟩,Z3488⟩,⟨⟨(R Z511 u106 106),(R (R Z5084 u56 56) u120 120),(R Z511 u106 106),(R Z511 u106 106)⟩,⟨Z1391,(R (R Z6337 u16 16) u80 80),Z1391,Z1391⟩,(R u45 Z2386 45),Z3818⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4239 u56 56) u120 120),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z772 u80 80) u111 111),(R Z5383 u106 106),(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨(R u127 (R u93 Z1583 93) 127),Z6875,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,(R (R Z2676 u120 120) u124 124)⟩,⟨⟨Z193,Z4600,Z193,Z193⟩,⟨Z1019,(R (R (R Z5634 u56 56) u106 106) u120 120),Z1019,Z1019⟩,⟨Z1834,(R (R Z7412 u16 16) u80 80),Z1834,Z1834⟩,(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩,⟨⟨Z354,(R (R Z4855 u56 56) u120 120),Z354,Z354⟩,⟨(R u24 Z1215 24),Z6082,(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨(R u44 Z2197 44),Z7624,(R u44 Z2197 44),(R u44 Z2197 44)⟩,Z3563⟩,⟨⟨Z545,(R (R Z5144 u56 56) u120 120),Z545,Z545⟩,⟨Z1416,(R Z6418 u104 104),Z1416,Z1416⟩,(R u49 Z2498 49),Z3877⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4326,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z907,Z5445,Z907,Z907⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z7068 u16 16) u80 80),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R Z2783 u120 120)⟩,⟨⟨Z267,Z4737,Z267,Z267⟩,⟨(R u93 Z1076 93),(R (R Z5713 u56 56) u120 120),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u109 Z1905 109),(R (R Z7450 u16 16) u80 80),(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z3323⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),Z4942,(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1321,Z6162,Z1321,Z1321⟩,⟨(R u60 (R u44 Z2252 44) 60),(R Z7745 u104 104),(R u60 (R u44 Z2252 44) 60),(R u60 (R u44 Z2252 44) 60)⟩,Z3632⟩,⟨⟨Z564,Z5223,Z564,Z564⟩,⟨Z1451,Z6554,Z1451,Z1451⟩,(R u113 Z2521 113),Z4013⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4096 u106 106),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z617 u80 80) u108 108),(R Z5292 u106 106),(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R (R u93 Z1499 93) u125 125),Z6694,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,(R u113 Z2558 113)⟩,⟨⟨Z159,Z4426,Z159,Z159⟩,⟨Z969,Z5526,Z969,Z969⟩,⟨(R Z1763 u106 106),(R (R Z7200 u16 16) u80 80),(R Z1763 u106 106),(R Z1763 u106 106)⟩,(R u62 (R u60 Z2958 60) 62)⟩,⟨⟨Z295,Z4786,Z295,Z295⟩,⟨(R Z1144 u88 88),(R (R (R Z5843 u56 56) u106 106) u120 120),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1975,(R (R (R Z7487 u16 16) u64 64) u80 80),Z1975,Z1975⟩,Z3418⟩,⟨⟨Z486,(R Z5036 u106 106),Z486,Z486⟩,⟨Z1360,Z6278,Z1360,Z1360⟩,(R u45 Z2333 45),Z3764⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4176 u56 56) u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z719 u80 80),Z5353,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1532 93),(R Z6805 u64 64),(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u113 Z2612 113)⟩,⟨⟨Z181,Z4534,Z181,Z181⟩,⟨Z999,Z5599,Z999,Z999⟩,⟨Z1822,(R Z7354 u104 104),Z1822,Z1822⟩,(R u127 Z3044 127)⟩,⟨⟨Z334,Z4820,Z334,Z334⟩,⟨(R Z1197 u88 88),Z6022,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u109 Z2122 109),Z7528,(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3495⟩,⟨⟨Z522,(R Z5095 u106 106),Z522,Z522⟩,⟨Z1401,Z6350,Z1401,Z1401⟩,(R (R Z2459 u16 16) u64 64),Z3825⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4258,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z5403,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1593 93),(R (R Z6936 u16 16) u80 80),(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R (R Z2680 u120 120) u124 124)⟩,⟨⟨(R u1 Z201 1),(R Z4652 u106 106),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1029,Z5666,Z1029,Z1029⟩,⟨(R u44 Z1838 44),(R (R Z7418 u16 16) u80 80),(R u44 Z1838 44),(R u44 Z1838 44)⟩,(R u127 Z3242 127)⟩,⟨⟨Z360,Z4863,Z360,Z360⟩,⟨(R (R u24 Z1225 24) u56 56),Z6106,(R (R u24 Z1225 24) u56 56),(R (R u24 Z1225 24) u56 56)⟩,⟨Z2235,Z7692,Z2235,Z2235⟩,Z3574⟩,⟨⟨Z550,(R (R (R Z5174 u56 56) u106 106) u120 120),Z550,Z550⟩,⟨(R u60 Z1426 60),Z6438,(R u60 Z1426 60),(R u60 Z1426 60)⟩,(R u113 Z2508 113),Z3974⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4336,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z922,(R Z5457 u106 106),Z922,Z922⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z7080 u16 16) u80 80),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,Z2787⟩,⟨⟨Z273,Z4751,Z273,Z273⟩,⟨Z1091,(R (R (R Z5734 u56 56) u106 106) u120 120),Z1091,Z1091⟩,⟨Z1925,(R (R Z7455 u16 16) u80 80),Z1925,Z1925⟩,Z3337⟩,⟨⟨(R u65 Z434 65),(R (R Z4948 u56 56) u120 120),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1329,Z6182,Z1329,Z1329⟩,⟨(R u60 (R u44 Z2256 44) 60),(R Z7773 u104 104),(R u60 (R u44 Z2256 44) 60),(R u60 (R u44 Z2256 44) 60)⟩,Z3641⟩,⟨⟨Z573,Z5230,Z573,Z573⟩,⟨(R Z1462 u124 124),(R Z6570 u104 104),(R Z1462 u124 124),(R Z1462 u124 124)⟩,(R u49 Z2525 49),Z4027⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4123,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u45 (R u29 Z637 29) 45),Z5313,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1503 29),(R (R Z6733 u16 16) u80 80),(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u49 Z2578 49)⟩,⟨⟨Z165,Z4450,Z165,Z165⟩,⟨Z985,(R (R Z5538 u56 56) u120 120),Z985,Z985⟩,⟨Z1789,(R (R Z7293 u16 16) u80 80),Z1789,Z1789⟩,(R (R (R Z2993 u106 106) u124 124) u126 126)⟩,⟨⟨Z299,Z4793,Z299,Z299⟩,⟨Z1148,Z5962,Z1148,Z1148⟩,⟨(R (R (R u103 Z2024 103) u104 104) u111 111),Z7492,(R (R (R u103 Z2024 103) u104 104) u111 111),(R (R (R u103 Z2024 103) u104 104) u111 111)⟩,Z3451⟩,⟨⟨Z497,(R (R Z5047 u56 56) u120 120),Z497,Z497⟩,⟨Z1369,(R (R Z6306 u16 16) u80 80),Z1369,Z1369⟩,(R u62 (R u45 Z2337 45) 62),Z3795⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4206,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z724,Z5364,Z724,Z724⟩,⟨(R u29 Z1555 29),Z6842,(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u113 Z2616 113)⟩,⟨⟨Z185,Z4556,Z185,Z185⟩,⟨Z1003,Z5608,Z1003,Z1003⟩,⟨(R u44 Z1826 44),(R (R Z7402 u16 16) u80 80),(R u44 Z1826 44),(R u44 Z1826 44)⟩,(R u60 (R u44 Z3060 44) 60)⟩,⟨⟨(R u103 Z341 103),(R (R Z4834 u56 56) u120 120),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u24 Z1202 24),(R (R Z6042 u16 16) u80 80),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2145,(R Z7538 u64 64),Z2145,Z2145⟩,Z3501⟩,⟨⟨Z535,Z5110,Z535,Z535⟩,⟨Z1408,Z6378,Z1408,Z1408⟩,(R (R (R (R Z2486 u80 80) u104 104) u108 108) u111 111),Z3861⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4288 u106 106),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z5422,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z6944 u16 16) u80 80),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,(R Z2731 u125 125)⟩,⟨⟨(R u65 Z232 65),(R (R (R Z4659 u56 56) u106 106) u120 120),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1036 u88 88),(R (R Z5676 u56 56) u120 120),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1860,(R (R Z7438 u16 16) u80 80),Z1860,Z1860⟩,(R u127 (R (R Z3261 u111 111) u125 125) 127)⟩,⟨⟨(R u24 Z369 24),(R Z4883 u106 106),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1278,Z6126,Z1278,Z1278⟩,⟨(R (R Z2240 u108 108) u111 111),Z7721,(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,Z3595⟩,⟨⟨Z556,Z5195,Z556,Z556⟩,⟨(R u60 Z1432 60),(R Z6502 u104 104),(R u60 Z1432 60),(R u60 Z1432 60)⟩,(R u113 Z2512 113),Z3988⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4354 u56 56) u120 120),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z930,(R (R Z5469 u56 56) u120 120),Z930,Z930⟩,⟨Z1712,Z7086,Z1712,Z1712⟩,(R u127 (R u103 Z2830 103) 127)⟩,⟨⟨Z282,Z4757,Z282,Z282⟩,⟨(R u24 Z1107 24),(R (R Z5757 u56 56) u120 120),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1940,(R (R (R Z7463 u16 16) u80 80) u104 104),Z1940,Z1940⟩,Z3353⟩,⟨⟨(R u65 Z447 65),Z4974,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1337,(R Z6202 u104 104),Z1337,Z1337⟩,(R u60 (R u44 Z2261 44) 60),Z3649⟩,⟨⟨(R u44 Z580 44),(R Z5240 u106 106),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u29 Z1477 29),Z6590,(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u49 Z2530 49),Z4051⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4134,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u109 (R u93 Z664 93) 109),(R Z5320 u106 106),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u62 (R u29 Z1507 29) 62),(R (R Z6783 u16 16) u80 80),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,(R u49 Z2588 49)⟩,⟨⟨Z173,(R Z4486 u106 106),Z173,Z173⟩,⟨(R u24 Z990 24),(R (R Z5555 u56 56) u120 120),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1800,(R (R Z7301 u16 16) u80 80),Z1800,Z1800⟩,(R (R Z2997 u106 106) u126 126)⟩,⟨⟨(R Z323 u39 39),Z4802,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u24 Z1158 24),Z5986,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R (R u103 Z2029 103) u111 111),Z7499,(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,Z3458⟩,⟨⟨(R Z507 u106 106),(R (R Z5069 u56 56) u120 120),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1383,(R (R (R Z6318 u16 16) u80 80) u104 104),Z1383,Z1383⟩,(R u109 Z2359 109),Z3811⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4227 u106 106),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z746 u16 16),Z5373,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1567 29),Z6850,(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R Z2651 u56 56)⟩,⟨⟨Z189,(R Z4594 u106 106),Z189,Z189⟩,⟨(R u24 Z1007 24),(R Z5618 u106 106),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1830,(R (R Z7407 u16 16) u80 80),Z1830,Z1830⟩,(R u60 Z3067 60)⟩,⟨⟨(R u103 Z345 103),(R (R Z4845 u56 56) u120 120),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u24 Z1207 24),Z6062,(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨Z2154,(R Z7565 u64 64),Z2154,Z2154⟩,Z3546⟩,⟨⟨Z541,(R (R Z5123 u56 56) u120 120),Z541,Z541⟩,⟨Z1412,Z6394,Z1412,Z1412⟩,(R u49 Z2493 49),Z3873⟩⟩,⟨⟨⟨Z88,Z4316,Z88,Z88⟩,⟨Z894,Z5434,Z894,Z894⟩,⟨(R Z1655 u80 80),(R Z6984 u104 104),(R Z1655 u80 80),(R Z1655 u80 80)⟩,Z2770⟩,⟨⟨Z256,(R (R Z4680 u56 56) u120 120),Z256,Z256⟩,⟨(R Z1041 u88 88),(R (R Z5698 u56 56) u120 120),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R Z1868 u108 108),(R (R Z7444 u16 16) u80 80),(R Z1868 u108 108),(R Z1868 u108 108)⟩,Z3317⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R (R Z4894 u56 56) u120 120),(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨(R u93 Z1299 93),Z6146,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u44 Z2246 44),Z7738,(R u44 Z2246 44),(R u44 Z2246 44)⟩,Z3615⟩,⟨⟨Z560,(R (R Z5204 u56 56) u120 120),Z560,Z560⟩,⟨Z1444,Z6534,Z1444,Z1444⟩,(R u113 Z2516 113),Z3994⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4382,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z934,(R Z5489 u106 106),Z934,Z934⟩,⟨Z1736,(R Z7094 u64 64),Z1736,Z1736⟩,Z2893⟩,⟨⟨Z287,Z4770,Z287,Z287⟩,⟨Z1127,(R (R Z5775 u56 56) u120 120),Z1127,Z1127⟩,⟨Z1960,(R (R (R (R Z7467 u16 16) u64 64) u80 80) u104 104),Z1960,Z1960⟩,Z3373⟩,⟨⟨Z460,Z4997,Z460,Z460⟩,⟨Z1349,Z6226,Z1349,Z1349⟩,(R u109 Z2315 109),Z3690⟩,⟨⟨Z593,(R (R Z5254 u56 56) u120 120),Z593,Z593⟩,⟨(R u93 Z1486 93),(R Z6610 u104 104),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u113 Z2550 113),Z4063⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4078,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R Z613 u80 80) u108 108),Z5271,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u93 Z1493 93),Z6658,(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u113 Z2555 113)⟩,⟨⟨Z141,Z4404,Z141,Z141⟩,⟨Z962,Z5516,Z962,Z962⟩,⟨(R Z1760 u106 106),(R (R Z7196 u16 16) u80 80),(R Z1760 u106 106),(R Z1760 u106 106)⟩,(R u113 Z2939 113)⟩,⟨⟨Z292,(R (R Z4780 u56 56) u120 120),Z292,Z292⟩,⟨Z1141,(R (R Z5803 u56 56) u120 120),Z1141,Z1141⟩,⟨(R Z1972 u104 104),(R (R (R Z7482 u16 16) u64 64) u80 80),(R Z1972 u104 104),(R Z1972 u104 104)⟩,Z3388⟩,⟨⟨Z478,Z5016,Z478,Z478⟩,⟨Z1357,Z6258,Z1357,Z1357⟩,(R (R (R u109 Z2328 109) u111 111) u125 125),Z3756⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4163 u106 106),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z696,Z5343,Z696,Z696⟩,⟨(R u93 Z1528 93),(R (R Z6790 u16 16) u80 80),(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u113 Z2603 113)⟩,⟨⟨Z178,(R Z4526 u106 106),Z178,Z178⟩,⟨(R u24 Z996 24),(R (R Z5573 u56 56) u120 120),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1819,Z7310,Z1819,Z1819⟩,(R u127 Z3038 127)⟩,⟨⟨Z331,Z4816,Z331,Z331⟩,⟨Z1193,Z6010,Z1193,Z1193⟩,⟨(R (R Z2053 u39 39) u56 56),Z7520,(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,Z3489⟩,⟨⟨Z512,Z5089,Z512,Z512⟩,⟨Z1394,(R (R Z6338 u16 16) u80 80),Z1394,Z1394⟩,(R u45 Z2395 45),Z3821⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4240 u56 56) u120 120),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z773 u80 80) u111 111),Z5385,(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨(R u93 Z1590 93),(R (R Z6886 u16 16) u80 80),(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R Z2677 u120 120)⟩,⟨⟨Z194,(R (R Z4608 u56 56) u120 120),Z194,Z194⟩,⟨Z1023,(R (R Z5639 u56 56) u120 120),Z1023,Z1023⟩,⟨(R u44 Z1835 44),(R (R Z7413 u16 16) u80 80),(R u44 Z1835 44),(R u44 Z1835 44)⟩,(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩,⟨⟨(R u24 Z356 24),Z4859,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R u24 Z1218 24),Z6086,(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨(R u44 Z2198 44),(R Z7631 u64 64),(R u44 Z2198 44),(R u44 Z2198 44)⟩,Z3564⟩,⟨⟨Z546,Z5148,Z546,Z546⟩,⟨(R u60 Z1417 60),Z6426,(R u60 Z1417 60),(R u60 Z1417 60)⟩,(R u49 Z2505 49),Z3878⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4330,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z908,Z5449,Z908,Z908⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z7072 u16 16) u80 80),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R (R Z2784 u120 120) u126 126)⟩,⟨⟨Z268,Z4741,Z268,Z268⟩,⟨(R u93 Z1077 93),(R (R Z5721 u56 56) u120 120),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z7451 u16 16) u80 80),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,Z3325⟩,⟨⟨Z406,(R Z4945 u106 106),Z406,Z406⟩,⟨Z1322,Z6170,Z1322,Z1322⟩,⟨(R u44 Z2253 44),(R Z7746 u104 104),(R u44 Z2253 44),(R u44 Z2253 44)⟩,Z3633⟩,⟨⟨Z565,Z5224,Z565,Z565⟩,⟨Z1453,Z6558,Z1453,Z1453⟩,Z2522,Z4016⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4099,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z618,(R (R (R Z5294 u56 56) u106 106) u120 120),Z618,Z618⟩,⟨Z1500,(R (R Z6716 u16 16) u80 80),Z1500,Z1500⟩,Z2575⟩,⟨⟨Z162,Z4436,Z162,Z162⟩,⟨Z979,Z5527,Z979,Z979⟩,⟨Z1765,(R (R (R Z7201 u16 16) u64 64) u80 80),Z1765,Z1765⟩,(R u62 (R u60 Z2959 60) 62)⟩,⟨⟨Z296,Z4789,Z296,Z296⟩,⟨(R Z1145 u88 88),(R (R Z5853 u56 56) u120 120),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R Z1976 u104 104),(R (R (R Z7488 u16 16) u64 64) u80 80),(R Z1976 u104 104),(R Z1976 u104 104)⟩,Z3422⟩,⟨⟨Z488,(R Z5037 u106 106),Z488,Z488⟩,⟨Z1362,Z6282,Z1362,Z1362⟩,(R u45 Z2334 45),Z3765⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4194,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z720 u80 80),Z5357,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1534 93),Z6815,(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u113 Z2613 113)⟩,⟨⟨Z182,(R (R Z4538 u56 56) u120 120),Z182,Z182⟩,⟨(R u24 Z1000 24),(R Z5601 u106 106),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R u44 Z1823 44),(R (R Z7398 u16 16) u80 80),(R u44 Z1823 44),(R u44 Z1823 44)⟩,(R Z3049 u124 124)⟩,⟨⟨(R u103 Z335 103),(R (R Z4822 u56 56) u120 120),(R u103 Z335 103),(R u103 Z335 103)⟩,⟨(R Z1198 u88 88),Z6030,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u109 Z2128 109),Z7529,(R u109 Z2128 109),(R u109 Z2128 109)⟩,Z3496⟩,⟨⟨Z524,Z5096,Z524,Z524⟩,⟨Z1404,Z6358,Z1404,Z1404⟩,(R (R (R (R Z2483 u80 80) u104 104) u108 108) u111 111),Z3830⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4262,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z5404 u56 56) u120 120),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u127 (R u93 Z1594 93) 127),(R (R (R Z6938 u16 16) u80 80) u104 104),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,(R u49 Z2682 49)⟩,⟨⟨(R u65 Z221 65),(R Z4654 u106 106),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1030,Z5667,Z1030,Z1030⟩,⟨Z1847,(R (R Z7421 u16 16) u80 80),Z1847,Z1847⟩,(R u127 Z3244 127)⟩,⟨⟨(R u24 Z363 24),(R (R Z4864 u56 56) u120 120),(R u24 Z363 24),(R u24 Z363 24)⟩,⟨(R (R u24 Z1226 24) u56 56),(R (R Z6110 u16 16) u80 80),(R (R u24 Z1226 24) u56 56),(R (R u24 Z1226 24) u56 56)⟩,⟨(R (R Z2236 u108 108) u111 111),(R Z7697 u104 104),(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,Z3575⟩,⟨⟨Z551,(R (R Z5179 u56 56) u120 120),Z551,Z551⟩,⟨(R u60 Z1428 60),Z6442,(R u60 Z1428 60),(R u60 Z1428 60)⟩,(R u113 Z2509 113),Z3975⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4342 u106 106),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z923,(R (R Z5460 u56 56) u120 120),Z923,Z923⟩,⟨(R u113 (R u65 Z1701 65) 113),Z7082,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R (R Z2809 u56 56) u63 63)⟩,⟨⟨Z275,Z4752,Z275,Z275⟩,⟨Z1095,Z5738,Z1095,Z1095⟩,⟨Z1927,(R (R Z7458 u16 16) u80 80),Z1927,Z1927⟩,Z3339⟩,⟨⟨(R u65 Z440 65),Z4957,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1330,Z6190,Z1330,Z1330⟩,⟨(R u44 Z2257 44),Z7840,(R u44 Z2257 44),(R u44 Z2257 44)⟩,Z3642⟩,⟨⟨(R u44 Z574 44),(R (R Z5231 u56 56) u120 120),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R Z1463 u124 124),Z6578,(R Z1463 u124 124),(R Z1463 u124 124)⟩,(R u49 Z2526 49),Z4032⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4126,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u109 (R u93 Z654 93) 109),Z5314,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u62 (R u29 Z1504 29) 62),(R (R Z6764 u16 16) u80 80),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,(R u49 Z2579 49)⟩,⟨⟨Z166,Z4452,Z166,Z166⟩,⟨Z986,(R Z5544 u106 106),Z986,Z986⟩,⟨(R u103 Z1796 103),(R (R Z7294 u16 16) u80 80),(R u103 Z1796 103),(R u103 Z1796 103)⟩,(R (R Z2994 u124 124) u126 126)⟩,⟨⟨Z300,(R (R Z4795 u56 56) u120 120),Z300,Z300⟩,⟨(R u24 Z1149 24),(R (R Z5970 u16 16) u80 80),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨(R (R (R u103 Z2025 103) u104 104) u111 111),Z7495,(R (R (R u103 Z2025 103) u104 104) u111 111),(R (R (R u103 Z2025 103) u104 104) u111 111)⟩,Z3452⟩,⟨⟨Z499,Z5058,Z499,Z499⟩,⟨Z1380,(R (R Z6309 u16 16) u80 80),Z1380,Z1380⟩,(R u45 Z2338 45),Z3799⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4207,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z741,(R Z5366 u106 106),Z741,Z741⟩,⟨(R u29 Z1556 29),Z6843,(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u113 Z2617 113)⟩,⟨⟨Z186,(R (R Z4575 u56 56) u120 120),Z186,Z186⟩,⟨Z1004,(R Z5610 u106 106),Z1004,Z1004⟩,⟨(R u44 Z1827 44),(R (R (R Z7403 u16 16) u80 80) u104 104),(R u44 Z1827 44),(R u44 Z1827 44)⟩,(R u60 Z3061 60)⟩,⟨⟨(R u103 Z342 103),Z4838,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u24 Z1203 24),Z6046,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u44 Z2150 44),Z7554,(R u44 Z2150 44),(R u44 Z2150 44)⟩,Z3505⟩,⟨⟨Z536,(R (R Z5111 u56 56) u120 120),Z536,Z536⟩,⟨Z1409,Z6382,Z1409,Z1409⟩,(R u49 Z2490 49),Z3864⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4296,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z5424 u106 106),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1639,(R (R (R Z6945 u16 16) u64 64) u80 80),Z1639,Z1639⟩,Z2734⟩,⟨⟨Z244,(R (R (R Z4660 u56 56) u106 106) u120 120),Z244,Z244⟩,⟨(R Z1037 u88 88),(R Z5688 u106 106),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R (R Z1865 u104 104) u108 108),(R (R Z7439 u16 16) u80 80),(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,(R u127 (R (R Z3263 u111 111) u125 125) 127)⟩,⟨⟨(R u24 Z372 24),(R Z4884 u106 106),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R u93 Z1281 93),Z6130,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2241 u111 111),Z7724,(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3596⟩,⟨⟨Z557,Z5196,Z557,Z557⟩,⟨Z1440,Z6510,Z1440,Z1440⟩,(R u113 Z2513 113),Z3990⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4355 u56 56) u120 120),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z931,(R Z5474 u106 106),Z931,Z931⟩,⟨Z1723,Z7091,Z1723,Z1723⟩,(R u127 Z2831 127)⟩,⟨⟨Z284,Z4758,Z284,Z284⟩,⟨(R u24 Z1108 24),(R Z5768 u106 106),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1943,(R (R (R Z7464 u16 16) u80 80) u104 104),Z1943,Z1943⟩,Z3355⟩,⟨⟨(R u65 Z452 65),(R (R Z4975 u56 56) u120 120),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1344,Z6210,Z1344,Z1344⟩,(R u60 (R u44 Z2262 44) 60),Z3651⟩,⟨⟨(R u44 Z581 44),(R (R Z5243 u56 56) u120 120),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R (R u29 Z1483 29) u61 61),Z6594,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,(R u49 Z2531 49),Z4055⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4136,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z671,(R (R Z5323 u56 56) u120 120),Z671,Z671⟩,⟨(R u29 Z1508 29),(R (R Z6784 u16 16) u80 80),(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u49 Z2589 49)⟩,⟨⟨Z174,(R Z4487 u106 106),Z174,Z174⟩,⟨Z992,(R Z5566 u106 106),Z992,Z992⟩,⟨(R u103 Z1808 103),(R (R Z7304 u16 16) u80 80),(R u103 Z1808 103),(R u103 Z1808 103)⟩,(R (R (R Z2998 u106 106) u124 124) u126 126)⟩,⟨⟨(R Z325 u39 39),Z4803,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨Z1167,Z5990,Z1167,Z1167⟩,⟨Z2041,(R Z7500 u64 64),Z2041,Z2041⟩,Z3460⟩,⟨⟨(R Z508 u106 106),Z5073,(R Z508 u106 106),(R Z508 u106 106)⟩,⟨Z1384,(R (R Z6326 u16 16) u80 80),Z1384,Z1384⟩,(R u109 Z2364 109),Z3813⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4228 u106 106),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z747 u16 16),(R Z5375 u106 106),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1580 93),(R Z6857 u104 104),(R u93 Z1580 93),(R u93 Z1580 93)⟩,Z2664⟩,⟨⟨Z190,(R Z4595 u106 106),Z190,Z190⟩,⟨(R u24 Z1008 24),(R (R Z5621 u56 56) u120 120),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1831,(R (R Z7408 u16 16) u80 80),Z1831,Z1831⟩,(R u60 (R u44 Z3068 44) 60)⟩,⟨⟨(R u103 Z346 103),Z4850,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u24 Z1209 24),Z6066,(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨Z2156,(R Z7589 u104 104),Z2156,Z2156⟩,Z3547⟩,⟨⟨Z542,Z5133,Z542,Z542⟩,⟨Z1413,Z6406,Z1413,Z1413⟩,(R u49 Z2494 49),Z3874⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4318,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z904,(R Z5436 u106 106),Z904,Z904⟩,⟨(R (R Z1656 u80 80) u88 88),Z6987,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,Z2779⟩,⟨⟨Z261,(R (R Z4695 u56 56) u120 120),Z261,Z261⟩,⟨Z1042,Z5708,Z1042,Z1042⟩,⟨(R (R Z1869 u104 104) u108 108),(R (R (R Z7445 u16 16) u80 80) u104 104),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,Z3318⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (R Z4917 u56 56) u120 120),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1304,Z6150,Z1304,Z1304⟩,⟨(R u60 (R u44 Z2248 44) 60),(R Z7742 u104 104),(R u60 (R u44 Z2248 44) 60),(R u60 (R u44 Z2248 44) 60)⟩,Z3616⟩,⟨⟨Z561,Z5211,Z561,Z561⟩,⟨Z1445,(R Z6538 u104 104),Z1445,Z1445⟩,(R u113 Z2517 113),Z3996⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4386,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z936,(R (R (R Z5490 u56 56) u106 106) u120 120),Z936,Z936⟩,⟨Z1737,(R Z7129 u104 104),Z1737,Z1737⟩,(R u113 Z2921 113)⟩,⟨⟨Z288,Z4773,Z288,Z288⟩,⟨Z1128,(R (R Z5779 u56 56) u120 120),Z1128,Z1128⟩,⟨Z1967,(R (R Z7476 u16 16) u80 80),Z1967,Z1967⟩,Z3375⟩,⟨⟨Z466,(R (R Z4998 u56 56) u120 120),Z466,Z466⟩,⟨Z1353,(R (R Z6234 u16 16) u80 80),Z1353,Z1353⟩,(R u109 Z2317 109),Z3691⟩,⟨⟨Z594,Z5258,Z594,Z594⟩,⟨(R u93 Z1487 93),(R Z6614 u104 104),(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u113 Z2551 113),Z4067⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25586 ok25586)
