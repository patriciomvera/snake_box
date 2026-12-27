import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def s35991 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490145) (lf 1153011673955860492) (lf 57349)) (node (lf 10551816850382935736334) (lf 123151745450051) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 12685058221) (lf 774706000950558750) (lf 12685058221) (lf 12685058221)) (node (lf 15638241477) (lf 140747891343368) (lf 15638241477) (lf 15638241477))) (node (node (lf 22541666230281) (lf 1008913528579162128) (lf 127554489745446) (lf 22541666230281)) (node (lf 7046766629) (lf 783705503623921680) (lf 7046766629) (lf 7046766629)) (node (lf 7047028807) (lf 92364614320168) (lf 7047028807) (lf 7047028807)) (node (lf 1080994218402152652) (lf 1130534358286712852) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 112711552966797) (lf 810737553727979550) (lf 7305793459875714990136) (lf 112711552966797)) (node (lf 8781505959233624260750) (lf 8855193843688383250456) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16174882961) (lf 8264952088618760306734) (lf 16174882961) (lf 16174882961)) (node (lf 135805928259798) (lf 891803996086911014) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 6641530511650192507012) (lf 963865988708352046) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 93696104730989123407855654) (lf 6420223628153316507676) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6510321741) (lf 1080976068271767606) (lf 6510321741) (lf 6510321741)) (node (lf 3440925) (lf 1108016360619688046) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1335443) (lf 3244399) (lf 1153012773601722382) (lf 1335443)) (node (lf 1466531) (lf 7379382255796850196496) (lf 1466531) (lf 1466531)) (node (lf 12819226783) (lf 8264952079822667284510) (lf 12819226783) (lf 12819226783)) (node (lf 7986798663) (lf 1130512367516958732) (lf 7986798663) (lf 7986798663))) (node (node (lf 92918464454789) (lf 810737553325326360) (lf 129755526299716) (lf 92918464454789)) (node (lf 128104447385737) (lf 963849490866290704) (lf 128104447385737) (lf 128104447385737)) (node (lf 15638012041) (lf 1008898681950863400) (lf 15638012041) (lf 15638012041)) (node (lf 1080995317913796782) (lf 1130537656955863062) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 96216999387271) (lf 1080971123556745246) (lf 1153055658179723332) (lf 96216999387271)) (node (lf 7583670289) (lf 8264925054926368129048) (lf 7583670289) (lf 7583670289)) (node (lf 65426780905495) (lf 8265042160611307880494) (lf 65426780905495) (lf 65426780905495)) (node (lf 208914994659388) (lf 1130512370469748792) (lf 208914994659388) (lf 208914994659388))) (node (node (lf 87421443301523) (lf 963869287243235380) (lf 87421443301523) (lf 87421443301523)) (node (lf 3825639449) (lf 8264916049926136627228) (lf 3825639449) (lf 3825639449)) (node (lf 6510338079) (lf 1008911876090396736) (lf 6510338079) (lf 6510338079)) (node (lf 3227943) (lf 82472499068936) (lf 3227943) (lf 3227943)))) (node (node (node (lf 11074084997) (lf 3506557) (lf 135249863294996) (lf 11074084997)) (node (lf 8412526040113757855906) (lf 6198817656675055681552) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 614467) (lf 918821191039942686) (lf 614467) (lf 614467)) (node (lf 62129453998121) (lf 738675560569667598) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 1006739467) (lf 756694358065217564) (lf 135255903092846) (lf 1006739467)) (node (lf 3020251173) (lf 1080943082922999824) (lf 3020251173) (lf 3020251173)) (node (lf 15906480269) (lf 7896017206044386557996) (lf 15906480269) (lf 15906480269)) (node (lf 17248952553) (lf 15973179502) (lf 17248952553) (lf 17248952553))) (node (node (lf 1140973577) (lf 963877533915988008) (lf 1153056760912593012) (lf 1140973577)) (node (lf 31339638579221) (lf 7379562404179991855128) (lf 31339638579221) (lf 31339638579221)) (node (lf 6510256201) (lf 1080962874132054068) (lf 6510256201) (lf 6510256201)) (node (lf 3187075) (lf 1098986071620747332) (lf 3187075) (lf 3187075))) (node (node (lf 1677910025) (lf 131952334995510) (lf 1677910025) (lf 1677910025)) (node (lf 417835) (lf 85767544553500) (lf 417835) (lf 417835)) (node (lf 876645) (lf 1080976068271833164) (lf 876645) (lf 876645)) (node (lf 3506491) (lf 7305649318299359805448) (lf 3506491) (lf 3506491)))) (node (node (node (lf 4764852231) (lf 774708755769425936) (lf 9076536757075279380502) (lf 4764852231)) (node (lf 8486285992611741450374) (lf 7379454313390888255504) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1026930679425286276) (lf 7895981175048344272936) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7449976939) (lf 1130538755930636302) (lf 7449976939) (lf 7449976939))) (node (node (lf 81000834017446539126980612) (lf 918841536836894748) (lf 9003074047650059616292) (lf 81000834017446539126980612)) (node (lf 3154468879) (lf 6420178589958019465240) (lf 3154468879) (lf 3154468879)) (node (lf 1843405) (lf 7896107278036934131756) (lf 1843405) (lf 1843405)) (node (lf 7852433461) (lf 1044925283906158628) (lf 7852433461) (lf 7852433461))) (node (node (lf 1220629) (lf 94568939421740) (lf 1220629) (lf 1220629)) (node (lf 134702859460773) (lf 1080947480969510936) (lf 134702859460773) (lf 134702859460773)) (node (lf 1827037) (lf 8265105214304626065460) (lf 1827037) (lf 1827037)) (node (lf 3178765) (lf 140754334302278) (lf 3178765) (lf 3178765))) (node (node (lf 253979) (lf 918844288233209928) (lf 253979) (lf 253979)) (node (lf 2056347) (lf 8265060165114212745244) (lf 2056347) (lf 2056347)) (node (lf 1990851) (lf 1130494775062216712) (lf 1990851) (lf 1990851)) (node (lf 3260743) (lf 1153049057083326472) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1106053) (lf 3195235) (lf 1153003977508569102) (lf 1106053)) (node (lf 855771350710796430) (lf 1008923970718318659) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4362592311) (lf 7895981169550786134046) (lf 4362592311) (lf 4362592311)) (node (lf 15906676901) (lf 1130484879725854732) (lf 15906676901) (lf 15906676901))) (node (node (lf 79791760533807327459983364) (lf 734172511369134104) (lf 135251071254566) (lf 79791760533807327459983364)) (node (lf 3825541129) (lf 783705505637187600) (lf 3825541129) (lf 3825541129)) (node (lf 4899512329) (lf 864783493069537320) (lf 4899512329) (lf 4899512329)) (node (lf 1067481769849749676) (lf 16845553686) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 7527046286980976582794) (lf 900806791725080606) (lf 1153030368606601272) (lf 7527046286980976582794)) (node (lf 7583686701) (lf 7084324427007554584600) (lf 7583686701) (lf 7583686701)) (node (lf 14430134419) (lf 95663149203502) (lf 14430134419) (lf 14430134419)) (node (lf 974953) (lf 1062940781927301158) (lf 974953) (lf 974953))) (node (node (lf 810733704834072708) (lf 1008901980485607470) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 31339772813353) (lf 7527028272577902870556) (lf 31339772813353) (lf 31339772813353)) (node (lf 761941) (lf 1080981565829988406) (lf 761941) (lf 761941)) (node (lf 3359007) (lf 140753864188020) (lf 3359007) (lf 3359007)))) (node (node (node (lf 872488965) (lf 3408241) (lf 1153051256509267982) (lf 872488965)) (node (lf 88255274414894044227608610) (lf 8855121781696298680336) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 4362575929) (lf 963857187447685150) (lf 4362575929) (lf 4362575929)) (node (lf 16577798375) (lf 1071941932861472780) (lf 16577798375) (lf 16577798375))) (node (node (lf 110512261111941) (lf 900827138058944536) (lf 17181474884) (lf 110512261111941)) (node (lf 1044928033423917192) (lf 7527136352371890192400) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 15772246155) (lf 8855446054063609479208) (lf 15772246155) (lf 15772246155)) (node (lf 7584211049) (lf 11141341222) (lf 7584211049) (lf 7584211049))) (node (node (lf 11745239183) (lf 878297596123529256) (lf 1153052359779008582) (lf 11745239183)) (node (lf 7583834129) (lf 7527082313574408159256) (lf 7583834129) (lf 7583834129)) (node (lf 1108007568553951430) (lf 8265060175009817395246) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 210014640652350) (lf 1130534360702631992) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 118207768879239) (lf 1008913530995081268) (lf 118207768879239) (lf 118207768879239)) (node (lf 106115288703145) (lf 7379481341585722294300) (lf 106115288703145) (lf 106115288703145)) (node (lf 15101321431) (lf 8855446067257749012544) (lf 15101321431) (lf 15101321431)) (node (lf 3178801) (lf 90169080578056) (lf 3178801) (lf 3178801)))) (node (node (node (lf 13221601413) (lf 3408255) (lf 7305739396888977145876) (lf 13221601413)) (node (lf 1368103) (lf 711647909585862672) (lf 1368103) (lf 1368103)) (node (lf 1663171) (lf 1008893184392724510) (lf 1663171) (lf 1663171)) (node (lf 132506789404841) (lf 1130504671069667342) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 13624254603) (lf 783715955829489692) (lf 17181884534) (lf 13624254603)) (node (lf 59926403915789) (lf 6346382606463792283672) (lf 59926403915789) (lf 59926403915789)) (node (lf 1663119) (lf 918828887084285996) (lf 1663119) (lf 1663119)) (node (lf 16577896691) (lf 16510050422) (lf 16577896691) (lf 16577896691))) (node (node (lf 9731956877) (lf 1080971124227833896) (lf 9731956877) (lf 9731956877)) (node (lf 64324987297813) (lf 8265006119719660945432) (lf 64324987297813) (lf 64324987297813)) (node (lf 5704851481) (lf 7896071253637961613364) (lf 5704851481) (lf 5704851481)) (node (lf 3260675) (lf 140750642962500) (lf 3260675) (lf 3260675))) (node (node (lf 10330428896601853558792) (lf 900825483422752832) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1548459) (lf 7379562406379015110684) (lf 1548459) (lf 1548459)) (node (lf 1892581) (lf 1080981565829988436) (lf 1892581) (lf 1892581)) (node (lf 3408193) (lf 7305658325498614562824) (lf 3408193) (lf 3408193)))) (node (node (node (lf 9597689991) (lf 810737552788455440) (lf 1153030366324899862) (lf 9597689991)) (node (lf 2751782949) (lf 8264898028930557345808) (lf 2751782949) (lf 2751782949)) (node (lf 12027664485213765386246) (lf 7084333443002902364200) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 9224444023324234301610) (lf 747682760227078164) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 95118293049483) (lf 963856087935901724) (lf 1153055656032239652) (lf 95118293049483)) (node (lf 7449600047) (lf 7379409281792660979736) (lf 7449600047) (lf 7449600047)) (node (lf 1974473) (lf 7896125292435443646508) (lf 1974473) (lf 1974473)) (node (lf 134706416615604) (lf 1071946881670430756) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 46732801155093) (lf 1008900885470511148) (lf 46732801155093) (lf 46732801155093)) (node (lf 9002857885867424759972) (lf 6198817663272125448220) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1810587) (lf 105558753935414) (lf 1810587) (lf 1810587)) (node (lf 3162383) (lf 1130534363923857512) (lf 3162383) (lf 3162383))) (node (node (lf 1269899) (lf 963880277192015939) (lf 1269899) (lf 1269899)) (node (lf 4362575917) (lf 1080949679992766492) (lf 4362575917) (lf 4362575917)) (node (lf 7315726437) (lf 891797947497889800) (lf 7315726437) (lf 7315726437)) (node (lf 3457357) (lf 1153056753664835592) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1597573) (lf 3342697) (lf 108861181181966) (lf 1597573)) (node (lf 8191210140077751713934) (lf 5756068777307456864272) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4228309039) (lf 7379481342685233922078) (lf 4228309039) (lf 4228309039)) (node (lf 1892455) (lf 738675560435449868) (lf 1892455) (lf 1892455))) (node (node (lf 79791760605869320014209028) (lf 711652308504789016) (lf 127555697705016) (lf 79791760605869320014209028)) (node (lf 101716168335525) (lf 810727101388193808) (lf 101716168335525) (lf 101716168335525)) (node (lf 128106595147973) (lf 900812290088566824) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449927727) (lf 882790749182656534) (lf 7449927727) (lf 7449927727))) (node (node (lf 25840603766799) (lf 918841536971112478) (lf 9003074058645175894072) (lf 25840603766799)) (node (lf 4362461201) (lf 8264916047727113371672) (lf 4362461201) (lf 4362461201)) (node (lf 5704818709) (lf 7379562416274619760686) (lf 5704818709) (lf 5704818709)) (node (lf 7852597305) (lf 1098969578946330662) (lf 7852597305) (lf 7852597305))) (node (node (lf 47830836387863) (lf 98966985687092) (lf 47830836387863) (lf 47830836387863)) (node (lf 35737953558553) (lf 8855193845887406506012) (lf 35737953558553) (lf 35737953558553)) (node (lf 761885) (lf 7896107289032050409536) (lf 761885) (lf 761885)) (node (lf 3522847) (lf 76974940848136) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1409392645) (lf 3449251) (lf 82473304375316) (lf 1409392645)) (node (lf 99517413531813) (lf 6420169578360718196752) (lf 99517413531813) (lf 99517413531813)) (node (lf 106115624304824) (lf 864777995511398430) (lf 106115624304824) (lf 106115624304824)) (node (lf 16040911047) (lf 1107970729880502284) (lf 16040911047) (lf 16040911047))) (node (node (lf 110512261243017) (lf 107212584943640) (lf 129757942218856) (lf 110512261243017)) (node (lf 3154485291) (lf 7527172381168909221904) (lf 3154485291) (lf 3154485291)) (node (lf 12249124504285601153092) (lf 7527055302971760164908) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 141303419363565) (lf 13154607172) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 96217938911367) (lf 107213658439720) (lf 1153051262549065832) (lf 96217938911367)) (node (lf 11216124835161132302352) (lf 8855247886883911794712) (lf 11216124835161132302352) (lf 11216124835161132302352)) (node (lf 1108007568553853078) (lf 1080959575597416494) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 141303419248833) (lf 891820488761327684) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 963857191877664914) (lf 10939433014) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 105565532881064) (lf 8855220867485170778140) (lf 105565532881064) (lf 105565532881064)) (node (lf 14967038111) (lf 963880277192114248) (lf 14967038111) (lf 14967038111)) (node (lf 3375413) (lf 108860778528776) (lf 3375413) (lf 3375413)))) (node (node (node (lf 7231862348606289805445) (lf 734170311808974864) (lf 1153055654958497812) (lf 7231862348606289805445)) (node (lf 88859811084653856798556166) (lf 711647911599128592) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 42336097181701) (lf 8855446048566051340318) (lf 42336097181701) (lf 42336097181701)) (node (lf 132506789159081) (lf 1130512367651176462) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 15944059559947) (lf 89620667088924) (lf 9002758795676143108132) (lf 15944059559947)) (node (lf 130304812884109) (lf 7084252369413516525592) (lf 130304812884109) (lf 130304812884109)) (node (lf 1826959) (lf 1080958476085542956) (lf 1826959) (lf 1826959)) (node (lf 16577880243) (lf 2097403) (lf 16577880243) (lf 16577880243))) (node (node (lf 1204243) (lf 810742495423397932) (lf 1204243) (lf 1204243)) (node (lf 93091568025196665124454420) (lf 8265042148516679974936) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 794649) (lf 8265042163909842763828) (lf 794649) (lf 794649)) (node (lf 3514795) (lf 1062958374113345606) (lf 3514795) (lf 3514795))) (node (node (lf 101715094446217) (lf 105558753960000) (lf 101715094446217) (lf 101715094446217)) (node (lf 1564843) (lf 8265006121918684200988) (lf 1564843) (lf 1564843)) (node (lf 1876131) (lf 1130480481410842632) (lf 1876131) (lf 1876131)) (node (lf 3178821) (lf 1153022668803866632) (lf 3178821) (lf 3178821)))) (node (node (node (lf 10134610055) (lf 900827137522073616) (lf 127554355527716) (lf 10134610055)) (node (lf 3825541159) (lf 774698304369164304) (lf 3825541159) (lf 3825541159)) (node (lf 14430052551) (lf 7895990182247599030312) (lf 14430052551) (lf 14430052551)) (node (lf 7584194605) (lf 1130511268542185492) (lf 7584194605) (lf 7584194605))) (node (node (lf 95117487743109) (lf 1008913529384468508) (lf 1153029267886997542) (lf 95117487743109)) (node (lf 131403384971431) (lf 8264852997332330070040) (lf 131403384971431) (lf 131403384971431)) (node (lf 1974417) (lf 1008900880974118956) (lf 1974417) (lf 1974417)) (node (lf 974903) (lf 1107975678689460260) (lf 974903) (lf 974903))) (node (node (lf 83418980840614172431630340) (lf 95668450803758) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 9002857885867424645268) (lf 7084261378811794538524) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1728715) (lf 918844280247222326) (lf 1728715) (lf 1728715)) (node (lf 3195157) (lf 1130538761970434152) (lf 3195157) (lf 3195157))) (node (node (lf 85837127663780156267462668) (lf 112161125466188) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4094074909) (lf 6346436652957855711262) (lf 4094074909) (lf 4094074909)) (node (lf 7852630117) (lf 1062934733338279944) (lf 7852630117) (lf 7852630117)) (node (lf 3359067) (lf 91268860657676) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1597575) (lf 3309933) (lf 134149948997646) (lf 1597575)) (node (lf 417827) (lf 6420151563962208682000) (lf 417827) (lf 417827)) (node (lf 516143) (lf 7379508364282998194206) (lf 516143) (lf 516143)) (node (lf 7047274535) (lf 1130504670935449612) (lf 7047274535) (lf 7047274535))) (node (node (lf 92919001325703) (lf 774708756306296856) (lf 135252279214136) (lf 92919001325703)) (node (lf 128105521160359) (lf 8264952072126085890064) (lf 128105521160359) (lf 128105521160359)) (node (lf 128106595147913) (lf 7896125290236420390952) (lf 128106595147913) (lf 128106595147913)) (node (lf 132507192058031) (lf 1044920335768289302) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 87420906365067) (lf 1008895937332641822) (lf 1153055657374416952) (lf 87420906365067)) (node (lf 3020234769) (lf 7379481339386699038744) (lf 3020234769) (lf 3020234769)) (node (lf 1761367) (lf 8265006131814288850990) (lf 1761367) (lf 1761367)) (node (lf 2056435) (lf 140754334040102) (lf 2056435) (lf 2056435))) (node (node (lf 30238650327047) (lf 918833290969448500) (lf 30238650327047) (lf 30238650327047)) (node (lf 35737953542185) (lf 7379472334386467536924) (lf 35737953542185) (lf 35737953542185)) (node (lf 123160135041180) (lf 7896125303430559924288) (lf 123160135041180) (lf 123160135041180)) (node (lf 3309861) (lf 81372987424776) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4630683653) (lf 3391869) (lf 108861583835156) (lf 4630683653)) (node (lf 125906229469349) (lf 7526974222785304559632) (lf 125906229469349) (lf 125906229469349)) (node (lf 140750441922744) (lf 900806792530427934) (lf 140750441922744) (lf 140750441922744)) (node (lf 15503777959) (lf 698140415144149006) (lf 15503777959) (lf 15503777959))) (node (node (lf 7379454317793297612932) (lf 1080953530968047640) (lf 134156257230956) (lf 7379454317793297612932)) (node (lf 15772000427) (lf 8855337954478412857360) (lf 15772000427) (lf 15772000427)) (node (lf 12249124504285601103884) (lf 8855220876281263800364) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 17248952559) (lf 15570526312) (lf 17248952559) (lf 17248952559))) (node (node (lf 6420178585566483398790) (lf 918826693899681832) (lf 1153055660864077932) (lf 6420178585566483398790)) (node (lf 16308936883) (lf 83568521297944) (lf 16308936883) (lf 16308936883)) (node (lf 794711) (lf 900818886352879668) (lf 794711) (lf 794711)) (node (lf 141303352131776) (lf 1062957274601717828) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 13745439023113) (lf 123151745204259) (lf 13745439023113) (lf 13745439023113)) (node (lf 516157) (lf 8264952078723155656732) (lf 516157) (lf 516157)) (node (lf 17248821471) (lf 8855401035659521736776) (lf 17248821471) (lf 17248821471)) (node (lf 3408183) (lf 134149546344456) (lf 3408183) (lf 3408183)))) (node (node (node (lf 2617319431) (lf 734173610343907344) (lf 127553416003606) (lf 2617319431)) (node (lf 127004935774343) (lf 6420223621556246741008) (lf 127004935774343) (lf 127004935774343)) (node (lf 97926681115943859833552900) (lf 7084324435803647606824) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1049465172316979368) (lf 1071941932995690510) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 24740957888517) (lf 900805692213452828) (lf 1153022670682914852) (lf 24740957888517)) (node (lf 1062952877763674252) (lf 8264843990133075312664) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 16040648847) (lf 8265006130714777223212) (lf 16040648847) (lf 16040648847)) (node (lf 958565) (lf 882795697320525860) (lf 958565) (lf 958565))) (node (node (lf 14161191059) (lf 900827139401121836) (lf 14161191059) (lf 14161191059)) (node (lf 103916265447573) (lf 8265060162915189489688) (lf 103916265447573) (lf 103916265447573)) (node (lf 761931) (lf 8265060178308352278580) (lf 761931) (lf 761931)) (node (lf 3227913) (lf 1098987171132375110) (lf 3227913) (lf 3227913))) (node (node (lf 828746454143238280) (lf 1008911876090257472) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1466523) (lf 7896107269240841109532) (lf 1466523) (lf 1466523)) (node (lf 1892515) (lf 16845438984) (lf 1892515) (lf 1892515)) (node (lf 3342661) (lf 9076689871766028861448) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13355901063) (lf 107212048072720) (lf 17181212708) (lf 13355901063)) (node (lf 57728185999399) (lf 774698306382430224) (lf 57728185999399) (lf 57728185999399)) (node (lf 1646665) (lf 7379508369780556333096) (lf 1646665) (lf 1646665)) (node (lf 132507057873069) (lf 1130531059751780372) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 112711552868493) (lf 756694358199435294) (lf 1153051258119880742) (lf 112711552868493)) (node (lf 1071961176664260774) (lf 7527028270378879615000) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 15101173905) (lf 8855446056262632734764) (lf 15101173905) (lf 15101173905)) (node (lf 16577872102) (lf 828753601303609382) (lf 16577872102) (lf 16577872102))) (node (node (lf 86321931657349) (lf 900827139535339566) (lf 86321931657349) (lf 86321931657349)) (node (lf 65424633258023) (lf 7895918118056491204636) (lf 65424633258023) (lf 65424633258023)) (node (lf 1663131) (lf 1080973869248479286) (lf 1663131) (lf 1663131)) (node (lf 3408153) (lf 1099008061853302892) (lf 3408153) (lf 3408153))) (node (node (lf 990895282651873428) (lf 963882483530252364) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 499741) (lf 756691604454309918) (lf 499741) (lf 499741)) (node (lf 7852564517) (lf 1098963530357309448) (lf 7852564517) (lf 7852564517)) (node (lf 3318163) (lf 134149814779916) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 90117) (lf 3514795) (lf 1153012773467504652) (lf 90117)) (node (lf 10551960982613777399830) (lf 123158389325908) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12685058205) (lf 7379472335485979164702) (lf 12685058205) (lf 12685058205)) (node (lf 15638241445) (lf 140754333794312) (lf 15638241445) (lf 15638241445))) (node (node (lf 40133852274697) (lf 1080953530431176720) (lf 129753513033766) (lf 40133852274697)) (node (lf 31338833158153) (lf 7084333429808762830864) (lf 31338833158153) (lf 31338833158153)) (node (lf 4899528713) (lf 963862685005824040) (lf 4899528713) (lf 4899528713)) (node (lf 1080994218402152620) (lf 1098963531162615828) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 6346382602072256233604) (lf 810734798842003486) (lf 9076680890955053170744) (lf 6346382602072256233604)) (node (lf 3154485289) (lf 6420241640352802766872) (lf 3154485289) (lf 3154485289)) (node (lf 16175079569) (lf 864786790262161454) (lf 16175079569) (lf 16175079569)) (node (lf 7986913385) (lf 1130512369261789222) (lf 7986913385) (lf 7986913385))) (node (node (lf 702645114753925252) (lf 963877534318641198) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 93696104730989123407855638) (lf 6641584557038233780252) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 794717) (lf 123151745450038) (lf 794717) (lf 794717)) (node (lf 3473693) (lf 1130538762373087342) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1597587) (lf 3285391) (lf 1153022669206519822) (lf 1597587)) (node (lf 1351717) (lf 7526956208386795044880) (lf 1351717) (lf 1351717)) (node (lf 105565935485086) (lf 900806791724974110) (lf 105565935485086) (lf 105565935485086)) (node (lf 7986798631) (lf 1044920335097200652) (lf 7986798631) (lf 7986798631))) (node (node (lf 110510650499205) (lf 89620398653464) (lf 130855037943876) (lf 110510650499205)) (node (lf 128105521160329) (lf 1008885487811084304) (lf 128105521160329) (lf 128105521160329)) (node (lf 1044945627757707400) (lf 1080956277062533160) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1974385) (lf 1130538756467507222) (lf 1974385) (lf 1974385))) (node (node (lf 9731956871) (lf 774711505823563816) (lf 8707908146763358076998) (lf 9731956871)) (node (lf 4362412049) (lf 8855220865286147522584) (lf 4362412049) (lf 4362412049)) (node (lf 135804116164807) (lf 8855337970971087274030) (lf 135804116164807) (lf 135804116164807)) (node (lf 208914457788476) (lf 1044936279022436408) (lf 208914457788476) (lf 208914457788476))) (node (node (lf 118207768879251) (lf 1008905279020367907) (lf 118207768879251) (lf 118207768879251)) (node (lf 35737953443865) (lf 8855211860285916020764) (lf 35737953443865) (lf 35737953443865)) (node (lf 778327) (lf 1080969471202066496) (lf 778327) (lf 778327)) (node (lf 3309863) (lf 6124994647185017716744) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13221568645) (lf 3539325) (lf 17181081620) (lf 13221568645)) (node (lf 8412490009117514285188) (lf 6346391609265000529936) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 680003) (lf 8265060166213724373022) (lf 680003) (lf 680003)) (node (lf 7047028777) (lf 747682759824424974) (lf 7047028777) (lf 7047028777))) (node (node (lf 2885787659) (lf 878294296783290396) (lf 17181818990) (lf 2885787659)) (node (lf 3020201997) (lf 8265105194513416765456) (lf 3020201997) (lf 3020201997)) (node (lf 130305886822541) (lf 8264952087519248678956) (lf 130305886822541) (lf 130305886822541)) (node (lf 1153054011731837160) (lf 16846274670) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1140957193) (lf 1008898686447255592) (lf 1140957193) (lf 1140957193)) (node (lf 31339638464533) (lf 7527136356769936703512) (lf 31339638464533) (lf 31339638464533)) (node (lf 794709) (lf 7379562419573154644020) (lf 794709) (lf 794709)) (node (lf 3195139) (lf 1130537660042870852) (lf 3195139) (lf 3195139))) (node (node (lf 31337759285257) (lf 131954482479158) (lf 31337759285257) (lf 31337759285257)) (node (lf 11584834534455200006170) (lf 963856087936057372) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 876647) (lf 8855401037858544992332) (lf 876647) (lf 876647)) (node (lf 3522875) (lf 8560027915313891016712) (lf 3522875) (lf 3522875)))) (node (node (node (lf 2617434119) (lf 878296495001272336) (lf 7305658333195195957270) (lf 2617434119)) (node (lf 1035920284480454790) (lf 7527028265980833103888) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1026932878448541828) (lf 8264916056523206393896) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7315742763) (lf 698140415546802196) (lf 7315742763) (lf 7315742763))) (node (node (lf 86321394720907) (lf 85767544397852) (lf 1153051257985663012) (lf 86321394720907)) (node (lf 7449468971) (lf 6641539518842936737816) (lf 7449468971) (lf 7449468971)) (node (lf 1974477) (lf 8265042159511796252716) (lf 1974477) (lf 1974477)) (node (lf 16443654372) (lf 1130531060825522212) (lf 16443654372) (lf 16443654372))) (node (node (lf 15944596496403) (lf 963864884028997667) (lf 15944596496403) (lf 15944596496403)) (node (lf 134702859460757) (lf 8265105198911463276568) (lf 134702859460757) (lf 134702859460757)) (node (lf 1810643) (lf 8855401024664405458996) (lf 1810643) (lf 1810643)) (node (lf 3195149) (lf 1062977065811017832) (lf 3195149) (lf 3195149))) (node (node (lf 1286299) (lf 109962102210632) (lf 1286299) (lf 1286299)) (node (lf 9224227824150015983770) (lf 8855355975473992138780) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1990819) (lf 1130504670667014152) (lf 1990819) (lf 1990819)) (node (lf 3293511) (lf 1153051256106614792) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1138821) (lf 3178857) (lf 91268994875406) (lf 1138821)) (node (lf 999886538786652302) (lf 1008923977362178134) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4362592303) (lf 8264916051025648255006) (lf 4362592303) (lf 4362592303)) (node (lf 16443547845) (lf 698140415009931276) (lf 16443547845) (lf 16443547845))) (node (node (lf 79791760605864921497911300) (lf 702645109250031640) (lf 17181229094) (lf 79791760605864921497911300)) (node (lf 7046897705) (lf 7895990169053459496976) (lf 7046897705) (lf 7046897705)) (node (lf 57729259970569) (lf 7896071247040891846696) (lf 57729259970569) (lf 57729259970569)) (node (lf 1080994217999302828) (lf 738675561106538518) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 7527046286980775231620) (lf 900827138461597726) (lf 9003056044246666379320) (lf 7527046286980775231620)) (node (lf 4362461225) (lf 7379472332187444281368) (lf 4362461225) (lf 4362461225)) (node (lf 16309182611) (lf 963865983540707374) (lf 16309182611) (lf 16309182611)) (node (lf 7986815033) (lf 1130533259983028262) (lf 7986815033) (lf 7986815033))) (node (node (lf 810733705035423876) (lf 1008913530592428078) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 31339772813337) (lf 756690504942682140) (lf 31339772813337) (lf 31339772813337)) (node (lf 6241820701) (lf 1080987063388209206) (lf 6241820701) (lf 6241820701)) (node (lf 3408159) (lf 140754334679156) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1409359877) (lf 3482023) (lf 9076870019049658892302) (lf 1409359877)) (node (lf 88255274378863047984037892) (lf 5829873768000938803216) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1441187619047702584) (lf 1008893184392478750) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15638257863) (lf 1130534357749841932) (lf 15638257863) (lf 15638257863))) (node (node (lf 92919001391241) (lf 918841536568459288) (lf 127556637229126) (lf 92919001391241)) (node (lf 1044936279962468488) (lf 864770298930003984) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1679437) (lf 6641611587432091074604) (lf 1679437) (lf 1679437)) (node (lf 7584194665) (lf 16845684774) (lf 7584194665) (lf 7584194665))) (node (node (lf 96217938911371) (lf 810740302842593320) (lf 9076897071433748742214) (lf 96217938911371)) (node (lf 11215908652483279650832) (lf 810731501447970840) (lf 11215908652483279650832) (lf 11215908652483279650832)) (node (lf 999917328870719638) (lf 8855355985369596788782) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 210014640521278) (lf 1130537659237564472) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 118208171532435) (lf 1080962877555081268) (lf 118208171532435) (lf 118208171532435)) (node (lf 106115288703129) (lf 783712102706954268) (lf 106115288703129) (lf 106115288703129)) (node (lf 1843423) (lf 918844280784126024) (lf 1843423) (lf 1843423)) (node (lf 3211569) (lf 91268592222216) (lf 3211569) (lf 3211569)))) (node (node (node (lf 11074183301) (lf 3441023) (lf 8560117993903508357140) (lf 11074183301)) (node (lf 30239724216359) (lf 7084261372214724771856) (lf 30239724216359) (lf 30239724216359)) (node (lf 1728707) (lf 1080950779504394270) (lf 1728707) (lf 1728707)) (node (lf 128108608430249) (lf 882790748645785614) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 11476787339) (lf 878297595318222876) (lf 6789149506826970382372) (lf 11476787339)) (node (lf 95119232770189) (lf 6420169582758764707864) (lf 95119232770189) (lf 95119232770189)) (node (lf 1827015) (lf 94563637575724) (lf 1827015) (lf 1827015)) (node (lf 16443662547) (lf 16846340214) (lf 16443662547) (lf 16443662547))) (node (node (lf 9731956873) (lf 783720904101576748) (lf 9731956873) (lf 9731956873)) (node (lf 93089501971846011145191444) (lf 8855301930079440338968) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 696345) (lf 8265006135112823734324) (lf 696345) (lf 696345)) (node (lf 3293443) (lf 140754334285892) (lf 3293443) (lf 3293443))) (node (node (lf 84122774184073) (lf 900827140743299136) (lf 84122774184073) (lf 84122774184073)) (node (lf 1548443) (lf 7527136358968959959068) (lf 1548443) (lf 1548443)) (node (lf 1925349) (lf 1080987063388209236) (lf 1925349) (lf 1925349)) (node (lf 3506497) (lf 8560036922513145774088) (lf 3506497) (lf 3506497)))) (node (node (node (lf 10134560903) (lf 89619861782544) (lf 1153052356557783062) (lf 10134560903)) (node (lf 31338833174565) (lf 8855193839290336739344) (lf 31338833174565) (lf 31338833174565)) (node (lf 12027736542807803314182) (lf 7379481348182792060968) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1941613) (lf 1130494775867523092) (lf 1941613) (lf 1941613))) (node (node (lf 112710479093899) (lf 963877533110681628) (lf 1153056755543883812) (lf 112710479093899)) (node (lf 7449468943) (lf 7526983234382605828120) (lf 7449468943) (lf 7449468943)) (node (lf 1646737) (lf 8265060173910305767468) (lf 1646737) (lf 1646737)) (node (lf 16443539636) (lf 1130534359360454692) (lf 16443539636) (lf 16443539636))) (node (node (lf 29139004465157) (lf 1080958479508570156) (lf 29139004465157) (lf 29139004465157)) (node (lf 9002857885867424759956) (lf 6346391615862070296604) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1827027) (lf 963875879145439286) (lf 1827027) (lf 1827027)) (node (lf 3211535) (lf 1099005862830047336) (lf 3211535) (lf 3211535))) (node (node (lf 1286173) (lf 1008916274136809539) (lf 1286173) (lf 1286173)) (node (lf 4362575901) (lf 8265105201110486532124) (lf 4362575901) (lf 4362575901)) (node (lf 7852597349) (lf 1130512367248523272) (lf 7852597349) (lf 7852597349)) (node (lf 3490125) (lf 78074720927756) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1138823) (lf 3178861) (lf 127552879132686) (lf 1138823)) (node (lf 303139) (lf 5829855753602429288464) (lf 303139) (lf 303139)) (node (lf 4228309023) (lf 783713202218582046) (lf 4228309023) (lf 4228309023)) (node (lf 7449944167) (lf 747682759690207244) (lf 7449944167) (lf 7449944167))) (node (node (lf 84122371432583) (lf 878288798956634136) (lf 129754720993336) (lf 84122371432583)) (node (lf 92919941079177) (lf 7379508356586416799760) (lf 92919941079177) (lf 92919941079177)) (node (lf 110514274869385) (lf 7896107275837910876200) (lf 110514274869385) (lf 110514274869385)) (node (lf 13503521126143666995246) (lf 1130511268676403222) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 25840603750411) (lf 89620801552414) (lf 1153051259327840312) (lf 25840603750411)) (node (lf 7583834159) (lf 8855211858086892765208) (lf 7583834159) (lf 7583834159)) (node (lf 7852433429) (lf 7527136368864564609070) (lf 7852433429) (lf 7852433429)) (node (lf 958521) (lf 1130537658029604902) (lf 958521) (lf 958521))) (node (node (lf 47832447000599) (lf 864790095440904244) (lf 47832447000599) (lf 47832447000599)) (node (lf 4362543159) (lf 6641602571436743295004) (lf 4362543159) (lf 4362543159)) (node (lf 15101305037) (lf 8265042170506912530496) (lf 15101305037) (lf 15101305037)) (node (lf 3178789) (lf 78074452492296) (lf 3178789) (lf 3178789)))) (node (node (node (lf 2483134469) (lf 3187075) (lf 90169885884436) (lf 2483134469)) (node (lf 95119098552453) (lf 6641530507245635469328) (lf 95119098552453) (lf 95119098552453)) (node (lf 1153027620231151800) (lf 7896071241543333707806) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16040911015) (lf 1130538755796418572) (lf 16040911015) (lf 16040911015))) (node (node (lf 6198790635083801870468) (lf 963877532842246168) (lf 134155988795496) (lf 6198790635083801870468)) (node (lf 90068884478223274941366282) (lf 900799095949033488) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12249052438445024641036) (lf 783720898799976492) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 16175194349) (lf 16845930564) (lf 16175194349) (lf 16175194349))) (node (node (lf 10671480967) (lf 864783498371137576) (lf 9076897090125446414440) (lf 10671480967)) (node (lf 1466419) (lf 864774695634255896) (lf 1466419) (lf 1466419)) (node (lf 9076798001593970114710) (lf 8265105211006091182126) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17248944352) (lf 1130512371275055172) (lf 17248944352) (lf 17248944352))) (node (node (lf 963853893275631750) (lf 5637693494) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 105565532881048) (lf 7379508363183486566428) (lf 105565532881048) (lf 105565532881048)) (node (lf 1826975) (lf 1008916274136907848) (lf 1826975) (lf 1826975)) (node (lf 3391797) (lf 127552476479496) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1105927) (lf 878285499884830736) (lf 91269531746326) (lf 1105927)) (node (lf 88859811120682653817520134) (lf 8264852992934283558928) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 97926090784102505085681668) (lf 6420241649148895789096) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1080992019110461640) (lf 1044920335231418382) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 24740957921293) (lf 107212853133340) (lf 1153012775078117412) (lf 24740957921293)) (node (lf 846771849111306380) (lf 7379400274593406222360) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1958031) (lf 7527136367765052981292) (lf 1958031) (lf 1958031)) (node (lf 16309182643) (lf 747687708499165220) (lf 16309182643) (lf 16309182643))) (node (node (lf 1543675923) (lf 94568939175980) (lf 1543675923) (lf 1543675923)) (node (lf 101716973740197) (lf 8855337958876459368472) (lf 101716973740197) (lf 101716973740197)) (node (lf 598041) (lf 8855337974269622157364) (lf 598041) (lf 598041)) (node (lf 3547567) (lf 1130533262130511942) (lf 3547567) (lf 3547567))) (node (node (lf 828746454143238280) (lf 107215269298240) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1564827) (lf 8855301932278463594524) (lf 1564827) (lf 1564827)) (node (lf 1925351) (lf 698136016694919176) (lf 1925351) (lf 1925351)) (node (lf 3195205) (lf 1153029265873731592) (lf 3195205) (lf 3195205)))) (node (node (node (lf 11208351879) (lf 918823943845543952) (lf 129753378816036) (lf 11208351879)) (node (lf 2751782921) (lf 7084324422609508073488) (lf 2751782921) (lf 2751782921)) (node (lf 15503909063) (lf 8264925063722461151272) (lf 15503909063) (lf 15503909063)) (node (lf 62129722466349) (lf 891797948303196180) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 112709673787525) (lf 1080953531236483100) (lf 9003056034351061729318) (lf 112709673787525)) (node (lf 131404458746023) (lf 8855148807692109463576) (lf 131404458746023) (lf 131404458746023)) (node (lf 15101173961) (lf 1080958476085788716) (lf 15101173961) (lf 15101173961)) (node (lf 7986667575) (lf 1130538757407031332) (lf 7986667575) (lf 7986667575))) (node (node (lf 86321931657363) (lf 107214061092910) (lf 86321931657363) (lf 86321931657363)) (node (lf 31339772698647) (lf 7379409283991684235292) (lf 31339772698647) (lf 31339772698647)) (node (lf 2056403) (lf 109956800512054) (lf 2056403) (lf 2056403)) (node (lf 3277077) (lf 1071986464089030764) (lf 3277077) (lf 3277077))) (node (node (lf 103914386137229) (lf 112155823800387) (lf 103914386137229) (lf 103914386137229)) (node (lf 499765) (lf 6420223629252828135454) (lf 499765) (lf 499765)) (node (lf 7315693637) (lf 1130533257969762312) (lf 7315693637) (lf 7315693637)) (node (lf 3391835) (lf 101164465455116) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1204363) (lf 3342701) (lf 135249460641806) (lf 1204363)) (node (lf 1351843) (lf 6641512492847125954576) (lf 1351843) (lf 1351843)) (node (lf 516127) (lf 7527082316872943042590) (lf 516127) (lf 516127)) (node (lf 7986864231) (lf 882790748511567884) (lf 7986864231) (lf 7986864231))) (node (node (lf 110511187370119) (lf 783709901133471768) (lf 17181376568) (lf 110511187370119)) (node (lf 128104447402121) (lf 900799095143579664) (lf 128104447402121) (lf 128104447402121)) (node (lf 15638012101) (lf 8265060171711282511912) (lf 15638012101) (lf 15638012101)) (node (lf 16175194287) (lf 1130531059885998102) (lf 16175194287) (lf 16175194287))) (node (node (lf 96216999387275) (lf 1008893184392585246) (lf 1153049061109858372) (lf 96216999387275)) (node (lf 7583670313) (lf 7527055291976643887128) (lf 7583670313) (lf 7583670313)) (node (lf 7986667591) (lf 8855301942174068244526) (lf 7986667591) (lf 7986667591)) (node (lf 2056427) (lf 882806692436803640) (lf 2056427) (lf 2056427))) (node (node (lf 47832447049751) (lf 98961684070435) (lf 47832447049751) (lf 47832447049751)) (node (lf 35737953542169) (lf 7527046286976412385308) (lf 35737953542169) (lf 35737953542169)) (node (lf 1826911) (lf 8265060184905422045248) (lf 1826911) (lf 1826911)) (node (lf 3326245) (lf 6051198663690790535176) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4630814725) (lf 3416479) (lf 129752305074196) (lf 4630814725)) (node (lf 99517413499013) (lf 702640712344371216) (lf 99517413499013) (lf 99517413499013)) (node (lf 140750441906360) (lf 7896107270340352737310) (lf 140750441906360) (lf 140750441906360)) (node (lf 1908841) (lf 1130485979371716622) (lf 1908841) (lf 1908841))) (node (node (lf 7379454317793767399558) (lf 734173611149213724) (lf 135255768875116) (lf 7379454317793767399558)) (node (lf 11745452171) (lf 918813494458548240) (lf 11745452171) (lf 11745452171)) (node (lf 15906480325) (lf 7379508371979579588652) (lf 15906480325) (lf 15906480325)) (node (lf 141303419347177) (lf 16846225512) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1187857) (lf 918841537642201128) (lf 9076897093423981297774) (lf 1187857)) (node (lf 16308920467) (lf 963853888912801816) (lf 16308920467) (lf 16308920467)) (node (lf 712777) (lf 98961684086836) (lf 712777) (lf 712777)) (node (lf 141303352131776) (lf 1130533261996294212) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 31337759301653) (lf 123156241842230) (lf 31337759301653) (lf 31337759301653)) (node (lf 499763) (lf 8855247889082935050268) (lf 499763) (lf 499763)) (node (lf 17248821469) (lf 8855446071655795523656) (lf 17248821469) (lf 17248821469)) (node (lf 3424567) (lf 135249057988616) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4764803079) (lf 878288798419763216) (lf 130851950936086) (lf 4764803079)) (node (lf 127005338427527) (lf 6641584550441164013584) (lf 127005338427527) (lf 127005338427527)) (node (lf 1026932878649893058) (lf 7379472340983537303592) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1080992019110232232) (lf 1130534357884059662) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 42333143932933) (lf 900827138327379996) (lf 1153030367264423972) (lf 42333143932933)) (node (lf 1062952877763625100) (lf 8855139800492854706200) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 16040845455) (lf 8855301941074556616748) (lf 16040845455) (lf 16040845455)) (node (lf 958549) (lf 1130511269615927332) (lf 958549) (lf 958549))) (node (node (lf 12013723795) (lf 918828887084204067) (lf 12013723795) (lf 12013723795)) (node (lf 101716973625493) (lf 8855355973274968883224) (lf 101716973625493) (lf 101716973625493)) (node (lf 778315) (lf 963869282075836468) (lf 778315) (lf 778315)) (node (lf 3260681) (lf 1130537660177088582) (lf 3260681) (lf 3260681))) (node (node (lf 101165338640520) (lf 1008913531800387648) (lf 101165338640520) (lf 101165338640520)) (node (lf 2056371) (lf 8265042150715703230492) (lf 2056371) (lf 2056371)) (node (lf 1990891) (lf 738675560167014408) (lf 1990891) (lf 1990891)) (node (lf 3162439) (lf 1153030365385375752) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13356032135) (lf 1008885487810928656) (lf 101166210285606) (lf 13356032135)) (node (lf 57727112241161) (lf 7895981161854204739600) (lf 57727112241161) (lf 57727112241161)) (node (lf 4899528773) (lf 810740297540993064) (lf 4899528773) (lf 4899528773)) (node (lf 130307900154029) (lf 1062934734143586324) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 95118293049477) (lf 774708756708950046) (lf 1153052357631524902) (lf 95118293049477)) (node (lf 1071952929991475342) (lf 756688305919426584) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 16174915729) (lf 7084360467899201519662) (lf 16174915729) (lf 16174915729)) (node (lf 16577872086) (lf 1130504672680280102) (lf 16577872086) (lf 16577872086))) (node (node (lf 99516339658901) (lf 918829992434565166) (lf 99516339658901) (lf 99516339658901)) (node (lf 65424633258007) (lf 8264852999531353325596) (lf 65424633258007) (lf 65424633258007)) (node (lf 9224371956932425629850) (lf 112155823800374) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3424537) (lf 1130537662727225452) (lf 3424537) (lf 3424537))) (node (node (lf 990895282651873420) (lf 1080976071694614604) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12953559221) (lf 7895963155152276619294) (lf 12953559221) (lf 12953559221)) (node (lf 6778560549) (lf 1130537656016338952) (lf 6778560549) (lf 6778560549)) (node (lf 3375457) (lf 135249326424076) (lf 3375457) (lf 3375457)))))) (node (node (node (node (node (lf 90119) (lf 3539297) (lf 1153052355886694412) (lf 90119)) (node (lf 10551960982613777399822) (lf 131948912214083) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12684992669) (lf 7527046288075924013086) (lf 12684992669) (lf 12684992669)) (node (lf 16443613413) (lf 698136016963354636) (lf 16443613413) (lf 16443613413))) (node (node (lf 40134926016521) (lf 1080943082922860560) (lf 130853024677926) (lf 40134926016521)) (node (lf 57728185999397) (lf 7379481334988652527632) (lf 57728185999397) (lf 57728185999397)) (node (lf 57729259986953) (lf 1008898681950617640) (lf 57729259986953) (lf 57729259986953)) (node (lf 8855504637150434525356) (lf 1130537656821645332) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 7526974222789667537028) (lf 89620801306654) (lf 1153029269094957112) (lf 7526974222789667537028)) (node (lf 4362461229) (lf 6641602569237720039448) (lf 4362461229) (lf 4362461229)) (node (lf 1080987069563076752) (lf 900815587817996334) (lf 1080987069563076752) (lf 1080987069563076752)) (node (lf 974965) (lf 1044926383417786406) (lf 974965) (lf 974965))) (node (node (lf 810733705035423890) (lf 1008901980485435427) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 1515577) (lf 756690502929416220) (lf 1515577) (lf 1515577)) (node (lf 6510321693) (lf 131948912214070) (lf 6510321693) (lf 6510321693)) (node (lf 3490077) (lf 140753461534830) (lf 3490077) (lf 3490077)))) (node (node (node (lf 7158066364012550996100) (lf 3309935) (lf 1153029266276384782) (lf 7158066364012550996100)) (node (lf 29140078370853) (lf 684626313834856464) (lf 29140078370853) (lf 29140078370853)) (node (lf 1581121) (lf 918821190502891550) (lf 1581121) (lf 1581121)) (node (lf 6912794663) (lf 1130531059214909452) (lf 6912794663) (lf 6912794663))) (node (node (lf 92919001325701) (lf 864774695634100248) (lf 134153572876356) (lf 92919001325701)) (node (lf 828755251310133384) (lf 1080943082922754064) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1679563) (lf 8265105207707556298792) (lf 1679563) (lf 1679563)) (node (lf 62129856946281) (lf 11007123492) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 96217938927759) (lf 878296496611885096) (lf 1153049061244076102) (lf 96217938927759)) (node (lf 7583834153) (lf 810731499434704920) (lf 7583834153) (lf 7583834153)) (node (lf 118211661586583) (lf 918829987132964910) (lf 118211661586583) (lf 118211661586583)) (node (lf 1711431637323710524) (lf 1130531062167699512) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 87421443301511) (lf 1008905283517022260) (lf 87421443301511) (lf 87421443301511)) (node (lf 4362543145) (lf 783712100693688348) (lf 4362543145) (lf 4362543145)) (node (lf 6376054815) (lf 8265105220901695832128) (lf 6376054815) (lf 6376054815)) (node (lf 3326247) (lf 7305586267904576503816) (lf 3326247) (lf 3326247)))) (node (node (node (lf 10000375941) (lf 3359103) (lf 7305649324896429572116) (lf 10000375941)) (node (lf 8412526037914533249156) (lf 6420178585559972954128) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1614019) (lf 8855355976573503766558) (lf 1614019) (lf 1614019)) (node (lf 108807456308923179341512744) (lf 1130494775464869902) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 9597722763) (lf 774708756574732316) (lf 135256305746036) (lf 9597722763)) (node (lf 7315234853) (lf 8855446040869469945872) (lf 7315234853) (lf 7315234853)) (node (lf 8707854107422429315212) (lf 8855247897879028072492) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1990771) (lf 16375832692) (lf 1990771) (lf 1990771))) (node (node (lf 1224988445433233416) (lf 1008913530189774888) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 64325255864357) (lf 864774696976515096) (lf 64325255864357) (lf 64325255864357)) (node (lf 6510256153) (lf 7527136372163099492404) (lf 6510256153) (lf 6510256153)) (node (lf 3219847) (lf 1107993270875504708) (lf 3219847) (lf 3219847))) (node (node (lf 1677893641) (lf 900825483422728227) (lf 1677893641) (lf 1677893641)) (node (lf 1564861) (lf 1008892084880850972) (lf 1564861) (lf 1564861)) (node (lf 843811) (lf 8855446073854818779212) (lf 843811) (lf 843811)) (node (lf 3350935) (lf 9002749773083725561864) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4764917767) (lf 783715955024183312) (lf 9076545764274534137878) (lf 4764917767)) (node (lf 1035923583015338118) (lf 756683907872915472) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1630279) (lf 8855211866882985787432) (lf 1630279) (lf 1630279)) (node (lf 16040960235) (lf 10403086356) (lf 16040960235) (lf 16040960235))) (node (node (lf 95117487743115) (lf 89620667334684) (lf 1153052357497307172) (lf 95117487743115)) (node (lf 3154436111) (lf 711652307632373784) (lf 3154436111) (lf 3154436111)) (node (lf 1679505) (lf 8855337969871575646252) (lf 1679505) (lf 1679505)) (node (lf 134706416615604) (lf 1062939682415673380) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 29139004497941) (lf 963864889196724268) (lf 29139004497941) (lf 29139004497941)) (node (lf 134702322458773) (lf 8855401009271242670104) (lf 134702322458773) (lf 134702322458773)) (node (lf 1810635) (lf 8855446060660679245876) (lf 1810635) (lf 1810635)) (node (lf 3244301) (lf 1130533264412213352) (lf 3244301) (lf 3244301))) (node (node (lf 1302683) (lf 109956800512067) (lf 1302683) (lf 1302683)) (node (lf 1548349) (lf 963856087936303132) (lf 1548349) (lf 1548349)) (node (lf 8929278100447367282850) (lf 882790748243132424) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3342663) (lf 1153052355618258952) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1204357) (lf 3211625) (lf 101164599672846) (lf 1204357)) (node (lf 999903581552459926) (lf 1080987066810892384) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4362592287) (lf 8855211861385427648542) (lf 4362592287) (lf 4362592287)) (node (lf 16443547813) (lf 10403020812) (lf 16443547813) (lf 16443547813))) (node (node (lf 79791760605869319544422404) (lf 878287699444989976) (lf 107764488110136) (lf 79791760605869319544422404)) (node (lf 7046766601) (lf 8264925050528321617936) (lf 7046766601) (lf 7046766601)) (node (lf 7047028745) (lf 8265006128515753967656) (lf 7047028745) (lf 7047028745)) (node (lf 1957999) (lf 747682760361295894) (lf 1957999) (lf 1957999))) (node (node (lf 7527046286980976582788) (lf 918823944785068062) (lf 9076843020541638803512) (lf 7527046286980976582788)) (node (lf 3154452497) (lf 7527046284777389129752) (lf 3154452497) (lf 3154452497)) (node (lf 64327135158293) (lf 1008901980485500974) (lf 64327135158293) (lf 64327135158293)) (node (lf 974905) (lf 1071947981182058534) (lf 974905) (lf 974905))) (node (node (lf 1237015) (lf 1080959579020197934) (lf 1237015) (lf 1237015)) (node (lf 3825655861) (lf 7895963154052764991516) (lf 3825655861) (lf 3825655861)) (node (lf 761933) (lf 7527172407557188288576) (lf 761933) (lf 761933)) (node (lf 3440927) (lf 140753998405750) (lf 3440927) (lf 3440927)))) (node (node (node (lf 2483101701) (lf 3252619) (lf 1153052356020912142) (lf 2483101701)) (node (lf 88255274414891845003001860) (lf 6198808649475800924176) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 141300197744825) (lf 1080950779504148510) (lf 141300197744825) (lf 141300197744825)) (node (lf 15638257831) (lf 1098963530625744908) (lf 15638257831) (lf 15638257831))) (node (node (lf 110511187435657) (lf 89620398899224) (lf 135253218738246) (lf 110511187435657)) (node (lf 1044936279962452104) (lf 8265006115321614434320) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 59928551710733) (lf 7084333445201925619756) (lf 59928551710733) (lf 59928551710733)) (node (lf 1657386792662171752) (lf 12349300792) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 10671480971) (lf 92362600939555) (lf 1153055658313941062) (lf 10671480971)) (node (lf 11216124835161132335144) (lf 7896017195049270280216) (lf 11216124835161132335144) (lf 11216124835161132335144)) (node (lf 1108007568553951382) (lf 963865983540953134) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 210014103650366) (lf 1130538758749208632) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 118208171532423) (lf 105564055535670) (lf 118208171532423) (lf 118208171532423)) (node (lf 101716973658265) (lf 7895990175650529263644) (lf 101716973658265) (lf 101716973658265)) (node (lf 15101321375) (lf 8265060189303468556360) (lf 15101321375) (lf 15101321375)) (node (lf 3244337) (lf 101164197019656) (lf 3244337) (lf 3244337)))) (node (node (node (lf 13221666949) (lf 3506559) (lf 9002839851673342902292) (lf 13221666949)) (node (lf 88858040197222780681601030) (lf 7379409277394614468624) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1613893) (lf 8265105202209998159902) (lf 1613893) (lf 1613893)) (node (lf 132506789388457) (lf 1130511268139532302) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 7453250302387237781643) (lf 810737553593761820) (lf 8560036937906308562980) (lf 7453250302387237781643)) (node (lf 103915460010125) (lf 6641530511643681980440) (lf 103915460010125) (lf 103915460010125)) (node (lf 1958087) (lf 963864884029079596) (lf 1958087) (lf 1958087)) (node (lf 16443662515) (lf 2097179) (lf 16443662515) (lf 16443662515))) (node (node (lf 9731940489) (lf 878297596391964716) (lf 9731940489) (lf 9731940489)) (node (lf 93091568025198314593337380) (lf 900803493995544600) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 794697) (lf 7527172400960118521908) (lf 794697) (lf 794697)) (node (lf 3350935) (lf 1044943975603830854) (lf 3350935) (lf 3350935))) (node (node (lf 101715094462613) (lf 918839888039215168) (lf 101715094462613) (lf 101715094462613)) (node (lf 2056381) (lf 864776895999770652) (lf 2056381) (lf 2056381)) (node (lf 1990885) (lf 8855446079352376918102) (lf 1990885) (lf 1990885)) (node (lf 3522881) (lf 9002758780282980319240) (lf 3522881) (lf 3522881)))) (node (node (node (lf 11208302727) (lf 864780748316999696) (lf 91270471270436) (lf 11208302727)) (node (lf 22542605918217) (lf 6420241635954756255760) (lf 22542605918217) (lf 22542605918217)) (node (lf 98531217821732469624815622) (lf 7527055300772736909352) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7315742765) (lf 828747553519894548) (lf 7315742765) (lf 7315742765))) (node (node (lf 112711552835723) (lf 1008895937198424092) (lf 8560118003799113007142) (lf 112711552835723)) (node (lf 61026049810471) (lf 711652309645639704) (lf 61026049810471) (lf 61026049810471)) (node (lf 1974497) (lf 8855355984270085161004) (lf 1974497) (lf 1974497)) (node (lf 2023543) (lf 1098968479434702884) (lf 2023543) (lf 2023543))) (node (node (lf 46732801187861) (lf 1080971124496269356) (lf 46732801187861) (lf 46732801187861)) (node (lf 9002839869819446395028) (lf 6641539521041959993372) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 2056415) (lf 1008911876090232886) (lf 2056415) (lf 2056415)) (node (lf 3244303) (lf 1130537662458789992) (lf 3244303) (lf 3244303))) (node (node (lf 10478164998020038606868) (lf 1080973869248479299) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 532541) (lf 8855401011470265925660) (lf 532541) (lf 532541)) (node (lf 7047258181) (lf 1044920334828765192) (lf 7047258181) (lf 7047258181)) (node (lf 3375445) (lf 81373255860236) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1204359) (lf 3195245) (lf 129751902421006) (lf 1204359)) (node (lf 319523) (lf 6198790635077291409424) (lf 319523) (lf 319523)) (node (lf 516151) (lf 7895990176750040891422) (lf 516151) (lf 516151)) (node (lf 7986815079) (lf 1130494775330652172) (lf 7986815079) (lf 7986815079))) (node (node (lf 92918464454791) (lf 756694357796782104) (lf 130854232637496) (lf 92918464454791)) (node (lf 128104447402149) (lf 7527082309176361648144) (lf 128104447402149) (lf 128104447402149)) (node (lf 15638012103) (lf 8265042157312772997160) (lf 15638012103) (lf 15638012103)) (node (lf 132507192090799) (lf 891797948437413910) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 81604190059559036492267526) (lf 86867056287774) (lf 1153052358839484472) (lf 81604190059559036492267526)) (node (lf 7583686673) (lf 783709901670432792) (lf 7583686673) (lf 7583686673)) (node (lf 64327135043605) (lf 864786791604420654) (lf 64327135043605) (lf 64327135043605)) (node (lf 860217) (lf 1130538757541249062) (lf 860217) (lf 860217))) (node (node (lf 30238650327059) (lf 900818892459933748) (lf 30238650327059) (lf 30238650327059)) (node (lf 3825655849) (lf 774704901438930972) (lf 3825655849) (lf 3825655849)) (node (lf 15101304989) (lf 8855337980866691924032) (lf 15101304989) (lf 15101304989)) (node (lf 3195173) (lf 7305550239107557474312) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4630618117) (lf 3219847) (lf 91269397528596) (lf 4630618117)) (node (lf 125905692598437) (lf 702640710331105296) (lf 125905692598437) (lf 125905692598437)) (node (lf 1153027620231151800) (lf 8265006123018195828766) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16577781959) (lf 140747891376140) (lf 16577781959) (lf 16577781959))) (node (node (lf 7379382255801213173892) (lf 1008895936929988632) (lf 135255500439656) (lf 7379382255801213173892)) (node (lf 11745468587) (lf 7896107262643771342864) (lf 11745468587) (lf 11745468587)) (node (lf 12249124496039062568972) (lf 7895990184446622285868) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 141303419363561) (lf 13288824902) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 11745222791) (lf 878307491728326696) (lf 1153056760107286632) (lf 11745222791)) (node (lf 3691421747) (lf 900803493190090776) (lf 3691421747) (lf 3691421747)) (node (lf 6510272597) (lf 8855401021365870575662) (lf 6510272597) (lf 6510272597)) (node (lf 17248944320) (lf 1044942876092203076) (lf 17248944320) (lf 17248944320))) (node (node (lf 963857191877664902) (lf 117658683621430) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 101716906541208) (lf 810733700471226396) (lf 101716906541208) (lf 101716906541208)) (node (lf 1843297) (lf 1080973869248577608) (lf 1843297) (lf 1843297)) (node (lf 3424565) (lf 129751499767816) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1006706695) (lf 734172510832263184) (lf 107762206408726) (lf 1006706695)) (node (lf 96218610196615) (lf 8855148803294062952464) (lf 96218610196615) (lf 96218610196615)) (node (lf 97926681079912863791333380) (lf 6641602578033813061672) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1080992019110461608) (lf 1130531059349127182) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 42333143965709) (lf 864780749122306076) (lf 8560118002699601379364) (lf 42333143965709)) (node (lf 1062952877763674276) (lf 7526974227183351070744) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 13624729743) (lf 864785692092792876) (lf 13624729743) (lf 13624729743)) (node (lf 9224480056519836713138) (lf 1130494776941264932) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10134659219) (lf 107213926875180) (lf 10134659219) (lf 10134659219)) (node (lf 101716973740181) (lf 918817892505059352) (lf 101716973740181) (lf 101716973740181)) (node (lf 12691792315561036808216) (lf 918833285667848244) (lf 12691792315561036808216) (lf 12691792315561036808216)) (node (lf 3178761) (lf 1071965573368102982) (lf 3178761) (lf 3178761))) (node (node (lf 84122707067016) (lf 963875879145439267) (lf 84122707067016) (lf 84122707067016)) (node (lf 2056383) (lf 7527172387765978988572) (lf 2056383) (lf 2056383)) (node (lf 1990887) (lf 698139315229851656) (lf 1990887) (lf 1990887)) (node (lf 3227973) (lf 8707754990291166740488) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13355835527) (lf 918841536031588368) (lf 134151425392676) (lf 13355835527)) (node (lf 7046766631) (lf 7379472327789397770256) (lf 7046766631) (lf 7046766631)) (node (lf 14430036103) (lf 8855220874082240544808) (lf 14430036103) (lf 14430036103)) (node (lf 7315497005) (lf 1130512368053829652) (lf 7315497005) (lf 7315497005))) (node (node (lf 95118293082253) (lf 1080949679992627228) (lf 1153049059096592422) (lf 95118293082253)) (node (lf 131403384938639) (lf 756688303906160664) (lf 131403384938639) (lf 131403384938639)) (node (lf 16174915785) (lf 8265105209906579554348) (lf 16174915785) (lf 16174915785)) (node (lf 7986667575) (lf 140748495478820) (lf 7986667575) (lf 7986667575))) (node (node (lf 99516071190675) (lf 864786796906020910) (lf 99516071190675) (lf 99516071190675)) (node (lf 65424767508519) (lf 7526983236581629083676) (lf 65424767508519) (lf 65424767508519)) (node (lf 1728667) (lf 963880277192015926) (lf 1728667) (lf 1728667)) (node (lf 3211543) (lf 1130534364192292972) (lf 3211543) (lf 3211543))) (node (node (lf 846763051944411276) (lf 112163272949836) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4094009373) (lf 6641584558137745408030) (lf 4094009373) (lf 4094009373)) (node (lf 7315693605) (lf 1071941932593037320) (lf 7315693605) (lf 7315693605)) (node (lf 3473755) (lf 108861046964236) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 1335435) (lf 3162479) (lf 17181032462) (lf 1335435)) (node (lf 1368227) (lf 684626311821590544) (lf 1368227) (lf 1368227)) (node (lf 12953575599) (lf 810734799982854174) (lf 12953575599) (lf 12953575599)) (node (lf 7449927751) (lf 1130511268005314572) (lf 7449927751) (lf 7449927751))) (node (node (lf 110512261111943) (lf 783715955561054232) (lf 108864805060676) (lf 110512261111943)) (node (lf 101716168319113) (lf 918813493921497104) (lf 101716168319113) (lf 101716168319113)) (node (lf 13490495625) (lf 8855355982071061905448) (lf 13490495625) (lf 13490495625)) (node (lf 16040943791) (lf 1130534358420930582) (lf 16040943791) (lf 16040943791))) (node (node (lf 9731956875) (lf 1008913529518686238) (lf 1153051260133146692) (lf 9731956875)) (node (lf 4362444817) (lf 783709903683698712) (lf 4362444817) (lf 4362444817)) (node (lf 5839052823) (lf 7527172397661583638574) (lf 5839052823) (lf 5839052823)) (node (lf 208914994790492) (lf 1130511270958104632) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 84023517438318590189256710) (lf 98966985932852) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 4362543157) (lf 774704903452196892) (lf 4362543157) (lf 4362543157)) (node (lf 6510338135) (lf 8855355995265201438784) (lf 6510338135) (lf 6510338135)) (node (lf 3162407) (lf 6124985639985762959368) (lf 3162407) (lf 3162407)))) (node (node (node (lf 9463472261) (lf 3441021) (lf 130851816718356) (lf 9463472261)) (node (lf 125906229502117) (lf 8264843985735028801552) (lf 125906229502117) (lf 125906229502117)) (node (lf 565315) (lf 8265042151815214858270) (lf 565315) (lf 565315)) (node (lf 7584161865) (lf 10403037198) (lf 7584161865) (lf 7584161865))) (node (node (lf 7379454317793767399556) (lf 711654507528044572) (lf 17181802604) (lf 7379454317793767399556)) (node (lf 15772016811) (lf 8855355968876922372112) (lf 15772016811) (lf 15772016811)) (node (lf 13758931085) (lf 7527082324569524437036) (lf 13758931085) (lf 13758931085)) (node (lf 16175177961) (lf 15838961772) (lf 16175177961) (lf 16175177961))) (node (node (lf 9346855575561) (lf 92369916166184) (lf 1153055660998295662) (lf 9346855575561)) (node (lf 1089970077883973778) (lf 1008889885857595416) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 5839069209) (lf 963869282075590708) (lf 5839069209) (lf 5839069209)) (node (lf 141303352131776) (lf 1071964473856475204) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 1677910037) (lf 123151745310774) (lf 1677910037) (lf 1677910037)) (node (lf 499739) (lf 864776894657511452) (lf 499739) (lf 499739)) (node (lf 140752589668572) (lf 963882476215369804) (lf 140752589668572) (lf 140752589668572)) (node (lf 3359035) (lf 17180983304) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1543626759) (lf 756694357259911184) (lf 135249997512726) (lf 1543626759)) (node (lf 783718705347707014) (lf 756683905859649552) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 918844288368394372) (lf 7527046293573482151976) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1080992018976014504) (lf 1098963530759962638) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 42334217805837) (lf 918823944650850332) (lf 9003056033251550101540) (lf 42334217805837)) (node (lf 1433647) (lf 6198817661073102192664) (lf 1433647) (lf 1433647)) (node (lf 1071978770662473870) (lf 7527172396562072010796) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 958517) (lf 891802896575283236) (lf 958517) (lf 958517))) (node (node (lf 14161207443) (lf 918828892922937388) (lf 14161207443) (lf 14161207443)) (node (lf 134702591025317) (lf 963853888913047576) (lf 134702591025317) (lf 134702591025317)) (node (lf 778267) (lf 1008905279020630068) (lf 778267) (lf 778267)) (node (lf 3293449) (lf 1107994370387132486) (lf 3293449) (lf 3293449))) (node (node (lf 101165338624136) (lf 1080969474624847936) (lf 101165338624136) (lf 101165338624136)) (node (lf 1400987) (lf 8855337961075482624028) (lf 1400987) (lf 1400987)) (node (lf 1925315) (lf 1130493675550572552) (lf 1925315) (lf 1925315)) (node (lf 3211591) (lf 8707908112678497615880) (lf 3211591) (lf 3211591)))) (node (node (node (lf 7305658333200028598407) (lf 1008895936393117712) (lf 107763280150566) (lf 7305658333200028598407)) (node (lf 3825541157) (lf 8264916043329066860560) (lf 3825541157) (lf 3825541157)) (node (lf 57729259987013) (lf 8264952085320225423400) (lf 57729259987013) (lf 57729259987013)) (node (lf 132507057823917) (lf 1130533258775068692) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 112710479093893) (lf 783715955963707422) (lf 9076897053841562697766) (lf 112710479093893)) (node (lf 1071961176664260750) (lf 7895963151853741735960) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16175079625) (lf 810743596075876398) (lf 16175079625) (lf 16175079625)) (node (lf 135805928259798) (lf 882796796832153638) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 99516071190661) (lf 918841538044854318) (lf 99516071190661) (lf 99516071190661)) (node (lf 65424633159703) (lf 8855148809891132719132) (lf 65424633159703) (lf 65424633159703)) (node (lf 1810525) (lf 963882476215304246) (lf 1810525) (lf 1810525)) (node (lf 3375389) (lf 1099009161364930670) (lf 3375389) (lf 3375389))) (node (node (lf 8117414155484147122316) (lf 117653516222531) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12953559213) (lf 8264898036627138740254) (lf 12953559213) (lf 12953559213)) (node (lf 15906709733) (lf 1107970729612066824) (lf 15906709733) (lf 15906709733)) (node (lf 3408225) (lf 17181016076) (lf 3408225) (lf 3408225)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3162467) (lf 82472901722126) (lf 77978150488493595035746308)) (node (lf 86441664369572064459407374) (lf 131954482479188) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1564735) (lf 774706002963824670) (lf 1564735) (lf 1564735)) (node (lf 15906676933) (lf 698139315498287116) (lf 15906676933) (lf 15906676933))) (node (node (lf 79790579942186610048679940) (lf 1080971122617221136) (lf 134151559610406) (lf 79790579942186610048679940)) (node (lf 57727112224777) (lf 7527055287578597376016) (lf 57727112224777) (lf 57727112224777)) (node (lf 7047028805) (lf 1080956277062287400) (lf 7047028805) (lf 7047028805)) (node (lf 1080994218401956012) (lf 10403102742) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 7527046280383705464964) (lf 864780749256523806) (lf 8560181064089500958776) (lf 7527046280383705464964)) (node (lf 3154485265) (lf 774702702415675416) (lf 3154485265) (lf 3154485265)) (node (lf 16309215443) (lf 918829986595913774) (lf 16309215443) (lf 16309215443)) (node (lf 7986913337) (lf 1130531060959739942) (lf 7986913337) (lf 7986913337))) (node (node (lf 810731505810817156) (lf 1008901984982138926) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 35737953558581) (lf 7379454319987958022172) (lf 35737953558581) (lf 35737953558581)) (node (lf 6241820749) (lf 1008923970718318646) (lf 6241820749) (lf 6241820749)) (node (lf 3522845) (lf 1130538762775740532) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1089541) (lf 3342703) (lf 1153030365788028942) (lf 1089541)) (node (lf 88253503491431971867082756) (lf 8264825971336519286800) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4362592313) (lf 86867056181278) (lf 4362592313) (lf 4362592313)) (node (lf 16040927463) (lf 1062934733606715404) (lf 16040927463) (lf 16040927463))) (node (node (lf 110511187370117) (lf 864780748853870616) (lf 135253084520516) (lf 110511187370117)) (node (lf 1044936279962468516) (lf 7379562399781945344016) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1663115) (lf 8855401018067335692328) (lf 1663115) (lf 1663115)) (node (lf 7584211053) (lf 16845668388) (lf 7584211053) (lf 7584211053))) (node (node (lf 10671497359) (lf 783718705078321192) (lf 1153051260267364422) (lf 10671497359)) (node (lf 7583637521) (lf 7084360455804573614104) (lf 7583637521) (lf 7583637521)) (node (lf 135804116066455) (lf 7896125293534955274286) (lf 135804116066455) (lf 135804116066455)) (node (lf 210014640652382) (lf 1071957876786708536) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 118208171548823) (lf 1008905279020490804) (lf 118208171548823) (lf 118208171548823)) (node (lf 4362543129) (lf 7084333436405832597532) (lf 4362543129) (lf 4362543129)) (node (lf 778271) (lf 8855401031261475225664) (lf 778271) (lf 778271)) (node (lf 3326251) (lf 1153003977105915912) (lf 3326251) (lf 3326251)))) (node (node (node (lf 11074117765) (lf 3383707) (lf 7231952420594004721684) (lf 11074117765)) (node (lf 8412526040113556504708) (lf 6641539514444890226704) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1630403) (lf 963857187447930910) (lf 1630403) (lf 1630403)) (node (lf 132506789404873) (lf 828747553117241358) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 11476770955) (lf 878296495806578716) (lf 17181868148) (lf 11476770955)) (node (lf 7315234829) (lf 5829873772398985314328) (lf 7315234829) (lf 7315234829)) (node (lf 1663175) (lf 900814488306368556) (lf 1663175) (lf 1663175)) (node (lf 7986913395) (lf 16846323828) (lf 7986913395) (lf 7986913395))) (node (node (lf 79724190736521) (lf 1080956280485314600) (lf 79724190736521) (lf 79724190736521)) (node (lf 64325255864341) (lf 7896071238244798824472) (lf 64325255864341) (lf 64325255864341)) (node (lf 696393) (lf 864790090139303988) (lf 696393) (lf 696393)) (node (lf 3227907) (lf 1130538759554515012) (lf 3227907) (lf 3227907))) (node (node (lf 3825410057) (lf 900825489529700416) (lf 3825410057) (lf 3825410057)) (node (lf 1548467) (lf 1080949679992520732) (lf 1548467) (lf 1548467)) (node (lf 106994141370981130044981282) (lf 1008923970718318676) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3375425) (lf 1153011673687425032) (lf 3375425) (lf 3375425)))) (node (node (node (lf 4765048839) (lf 878297594512916496) (lf 1153012774138593302) (lf 4765048839)) (node (lf 1384489) (lf 7895963147455695224848) (lf 1384489) (lf 1384489)) (node (lf 12027736550504451858498) (lf 6641611585233067819048) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 15906726059) (lf 738675560972320788) (lf 15906726059) (lf 15906726059))) (node (node (lf 112709673787531) (lf 107212853379100) (lf 9076897052742051069988) (lf 112709673787531)) (node (lf 7449468967) (lf 7084261376612771282968) (lf 7449468967) (lf 7449468967)) (node (lf 1843401) (lf 918828887621337132) (lf 1843401) (lf 1843401)) (node (lf 16443654324) (lf 1130533259848810532) (lf 16443654324) (lf 16443654324))) (node (node (lf 46731190542357) (lf 1008900880973791267) (lf 46731190542357) (lf 46731190542357)) (node (lf 6936804533563976614036) (lf 8855446045267516456984) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 2056413) (lf 900825483422728246) (lf 2056413) (lf 2056413)) (node (lf 3293453) (lf 1071984265065775208) (lf 3293453) (lf 3293453))) (node (node (lf 1269907) (lf 109964249694280) (lf 1269907) (lf 1269907)) (node (lf 4362575925) (lf 1008892084881096732) (lf 4362575925) (lf 4362575925)) (node (lf 1876069) (lf 1130511267736879112) (lf 1876069) (lf 1876069)) (node (lf 3375437) (lf 1153055654153191432) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 1335429) (lf 3309929) (lf 107761669537806) (lf 1335429)) (node (lf 999903581552459918) (lf 1080987068958376032) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 532543) (lf 783713200205316126) (lf 532543) (lf 532543)) (node (lf 15369543845) (lf 16845471756) (lf 15369543845) (lf 15369543845))) (node (node (lf 79791760605869320014209030) (lf 734173610880778264) (lf 108863999754296) (lf 79791760605869320014209030)) (node (lf 57728185999369) (lf 8855220860888101011472) (lf 57728185999369) (lf 57728185999369)) (node (lf 13490512069) (lf 7527172394363048755240) (lf 13490512069) (lf 13490512069)) (node (lf 7584210991) (lf 1130504671606538262) (lf 7584210991) (lf 7584210991))) (node (node (lf 1171471) (lf 918821190502998046) (lf 1153049060304551992) (lf 1171471)) (node (lf 7583686697) (lf 7895981166252251250712) (lf 7583686697) (lf 7583686697)) (node (lf 7852433477) (lf 1080959575597170734) (lf 7852433477) (lf 7852433477)) (node (lf 958569) (lf 1130534359494672422) (lf 958569) (lf 958569))) (node (node (lf 30238650343447) (lf 1080971124630487086) (lf 30238650343447) (lf 30238650343447)) (node (lf 35737953558569) (lf 8264898035527627112476) (lf 35737953558569) (lf 35737953558569)) (node (lf 6241755165) (lf 900825484228100160) (lf 6241755165) (lf 6241755165)) (node (lf 3490079) (lf 140754334695542) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4630585349) (lf 3424633) (lf 1153056754067488782) (lf 4630585349)) (node (lf 88255274414894044026257412) (lf 6346382602065745772560) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 141300197728441) (lf 7379562407478526738462) (lf 141300197728441) (lf 141300197728441)) (node (lf 16577847527) (lf 1130537656284774412) (lf 16577847527) (lf 16577847527))) (node (node (lf 110512261177481) (lf 83568521404440) (lf 17181491270) (lf 110512261177481)) (node (lf 1400875) (lf 8855301925681393827856) (lf 1400875) (lf 1400875)) (node (lf 59928551661581) (lf 7379481350381815316524) (lf 59928551661581) (lf 59928551661581)) (node (lf 132507192107241) (lf 16845832248) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 11745222795) (lf 92369915920424) (lf 1153056757825585222) (lf 11745222795)) (node (lf 11216124825265393434640) (lf 8264952076524132401176) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 1108003719927611542) (lf 1008901980485746734) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1720439936224313406) (lf 140754334187576) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 711652314142883974) (lf 109964249595958) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 106115288604825) (lf 8264925057125391384604) (lf 106115288604825) (lf 106115288604825)) (node (lf 1827031) (lf 8855355999663247949896) (lf 1827031) (lf 1827031)) (node (lf 3309873) (lf 107761266884616) (lf 3309873) (lf 3309873)))) (node (node (node (lf 13221798021) (lf 3539327) (lf 1153030366190682132) (lf 13221798021)) (node (lf 88859811120685952419553314) (lf 7526983229984559317008) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 46734412161093) (lf 8855401012569777553438) (lf 46734412161093) (lf 46734412161093)) (node (lf 128108474212521) (lf 891797947900542990) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 1155085) (lf 878300893853155356) (lf 8781397866791225835556) (lf 1155085)) (node (lf 130303739076749) (lf 702645108377616408) (lf 130303739076749) (lf 130303739076749)) (node (lf 1630351) (lf 1008900880973873196) (lf 1630351) (lf 1630351)) (node (lf 16577880275) (lf 2097307) (lf 16577880275) (lf 16577880275))) (node (node (lf 79724123619464) (lf 810742501865848876) (lf 79724123619464) (lf 79724123619464)) (node (lf 93091568025198314593337364) (lf 7896107267041817853976) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6510157849) (lf 900818887158333492) (lf 6510157849) (lf 6510157849)) (node (lf 3449251) (lf 1130531063107223622) (lf 3449251) (lf 3449251))) (node (node (lf 101715094462601) (lf 105564055699520) (lf 101715094462601) (lf 101715094462601)) (node (lf 1564851) (lf 7896071240443822080028) (lf 1564851) (lf 1564851)) (node (lf 1876163) (lf 698134917183275016) (lf 1876163) (lf 1876163)) (node (lf 3547567) (lf 1153012773199069192) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13355786375) (lf 900809545336029200) (lf 107763145932836) (lf 13355786375)) (node (lf 57727112241189) (lf 6641602564839673528336) (lf 57727112241189) (lf 57727112241189)) (node (lf 12027736550504384708614) (lf 783718699776720936) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7584194637) (lf 882790749048438804) (lf 7584194637) (lf 7584194637))) (node (node (lf 86321394720901) (lf 1008892084880957468) (lf 1153022670817132582) (lf 86321394720901)) (node (lf 61026049777679) (lf 7895918115857467949080) (lf 61026049777679) (lf 61026049777679)) (node (lf 1843345) (lf 963864884029325356) (lf 1843345) (lf 1843345)) (node (lf 974935) (lf 1130537657895387172) (lf 974935) (lf 974935))) (node (node (lf 83417800140907063963435012) (lf 810743601377476654) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 9002857884217955877012) (lf 711654506655629340) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1826971) (lf 1080969471201902646) (lf 1826971) (lf 1826971)) (node (lf 3457297) (lf 1108013062084804712) (lf 3457297) (lf 3457297))) (node (node (lf 10478164998020038606860) (lf 1080973874818842696) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 4094074925) (lf 8855446047466539712540) (lf 4094074925) (lf 4094074925)) (node (lf 7047258149) (lf 1130531058946473992) (lf 7047258149) (lf 7047258149)) (node (lf 3211609) (lf 90169349013516) (lf 3211609) (lf 3211609))))) (node (node (node (node (lf 1335431) (lf 3244397) (lf 130851414065166) (lf 1335431)) (node (lf 352291) (lf 6346364587667236257808) (lf 352291) (lf 352291)) (node (lf 4228243487) (lf 8264925058224903012382) (lf 4228243487) (lf 4228243487)) (node (lf 7047274567) (lf 828747552983023628) (lf 7047274567) (lf 7047274567))) (node (node (lf 110510650499207) (lf 878294296514854936) (lf 134152767569976) (lf 110510650499207)) (node (lf 101716168335497) (lf 810727103401459728) (lf 101716168335497) (lf 101716168335497)) (node (lf 13490512009) (lf 8855337967672552390696) (lf 13490512009) (lf 13490512009)) (node (lf 16175194343) (lf 1130512368188047382) (lf 16175194343) (lf 16175194343))) (node (node (lf 9961448974183116652550) (lf 963877533244899358) (lf 9076897063737167347768) (lf 9961448974183116652550)) (node (lf 4362444841) (lf 7084333434206809341976) (lf 4362444841) (lf 4362444841)) (node (lf 102762974726246480931749908) (lf 7896071250339426730030) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1693418338862825528) (lf 140748629696550) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 47830836371475) (lf 900827139937992756) (lf 47830836371475) (lf 47830836371475)) (node (lf 3825655833) (lf 7084324429206577840156) (lf 3825655833) (lf 3825655833)) (node (lf 14832738461) (lf 918839882737614912) (lf 14832738461) (lf 14832738461)) (node (lf 3227941) (lf 1152999579059339272) (lf 3227941) (lf 3227941)))) (node (node (node (lf 2483200005) (lf 3375485) (lf 107762072190996) (lf 2483200005)) (node (lf 99517145063557) (lf 7379400270195359711248) (lf 99517145063557) (lf 99517145063557)) (node (lf 140750441922748) (lf 7527172388865490616350) (lf 140750441922748) (lf 140750441922748)) (node (lf 16577781927) (lf 698139315632504846) (lf 16577781927) (lf 16577781927))) (node (node (lf 7379454313395251101828) (lf 1008889885857701912) (lf 17181769832) (lf 7379454313395251101828)) (node (lf 11611234443) (lf 8265042144118633463824) (lf 11611234443) (lf 11611234443)) (node (lf 12249124504285601153036) (lf 8264925065921484406828) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16175194345) (lf 16845946950) (lf 16175194345) (lf 16175194345))) (node (node (lf 11745353871) (lf 900827139132686376) (lf 1153052362329145452) (lf 11745353871)) (node (lf 12148170899) (lf 918817891968008216) (lf 12148170899) (lf 12148170899)) (node (lf 712789) (lf 8855446057362144362542) (lf 712789) (lf 712789)) (node (lf 17248813248) (lf 1130531062973005892) (lf 17248813248) (lf 17248813248))) (node (node (lf 1253401) (lf 117660831105078) (lf 1253401) (lf 1253401)) (node (lf 105565532782744) (lf 7896017197248293535772) (lf 105565532782744) (lf 105565532782744)) (node (lf 193520556818524) (lf 8265105225299742343240) (lf 193520556818524) (lf 193520556818524)) (node (lf 3359031) (lf 130851011411976) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1543577607) (lf 878287698908119056) (lf 108861718052886) (lf 1543577607)) (node (lf 127005338443943) (lf 6346436645261274316816) (lf 127005338443943) (lf 127005338443943)) (node (lf 97926681115941660810297348) (lf 774711498508697640) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 8855486620552901755048) (lf 1062934733740933134) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 42334217707533) (lf 900809546141335580) (lf 9002839860469435924516) (lf 42334217707533)) (node (lf 1062944631225090188) (lf 7895909108658213191704) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14966907023) (lf 7896071249239915102252) (lf 14966907023) (lf 14966907023)) (node (lf 2007157) (lf 828752501791981604) (lf 2007157) (lf 2007157))) (node (node (lf 12013707411) (lf 864785697394393132) (lf 12013707411) (lf 12013707411)) (node (lf 103916265447589) (lf 7896125281440327368728) (lf 103916265447589) (lf 103916265447589)) (node (lf 778333) (lf 7896125296833490157620) (lf 778333) (lf 778333)) (node (lf 3211529) (lf 1130534361642156102) (lf 3211529) (lf 3211529))) (node (node (lf 101165338640532) (lf 1008911880586788928) (lf 101165338640532) (lf 101165338640532)) (node (lf 1466539) (lf 900805693018800156) (lf 1466539) (lf 1466539)) (node (lf 1892547) (lf 10402988040) (lf 1892547) (lf 1892547)) (node (lf 3293509) (lf 8781541966586139164680) (lf 3293509) (lf 3293509)))) (node (node (node (lf 11208417415) (lf 89619862028304) (lf 135250937036836) (lf 11208417415)) (node (lf 31338833174537) (lf 7527046280379342618640) (lf 31338833174537) (lf 31338833174537)) (node (lf 8486466154191170060422) (lf 810740295527727144) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 110016382146554406048989228) (lf 1044920335634071572) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 112710479126669) (lf 1080971123422527516) (lf 8781713119864653971494) (lf 112710479126669)) (node (lf 855780147877691534) (lf 7379454317788934766616) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 13758963857) (lf 8855401020266358947884) (lf 13758963857) (lf 13758963857)) (node (lf 135805928259798) (lf 140754334023716) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 99516339626131) (lf 900815593925050414) (lf 99516339626131) (lf 99516339626131)) (node (lf 65424767508503) (lf 711654508668895260) (lf 65424767508503) (lf 65424767508503)) (node (lf 2056395) (lf 1008916274136809526) (lf 2056395) (lf 2056395)) (node (lf 3277079) (lf 1099008059235991579) (lf 3277079) (lf 3277079))) (node (node (lf 990878240020267148) (lf 963882481382768716) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 499757) (lf 7379454321087469649950) (lf 499757) (lf 499757)) (node (lf 7852564549) (lf 1130534357481406472) (lf 7852564549) (lf 7852564549)) (node (lf 3539291) (lf 129751768203276) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1597579) (lf 3211631) (lf 1153011674090078222) (lf 1597579)) (node (lf 1400995) (lf 7084234350616960499728) (lf 1400995) (lf 1400995)) (node (lf 12953575583) (lf 7896017198347805163550) (lf 12953575583) (lf 12953575583)) (node (lf 7449927719) (lf 891797947766325260) (lf 7449927719) (lf 7449927719))) (node (node (lf 84122371432581) (lf 878297595049787416) (lf 127556503011396) (lf 84122371432581)) (node (lf 128105521160357) (lf 79170474786832) (lf 128105521160357) (lf 128105521160357)) (node (lf 128106595131529) (lf 963862685006069800) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040911023) (lf 1098963531296833558) (lf 16040911023) (lf 16040911023))) (node (node (lf 87420906365063) (lf 1080950779504255006) (lf 1153052359644790852) (lf 87420906365063)) (node (lf 7583834157) (lf 7895990173451506008088) (lf 7583834157) (lf 7583834157)) (node (lf 7986667543) (lf 900815588623450158) (lf 7986667543) (lf 7986667543)) (node (lf 208914994790460) (lf 891813891691561016) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 84023517546404981246148614) (lf 107214463991860) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 3825639465) (lf 7895981168451274506268) (lf 3825639465) (lf 3825639465)) (node (lf 794719) (lf 963875879145603136) (lf 794719) (lf 794719)) (node (lf 3211559) (lf 1153002877594271752) (lf 3211559) (lf 3211559)))) (node (node (node (lf 10000343173) (lf 3473789) (lf 134150351650836) (lf 10000343173)) (node (lf 6641602578041397330052) (lf 8855139796094808195088) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 581699) (lf 8855337962174994251806) (lf 581699) (lf 581699)) (node (lf 7584161833) (lf 16845488142) (lf 7584161833) (lf 7584161833))) (node (node (lf 1138699) (lf 878288799225069596) (lf 134156391448686) (lf 1138699)) (node (lf 1417261) (lf 1008885487811330064) (lf 1417261) (lf 1417261)) (node (lf 14832738445) (lf 810742496564248620) (lf 14832738445) (lf 14832738445)) (node (lf 17248952557) (lf 16846258284) (lf 17248952557) (lf 17248952557))) (node (node (lf 1140973581) (lf 107213658685480) (lf 1153056760509939822) (lf 1140973581)) (node (lf 1482805) (lf 1080947480969265176) (lf 1482805) (lf 1482805)) (node (lf 712729) (lf 1008905279020384308) (lf 712729) (lf 712729)) (node (lf 3162371) (lf 1130534361507938372) (lf 3162371) (lf 3162371))) (node (node (lf 31337759301641) (lf 123158389325878) (lf 31337759301641) (lf 31337759301641)) (node (lf 516147) (lf 900805692213346332) (lf 516147) (lf 516147)) (node (lf 843877) (lf 1008918473160163404) (lf 843877) (lf 843877)) (node (lf 3391803) (lf 6125057697579801018376) (lf 3391803) (lf 3391803)))) (node (node (node (lf 2617368583) (lf 878294295977984016) (lf 17181098006) (lf 2617368583)) (node (lf 1035923583082487970) (lf 7084306408210998558736) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 8412634141899923931268) (lf 774711500521963560) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1925227) (lf 1107970730014720014) (lf 1925227) (lf 1925227))) (node (node (lf 80999653353768227677749252) (lf 918820090991370268) (lf 1153049058962374692) (lf 80999653353768227677749252)) (node (lf 3154468903) (lf 6346391613663047041048) (lf 3154468903) (lf 3154468903)) (node (lf 1679561) (lf 900814489111822380) (lf 1679561) (lf 1679561)) (node (lf 7852433461) (lf 1130512369127571492) (lf 7852433461) (lf 7852433461))) (node (node (lf 7748434236364146507923) (lf 918841537910636588) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134702591025301) (lf 1008889885857841176) (lf 134702591025301) (lf 134702591025301)) (node (lf 12765570287955020955674) (lf 1080962874132299828) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3326217) (lf 1130538759688732742) (lf 3326217) (lf 3326217))) (node (node (lf 237595) (lf 918844280247222339) (lf 237595) (lf 237595)) (node (lf 2056363) (lf 7896125283639350624284) (lf 2056363) (lf 2056363)) (node (lf 1925283) (lf 747682759421771784) (lf 1925283) (lf 1925283)) (node (lf 3227975) (lf 9003056017858387312648) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1122313) (lf 1008885487811190800) (lf 108862791794726) (lf 1122313)) (node (lf 2751766537) (lf 8855211853688846254096) (lf 2751766537) (lf 2751766537)) (node (lf 40136939708425) (lf 900812289283113000) (lf 40136939708425) (lf 40136939708425)) (node (lf 132507057627309) (lf 1071941933398343700) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 112711552835717) (lf 878297595452440606) (lf 1153055656166457382) (lf 112711552835717)) (node (lf 1071961176664227982) (lf 8264898033328603856920) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 15101141137) (lf 7896017207143898185774) (lf 15101141137) (lf 15101141137)) (node (lf 16577773782) (lf 1130511269750145062) (lf 16577773782) (lf 16577773782))) (node (node (lf 99516339626117) (lf 107214061338670) (lf 99516339626117) (lf 99516339626117)) (node (lf 93694038668630720082395158) (lf 6346436651858344083484) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 6510321749) (lf 1008918473160097846) (lf 6510321749) (lf 6510321749)) (node (lf 3391773) (lf 1130537662861443182) (lf 3391773) (lf 3391773))) (node (node (lf 1302559) (lf 117660831105108) (lf 1302559) (lf 1302559)) (node (lf 12953559197) (lf 8855193846986918133790) (lf 12953559197) (lf 12953559197)) (node (lf 16443580645) (lf 1130538755527983112) (lf 16443580645) (lf 16443580645)) (node (lf 3473761) (lf 9002749775282748817420) (lf 3473761) (lf 3473761)))))))
set_option maxRecDepth 524288 in
private def p35991 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4a46948928d24954a5694a808ca497085492552bb8cc219da95cc35f03090836106925aa56f175c2ec8024a56b10fc1be927d25324a3694687e2a567130c22f52b18c3a1a4a957c61d08d54ab602d846aa557016c9484263843a098a954c6010cb14a9e1af86e8a54b1f7492252a3842a0164925c623249502463328684811f023c0008090a54318949155283a5061a0294fc77f0f1548be91787d2a53b07cc0c4529b805e488294cc2150c4a094a8fcc62d23f148e610a81bf06e648e4047529785ca094237ec5190df94a563af92938f8a1f949225291887e188428d846ca51f470c3ee528d8ff21e8a945c62f23324a262ed86a0a50f0b9c12852858d064a0e2ed86e2a44310f42fb850f08ad14c62238493244114be297856b0a614a06364860b0bc949fe2888456a2cf11148b3527d8c421484236527b811a1d763fc875ca4f318d40378476a4ef00f40a39258a4eb17fc32c52738f421db6416876ca4e3003400481aea4df085413b8251246e02321b8c8230eed0db61b883c706d949b62d784710a51470603d91c0836b126c3008652836306d400a81b08dd7431c83c834920851b9e7cc8fb906923ea2345c21b008e08fa343c6eb0b9a1b9a2e5c68b0b961a1a935c6650d4149a60628102a4cf04b4012526595ce2b8c1c38ae4a4c7178c01252618b92497e2e586a090231f1440847418e82202a115c21300660b24115525d82aa061a92dc0c50271496606281068dff1b2437446fb8df6175437f415d83ca05742bd4265843a18dc13251d3883a474a106c5b304191f0e42783c30f9e1f0a92bc38324ab212c3ddc8310f75473621091cc83f7078c0fd5253818a0412928c1e903c60412927c21f056e0092915c05b245549368a883af0301492e1ba8252a493107421847db8eaa1d063a087db08d5491e00b85e4a48b1894235c43f08d5116e222845aa4871c3c38a9116a48310fc033846ca47f11140218462a47b0f2c1ee82d2a477087431985e4a473094c91bd1630ea948d614b863300da0982919c6dd0db62a5a918c08b0f2b1e54917c8350ead1eb641687aca45b1914128916310151ea641987a8a45710fc235808b24531f6c4198754a44f3b2c3818ec6a44b0ad417b52238dba1b6c63d522180861182367c5e50e321b3c2bd521f8c4e195290ec397074e359a417c3eb08551d3e3a7882ea437160c38e4455887a1152233c43f08cd48663c9921790661f6a90ad215210209a48385215850209d48364c7f86ea31fa909c213045548461f9871ea41f189c32946cb8dc61c643654ec99d921c2475c520d8eca1e5a365c6cb0af5032e15a80cb0271482e0aa8182821b069c2d8821082130424005810ca4130784209818f0405481e37787268ab30fdc33a87228973200440187ca896b0794106443b896a156425c420f8ad21584107418b83be144c0f64185830a00340c5443984360104306835d053a091205ec43b078a10e205dc0bd001202ea902c04d08b9480e2848745899e14aa3a1c0070e8a1d0a900c5b70e5a47fe8aa87fa8ef720c43bd51fd8c02116a8fdc603052a195a8fcc21d0532098a8fbc5ef045547d63168262a3e311148f851f3888a086c0278024a3e3118c26f8460a3df0ad41694771906a1dc240ec8331039132e26384cb0a4a15ea8f6ce5b1cb215ea8f5d1e7101947a6307804f08bd1f5e3fc87d6a3cf20d43ca51e582ae0f8a8ddc1550f37012c1b281868e9b1d343cd40cd83d203323c4d1bb0f111e4626784cd05f91d4e3c885b70ea620128ead1d50f11478e34682fca3c31fec2db51df8c6e098a8eec21d04c9476e0ad81aea3b305540d751478b2a451a8ebc13705f9475642387faa3a70ad417e51d1a37a16da8e7c3af232147362d981e5026e083a8dcc1e32371472e10e863904c947261ff8436a38f1f543b2c82d0ec946de0f191b68ee7208c3b94817905a205a8e2c6c90dc5470e41a87d2a38318e413151bf8efe1ff28dec8390ff946ee4238836a373165c8dbc3ff03f546d63eb87f90f3146ce1fe91888fdf1f4c41a87eea293165c8a451b18f6a20c43c051af856a45fa8d6c7d3106a20328d5c6dd07e61c828d4c7b5106220f2422c845108e1ec28d3c2b505f146963148652a3471bc486251a18b921be232ec70f0e26424232dc65b0b9219728cfd0970e2a42ca8cec7511081466e067866b2311466631786f8a2f30fd48bc5197a2aa20da8cac849232720e48c2519187fa10c28c2c3f12309463e1d78430a31b0eac8a7518b843e08841f15189856a0b628b9d17315720c74672518783aa0d540ed51858b221b74390516b881245aa8c1d171085546063e4877f90761dfa8bfc23122fb1004169517b8262083a0aec15d04191ece41d87b290e31124225857a90df21c44378024a2f316443388722a2ef0ad420083e2a2eb077c2c881eca2e70c7c1948a74a2e320e43e4516f880645b60bd81f8a2d70cd41c151698b221c828b3c60b08c145963c9916390661e723e6c7530f99201e3a088070b8d458620e8734a2bf0554012515d83ca083a41cc83b1071456e3e39159908e1e228abc84d0f1f200c3c75155908e21128a9c0cf05b145461d4914f87f610c28a6c40105a9452e42288470f8d45260f18101228f10140fd47518ea21e120fcc1e303f145160f085a1081a080a8a1c0b103b919a633483dd0af5) (ReplayFast.packedGroup 6 0x17e411653438a224d0a9bec61f04a14dee91b82508cb3180c32c53798c7209829bac05526e94dde23c8658a6eb4abc9148088a6e71cfc3b080e0a35b11548d68644a6e3017c9b4536f80660b0c909536d80720d0c116536b8a3211ba129c06306e6094a9b4c0c1027e48e29b3c60d04894d962b0852ca6c710048c453618c0612643158658a6bf068c0af535d80d6073c05c535b85424d6603691f4a6af180c1215355883a45429a9d1e7101a19129a8c6010a614d3e01d85fb26920d0c3a6c7d90e9a08b29a6c51105864d0a9a5c0670c4a4a1a9a4c51108ad4d1e9038792a68b0a0424393438bf6484c8da8456a683183c1224ab5956a28840c88a4ca67f0ff4218933d87a20b6299dc60f04854ce6021845ca66f01ac0e780b2a66b010411f53338b5e14a2998c5b309694cbe1b98c82a65b05ec201859703f14cae25e845ca5eb00ec97a822ca653186413d8250a64f016413d92dea64b189403382e70f494c8e17a93218c6647723b9c2f50ee54b6e03292daa54b018495782eb2549197e32f869285e30bc41f142bd857a179298fc5d30d014c7620f8436a38f17cc0608035058e03848e38454a637189c2fe86af0ca94c662fe8654a62f181c2315315883a10d2903d217248920ae332882a8bef17dc22b45c18f821e842e0920697ef2bdc649819117ed4c4e2f687c0a6230b9412847478e8e045a987c0430c02117a91cc2e524714c363148658a6170ffc0fc50d586e64a4a064c0c90209433619b815ea197433486a827521951d1e3b68746a51f4a3c23653098b5a082a983c0c10e85467e037919ea60b010c981c60125814bde76e8edf0af54b662d9820a8e971d2c3d152d3a53217b401c880d2386115a5a7c5390aa22d3a964c05f05ca186412852998bda1912946d28d25314afe03092808f4b1e9492252b58c0e117a94bc0e300494a06922862505ca1e9293ec731017949ce2d6915ca4df16540fb5239822e49cc12847a58fca1e9412850cd851609c486647738c660982003c773000d481e4108692a3ef18e423b519f8c5611da0c5c585031545ee31b86f8a2d70164937484784ee48e23e0c6190f81209e2f488269077154c95f46698e3619a232ec65d233d20d602a92d890671a9c969483180b24a5a415c4452501200e03392b4900310fc93e47f980ce4b223fbc21323ed1fd62d1920683db077c0f6420183c20802102c1e1040908a61098228845f084c11742278426089a116c213045907be0ef81ee83e3077c0f84453887a114a22cc43d08b11fce1c3916a840f0784103420383c2080a126c215049911b621f846c84a30854128424f842a093a3f8c42122f511be21f846e8f9f121c97b47878f9e1e1a3f5c80310011f1640187ea85671f14159475f8f8a1d7a3a5c7f90e951f8e3fc87e28ecf1fe43b347e990561fa23b7c82b0edd1ed641887b48e9320ec3a443c390760f0a3d3c8470f4d1ede42387b68ec720d43b1473f90661cfa2afc7f70abd1efe3fa855e8f4f1fc42af47498fe6157a1e1c7bf07850ace3d382b2800f1d2400347478e8e001a39fc73f000d1d2e3a58006a50b181494252af80c24aba94cc067253149e62239278a557120c9555235843a48d2115c5f5045549160339244821b07940865205888a48128c8c41d232147f622291fca3f718b48fd514783c6451a0afc1e702bd1b5638c86d484c30874130425f843a097a0fac1e303e907de0f181f683fb078c0fe42478436091a122c21b0489090610d82408487086c121425d843a097222ec44508b9118e222846288ef111c23b433d84420cf211fc21b047d082e0f2820a84230794108420983ca08228b4c3f922d1117e222845ea60301dc8ef40798c6a01e28fcc07723f1472e03d91caa3d311148f452ff8de228d297ec0250bae098216dc1a100490b5e16b83c905b54bee3058530a4ff121c93f52f98182045a97bc03924fd48b600d81028f8309d491643598c0e0d623c2c7850786200c3e052f5867e061a979c06d052e477a3d2c7c50f49209e1458826a5e3158c294522d842a0b9c354922ca403167c90052ef8ae214ca976c21d0c6e097a8efc21d23bd49fe21e85ed24fd4b6e21f92daa5d705642bd52e9842a0bbc1284457887a115a129c21504a54b9e09e808aa5cb01dc13252e38c0a4712970c61708d54b7e01581c501194b760978024a5b714742365287842a4a1a96cc619252d4b5e2f686130d521912953c6c90c164a9a96ac6650d0120463af88110c8920b6408875e904f1aac322481fa45e0232404c1d1104d135e26b857a80f3111c03c852708ed171e34985c7103e20d44044815906a20523b4c8330ed120864168820a5a70b1c2f984af25754b463ce832e866308541984827807e02e2411c6930f7b1e943e2882688c3111402484608eef211c3de83c28eb71ddc411875aa59f10041b75297842a09cc94b52cd8bfa19943578684a5971d7c3e287e508d310fc23452c986e64a62949c06725264a628e0c21d23814b1e0e580b8a3eb08748fa529180ce4a42949d2930f494b162ff92c38d6a487a960c44508c14afe3128067087e0e5c29f9299251a11b295ec46b254b045c3b687de8fa719542f282bd0d2a0bf23d4c7d3106a019c952433184a20cc43cec7a90f394aa6316829b093e4aa2959c5710a510d66222804925650d561ac835507c5)) (q (ReplayFast.packedGroup 6 0x257aa74c2c5088a12bca748f3529db1adc337896ca9d7016c9e954e9858a1114355896d0d723d22a73c5cf088e11140f194e7058e257c46384af01aa3b64798886304860a4c14a8de51e6a121435589590a0225b2a73c1e703c6386c70f8e110be6090c133829105260a5470b8dcf1c4600bc245805b0d56185c322880f0eba02340db81c30306381aa6ec3cb07ba0b6471381e703d238a4a71821d29ba009413382810b9e090c70854e39c52389c2f483cb07ba0b640f383d303d2384c17c82e7129a0b14708821b23e6009470d84471c3e019c23e87c0929b079c0f4894d12960092a6ec6130bd21a8c0f381e9043a009422284471c36387c23e86451016485ca7194dd29cb0b1470854e3843a079c0f494e304ce0a346e78041004a173c12154e383d2079c8f98e1b0c260874a708025088e173c70f824308fa0a4c9568dcea9c307a40f391f31c36009c020804b1b9e381c24592d30c8a14544078e2d0eba1834a7081c31c2e0a4412054e1811a4f5c02d8e0529bf133c70f54dd888e387c23e84e912b109061ae8240a9b703740f745419512150454254d98b06460c39154d7843e087417b54d58b0a5022a69c1ab035a0092a68c2bb05f9533e2ea85c90dd153362d881a70415532e2d881a7096953262c294bea98f1614a5f94c5a37e16daa61c0fd03f953068aa91590836525c102868d021e1372977c5af25de1372a5fc3f501a607ba048c6b3012152f60bd836ca977183412342ff8b5e11d426e42fb85fe0f4417d549188065242a5cc129296f1a6c17e54b589da1cd2a59c39d072634e22afc7cd0abd52c641c93fea95f16548b754ad81ee07daa55c7770f6a0b02a54c68d0492529e20e82f8a94b160c8d554a38a12057aa50c41d231d527e01f80b6a93b0fec1d58434a93701cc12e54998d1e525e20d85a70e5952561d78c90a927129c066549182f607d2a47c609048550a60b09428a91b10748c652898baa4a22a45c58d0e451f0e37883350f861caaa44c2550769521e2a18b4ca90b01dc8ec41578da2055aa41c3fb27ed081e3979157040d478e08791e2a90301dc12e547f87861ee41bf51a9a3520d32a3ec84b107a4fc42ab8722a8f71a3c3945479866a0e341a652118dba48428dcc0f7237151de33a858d0e4915662c6855885830f04160834c823b129c08e54758cfa19e42f254458b465112a39c6ef28e3103c395546f856a51b609482f6a8d7210c9ff54698dba513aa33d15528cb167c9f85463880a03d40fa817302f2024c055924f2879516e078945aa8c308c41b3545f8c5a194aa2ec68f0e59516e0728024823b047406654598c0e4b02a2bc33528ab1b84a1b54538b4e4fc23e2c7c5096151462ca914703f2011407481730049513e19a9436a89b09241c0543787e650daa25c3830f761e3212fc63304bd512603982fca7f71bc439593fb0e2d510e2029442a88f1a6c17c54458dde1caaa21c59527c951062a18bd6a87b03d4a1e543f906e46aaa1ec1f505b20b4c0bc9438a8770b4ca1cc609048950de1a787b5107a1c82a1ac3af0132076aa19c3f90b2219ac391543182f60daaa17c23106d150b61fe93f6a85749541c054298dae0daaa13c0f503e9509619a86f104960e043dd884b27e1508e3788d74a84316a42de541f909220e48b486db1b6950760398024a83711d40d4852ea83316ac2de54178db61b746a75415a2d21b6c5a6521ba7e21b6c42488392435504e2c491aaa82304a48e9540f86be1a1a9f6c42127d9503620d872b2817455c102540982ca07b2a03c849107246aaa02c3d705a9500e21883d105a950062c486db0e414ffe36d9168a7fb465c39053fb8e9e212a9fcd19727e14fde20e8436a7eb165498553f38dea1caa9f8c4150de21caa9f7c3350eed4fa69f484b28b0f0fbc2c380dd02da07c29f6c12524e54fae1d780bc8ef31de40e453e98fd21e0a3e2c7c510814f9e41f87e9096d4f9607a81fa8ef31dfc3bc53e38c0e4f8616993df85721a02831c04b047d3e962ca91b69f4716540fd4065a0c63e9403380651f453e968318fc900c63e92831c05700b2016c831522980b2120c312808d245211b29eec5fb26dd4f6e30193d98082090a8cfc499233d4f5e02a8141010d4f560e1936d0f2a023a8afc07122bd1fb631282508a2f1e9c3f68516a7a74dbc0a1923082af055c19e53d180e64c8a9e7c02d028648c49d553cd8286023a9e5c6270c064f2635b8656903f00bc0e3881f244117de28a85f68ee701cc3b953c78eaa458c41a53c5805612249a453c3808e090a9e0c343044d4efe35b81b4a77b09fc2fc8349010e4eee3ca822ca713012c9c452f58bf64bd29dcc5b122b94ede2ff8299243d4ed623c8652a53b011494e53b380ee098a9d8c04b0c1a0d9412253af809211729d6c14124550bc617982f0a75717bc9b753a98c1e013c23153a78f9210aa9d2c617090a00b49d1c5ef27314e86014922aa73f17bc30986a926a64dba973c02900aa4b9a9cec15506b6061a9cdc29123814e66408808aa72f183c02792c0a6570124995539585960f8a9c9c48f08c14e46300849b08c1459e0269166a71f00bc91547bf896e1fa43df538d895647f29c5c4912581135e14a91f489ab135426b52878c3e4a1a9c4c29f0c064e1e1ad8244a70b187c418537f868a4dfa9c1c5ff0ca54e062fd8454a6ff) (q (ReplayFast.packedGroup 6 0x1a447098059250d1a4633086a71c2217d4013827f2426479c40687990eba1e4c109800f00220f2c1ec8f091c4618b414c8e170d22386c21e8cab100e1b142f285ff0c9a38b41b48345198932ae30e8e1f099e38144a8c1c727ad1a4670b8e110426003c00883cb07b201343008e0706ce17941a186c512a232ac34888069e13184c32284852396387a772c3cb07ba0b640f481e518a631941758e051cf713c409c482d905a38324bec1e903ca3de2416c5690af2257c02184c507960f7416c88231d821a9ca7281e903ca20b44be822b0f2e205c3d688331cae3de47254e5785d604fc197497d808607a40f28ed9095e32c462e82eb014204e4720482d80861a9c4168ed9095e25f2416c26700860a041348e57095e3cd44168efc9caf1a9c4beccb112fa33b2713c4af18b925b60528e7f02ce2c32411c8231d8120b63168260904715a42bc81e903ce47cc262895f00820f2c1ee82d90cc21a9c416896d1c36373c2f988231c260984308862d1c460a34a70482384e6208a4b6c6a7058e25b42578cb119da31744bec30d09e229da4b6c2c70d4e37940a1896d1dfa098431c862d1e623cd4242828d18b631942808a5692db0b9c1398c52905b1a9c025804103d2079c8f9802704ce08dc4b682c712fa37947378143105a3bf4173861f00b20cbc3ce8250905b099c0f481e723e60a4414a8f1b1e6a070c3098df1104e20b49e64df1890a472c798497d858e078c25785f3106632c45cd8cbd10320b9c3eb845508b205b47348dd5052a122c73b496d84ce1a9c330804103d2079c8f98e1b1b9e17cc4118e13052a388c30994e090470b9c30f8059104609424afc3cb07ba0b642bc81e707a615a40f48e7b12be086c11191f329f60094262844712da25f416394e71c52386c70f8e1329c60be435382e71c46263c15086511b9e11fc4bc497d888e15a42bc84c507ba078c1e98e271ee63ce47a88df105f23c24173897d01ba232a6f8c61d006a099c14982951be23d8c0a1847f00b6022c354882d253125b675e83cb07ba0b642b4857903d2079c4af91f3098a086c01282231cf60f4ca7382f92a0653fa4afce7b07960f7416c81e707a607a4a8094e512be395c17e82f9043a009477294eb1c521a9c4b694dd1c461b0471a54eb888a12bc7584ee5a9ca078c4638e271dca035406d886329da3d8c0a594eb04fe37c272bd4e503ce07a40f2894d29fe540c7b98ee505ce0bac0198f091cae087409c80250276175ca7682611ec6099ca755503929a257c25795030af2079c2b781e929fa0874012844709b9540e0f381e903ca04e427884eb2a0a00942e8896b08be540aa82c44512da540e3538f3ca9ff25340f381e903ca389c71486a705ce0bac7098e05043a04e401284f112d95396a7f94e51c4d540673d83cb07ba0b642bc81e707a615a40f484c5088a009410e82f9250253f44a694ff2a02389aa7fc2c3058e3b92a7ed4fd05d60b9478654fd8af215bc2b485751c8653a617391eca50307a40f284e5027139ee1e583dd05b215e40f383d30ad207a4a748e7b09a60bdca7e94ff043647cca7d8025098a111ca818e131c0a386c70f805f250211f423f8e230542373aa81c2c72a062532a7fc3d307960f7416c94e909a60bdc73d857903ce15a40f49501058e53fc4a68025088a1314a81c95f095e3bf41728e4aaa03384c7028e1105ca0b144a654ff87a60f2c1ee82d929d2134c17b8e7b058e2534a7f950109ca138c430831512d554060f182c7118a17444af84af01aa218427584f108be25ac3558f34a9ff0b1c4a685d90ba21adc4b5831510c213ac32954fda9d2079c0f4826729fa0b1c4a6830f29f653c4a7f80250d6e25aaa7fc6b712d953ee0f381e929f553f61338e1304d209d470893571c4553ee121821b0b9e0092a7cc40d0855257e0f381e912ba257c01254f7a9ee09a413f8ddea9ef3b4c1398ddaa9e353c414082751da553c677082691e0939ee1e583dd05b253a40f381e91e1239ec012821b1dca09a4a788f39099a3d443128e2704363b94161892303c6231401985d129ee257422f80d508f2218491580af1be153de713821b1dca0b0c27284d310c204fc72b54f19e12086c77282691c4e4f743c9916329e213347a854f5815e0aa2a78c62500ce53c273dc3cb07ba0b64a748f091c4e11142238f391ea200d431280671cf63b9416185fb04d2484c3c9916329e34c442698e569cf73c242238f510c4a111479c80350b9e090c12382671cf63d8c1508df1028611fc9154e7b84ce3c242238f5100ce18942228f3908fa39eca7887e308d553c6033862503d207943d192c904a2395c16e8f79829604e273dc4451e72111c7a8847d0c76099c7848067006a37c4155814306b60d740458e7b1ef21d5c8e185f6a9d315e40f3856903d208740128445088e173c26294e91c4e3ce47a8803529e23b94121826705260a546f88f630286122ca79c617245553c62228f39006a173c31981e30586257c46380d529da3d8c35b94eb04ce09fc32b84a11be153ae2228f390bf60b0c01a84471ea2249414d8df108fe53aaa76c863088e3d442228f3908fa0a043fb8959124a1e64057875d1be2016c04554e98ad215e422284c5088e539c16285f512be53a470d8e1f007653b471186ab0c2e11f414094efa6a61fdaa76c5690af2111426282c529da) (ReplayFast.packedGroup 6 0x479c11592f723e63cc4257848b08a919a63cc875d27990cae195827f0bea4dbc3cc875d0a42257c01384cd0cd24f4c973805b09a6393a334c66909060f2c16383dd05b23d6411183cb07b21224798804d06de39cc1a48513197d19a613f85f526de1e5c3b2862702860b1c01385ff0cd2038400293d308f21adc3294669804e19a424d938c8d23189c9df4669895e17fc2fa86270d6e194c13f8479092a4f4c02d8f30865714840a182c712be009c1e583dd05b215e40f3856903d20cac33482670d2247cc0258603046e0a7c26287d3102612bc78d8efd1cde070c02c80870eaa458c92586ff1e89204e0f18b9b197a204c0b68ce6902732f4736838d19911f4e2b48579098a078c3e98cbd1736339c370816d1d051f4e2578f1b1e8239bc35b83470cde3312348c2c7004e0f2c1ee82d91da601643e98eed0d22189c2bc85690d6e204c0da84c490271b6c67347d384ce050c2ff86910c4e1adc0da86531db211e42f98455245e022a348c627095e4efc76c46698656050c163807f0a420f2c1ee82d90cd253dc52b86270af215a477a86b518ca19bc62e84c509ee180432b4669858e14844af83cb07ba0b642bc81e70ad207a48f9804b0c061314334869104821f4c1398efd1cd23c44257851519cd1f4e62e866f0d6e3192348c2c71df23c6c1398e268cd30b1c14487d286570b1c290895f07960f7416c857903ce15a40f4866905121a4419591f30c0613143e9cc5d258612bc7a4432b8c4e098416e8289070a050c16383cb07b232ac77a8759258a1eb41b4832b073a3152348c6690a42189c0a182c712be009c14a84d31c82030435b86910eae1d8c07084af036a3b62348c289004e2542334c669052a0a6476b46698a42189c0a1895f001e00441e583dd05b20f4c3b982610d22180c33485db0fa51ebe25791c68d233b5c8ef8ef10d6e4edc3828eec8cd31dcc313801103ce07a48f98603247619a47238f1b095e4ddc8e3466987b215d48ef8e908a43257c007801107960f7416c85790ade0f4c2b483d90aea19a434882f90f5e099c4b6827f051a0a244ad85211dd23d9c4098f2692b70f642ba8e111c46385c409c6030c5a477c78445218ad215e44af856f0aea19a41ee83d30d220be43d7826712da09fc146828914f6131417e8027001e00441e582d90286148440984af1cf5204e163812914ed14862908f350be620cc257847f0d8b20643eb84548a43187421f82c70cc218b42908ed71e36180c2f98833095e1794409895b0d8a201a290c62d07b215d48fc91df0a42180c784c5e51d23090436a45218ade11942ba85331db23a2c77884af0a4233a253dc00f00220f642ba804f1d223b824b6c7af04ce0f741e9869105f215a42b785790aea19a44af800f00220f644b68a7b089a20b41408ded1d2318b430091df0bca1b5424d927494f725b46e786911d821a9c33082dd1bca20cc409881d25623c224b6c3dd07a61a4417e812912be0104a7285690af2010c26283cb07ba0b641e9869105f21ebc76081e30ade15d44b6882d1c360a0413e8f351e364bcc8fc8f451d2214b428f8b9f19d2035453d496d87ba0f4c348895f008253942b48579007e1a9c33087af05f20b741e582d90ade15d44b68e111066204c40e86930c3a1e4497b496d8d4e099c1e583d9050225b42578e231c0e128431692751ec738b41b78515069232fa4b6c5f30cc219dc409881d0d26184413147af8d22257c01387af12da20b416285f524261e4c40e8f631bea010c79e4f6385ba0f741e986610d4e1a4c30e8f0900861e447984f0987ba0f4c3c88de892db0f2c1ee82d905ba0f4c17e85790ad21134262896d1e1219843538f511b9e20cc4098791103a4ac46f44f5180823a92784cdf500823ba24b6c5f3004e078c16292130f261e5c3cc881d102e1f5c7848e291bea12bc01f8b9b18ba25b422c4f098cc21a9c34988330c3a537a772d1e70f5520b6416804f0086376a416cde500823b623d7c3dd07a61a4417e82dd12be009c3d794e5105a17d490987930f2e20743d68ee5065e1a9c71484cf1eaa016c24193d29dcb0f741e982dd028638a43c886610d4e1a4c30e8e1e8f5f0f741e9869105f20bf416e895f07960b642bc81e70ad207a48f984c50f5e050c7148f630f2219843538e1f0c3a016c349846b104b1f8c41247af809607a40f391f305ba009c0f28ee51e121a9c7a88f63058e0cbc3d587af102a1d7441980871cde06dc0dc8f73a4e23a427b1ce1b08fe537a7a8c6a703d2079c8f9808b0eae1d648e187ad065e0b1c70d8e071e7317cc9e24f099c523cf416384af18ba08dc1488cbd19920e347934ee583d2079c8f9805b29be3b942678f549dcb1a9c163832f0f5620544198e7b899e3cc2416c0270af215bc2b4857529ca384477481430d4e0cbc3d587af102a1d744198ed9009a399c411882d010d208e0f381e5036e06e40d78e8a8d23208c3488ea49957050c01385790ade15a42ba81c727ae021c720882d80b6133c97b4691905a208c348826729ee09fc14082610c5a37b2348c82d1bae1a444118ec129ca1a9c11587970f5a395c416814329ca0f2c1ee82d903d207946558e7b1c7932ae53f814f09d6133c75a848319c91a4641683cb07ba0b644af88231d821a9ca7285690ade15e42ba8669004e38446e785f504fe484c3c991631dca)))) (q (q (ReplayFast.packedGroup 6 0x14a4288851b1a593e067c08ddb0af215bc931862b09b9498e7c083dd1bb60f2c7bc82d301461af42fe91c7155d48367098f0d1e02380472151c78436079c0f48447092a009411986569f030f2c1ee8f7905a6028c35e85fd1f0211e432d82330f56194a7c6c029005e386a7c0c4cf03d2079c1e583dd1ef20b4c8f980a30d7a17f46ed8eb11d6a3834017805b02863e043f2875f011609cc1448ea91d5a3d163168f449f033b042678eb50c3a4ab27bccddb01463de426f86bd0bfa0f741e98f8128be0be27c4c3cb07a610c27c0cddb01463de426f86bd0bfa4a04557862b0ca52abe2bc856f09b92a3e5478f7d14e60c245574f7d860a0c4c53f4a8f94da2a3c18f8a829a2332bc691831f1a213de60518f638d7a172a7a4c61d24553d1614c86549e1307a40f284eb02713b5e90680e09d3f45941284ddb81461acc6ed8ed71d3d3be624184891e613bd601680291c213b5e2fe80910c4e137c3294e9f94f63ae26edca7b1bb63ae26f8c3dd07a633126edc6270146199435983cb07ba0b4c30483d30caa0a54662c4d319630bdc3504a7b81460f740f383cb03d229ec6ed8cc523e60b4c6584cc5899a37c42458485198937c66f4847d1bc9376e53d8479014637c46ed848b090a3a7c4af8e1a9d3f3a4474f895f1e793a7e267828d12be1aa476c8e4b05864eac7728e569d23257c7984ddb9be229ec23c80a31b9e37d46ed86a905860a049d587970f5a395c6e984cf1bd211f46f2895f8c0e257a6f8ca7b07ba079c1e981e923e637c46e78df51bca1aa423e8de9099e374c17e813f05d63a44133827526f2377a748c1e903ce086c223802503c63a4463a8a8f176208cc65c80dd09ca34aa748c1e903ce086c223802503c613c42718a5914622a1c11980dd14d937c60f481e723e60f741e9828d0916121470d8f3d1e62050c30984cf05fa392c0608055247237c477e4e83836e015c0d78e949cf7386c658c607196139b67988ed91cbf016c9d24e2780ce1f02700c0c1027e4a926fcc061257932ae14093aa94f7028c1ee81e7079607a453d8cab1b9e379430391f305a6376c140939f1bea199470086b10d0533162668f30996312ec0484cab851a028c0f381e90e1e1c2465591f319624b8c7168eed279e4e7c02c80551efa3c449918e5c99630a347188ef1279e4e7c02d80551f023d7426c8e5e99573d049718f4494f7028c387870919560a3453d4cab9bf24b8c6fe4a7b81461c243878715005e32ac65887d12386458c90b880d25ae29ec94c8e6d198a389c02d8ced0a7e0232713ce271eb139b602c8251062a022a53dc0a30e2a32ac65891c3101a4b5c384870f0c2e29ea713cf5d1e021b248bd4a7b8146331453d4cab805e1c2438785ed0eae1d748e1880f08ae4b5c29b8e6d1c4e185c65586b11f1a4b8c7c44e278eba203c3aa9217253233b43518e269cdb3e049718f7c9c4f1d7440792d70eae470c655c5ed195533b602d846c998b13342678e2925ce3962658c28d005e11343e792211d5a389c0a193cd011606dc658805903c63c4495c8e689963389c0a1808b00b64f340e081b703ce07a410e8cc5052233b47398051196133b60f181e519d9389e0f18e071c5a0d7c0c281b7039a023402b8e0a998b078c0f28143279a022c0db81c100b63314676d485030a0d7c74f4cc5a38239ca658c447004932ae017929b08aa12ac53d8cab099a3df2655c60525c64b547c04c558cca48ea53dcf5d25c63d624b6c1e703c6060a4afc4bb08b5256e11d82d292a3079c0f485e124c520b625d845e902311e496047af80b60a0c3d747d384ee1ebe0e3808c8f57079c0f492b68d231af432d46698cd208aa290ca751732035466e432b86863152051c0a31d79058e02b81b9010d028e4af83cb07ba0b642bc85690a42058c1958691008613143d780a301521f4c41684a1092e3cd43d58f308fa70b1c2578a7718ba0c341938cb10d3633b23d7c569008600fc2bc84c506560b1c3d784af19ce144440884cd1ce51ebe0218eb08f5717d435582810c2e12043e9469187960f7416c895f0a42058c19580270f5e13346f48951095e20b46f285f5009a37543d591e7101a1a446f686ab0502185c240864492a3058c290895f07960f7416c832b0f5e13346f482c7004e20444168de5009a37543d587970eca204c2698dd29027030409f80e0902315e42b4844d08f6131466e47af92be14840b183cb07ba0b6419585790ad2204422684af098a1eba408c479105a37942fa849b091e37b46f486ab0502185c3e9d35304551ebe4af852102c60f2c1ee82d906560b1c2698dd3027e053c53b47ab8bea088c163822b045e099ca7b8281069218cc6f692751bf11bfe75a847d1d710cae0138dcf0086010401f8e1b29ca38441958e230dfe189c25086b727051bfe7038e111c360f2c1ec8f62865717cc35582810fee479c40684cd1c3e11f430b864482c73834290895f004e050c19586ff02c61eac2698e528f57016c35585e9051a121430b939882c7016c21f8143058e009c06087ab0f5e3cd4027804d1dc239dc109827f04561e4c3cb87990e7e1d943ae80df02c6021a3d7c14308fe1eba3d5c6ab0bd20a34242861710224b9a37fc027099a050c1638f4d0d560a3437f879f0f560cbc16e84d31c9e4b249908f008dff17a42bc81e70ade15a42ba81e92386) (ReplayFast.packedGroup 6 0xf4c976944923bd3b967568dd69d9312646eb4ead9d4a0a1c75c496d8c120b3c121449992da3aa4036849904ce028c7a892bc92db12641388eac8933099c78b849923be25b47644ddb898249424b6c5fd0d2318b433d44998d22073c133856f0aea25b444b85fd0932376c8cf496d912e3c5c77291c704ce12844b651c7828e028a4b6c96d016d3b961338ee49e2f099c034806d00de3b9644b856f0af23b92348c2670af215bc34891c700d201b4037806b1d1a09d478b51c78d22079c0f281af1d0d3d4616792c49e2f3a64772d31b09b91a463488e69801225b601e80a28d2325b40a680a3012e01b41338691112d25b6416818d04ce15bc2ba80bb0166128424b806d0a5625b473482751e6a39dc7728f4c9cd315d42b7818d0a563c0477e8e691dcb147428881bd16b9395e91792de9c7b012425e92509c6b0f741e581e303d20414084804705a937a623f846a9a23053401e80b694f7079c0f4821d00f600924e5c5fb007648c490949978b4e08124bec5e904f619124bcc59107f21c8a4a8c2731e2d230e8ad842a915301ec9bc48979d7209d4754486f84e60a3478248638b4e514c8ab920890bf32ac429cee5065d05c617392d1250d001e0038170907717f432b46ff83821474914467b8d7a1952054c0a31c1a04fc0a18e3d00d2375a051c0a314f620b442f867b08f2128424b86ff01520a4c7068eb11d723ad4754813f0bda389c71e84d31d8102a653d867b014620b442f80b1015211e4133896d1c1a3ac47528e65006a4d3237fc0a314f620b442f867b015e02a41ee81e7079607a437f802504360b4c94088608dff29ec33d8497014620b442f80b1015e11e413383dd0796078c42988571c1a3ad437f82d31186037443146ff84ce0a4c14e8ea910763ab233dc0a314f620b442f83dd07960f4c44b86ff05a608d411982310cf6086c150829d0f5625442f2844712f210c449f81e703d221bc4cb89cb1d5a02ac1cd88a892f3028c53d882d10be0f2c1ee86ff05a608cc3d582350436254444b867b0bca111c14e82a10cfe0f4c218893f13de0ca44e546ff912e028c53d882d10be079c1e981e90dfe086c304804105260a841238025088e25e48a8893f13960c744ac4979888e20b40f381e912f224fc437497987ba0f4c0a584fb1c7a0bdc8a8893f1d520b9468846ff814629ec4168eb114f6028c416885f04ce225c706897909560f741e980351d4a0b0c9ee87970eca204c37f49798956230e7528eb1007617ec97193dc8dff38f44be84d3099e0be414d86fe912f028c1e583dd14f6225c02082d311860244416885f04ce0f4c7068ec112f20bf417c84cf053624fc6f4497980823a94161897d1c7a04fc17592ac9187028c53d882d10be225c02082670bfa230c35989791bd33ae47068ea5273e3b024bcc0a311861acc1e58a7b112e01042fe83dd05a620b442f826707a624fc26787911c1a3a947608e3d058604fc17592b89187028c1e583dd14f6225c0208de8912f079c0f488970b9e17440124897814629ec416885f07ba079c1e581e9112e00942ee88c30d7a0a848e348c383d2079c44b80250bba028c46186850d7e3b3a461ce0d03d2079c44b8025088e028c53d882d10be099c2bc83dd079615bc1e982bf05a60a4c14e897911863cc477e861700ce4c844168efd09a64da47254979888e3c147a6862500ce25e426993691ca525e6223857907ba15bc1e993209187111c1ee83d311860be44be94fd12f211f47808e4f1eaa4b24354879d1cad230e22383dd07a61acc26982f7118611f47808e4f0c324dc249ac05f2471230e1e583d313de25e418984311395225e0518a7b07ba0f2c0f183d3043608742ef82d30d0a024435f82f912fa53f44a688c912f6037471a482d8c0e010c24e882c90bf4c8c53d83dd07960f4c42f821b043a0b4ca788923112e0b0c461897d09a60be2461c21d1c260f4ca6b8e0505ca249a44bc1e31182086c70880dd01a624e4272885c90bf29ec42f803f004e4d4c7a88e0d1d62399465587990fae49fa42fd35303d2079c012885f04ea1eac1318ea890bf173c223932314f6230c122893510be225c49b893f8dfe3ac244bc4ff015a251444b8545127d24d653d83d3027602dc05984e912920ca449a48c383c6230c223935307ba0f2c16991f31c364adc23e89371c1a0374069893b09ee217a9a9ceb9264729ec051857907ba15bc1e985fd0d7a128432b86270c5a18ac990c2f912fa1372971d1b508a94b1602094faa4c7388c1618ee09c37498c70d52c38d76195295ecea504fa3ab2940d2811c194ae6956894ca56f15e42b785690aea387c16192f6a5633b4c1728e40a55b29b40508c52a5432ac451b80dd14e94a061618ea4a4c70b0c76c520f87ba0f4c0f481e50272136417c4935a31a24d28f9c1e703d2248c4928024a38f0b4c3424f8184e64a827bcc3ad05493c8e2fe86650d5e1a0a784c5fd0d5e483a6fec62d0ca937d614c931a9bd30b4c2e54de58b4e50326edd30d0a5937560459237250d374e0a78a589b9f0a247914a7b94f63ae46ed80a307ba079c1e583d303d217f435e8f7905a6086c7c08dcf1bea37548e38de90caa08cc14a80251bbe0be417393b51c0225e47848dd29bab37d40f481e723e60f741e9862d0c5618a43d58ddf05f2012c1738dd51bfa37a46f2856f0aea)) (q (ReplayFast.packedGroup 6 0x38340458efd278e392a047c197022a0f6475e81e303d2113404785690012014c03a84c1099a376c085813b057e0b3c04589cb2562200a2b4c197099a023c2f6844d032e04541ec880129fa15a402a88031047050404548038eaa1d748b1880f265239da2b4ce430ad201643e048018292483a047c197088e045453d8045011e050440084cf1c6d200626683d9028215a430986a90a224b4a3edd3431c811da60a08e36811f0f640cb844714f6045402280470bda023c26683dd07a61da417e91ca8ed3043c96b85698af215bc2b48575099e47b2047c00903ca203440791c323ce1d7422b808b011e015c0db876924e2398a3b4c7691045058e0f28ed91cde17bc79e86130c8a203c3ae808f02c606dc7b9473f8bee1cfa3b4c16904591cfe7748ef11dda199436486052475170676c8e6f0c1225b4167824706b60aaa0cbc1151d7a065c2e08027005e00b439f874389863ac239fc1e303d2042c16793171db1170675e85c10e7e04ec6ed473f8b821cfc1ec8ebd03c607a42608ddb0292042c72782bf059e015476e808b0f2a1fda33dc4c308c5170675e86650cf613042e0467b808e00241ec82bf01e219ec8f387f71d4919ee30a87dd25c23ad230ac1e903ca016c02c80551e02393c17a81388b83011c022804907b2078c0f28109027617043ab808b011e016c02b81b724e23a522e0c3d91d7a479c2e08e6f1cda3b6435185ef045a1a141a486051e8117068f391c307b23af42f684570e7e39cc76e85f7045a3d6419f81690c0a023c37486850eba1b24351880f1eba185494c4197822a065c09d83d91d7a078c2e0805b0c2e19ec2608ddb0212009c02382bf1dd21fdc90c846a8cf7185c1ec8ebd03c61aa433d84c124a204240138049008e0afc76c85ef29dd19ee30b805b07b21d0496b45c187b23af40f18f550982376c71e8109004e011c79882bf1dba4b5c8f587f6832f04541ec81e703ca170410e81970e7e3d5430986a90cf64b5c407875d0116023c0298e828cf70f6475e81e703d23cc42228049004a19ec02993a28e7f0f64a794197843a0f6475e81e703c607a40138003005e00b43a186a90cf64a9439f8073004a111473682cf032d19ee2bc81e30ade15a42ba81e925ee19ec798474383c607a479e867b1dd11cfe0f181e91c96390433dc4c3059e042a2e0c67b1d82186402c83d905ce1aa42e092868cf704541ec8ebd03c607a47808f0d0d52397c76982cf008e065e260810a822b0f6475e80a30152014c41a811500e601c433d8aaf0e7e065c7098f011d1a00a430b808b0eaa485c96d419787b2028c08a80730cf63af441a8aaf0e7e01c402980a90c321d0c7c680290056387c70581971c52381c71388470bd6385c9538e2c8e87028c02980a907b2022c3aa916326520b9c1ec8619015248ac7aa473f8146014c0548e231e0a3d9c0148dd48cf7134c08a41979c46382c7098e31090a200a08ac8350146014c05483d91d7a04540cb8f4d1c9e387c060867b25ce1d548b1876925923c0408b82dd05d63d5475e860901460064332923b0d664a2233dc4790916126479841978146014c05483d9032e121430b93a10c2e12141ec8e050fb619ea12cc4ab042717b422a41978146014c05483d91c46394c014848301161d548b181971d3201dc78286251061065e75e8e531c46028c2418e011ece02a441a807f031a01f4319819705ba1acc93541978906014c1ec802901161d543b492f8822b20d4051805301520f6475e83dd07a6079491e8ef5155e022c3ab875523ce485c400843f04b20b7417b82fd00ee095408a8ee11c46394c74c821327a60b0c06087430b7e2fc40cb846c822b10fc05480a300a60f6477a808b0eaa1da490b923d0c2e11b44158e411c223a2c0608115032e066c496873e905702a4051805307b2185c75e93cf271e39ea400cf4d256e1fdc76e425992a202a41ec8ef51d7a20d455794f3014601fc154825900ee02a402983d91dea3af441a8aaf01161d5490b875723ce005c7708e231ca63a649ee93d31c02200479a85f91ece3dbc4158f6a955f120c23c8f4d09163a424a8c83512a22aba6e7ce41255e3ba24a8c07f1d7a1acc05483d91ba648f4054807f029e295c1848a6a906b01fc051807b106a0aa41e9807507ba0bdc029800907b23af42668e0d12a23c147698e131b9e3bf2706c48f28b12546051805312a23d9c7748e291e7a373e24593ce92a33bd491e80a300a602a494387a30eba022c4a882ef18a6386c2459262906b028c03a807b00a63af42668e0d07b2373c41a8e591ca6390c9898e4a906b19ec3aa875d22c6203c73b8835270a3d9a73bcf051e1a4b5c77e4e0d891e12626e7cebd08f2126424684891e692546729848b1c9519ee9738e0c8b8b47443914499897647a21eccebd04ce1264764886f1d5a25b4051807b04ce12647648ead12da028c43780731d9215e42b784dd0cca126413383d90aea21bc319867b27660a3413f8f4d1ca63a64770843f00b60504304896d0146388c00c80090052030491d824504860d6c1ae82bf1cee1b540dc815325da0b7408b876b0eda1d8c3a187df0eb2204c2e28de9011212ac79a847923d119ee1468dce893319ec13385fd0ba6126435d865b0e6613cc34044998932375c33d862d12a119ee13385fd0cf525b6023896c9ea317f49614f1787ba) (q (ReplayFast.packedGroup 6 0x2fde1fc8bf68f4b01bc3d24e7b80764e023f6c0670fd9090630682409cef122494d45f7807217da739c3f728ed39be20293e49cdb09d49644e67883e49ca731c6a70c3a0bac72fc6610d25396638492428fe307943f842118b6608424a8c60912a1394e027933a9c9f0a849ed4e4b893e4c3a03dc07b23ed390e20d915922aa390a723c41f2995390e2d38e3704061bb40c6852c9c83163ca6d4e3d8b4e20dc8ac9155040a38e617594969c6f106c3954e3187f216443bf883903da50a48b44e2d8b12059c1fc81ec9c53168c9f94e238b1652fa70fc5a722b245541bbc20306ee1caa53dc58f14f5084621081370421386e31a852308ed385e20294509c27095c2f28719067245da708c3371ba5383607a949084af095c34c91a68d9b05ec1d6836d06ce1b3419b85e50d32374a1bcd1550e5a1ca42ae83790eed382e1e88e07878a0b52003c0c10062001a0c8c5a50322080a702c5a10b6e48043fd868d22b2474c08782049beb16cc6f8c12722b9376e8ff872a9bab12e42db43c787ae0f1c11882d49ba70be417e80c52839373e200940506d133b61f6940097ef16440f74bf18cfe0b6255ac07304c92abe2cb81fa95171d4c1024a7b81aa07ba533c5431b1d272e2c085b692a3011c1678246925b181462a4847805e17b430b8847011a1d5c3aa91c3242e115c29b8cec908f185c01785ed0a9614fc94784568fb7016499447a5892e34423a6d1e725e915be01d85fb08ad14f6300938a889b01ac0aa81cb0365058e0f381e902c50f663029282812f17b424387c0811f023c04b8dd6813b0ebc1524097813a025c085c069238d025e75e8097021601bc4168196821739a408541979d6211ec75a4097813a39a41ec8ebd02160f742b783d30aea0794037809700da01ac04a809305ee14ac6358bf70fb502767348ebd013a042e22680a2813b042c73483d91d7a15bc2ba806f00da027404d806900d614ac0cb83d307ba0bdc0f28a59142a290453381910fb5042e1ec874d014602a41e9806d07ba01a417b853d021601bc2b7857500d614ac75e81e50f4a1f6c530809915691f6e74682e51c711e96416893e8a7b01bc2b7857500d614ac5428a591516026429e8a1882171d340518ebd1e1201bc085474d9cd21d3217ac5fb05e915e62fd803b0af11d362268ebc8e8703e4340467b831e3a1a2dfc0670f490bd601d82f48af317dc1a4874c889b05346ed4261807617ec909410b8af215bc03484dc812319fc082408f9d7a0244085844d011e098477c41978276376c054410b9d7a023c2fe86bd021618ac0cb410b9d6a024404781e703c616fc014802b02163bd470393891c2e06241b287131c59042e75e808f012216fc016802f0bfa042c33d8ed882173af404885bf005e078c0f482cf0e86042a2dfc05b0122023c1ec8ebd03c607a42df87db04c213046ed8149021604ec15f82cf01161d5490b8dcf1396392c9578f3c906b0a544b647db8b7e3af404785fd0cca1abc26086808c43006492345bf9d7a023c05187db0b7e199435786270c4201cc6f846218c4e199435783dd07a632c4310931a8ed3137c3404621852a48f426f92cc8b7f016c1ec80a901161d5490b91631d7a023c2fe86210ed218b491585bf0c3a38a49e98dcf052a195435d8f848fb73af40478f0900b60f64054808b0eaa458c2fe86bd0c42517c3b4c465241a53f43f6462180b602a4045875522c6028c0398ec1250e3aa230ac25505ed0bd622a91b52425098624d9458812300240518047008a0124013808f07b20f741e9844d108e18b404882f50c2a0bf413082990c42016c3ed8769038620d4046873f0eaa485c6e748359e7a392c0a093748ed300240518045004e39fc3b48f488fb73c9c723861d27591cfe40081c324f61e62310cf311ce63b747278f1f0bf605049ea461583c600240518049008a113475e82f50292130408482bf008e009c1ec8e651d4a4d0c75842f58012028c0248ef88123113400480a300923be475e808f108e18b400480a3106a0bd422685fd098202440788615057e37d402380450092009c1ec89510eae479c3108e6f1db24f0478d46219d7a023c423862d0012028c41a82f5089a00442fe84c1012203c430a82bf0d1a011c0228049004e0f6431081410fb61da2310c3d90c42272c76e462187b23af4045922b0eae16fc31091c323ce484c76c873f1ccd211e53d844d1d7a023c1ec892d0012028c0248efd1e0211fc0138f0d108e18749d68e4294f7113400480a30092023c1ec8ebd0492016477c892d108e53f44a8875522c64a1c12886251ea9254600480a3008a009c045808d038a1da2496c6bd0cca189c6f847a58c4a1e92423c3dd07a60be405181e903ca052409c48358cca1abc35048318d0203fc341444d811e18ac2268ebc90571aec94248038bf64f52400c5fb26d917062e08a1b02ce28ca2e0c16d02d228422b4c62b089b17f435e8197892a194a047c08f091a3ae20b1c21b008e0092047c08f1d71045630380490cf5023e08a807f1d7a065c223808f004e00bc016802b14f6200c2e0408f832e133408a8197011e111c1ec844d14f6012402280471e7a1aa40b18141099e392a226c115032e023c22683d91d7a200c77e880100b2392c0a085690115200e30393928ad353f4401444d9d7a13041ec800900a601ec03a92510276) (ReplayFast.packedGroup 6 0xe4421552a587da0ad42008ad915fe1644118917f05aa4a7e067866b26ed47b618880c31ee647b45908d0d07220fb41188baf080210ac3e4877f10724c5c935867f078d49ee3788728a4d745d48b4816124f548e619b815506cd478e1f68720a3af1574395516d98160f0465b4f8d8d36475a7b3d29f07813a7e378947a85db0bb43944e13834e075a708c23105ad283e0d0881a941705f41b348f187d629ea061c0c3075a3d0406183850e6e3b3c5058a0f24720e141f6840f08561f1c8aa83ad0646251464288f128a62ff2507c0c3075a3dca505ca0b018528361f6832324d64dbc5c74a0b87da0e14207842b0f9220e43bf84e31f1923c6200842111e23b448c5491d80c63a7a107cc7302222ff2086c06900e20752068c10d1815030e06180d11ecd04366288f0516f5034609d80d10186043448e820f063a103c1f68ccf08760e4c4a1cf31109d2476061926a887710ec667420f82f6083c05281dc841f100c210932d292245b492c820e8db30f3c1eb8e108d9b455c101410d881e030c1f6831d199e043460586cd0efa1dfc70f93a6821b030c068831d199e108436c877d22aa38a40868cf48db3030c366c31d17420fb453d84e319d519e6110929a818703441f680c30cf205ec1948f41141a283c36c88f118a20b6c6c5469599523c3464d46798186034415a83ed2701043609b810c8187034409d8323018605ec20782b508020fb434a823122fe1b64a5e82d506ce03ec41b88430c0a19e411083cf22aa1f34366842b137e387c714891d2996282a34ac40102f649fc1f68943128a321464d858d11e22ff416d87210d2a1b5c1e78ea885b7103c16d4695880205ec93f8c9b0b1a250c39187210cd61b5c7788ea907b60ce434a48f188021084a48916d01d203ec2b085670fe24d140124377a92e478c4cb40c38d46103c15a840107da030c118917f05aa033c335867f0cf219f40478be10e4620dc42088430ea21f345fb9321085623c44768e1f1c2610845bd40c3881e0b741f68b8f190a030c9b7842b10921e2c7148ca5236a2ff42d38376a36b069c10846958db225148da86950cd64a929c0c3291e823d245f7917f0cd64de62c880cf26ef1c8c9bad19d17ed4dbe41c877f0b222fdc39180cf0cd64d8a8dac7230db2163464d4efd90821d4453d40d1a57a0344923443ba8a6302a1e0c5a723690b6e41b88431c3e3cc2159c1a505b5034620083ed01a205ec9969491019e0c446948d2f1ee608c477e86d906ce348441f83c7089e1fa4335843a81a347b4351831101a23432061c59108020afc3e483c10efe20e45fb8a7b22d21c8c06185f105654db603480b68db3100411886d8a5c71cdc971909aa6d332dc7828baea5874b0c69b527f820249fa068cbaf0b220fb41c9842b0f9203449a65327996e3c245d75267a64e333a40dc13324cd1b661b3836d078e1b5c335871e8cc7164439140d18f9220e43bf8401057e2ebc8b48bf714f60f0436c80d10567198c159881b0ced0f063e487c703be38c4199877685db0f041768380a6a7105c102534d90721c8a9a4c04724b14b7609a92dca68b079c19b9176a68705840bd8bd1256f16441fc932903d904c609892b6a67705fca615329a33a45a2993cf0917894b8e1d292e2a64733b46975321978a29ec6bf5317975e29ec69453138476494a988d25b00124962987c0fb00494be63718368a5ef05dc0bf8024a5eb1b8c1b64efd8ca23bf2973c3a707262cf2971c39319094b4630686e2a59b0e941d38afea593102c2068c16a58b0e9c59052c38222314295ec311065234da95cc3d707920da295bc12b00494ac60ba8024a55b333c1c88b10a54f19c46754be18b1a16445f052a5856a10048d382fd26c60b5410e80c500e638d4118823b04c645dc2eb929b866e0092947c40122ee462c19c85e4a5073c243c3884327fe3682940c3f70b223c248ce8722a4ff165c0fe527b8dae0dba935c323063a318a918c2f924620bf290dc1f9243607ea931c17b06dd0af68c582bd07c5494656c920916f5491e188831d196d47b620591eca4730c7491c523d8f9220e4676523987da333c6788409230633b28efc07323bd48c60398262a4370114083520f83f607e40229258a41b34648fbc30d191947ce065925b22fd47b62048d0ca3d703148bf51c786720f8a8dac11104093e366768be714f636fa7aac4011ea93e1664d8a7b171d3df646192089ee70c8c1888c729edf19bc85e4f6b80da09727aec7c910723d727b3c329063a33e27aec3ed2802372a7acc23b05ad3d5616a8f4d86a60f8a7a4c40106220ca47a08d3704621a627a0c323065232a279ec3a721353cd620491829e631f342154f278efe29ea78fc40502020b6278dc18f04013c36337948a9e131644a5f4f05a2f216448ce94be9e03100c0fc4efd81623bd611882ac9de3100411e8699856a0b5234ac6950d321792776c27f27a53ba620a93fa9dc33834a314edd806e4ef2423c47d108d25f630c897c9db30fb4a6c47d380b21f4a3d7c4830f5d0b061f782c09da70a049e74ec98b3e486a75ec03b26893ad620c945c9d5b0c447be4de980b637a2754c40328613a661f894089d2b1004a174e91891a4c9a746c03727813a2e140939e9d0700e49a44b4f8a9a2d3a73fc05f26210ace10b82b29c830fd47204e378b4e38da714c4151c51))))) (q (q (q (ReplayFast.packedGroup 6 0x1ce47678dd905fa1a34319869d0d9a525c8f5818f1092173411e8b49128a0b545e8892d2979376661a89d713b6043c039812f040a1e2c41c894517a245246cd858d0cde1c7436b91f302fe05dc96e4831941a096c1068831274a0832418d00d18691b3620d85a70d9a525a3bcc3952135096e200843704b61de48ab821d041a0ad4200942f1062175c319926b1ba60b4c1ad81f490631de4947820c84b745dc3bc83a90756455c10682b502764c3c319825b0c5a474c418810f06f247dc0408dd71bb147de8fb8af0a61f10041068779086e4a3e1d482b520b248c2935c177268a159c7805177a39a08326eccdd91f6645dc14083531f5120c6200941d106148ee3778d86a3ef106c4cb878b0f1e21344a29453178947ae947923aa2af100421b820d234e416634d8732a01b106c8ab495b9f9e09d47f0494587f24dba418c95b01651de68c8820d941a403410688310ef230d44a2920c8ef32834806820d106235b4378873721921de4132483187560ea47b5825d00ee4e64987437997fa2bfc4318c84841b4034506820d06f230d44188945875a2d244318d6c90632834106920c86f328341068d19061a083441883790ef328346b685d30b621bc437d90c886f328341068c8d106208345068d6d03ca34644eb89db08021bc41bc8ed121922f4437d942f0ef216c41f184b5056e534a1bcc3f9082208c4200908b23ee0b7c17383790efa20dc9354831841a1cda3bcc3d7066e4e3a34ac8430e490836806820d0d2a100421b83a907561de48f58c731a1a2c8460b818f20a60c9c13a8d370d8241623bcc43700d61de234ac401086e0ea41d5894510624cc434a91eb286331cc1938d36a66304eca0e930fa3d631cc6868b21182e02040c78fa0906310041d583a9086e04ec11d8830928b10dc09d9271106302cc3bcd1eb1289083610685b30ba51a5635f82d68123024416945d3896a01c48ae420d83ca40341d48695080210dc1d5813b0ba61de4987942f1062462c1f1924f02ee07d410682b7285e1a5499894d3164214fc69948319d563764418827318e550be200817f01f607d2998c2b729a60c3457f853f19494c3e059941d007e07d23bcd331201a0ea41d58385031a4c3c6398b21175e02043bc81671a5d4c3e80683a907560c34a17498b906e4554714494598e62c840408fab04ea0c9c7d986c11a6d20c6755873305ce1ae476145d3a01a0ea434a8401086e0eac09d822107ae0ce419b835305aa0b4c106930f0ba508360f2820d0411174e34a81b30b62457406285d28d2b262c18689448ba7009407f86950b92174c41886bb242a50be57f854b19411a567a89475242a1a545c7541d807a02ca9eac81b04114eb66f1828b1bdd4c8e2b0856509b94b8e454825f25da0974a4d807723d64f5294fc315061a32a28fbc59107f20f5c1e3929f22fd032e065925b05b147ce200836d06d608ec94d51eb861a3214107909597fa404e3788de4a01b283484a8231201a10042188d192396404c156862d23ba01cc03b8209186a04447c9901102860c547f58da927221944807847f1b25404e20084311ada4254118900d1a32275c4ed813b00da404c5a491eb186a47cc088818f200e48e40d751eba66247dc118840124724eb42d891eb22b947de1188401007e00f499151eba9a6493c8f55013a01a01b484a829b239610042188d19027602940588d93283a30d48f98111202212048095095880210c4906500d880210c46b68401086234648fb8231054e0a9409d92e316920e5c83d831505ca0b9c6d4900d212a1abc32880691c2250a601e80b4a5c710042188d1923ee08c415382a513b604ec0528099283a30d48f981112016403418a82e706e636a480b90070d5e48e4971541d93ae276c50751f7880210c48fb4f499e923f3a9ead2ef27a950364248e28a81305841b353fb8c521be29f9c3f922ea1e1ca3553e580d202dc0058138a7b7128432d5393a726305a9e7d3cf1a194f566868d33182e4f4e2d2841b1c52066c36653cf9b164e0461553c7a78e09e413b8fb2a78f42041478faaa7831064a224f858b9a19523bcc3f90ef245d234ac3f903d63e148ce8694a77f1edc3be539384964e4a9ded0ef1f9e0a0c8694efd8b220fe4335867f0e4a3bf46cd4a0f8b6612d4507915ca76f01cc03b9006a76b1bc48645381882e4e029d6c06b03654eae1cb8b48a74f00f416953a5856a04dc17b5157856a0bdc8d3810f0d1a455c4cb53a3821e52da6e7c23d1b9d4e8620f8430a73f01b4131539984ba526c03b8208a7270e5483d528f8e324a3a9c7d17f261f03a4987538d8d1a1eec4258728a70b0ab4153806d04c928362128a0ca7031a3c966c3c122af455ca4b52c58f1e2134a294ef1856a3e3233ec67d1de1283696282b508024b3411882d50cd628348bf810107da030c973840f08561f1c3e4915510721c8c2ab858d0e561bc46bf4f8d88423e329bcc0fb05a54dde0c78382a5c7493c16a52c5881e0fb406192e310861f3418892c508554c8e8bf83d706cd4b8e1889322a59b030c1db92e2a54b169c90451eda5da472c12e80770a5d3d267e3826f1fc128361948a0d257a3d047a48bef056a45fc33583ed26f128368f682b50646100406183ed254a103c9bb82d50462283496693a6a6ef0fb4335867f17c21c8c42088430ea21f3499093178812) (ReplayFast.packedGroup 6 0x412905c04b241552fe023804506cd48ee378923aa90b4a945b353aba6621f1a9ccc4dd08e21412009c0130012041a505c2371415387e20a8e1f0ef94b9e2d3841b04054a0e20d8e1e9d53106c4cb40c39d524734061516da5ce52124edd39900820d9a1bcd3ab19b107260bd916d2921030e1bc81c929be276c1bc81c901864a0aa35d46b0aa6152c6d9546b96be151c5a840c386f20724061932d19b230d46d08d9b0db639cc4a2c945106d276e1bc81c929be0de44ed81c9250751aca5f831d10c630d24edc0c325050de64ed81c907560ea41bc53ab9e0a36a2973d2e727554a0e5e881c925054ab62ff86e30baa19524edc9db29b24ab46158c3515e20e44a6e5485a5ce35b2956d4d90392537c4ed94d903924ab418e9484a9bf333c18e8d6ca55b104c66c92ad16220fb48adc42b22b64a92a6ec737213553667548ab587f649224edc1c913b64cb4a6c80c319b235b461a8d9b08261cdc84d8ab50ab1536e2e590bca9b3276c20192491d51276e0e489db231a3aa40e4841d13b7030c66c8d6d186a2f444ed8f08a9af09e47e754c38cea371284ac137212952fe5a4831d162152de346810f05f50de61bc831928d5527633a9280a917517c41b54859692152c6d0547b92861cb215dc2bb292551de10f821d05f1502ea4b841b0b4e502a9ccc3672732090aa35cb111816218c66754638c121a0a34fcd8b28be314234ec69d0d3e1792a2fd15528be1a34a4b545f882607848ac9155132e0dec0878777055e0bf2a2eca0d00ee0bda1bdc4150b4e38dc1bd8202a8a337945bd51c78e32471aa24d44918c60c84654544986320c9c67c4a0d941a0bf2923cfb31f5609bc7d451818aca129c90d4ea983923aa48c083a9248d50762a58dc6a677165c201933a887710ec65b53c7a3ee2e3a9e1c6c923421b8a9d0c6f121314e3e284857aa55b4ab466c46cb86d64e64365516da7324f0c1b34ea9a2da4e3c754873708064e82754d38f0e6e3aa48b6840303924f1c218443b883210ea9e3c40708764e96183892c9d5345b4996817b0806072421883cf080e10ec7549399060e1b8c6948d0d0bb61b2433a86f10d1242ea9ccc3670c1a0daa9c9c6ed0a654e3e0e480bd248d4d0e25384dca48f491c9a18d18a4cf499c65b537987ee50029b7cea9079e52729b4c2a7055a01b48ee5345967a3b3c578534386220c1c66c5331a2aa38da8b6d16d175e07241838ba0a2db45b40e49246a65301c40d742ed882245543db82ed0eed45b60e4916d25074a0c66c5327a6d234da8b6c3fb264e4e848b6532783924c9c3c3884327fe34ba990cad90a962f9a987c6f117894b8e8b89168a58b107c8ae528f82ce4fca8a7c41f229d49ae31a86f881a3499c20c80d11ece4e045f7526798164e0467c520d862a0c1c67c51f7a6523c228b6c1c908320c1c21dd16d0f1e213421d46958f0e1a528f9cbaf26524c9a7b3cf671e1147ae20881df0f093eb69338c2b0efa10648ac83c097e34f1c5f88faca3034604183830d18c546066398319196d41568c0842a9ee7162c7b94f41a4b6002492944239e82108c6464f85834a4b627b9c16703d93b3e08890129d3f01a403682f6941b1a7c13182f693b71df44a2d15528a51dee7b9920c8ef3104474f4435880208ec9bc42f3880208ec9d3420f883e10d2106c6291f0a1be20e4ca0d041a083c20e8421186a35b43bc81c9075a47aa0e4c20d041e10745068d6d084230d41798b49031e1de41c28c8d01024a943c6877b03921e2c3bf813b0802108c33e894517a24524a178da108c6144482a93371f5d25165fb9157019e366c33f918885e72834106820f083a32342108c350b4e35b420384010de2514c6f28849109a043c3bf878f1d9e080c0cd8da50b5e25144ed8bd105e6470426e856503f1276e106820f141a10742108c351ada1bc44ed8de48ef30834107841d141a35b42108c35079e10043bc82311d2a0d9c36b934323d7218c5a44779941a0834107841d191a35b439b8778a2ef03a4066515787f229ea84ac69b05f52fc6146827321d9276e08789db05f52ad670f883693b71a6c211c3271b51083e1068a0d041e2fc44ed8d6d084645dc14b87370de23ef48648141156a40724edca0d041e34644ed8efd862a36a24edd095080208341e791eb04620d9c1e8917f008a0b5474a86d717e2283410789d713b63bf45e8817701d200940399156a3d72fc484a9177a93609748abc07725b142561078423041941ee40d92d89d9f05840bd8bd11bb30fe48ba4bf1941a083c68c87371ada1bc4864908b05ce368486186db23321b24863420f841a107c10783ab07520de4186892d9a1a305c4318b20841f096c10683d10802083c11882d50d7e02f2107c20d041e107c971483182f6074a107c20d07a2100412d820f04620b5415386bb0179083e1078d0d061a32121cacbc507f22fdc1ca9320841f096c106841f041d0e560678bf0841f02f4418820f072a41ec13a86c1212120c684a90132725096e39980bc841b08348bb892d0d36096c5069177125a1a3461a8d6d106236a4366818f16920eb41938c8c925b096c5068c351ada105410682b505fa043c96289969063096c506820d1ada20c434d820d141a096c6b69177186a169c20d82b505fa043c96282049063096c5069177186a169c20d883113b6083415a84011b52)) (q (ReplayFast.packedGroup 6 0x4fe661088631a7d4dde19a838b26ed1c961f98724a79f18349b45399984234fc4318b2ea58735946288d8b16ce521419a841b0de2063ca2552678b5e4e627b3c38b069d3bf606880c31dfa3d9c6a58c350b4e35b49fc94131b413d9e7b3942d24ce02f41d783151259499e9e792c3202631427b3c0d107fe4fdc7b392669dfb4c748e68efd1a314c761ff931ca987172c85e92a7a98619bc95354c3a98633e2a86c3f12a1954de16986652a4f1824340551b803a005c09c551987160e0aa79c66b05ad4fbe20893eea36346c474c54518db63572987c3f929e51b4e3698509067908461c3950481a3030c1088c7d171e0fc4a2880d1261e5464a938c8caa332ff45c791f3883a0ff4a8c421184224c3c06191f308361d2ca8d8bb91a9634fc1fc842b2a63452ca29551b81861d2c8f9841b2a360f9c21587c70f9245648aa877f1c6e1bc4a98551b97a253ac6b6474baa361d2c6a5551b873a0e346b651f396f6308461a91f307e2103c21591712a3554c661595312a6b04fc754515b8836456a1a6c335069951ee207947aaa67125c05a553197ee2f12a97d4cb0df554962c894faa8571b7434a538da03a05047de530fa39a5142621c71906760f8a422c01b001a0412108d45101a2030c20e8211108a2ee45bd841b201a2f149878249066a0e34a158e36908b0ff442293f686ef45648aa8376908b0ff420e80c30e66546442280cf01aa462433f8c42908b54649ba951a842303441fe9451018652844228bb915b20e845e2930f066a10541088137031a474c9c68382a9ff04dc8e951758dc216240b49436908b51448ba80d0869721141a55175856a030ca9791751ab20fe48ab878710863c347c68d64a2eb54bc0ef83fd294210741f891750efa53fc9908415066a54928bac3f114f645d45ac552f89c654ae399942caa530f9c9165451a8a2030ca948baf1a0253f46975529aa5610640618bb918420f043c588392a5154ae20c952b16f60f049c0878b17de20e48d584e317c154ae20c952b0782464c3c5552ba9fa3122993c335264d5146a2880c32a562ebc6808d192a5b0faca93552b8622030c5e88d4b29fa3682a87c16917cd54261f98f0ca9fb542c8ce9412a78f0fe49e354fb8736415474c54cfa33a455a9e3c849109e4f1c79852bd843608741534efda57a3bf2a28c0c3299e31f46428335171e0fc40ef8c73230a0e34a2854cf8186533c5dc80d107fa463c597928f1ab9533e06883fd231e533c5d78ad907e610641d086dd178a4c3c19a95030e56155c2ae94512355538601e8104a9bf172435054cf81a20ff48c794ff2a1e4a74a67518f883e463aa67c3f103be2cf419a918528a34c9c41b419383261bd28bac16522e9513620f93a387fa10da993c6f105d94c8659e929d8b22537a916c40f29c10df61be8e36a41b1f1c8f5d155288910fe37891ea86f310fc1bc51f3873a30d28f5c415071a0cd40f085a71c6e37943e1884b021e0abc3dd944d05ed3eb60878de49ecf0c849068d36932f18ac2f2474b872634fa364c045245a4a7234fc6c9299e1be21cac419082a34321bcc0670e961fb2068d32106f20344a968ba1072a10745e28b7b0836169c0618bb907e6078498787c328a20abc9d1439596f62ebc20b82b101862ee41f981e107821e2c1e1833517890346990837916f62f140618bb907e603445e882db29f503465bd80d1178a030c5dc841d29f903460688bae86f30de40618cc3230a21043a8950b19e10de618e932101860de41ca95091a950e5678487871086030c34f841d2a36265c1e4841d0efa0fe4a2f8394932f030c78487871086265ca8d469f9ece3eb419a91eb23e50de60688379264e1074784877d07f23c1434f5321a64254aca96cba1063a2f42a95c0c32a12352c18e8cc2aa130fe4a849527881e54368c987c929c30e7421553c787f25432990d3c72a4e4c84a7055278186549c5dc8f090f0e210c5dc9529a7fe3572a93d1cd060e47caa92c7b70eee0abc1088137031a0bdc124837ea9c3030c6618ccf066a2e842c886dd071a53847238cf5286e14ec0b0914319c51bd620a86f524ae38a2a7fc3a1071a2cf2990c0c3075e4c84597854b1ab94c861c283af29c253bc99054e181862e846678cc316220fc4a7f8165066a1b74a7053c7a78e318aa91c2d32a3b1824a8e5521856a462416a80472a3f180c122551d80820912a8dd1851841546615a919b10921e2c1bb499788361df48ac93a3132d545e3c38843235554568c291972889544e2ff86550baa1b92a88c60305ad1e263c491aaa3e71b748f9550f8b222c84a6fd4df230954363bf883922ea0d1c8b454ff8b2253fa9e3c0c318fa1b749e3550b87e2162c0b681eca8ab16440b69454aa1353bc66c55078f925416204842aa3370fe42c8877f1072466a1bbc41b06ed0e565e280c31a7e1b748c291f71082333c3a882b50729540e19a884910961ecca80c7bb069e06f41c154ff9d323c2458854fd87e6517c41b94fba8262f9aa79d15729e3467478654ef8dba47da8cdcbf723361c8aa76cbaf182e53ae2c894e7a80e514a9a0c04f268147ae15883f723d63c227b3c0c3177234046108cc308323d9a7d6cfad1a19538e2ff86e4a9c346c41a754df90821d4474c54dd801a005405946958b220fe434a8bf6a863011c9b3529fa53e50c2a6cc01d001e) (q (ReplayFast.packedGroup 6 0x1cc11c94a123ba1754371865c970f138c00d84e90d8255fc1fd83ab231a0f3c20e949b03922fc462d8b870d960c1ca4e8c6c970f15345c346cb8a86299200dd58d09d2138c36094c3055601cc156823724b2028c26484cf09a216d439b83fb23b216648a883cf083e107400d86caa3b316d439b83fb055a08dc92c82ab00e645440fd81f5083e158c8ec959aab3b1564521559b8a562d3aaccd1e908b64814305836cab2f167c2db558d8b6a5634a61558f8b3e3752a61c4e92b1e16bc26784c90b062bdc62c830d0632530c09b9595aab2564e2d085b729821feaac8c30d0632530a198c61f0661563e2748b4e8037006c0c1558d87521cdaac5c6f11785562629c95878a86311aac2c5810afe27d2ac1c923063a24caac0c5850afe28eaabfc5b50e6d19e6201867906d60da410d92f6aafb0fb4a7c52e5a5ca14a2abac21b2ae955ee06a8b6aaaf355e4432830510c155e618e8311129503ce0798024aaef17442ef8688a7b318249ec535f866e4d7a005c00b001204e24f1c54d0a86278aa20c54d288155d610e82a4aae71dfc72052b1807e4ac405c5571870a10aa8e8c17d00a13e462d091d098d3050409f8f908a83299c63485410a860c2c532556d8aa255b2ab7c06f008202da8ead1d504052dd606b80d316e955b629c8b5c9e9b01049b6435786ae3d32ab5c1d506b6076aab4c17d02ea206a57bc5510a9a2bdaab3c5392acb150c6cf5563866e05d40af5561834e14aaa1cc58323c54a6e2a68a7494db0c1c68b492d94da24b2928c40303c6462c94d83e2a10b0bac172908498d30c44191854318dd31662a1854d156524b6634892d28723162634ccad18d20c645414a6da4a229b2aafc5d50b921b8aaaec21b2ab7088497c55598aa2150c5764f7984623de2557c0f7155d4be62f185d125f1555e67683ed230555562d0840d151553ce2a18a50a9db10241c052c38aa24b0aa61ccaf0a9e2c0a533c54d14cd50e6181830714bd50962a18a7898b7316c2a38c5e8b3b16842ce8c3b0a8e311a9bbc54318814c862b1815ea587150c5a2525f8ae213721d1c3a30722297290fc6c10cb92d762a18b5c94db487c536831714b1494618e83110646314a90fc3050616295a496c30d060629ca374c127299919ce00a800903110e562f085cf0dd10e26496838907fe0e546b28c7d27ee497a1cac38907fe24b40689377072a5094a16921e872b4ddc1c483ff125a4b0c6f891b927ee1a2c1ca9321061e32dc1128cb71a5219cc928532197fa32146318c7303c2169c19a92cd26414b0e9bb892d01a24b0a9bbc38907fe24b40688ac527ee34dc9bb942581ea07d48e483d105a64e6616c804b28714dde654830319f149462e590e2871324b41c48d6518fa4944661942d24bf0c3c680525187123594496831b18f90e2692f8df1125a49445bd8bc5171e106c2d39377285a0e245d75377a4a224b49bb8ba106362e3a928d37724be37c49cc9425285a494418794eca4a330ac68685a724a24612a12d39926ee497c6f89425063653ac60554258636333a9ccd25f1be224b45fe94eb19094dde92f8df117de3144a758d8a87130e24a12532190923ad292fc92d01a22b1492f942d258729a418d8a7ca4bf0344562921f951a0c3c5344ac3a43e189c92f466387f21dfc41c8bf70cc6033ca7947b9a6ee0cd496687b8925b02f41c283af158637c44969398a4ab3ad48cb8f0ca4a3465c75a492d817a0e141d78ac31be24b0c92891b907fe10dc9fb83d1298624b407a868f05b20b4c8618665046a1a02928cdf1075e495499094530b4e212442688390f1e4614928532196f64a745785255875e4c845e24df18b66107c6f84ac381a22a645628aa3144e105419a86f103262b0c2d7955514a638dc92a9376aaab1bc420a841f096a47340c68a8d070649543bc5553a32e1c8aaa8c33525991a2e345906303e94d1620993449d231f6c91b8e90aa9f183437254518dba514239fc02f0e7d5536046879524251886a8d86210bc9552e00d9328aa9303ecaa3c17903e955160e784b48037006c00a81388c43188400f8138867b0a9c15280b10ca5056e0ad86d10679550e1c69118826b04d417d554184ba3dac03b81d2aa7f077c0f08b7aaa7b4c9ca1f5539928a1562a24c59702f254e294fc945282549fe1c484192849108e202927e81a34a7c0688422a53f5124068942d253d54ee1f8843e878310641e0550f82ca543aa42cca9044a33e2a24c0d128913d76338948481a3099c0688329018635941f38f5d24591fce0c687f2aa7303f40fb5501a82633c2176d15523ae0bb2a3ec47500f94fe61f68722a64f0fcc7c2d155264e15749f8437f85be0dfa77ec81b1f0a0092367c6350d9d034677e80d10186352c9d2c6dd254b1a1c863443b88764a929a2c78d0f764dda21dc78d0f7654ea068c0d107fe4fdc21d46c386ee20da21dc0d1263a030c1ca80bd070a0ebc496934527f210ec33586c307821e2c41c9210a59b0ac41f783c28d8730ac1f986dd066a51f437887b52a0110ee061931d017a0ebc496934527f20e141ca93a508761b0c328829905460a7c16b8101259a0f043c5878d10721eeca9c953b8de24ddaa9ccd7f289716348d552cda89630f404182e71f9d1b0e06193f90d861a34966944aa90b1b7438f544b98560fcc36e86f12a061ca278fc67f1e3d) (ReplayFast.packedGroup 6 0x3cbe7518f2eab5f1c6c35082dd0b7d56b62578454a4bb11e49cb4f298dde342a77dcf4b08fe380a4dbc6ef136d3a8e1e683d508621cd274ece9d1bce120c7994e9d88f612246f54e3b8e324fea11cc719047238ec935856d0ae63a6e29586fa8a63183c2984e3bab7e38ea747c3df07aa0be47a38eff1e3a3cfc1ba86a905ce343a11cce8f047211e414e80792b5e38ea747c2391c7639ae23c93971cc312042438f329c770a8475d4239854208e47308e3b1e9d398611c82a12b7a0a4c9038f069c7708e415082672b7a458c14e8f2505263c1c71d8e9b0e32133c72a805f1cfe492c30895c31ee138ee03187f906e64a1c7a7824d2b723da211cd5bd242e458c14e82670472398430c8e6d1c76018c12992871c923ca496d84d91e4138ee38c856d0ae63a3c71d8e6b1d46133c74b852b00ce1c04943862f1d3939ae1ba9291049e3a5c17384d91d3939861498eaa8473099c149829d2b5a20348e18e610c22186411c95b29cc30a74ade91632b8239ac7368e61242e099c8b192870e2a1c64794862f0e021464293846d1e41398613395bd22c64a1c14e8e611c923ca426c92071e41398613395bd22c64a1c90b924b1cc23e0c26c92451ebd39aeae082932b7a485c735846b1e0539ae149829d1df65714ad842398526111c020871b0e32086cadd85e51dfe183411c8f130bee39ac0e5925cab8b125c03c55c18e3256fcae086352b87149c38055c185263adc0338eaaab7f0a74ad755bd90160a7414982a104ce56b475d55bb8e361c6410d84450c1e1792adcc2e509b23952ad6c71b0aee0f842b68567043656b422395b50c1e1b3cad755b58e360f7c1ea95b51df63c7430c92d725323ca435186310f221a82adac4470e3615dc38c83e10ada159c10d95b50d9e179431895b90e163d1aadcd2d70e163e0aadbcf7525ae3ceaadac6090c1a56d430c87111e2556d641387111ef556b6ad687151e423bec26992bf1c9156ce30b86191e0556c63858f14ab5f1c543848f2cab5b56b438a8f20ab5b56b438a8f28ab5b4c9438a8efaab5717b42f58f42a2cb18941348e7f22ca0982ad4c06d052e02daad3c2c5242556960368041052602da2e2c66f0b89568e3388675157956561ff81f4a0db491c143827b20d956463479200aa9b0fdc33885c4a9ab16842c18a8a83171dfc41c818b22d1530e1c99504a98316b420f84b4a97f00bc2f98456845f00dc2fc822ea93f0b1413f954ca8630d74a1852c780d600fc96354859cfe204c3b287a0a77b4ef413b826b1f8d1e7603382e7250e1e74196543d80b209cc04552418c4a4902362c4af006a1b144194825904a398aa02c03b045d2c061c7839116014dbea428d64a3ff16842db91ff1c6d4d4e67986751b814d36339949ea6874db426e4ddb8b3e376a0c9c33503254c4e1d5825aa5fb478c383842a8db30ce434e86d8a4e30eac9b7484780b6211a3d7c02d0f5d083e1ff820e97c3160c5f04f458bfe3d1215dc3f129a904be09782baa3a30f74047866b07960b62702c41b1c09374ea3b8dd2a2a7169ca6047c3882a1f0a71ec405287917162c185c4905f0fac4174c4383ce310a6e7c5ff1b9d31b62058e3c97e30fdc3904b4f87ea07ba57bc23b23a12a161f6934c91cf087497e48318a862dda417d05503dd1d6e0ba875a803713c400d459d8db6239a2a0d19d0ab10f4e7188bf707ae454a1a9c40d105d0b2e2d784dc819304449a9401b8d720324165957f03ba05ec2c181db031a20c4200843107aa0f4c989801b0b6a138c27486bf0b32167499f85af09964d0c54242cb819220c4abf86c11dea2ad42748af7169e47b45f840c98d72006c16584e906a64c4c2b584e32afe0eac4f18b4f18d216bc29584dd24e20322165c6b9003613a416583ab075a470417d8540859713a43608831003655fc1d4842d2382278c57b8c69242a225c1ae82cb18d90d4e00d883103c616d439b83a9085a0eac1a986b90d8213a48e9956d15ee47b490a525f8b5e14aa418c831280a07740bd84e3021213a400d8c6918b115ae2b5925e8b3b56242ce841b23ab47542db46398c7217928c0c5a129893fae3fe85b698d331a47c981431fd520c635c93132ab2168427184e913c620c42c181090b6e1fec8ac8c691d5120c6a0284e90d82006cab685af09c616d4201918109ba1cdc55a91cb055620c252fca5f074e2852980d3010a51501635c931300365014abf83ab0b065564ab685a10b5e16dc26e87fb0ae2390aa02c01b09d255fc1d583a9238220c617d8830a75b172423b4ddb9bb616da9cac59f28e14ace95984dca62716cc00d85b522ba107c39b529b8436530a7a0c40105aa4c4c16c4f01881e4802542c10504765014a5f49e38a9a1544510483195ee56442a6929b06062a12268d3ad05120a34792401b89c655fc00d84e90b06134435f86c1099e13244f1959508020eac8c8933f01963d04038883093c704dc096841f231a454425a949b13c62d3c57b8f0129a608ec90a4f01889617842eb86f90a510d4e200835306b63c040fa85672729568697b81f8ab3f1d4c754433185ce0cc2acdc6f90a6556361f581eea987087c16a549d8efe1f249afc40f085547662c0857f1a491a26304868898db0d5c75d8c5b8e1e3b1a5c3c66b011d1d6e284935e8bab1d6c0ce401b80362e1c1d685b50e6e0fec36082ab055a)))) (q (q (ReplayFast.packedGroup 6 0x1a8c90b8f8b0e664b6c27f93371d41395628785111bf6386474247418e82192270ec3db1cc23cdc2328e55094602e44138f6d0dba1c4c28787051a9e3c947b8835b1c39398672a87190e1e1c244138dfb1f0e09ec8bd8f129cab209c1ed8ebb008202e411b83df07aa185cad5870f1e86398496d8ea10e82395413a8f129cc302e43ee91c31d063a1470c87151e55386611b845306b63864304837920c539560369337029628347b54e538a321132726c05b0056070c0464e338e3245ea70ecf371cf217dc3e892172b8e18dc9228f068f531ea42fb4c7999221b8463c4e1980820d6c0e894dd030d31fe3628e248c930f6c75d464784ee31fa229c04b270d0f6e1ed87050c920f6c37686032b7a1c3495587dd238602e47a18f2b08a64e242888e8488a700bca5f84531c3a12ac29843db8c92180c05c82372b7a191c01783db1c7642ec7c3896d0d7a39dc7198dfd0fb2050c78a875f2879191e71d8f4687b71c649fd866b07b6180cade8649046e3e1c2878e4d0c4e191c3538e189c9b19543608f8e8c8f191c3168ca304e63c5270ecf7b0e0a42ea70cc0b9046e3cfc7ba8f83005e17cc95587dd238648847418f7f27623a026f1ce7d27623dea1edc64907b6378a32cc66f1d7d0f6e11b865b046e180c11f80b90e360f7c38c83d504361b041ed89370bca18b417c86591e310f6e36083db0c5a09cc78c4de3846e180c11f8ec28cb30b9c63546498c06192429886bd09be08dc32d46498c92180c23282370aee15b42508e4f047e0de47a684dc86f30f7c1e683788c93180c11b95c50c9237ec32a86290e0a37fa324c6032b7914c638d86bd0d010f6e11b8658817311e49cb80b90a623a7211fc627279102e62988237008202e4a8f9341047e39847a74379829a0b6211fc23701724d0423d8eb2817314c423c823707be0f3411f80bb029a3adc05c847d1d66394c41682d8817314c405c8069003215b438d85770e32086c1bc8eba847f02e4034856d003214c438d85770e32086c11f83db1e9e0de630183790bc908fe240823e87b714c4735423f817201a42b685310aee08fc75d83798c4e137211fc3d507be02e4034806d05ee024c00c82370e361c6410d85e5047a463449640b9808214c423c823707be0f3405c84450b9e175c1218d1105b239840a88f4f08f63cda0a8c6bd0cad02e623c8237008202dc1ef8577017234440a580cc817308dc0208479017206dc05b853107be0f341ea83db0ae6086c01281511a22052c11f833f2562057c0e789db141a0b64aa0882d06f23c0c7108e511e6639d410a805f087a19221bcc47b1c3a393477f8e711e3a00c4060821505ca09c41bc453188f2378c72a8e190a6208dc020806f017255bc22383df0aee0f541ed857304361e94266814b05fa03344548025047e4ac43ad815f24f2073c27284f123d23a3a11fc23707be0f3411f82450c120b62298c60d0a623cda72ac48d0c1a378c92e8f368e171c2c3818f1d1d463d0a724c7031efd38666f1925d1bcd378e2438950932f111c11b83df0aee0f3410d87a50172033416c80250eb608fa4a8c60d1d751f8e10a833f017206dc21e83df0aee052c0a68e551c4a033402f80252562054473c86498a22001a306c21b0c06265a11bc2370c920a4414a821b0c72183475d87419d8e1c447574237846e3ada31cc71b0e32111c31c42398e36518c34082cf0956374401a8212846f08dc11c8649052a37bc1488de30e321d0438886e31bf51d063248295047208dc6f782911bc61834adc4237846e192414a8eba88d74b2c04642378c9208dcadd863708d61c4438595bf1f0d11ae32482372b7618dc14895b11e5908de242861700b6192414882670e8211ac78e8f2b0fc608dc11889511e5e4a624a8c02f101a203c8e1875d0426022c255813b0286050470c92591c9111ae133884708d5209e38c92d08fc71c64aa7446b8e823d0c23581b7038606fc73891bb1d2511ae3a08f43090a185c02d826708d61f943f1875f101e02349e688270056387479d8e7106ca25423a0c64905221d043888f1c8e83099c3248291090a185c02d87410c2e4a643888f2f8d463cba90ec04b27393bee38c926a935f1c3c7a1464b9eb61c0c7af46498c921c644d78ec70e1e192a751c719135f0d74aa7464b8c920a7c75d41718d4e05c2324d5c31d7608e42b685730436180c4cb89af0c9218a43258efb0a523a8c90e8d750dde3e3a90ec6f11f1d2cd690e8b3507262d027a5d4b31ace0e346a14efb8436180c4cb93971d463bec7b049af8436180c4cb92931d5e1c6c38c95bb0bca26bc799802f1e9611e4329916b8d823d827a5c2670e321be47818f5f25461f4e3d1875d0fa526be7a5802f08fe571c8b58267252256bc32886f1135d56be7518f18a51b1bbc946516b84ce3c54312916b0ca256bc9928f82a2d7194c4d7839722d63e3c17386b51f054a3694692409e973d2c9b5c6c11d454a4eae18eaf0472086c6f78603132e37ac9498de10c4a019c13383df07aa18a43138dff05f237dc925837505ce1e8c79487e326d54a4e4cb92931bfe571e38c86f8a52737ac6f0826706ea4a4c23c86532b8b1b0470149978e361c642238996ab8708e431d82aaab831c6c2bb83e10ada159c7a38f33088e1b3aadfc60f2b7b1c6437155b98e2237eaad9c62f1bed56c6381955f1e55) (q (ReplayFast.packedGroup 6 0x16ac2bd464989ce065c4f785dd0b9e13844f086810cb116760f185cf0bc216743718ec4832f111c22286c50d9e065c32446cf888e3adc23e85411d75192632486898892112c2dc85bb0af51926362844708f642ba120c241088e11142a08649213a120484f4649848211ec12086318a82111c24390aa8a8311e42eb85cf088e18c42a090ae8c6311ec23c85d70b9e111485485418d82194a28ac6491bb1143e2a08e408a1b14348ab44ff842e08641e144b38b221f144bc42418a2a1a2412084ff0966143c12084f313ea13f443c930f140d1456318851509be0902318c4b30b361ff43bf883917ee12bc4bc459b8b22565a28ac5910b3612cc3fe851513e9143606a93e8898b14343d344b3848212cc27584c489671b1434482410b222fdc3c1877f0fd21ff42db855b0966137c2cdc5b70b361b3a262c6c50d12090426284df10ea18c427488868c630fe42c885c51e1a19bc2ad87c4898b033c318870b01aa1312385c2410bba173c35f8768898b090426f86c50d1213140f585988d9f111c22585b70a7215442d089f91156558448844c588921114262854313e91b1631884450b7216ec7598eb110e11a2612084eb0d111a961fd84368d131a24a7e8a028d13220406189a88c97150c29c89fe8c9346744bc45158efe20e46ec851522d109062e785e1088a279c371824127e5191e36b8161256d18e69ba89788a1f143c28892b68c631114854460d8a2a11622f2c5f5293d14c60368808827b04f404341bf80ae06fa28dc5ef0c8906fe01681bf05060232289c3ff27ed13461fb86710b061c8a1edc5f30c910de61bc90570a3e42b21bcc51d0a36417212cc241206e143c81f42418a26144485242158bea085211cc66529be1a0211bc237195218f464a42378c7e190c6dd4215858a09f490940018002013c30791f082e30fe48c1897881733d5c28d8f82806b16d4399400580b209cc0b8400187b602e411b80050cd6000401a82151e9e3cdc6f785f30f4a31fc1204215846e180c3068deb0942393c11f837904723d5a01ac001000a0f6c05c8237006a3ccc7a7843d0be6180c12c93891d4639d47ad85f70fa208547b084578d82195210ac6110c4e18a43168f571ebe3c0c33086c7042a201a12cc3db1e420964314870d1ebd09661ed82591e42180c00282370e361c6410d85e5051245ac4a4866f09be24ea12ccf210c0602e411b871b0e32086c12c85e5051224da12ccf210c5218b47af86471e0500d64a88001800200d4120c4cd1d8508e6020868d046e15dc2b69342800300143358237006a0004020806f092e55bc0a58379132e4eb41214001806a184c00286a50bd202e411b83df07aa00046f3828d0c8a202c8b182391c063bfa11cc2e70fb5000601a80050bd202e411b86c5047209046e894311bf600048e1880d25ae0f843818e331bfd000605c8237244200043e091c11bc1090605c85e90d8a19ac11b828d25ae20348e182412862316a120c0b9046e0f7c1e682d9048238bc2fb8e0906b6418a11cc005017217a436280350c7608dc26892d71016207411c825905ba0b9c4548e1484b3184c00286a51cbd08e605c863b09a24b5c405881d006a184c00286a50cc208dc11c869305ba0b9c4548de0847308dc05c80050d4a4b5c017868d006a203c3ae825908ae0504405881d0c2619841ef83d50d26133c3c882e70471115e53584e914c109661ef83d502760524a1e808b05fa015411cc8a91c8900d61ed8eb6800b0f6c11b82391e663d4c4b68e21006a14c47a780051bd6096414582751e423c0c97984390c95096611b896d1c4200d42988f4f04b23d5c05c92d7101a470c10984ab104e1afc7b04259846e00146f593d9057e25b471080350a623d3c05c86b3104e12ac10987d50eca204c728814b1e9a13cc3998f60800b08dc4b68e21006a14c47a7860901721c641468143000a4b5c7ab86b3104e09642558f03042648bca1e425998aa137c49b40058bda08dc4b68e21006a02e4406880f23861d8c3ae825908ae4f3404582bf036e001402b80df1d2e07ac0b3920b1ce914c611b896d1c42182405c871b0a621af42559463057e18c46f586391e06137c8fd4639828609cc02c943d0eae1d543b1916310264a1c72884d31ead18c611b93da847302e411b871b0e32086c223860d04723cdc7b2896d0c12389431c85e5006a3c1c30886311ed20b9c22a8def008201bc24b956f0fc6091222ac273028601649bd943c8473133411b83df07aa08e470183e184ea3aaa11cc3e1047202e411b871b08aa3dd44b6946327b21a247158df709ea13ec0a18a6088ab02e496b880d2386378c12cc0b9046e523c344802704b10f861ed821b1e76182438595c08473111c05c871b0aee0f842b68567043608e4adb92d70c1218e436795b51f063a8c72442399016458c10d82391eea182431c8f0f1cda133c72d4239901a470c2f680b9046e1aa44d78c97092e378c3048827047212ac01784549bc708dc3e7870f1bc526be4059163135e08dc1ef83d51c071e4445449af846e0f7c1e683d505f226bc35f82d91e161e9417387db1be526be05c82371e320b9c3ed8c6b092e380a344c71b0d11209e38d95268e831b6c6484649806a56b21edc8270c9226bc3248e1d07b6119405c8237108e1d0472a8c910946010470c870f0c2e3a143e792d30fa2) (ReplayFast.packedGroup 6 0x4564102810f23a60bac4c74243832e26fc12182cb10ea16044468011110e007c1dc859f0b6e1fec8aa8eb529fe219a165c243003e452439342438022065c1658243072a234c39990c88487065c4df801104860b2c1dc801f0032232c8a495850bba175c2e784490bc2188493388b110b60ba2165c2430596065c4df801f22925612165c2cb0fab00440cb801f083e1f52165c197137e0b2c2cf88c70ff6456445985511125231e0cb85b7137d22ce1dc801f11c2474a165c197137e0ee42ee85d70b9e111c22485e10c4213742d788b284870b2c0cb8243137d22062cf8eb48fab0ff439984368597007c1dc82cb0032232a1cace4710b50b2e1658011072a004444042cb8faa007c1fe83b90bba175c2e78447089217848c78621118e1bbc1658982919f1064ac848c780220c5437889c28fab006446342e9832e26fc2cf85d70bba17842e7862100220ee4223844909ba16bc2db86f70ff645541748eb50fa90ba61dc902b05d21caa00cc01f07fa0ee42eb8019083a0ad4a5092308033175c00c91dc918f231c46788d38bae178472386f6919f0ee400f88cb118e175c2ee85e10b9e18841dc844708920b2c37b48cb883a469a177d08921820bbc80d48c78022065c4df83b90bba175c2e785e1118e107420f862111a64224860901b05de47fc47f48c78022007c1fe83b90862469c1d783951103263c1938928872b0c541868948848344ec17390fc8023007c1fe85d70b9e006400885e10482220437c91dd072a13c4446c5d70bba22042f085cf0c4200648ee8197137e0ee444690851163150c4bf488d8032175c44091dd0bc21be41dc900b202e406c17386f112e5220600f83b90bae006420e91a704c6007c12083fd29410e5620f8e47231e463442d8245072a220400f86a3057e10941dc8447225644ec87e90e704d21e723c1c0f505a51c060cb8583137d192642087eb2b2d090e2a8888c803f007c120c197116226fa107c733263904e67a4826d050e43d2011d0cb04fa0a0413490ec803f083c00885cf0272090c723841f032e26fc2eb85e10b661c0400c80230022007c8e688e710b6090483b908904d609b484c95451f75090629c8940841f00442e781390486083c12086490f06220400885cf0486431c83a88bf0d82249414090b2917f431c83a86bf058a42e23c1c3ab297909060cb89bf0772111c12088bf0b42106c2c185b70ff645648aa8ea90406511471b810f031a281c475420f832e175c2e781390caa178432487330df21c0a09cc8c707fe233c1d78931032e0ee42eb85cf088e00640088449003e1e0c90d81070ac2524412388cb09ba04e4399820e8f07231c46785d70b9e004499682470f06232e1d780bd0d824da23c1c197137e1ccc3c18958918f233c49887270482232c18388c691a71614ac088cb11ee4e0445f48cf883a0ebc2e785e1291a1b9470485d70bc21be412088d3119e1bc44a849318b9e004449880ab27d60ebc4aa86c1055a27bca46824693df24c41d780ab0bae00648ee82aa92ab24c44f793ea926313c470a89310bae178437c93b49263270c4aa831b1261386609482fa9c2b13c44f7c1970e65256626f895913de167caa6480787be201a413c8270d012786a4b91970ab1215e13f826905023f2a393c24110ad0ee61dc8197137d0ee634689e107721ae435b95850b3e16dc3fd91550e4e1c2485b49f9882a48024fac5ed00760a048d649e189c60ee24dbc10f281516ae09285aa922f554ca4b4703a19242dc38190c692230ebc704490b811e1aac75c48e1821e3aa242dc6f1136d201e00082d489a30fd416381ee889700041ef83cd05a90ee634685dd0bae1a841dc84d1239a065c4df84df0b3e201c426878f0fd6272c0cb89bf0b3e111c22589110836080c0c6925f13f214d44fa4807832e26fc225859f0e4e525c376926d0fea245a268d1cd032e26fc22289ef1216167ca4b8849109a20e43f589cb13c245242688958877311141dc84df100d0ee62ee85d70d4247340cb89bf0d1a238470a84eb0bba175c35091cd0d1a23842cf92010b6e0ee420d87fd10b622fc79389109c2b065c4df84451216106c9004e0987fe10c23eac7d5110d380e1f68f0c911b09044464dfbaae61ff2458c5510a8622c26f7d0e904d243fa470c5850b022382459c5510a7222ca63fc6f12175280ea4e81ec877f0e7436e83ed235650dc42183bf1e6126fe4df8a030bae173c2f086e318fd379e36e90b89bc7465ca4b4dd1a2e253e24d7c40f135d31fe37c86db2345316e2cb94ac940f1bb497749ff88fe3eca4d7c3e7241a48b24d4c73b01a1267e37791951c6d265e86882731f89254636e838d222d24ee1d580bc926f02b40ee43c7878e3a52440c6db1101236e1f69316915708c41b648818dba267a43cc18d0dda14ba438c0d71fed209e8a48682900f090446d47e3a32e33b23eac9210222263a3c8c41f27711a261fe94028c630f441694541883a4892222c791090218c43c18447088a150449f8f370d1215342a38a028f2311143188447213918c623d86308f07111c22290af08f642a23b4c5950b7917d62fa95a68d2b0b0c34a4765858a0982385c2c522c91b3e223844b26651b162d0841323a9196686a90988c93173c2f086e28b5710848ae459d8db63b1a0cbc4ed09ce065c120859d11b61654224844b0c92))) (q (ReplayFast.packedGroup 6 0xb361078d6f12fe10140f98cd1059a316c18e8aa4859b100c6a0840519a207cc1078d6f0a7e362c2068d810b9619d481d8ed9068e0d0c85c82cd20e525fe687897f19622a94668853f1b1603dc6c0858101c6083c6b781f90b4210344e085b72aaa3c04402810f062e1a343e682fb190e095422288d302e635041218b3e9963083c6b78c55863a33424bfc53f1b1645246c085811cde25fc5524a038a7e362c2c0897f8b42083c6b7840d0b6e55543fd810f22aa1cb4346897e8a7f083c2ca8a030e6a14fa4aac42112a9280ea578d41041e35bc2ca89af1b1227be2d487350b7914fe59f85bd0b5214fc6c44959881e47aa107c20f154a25642778d8a92b316d44f7420f940636141078c2d138231546c594af1a82504c29b88371b12455471b86ed09c2506c4ac4c558a8636124f7c73313dd283e2a88d8a940f504c6c24a03967e152c6c249ef817a27bc59f83ab1b0a350436f92a493df15446c589e78b2a5062107c9c1041e26fe1ff85951f4626fc0fc49d38a1206ac29649c3a296007a4dfd4c11242399a064c5a10191263e238925e9307555461643b9856a0bdc8c483b905a525fe68791d31ade0ad417e8421185a169c2c085b70ff6455471b86ed22b245140c6813b095616d44bf94731b1125fe97784c724cd25ce1f58a028fe316b43f8495990be33446c0813b0b2a0c1c2ac8d0f106e47348aa8c2d292e1a3418e8d6f07fe107490d920f29a1201e1f395248bbb00044038ea70bba0a0475d4615804a21e430a49558b5a49cc00884b492a347346874949815607724a0c3eb074e24c682a8f729253029c04d8024924b09cc94340e1858e0382490c0c5008a004247fd15d11ef0f140fd48eb856a381c8d3482380aa208a09ece6d246e4f5a014c055005204f2003cdd9000e2fda1b0c3ed280245c446d42cd808e0b341b094ba82a317f40a848e782924962470c6b109c21cca008c01122bd1b6600886d891a70044ad04679802219e2463c0112ad122ce00892509163004497b489f80223bf2159c0110565224e008907a8d3b004434e488d80224f52443c011141d21e600892dc9037004440d4131802204c215ec011057921d60088dd290cf004462a485f8022385a42dc01128e91f5600894d28e9b0044a2d473f80223b82380c011249d009600880248bab015c0dc81530baa1c02393c73301a11c6e0a5936c8e33395c9e24701805a015c04646cf82aa072c01f874c8c5f465c71b456d8ada15cc77d8e9a817318bc05c87151d5d18be75d8ed101724daa2eec71b0bfa1a022ebc39122b511de2fe815c860318b414d939e82bb1aec34140b98bba02e476880010d9e0f840ae807f0552123418086b90e6613bc530814109a638fa180c3e107be0f5417c8c6b1d560b9c761415d8c5e3b4405c86cf099a0574037830108ee073c2e785d688ef00047558ea71d863a242f780630f8105761ef83d505f20f8400083cd1bc20aa46fb86a905ce31d435f82d502ba314a180ced1099a1b3c38c856d0ae601bc77d87010602073c29684770c96172439383ab0dc91c9e77d922686031334267806f0b9e00047558e0f1d4e38fc18080f28e031aa43558f75090e20b479f462f8c5e120475b462f8d9e18bc75b8eab0de21b3c1f0928c8c5f00043178de11bba37fc6f585ef2b8e389cad9462f80023b2c755862f0bde17b42f48edb105a3b9a317ceb72b8e389c3178ec28d9f38cc3848eca8c9752d439b462187521a1a2eec0b91d75175e0008ea71d863aec7458e0e8aef0a041348f068acf23e447e830311f50c062bb856d0ace15cc17294e8836b185c28d415d800237741628df281733b4405c82990bc102e676880010e360f7c1e683d5017218ac2eb86c1099e06d439a865b0ca60c041d482a30bfa0b54310815d0912000477f8edb1e7e177479d4621800237846ee8df71be6177617386a7058a32e22ebc62b09b21ad465840b99da21c6c1ef83d501721ad43138cc4817300041ef8ed11c763adc2f083cd0e36175c151826701721b0439984e123fa3a749928eaa817300041ef83cd05aa15cc2b685291bee02e42ee848319c11786360865a8bbb000477582c51ee9175e2fe86bb0d061a0426082d28b9f0534a1440f3827e03ca2d5c03f00d6072c05a415d8d0e505c763415982b205741e281f888930fac2c2918103dd111e1eb83c906cd03ce14082c310bd039e00880e701e5111600880ef252d0ee6008860918a9058e00881630145000e6fc800324550e6e1cd8fb304e642021cdc28d04ea3eaa0cbc17b28c100460cb89bf002211142a189e68023004426f81972b0a26fa008c197137e00442cf85b70ff645549ca86ed0d9e065c32589be872b1f34174c3eb2985004600889d3032e150c4df424387ce090a165d15922aa451443c947084870e6c21541918b6216aa00fc3eb26bd0066141873e80231c0400f8197137e0ee43ea80110b3e16dc3fd915922aa064400c88cb04863aa4842946512e5090e75a88fe83231c040cb89bf0faa167c2db87fb22aa0044121801f0772064475a941111fd06463808197137e167c2db87fb22aa00441658eb503210b2e3808197137e381400f4191a2b2111c224889f0836454c0c885af1305004616582430022007c0cb89bf0afa161473788f6859700443ea89210836065c4df85a1003e0ee42db92010ff6) (q (ReplayFast.packedGroup 6 0x461441b915528ca254a1cfc43107f6087410f85e3043622d401180bd29c6265435a82f9073e0c0c4b7439f844a086c1cf86dd21ad265610d821d0046099c2ec85d10ca9235e33a867113f522d622b83310ba2178c10d83e507f60ffc05e88b5118224ac2c886e5198a46144cb8c2c916b19c42f192bd29c622d42ec85d1001e086c00e89ab0ca630b40578102916b178c95e94e3043a087c328927d0d6a0be445a88ed0a9a235a45ac8b5134a15344ca48b5801e086c00e88b51bfe040c6168e3301a6377245ac00f004206046588e3b116a0e840b2904c9963086c658859f03be227415887c3114531562508652985b0b1c1628ffe88af0cc422b8c55017a0ffc1fd8c2d19c235ba658c165196135be2e8821d0bc6086c37286af1246350616290e899c3087410d8dd3198a0b147e3827321a530b62e8800f0042178c10d809d249a1b946168dd3058a41e2616c21b21d230b48284cb1858a40ca62ac457086d30b61628d6e88af0cc410f822108ae0f8c22b843104360874a7b81e30ba2003c01085e31d4a0b144919151013a49346e986e5127335bc81f445787f60ffc217957512723384aba85d90ba2087410d8457004524e621783fb043a178c10d89390046538c10d821d18b61aba49cc42f2aea248c42e86710cea251c27d8938932f033c420875103dd1b9e13a8fc28d5f38ac4cb44f5824a0bda198c08f231613d41984695a1ba09d4868433187f60cc413385d90ba2087410f821b242a195434a894f0dce41cc357830305f225ba373c94f0436087490a800f043e008413482c30606420c7f8896f0d5e21d234ac5d10bc61b9436e821d0436421c134907486630ffc1fd85d10bc6086c19886e7118224ac49186e50dba1a52373c3ff07f6174400780210bc630b4217924d0dce1b9462a4c2d8bbe0874007821f0bc6086c00e92bd017a393ca7184770206051c8499073210642e417b9015068a0b944b746e787fe0fec0078021085e49343738869129e18e42ef85d1043632c434184fb2aed1a5634a90748dcf17442f186e504361baa198c3ff07f610942e8821d001e00842f1821b0dce253c49188c5054a0aa404e924d0dca0cc444c46e787fe0fec2e8821d001e00842f1821b185a0a94154842f249a1b9462a86e70c71315610d86eb11991b9e2ef85d10436395465843318bbe174410e821b0dce059481a903b00b21a0c35786a3066240f2616c3ff07f60f9442e88c112561644616878710861b743924c2d8b22177c2e8821b03de3904658893909f61a0a27ac08f23160ffc1fd800f0042007409d810309ea31540c08e511c9230b4460892b1a822252724c4f507fe003c00e813b0206177c2e8821d04360a941548e491cab1af43414e518042003c0c0821d04360c6444c8d6f01023e6c1348f9c98ab087410f821b013a39441938319061a25ac4a582f90d6e485204ec21d0436027227ac4f518a9394661688c1285624aa727c5df1c9d31561ff83fb18aa3386007801d0276040c6168ce09c9f02f423b8e4e89eb0ffc007801d0276040c1fd84f51c924af4727c5e304363fdc84990731962538c4a78345217139261ff83fb001e008410d83af249a3fdc81d8cb11add13d62ef85d1001e005c34195770d7a13d405a83af257939160078017003a078c08180a2970f087c11083fd25362e1c1f149ab8dba26aa71dc6dd134938ce36e88689c5709fc1348fcc9c4338844504e25925605b44604e2182da2222048c3fd001e087c10d801d01224a6a70ec16511c9385e8369247210209b48384e15870e37e2707c5df0ba2452420286812535381e18e832912d5381626592b29bff02acaba4df98cc6541a6fbc5a328e2198c4244df3881e504c8b8824282d3059c0b488cc9bd706349734de187e253ea397c2e70e5d37767f783451fe5316e36e8c5a9ba71b744a74d6f929e22640b288c49a8305947f64ce1925617442f186e50dba3fe2662c6dd125532c616382c320e526664cc86e113e1316e36d899c98ab0c6410e821f06460c341938957129625ac20e9446985b248c06988c094ff0cd4a8c4a0f8de22a8a503c70d0e0a4442501d5a314ee19bc53f4983a382232a461c0c3156d0bf680688ba82630bf4a3b81308c2b0a9c01189228a9f230c101453f8b1e035441744238b121d221dcd0990e1242421ccc42124e50b361f58849109a1dfc3c7953503dd083e1cc8d0f041e35bc166830b190d0b361dc8aa508462cfc055853f1b160b342c1820f1ade0ee4552814f021e049c4c144238a7e283a1ccc20f1ade47346168423190e153c6a083e7073253e43e48839140d153e29f8d8b059a524459f85451b09108e1dc8aa5025214fc6c58423015e02ac6bc854f167d108e166814e87730b341078d6f13820c4418e83231a1e334464382b5025e10148bf82d305b23504119866b081e0ee4616842310f2009412a82fb0d1a1b34a4b818d109e1f341218b3f0132133403e4423985a14fc6c5820f1ade103c5018ed91b020e9c2118173167d0ee615a82d3046604bc09b842105fa0ee4621861492ff1a349004951824e4b621a3c421024a0822166c2cd185a25441078d6f06220c1455280f519a10b361078d6f059a0d1c1888aa4868f083c6b780f519a20c14166c53f041e0b342cb8d81068e2a9407a8cd10b9619d439c90bc868f083c6b78a0318a9) (ReplayFast.packedGroup 6 0x26462cf94c492d710745c34969a0160b9c80b496186520c544ba49398036030a498c3f114f5244eac183230632255a472c13b11c922861d3839d1141240637889ac91af1bc446848c58d1e1b32103c2071325228e49e88d707f6255a1cfc3fd04ce0874465841d25362e1c98d839e8f0b0eacaae456787f20e3c215420782d2081c4d285431339081e21d8c5b073a0fac207878482d3081c2b3818302d11bde1d383931145060e2e8800f0042178c10d818325e905a610381690875159e21d8207081e0e141f5842b0f0a1f2436b877f107237640b0816912724ffc27089f10a1e2582103c6f7040e10ec4808567070a0fac2e885e30dc6244c2c8842b0f921dfc41c81ed02c224e44b0850f063a27c427c88c492271bdc10383852aae159e20394cb0acd24061c28c5b07d624043c28407081a532c489490187d61e14a7e8407081a532c48042079262081c2e885e30dca17642e8821d04360cf432a865c840f24c437b843b081e25a44b59169256e21043a88bf7019e2644a7e8995074a081c7128dff10d1265610f821b05a60f14a65815d12de31b44804991873a26724b5c93118b525a62c883eb043610ac3c28171105e1f2416386631ba525961ce8393132124c6498955d078a100428188e4926355741e28401084a24c24aec21f04423b0476183e2929b198c3c5492b9256248c49ec40111ad2146194885082d3316c0b492b69273088410d92ce9263087410f80af28da040a472c15d2af1235e110821b06d2191c1b346f78bc6176437b843b07d6088410d840f11ae007c3e387c922aa1dfc41c94450f0a37645fb91850dae05844d0836f09c210044fb80dd12c9235e207821b072626d437794451bee21244a9877f20ee0b0c5fb48c5a7fe21da45ac7c722b2455435048ad8d3623aa44cc269050243ca21dc8d1072610ea44ac58307da0e746e891aa8877102421d4889858e0b147f747c3866a45d23dcc2c31d791e16971842a8e5f0fac49846a19d5252dca4b467b9132254c43188fa8c2b222445d886311a1161e4b48305130d159e2068409120913d61b0891288ef555c4d8443baaae23921d0c21d043e108427a42bb87ce0fa44a7424b8b3e1cb2120c89d05762322103d50b1c46253a0b4c1691c4222b20b4c1691c3a26720aec21d043e511a081c1031c0e218418f8882820721b44ee832112ad02be057894b12ea0c7c4c640af815e255c189896a815f0c1418489dc813b178c08185d90df202bc04e841d083e101c10e8017004205741d483ab035e159c2d38241124e2254378818f20ca0b9417382068483087410d86f1048222740c7906104d24192120c21d0606092c44c818f20c9057610d8103078a556c04e40af813a040c1e282210436254c057892f07524be2057c41d060625c204ec103083a0274057895312e20c0c49740af8ba2178c37281030bb21be404e8c5b083a107c10d80af129625bc49382250de2439a057c5d10bc61b9405788f9124624ac0f085a707ee0572057c21d04961bc487e409d8206107412089711322254c23b8c5b0bb2174410e85e304361b942c3842d257a55d404e833d0ca602bc21d409da57a161c10d8731137615dc35d88370c2a45641d083c1114602744354615a1ae0b14888458787ee087410d90ff1a820b9c6f1871e8483316c081841d0bb217442f186f90dca09044b7838d0de2445c2169140848317442f185870dca316c08185e30bb21be410e86f12282090421686b52579161e62d8103083a177c2ec85d10bc61a8437c86e50bbe17443418587129626343388c7e8b0f087437882408aef160c5f8447798b6040c20e841f080e23ec480890511fa0cd415883f7060e216404e888f071615dc37884768aef0fdc3d88837069e39cc0b2890d237222ea23bd1550f6e1ddc1c0855d0e5d10ee08184070876254c183886a887711dc183843b129d11de0f0886910c2214437887b8887710ec44c409d8156027222bc2c50e4510be17582e720410f863c2858686631b74378899082bb0ac43e141038ba2178c08183cd02ba1b9419883e1086e1ccc3518c5b017211e42ef821d04363bbc78982c3058a38bc7bd957708ee12ac2618f6d1e8618644fa43e182060f3421b833102ba174408185df0e621a0c1f084e111ad0f862e885e30dca316c7bd433182ba17442f181030dca177c6e98f8b06621cc4341896b1ef619bc270895c866305744a789690b06167c8d5883722aa4fc44a9415da2a20f8408183310206178c2ec86f90ba2195410e821b02ba3c641348ef682bb177c2e8821d043e086c35a815d05f210bc7758ed51de60b9c3788970885f08741348f151e161bc4162895287c310bc1f08102885f0ea495e43e1873e0cc61e6955d07560cc21cfc21d04360f842bb8ee2866324f42a588948207115c21783ff07f60e7c1988c5b0ba2178c372800f04360074616814d020510be1cf8331043e08841f1821b058a3a921cfc39f043e005c0108221085e0eac1fd889912a60f8c0f288fb035e19ea217c39f08ae174410e800f043e005c2f18221085e0f8c0518e450dca051c17b894d1ba63c441728e5c885f17442f183ff085e1b946e988b50c2a248c1d78938916b003c01081d10301185610e821b1bdd0e7e22b85d90ba210c41cf861518aa0fec4a783ff116a231230ac21d0436185245ad27d12d2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xfb42c6872310861f342158385073a55744344221843e086c3c18639087504de335821f04360b7c09b8783087605a411089870c7225e4067884105a61d4420082070482225429c88fd29962602110c21f04361e0c16841378cd60b7c33f81370302101416841378442087c047897b026e0af41f1840511910b7e16f82e3131a258443242e386220c4c44142df8436087c3c187430876100410382df062622b44e042df8436087c3c1843b115a25c2168c40b08760fac0ef866b043a086c4bc8171106e21041c28751127a3764103834106861ddc16f82e321a61ac486742bd90ca057606a8638826f02e4207813710ca0fb42c683230e46249c42186510f9a55c495e413786220c2c42e83ed0b1a194439192bd10860e1479840b38cd6008c15d85df0ba202cc06781370c720bd446a868101ea05720c0c66b011e462c10e8eab1da20b9c358895c82bb003c00b886d12ea0c340ae413785a2033c4ba866b0bbe174431c82f511aa273434080f50b1a21b41b4830d106e24cc09b8385075a26b49938992826f24cc35e92bc81670aec10f821b05a60aec20288d50802264ca7e89ce80470aec01180b303020af410e800f043e086c17e88eb25360b5c1e28405019e0bdc92988d517ee1df409b84a509b613648a9890685fb21b410e821f043619ac17e867f139a163419e82d329b20da441b915922aa1a847c6890686d3088410d87230e3a0fcc36b926313250cf62c683e5080a1c8ca6788d485fb19ac2ef85d1043a087c10d868113ba0c9c49982f505a60f1420282f911aa1a3433188290d5a18ec15480b113610bd606781010c7223520c0c2dd0576177c2e8821d043e086c465896b07fa150422580b905a611e417a82fd03021a0217ec96b0896087446580910d62144a17ac3fd084e1d0a059c0230576087410f821b01660af41fe854102920b4a15ec21b043e1e0c1d088d5120e087410d866310921e2c35040b380460aec10f821b016607ac15e88a705ea1e1c42189790cd6453494e899285eb164410f821b17ee3a64067917d13250af616e821d001e087c10d88cb12d60ff42a0844b01720b4c9298479030312ac26184d9073e087410d81810b7e3b5417a8efe83033b7c17a8f3281670aec10e821f043602cc20e88cb12d60ff42a0844b05a6177c2e8821d0d3604dc340810105f902ce01182bb0bbe1744007821f002e086c453886d11aa101494d82d302021a04059815d9266057427480b482bb087410d86bd055102ce2ec821d001e005c13380810166057413488571ea23f3a0aec21d04363f1c7df86bb0dcd008e15d85df0ba2087410f821b004605741c28429030210ec202929b05a619ac080868106d220dc8ac9155074e1a8442c888e830305741c2893d1141057615e815d078a101c94d866b02e1057615e81eb02ba109410e821f04360be434d8591030219ac4bc88410ea22fdc06782d30802081c74c88511171060610f81eb084a05a4007802104360b5c8a680cf0302081c5fb8787108645a436b87390dd50af62ef85d90ba2087410f85e30442086c21d81e3080a4a6c16981010d020cf417c82bd084f1ac4768433d8876101494d821f04360b4c080866b08420cf41f68566867b223c486890511b61634430415d843e086c3c1843b0dee0fac10d840f084d008e15d821d0436008c0ae83a1067a103c43583851bfe23e4495894d278e1a82435c3eb0436109e21586630f910cf610d821f0f060e8410e88c1117637fc1d68385119a0f9c45a415d8046086c213815d08760fac19e83851bf221ac19489c0867b17642e8821d04362394194833d10b923962ec85d1043a086c19e8946915b0fac70a415d843a086c0ae867f1159057610d821f29b20b4c1e2815c884f0fb421348b3875a5572213c21f0436101416981012536177c2e88681043e086c20282d302024a6c2138567070a55744b24567843a22d2213c66b084e103c2b3842b0aae218654287c88acf087410f840f08561f1c3e4915510721cb434682f9084224342c693f8884f19ac1c2842710c2159c424883906d121862cf885909da246242cc21f1f19159e10e821f0e5a1a3417c8421072624121b4c22104361c7c9fc86d70b1a0da44cc4023843e0c94191856711060fb40118f8d10b1159e10f821b0f06159c1f5843a8acf086c10f87830742008c45d840f0cc61f242b389048f0710143c14023864a087410d88b3116a0f141c2838f04e209f494d802313821aec86942bb813a255c15d892312260c2c430894b013a255c49183a107da23ec10e83a5116b22d4a7c48b3843a087c17c82f70d1a26da15dc9bb138e0aec4a9467b9c723aa215dc2bb013a0ecc459809d12ae55e44a585d9043a178c33d86f90de242241728127203522ce04e89570bb2003c10f80170bc6007433d86f90de2108476590c9116605a439b42bb813a255c1d689530576253ca6187c722aa239404e895729861f1c8aa9159066a10244dd89a5132e252a4d2c21d07422692472c09d12ae2184abc810311ca1084a2988fa938f17642f186f92742254a4ddc09d12ae0e4c4a947438bbe174410f821b05a61d0c94d49b580663b5c90949b18c7a271a4b4d08512d126ae1d689ad10c6229a4d2c6a111f520be2c7882e934309a414090f4933b2e1c04e49978de20bb24cad4670f8d1d4e2d087530191) (ReplayFast.packedGroup 6 0x30416189b50956117c00491dc810f021c7dd80550282037c85d83591ff603cc76986a9090a430426690ac81bf0a0435585f5058a214a043c04301be021c7fd40df850217bc09f80c101e60b0c4da86ab09564ad485d4087808600cc844828106b242ec35585f5058a1e5c3d6832f02761184ad4860b2485000e820860f000600c40158ffb1f7612742304003805242d40018fbb010e0a4c03691c104c642b431980612182037c23c92e11c021f7c7fd882112da398c85d40dfa3d21394ad2408780063eec3078029216a4224736879f0ec6127441691e908c242ec2558ffb027e030407040038c1e013c01490b5208205041468087038606e484c905d0006422473687a30eba2044a1e400385224e6c03b825d04c642b416e8611090a000a043c28d027a422404390ad23820a441b44087a72e11e414693d70eaa485c02a92e080534104196901b010e42b40149089006610a483b4029a6a23eec0a0802b00aa14f4214804920ee3fec13f82c3018200a408b82dd11520a6484c81c71d1a1e549eb4029818200ac3b5876d0ec6479c3ac80df044e05940144087865a406c820939109363fec018839f211208ac72591e91f76021c83b422b873e42249c88ffb018204fc24d8601095612ec85d80e10ec21d9c40e87991cc6430411f8267052a08ac83b439fa7223fec060813f09361804312803320ee12648f490bb09560b1c07094850ec2099c40e823f1cc64302196d041065a01c4034807500e641747dd90ad211200ac13986fe865b0cb483b8429073e42b2214c491272d0e7e1969077073e3eec26b908904e641040e2802b00b2120c94a439f893e4e5a196d041006642249c884cf09363fec85680871f760a6c021871a810f0b0c01b827f0286071402d84831dba021c33490c50eae42ec8f386bd1d1a3d1484c4269822a42ea114c7112189041e0e5904080670e7c7dd8033215a041c8539351216a17bc13484cd105a430485d82e70d520b142b4901b1cda1e7c3d0881523ce1eb495d85f504520cb42c68037077d041e08385692035041e01d8033215a09a4172805f08523fec08384cd2182187c943879f0f42479c41085f504c242ec15f83210982136c04b90b489b717f435e865f0d09041e01d839f1f7610a47fd803d00be00cc8568269099a0534860861f250e1e7c8f385f504c242ec15f84c1020e02fc49a442980be00cc856826908524f721cfc39f214e00b401990ad09b614c2217c7c1084d0e7e02c8033215a09a41cf90b50c3210bc9438e6d2182136480d442f805a1e7c8b191e7085e32ac2fa84791ff60d6485d45698066159e26790ac8a63133c80d44db85ca00cc856826909b617d485d85670a6242d22b3c05904d2186424587db22c610ba298c0330ad242b226dc05908531e4c8b19287084d0e7e01990ad099e406c13493911ff60e7c213c4cd21810e7e30f9370806700cc1cf84831f750e7e019839f08f6429a1cfc03308f24c14214425189a64302019c4290c4a019c134822309b63eec01984a1073e429c416939121760b5c7fd8889045629d43c99163250e094486083150d6e33921cfc42909b63eec250803308ca09a41cf842721320a8c0e780ba89b700b426d8ffb02863e0226dc02d085209a49c890a70bf6481c3c987d10bea484c73d90bb057e12ac7b14429a16a136c21493471955136e24090b4885342d47fd842908f211f499590a688531894033826908523eec903842f805a17bc3aa87931016022c90983210c8910a62f7862504d2481c3c987d11016191435186ab217620b4853803b04c215bc11682bf0dbe4a1486240338c4a09a40a6814b1ff6406c16180331cfe52148b2879f0956429c8f38e4b0fee42d2213c427269e4102213c6cf0fba394c920439fa15a09a41cf82a3082f14bc1bc8c92873f4174134865886fb133c17d43698e2a4262104c20b0412158447b435d86ba4d9a1abc489103d0d260f3874d23a10d0e382939483e707cc36443419c1a38f219ec0390c19064e1c5819285fb016449242f58b62274a176c2970a610b8e0e6921c85bf17eca02422f869208ba168c20f178d0af61c695028577104417642418806234a110c3ef1eb9081e0198eec83030a0c40141378bfa373a000c00106ad02ce1d68a0a81230ad478f40238576008c04880b2820310bc81682e521f502461fe929b043e086c169809101ea040409b85df0ba21a04335821d030225bc4bd897107e61634391883722b24554103908b263a23f41be92e6840f1cc4a328986830308740c0841f2a36081c3588968826f177c2e883fd2536087c10d82d30122040434080f5043a04dc0c0841f2aba546c2168207a1160b9480e413792e217642f18785113a1be443186f1026e23f2048c09107fa4a6c335821f04360b4c06786390f0a17642f188d10c2a1be43788137883e3b2c4ce4091843e086c1fe82d3019e4a6c33585d1043a178c31c88c9119a0fcc048874301f223742c68723106e456436e86e5026e23b46f888bb082e168410282e5210d04de39890c681232154048831511e502ce15d821f043602cc94d82d7229a10140678207044204dc46a4221840e033c21d81378b22545c5fb40b380460aec0598137078a101c16f821f04360b4c067866b0cfe0884120897b07da163439188430f9a10ac1c2839d2aba25ba120c31110e6)) (q (ReplayFast.packedGroup 6 0x640da90888053000c85384890032422413980292132000c85380192112016c820806d20ee0a7c02780590e3217cc02b406d80b217ec136871880b700a484c801921124e2409e4057a63642ea027c019211209cc8608029213200648448059005a41dc9c4904125be1d548b182fc805300648448003214e00bc02787d30051013e0018489214d00a600c908900b209dc02b8029215a13340274057805242b400c908909b20bf48604029805a41dc10d8019211209dc02c8003214e00bc3fc87ed20ba0b7402b87e50ebe00a4046808b208206dc09d804b02aa016c40d954a80b7050480d405780320382027d08921820bbc9be402d810e006600190a700320a6c7dd8489009e410400190a700320a5483b85fb05363eec14c909904ce087401690ad00b6081c7fd806d0eae479c02b406d8006429c0178823037e03ca02bc003214e006414a90770bf60a6c7dd802d215a016c1038ffb005e0a6484c8267042a098485d82bf09823d8a016c003214e006414d8fbb005e0a6484c829520ee099c02b875723ce0854130937f21760afc01690c480af000c853801905363eec017826700ab208c298404f8006429c00c829b1f7600bc14c9099052a41dc13381c300da1e643ae93d72036159c014c47f1c99006603d907700aa015c0278fbb0006429c01490410072050413f901b099e42b423f805b0bca00642bc90bb2132431435e8f4480f701540278fbb0282406c03984d680db0a0c400405580ae013c7dd8003214e00a4820803900da406c02a807b0fb21d7c244808880f701b402b804f1f7600a4820862d0006429c03d90bb02a208ac23c909903ba06041448a1520ee20d40a7407b809e3eec014904100063ce4853406d80ae013c7dd8003214e00a4820803900e6133c856847f00b602243ab91c30bee431403690bb0bca135c83b406d8bfe1a4202bc04f1f7600a482081c3037242648fc905c809f00a4820862d26b641dc0278ffb00ae406c250815121760b2400190a7095e00e440987670f3249d411790c480af013c7fd8003214e4d6c83b85fb0c5a00a48208773218212840a890bb095e20cc40c87d724ea0cf4862404f80da12846884029805218b400190a7009e3eec017805708f21254856837900b647e403b909909ae0a240e3907706ae023486287570bfe479c11f865480af013c7dd8003214e00a428c807b215a11fc3168151217608741bc91f900ee426426b82290512071c83b901b0cd2037a027c0290a3212848cf92c706f100a6014938920ee013c7dd84a105d9013e00190a7007647e482e8057009e1f643af8489038209fc046423f8006429c35e90bb04fe1d92027c04f0d824322027c003009e429a115c003214e1af4027cf451cee4312014c04f203600a49ac8fbb045342641448229238242b2114c62d02a242ec00190a708fe00bc41187570eaa479c90b8765255e41dc9e590c0809f00a49ac8fbb213218b400190a700e61dcc26b90c1051241dc2678151215a42ec23f805b0c3a1d9490c846c805300a424a90ac805b20ac8644029a6b23eec02d84792132000c85384690fba1f948e1875f1cee1ebc86293b120ed000e0168fbb009e42d400192a92111000e0148003009e42d40168fbb093e08a496383790a5e4174019907727124264138932e8453013c85a802d1f7606d6150813c805300b47dd9351092600a485a402d809e42d4016907709364e5a016c003009e42d4300804d005a4e2c856402d84fe120c02d8465005a06d482e8379038211aa0dac0332112000c02790b523f242640da90c50936459a0dac5f9005a1ebc1a28283277504f6019907681e74174490901a81bf24847fd404f80061c543879099281e4312014c00322ce431438880292132013c0019167218a17ac02680df01e600cc84482971f7600b49029459095642ec2fa86ab058a1e5c8f38817101a19dc2e1864481e7037c0438297091a3eea06fc0df1f761234027800322ce1d0486240df80060bb4043c0332111013e0018267009e42640439077050e09bc7dd82ed2111021e3078452809f0a14014d39720ed000e01490b50006021c83b80df0872013a070d2452111037e1b490b4809f1c3c86240038006406c2b38fbb005242d424280df2112016414690410056021c83b80032036013c86080f321761aac070897c81e7183c25d86b325a9013e30c8059009e0b9c3e084550bd23fec85d84c3059e239a070c80f0eba4b7a06fc029216a021c83b804f0e1e1c54862909905220d72043c003203600a485a9041006e021c07090bb01be20348f38cab022a3fea06fcfbb216a0a0426790ad01be1aa412840e19f7642d414080370d5617d48f3880d0ace037e24281b4810f42d414085ef010e1e5c8f38817101a20b485d86ab058a037c07990ac81bf42ec02184d90926430495d84ab08b9021e1408cab0fee17d47fd82bf2176130c93b4003810e000c24e8fba8007021c23c800320ee00a485a80551da603841348ffa810f000c83b8033211200a485a8281208200dc04382dd05d6430406f90bb0d5617d48f3880d027a03847dd413d805242d491a909901e642b497d822881e7185c240851a81c300a485a800320ee0a0482080370bea1e643ae848d1045037e00190770066422401490b5208200dc04382eb218218cc16e82810bde181c1ac8ffb027e) (q (ReplayFast.packedGroup 6 0x5a213bc43d088209da196c43d0882243c13b88bc85fb20e470142ef8b2a10148a3821303f10bb61f6858d0565060637d8180856710f4220866f0f8a3c32153c3932aad0a862b1925e852b1cc49d14293874e555a145d1590f1e1f1c42694f90e1a51c2144c43d088611042c486db0a2d0a1e1f681e1088611043d387c7106e53e438991e2850b16442c688de850719bc4bc42778cde12ca138c3ed081a4bf208ac115215109be8878fe104ee43d2136d15922aa19ea134c22b237e24c2130ce99277e29fa12ec40501ea462212cc3ed1e6a478a128cce7197a53f45cd424d84d6492a120c043093e4c0a11fc6bd234908be2c1940728c9056620783ed0b0610ac386871327fa4e52008c5b3094a165c057815907aa0f3425a801103f105660f181590af508ae2c095968453230c6a8421f880a07ea10ec5830b6d086e0a6803d00d2494c01285ce842b0b9402f824c801f003c1a44213801e2482103c00f125107de00789548397003c4df41c7801e1112073c00f01cd004600780108387003c36c41bf801e09020dac00f118d060e00788b082d3003c44f4151801e0aca0a5c00f112504e6007869c8263003c4464103801e221a06fc00f10f102be007881a813b003c42d4063801e1f5202dc00f0e990096007885e8047003c012402183ea07dc1e280178ac212d2007c09d001e008c18b8319060621b44ba83f70742241c4808e37109220e40e1400f81be04e400b8063001e027410f821b0f060e84057818300460084182854d12ed00862da873700460fdc2c185d90bc6086c37c89ad28ca1bc442490eb1072115a007c063002e027410e8023057e040c007886d060e42544ba400f813a008c15f800f043e00840a5957902a210842cf81310d1a1cb4424883900b615da031c017027202740b489d700c6052c43e4063843e086c3c183a100c505a600b8139013a087c10d81690f060e8428180ae8307087410d865129e905a609c809d09da383c08140638b0e275a00bc139013a177c2e880171c1e1a0c39a821b217a41e41628022802f037c09c809d0bb2178c0b480630df2000c00b8907111e13d44824017802e0e1420d86f108ee26aa0b4c5d90bc61be400185d10dca086c19888bf004504e609c809d813a0afc0114139827206d40c18169114e235494789ce836b06d40b488d501be0fe40df80cf17ee1e1c42181c3a802273a0dfc21b037e0eb44518dff11124a0443641bf8ba2178c10d89930dca1b7483a8ff90586008a0dac5d90bc61be400188d70307086c39b907900460b0c162863883031bcc0014151881e21b420d8419120e0e844ba414b863a008a06fc5d90bc6037a09ec403155d03de07b85970b66049c47f413988762352083cf0d020e20da09ac66f02e1041e8aa949881e74ef487790d904da3f42070c9a120f1007609c8f4921a609ec86f40178ba2003c00b85e3003a1b8c33c818281bf24bc37c80c18de2000a045d159019102263778002810f33b44ac883680f706349c9406d844a41d2031c4031165016e36d887680af3ef4139908a80ab0fb42eb403384aa04d2017d1c1260100b61558041054d00a638280028033017406087468007006485a8003214e121c00190a700663eec017802d003242d4014880b101e485c3ae88232036134c26790c1215a184c6f4404f819e053a014c02d003242d400190a725ae430400c8003006600a426684a2806700a400c90b50066185c24b90ac8067006485a80330d461aa435590c121764324332870f218a18144708680806700b400190a7003242d42f686450006429c00c90b50bda20348e1880b242e00b40148497215a1c3c74192db218a410482e81cb0d9e05543cd9076805b006485a828d05020a2c7dd9077213210e486280190e1e42d2014c033215a015c00190a7003242d42f6804f00523eec02d90c5005a470c03190bb07b63fec0368645101e1d74017805480db006485a8267051e0a1c84c943120ed018e02d90c5003242d400190a700523eec017802d2386084c25590c90d7e0f6202dc0291f76000c853802d238639da02bc019216a184c213404f803242d401990ad099a1aa48604033803242d400190a700523eec1468846805b20343ab8003214e00a47dd802f003242d414692d71046430480d84d9108e42b2014c019216a00a4844802d052e0da2016c02d009e006485a8033082e4d741b4404f803242d4027828120ed013e13380330052422400c90b500060104145909908724d74176837904b214bc6d84033806600a484482972132006438a90b4806700a48e09088805b006485a8003214e00f401f80411ff6410483b85110f7100a600c90b504ea00a4856802d257e406a016c019216a000c85385ed005242b47138250805300b4014901a805b000c8538019216a17b402f842e805301bc01990770082006485a8003214e17b426c90c10f824b5c031880d20ba470c0a58e83020e02d200cc019211204f402b8627218200a47dd804f26c242b4020802d09421c6c32d901b0d7a4abc41290ba80af00a47dd804f26c242b401680192112000c8538057271210e402d904080af015c84c405b8f52431202bc0291f76013c9b090ad0c0600b400c90890caa432435a90c104e24c92016c04f00523eec00190a708f211ec856862b005a41dc301956f09e2195a027c0291f76) (ReplayFast.packedGroup 6 0x6dc1d091cd033216846278c091e0a2de20ccc583087a16dc2b387fd298e1dfc41c85432356258c66684130d8a06540cc800729a915be2c1845523361ff42db85a12b1111562c18b791f2211522b4c7332391159e5f6954d173d157e2718d988a9f153c66b84970b424734619454f8b063bc461985a10b6e1fec8aa93f11ad5125e2c185b7237a156213bccb529de33fa045c44104ee125c996808a84ef150c623811104ee0322045c5830a9e46ac1178837011630a22a7cc1f1d9e34f21e9c77f07a514f63788ccc83df107c70440118b6651242cb801125b207bc47f4531851e535a13bcde50f1620e413b443987421bec00184390a3603248ac878f0ff6213411594531af9146e3788f288a2f1bc46be450d8a8636f2281d5671b49136e8ab877f0ffa08aa268c17b03ad12e6337867119d112c60bc80fb2b2907de0fb839f873e2cea250c3290646329a205c231229907de25081f709620e8427683ed0652313c2eb8d8883ef4734205411f8b2a07da00cc11f0031001e08f8006881712c427684a10742102c19483a72aae3722205c40b0812342a250c4b109c212e42508b4709622d5c26883d915ae473457791f30a1e2c3a268c4a116ae0e845b284d1261e2b5a268c4a116ca0e842588b470972072c57784d106422c3a268cb6516ae16348c884d122aa514c59d44d1906e0c9c8d58afd07522cb225cc4a109620e8458f831509da2d92250c4d109b612c427084a109da12c225bc66f096d128625c84a1251e36f2250c3a1261e128225cc4b109da12e227ac321173d12e625884e117da0e845ef866f09722de427a8bdf07422e7c2e5810910e113d69c08bad083a0ad41bb88371e1a0fcc5db8ab507520c9c5c644b9862a12e226dc4d1179e4a3c6cf44d189a212c426d84e710c6154c6ba44db8962139c2a98c3a89af4ebc902926e89a3473425884ed0962072c68b83a10396130e18a8da68983164474c415982b208aa25dc4a722ed12e68e68bac89670e7c6c344b1aada50745b144a1a51e372224fc3a91de9126e00d8732893346ac66044978a862f9224ac3f30b890516175814489230e447be44778b3e160c236c1590b6d11ae3e38343a2aa0d0a230c11f07ee106c2c185b724021fec3fe9155107238dc5f887230d8e186c2f8866d0b8d1126224845f827e555222dc31d14d9115e06194ef1ac111568d58bb6888b466c3fe44438aa22d72220c5431a5910f6604954d189d10ee8d58cfe88731bc4614442f885e32d418c8c70885f0c1c1868c60885330241838c1482bf33341838d0a802f50bc8b7949102f6158c0748151002e0f3c0af8168884f50048cb946486ff1e2c3c683c30f760dfa211d345241107be075815082b312e40ac411380ba044c3bf8839023e0fe42c88dd903de3c340a9803126e50dee20d81e122b245541bd8776882f0fb49f8914b298505ae973816b1d510f6e2c8877d106e13444bc43d98e62144a1eac2b5077b0ddca1f43a195420e7e37d80c086d337ec4e543398b1e106c4178e1f2b19067e20282310d320ad421a917f02f60eb41b68367079e0cdc19c8605201a219c43a416b823e1b7402e929d230a4adc420815302d61d440cf8bf7260e1dd219ec1c72a8d0a261f59316850f182c22d42778e0a45a208fc33d04ee047c1b488b6823f09dc14389d9023e169c2d1891b14121ba48da828910fd047e13b89bd04ee0a1c4ec811f07261bc44e19470850f09dc5008277050e152c45b435d87d6066c2d2854e850f1b6c08f8277256e53f40b089a70756030c43f8547126e27aa08fc277067a0a1c48d88ef1402152c29b88b71412532c08f835d084221fc4ec828986222622143c33d04ee169c1cf88b706ba27641448286873f0cf413b83698a9628021aec33d04ee110c2208a010a6e2824723891b03c2169c211884928a626f2159c41f0b620acc3c840fd81d603f4011435988ea497a19ec33d0a72150c4fe433d8a860cf2086c38704b1031606281d5021a00f4011434982f61d6ca4881c70352024c0ea433d86920cf208fc11f299a05e40b981188693167c2c18277088611041a489d10e6e0564766855e8693110c2208e47122a07843a4884928a626ca19ec5510a8622ba008c12d00210cb62029426823f069ca6594cd00420f3c1e2811f03f24c840e342ed88ea4bba159c21309690a262c48a00850b14240d58177219908261048119823e04640114103883e040a13bc28504ee139c144854713d10a2629b828584ee27f4273853b13c909de13b82ed09ce27242a389d084ef09dc2ca930b039616a43b4828506ba139c14489090b1a0cf42a98358851316a413b87690b2a0d7498581cb050a3e940678443088207842d3858d0cde1efa142c73102c2247c1b481e10512281213bc4ef087a139c1ae84ab06920e7c3988285074209dc1ae84ab050a10f42738349073e1cc41d08443088219bc159855309620ef444587e71c8e1e9c2d3832c8743221447a843d088214321cfd0a923fa117485b8043091a3ef21a4c35d09ce236413b834886d3169c276891e86bb1384273835d13bd0cf61f982b285db0cf417684e106bb151c4f94359912252bc481433d89ce0bb419e4357817215ea19ec4e113bd07de202914701d207e407d81f685db0cf42a384e705da0d2627689ec867b0bb42768a0486631bec001432f82e6)))) (q (q (ReplayFast.packedGroup 6 0x289228dd51f2682128a27ac53104dd03ee07480fa89ab02bc28484d524bd03ee07d806289871594066446b8a0e1b5221dc4d50a6510e607d823305ad0efe2b5925e859703a410f421187ce084210fc1a908d5057e2d785b52b2e3c04aaa87fb0d1a043c721857124cd00de074815e805700ac01b821f077e160ca1782ca877f4524176857f0b022d544318d7a85db061c2d78e43077d087e96180378872161c202802b0b42452401b843b0afa15fc2c0821f03f23554074817307ce0e74a94802328f61f1c0d4868d22b245547548e37021e1bb4176443b805600dc2c382cb877e16bc2d08e430596158c2848475087512ce2d7925f0ae2564a1dfc7fb2b2d00de8a48583006e087675492e7021e063420d8a6708e2497c4bf856a830f10142b18509043e07e407d818682df01bca9940378f16456441c87fb0456365ca098d44805700dc0159558806f00dc015816f08520ecc2da87371e7a150c595416f8b6a00e619f8737274900de01584290b6a1cdc1d98687043900ae1df8587036e45240f585b50a3212cc261817b0eb6524439b904301d2008c02981a920be054c0ce87750ee205bc015803700723ef483c90a9013647a2261c543183912ee2a18c308967452425995290f961fac2a1822b188112ce2c18c310c92504a250c1a92869126623a852e88d7068c011445f952e116e1178a9e88af068c0b981d688ab081c251443b804603a410f44398b0e45bc3ad94910ac603a401181a906b110d616982d70bfa4f7a217c38b0f8510a6142942f0296105e05781ad00c61c0425d43bf8b0e0cbea6583cf299a069c0968169065e528a10ec21d05ef150c6b4421d843a0b362a18d46843b1b74aa14197880a065a0fbc6f124ae51920e1c41d1c11067e15a83552321057e07d802281174eac174401783ee0e8400b808b0386057c93e83af0df6000c29e8319033d057e1d081f7002e022c0e182cd083a057c1d78e09043a1bec00185d703310b36217843504ef0ebc93e41c38df6000c29e831d0de235aa045c01703ee0e8404583fd0df6070c20e94a1052a000c0cc8327033d070e00b81f701161bec1d082770e624fac0e142778df6000c28d831503331bc46c4408b802e13b4045801703ee0e848e681990652313c13b8bed0b220b34a298d8884ef1654a578405229207e46b185c302c20efa0ccd1cd033230cc13b8bcf05ee2124a298d6a85ef20e48cd91850802352213bc2b50b0e00942df801504aa458406f82f68333128464583271b4d022e1d0808b0985040e19a838d28a9022e276801783ee0e8400b8103011610740cc8cf5063232941d78e0908ae2faa0ccc3a103ee005c081808b0332115420e83ff231a169434394a10df61a2c00190750a7a0c641628c831d92327a0ccc017074207dc081808b083a057c1d78e090331057e0af8c610642329a0afc327063233da045c08b19ea0c1c699408b811609dc0af8417085109de5cf83071759057e217841f22a2057c13b8bac82bf10bc20f9151060e3304117815e811710bc1ff918f0116126221ac4351a6a0c8465a4435862a0c1c67b421d89ea2fb2081c01703ee0e84081821d17d610d469991cd0acd10d61fe830d194a463c62683c101861e2c8c98d60843b040c00b81f7043a4734a4683fd0add0876081801703ee0e8410e9587082e2eb4088958b1bc9105e2d0858323022fdc09f959e843b171c37d81c38006146c186819f8de2320a081c4b303ee005c258810307fa067c20e948d285a528421e8732833f452421c4017802e067c1d0850303862fac0618d611b0e0e1c19a94551b8d070e2c1859f0386460422f8bf7082e2f0a0e1c59f0af1067e00b83a1033e08740e18435063a302467a85a1082e333221ac2dd0d4636944ea8cd71866167c23041c3802e10ec0e18c4d1b0e0d9e2d3841683870e8421d821d033e005c0fb80910646116c2cf8583038616dc3fe88390b4a50e20e1c405056a05ec33e83ad046210d48bf81c306cd116e20783ed17f6326411587fb100a1f342159283190510ee10e819f012236942a78d98843b0e8422d85f1002e07dc1d0821d06220c8c6998c1518e2160c2d085b70ffa201441c87cd287255f436b83850abe10ea10ec0170742369468b8c33019245643fd8da51866168410e419f83d6005c0fb83a1098617b42f4850307da0ca41918dcd189e329c2c1840d033e358c168838704b211ac215455f82f622aa00bc3a10bd6005c2f78ef10abe0c745cf8cf509b6138c674455f99ae2f3c287855e8be332d41888cd68bdf140c1888bad1a66136c2718d26802f47341d08017062211062208d32802f0e8422d81f7002e335a2f6c31d0642369a2f5c3a1239a130a2f4ccd7065233da261c4c31a2e0ca469a44c38622130a2f2c585132253222f1c5a11395177e2c088ce8bb3010c0ee45d79e0a14f400145d18df6146c00145c787fa463a2e1c5890b1a36f22dfd4af254a169636e86db1ab5161e20295488af3105c614449989320fdc2bc8675060e34b47648d0a8af336f42138d7c8aef465ca0940179b4a005c6b5822f1a91159e5f591f3189912662a18cee88ab160c351841d05ba47342cf85b70ff61ff43bf883908aa0fec1d584991e1238c460483d706ed12665bc8b9f11d2118222ac58308aa3c2424c443d856a1ae435f923105aa1724122419983ee) (ReplayFast.packedGroup 6 0x422c72384d918b211c407f90b729e609e413d84b3088a426a26cc5412292136221bc3f90b8903fe23885af094a2b0c07f820d0a5103fe238801d071e391c065856b021e03fc20d843689b329ac26c8a5887a750cc1e9454194d629642ef8a6289b32994516802b1101129601a801d27d60e3a21bc5a501fd0e3e065853084af472c97240ff94aa233c52240cb803a032ca1680fe843b0a3413990f48263095c15a829104aa47bc34c80371886027207fc0ff09be03fc27184370cb6087400e80cb1ed603fc8a4944d211642dc13a8130843b03fc27180ff09be10dc252949b021e087432d839b071d1296065938c843b032c26c41318b06565c3fe8839043a1d4c0984437803a032c9f584a481ff007406580bd094a4fac07f90c307fa10dc20f840723da422c1738541021e4764acb85a50ff6519c6074541a03a04fc0a08ffd1f7a1e940e783be894b007406583fd086e107c2c184a488df1754297443d9956184c173891c86df18141b74439883e10e2219c62508dd03fe00e80cb0d1a03fc9d1415b88960ff47aa843281ff101c2c192008197032c27180348197007406585f101fe16d40ad815f87fa5284a4682b5083a057c2d787330d36232c8e091df0a51056e1fe94a10be2523415a841d02be474c2a08a0d0c664ecc004843d131e141207fc01d019616d48c891cd0bae10742f9844b056a03fc1fe815a81ff17cc8d980ff056a10740f3905910e9056e1f18f5502b517ce33f87328baf16d42eb84e90e6517c604780a90bdb19ac71a45d7819600748c8841d07fa16d42eb869b119617b41d18939076917b614886bf0d31056e2d7811702be1b440ad86f908e614aa176c6db1839032e17680ca8003000416944a58aa2150caac8753163904c65c093ff18dd03b62fe95108197007409880ed0bda0ff42da873312721afc36085ef01961294039839a8bdf107c72383b5086112fe2e691a081db04c400e85af01da02ec72391ed006a1afc36086b909c612fc26e93230ad6129c2f784a5242a0104122821f0b9a1724acd45ef875645bca70933e897f1e94ab782d681db02e4098801d0b6a1e4463480ed12721b042f984a58b3e160c2f740ed8b5e16d432d8505094a03fc07684bf097a02340118475033a17c42f9d1ed073517c664b831518d517be2db87fd10725294633875317e917b69f28e47017517ae343865c826300741fe813108620f4401a85eb04621afc8a645eb806a04c4343921e8bd31b7495b45d58a0e1be216cc2d903161a022cdc141201d13d680c81411f7104c601a8131003a0ebc27184e92882154426d8484846b08d415444398b5e12d40d580ae85db13a401a4131803a00d421683a9075e160c35f843902620bb4aac41318b5e12d40d5813089b3513400e426f84de13d47e8827b21dd12665b08b3129fa2b6a245c2b507fa50ec8d944798b924c7a234c57502bd0ede26c898287470ad474f80b700824e9a1c7c583043a106c2d2437183ce47921a1d3e105ad0b7e11892b922fd089e8e582650a5d02060409246843b2fcc4678bfe80e3496c038849883170b6430482d2822f057c2d7926d022e02e41f1415f8ae61b4c1f1412f804600dc06641178da614a4296847523b504568d48724820b0cd40b28f66804f11a485b401d803a009c064c4e914cd007600e91cd004e160cacb87fb22b2087425d401d804e007405fc54315550076013801d09be299a030c5431b450076abf85d70b06009c2da92c3003a0322015c3f903162122013c15f18b2137c1db8343074655fc15a82dd02be100419f802b0a32175c23c8471215e0dc43ee87df23ce1db40138061017e08c44b6838f025e1d6c103821f2ad502fe15f907905a60b7c08a4027867e0afc013823b05e641e47de827f044d018620082d505b23d0411d8105203a02fc03081168893137c62c4445839e3ef21d1c3a3076f057c2e143a382be150c544831315810e3e1db909b07460e3c52f415f88920d0c200815f088a166a224c48b02be161422483eb0baa0c44a618c0e8917122c778848b02be175427183eb062216142f4899114f517a6a618d068bab057c2c2958e891747340af83eb081e122c40287cd08560ca418883931a1d1706315852e8917166c0af44858a862d520afc02b02be137ca20415f891613a401584850a86057a242c48b09d2121226ac5431755121601591cd0909122e0159440890b0ca41888bb082bf160c0af8b7688fb1614224446988fa42ba1a1d57f0d0e431c2b785832b2e0d0c3fd4467830a1704821445598721514574437188d2491423380612116187480e93d1218500760d3801c833b06741b8847d13fd0dc6855848b1f61067684e909f090a3eba096c3c5267902360f3938e80cb010c02681d4803b263c28385750ae6158c238852f08f207fc8bd91990df215ac31484d5025a029c0328027036e16bc28c84552752013400e85e90baa11a43f087e506e21d7c0ce808d02a63e7a2ead04f21b617547ed45e9a0d2419c9148fa68baf16d428245c18b8228ec5128165152d170e2748c588b7f0b6416b804b0e0116962d08a8a88ab14ac282850908a9105e1888329164504c620b8130819312ec2d085b70ff6456406485798a8634522b7c6dd0db6351a2b3c6db1689157e2a18a9e8a9f236c1c38a1a871f0e3c50e45338ac64d92298c5430aa2)) (q (ReplayFast.packedGroup 6 0x72c5798359164604446f286f1167d0d660e58af327ea078c20e82b506ee464441b91ab16620dbc1af859d06a903065148adb22ae1e1c4218358800313bc00080c1072a072c509831515c10e562778001072a0c545088283106e45543bc8a1c847342f411c90c2872b28649878aca8183000427785a701820c541ca883722aa4fc458a43958cde163438e86db16390306337858d1432526442488390e3a1b6c51240018b1a13bc1e980c123220e140008395023e4fd40b083b715c61b74a278ae4876f464415a841d07fa4d541aa85dd15b90e568e68ac6800319bc31c80cf0001030627783d3056a1074337858d06ee20dca84871d01824fd436d836f9656107470482b507fa4d541aa85dd15f5045e27380b907c60d540ab811686b34ffc5b040db8b4e19bc1fc82830c72495441b884101b6226c8ac875125ce3aa42598dd881830ad420e866f011e0ff4806837723e620dca848acd238e2b3c8bd80c085b70d0c1eb836e800f054c003419585b606541ca840b1692287c1db8ae7082e2c248e68358882f047c18a8b16876f2d0c337858d076e20dc2b3871c876f45541db8e3688170e5416d8195088a0ca418f8a1d144e285c18985e31432047c509439585b606541ca8b491686510c33785cb08150e5616d8195072a2d64a218b0d0b9619c4205c73521790e561f68f0d063e20dc1899155072a102c0c8849888170c7c2059443160e178c56f440b95e2178c59e43959642510c58142db832a2d6c5a58b67041e0b6c514831d16260e54579811f082d0e561b38b4a85b7083c1f694431626171416d8af3060a4fb45914195832a0e545ac8b5b1686102c222c3291445102e9f6831316350e561ca840b098a19bc2c6840f0652130c18f8a11143a210c50b8313064a18e40b887cd1432285406791af0a9d102e5a58a2915b62cfc2078311063a035429f8b23162618e45808387056a19ac2058b30872b11140ca8395095912662b48e2909322cf22b4cb6327da2c7a256cad915a24fb41898aca872b0e545998b3d062612669f68b14872b0a0c41b9155072a2d249f68779162d0e561418395108511162778b66832b1114256819509322cfc50e930f159d126624c85e3098b287c9878ad089332d2c5148adb01aa0ce20cac4ad032a1262256caf315ce2b1c337840f0a1e18e40b88adf06260c94067926515c246bc56e4195832a2cfc5678b330cde0a0c287863918da2c1c19280cf162a46bc57a41958276169c256866f0bc62294568828307f218e441b925501b645649738ea9032a0062256c5a70b1a07845a58adb07da143c19c82db0e422c4c06785690cd612b47088b01003e25cc3e384c516c1126624c8acf164a53f459c44998932178c5a28b2729fa2b422f1c58d07da0b6c261444596862cdc1b38aea82ef101407a844503ea39bc0bb85610232082a01ac035151d175e1189408889b129400b420b841611340a745d5824a51741a344a58df60222248c99529851216206849087c30fa41f58b9a82d7461441b915902d50a462428271894a4734138855105220f8457982710aa2007456f84558642284a1f0c4e908a90a4613884eb08a9062e2da952a800346441fe82b50002062c8d98343076a1a041488665119509c62a8858107c2175c00e82708ad34fe45a543e18aa218442f187fb094a1ff441c841d06ee0ad42d085b50b8a15a424b85d484e3106c2d085b71bb609c41f0461189e2154400e85a1092e106c2c08ddb0de22c1a307c3a92629183633a8c0c8c1728ac06e8a428c13101415a80f5031517c615a878284bb0e9c9af411b823604840114131856a181c2f8841d1c1247241ff825d02621ac4465460781ea0002302c68d1c3117e62c091e08bef107415a94b88beb2be48a88b288be70fdc2134257a63a107c2d884b50356174c96283ff041204640e385ef2b2a46dc050804b0ac61b0412b82a88be30ffc07a8783273256522e1c4192aa1129625284858aa21212298c543157512962e1853101ae160425245318bae14c22e1c5c30bae00742a88b028b87175c2f8801d0b02167c46785b70ff61ff48aa877f28ca170a2f8c4e9096d17b606b957a86bb15441ae45d789d612da22ac54d08a901f603e805a8bab0a0c56445c58ab22c4a2e1c2d11c82334203dd15522b216bc8a992e71c6e15c403d44b78aa21534a43435d8a862c72097c701025d07de20a81f6867b104c1ae421b8b1a12da006c00d0679057e10d9276806b057c09d8034820b0fc408244d1875613420cbc3ad032d08fe2fe823e830314640c045a5803a005a2a0c13b0be100068c882b5083a47441fe800089b316bc70244c38cde4fe2138c7fd100a20e43e6827088db167c23644b382a60062252c4970ab219d42ad93e687c32d0c24b8b08850b0ac41f042098b620a1410480ef01c60464031820a841316c414284450412018c08c80fe87c30fd40ef833507c11116201817f03e90ede3788b3286b30c1c58b415f82be346c1908cac82bf0c541838cda81ff45741e884c311fd00d61948ead063a32e200ec01d01fe00d4a1640cb883a0ad41ac925f076e283201ac03509c6007401a80ff019616d41e9869b02be474a065c0cb006a13a44f143d3811e17b48e8438fa396095c92f427b90720f4a13cc62b0a5103fe07f80cb0b8503fe2c184a5003a0e3c01a91ed0196) (q (ReplayFast.packedGroup 6 0xa4221bc05d0056111c21b436f813e0dba109c21303b5111e9bb84e326ee4cb413d88cf0a86312a21bc02b2ab10dfe1bd8836827b0dfc0ac813d2ac90dfe09e837f0a190d661ac8498827b10dc223805d027a15e426a84f10b021d4c18294248af3111c1bf813d00ba0c4427885308aa3150c2a68daa888f0dfc02e8437027a111c2a284d50a862f342878cd48a8b150c6cb44d589e21692223c58305221d4c22344b99c1a1692223c349017d10de23b802b09750dfe271813c86bb150c603427b8b0a15fc5bb410d8ce20fdc08641c9aabe4e0a0bbc0f905ad04f602e81c902ee04f423b80610b4206942728543086e365a0e4c02b00ba05dc09e84bb062616745be413d839204f4706855116ca0c4c5a341c98b6a072439e95652ada4cb42e590bd09720c1467b41c98692068209ece0d027a0a420bbc017003a00d202ec05d0b8902ce8c683cf075602f41fd85d5039101761ae805d005605dc05983ab07f60dfc70684d504f6111a1bfc3ab07f646342e883cf06fe135471884478a862124a298d0886ff0eac1fd817b2b2a111c07180ef043d02ce059802b06ba05dc1bf854319650dfe2d085431512125c692932d17560b36a6491f70efa1c14998405d8b0611b42bc400780ba001c0f641a189ca0a420bbc543182502ce00e85d0805711dc01580b302ee37c408e8d03195a519442488390ab213946894177805611dc0598177034233ea0bbc1770343391c2e841778566167c5418cad298e05dc5d340b386ba00ae0598df1005502ce059814b005700ac23b82cc81670acc059802b034215441bf40b38056068427180b2834311dc01582cd07fe06842a7437f94362cc45828f05159902ce2a88b291436136c566402b88ee00ac0598df10dd2559a059c02b0166052e723854e81670acc2a7875b034e532c0a583cf078a02ca159c5390b4906962a18bcc82ef113420194cb065e0f3c059c0b3125900ae23b802b056637c42a88ad1027a2d0c1048b4702ee2c242ac883722aa0692159c37f0a9d068614881698b2e4c2c15981fa805700ac23b8169034106967148b32834315442cf8df116860fe492a84f1169505a6272802b805603fe148956c8057138cab6801d0b0a03fc0b4802b110215145894169919e33ca07fc5e50891003609385b31bea25441e281a1034a071c00680ff02d10f6e8aa83da8bab02ac00d45c58a8633f22cec58508d915a618e8cf28acf00f4934454f8a72005a1bfc29105c3137c25b420183c2063c1bf820105ca0b84a3f453f869e05840ee44c587fe1a2a261c7330711070681881c11f3110862108c0a895b514488c449985be008a22ac0f11eb10cf622a833d1a6e0c2c65444559a3236a41878c8c827304a409c82fa86b31d6c1ac809300b50d66072875b043e47b41ac805a888f074c05589da888b13ac32d42bd857a1caa211d20908461e2c38287b3020910861128bfc882f02b40ed43518df648ec0014341856a0d441a0411d823a049c078809f029d049615a8124876f02ac1db4351880a161c07a81f506a205cc08d440b83ea05460b9815087af03d420281f502e6161c39f8151829e0b7c0918022823b37d44a883d1034206940a8805b02390ede4a88127034206941cac05b029d0dde29b8da0824b0d1c2108125034206942ea805b06a10dbe049802286b3048ca3e43518156053a0bac17502fa008a19ec325062631ca16fc2b7023908661c9833c842f085c10c877684af0e34a9e423993161562110c3f90b464952086c68f122d036e3f19452818f1cc4a26408b846245fc16f8647088d000604584ed0001022e000808b018e3bc4000810d0116031c5ac858d0bee289c0618b2f056a10741de8af0818f04340458b591642036c6f88a2701862cbc20f858d083246ac41b883d108245543da87510b6651148ab8b6315b212d459e80fb018d036e5ac858d16422bc406d8a2701862cbc0c0c7890781036e2788000811704345ac8b1101b6060459780c3144e2cf41108af10322022a110c3f7083a0656a4585588303043406d91cd15e22c441f7841d087e2cf206dc10d03022bc406d8b2f018637c451340db83022bc4588810d16b2000459086dd1ce620dc42091550ea20c1c7208a2715b2095c06d418196222d64a9c8b3c82ef08240bb410d96922d6400084f1144e030c597858d0dba043459e4141aa6254a208bc94328e1036e9e08b62811706045b140138de2022a000c01300021cca063c33507e60ff40fa816116be1b84a278351070a088c3188e0881831a1c85c401380022d645b3866f29b600045ac8b670cde0654009851316421a3c11c4013800203440ca944d15e22d645b38ad923e6036a000c1950002004c5ad8b0d01820c8451140c196b60fdc1848b1b083a030441b831b044217d2060c41d27da2baca2f8b3680270654000801316261714287883715b645540e58af328a62cfa009c0010b9619bc27780c10b2a3e941ff81cb2436483c00980c7202a045c0a08309064228620a0ca17062a2c0a08bc11708aa156441b841d06ed045e3378a1709ce173c06ec1411f69030633781091fee030406b80d51591030650880dd142d0006277800116b6288c06083151635030606091cd15d503065118b5b27022c6c8f983d315aa4fd48c8841d056a07fc1fe8b3727a6045c5ab400189de0004514858d0182) (ReplayFast.packedGroup 6 0xe14006854301e60fbc18d8263051e0784a5286dd08260cd441b94ab107903ce18d8c7a802302fc00c91b9003a172c34380110a86357c9a986dd22220e341074011817e054c05681db031a00641ff9249003a16d4399815927d61314a40801101e60a3a0a9c0bf088e150c0a983af063606820a9c01d001a02fc00c91b9088e150c0cc83ff249215340a941998a9a353a0acc30900b9054e2c181530b4212540868d1c82a730dc2ef8c10803302fc0ac81990a86054c00e8687034a074c1d7801883a724dc0b085e8834b074c2a686dd256e0c6c0b094950cba252432d415387de51045f494a50dba02b418d883d17161ed41d78153178100662d080191b0a328c93f8d31083a54ea00cc5a106d2006418484e51a4900662c285a102760b7400c85b683431534648419982b202fc00685430a9a30e405683ef0332105c0ea8385075e05846138263066a5194112834a833306340088c2682b3003400e85430a9a2ed460e8d4f0b420da426f8d5482a70e3419a853e82972ed4317940081b34554a328c268193328c36e822521c102fe06483590192003425d80d9019202fc2a240fd8b4255343a9846081b3168424b40c982b2007400680bf019222542a18d548193306c1178c24817f138c23b85b50e7600742b792a4808f26bc00b40198ff6456497387fd0efe16141fa81a1169e03640a9915903c2106c10b8018804306240f392ea80230e3419a81f6801b00340a58021239a0034008845b005500460108011239a167c023830706223352023ccb3092e3492010c00d017e00742da91cd005614d400b8e47034e1a1c39b832f02f2008402386ea8023004405f400d801a02fe2a180c901fa391c8e6802b017e167c1348199298e33520ccc31d0652339c2718568817f473407e8e470a8602fc5448a79060a2aaa07ec0bf0a9d03262a180bf14762e748e68307175502fe07e91cd019237c4374802b017e33bc69683051b3d02fe0ef80bf0332332c1828d08833338a48a5821081fb473401580c9178203f43748be481fb38a442787cd042203f2064d1cd00560664a8583f10efa1dfc8aa87c909ca032429a802b034a532c20381a7299a10ac1c2859f28e21bb417a81db013e04620d2c2111a160c1466641999be247343748535179e2eb41828b9e817f473468a8d69017e503207ecdf1179903266f8801d0a6a03248e68df50dd2101c6cc8cd71a2e0a146b540c9805646d46a440bf99aa170c6b4407f8252053a03bc73327d50186a298bbc803b0cfc03f8477073e00742788060803b153c03b80ff075a02fc06485a1003a03f418e84970a61032603b93550192018207ec75b02f6100c99d859703fa03ac07e80ef843e03ba030c0bf00c210dcab385390df6000c18f819880c302fc07f801d03d60d2403083e909220b44194855e81df02640ec4061817e168421b954d00c1007600e80bf8b0611b407f948d06b1007600e8583239a03fc2a1948d08da30c200ec01d0b0603fca46846d034900761fa85830a1e150c21b801d08da13946cb401d8b42007405f828b1bd6007407f8c5900ee0eb405881da800f001c973401d84e204ec07f85b500ee0b34077801d0162126c09e42cd859a5104274813b00ee0b3413885b50e6604f417042cd859a09c2170c5a12a9a0c745e94271a39a0d7441894c90efa1e1c8aa884304e1006697380191d5100761ac847d003901de170807701fe523407f95670b06299c17b875b014e081c23885af01be129c26e868d13f103be2a180ee873f03fc8e6948d09750b861708323063a150c62f42e1a84a0c5c36541ed8bda2dd4602407785c203fc03b83ab070a109c0f6839f017d109e2c185a11baa55f2170c0ff00ee0eac8e684bb06ba0c74a79428f8a8632020f6c543191101de2da842705c203fc0ee817d03b63ef484d81ed051e01da21bd48d01fd0b8607f81dd02f60b82213cab50e6d0b862c1859f2b2e1fec8aa854305c2109ca638b8a84c7150c5fc424ba382092c1314427a8ca315a03bc077216d0e7e18c832306b3150c66a42e1a8ca2972138d465184e4de460040ff85c203fa137c22b073d092e31b852e843b08744ad407780ee47d2115c519094907b6137935701e506861fa858503d90516237852a827b0fec30740b3830607d203fc5390037006c09e83fb016601fc1d584b90b06167c37d843100060f3cac58e311fd502ce0a2801b027a01fc00b86fb000614f4059958b0a1e13ec28b4145827a006c2da9313088501fe221801b827a068402e802b0892006c2d0826d0bf100762a18b9c803712ac13883ab003a24ec03f875b0036027c04980ab06b101fe255827101c601fc28783f91802109c603407f96d62ddc2f98b6e803b007403f84370a1e136c521407f803a12ac13883ab02f65244067822b0ff61ff43ff915510721dbcace84190496051403f81dc889304f40d084ab04e20eac2da825a886f28ac1838b6a8343068427881a100ba10dc27185830ea614c20d0c1a109ca13ac2a844478a86074e2a68db481df153466f40e38eb605eca4880e301de071c10f809303a5068621b805d0342160c3a988cf15790a460038202834304f421b81a10056017414884470b0a15fcac0938117d1111e3a98448852300742da916f265a1594a48931124ce4a2493087330dc649c20d0c437034201742c187530892))))) (q (q (q (ReplayFast.packedGroup 6 0x346e644c5801a30f2261c00d16f512ee0068c2a8973003461044b7801a30d2256c00d18a1129e0068a52894b00345a4449b801a366a24cc00d1b25125e0068da8892b00346614491801a3562245c00d153111f60068b2e88ef00346a54471801a2cf2237c00d16cd11b60068ad888d700345a84461801a29f222fc00d199d116e0068c0a88af00346754449801a3362223c00d19f1110e0068cf08877003457f4437801a3292213c00d18f9105e0068c72880f00346314403801a2ff21fac00d19090fc60068c8c87d300345d043db801a2f421dfc00d17b50ede0068bb8873f00345f34389801a28f21bbc00d19410da60068b8e86bb003464d4359801a32a21a9c00d14d10d460068c94869700345134349801a34a219bc00d175d0cbe0068d3685ef003468c42f5801a3712176c00d17dd0b860068dca85bf00346c542cd801a36ea165c00d1b590ace0068ab6852300346a8428f801a3482145c00d19c50a160068d651abe151c2738d5280cb019422e4069897e4692014c02900d109ee39a93f50e6509c615a9537231109b62ca916f03f909a63518734832f065c5bf80d71711065e06980d518b903be09d802504560eb40cb817b002e0cdca48858701d203bc01b4263801a052c6d2800d06ed0176158805c829b02ac0a6952282970034134814b04c635845f5839d230a20dc42187b70f9a0d4c1828c4d1a660d1c6c381250fe5098e134814b04f62edc28784e11aad052e0a58269001a098c138853717cd098e006840f17720f6ca22414b829609a4131826d04e3103ca8a426da7da0c1429b8baa84c7052c13493ed010e0c1467e414b84d226bc1f4814b03be06dc20786ef0b4651140438849109a1dfc41c84ff0f1e45a4131822e82970fa45b686ef029509a6136826904e209ee207950d001a13bc5f54271873a0f9c20786ef288a212442588390e9e1b7438f86ab0e2d09a6006840f036e13bc134426d89de09b4006840f04e254345f54271881e511442488392a2a00345f791ab09f62f82136c00d081e06dc134cd611346330c5dc86ef0b4651140438849109a1dfc3c78263023a3082131c3f90b22103c1488de4848b0034a808cc2845f1b74176420f9f7242cc748908683f3032c72c910b0e1a44ca065c6d70e0a3964389910c80d301a4859409d801a385c64a40698e12000a029c00d0d0e12b2012c1fd096208ac00b8405004a0ad420e94a108d2122c074821f019500960fe84b1229208ac00b809d0b52165401285bd00a606a4a1a87310d0e139c22e865b08ea506c8f6928b077e01a40ce820f073631e204ec00d03fa12c48a4822b002e02740fc826308ba1a1ca28822523da12fc12282690456005c05b822f02e6068c0ea4269a61a06a402985af08ea051434b820e84c707f42748224845f1014380803705a5089600684c283f302740fe822b002e0ebc9f584a10d3e115c01b933f0e661aec32e409d83fa12c41158017080a1a1c0fc8173013a089401b8701236e14cc0e6943b267d0896115941b002d0276115801703f205cc48883af27d60f3c399846b094200dc8db933f0ac6158404e84730a51084e2bb8e3683f3161c20281f903ea0b2c299412f82f205cc097420f812e42ca0fec1e109da07f204bd087214a025c85f41fd83c2165411589ef002d07de0068d4b1b3630d46b6858d29cd0786006868728a21cdc86341d9801a1c9a0e9c00d06a1045e2078116834b262c39040c3801a030a0d0c00d157d06660068da0831700346ae416b871a3e120a8c00d13510496006923a81ff00341c440118172132a006c0ff00220acc0064061880a00dc8c4405da30a4fbc41b402b862a0c841938c52803720e43bf83f912f207c433580cf267d0046275800d0b6a13c400d952b0a9a003400d81250022161401581510026299a015c58500b9006e2a6801102d600ac00d84e50b0a018437891fe80c334142ef8d70803714e400d8060805737c4015416b89e2111a015c54d002200ac29c801b0b3a27140368d4280571534008858500ba153427885b50e760034015833f1e96426c1db83b080c3018460c415188da359a030c22f184501762368c2e802313c4006806107fa0174030801105a216d439980bd045e0eac5dd401180c200341fe801100bb1cfc07a81f509620542008c16b00ba062c5d280112949062e117805d82d601842da805d0e664fac05e83ab061e2e0a0b5c00d0316018603083d70019018623b816b16e216842728bcb13961fec8aa806082d711dc0068125174e2f4c2ef84e5179505a62c4945682b312dca35415387fe05a207ec05d1a01006e19f801a81b3039416f40bf8b5e10ea015c125005501b6a75816a803b281c85d400d801a150c00e8cbf045e332a008d1971101003600e80bf0a86054c008800d01b21a1c0368583235608bc41b826d1a1101b61f783ff083a5284345843f19021b7403640d98b06266c07e400d803a150c0068c1d0b0646ac06c88368023150c008801d08bd054e2a18011001a00740a981590b42531c2c188e301f9056600e800d0022150c0a98a972b023e448d5415394a209ec60e8b772a2e5322079c5af02890326831933503b9004600885010a8600740cc854d045e35ca00cc21303b9004605f801d003246e434385cb00220ebc26280f30a86357c9a980c881e7007405f8011075e) (ReplayFast.packedGroup 6 0x20dc8aa94531549027604e8325063611220a9c15308920c4c2b441638e661a920a9c309063e0bda097c30f0612101a094c4ef02524734147412982520efc0978313093104a66f8849902520c7c14541298a6a1264208801508d60e4439785308063077c337803082430fa409084ef145d04860948ba302420ca45cb412182422e7c29b8b9c82432e740a98b9902422dac7238549159104865ce8163172e16240908ac902522e5437894e700062e4c25f93c302a60eac8d2865c82c704a45d18163065228ba0b1c4ef07d1054e27383e882532e741f484fd0a8e2e62090c8631729046e0b0816882170da4040840281cf37c42b240df928a45e2054d29d0147030c07e408f8cde19c460240498c1a3112022c1e70152039c06f808f0cd6079c0f280091cd2054c0518045009238d426784e1265204a46eb8ef908d5039e05481e703ca046c090810b014601140739329000204a67328dd703723a1a054c1c702520ebc05483dd083a072c17c923100e647043d5862d02c6028c7348049127e3b941a841cb838e04a41d780a90d36196c11b8eb8838f04a41d783ab01520f2c0f181e5083a068c32d890b050a071c9e8889717222ffca9d8c86838f0f2c09483af0152068c32d890b07ba107417c8f17038e000c3788d78838f04a41d780a90796068c32d81e703d201cc8e080230146012449f41a38e624fda094c41d079610c2054c3cb083a10c409483af0756023c33581e703d2081c1ee83cb03c6054c011807300ea068c0e382d524d202a4a728a56838f0ebc1d581e703d2081c28d41a3a9ee547c4378ded04ea377a0a9c08f0cd6002405184df1c6904760d08589091615e404094e7094d02060e5811d1c8e054c0008081025e06462a581a0825f04bc08e841f0b6212d40d585d30f220ffc0c882090232071c8e4813903ea07ec02585630d8217bc1c782a8829b0c541838446810304743c88081027210e2092c543085e03f2040c14d027607bc040841f023a16c425a879102a60b8c9a49594810304740978e4703960204092865102b1049608e83ff024a17ba040c14d07fe04740a9813b0f22483c2b18e470002107c2d884b50396068c017854b01020dda0d1c3ff023a054c09d8791029a483c2b185b1055247341c7412f825e4c720a6c11d083e16c425a81ab0ba6072c1ff80fb03ea4c742df86bf0e6505261868406827300fc01e9594825f072c39941258396030a08ecdf1089903c609d844c81c303842d28393018615e2070c5a50186153a04fc1b70b4102761f88407063e0d6203fc53528f20a4203ec33706260bb2003c849109a37943bf88390f1e4ffc003403187f20a0c28a8639106e00c48ac8217040612cc1024015813a01f41eb8263013e0054275807f1dea3de409b862d09e2194a03fc4f1013a027c03e807e813f027405680ab00a313c439e805080fb03642d7807d06de1d6c0a6407d802a076c06c8015043e027c078809d09ca13c403e873d0b4a014a04ec015017a13c4399401589e2003e00a800f013a02ac1d782630b0e03d4202840a813b003c08e8015013a0d0439980ff029612dc1ed8503133e11da04ec22506790236197866f0691005608e800f1c1a0eb41d5873d002a023404e844504390276046800f075a0eac706811d002a1cf406c80ad06de073c32d956301c2142c11e8139067902361d583ad001e03648e0807f06de073c7b5939f2ac604a4319856a80ff383408e8015088a1cf409286fb226a0a347f4405b89d608da00ac43706d2100c1fa821907e1003e27280d9001e06a40e7821f0346016c275814f09e20f7c094801523d208cc8f6865b033a0e6c1a84015839e068c0d481cd002901f6200845504764f8c57b40518cb608dc85b400f867616bc27284eb03aa003c23a84c7099e0f7c097859901720232007c33b03aa003c27584f10b5e1394295852f0a124814028807f05ae052403e407f88f201fc41d819d013901fe11f82a880a316bc29585090a5e014402d807f04c901462d7852b0ac639bc2ba85730ae20754091867305fe10041d6918705e2097a00ac05b00460b5c4af8050801f0cec2d7844b002a003c1679203029d112e19d83df03aa55ac92f804b0312158c73743df88ea133c1ca400f86760364007802300960752007c00f089616bc272850907be05cc2cc925f098e15ea1efc33b03a909ce7ef827321e50cee05680ab01b20dbc04988090a1216bc29694a30676497c23986f8829b1cfc272859901b20dbc284809f043e497c263808d079a0f7c0a6844a859b0a3c166830f06a1177e2c88589073d1776aab83768a9b121c3e787ef0a99003600692c88bab0034a87433d801a0cf2210c00d0841000600680008453003411445d1801a283a11bc00d046d1716006936e81a3003406845b7801a51422dac00d2a7d16ce00692a68b4b00343a545a1801a45b22cfc00d0ef5167600689b88b0b00345784583801a259a2c0c00d162115fe006887a8af300345514577801a2a322b4c00d196d15960068c168abf00345904555801a26122a8c00d1589153e0068aac8a9b00342aa4545801a371a2a1c00d1a1914fe0068bc48a7b003469f4539801a35fa29ac00d1aed14ce0068d6c8a6300346d94529801a36fa28bc00d189114360068b5e8a0300346c144ff801a34ba26ec00d1b6d136e0068bea89ab)) (q (ReplayFast.packedGroup 6 0x174007846f0326014c26a405d850a017407184ad083e058a071c00f08de218c16f405d892e003c23782df06c20b82007c00f02d2038c02e83ab075e0d6408d80250632111a08dc2df01c601741d58285066a0e14176945505c10176007816901c60e1416f84970812030c14281fd07ce10ac0d982ec801f0b7c08d8285066a066c071832f036a0b7c08d8285001e0bb41fc81df00b9046e17080e307560eb429b84d502a20cf2007c0e3001e0a141d683ab1c1a0d6424b8317088d003e17080e3070a003c08d81c0801f071419780e3001e125c1828446838b0b7c19a819a83831b842c483f305be0cd419f80e3070a0ebc8dc85c50b6604520cdc0e3070a0b7c0a884d503361bd20dac00f088d066e16f818d03360d1c256415181c60b7c8da84ad02a20eac20e8733050a4724a7582ec82a346d425682df092e036c170411b85be03d420281f502360b82071c2df01c613540a881691c52213c3e6825b05be125c0618211050905460a880e309aa0b7c7148849107206d4197948d03960a120dac1c505be038c26a8e29109220e43bf8151082a0ac41fb8239037246e417681df0b2225e48b483c30b861b5c199828507f60dac0b082c703e1054607184d505be125c00a8447047213940e340e385be06d41978151236a12b412d81c101c60a144a281cba8260b820e0c497236a12b416f801305d905460b481b5065e0b7c02984ad01860a140a8841d1c1254ec17641b5836a072c0b481110381072e0da8015088e0c1424b82eb1c8e12b4a4b884910720054223855909ca06e20e2c015088d070602584ac836b014c256901305bd05460a8816883671f243bf950b05c106b66fe88ca83572ffc1098ca2834f12542ac849080531a1c0144199830a1a1c2ea903e83230afc0a492a101a62f520b2ca3715662504553414b8c3e4ba20a4c0d72541051602984ed09ce13bc02584e1000247342a9854b1a3e2acc18a8db48267139c05c41278b2a0bbc90d4125a5e216f2062c40f08320bda03ec6dd0521014e06280810096168403e83b300a503160628125073d031602580c50002049c09984c10f021ed436e81048267012c0628001024e4a7429f4125809604cc09340c5824e031403e804b09c647340998125062a0b82099d4fd08da10bc29f41258abe049427f412780fa0edc025847d02334a3c0c540f782ce062a06bc0d501ae0482072c30702910316062800901ca046407b84f10371046609980c51be2046403e804b024e05142368471070e0cd4a2a850c828b201c29f842f073d04ce0628df1081e0462093c3b70a7a11f41c884090e5e062a072c0c500fa012c255800109e2002414282df085e0b8204fd1cd0aed01f6072807d01ca0024025809f0002138c237409f81ca37c404f80e51be204ec08c840f0412002409384e305da1cbc170412781ca37c409d8119081e0824004812705da16cc0b8412789e2039606180c5809602be0c8834a8097069c06280af024e0294072804b299a46d409982270b62133c29781450c520aa2093d4cd034e16c40b240e5818a02bca6583cf299a069c0ea94a3029503162738126815f533437491b5034e391c2d89203015e0394062819881cb06d401f80e48333391ca6694cb07a20f140d381d51e9a0b4c496417d8a2215320b2d203015d052e05280ae824f391c0f08127034e53340da81d4824f53343ad86e9236a02bc0528e47024d04b61c485790916040c0d040538e6e014a093c59f0a9e15dc18583528233153c37484a5020f152c0cc406389ca16ca004c0091be247340a94009a39a37c427281c10012018c08c814b020e0002031c00909ca07045f08df1239a00540008107093611dc1ed828307e60594420875103e237d44a880cf024e03641e283d100c6053c169812d01425472004c00900fb03640938df512a20f440d581ad00c60bcc1ca40099be2473427281c102321a8c00480cf00fa071431c411985ee126c281822107b500266f886a309ca47344a88009019a08c419e40cd88020b5c16d82d2801310040aa80cd001205f40d940cd823203340a7806b004507060e080f5065a049c06c895109d6053c03180a1258d0706737856101ea0cb4093820a820f1a8c0e08107038b0c4c04641c186260cda083c59107da1c8c42187cd06260a242a1403187f2041c01841138d1e5264366940b02262122018c5a7006106f60e081c5037a3e82072c3b103b5033615b80e5019a12a416c41b9837200040e585531b5d072e27382f4838f06e4000840f074e555c6e041b9838e360417a81cb050a52bc5f181b91b81071e0e38dc31b3a0bd40e58285295e2f8c1f585a30dde045c1c98d80838f0bd40e58285295e2f8c6ce81e7188a46d46c08d2b07261bc46e080030616162c64e8973097e0eb40e341e785ea072c14294af17c6004c6c041cb867e072c6ce81e71c8e31146e0858929ce36020f3c1e71b85072e14282f509de072a0f3c5371b81072e17a842504da2f8ca9487c90efe542c6e041c782c20774288923f211906e62c883f927fe1b6c41b81a522aa370ca298e47188905a60dc855102d229542d68ac10a9628a429b83a1034e53342de85630e8906e639a8ac10372152c51441b982d2295472383a10a6e2b020b4c16915821624a738aa482d32a94142855110c605a451494af147d05a656083f92802) (q (ReplayFast.packedGroup 6 0x7c24c8061067e08a4303935505160c6c1a84061808e0a4416586a30cde484441b883d0f6a01f41f980610566030403f82230be20242060c01f0932455404084c529320a3a030c0470d4604ec2824047808e047c0c3806101f61564a848a93288632ea048c5cb0255018641b8187023e018404080470d4602445268c1928861b742e580c0830f01842ca916f0002047c040818728860594526418780c216548b7800101024fd402386a30b96059461c8c030db642e4184835f038630420b2c863006d05762ac871d0db6337a095c687282e42e208fc0610102011c08f812b083a4fd405c81e30b1a05742ac871d0db6505c0cf8cde82bb3e940678837107e1fa410d855b22aa4fc401b412b808e01840408c37017e03ee07d871d0db636aa08fc11f186e4e0468e411f862a30442c68d1f0db61c7405fc837012345540ef406184d2279a023c66b0172078c0239443080a024404093f50cde2ac461b93811a3a107415a919106e240340308355004a5222048c01f0cde3632045c6ab216d011e337867119b9007e00f80bf0122052408f808b008e300a08fc11f01170c74045411f8116007c1888cae8123024404540bf8116007c0f881ef017e0524270831d19ba064419c8036817f10940f781f104da0fb427080bf0001022e0f7808b03e213b40b44047803e07bc0f884250b2a09b458587f1073204ac0df8cbb1be6337a00fc01f02924524023803681f716242c68daa808f011c0f78425003e05240ae800103e2236c3e391551c52005c21481e6808f07bc212801f0292057400080471a9a163401b8391282e096200fc01f012300dc2c881ef05d21f243bf84e103a5011e0f8840f03de1094023826d02c9011e20780472a5a052404882430f9220e404580fb187e138ca258c3681f70f9c05fc5a7090a00da048c01f01162d4c000809106222c62023c1f1008e02e40f283e7067e103c0f781c10292165408f9149006e451c0c3800111b60e4419a842f01f61f1c68f930905761bb405f41c18b223784a7e8b4c803f07c400f81c1144237cc55941c1803e0cfc0f8840f004a0596a868148803f00dc1c981f1038a293401b81ef15260594a578149003e1f1c8aa8e290381071601b81ef03e22a4c0b294af002605220b2c1f1152628840e281e703e2103c212842902c907160f883ed038a005a045c32503e2022c1948a608117022c27081ee8117022c0a483290d4607c420781ef084a2ac41f68f0d108645cc3e6815d085600041c88036811700dc194840f063e07c45588a750cde18e40b880cf070a0e1c0458a9283e313bc0f7c03707261024aab853083cf103c0f39557169a07b601b88631871079e2128b3483bf514c01b41d3827607acac680cf032223c40e987c9107233b46d541d3881e0fac2158323070a323c0458037042235320dec1ed0c16293a0dac1bd000103de07b846d08fa05b428640f78baa03dc1db4191832214820a4c14917b214dc5eb414983a6077c0f38a3716e62f740da8bc927022ea420e83bf09c22f542c6866f02920ad401b83bd10c62ecca468ad2829304242e581491fed079e27683be83bf13bc1df41d3836a2f247238ad30a962f5a0dac40f036a00da0e2c5a30dde0e9c08b41b5854e2f5a0aed44304d9056e2708000806f00dc2778534806f14d401b84ed1af100de0ae81b51ace14d40ad8bbf0102308c1ff8fa527ea078c54d93811a0a02e420e9191056a0d548068371004a0ed412a803682bb2a6c663815d064235e20aec4ed0a69056e1fc81b51ace2a6c29a81c51ae229ec3be878722b2210c1418d790e62074c682841d0a8246142ac815d1a72331c33582b502b5074e0da8d67153614d41838cc7018e0f0461141c589c214d20dac53509de2a6c27683291af106b61d681e081cf2ba47168c38818b152c55d40a986621bbca114039818a02a401c8337230a20dc8aa854328a6039a062c039018902a601c80a90aca15540368336815315dc36e83f30152157c01c83370b2203147238441034a150a062c33705ee0314a864039867e00e40f040a981520cdc01c82f7135e014c22040398102159401c80a30aed00e601c91b906921634a7385428147028c2b284ff253e150a0d3c495253a160208ec11d000d044e089801501c5064e34390b282d70ff4a90931b0bfa06b2096c113002a030c0034113802a12c4012822b2922005c074821f09a1038e082809f800e030c04f84c30a7e0edc0da841b02820cd41c68e371bca0f6c42581110f760cdc1c0841d087e09241f7900d024103863788415071a0cd48aa87b702d61ddc39483810aca0abca54409f800e027c25d80c30972040c28b409f813e001c2ce80c300da14f204fd013000e044406181d9128a461407e801309c607dc8f981a6800f15fc1c4809f094e15e4096833f0b220fe42e8945310c6001a036c99f00d9027e1c4809f0a9e0fac0708192815f0714424409f815e122c1c48591235620dc8aa80e3013d02be057914e81c74f0407140af875602ba086c591021a044a0e5c6dd0509071e1f683f70891071641c8ced034107060258016836b1bc429f41b383660c1c22f838d092906ce2a1838d01f9066e278800e8327153c2e8811702a3168c071411b80be458c0a5410580a6074a071c053074101768d88104801f0b7c007846f00ba218c256405d85be) (ReplayFast.packedGroup 6 0x11c12b401b829630c40a78c0702620ff4613812914a2312c0a48aed075e03bca5091cf16ee304c1e785910ef2095c4248c1d0bae006a0a4cc4b029630c428b8131184e1bc40948a51072e05245bb8003253a4c3c60e8c4109e60ea40738069212105260a58c31029e301c28b8131184e4fd40a4914902c2304c62093550b1a3074117944e829f04a45288307029630c40988c130252294428b814f18961cc41ec813d16ee08bc8fb414f82520c84528414b825229440a583291895052e2768516826304a45288bf902620c8c61841318262301c5fc812906322942098c13118962fe4094832714a10526094831514a104c628b83fd17f204a452881a3061a304a094c4ef0a2d03a6a4c84b6815b0fe41fb81208127024c09883ab03a201449fa81cf298203a40a480ad0252049460e8d3b061e514c1fc8cfd1092107441c8f0d22f2355465f84f907fa0e8a094c125176902b636e8131015a196c074814902520eac0c9414981d2073c0288131075607449fa94c1070a488c073814b0b4e3ba45c2814918ed052e5b48bf50293461436e883d0e9e1c5c3788125190103a60e78051026202b41d581d127ea530414280e917fe321ca758b9081d304c40e78051075602b40a580e92382196c2778687039655bc0a440e9850a196ca60852f0d0e072c37681ab01d242ca0a5c05109de047400b404982120122085c10b215603ec84f4131815a024c32d805109c24ce409580ad0e6904ae8548127216d042e08a8127213902b627680508127139c028c12b000e02b40288125023a1512028c12b000e01441d58113266a024c056810b039e092c09886870b6e052644c8694826313c432d40518256001c0568050825704ac09d813102160e1408983ab063212541f986dd029220f43da874f069a0a0437887168293044c12241478276038a098c131000e042c29981130632117a098c425000e04ae06183b08217042c1c283f107ea10242ee410b8256038c1d5842707ea07440f5930b021604b62be94e6825702b40928376803f122400f41298c82007a093c487003d0216042801e824b151c00f41238aa6007a08fc451003d047629d801e8233120c00f41158902007a088c47f003d03ee23d801e81d7123400f40e98c86007a073c63d003d01d62c4807481c3051c2b3405f80be052a068c13b04d9032e2088200818f0fcc08a405d8826063c02e85570845017602e870504c1030614283c719b502fe161832a8173034400340b3897212ec39b811308b60fbc05988372802145a059c4150de245548eb80e0806f00dc2ab855d0e42038441b40a1856a0ff420e83e2811f16a409240838106007a024c5cb037a3fdc04780488047028404a8022815f07540da4027803e009c85440a986420c9c203409f84fe101a048c091018607ac0db85b703310246061811880fb1bbc1d0407b833a007a039c0c3000d0186227801e800f01cc0d080610af24fc44248839000e152c9bc834b025a1182039c0610af2153c05793f080c3169c0304007823a07f4003406182a2129a023c557006f105415e401f808e0524030801f07f201cc6c88d8f0b1601d401b407380c2007c0398c2f1b1e011c0a4928f00962d0203ac6db034901ce030801f1b1e00dc02381490de238dca58884880c301cc03d8075008e05240308e2d09c236ac8ab8e411566337c09480c71b690186039806102b501ee03d8061008e052403e8b4d017e4ffa03ec16500f701d4030804701ce052203ac07b00ea011c0a4928f03d901ee0a280a880eb1e1c4218061008e50540a44073808e0524030846b251e14c2030c061127601843439417218d0186023814900c21cc40398075013e143c27d82ca80eb011c0a480610e6216441fc80371c8e13740d286db0a6101860308e4700f600dc023814907f2164420a81a50a6e01d466f94170756107ca9785c70cb6032a03dc017025236e203ac0470292511429b8849107245e46da406180c21ccc01b80470292138461b9453109252c46d5407382260a2a030c047029200dc3998061187e4c3c2778a4c80c3011c0a49453283e106c9878030808f011c270806101021314039816508d501ce01b8061008e165c9858173289246dc075802302c246e404082290a621b7c15980c3004a0a2c1f7822b09ba13141c68335069e11d403d87b080c3007c24c84e1008f007c03980471b2a13b4030407380c213b403e808100c20ffc2ca80471b5e30fc55c8073057e486c90783071a461074a68868d13c101ce0408047187e36bc03093f503c633940398d23083a0ad48c8858d01720d541de8d5280e701847d2804719ca03a403e8ab9010230fc9fa83ff003e024413380ef006e2d4c0c7811107821e3c42682dd0b2a078c03990071c7e05540d881af09964edc808900b0f3a525a039d25b024e01d4039905720a6134c3ce905a8123011c03e8ab9061a325a03ec4ef00c3011c00f84990596003c04084c500c20a3c20e807d02620a2c01b83f7032901f600f849900c20a3c20e8081098a0b2c114858d00fa0f54145407d8566030c03e80bf1ce501fe2c6818080c3007c24c82cb00c2044c0ac406185160ac414583f70cea163400f84990102131401b837f02b9011e023801f093201fc1478061067e08a41ff86a3012203d406c80b30246053c04a82cc81230c24145407f808e)))) (q (q (ReplayFast.packedGroup 6 0x1430185fd0c9a1cd434484e109de19343278a03001603be0918000816712bc16480b281c3442487790d90e16408a05fc0bf1fcd03767f3801f224102fe89081112259018601d8458800b17f415180ef01e2037407880ef01c20a642fe84cd000a0bac17290f6800b03842678299099a0bec002864f01ee02fc0308a8881ef03dc27084ef150d03de00384e5069103c6002864f003e0384077800505320a8c30182671f523eac3b2879322c6017c2668fb681df038426782a31f26193c00f800581c2133c30080ef0b3603bc07082990c0618042fe90a120de41f41628005099a428a077c2a30c023eba070c0ef0c02038484e40ef8c0203841518faf0c9e0462072d0db0eca449a070c64f003e0a6415186030bfa173413380e51f823f247ea80e10ec9039632780fa81c31e4c8b1881d01ae3f5c2698f951cfe188c8cc8fd881af1a9c33082e70c3e1a4a068c067086503260a89232817f13bc327864d01920ea42fe833f017e047c14c82a30c0618042f382670e7a19bc87180a121f208b426784cd0f2640a408d91368193032427780d081a716ec1ab40d1899e0a6426682fb12d200e2064c0bf0cde0a8c2fe864f003e03ec7ea40bf8c9a13bc00740b381a2334a056c07b256a02b408a80eb1fa902b67ee8119224502a608890ae81433f8c89381112239025e272800680ab025c1ed80e307da0284090801508da14fc1c8950500aa1f1c02991551c52136a02ac0a10242038c00a846d0986025c1ed80550a7d028605480070142066a054c097063a0f6a050c097063e0f6a04fce19000d025e29f8097066e4734261809f076e5234431846c813f14fc04b8337239a130c20e809f015a10fa04bc53f012e0edc19a809f0242104405085b50252130a050c1471be2001a04bc0a10986027c09082b1015a14fc1bd8837012d028604f8121083e45441818368813f051c0038df10a7e044c23688630985025e9bc839e810b13c400340598a7a12e4431847c806f1bc436e83f3006d00260048059010a4a3c00d4089819e058411880cc810b002402c818f010a059c2804085831e002402c81b700921454338845f0cd619bc29c80f90b3a04ec9b1810d0a8501c68dc80f50869016629f818f0985012607b85b7030a1a1c81f404582b6003a016c149093500ae7f081271fa500867f081151fb5002e028800b00420ebc07e802b005a0114001402d84ee00b42738068805b0ebc37d84a104ca12fc376827702764e14155802d01624b0408580790c6a075c37c84e10bb61b443408059295e463474a817507a201240848fad292501661d7813b048e03bc0a5933e805700ac9e180028057014400580210dda05cc01583af005d00ae1d7827709421a1caaf81c923ba02c48a183650549002e010800b000600ac02c8071005e4ab4022407181fa04ec1d580930d0e02a47dc84f5028601c47fc4059801602240b2402b89da0142005c05109da008497684bf251608348e2800b0cba0eac21680a9218d002e01583fd01fa04ec8c684310152024c84390b31f7213d402c8097001647c2022c7050e1a425a017c0030e1a0ee2010c051083a00bc8c8809f231a04ec34380450042450c04280e501660282042d27d010a0c84069812517d102168c880848043014420e918d0d0e10c41e680bd232249f404f813b03e600840e58321010a02863898ff2810b035c2708250804301447fc813f028616ec2dc90191f7202942648020808b014420e918d0d0e00bc21883c9232249f404f813b019202a484b907504fa01140f98ff90286065c7dc84f32699011684b80c920ea09f40eb81dd28ba038481f80bf1ff100be04f8051083a463416e83af012602141fe82b5052a05ac07885a908d21a1c02281d5005e0e6c911820f207d01161fe82b5083a11a41d781cd0ce614b450681570ada01140504085875e024c04f841d231a1a1c042805102763ee40a180e59ff202ce2708108810b0ebc0498051231a488c19381cb0e6213f40428fbc813f014420e918d02760ffc9fa8fa507b205e470480250d0e5284049809f0153488c19381ca813f04ec7dc84f524b213cc25e801f2149014609d815d022602a40728073016610740a383ff1c1216dc34394a100a23ee483188bf013e41d2059c15d030202ca054c15d0226003c0a683210152107408983af1c12463424a811308be0484081844281cb057409d80e500e6062401c841d030e04b418c83f7084e10fc1fa412d80e6044c24a845f03220484096930a830f061c0ae419180e601b62c1806d0929062609d807302ba044c07e845b0aca12e418c841d08060ebc70494ef098503960ae811301ca061e1d780b28303044c1d783ab01ca00e2059c13b00e61a1c2db811301fa02f484b80b3036610749248e0907ca0f242ef86c30e4105ce37781658276005a023c5b7008d057609d815980e607820aac3ad012503f609d804b002e1464078402b805603f465c831918e903f6183830d18c900e601c80fc829b003c0a683210ad105460e583290add053e085804d0bb1052e4228188829314e41c984092aae14a2068cce70296000491e814914ee109422b80d107c2530c664414b99ce103c149414989de115a094d2cd1092514a023c6871f71006e0a58c31029e301c28b813107fa309c378801b034649f413b8c1307522bb460e822f07e6) (q (ReplayFast.packedGroup 6 0x13e02984272a26379a024c00d007602140168057022601540298105006e001c1fc80490806196c21d83f500ba20dc42091590ea201cc5fb810f009d0176029800f006e001c78684f706b90126006803b010a00b402b81130752012202bc0550072014c007812f06120ea41d781a68073105c1d48038801b00b4029800f02a60214016838500a6003c08280570cd6017402a8979106e455400680e905ed0036082800d02e101762fe8037000e101407a8091271207d202bc737006e001c272805d00a6003c85e831300ad0176029800f1ede126a016c085006e001c050802d053e0174705946e80bb00b40428053010e017439e9355075e117c03e858080bb0e1402e858127d606b202ec10508b60234289948300aa125402e845e811b041422d81c7116a1122043c0a100a6003c338808d217900b6082803b08060214050838500a602cca4b88491072023404f8627010e25e402a85130059021e01b8053001e001c337808706ba180c04b409f806e027a059c0370c0a001a050c5fd00a6028479186830cce529c00a40a180a654ac00a409d80a6054c007409789ee195a048c053006e001c41382b90f0502360298732810f00dc029800f000e19bc338835d02ee101a042c05304b60052040c05304b5015e029808c80a3014c23c93188077014c3998056805b00dc00387390076101407a9149014209c488a4015806e001c2728015005a014c007402d800200b408385a100a20fb48c18e02802b00dc003801500a6003c03a8081063e041422d845f01b6110a040c1050a6612dc24d9539089101d601b809680a700dc0424051820a027201bc051006e014c0488054806f014403a80530186057404084b9006e12ea029c07500a6161203ec495085e110a03ac03303b1019e2e585b32171007e075801f2235017e02f81690066019c02f8169000e49f41d5838509fa012c2c78075023a0e8203ace471492291c059801a80cf017c0b480070e6207ac00080670a96006c20f86a508cd019e431928f153d017e1fc804b1e1a20dc8aa805f00ce012c2c783f90cde245c786883722aa01d43bc8a491c8e00042a58a9e80eb01d420a927a80eb2a048e68a4880cf1fd41d0405f80960fe4786883722aa1a8c346868f0062017c1d0807d0df638a40338a8129fe292202fc0310d1e012c1fc8f0d107a1d3c00384e700be01d4522841d231a03ba03ad1cd1c8e00042a58a8880bf05145248a4701ce1bc436e838d0e2d00c6025841b0061012e0258a4f0b4e01d454a805f14722a749f8884910724ffc55d407595762a74025929f149d012e02580c50001012e0258aa9010228e41fc8e47153a0e8403a8aba80970314000804b002e021c55d40a380960162041d0690a3e44ba03fca7900fe29cc20782a714e101fe03f83a114f2028c5218a7128a6465c04140b382da51a2051ce470a96285a041c0070a96504c9ff8a1714de52bc090407f8a6e29e2039c4131e35016637d807d0005011e52e8a5b29d628b2019c4f109da001c02884ed09e201cc0ff805909e213b400384e30066011c1f98001010601fc29c4083866a0e2c065404783fe028a019c4f109da038c05984ed083a1a6c278807309d2001c2718001010638241da8033008e04e405a40b389da13c40ac40a98a86218c2b240a181ea10142f8860908a607d204ec41b081e12da012d4af0049014e029826e80cf280c2e590ba80bf001ca57800109ce048a01dc09d001d00160788005017a038432780f10c0618042fe85ff04ce019c88e913921c600ec9bf879322c6017c81484cf09a60284893913705364d2c87c405fa23a099c02f80a1224e0a6c87c86251cfd017e13384cd226e017c87c829b003e3f8a033c0f70c9a03c407085fd0bfe193c3008603000a037403380a91f79019e03380f70c9a03c407080b909de17f42ff864f0c02180c00280dd04ce0a6c84590790eca1c2c3c9912d22c608541b990690b560322033c0f70c9a03c407080b909c2193c2ff85fd0c02180c00280dd04ce02cc0dc84af01ca1e4c8b1881d00ce134c05f829b02be400c06b9004817f193c078864d0bfe17f43008603000a038406e80b909c203dc05981b9095e099c072879322c6019c06882c509a6207405f80f9068a030485740d1a1b6400408880d081cb03943b28111203e4004068c15f1f8d02ce078860301ee099c35380b30f3e479c3b2901f09a64392059c0f70c9a03c407080b909c2193c2ff85fd0c02180c00280dd0d4e019c26980f921ca057c07680b32009019e07886030c9e099c813901f02221d947cb87930536485c8108067049a034481740f781e203842ff860101ed02e605c85a109ca00542d940f78e264482060c0050bfa17fc32686610d4e1874007828501821a4c27781371d59037626784cd01ee0a6c38980dc81ef099c17d810101f603dc86990ff21f60d1416286a719720f1c14240f781fa040c30f805f01ee093c03c8375205d040e89e902d0e0e085489f837300f241aa07ec79f0f42479c410876501ae439207dd0f1204a447c06b87bd00bd03462e485cd0dfa034207cd12902223f9207bc61f00be094c80440e18c9e03c400286030c0217f4882911321b2099c3b28793103a038414d801f1fa1038687780d7222a133426980e081930db406440f18bfe17f40788005097e0072078c64d0e66) (ReplayFast.packedGroup 6 0xa5c0db80bb04ce009c266806f0b9e42dc8459079218610f47fe4019836e004400a8005002e006401f816f004d006600c905e803b005c001806c8033426c0dd90428017002c14e80ba800b005c0218004802f004400b8019004203ac08c9124803300ac00f40178022007c017870280230044011801520be14740194011804600540208075002e01a4041400b839e000e00380230e6a003401b800300ca04aa001c003233e008c00a801700d20de2001c00300c611941504007800e002600a844c800f001c011800d0cb60ebc03b85750ac601d40348029005a00dc26c800900b60062004c0070046003432d83af006e0044024955f00d2005499f800b14060072003c00d000e002400184650215002601b849d2671001e0038037004a002402b805d006a0734247852e8013008c005801502d200941d583af000e4d0401b800900be28b2004c63f0d0e48cc86e827f1fbd001e0058047007a07540128009006e0ebc1d5940f002a47041c28e470046012c2c6804d000e00ea026c16120c61abc52d946914b9011e01283af0756488c01283af001247041cd403d804a0ebc1d58e470046073402b800b00771a1c00a8009238205a491980470c7e09ca012c025007a00ec0268062807b07740ed81a9004a05d40f4802d001a566401e801e804b076c0ee80370d0e003490280250011013601b81dd03b606a40ba81e9005a003401ed5990012013c2654035809a12fc231403380ea005a017c037050d00ae01b8079240a02ba014c6270091007e00f802a802311e4024400f86520c4c5224003800600bc05880a5000b00dc22e4003800600bc0588099002a001401e80110052386c29381d7006e008c2638297001e014c01a83d3006500a601e805102aa00a2028c0b1014a075c10f81e90a4a014c2638032802302c41d780bd1f12075c0278010807b00f4283852300a20744239805501021b8ca5093ce80ab07440fc405180a600f42b1864b00a100f60e88099007a05d42f5403d8162014c26381e9006701cc0954005800600bc058810a8007008c01780b1000a194c31580690546000c386908e805f00bc03e806b00de026c03d810a805f01f404981b7010a029c01f8e1303ae00bc0199049208e0104093904a80671464019863b010e149c0be8709220500ce01e8527220200cc883403da12201042f08066805f024c042803f03ae029c01e8527005e01063158023009100f6049803f1c26029c020807d0112427401e90450067144409880330cb500f601f9039002a01f401e803f01120c0484e85fb00aa41fc7fa826b0a2220045c58a650f3203543eb80608113024c053814e810f4404883817d2091021600a800d016d02061b1868680fb020400a807d0126423a040c241002a01f438a90aa80fb010c0378493016d01ee297862901e501de029804900d209e2023c047148101d602480690b81009629381f8800f0094003407381a6001a038c26d000d01b60ad800680cf023c0034063a842001a02ec4d7000d016e0af800680af4fd40034055a4de001a029c5a9000d01462de8006809f16ec003403b8b26001a01cc1251b2d00de2708006805b04cc003402389da001a00ac4ef000d003e266837c801b139c0034009894601ea003c015000e014c112400780ea014401d8039080200340298037000e003c07a80090462384406683430cd605fc0c18095046a472c275800d01590026004803b00a60cf2007c00900a61cf40048053001e015403a803b00720034045833d0c72022428a400980a6008c0b18081085a00b40278053001e00dc0048006805b020401b800700a6058c1e88039080203d40fa835b0f05008e011818d0076013c0db8053001e04140168417118a100a011c051007210040068037000e08c424f83a92472008a028c039006e0364003403b80a2005201cc053006e001c0318039001a014c01b80070e6601d42e5803b226203fc09e805a80a3107402b403b80a6172c028800d001e041425b849b0e72071c2c6803b226100e604e805d00a6003c18d83090072020202ec05108920034029800f006e001c02e91b90b66172c85884eb01cd017602a804f251e110a028c4250029013e00a804f006e001c8dc800100a601440bd827b1275014601b8053009e001c8dc800102261a1c2db8066809f014c02780510449013e082804f0b0a01540068053001e12942d0873d081a022c0b8405180a2015e029816280a3013c029800f083a157c187843b07520202027c053002a4c4c02a8105002a044c027806d08b5013e027853d020a12e402a805301be003a027c01500a6003c027831b00ee0fd2027c055002a0034029800f006e001c19a838d0b2219c436e80c70446013c05583af0559013e19a838d00aa164436e8053001e19c40638113020a53ac210403b8d52245a004c00920bd0036029800d0c5a00ec024c65b000a194a01dc03709d6001a006c00d00760a8c042403b801a014c9ed402d820a00b4029830f001d00b6054855e801b014c01b800700760214016800d007201241ff804f053e01c40298037000e46e400780510b1a0c2422b4051806e001c8dc83af0002152c01b8053000e46e42e585b307520e142db871d106e20f43da86210316110c2808f7707e60b049f7404f806e001c8dc8053001e0d74028866f009e0eac000854b06ed))) (q (ReplayFast.packedGroup 4 0xe8ab8002804323c4001401fa61e000a00ec02305a1005e0118da2802b008c5e940138652000a007c0230371000e0068003006e002e00380ee80070054001800d024a2aaa001c023002a05a401b804b1c06210c3e683ed000609740004003802a028c011801502d2007400a842500e2002c51580031466050451a4003802a1094038800b000628aa005c015004605a40058425002e00dc09a804a8017008c00a8013001e002c0b483a5003e29048d7801d863e01fa009c023002a05a401b8030801f008c00a801d02d20c4c0078013150100760118015084a01c40b48037009628ac518949905fa2122005c023002a00dc06781690096002c0108023002a109403881691456016418991b51461002e00a8025006e10940388109003a000e0118015084a01c451a8393081a05a400585a71c6e045c42583bb0f760e0ca768325031a092451680031ef100960118015006e033c0b4804b00430fac2c794f12b19007600a8037019e012c010840d004a00744174025802a10940388a35002a10940388021028228ca010c015019e109403880370096103c00f882f014628aa00fc015003b0e4c1ce8a908023001c0084019802a001c0384017883600542078a4a8023003401c400b802a4bfa002c01d00220054002801720be06dc05d80190016) (q (ReplayFast.packedGroup 2 0x48c0364001801a048c001800100da001c006812500262f32001c0010006008c00e8019000e0d9c00a40038002218c00e4001801a00dc005800502460004008800f00061e1c42183f92802005a007c0050246000400f8010800b1094325800f22b24b9c0c6800d0009003e3be80210026003a011c0230089) (ReplayFast.packedGroup 0 0x9028a003400081250035000600680010032)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35991 : (runProg 6 (evenMask 217) (s35991,get4 s35991 0) p35991).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1.H4 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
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
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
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
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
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
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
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
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4441 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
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
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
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
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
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
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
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
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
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
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [53, 57] [12] 0 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h16 h24 h44 h60 h62 h63 h64 h80 h88 h91 h103 h104 h106 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u108 := (R u44 Z2242 44)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s35991 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3762,(R Z6958 u64 64),(R u1 Z3 1)⟩,⟨(R Z745 u16 16),(R Z4655 u106 106),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1531 93),(R Z5210 u91 91),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2551 113),(R Z6026 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z158,Z4032,(R (R Z7417 u16 16) u80 80),Z158⟩,⟨(R u24 Z1002 24),(R Z4814 u91 91),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u44 Z1826 44),(R (R Z5356 u91 91) u106 106),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R Z2781 u126 126),Z6220,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z293,Z4202,Z7688,Z293⟩,⟨Z1200,Z4948,Z1200,Z1200⟩,⟨(R u104 Z2075 104),Z5516,(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R (R Z3051 u91 91) u127 127),Z6414,(R (R Z3051 u91 91) u127 127),(R (R Z3051 u91 91) u127 127)⟩⟩,⟨⟨Z506,Z4398,Z506,Z506⟩,⟨Z1382,Z5074,Z1382,Z1382⟩,⟨(R u45 Z2331 45),(R Z5676 u91 91),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3454,Z6694,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3821,(R Z7106 u64 64),(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4741,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1593 93),Z5242,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2589 49),Z6068,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z179,Z4070,(R (R Z7448 u16 16) u80 80),Z179⟩,⟨Z1031,(R Z4843 u91 91),Z1031,Z1031⟩,⟨(R u104 Z1863 104),(R Z5398 u106 106),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R Z2835 u127 127),Z6284,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z332,Z4240,(R Z7767 u64 64),Z332⟩,⟨(R u24 Z1217 24),Z4974,(R u24 Z1217 24),(R u24 Z1217 24)⟩,⟨Z2209,Z5546,Z2209,Z2209⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),Z6500,(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩,⟨⟨Z539,Z4446,Z539,Z539⟩,⟨(R u60 Z1429 60),Z5097,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u45 Z2386 45),(R Z5733 u106 106),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3501,(R (R Z6764 u16 16) u80 80),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3878,(R (R Z7200 u16 16) u80 80),(R u65 Z64 65)⟩,⟨Z931,Z4768,Z931,Z931⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5278 u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2647,Z6114,Z2647,Z2647⟩⟩,⟨⟨(R u1 Z195 1),Z4126,(R (R Z7484 u16 16) u80 80),(R u1 Z195 1)⟩,⟨(R u24 Z1096 24),(R Z4885 u106 106),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R u104 Z1966 104),Z5437,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u104 Z2883 104),(R (R Z6334 u16 16) u80 80),(R u104 Z2883 104),(R u104 Z2883 104)⟩⟩,⟨⟨(R u24 Z359 24),Z4292,(R Z7852 u64 64),(R u24 Z359 24)⟩,⟨Z1310,Z5002,Z1310,Z1310⟩,⟨(R u44 Z2253 44),(R Z5594 u91 91),(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3318,Z6558,Z3318,Z3318⟩⟩,⟨⟨(R u44 Z574 44),(R Z4498 u91 91),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u29 Z1477 29),(R (R Z5131 u91 91) u106 106),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u49 Z2491 49),(R Z5798 u106 106),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3595,Z6797,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3990,Z7318,(R u1 Z101 1)⟩,⟨Z985,Z4789,Z985,Z985⟩,⟨(R Z1762 u106 106),Z5321,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2682 49),Z6164,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z270,Z4156,Z7558,Z270⟩,⟨(R u24 Z1151 24),Z4923,(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨(R u104 (R u103 Z2058 103) 104),Z5467,(R u104 (R u103 Z2058 103) 104),(R u104 (R u103 Z2058 103) 104)⟩,⟨(R u62 Z2965 62),Z6378,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z459,(R Z4342 u106 106),Z459,Z459⟩,⟨Z1351,(R Z5038 u106 106),Z1351,Z1351⟩,⟨(R u109 Z2313 109),Z5638,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3372,(R Z6600 u64 64),Z3372,Z3372⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4556,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1498 93),Z5160,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2518 113),Z5980,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3647,(R Z6873 u64 64),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3767,(R Z7067 u64 64),(R u65 Z19 65)⟩,⟨(R Z771 u80 80),Z4675,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1554 29),Z5216,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2555 113),Z6036,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z163,Z4050,(R (R Z7421 u16 16) u80 80),Z163⟩,⟨(R u24 Z1006 24),(R Z4819 u106 106),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R u44 Z1833 44),(R Z5366 u106 106),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R Z2785 u126 126),(R (R Z6236 u16 16) u80 80),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z297,Z4215,(R Z7704 u64 64),Z297⟩,⟨(R u24 Z1205 24),Z4955,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R u109 Z2122 109),(R (R Z5525 u91 91) u106 106),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u60 (R u44 Z3060 44) 60),Z6430,(R u60 (R u44 Z3060 44) 60),(R u60 (R u44 Z3060 44) 60)⟩⟩,⟨⟨(R Z510 u106 106),Z4403,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1415,Z5079,Z1415,Z1415⟩,⟨(R u62 (R u45 Z2335 45) 62),(R Z5694 u91 91),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3460,(R Z6706 u64 64),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3827,(R Z7166 u64 64),(R u1 Z36 1)⟩,⟨Z905,Z4747,Z905,Z905⟩,⟨(R u24 Z1617 24),(R Z5252 u91 91),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u113 Z2603 113),Z6086,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z183,Z4084,(R (R (R Z7452 u16 16) u64 64) u80 80),Z183⟩,⟨(R Z1038 u88 88),Z4850,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u109 Z1917 109),Z5408,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u24 Z2847 24),(R (R Z6298 u16 16) u80 80),(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨(R u103 Z336 103),Z4260,(R Z7793 u64 64),(R u103 Z336 103)⟩,⟨(R u24 Z1221 24),Z4982,(R u24 Z1221 24),(R u24 Z1221 24)⟩,⟨(R Z2236 u108 108),Z5554,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z6520,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z547,Z4452,Z547,Z547⟩,⟨Z1450,Z5105,Z1450,Z1450⟩,⟨(R u109 Z2409 109),Z5743,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3545,(R (R Z6779 u16 16) u80 80),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3882,Z7239,(R u65 Z68 65)⟩,⟨Z936,(R Z4772 u91 91),Z936,Z936⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5293 u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2661,Z6128,Z2661,Z2661⟩⟩,⟨⟨(R u65 Z227 65),Z4134,(R (R (R Z7488 u16 16) u64 64) u80 80),(R u65 Z227 65)⟩,⟨Z1114,Z4906,Z1114,Z1114⟩,⟨(R u104 (R u103 Z2007 103) 104),(R Z5445 u91 91),(R u104 (R u103 Z2007 103) 104),(R u104 (R u103 Z2007 103) 104)⟩,⟨(R u113 Z2921 113),(R (R Z6342 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u104 Z383 104),Z4300,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1327,Z5007,Z1327,Z1327⟩,⟨(R u44 Z2257 44),Z5602,(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨Z3323,(R Z6566 u64 64),Z3323,Z3323⟩⟩,⟨⟨(R Z586 u16 16),Z4515,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u93 Z1486 93),Z5138,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2506 113),(R Z5839 u106 106),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3615,Z6809,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3998,(R Z7369 u64 64),(R u65 Z115 65)⟩,⟨(R u24 Z990 24),Z4794,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R Z1787 u39 39),Z5329,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2731,Z6182,Z2731,Z2731⟩⟩,⟨⟨Z281,Z4165,(R Z7565 u64 64),Z281⟩,⟨(R u24 Z1157 24),Z4927,(R u24 Z1157 24),(R u24 Z1157 24)⟩,⟨(R u104 (R u103 Z2062 103) 104),Z5475,(R u104 (R u103 Z2062 103) 104),(R u104 (R u103 Z2062 103) 104)⟩,⟨(R (R Z2996 u106 106) u124 124),Z6386,(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨Z475,Z4350,Z475,Z475⟩,⟨Z1355,Z5057,Z1355,Z1355⟩,⟨(R u109 Z2317 109),(R (R Z5656 u91 91) u106 106),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3382,Z6660,Z3382,Z3382⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4567,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1502 29),(R Z5174 u106 106),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2523 49),Z5994,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3675,(R Z6883 u64 64),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3800,(R (R Z7073 u16 16) u80 80),(R u65 Z23 65)⟩,⟨Z776,Z4733,Z776,Z776⟩,⟨(R u29 Z1564 29),Z5225,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2575,Z6046,Z2575,Z2575⟩⟩,⟨⟨Z167,Z4055,(R (R Z7438 u16 16) u80 80),Z167⟩,⟨Z1017,(R Z4826 u91 91),Z1017,Z1017⟩,⟨Z1847,(R Z5375 u106 106),Z1847,Z1847⟩,⟨(R u63 Z2805 63),Z6254,(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨Z308,Z4220,Z7724,Z308⟩,⟨(R u24 Z1209 24),Z4961,(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨(R u44 Z2151 44),Z5532,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u60 Z3067 60),Z6438,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z519,(R Z4422 u91 91),Z519,Z519⟩,⟨Z1419,Z5084,Z1419,Z1419⟩,⟨(R u62 (R u45 Z2339 45) 62),Z5711,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨Z3467,(R (R Z6716 u16 16) u80 80),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3861,(R (R Z7173 u16 16) u80 80),(R u1 Z40 1)⟩,⟨Z920,Z4754,Z920,Z920⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z5261 u106 106),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2613 113),Z6094,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z187,(R Z4096 u106 106),(R (R Z7474 u16 16) u80 80),Z187⟩,⟨(R u29 Z1044 29),Z4859,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1945 u40 40),Z5422,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2868,(R (R Z6310 u16 16) u80 80),Z2868,Z2868⟩⟩,⟨⟨Z343,(R Z4268 u91 91),(R Z7836 u64 64),Z343⟩,⟨(R u24 Z1226 24),Z4987,(R u24 Z1226 24),(R u24 Z1226 24)⟩,⟨(R Z2240 u108 108),(R Z5568 u106 106),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3310,Z6534,Z3310,Z3310⟩⟩,⟨⟨(R Z561 u91 91),(R (R Z4486 u91 91) u106 106),(R Z561 u91 91),(R Z561 u91 91)⟩,⟨(R (R Z1461 u91 91) u124 124),Z5111,(R (R Z1461 u91 91) u124 124),(R (R Z1461 u91 91) u124 124)⟩,⟨(R u109 Z2421 109),(R Z5768 u106 106),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3563,(R (R Z6784 u16 16) u80 80),Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z87,Z3974,(R Z7291 u64 64),Z87⟩,⟨Z959,(R Z4777 u106 106),Z959,Z959⟩,⟨Z1725,Z5303,Z1725,Z1725⟩,⟨Z2673,Z6136,Z2673,Z2673⟩⟩,⟨⟨Z249,(R Z4142 u91 91),Z7498,Z249⟩,⟨Z1141,Z4910,Z1141,Z1141⟩,⟨(R u104 (R u103 Z2012 103) 104),(R Z5450 u91 91),(R u104 (R u103 Z2012 103) 104),(R u104 (R u103 Z2012 103) 104)⟩,⟨(R u113 Z2934 113),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z406,Z4319,Z406,Z406⟩,⟨Z1332,Z5016,Z1332,Z1332⟩,⟨(R u60 (R u44 Z2261 44) 60),Z5612,(R u60 (R u44 Z2261 44) 60),(R u60 (R u44 Z2261 44) 60)⟩,⟨Z3337,Z6582,Z3337,Z3337⟩⟩,⟨⟨Z605,(R Z4527 u106 106),Z605,Z605⟩,⟨(R u93 Z1490 93),Z5143,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2510 113),Z5956,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3632,(R Z6838 u64 64),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4012,(R (R Z7405 u16 16) u80 80),(R u65 Z125 65)⟩,⟨(R u24 Z994 24),(R Z4801 u91 91),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R u103 Z1796 103),Z5334,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u62 Z2749 62),Z6196,(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨Z285,Z4172,(R Z7596 u64 64),Z285⟩,⟨Z1187,Z4932,Z1187,Z1187⟩,⟨(R u104 (R u103 Z2066 103) 104),(R Z5489 u106 106),(R u104 (R u103 Z2066 103) 104),(R u104 (R u103 Z2066 103) 104)⟩,⟨(R u63 (R u60 Z3006 60) 63),Z6394,(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨Z483,(R Z4374 u91 91),Z483,Z483⟩,⟨Z1359,Z5062,Z1359,Z1359⟩,⟨(R u109 Z2322 109),(R Z5663 u91 91),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3413,Z6668,Z3413,Z3413⟩⟩,⟨⟨Z696,(R Z4594 u106 106),Z696,Z696⟩,⟨(R u29 Z1506 29),Z5193,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2527 49),Z6010,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3733,(R (R Z6933 u16 16) u80 80),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3816,(R (R Z7079 u16 16) u80 80),(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4737,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5237,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u49 Z2579 49),Z6060,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z175,Z4062,(R (R Z7442 u16 16) u80 80),Z175⟩,⟨Z1024,Z4833,Z1024,Z1024⟩,⟨Z1854,Z5384,Z1854,Z1854⟩,⟨Z2820,Z6270,Z2820,Z2820⟩⟩,⟨⟨Z328,Z4234,(R Z7731 u64 64),Z328⟩,⟨(R u24 Z1213 24),Z4969,(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨Z2189,Z5537,Z2189,Z2189⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6448 u64 64),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z529,Z4434,Z529,Z529⟩,⟨Z1424,Z5092,Z1424,Z1424⟩,⟨(R (R Z2381 u106 106) u126 126),Z5719,(R (R Z2381 u106 106) u126 126),(R (R Z2381 u106 106) u126 126)⟩,⟨Z3495,(R (R Z6749 u16 16) u80 80),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3874,(R (R Z7193 u16 16) u80 80),(R u1 Z44 1)⟩,⟨Z924,Z4759,Z924,Z924⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z5270 u106 106),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2617 113),Z6106,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z191,Z4106,(R (R Z7480 u16 16) u80 80),Z191⟩,⟨(R u93 Z1077 93),Z4864,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1950 u40 40),Z5427,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u104 Z2874 104),(R (R Z6326 u16 16) u80 80),(R u104 Z2874 104),(R u104 Z2874 104)⟩⟩,⟨⟨Z347,Z4278,(R Z7847 u64 64),Z347⟩,⟨(R u93 Z1287 93),(R (R Z4995 u91 91) u106 106),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u60 (R u44 Z2248 44) 60),(R Z5588 u91 91),(R u60 (R u44 Z2248 44) 60),(R u60 (R u44 Z2248 44) 60)⟩,⟨(R (R Z3314 u126 126) u127 127),Z6550,(R (R Z3314 u126 126) u127 127),(R (R Z3314 u126 126) u127 127)⟩⟩,⟨⟨Z567,(R Z4493 u91 91),Z567,Z567⟩,⟨(R u29 Z1468 29),Z5122,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u104 Z2469 104),Z5775,(R u104 Z2469 104),(R u104 Z2469 104)⟩,⟨Z3574,(R (R Z6790 u16 16) u80 80),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3982,(R (R Z7301 u16 16) u80 80),(R u1 Z91 1)⟩,⟨Z972,Z4785,Z972,Z972⟩,⟨Z1737,Z5316,Z1737,Z1737⟩,⟨(R Z2678 u124 124),Z6154,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z264,Z4151,(R Z7521 u64 64),Z264⟩,⟨(R Z1145 u88 88),Z4916,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u103 Z2022 103),Z5459,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u62 (R u60 Z2957 60) 62),Z6362,(R u62 (R u60 Z2957 60) 62),(R u62 (R u60 Z2957 60) 62)⟩⟩,⟨⟨(R u65 Z441 65),Z4332,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1345,Z5024,Z1345,Z1345⟩,⟨(R u45 Z2299 45),Z5620,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3353,Z6590,Z3353,Z3353⟩⟩,⟨⟨(R Z615 u108 108),Z4535,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u93 Z1494 93),Z5151,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2514 113),(R (R Z5972 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3641,Z6854,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4024 u106 106),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u65 Z129 65)⟩,⟨Z998,(R Z4806 u106 106),Z998,Z998⟩,⟨Z1818,Z5342,Z1818,Z1818⟩,⟨Z2764,Z6212,Z2764,Z2764⟩⟩,⟨⟨Z289,Z4190,(R Z7626 u64 64),Z289⟩,⟨(R Z1196 u88 88),Z4943,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u104 Z2071 104),Z5499,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R (R (R Z3047 u91 91) u124 124) u127 127),Z6406,(R (R (R Z3047 u91 91) u124 124) u127 127),(R (R (R Z3047 u91 91) u124 124) u127 127)⟩⟩,⟨⟨Z496,Z4384,Z496,Z496⟩,⟨Z1375,Z5067,Z1375,Z1375⟩,⟨(R u109 Z2326 109),(R Z5668 u91 91),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3433,Z6678,Z3433,Z3433⟩⟩,⟨⟨(R Z720 u80 80),Z4600,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u62 (R u29 Z1510 29) 62),(R Z5201 u106 106),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u49 Z2531 49),Z6018,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3756,(R (R Z6943 u16 16) u80 80),Z3756,Z3756⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3763,(R Z6970 u64 64),(R u1 Z4 1)⟩,⟨(R Z747 u16 16),(R Z4656 u106 106),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1532 93),Z5212,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2552 113),(R Z6028 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z159,Z4034,(R (R Z7418 u16 16) u80 80),Z159⟩,⟨Z1003,Z4815,Z1003,Z1003⟩,⟨(R u44 Z1827 44),(R Z5357 u91 91),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R Z2782 u126 126),Z6222,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z294,Z4203,Z7695,Z294⟩,⟨(R u24 Z1202 24),Z4952,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u104 Z2076 104),(R Z5521 u91 91),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u60 Z3054 60),Z6416,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R Z507 u106 106),Z4400,(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1383,Z5075,Z1383,Z1383⟩,⟨(R u62 (R u45 Z2332 45) 62),(R (R Z5688 u91 91) u106 106),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3455,Z6696,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3823,(R Z7127 u64 64),(R u65 Z32 65)⟩,⟨Z883,Z4742,Z883,Z883⟩,⟨(R (R Z1604 u91 91) u127 127),(R Z5248 u91 91),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨(R u49 Z2590 49),Z6078,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z180,(R Z4074 u91 91),(R (R Z7449 u16 16) u80 80),Z180⟩,⟨Z1035,(R Z4844 u91 91),Z1035,Z1035⟩,⟨(R Z1868 u108 108),(R Z5399 u106 106),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2840,Z6288,Z2840,Z2840⟩⟩,⟨⟨(R u103 Z333 103),Z4254,Z7782,(R u103 Z333 103)⟩,⟨(R u24 Z1218 24),Z4975,(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨Z2229,Z5547,Z2229,Z2229⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),Z6510,(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩,⟨⟨Z542,Z4449,Z542,Z542⟩,⟨Z1430,Z5098,Z1430,Z1430⟩,⟨(R u63 (R u45 Z2394 45) 63),(R Z5734 u106 106),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3505,Z6766,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3879,(R (R (R Z7201 u16 16) u64 64) u80 80),(R u65 Z65 65)⟩,⟨Z932,Z4769,Z932,Z932⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5280,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u60 Z2648 60),Z6118,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R u1 Z200 1),Z4128,(R (R (R Z7485 u16 16) u64 64) u80 80),(R u1 Z200 1)⟩,⟨(R u24 Z1107 24),Z4889,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1969,Z5438,Z1969,Z1969⟩,⟨(R Z2888 u88 88),(R (R Z6336 u16 16) u80 80),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R u24 Z365 24),Z4294,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1321,Z5003,Z1321,Z1321⟩,⟨(R u60 (R u44 Z2254 44) 60),Z5598,(R u60 (R u44 Z2254 44) 60),(R u60 (R u44 Z2254 44) 60)⟩,⟨Z3319,Z6560,Z3319,Z3319⟩⟩,⟨⟨Z579,(R Z4500 u91 91),Z579,Z579⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z5132 u91 91),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u49 Z2495 49),Z5803,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3596,Z6800,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3992,Z7323,(R u1 Z102 1)⟩,⟨(R Z986 u91 91),Z4790,(R Z986 u91 91),(R Z986 u91 91)⟩,⟨(R Z1763 u106 106),Z5322,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2688 49),Z6170,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z275,(R Z4161 u106 106),(R Z7560 u64 64),Z275⟩,⟨(R u24 Z1152 24),Z4924,(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨(R u104 (R u103 Z2059 103) 104),Z5468,(R u104 (R u103 Z2059 103) 104),(R u104 (R u103 Z2059 103) 104)⟩,⟨(R (R (R Z2993 u106 106) u124 124) u126 126),Z6380,(R (R (R Z2993 u106 106) u124 124) u126 126),(R (R (R Z2993 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z460,Z4345,Z460,Z460⟩,⟨Z1352,Z5042,Z1352,Z1352⟩,⟨(R u109 Z2314 109),Z5639,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3373,Z6654,Z3373,Z3373⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4562 u106 106),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1499 93),Z5161,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2519 113),Z5988,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3649,(R Z6877 u64 64),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3793,(R (R Z7069 u16 16) u80 80),(R u65 Z20 65)⟩,⟨(R Z772 u80 80),Z4676,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1555 29),Z5217,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2556 113),Z6038,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z164,Z4051,(R (R (R Z7422 u16 16) u64 64) u80 80),Z164⟩,⟨(R u24 Z1007 24),Z4820,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1834,Z5367,Z1834,Z1834⟩,⟨(R Z2786 u126 126),Z6238,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨Z298,Z4216,Z7720,Z298⟩,⟨(R u24 Z1206 24),Z4956,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u109 Z2128 109),(R Z5526 u91 91),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u60 Z3061 60),Z6432,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R Z511 u106 106),Z4404,(R Z511 u106 106),(R Z511 u106 106)⟩,⟨Z1416,(R Z5081 u106 106),Z1416,Z1416⟩,⟨(R u45 Z2336 45),(R Z5698 u91 91),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3462,(R Z6708 u64 64),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3830,Z7168,(R u1 Z37 1)⟩,⟨Z906,Z4751,Z906,Z906⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5253 u91 91),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2604 113),Z6088,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z184,Z4088,(R (R Z7455 u16 16) u80 80),Z184⟩,⟨(R Z1040 u88 88),(R Z4852 u106 106),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1924,Z5418,Z1924,Z1924⟩,⟨(R u24 Z2853 24),(R (R Z6300 u16 16) u80 80),(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨Z340,Z4262,Z7794,Z340⟩,⟨(R u24 Z1222 24),(R Z4984 u106 106),(R u24 Z1222 24),(R u24 Z1222 24)⟩,⟨(R Z2237 u108 108),Z5555,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z6524,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z551,Z4454,Z551,Z551⟩,⟨Z1451,(R Z5108 u106 106),Z1451,Z1451⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z5754 u106 106),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3546,(R (R Z6780 u16 16) u80 80),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3883,Z7242,(R u65 Z69 65)⟩,⟨Z941,Z4773,Z941,Z941⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5294 u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2664,Z6130,Z2664,Z2664⟩⟩,⟨⟨(R u65 Z232 65),Z4136,Z7490,(R u65 Z232 65)⟩,⟨Z1127,Z4907,Z1127,Z1127⟩,⟨(R u104 (R u103 Z2008 103) 104),(R (R Z5447 u91 91) u106 106),(R u104 (R u103 Z2008 103) 104),(R u104 (R u103 Z2008 103) 104)⟩,⟨(R u113 Z2927 113),(R (R Z6344 u16 16) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u104 Z386 104),Z4314,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1328,Z5008,Z1328,Z1328⟩,⟨(R u60 (R u44 Z2258 44) 60),Z5603,(R u60 (R u44 Z2258 44) 60),(R u60 (R u44 Z2258 44) 60)⟩,⟨Z3325,(R Z6568 u64 64),Z3325,Z3325⟩⟩,⟨⟨Z593,Z4516,Z593,Z593⟩,⟨(R u93 Z1487 93),Z5139,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2507 113),(R Z5843 u106 106),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3618,Z6812,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4002 u91 91),(R Z7394 u64 64),(R u65 Z116 65)⟩,⟨Z991,Z4795,Z991,Z991⟩,⟨(R Z1788 u39 39),Z5330,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2734,Z6184,Z2734,Z2734⟩⟩,⟨⟨Z282,Z4168,(R Z7566 u64 64),Z282⟩,⟨(R u24 Z1158 24),Z4928,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u104 (R u103 Z2063 103) 104),Z5476,(R u104 (R u103 Z2063 103) 104),(R u104 (R u103 Z2063 103) 104)⟩,⟨(R (R (R Z2998 u106 106) u124 124) u126 126),Z6388,(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R (R Z2998 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z476,Z4354,Z476,Z476⟩,⟨Z1356,Z5058,Z1356,Z1356⟩,⟨(R u109 Z2318 109),(R Z5657 u91 91),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3384,Z6662,Z3384,Z3384⟩⟩,⟨⟨Z671,Z4571,Z671,Z671⟩,⟨(R u29 Z1503 29),Z5178,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2524 49),Z5996,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3677,(R (R Z6886 u16 16) u80 80),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3810,(R (R Z7076 u16 16) u80 80),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4734,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1565 29),(R Z5228 u106 106),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2576 49),Z6050,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z172,Z4056,(R (R Z7439 u16 16) u80 80),Z172⟩,⟨Z1018,Z4828,Z1018,Z1018⟩,⟨Z1848,Z5376,Z1848,Z1848⟩,⟨(R Z2810 u39 39),Z6256,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z314,(R Z4226 u106 106),(R Z7726 u64 64),Z314⟩,⟨(R u24 Z1210 24),Z4962,(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨(R u44 Z2152 44),Z5533,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u60 (R u44 Z3068 44) 60),Z6440,(R u60 (R u44 Z3068 44) 60),(R u60 (R u44 Z3068 44) 60)⟩⟩,⟨⟨Z522,Z4426,Z522,Z522⟩,⟨(R u60 Z1420 60),Z5089,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 Z2357 109),Z5712,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3488,(R (R Z6733 u16 16) u80 80),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3866,(R (R Z7188 u16 16) u80 80),(R u1 Z41 1)⟩,⟨Z921,Z4755,Z921,Z921⟩,⟨(R Z1654 u88 88),Z5262,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2614 113),Z6096,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z188,Z4100,(R (R Z7476 u16 16) u80 80),Z188⟩,⟨Z1065,(R Z4861 u106 106),Z1065,Z1065⟩,⟨(R Z1946 u40 40),(R Z5424 u106 106),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u104 Z2869 104),(R (R Z6312 u16 16) u80 80),(R u104 Z2869 104),(R u104 Z2869 104)⟩⟩,⟨⟨(R u103 Z344 103),Z4270,Z7840,(R u103 Z344 103)⟩,⟨Z1254,(R Z4991 u91 91),Z1254,Z1254⟩,⟨Z2241,Z5572,Z2241,Z2241⟩,⟨(R (R (R Z3311 u124 124) u126 126) u127 127),Z6536,(R (R (R Z3311 u124 124) u126 126) u127 127),(R (R (R Z3311 u124 124) u126 126) u127 127)⟩⟩,⟨⟨(R Z562 u91 91),(R (R Z4487 u91 91) u106 106),(R Z562 u91 91),(R Z562 u91 91)⟩,⟨(R (R Z1462 u91 91) u124 124),Z5117,(R (R Z1462 u91 91) u124 124),(R (R Z1462 u91 91) u124 124)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z5769 u106 106),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3564,(R (R Z6787 u16 16) u80 80),Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z88,Z3976,(R (R Z7294 u16 16) u80 80),Z88⟩,⟨Z960,Z4779,Z960,Z960⟩,⟨Z1734,Z5313,Z1734,Z1734⟩,⟨(R Z2675 u124 124),Z6146,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z261,(R Z4144 u91 91),(R Z7500 u64 64),Z261⟩,⟨(R Z1142 u88 88),Z4911,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u104 (R u103 Z2013 103) 104),Z5455,(R u104 (R u103 Z2013 103) 104),(R u104 (R u103 Z2013 103) 104)⟩,⟨(R u113 Z2939 113),Z6350,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4322 u91 91),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1335,Z5017,Z1335,Z1335⟩,⟨(R u60 (R u44 Z2262 44) 60),Z5613,(R u60 (R u44 Z2262 44) 60),(R u60 (R u44 Z2262 44) 60)⟩,⟨Z3339,Z6584,Z3339,Z3339⟩⟩,⟨⟨(R Z612 u80 80),(R Z4528 u106 106),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1491 93),Z5144,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2511 113),Z5958,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3633,(R Z6847 u64 64),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4014,(R (R Z7406 u16 16) u80 80),(R u65 Z126 65)⟩,⟨(R u24 Z995 24),Z4802,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u103 Z1808 103),Z5335,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2750,Z6198,Z2750,Z2750⟩⟩,⟨⟨Z286,Z4174,Z7620,Z286⟩,⟨Z1192,Z4933,Z1192,Z1192⟩,⟨(R u104 Z2067 104),(R Z5490 u106 106),(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R u60 Z3009 60),Z6396,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z486,(R Z4376 u91 91),Z486,Z486⟩,⟨Z1368,Z5063,Z1368,Z1368⟩,⟨(R u109 Z2323 109),(R (R Z5665 u91 91) u106 106),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3417,Z6674,Z3417,Z3417⟩⟩,⟨⟨Z714,(R Z4595 u106 106),Z714,Z714⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5194,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u49 Z2528 49),Z6012,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3735,(R (R Z6935 u16 16) u80 80),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3817,(R (R Z7080 u16 16) u80 80),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4738,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5238,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u49 Z2586 49),Z6062,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z176,Z4065,(R (R (R Z7443 u16 16) u64 64) u80 80),Z176⟩,⟨Z1025,(R Z4839 u91 91),Z1025,Z1025⟩,⟨(R u104 Z1856 104),Z5385,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u103 Z2823 103),Z6272,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z329,Z4235,(R Z7758 u64 64),Z329⟩,⟨(R u24 Z1214 24),Z4970,(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨(R u44 Z2197 44),Z5538,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6494,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z531,(R Z4441 u106 106),Z531,Z531⟩,⟨Z1425,Z5093,Z1425,Z1425⟩,⟨Z2382,Z5720,Z2382,Z2382⟩,⟨Z3496,Z6750,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3875,(R (R Z7197 u16 16) u80 80),(R u1 Z45 1)⟩,⟨Z926,(R Z4761 u106 106),Z926,Z926⟩,⟨(R (R Z1658 u80 80) u88 88),Z5271,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨Z2628,Z6108,Z2628,Z2628⟩⟩,⟨⟨Z192,Z4122,(R (R Z7481 u16 16) u80 80),Z192⟩,⟨(R u93 Z1082 93),(R Z4869 u106 106),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u104 Z1962 104),Z5433,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨Z2877,(R (R Z6328 u16 16) u80 80),Z2877,Z2877⟩⟩,⟨⟨Z353,Z4280,Z7849,Z353⟩,⟨(R u93 Z1299 93),(R Z4996 u91 91),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u60 (R u44 Z2250 44) 60),(R (R Z5591 u91 91) u106 106),(R u60 (R u44 Z2250 44) 60),(R u60 (R u44 Z2250 44) 60)⟩,⟨(R (R Z3315 u124 124) u127 127),Z6552,(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩,⟨⟨Z568,(R Z4494 u91 91),Z568,Z568⟩,⟨(R u29 Z1469 29),Z5123,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u104 Z2475 104),Z5779,(R u104 Z2475 104),(R u104 Z2475 104)⟩,⟨Z3575,(R (R Z6791 u16 16) u80 80),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3984,(R (R Z7303 u16 16) u80 80),(R u1 Z92 1)⟩,⟨Z981,Z4786,Z981,Z981⟩,⟨(R Z1759 u106 106),Z5317,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R Z2679 u124 124),Z6156,(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨Z265,Z4152,(R Z7538 u64 64),Z265⟩,⟨(R Z1147 u88 88),Z4917,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u103 Z2023 103),Z5460,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u62 (R u60 Z2958 60) 62),Z6364,(R u62 (R u60 Z2958 60) 62),(R u62 (R u60 Z2958 60) 62)⟩⟩,⟨⟨(R u65 Z446 65),Z4333,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1347,Z5025,Z1347,Z1347⟩,⟨(R u45 Z2303 45),(R Z5632 u106 106),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3355,Z6592,Z3355,Z3355⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4536,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u93 Z1495 93),Z5152,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2515 113),Z5974,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3642,(R Z6855 u64 64),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4029,(R (R Z7412 u16 16) u80 80),(R u65 Z130 65)⟩,⟨Z999,Z4807,Z999,Z999⟩,⟨(R u44 Z1820 44),(R Z5345 u106 106),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2770,Z6214,Z2770,Z2770⟩⟩,⟨⟨Z290,Z4194,(R Z7629 u64 64),Z290⟩,⟨(R Z1197 u88 88),(R Z4945 u106 106),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u104 Z2072 104),Z5510,(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R (R (R Z3048 u91 91) u124 124) u127 127),Z6408,(R (R (R Z3048 u91 91) u124 124) u127 127),(R (R (R Z3048 u91 91) u124 124) u127 127)⟩⟩,⟨⟨Z497,Z4386,Z497,Z497⟩,⟨Z1376,Z5068,Z1376,Z1376⟩,⟨(R u109 Z2328 109),(R (R Z5673 u91 91) u106 106),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3434,Z6680,Z3434,Z3434⟩⟩,⟨⟨(R Z721 u80 80),Z4606,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1527 93),Z5202,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2532 49),Z6020,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3758,(R (R Z6944 u16 16) u80 80),Z3758,Z3758⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3764,(R Z7033 u64 64),(R u1 Z8 1)⟩,⟨(R Z748 u16 16),(R Z4659 u106 106),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1534 93),Z5213,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2553 113),Z6030,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z160,Z4035,(R (R Z7419 u16 16) u80 80),Z160⟩,⟨Z1004,Z4816,Z1004,Z1004⟩,⟨Z1828,(R Z5358 u91 91),Z1828,Z1828⟩,⟨Z2783,Z6224,Z2783,Z2783⟩⟩,⟨⟨Z295,(R Z4206 u91 91),(R Z7696 u64 64),Z295⟩,⟨(R u24 Z1203 24),Z4953,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u104 Z2082 104),(R Z5522 u91 91),(R u104 Z2082 104),(R u104 Z2082 104)⟩,⟨(R u60 (R u44 Z3055 44) 60),Z6426,(R u60 (R u44 Z3055 44) 60),(R u60 (R u44 Z3055 44) 60)⟩⟩,⟨⟨(R Z508 u106 106),Z4401,(R Z508 u106 106),(R Z508 u106 106)⟩,⟨Z1413,(R Z5076 u91 91),Z1413,Z1413⟩,⟨(R u45 Z2333 45),(R (R Z5689 u91 91) u106 106),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3456,(R Z6698 u64 64),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3824,(R Z7136 u64 64),(R u65 Z34 65)⟩,⟨Z894,(R Z4744 u106 106),Z894,Z894⟩,⟨Z1606,(R Z5249 u91 91),Z1606,Z1606⟩,⟨(R u49 Z2591 49),Z6080,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z181,Z4077,(R (R Z7450 u16 16) u80 80),Z181⟩,⟨(R Z1036 u88 88),(R Z4845 u91 91),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5403,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2841,(R (R Z6294 u16 16) u80 80),Z2841,Z2841⟩⟩,⟨⟨Z334,Z4256,(R Z7786 u64 64),Z334⟩,⟨(R u24 Z1219 24),(R Z4979 u91 91),(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨Z2230,(R Z5552 u106 106),Z2230,Z2230⟩,⟨(R u62 (R Z3183 u61 61) 62),Z6512,(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨Z543,Z4450,Z543,Z543⟩,⟨(R u60 Z1431 60),(R Z5103 u91 91),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u45 Z2395 45),Z5738,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3506,Z6770,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3880,Z7206,(R u65 Z66 65)⟩,⟨Z933,Z4770,Z933,Z933⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5281,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2651,Z6120,Z2651,Z2651⟩⟩,⟨⟨(R u65 Z221 65),Z4130,(R (R Z7486 u16 16) u80 80),(R u65 Z221 65)⟩,⟨(R u24 Z1108 24),Z4894,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1975,Z5439,Z1975,Z1975⟩,⟨Z2893,(R (R Z6338 u16 16) u80 80),Z2893,Z2893⟩⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z4296,(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨Z1322,(R Z5005 u106 106),Z1322,Z1322⟩,⟨(R u44 Z2255 44),Z5599,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3320,Z6562,Z3320,Z3320⟩⟩,⟨⟨(R u44 Z580 44),Z4513,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u93 Z1484 93),(R Z5133 u91 91),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u49 Z2498 49),Z5807,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3613,Z6803,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3994,Z7330,(R u1 Z103 1)⟩,⟨(R Z988 u91 91),(R Z4792 u106 106),(R Z988 u91 91),(R Z988 u91 91)⟩,⟨Z1765,Z5323,Z1765,Z1765⟩,⟨(R u113 Z2708 113),(R (R Z6174 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z276,(R Z4162 u106 106),(R Z7563 u64 64),Z276⟩,⟨(R u24 Z1154 24),(R Z4925 u91 91),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u104 (R u103 Z2060 103) 104),Z5469,(R u104 (R u103 Z2060 103) 104),(R u104 (R u103 Z2060 103) 104)⟩,⟨(R (R Z2994 u124 124) u126 126),Z6382,(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨Z471,Z4346,Z471,Z471⟩,⟨Z1353,Z5043,Z1353,Z1353⟩,⟨(R u109 Z2315 109),Z5643,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3375,Z6656,Z3375,Z3375⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4563 u106 106),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1500,(R Z5172 u106 106),Z1500,Z1500⟩,⟨(R u113 Z2521 113),Z5990,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3651,(R Z6880 u64 64),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3794,(R (R Z7071 u16 16) u80 80),(R u65 Z21 65)⟩,⟨(R Z773 u80 80),Z4694,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1556 29),Z5218,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2557 113),(R (R Z6042 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z165,Z4052,(R (R Z7434 u16 16) u80 80),Z165⟩,⟨(R u24 Z1008 24),Z4821,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u44 Z1838 44),Z5368,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2787,Z6242,Z2787,Z2787⟩⟩,⟨⟨Z299,Z4218,Z7721,Z299⟩,⟨(R u24 Z1207 24),Z4957,(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨Z2146,(R Z5527 u91 91),Z2146,Z2146⟩,⟨(R u60 (R u44 Z3062 44) 60),Z6434,(R u60 (R u44 Z3062 44) 60),(R u60 (R u44 Z3062 44) 60)⟩⟩,⟨⟨Z512,Z4406,Z512,Z512⟩,⟨(R u60 Z1417 60),Z5082,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u62 (R u45 Z2337 45) 62),Z5708,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨Z3463,(R Z6710 u64 64),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3854,(R Z7169 u64 64),(R u1 Z38 1)⟩,⟨Z907,Z4752,Z907,Z907⟩,⟨Z1639,(R Z5254 u91 91),Z1639,Z1639⟩,⟨(R u113 Z2605 113),Z6090,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z185,(R Z4094 u106 106),(R (R Z7459 u16 16) u80 80),Z185⟩,⟨(R Z1041 u88 88),Z4854,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1934,Z5420,Z1934,Z1934⟩,⟨(R (R Z2861 u40 40) u64 64),(R (R Z6306 u16 16) u80 80),(R (R Z2861 u40 40) u64 64),(R (R Z2861 u40 40) u64 64)⟩⟩,⟨⟨(R u103 Z341 103),(R Z4265 u91 91),(R Z7795 u64 64),(R u103 Z341 103)⟩,⟨(R u24 Z1223 24),Z4985,(R u24 Z1223 24),(R u24 Z1223 24)⟩,⟨(R Z2238 u108 108),(R Z5566 u106 106),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z6528,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z556,(R Z4470 u91 91),Z556,Z556⟩,⟨Z1453,Z5109,Z1453,Z1453⟩,⟨(R u109 Z2412 109),Z5756,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3547,(R (R Z6782 u16 16) u80 80),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3885,Z7245,(R u65 Z70 65)⟩,⟨Z957,Z4774,Z957,Z957⟩,⟨Z1712,Z5298,Z1712,Z1712⟩,⟨Z2667,Z6132,Z2667,Z2667⟩⟩,⟨⟨Z244,Z4138,Z7495,Z244⟩,⟨Z1138,Z4908,Z1138,Z1138⟩,⟨(R u104 (R u103 Z2009 103) 104),(R Z5448 u91 91),(R u104 (R u103 Z2009 103) 104),(R u104 (R u103 Z2009 103) 104)⟩,⟨(R u113 Z2928 113),(R (R (R Z6345 u16 16) u64 64) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u104 Z392 104),Z4316,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1329,(R Z5014 u106 106),Z1329,Z1329⟩,⟨(R u60 (R u44 Z2259 44) 60),Z5608,(R u60 (R u44 Z2259 44) 60),(R u60 (R u44 Z2259 44) 60)⟩,⟨Z3328,Z6578,Z3328,Z3328⟩⟩,⟨⟨Z594,Z4518,Z594,Z594⟩,⟨(R u93 Z1488 93),(R Z5141 u106 106),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2508 113),Z5853,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3619,Z6815,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4006,(R (R Z7398 u16 16) u80 80),(R u65 Z117 65)⟩,⟨Z992,Z4799,Z992,Z992⟩,⟨Z1789,Z5331,Z1789,Z1789⟩,⟨(R u62 Z2743 62),Z6190,(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨Z283,Z4170,Z7582,Z283⟩,⟨Z1161,(R Z4930 u106 106),Z1161,Z1161⟩,⟨(R u104 (R u103 Z2064 103) 104),Z5477,(R u104 (R u103 Z2064 103) 104),(R u104 (R u103 Z2064 103) 104)⟩,⟨Z2999,Z6390,Z2999,Z2999⟩⟩,⟨⟨Z478,Z4356,Z478,Z478⟩,⟨Z1357,Z5060,Z1357,Z1357⟩,⟨(R u109 Z2320 109),(R Z5658 u91 91),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3385,Z6664,Z3385,Z3385⟩⟩,⟨⟨(R Z694 u16 16),Z4575,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5179,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u49 Z2525 49),Z6006,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3707,(R (R Z6902 u16 16) u80 80),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3811,(R (R Z7077 u16 16) u80 80),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4735,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5229,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u49 Z2577 49),Z6052,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z173,Z4058,(R (R Z7440 u16 16) u80 80),Z173⟩,⟨Z1019,Z4829,Z1019,Z1019⟩,⟨(R u104 Z1850 104),Z5377,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨Z2817,Z6258,Z2817,Z2817⟩⟩,⟨⟨Z321,(R Z4227 u106 106),(R Z7729 u64 64),Z321⟩,⟨(R u24 Z1211 24),(R Z4967 u91 91),(R u24 Z1211 24),(R u24 Z1211 24)⟩,⟨Z2156,(R Z5535 u106 106),Z2156,Z2156⟩,⟨(R u60 (R u44 Z3072 44) 60),Z6444,(R u60 (R u44 Z3072 44) 60),(R u60 (R u44 Z3072 44) 60)⟩⟩,⟨⟨Z524,Z4430,Z524,Z524⟩,⟨(R u60 Z1422 60),(R Z5090 u91 91),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u109 Z2359 109),Z5713,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3489,Z6739,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3868,(R (R Z7189 u16 16) u80 80),(R u1 Z42 1)⟩,⟨Z922,(R Z4756 u91 91),Z922,Z922⟩,⟨(R Z1655 u80 80),Z5263,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2615 113),(R Z6098 u64 64),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z189,Z4102,(R (R Z7477 u16 16) u80 80),Z189⟩,⟨(R u93 Z1070 93),Z4862,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1947 u40 40),Z5425,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨Z2871,(R (R Z6314 u16 16) u80 80),Z2871,Z2871⟩⟩,⟨⟨(R u103 Z345 103),Z4272,(R Z7842 u64 64),(R u103 Z345 103)⟩,⟨(R u29 Z1255 29),(R Z4992 u91 91),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u44 Z2243 44),Z5573,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R (R (R Z3312 u124 124) u126 126) u127 127),Z6546,(R (R (R Z3312 u124 124) u126 126) u127 127),(R (R (R Z3312 u124 124) u126 126) u127 127)⟩⟩,⟨⟨(R Z563 u91 91),(R Z4490 u91 91),(R Z563 u91 91),(R Z563 u91 91)⟩,⟨(R (R Z1463 u91 91) u124 124),(R Z5120 u106 106),(R (R Z1463 u91 91) u124 124),(R (R Z1463 u91 91) u124 124)⟩,⟨Z2435,(R Z5770 u106 106),Z2435,Z2435⟩,⟨Z3566,(R (R Z6788 u16 16) u80 80),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3978,(R (R Z7297 u16 16) u80 80),(R u1 Z89 1)⟩,⟨Z968,Z4780,Z968,Z968⟩,⟨Z1735,Z5314,Z1735,Z1735⟩,⟨(R Z2676 u124 124),Z6148,(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨Z262,Z4146,Z7516,Z262⟩,⟨(R Z1143 u88 88),Z4912,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u103 Z2016 103),(R Z5457 u106 106),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2942,Z6352,Z2942,Z2942⟩⟩,⟨⟨(R u65 Z434 65),(R Z4324 u91 91),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1336,(R Z5022 u106 106),Z1336,Z1336⟩,⟨(R u44 Z2264 44),(R Z5618 u106 106),(R u44 Z2264 44),(R u44 Z2264 44)⟩,⟨Z3351,Z6586,Z3351,Z3351⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4529,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u93 Z1492 93),Z5148,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2512 113),Z5962,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3635,Z6851,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4016,(R (R Z7408 u16 16) u80 80),(R u65 Z127 65)⟩,⟨(R u24 Z996 24),Z4803,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R u103 Z1809 103),Z5336,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u62 Z2754 62),Z6200,(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z287,Z4175,(R Z7622 u64 64),Z287⟩,⟨Z1193,(R Z4940 u91 91),Z1193,Z1193⟩,⟨(R u104 Z2068 104),Z5494,(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨(R u63 Z3018 63),(R Z6398 u64 64),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨Z488,Z4378,Z488,Z488⟩,⟨Z1369,Z5064,Z1369,Z1369⟩,⟨(R u109 Z2324 109),(R Z5666 u91 91),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3424,Z6676,Z3424,Z3424⟩⟩,⟨⟨(R Z718 u80 80),(R Z4596 u106 106),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1508 29),Z5195,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2529 49),Z6014,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3738,(R (R Z6937 u16 16) u80 80),Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3818,(R (R (R Z7081 u16 16) u64 64) u80 80),(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4739 u91 91),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1581 93),(R Z5240 u106 106),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2587 49),Z6064,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z177,Z4066,(R (R Z7444 u16 16) u80 80),Z177⟩,⟨Z1029,(R Z4840 u91 91),Z1029,Z1029⟩,⟨(R u104 Z1857 104),Z5386,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u103 Z2829 103),Z6280,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u103 Z330 103),Z4236,(R Z7762 u64 64),(R u103 Z330 103)⟩,⟨(R u24 Z1215 24),(R Z4972 u106 106),(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨(R u44 Z2198 44),Z5542,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R (R u62 (R Z3179 u61 61) 62) u64 64),Z6496,(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩⟩,⟨⟨Z534,(R Z4442 u106 106),Z534,Z534⟩,⟨(R u60 Z1426 60),(R Z5095 u106 106),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 Z2383 45),Z5721,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3498,Z6751,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3876,(R (R Z7198 u16 16) u80 80),(R u65 Z62 65)⟩,⟨Z927,Z4763,Z927,Z927⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5272,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u60 Z2645 60),(R (R Z6110 u16 16) u80 80),(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨Z193,Z4123,(R (R (R Z7482 u16 16) u64 64) u80 80),Z193⟩,⟨(R u93 Z1083 93),Z4872,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u104 Z1963 104),Z5434,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u104 Z2878 104),(R (R Z6330 u16 16) u80 80),(R u104 Z2878 104),(R u104 Z2878 104)⟩⟩,⟨⟨Z354,(R Z4286 u106 106),(R Z7850 u64 64),Z354⟩,⟨(R Z1304 u91 91),(R Z4997 u91 91),(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R u44 Z2251 44),(R Z5592 u91 91),(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨(R (R Z3316 u124 124) u126 126),Z6554,(R (R Z3316 u124 124) u126 126),(R (R Z3316 u124 124) u126 126)⟩⟩,⟨⟨(R u44 Z569 44),(R Z4495 u91 91),(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R u29 Z1471 29),(R Z5127 u91 91),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R (R Z2484 u80 80) u108 108),(R Z5796 u106 106),(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,⟨Z3589,(R (R (R Z6792 u16 16) u64 64) u80 80),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3986,(R (R Z7305 u16 16) u80 80),(R u1 Z99 1)⟩,⟨(R Z983 u91 91),(R Z4787 u91 91),(R Z983 u91 91),(R Z983 u91 91)⟩,⟨(R Z1760 u106 106),Z5318,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R Z2680 u124 124),Z6158,(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨Z267,Z4154,Z7554,Z267⟩,⟨Z1148,Z4921,Z1148,Z1148⟩,⟨(R u103 Z2029 103),Z5464,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u62 (R u60 Z2959 60) 62),Z6366,(R u62 (R u60 Z2959 60) 62),(R u62 (R u60 Z2959 60) 62)⟩⟩,⟨⟨(R u65 Z447 65),Z4334,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1348,(R Z5036 u106 106),Z1348,Z1348⟩,⟨(R u45 Z2305 45),(R Z5633 u106 106),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3357,Z6594,Z3357,Z3357⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z4538,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u93 Z1496 93),Z5153,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2516 113),Z5976,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3644,Z6869,Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z139,Z4030,(R (R Z7413 u16 16) u80 80),Z139⟩,⟨(R u24 Z1000 24),Z4808,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1821,Z5347,Z1821,Z1821⟩,⟨Z2773,Z6216,Z2773,Z2773⟩⟩,⟨⟨Z291,Z4198,Z7630,Z291⟩,⟨(R Z1198 u88 88),Z4946,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u104 Z2073 104),(R Z5514 u106 106),(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R (R Z3049 u91 91) u124 124),Z6410,(R (R Z3049 u91 91) u124 124),(R (R Z3049 u91 91) u124 124)⟩⟩,⟨⟨Z499,Z4388,Z499,Z499⟩,⟨Z1380,Z5069,Z1380,Z1380⟩,⟨Z2329,(R Z5674 u91 91),Z2329,Z2329⟩,⟨Z3451,Z6690,Z3451,Z3451⟩⟩,⟨⟨Z722,(R Z4651 u106 106),Z722,Z722⟩,⟨(R u93 Z1528 93),Z5203,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2549 113),Z6022,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3759,(R (R (R Z6945 u16 16) u64 64) u80 80),Z3759,Z3759⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3765,(R (R Z7053 u16 16) u80 80),(R u1 Z18 1)⟩,⟨Z750,(R Z4660 u106 106),Z750,Z750⟩,⟨Z1553,(R Z5215 u106 106),Z1553,Z1553⟩,⟨(R u113 Z2554 113),Z6034,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z162,Z4036,(R (R Z7420 u16 16) u80 80),Z162⟩,⟨Z1005,Z4817,Z1005,Z1005⟩,⟨(R u44 Z1832 44),(R Z5359 u91 91),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R Z2784 u126 126),(R (R Z6234 u16 16) u80 80),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨Z296,Z4210,Z7699,Z296⟩,⟨(R u24 Z1204 24),(R Z4954 u91 91),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R u109 Z2121 109),(R Z5523 u91 91),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u60 Z3056 60),Z6428,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R Z509 u106 106),Z4402,(R Z509 u106 106),(R Z509 u106 106)⟩,⟨Z1414,Z5078,Z1414,Z1414⟩,⟨(R u45 Z2334 45),(R Z5693 u91 91),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3458,Z6704,Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z35,Z3825,(R Z7144 u64 64),Z35⟩,⟨Z904,Z4746,Z904,Z904⟩,⟨(R u24 Z1611 24),(R (R Z5251 u91 91) u106 106),(R u24 Z1611 24),(R u24 Z1611 24)⟩,⟨(R u113 Z2602 113),Z6082,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z182,Z4078,(R (R Z7451 u16 16) u80 80),Z182⟩,⟨(R Z1037 u88 88),Z4849,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5404,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u24 Z2844 24),(R (R Z6296 u16 16) u80 80),(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨(R u103 Z335 103),Z4258,(R Z7790 u64 64),(R u103 Z335 103)⟩,⟨(R u24 Z1220 24),Z4980,(R u24 Z1220 24),(R u24 Z1220 24)⟩,⟨Z2235,Z5553,Z2235,Z2235⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z6518,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z545,Z4451,Z545,Z545⟩,⟨(R u60 Z1432 60),Z5104,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z5739,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3525,(R Z6778 u64 64),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3881,Z7238,(R u65 Z67 65)⟩,⟨Z934,Z4771,Z934,Z934⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5292 u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2660,Z6126,Z2660,Z2660⟩⟩,⟨⟨(R u65 Z226 65),Z4132,(R (R (R Z7487 u16 16) u64 64) u80 80),(R u65 Z226 65)⟩,⟨(R u24 Z1111 24),Z4904,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u104 (R u103 Z2004 103) 104),(R Z5444 u91 91),(R u104 (R u103 Z2004 103) 104),(R u104 (R u103 Z2004 103) 104)⟩,⟨(R u49 Z2895 49),(R (R Z6340 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z380,Z4298,Z380,Z380⟩,⟨Z1323,Z5006,Z1323,Z1323⟩,⟨(R u60 (R u44 Z2256 44) 60),(R Z5601 u106 106),(R u60 (R u44 Z2256 44) 60),(R u60 (R u44 Z2256 44) 60)⟩,⟨Z3321,Z6564,Z3321,Z3321⟩⟩,⟨⟨(R u44 Z585 44),Z4514,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u93 Z1485 93),(R Z5134 u91 91),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2505 49),(R Z5838 u106 106),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3614,(R Z6805 u64 64),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3996,(R Z7331 u64 64),(R u1 Z104 1)⟩,⟨Z989,Z4793,Z989,Z989⟩,⟨(R Z1786 u39 39),Z5327,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2714 113),Z6178,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z277,(R Z4164 u106 106),Z7564,Z277⟩,⟨(R u24 Z1155 24),Z4926,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u104 (R u103 Z2061 103) 104),(R Z5474 u106 106),(R u104 (R u103 Z2061 103) 104),(R u104 (R u103 Z2061 103) 104)⟩,⟨(R (R (R Z2995 u106 106) u124 124) u126 126),Z6384,(R (R (R Z2995 u106 106) u124 124) u126 126),(R (R (R Z2995 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z472,Z4349,Z472,Z472⟩,⟨Z1354,Z5047,Z1354,Z1354⟩,⟨(R u109 Z2316 109),(R Z5653 u91 91),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3378,Z6658,Z3378,Z3378⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4564 u106 106),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1501 29),(R Z5173 u106 106),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2522,Z5992,Z2522,Z2522⟩,⟨Z3671,(R Z6882 u64 64),Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3799,(R (R Z7072 u16 16) u80 80),(R u65 Z22 65)⟩,⟨(R Z774 u80 80),Z4696,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u63 (R u29 Z1557 29) 63),(R Z5223 u91 91),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u113 Z2558 113),(R (R Z6044 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z166,Z4054,(R (R Z7435 u16 16) u80 80),Z166⟩,⟨Z1009,Z4822,Z1009,Z1009⟩,⟨(R u104 Z1845 104),Z5373,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u63 Z2796 63),Z6252,(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨Z300,Z4219,(R Z7722 u64 64),Z300⟩,⟨(R u24 Z1208 24),Z4960,(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨(R u44 Z2150 44),(R Z5528 u91 91),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u60 (R u44 Z3066 44) 60),Z6436,(R u60 (R u44 Z3066 44) 60),(R u60 (R u44 Z3066 44) 60)⟩⟩,⟨⟨Z518,Z4408,Z518,Z518⟩,⟨Z1418,Z5083,Z1418,Z1418⟩,⟨(R u45 Z2338 45),(R Z5710 u106 106),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3465,(R Z6712 u64 64),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3860,(R Z7172 u64 64),(R u1 Z39 1)⟩,⟨Z908,Z4753,Z908,Z908⟩,⟨Z1645,Z5258,Z1645,Z1645⟩,⟨(R u113 Z2612 113),Z6092,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z186,(R Z4095 u106 106),(R (R (R Z7460 u16 16) u64 64) u80 80),Z186⟩,⟨Z1042,Z4855,Z1042,Z1042⟩,⟨Z1943,Z5421,Z1943,Z1943⟩,⟨Z2867,(R (R Z6308 u16 16) u80 80),Z2867,Z2867⟩⟩,⟨⟨(R u103 Z342 103),(R Z4266 u91 91),(R Z7796 u64 64),(R u103 Z342 103)⟩,⟨(R u24 Z1224 24),Z4986,(R u24 Z1224 24),(R u24 Z1224 24)⟩,⟨(R Z2239 u108 108),(R Z5567 u106 106),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u63 (R Z3237 u61 61) 63),(R Z6532 u64 64),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨(R Z559 u91 91),(R Z4476 u91 91),(R Z559 u91 91),(R Z559 u91 91)⟩,⟨Z1456,Z5110,Z1456,Z1456⟩,⟨(R u109 (R u103 Z2419 103) 109),Z5757,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3550,(R (R Z6783 u16 16) u80 80),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3886,(R Z7264 u64 64),(R u65 Z71 65)⟩,⟨Z958,Z4775,Z958,Z958⟩,⟨Z1723,Z5299,Z1723,Z1723⟩,⟨Z2670,Z6134,Z2670,Z2670⟩⟩,⟨⟨Z247,Z4140,Z7497,Z247⟩,⟨Z1140,(R Z4909 u91 91),Z1140,Z1140⟩,⟨(R u104 (R u103 Z2010 103) 104),(R Z5449 u91 91),(R u104 (R u103 Z2010 103) 104),(R u104 (R u103 Z2010 103) 104)⟩,⟨(R u113 Z2933 113),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4318,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1330,Z5015,Z1330,Z1330⟩,⟨(R u44 Z2260 44),(R Z5610 u106 106),(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨Z3333,Z6580,Z3333,Z3333⟩⟩,⟨⟨Z599,(R Z4526 u106 106),Z599,Z599⟩,⟨(R u93 Z1489 93),Z5142,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2509 113),Z5954,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3620,(R Z6817 u64 64),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4010,(R (R Z7401 u16 16) u80 80),(R u65 Z118 65)⟩,⟨Z993,Z4800,Z993,Z993⟩,⟨(R Z1791 u39 39),(R Z5333 u106 106),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u62 Z2748 62),Z6194,(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨Z284,Z4171,(R Z7587 u64 64),Z284⟩,⟨Z1167,Z4931,Z1167,Z1167⟩,⟨(R u104 (R u103 Z2065 103) 104),(R Z5488 u106 106),(R u104 (R u103 Z2065 103) 104),(R u104 (R u103 Z2065 103) 104)⟩,⟨(R u63 (R u60 Z3005 60) 63),Z6392,(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨Z480,Z4370,Z480,Z480⟩,⟨Z1358,(R Z5061 u91 91),Z1358,Z1358⟩,⟨(R u109 Z2321 109),(R Z5659 u91 91),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3395,Z6666,Z3395,Z3395⟩⟩,⟨⟨(R Z695 u16 16),Z4576,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1505 29),Z5183,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2526 49),Z6008,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3726,(R (R Z6932 u16 16) u80 80),Z3726,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3813,(R (R Z7078 u16 16) u80 80),(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4736,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1567 29),Z5230,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2578 49),Z6058,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z174,Z4060,(R (R Z7441 u16 16) u80 80),Z174⟩,⟨Z1023,(R Z4831 u106 106),Z1023,Z1023⟩,⟨(R u104 Z1851 104),Z5378,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u103 Z2819 103),Z6260,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R Z323 u39 39),Z4232,Z7730,(R Z323 u39 39)⟩,⟨(R u24 Z1212 24),Z4968,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z2161,Z5536,Z2161,Z2161⟩,⟨(R (R u60 Z3074 60) u64 64),(R Z6446 u64 64),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨Z525,Z4432,Z525,Z525⟩,⟨(R u60 Z1423 60),Z5091,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u109 Z2364 109),(R Z5718 u106 106),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3491,(R Z6747 u64 64),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3873,(R (R Z7192 u16 16) u80 80),(R u1 Z43 1)⟩,⟨Z923,Z4758,Z923,Z923⟩,⟨(R (R Z1656 u80 80) u88 88),Z5268,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2616 113),Z6102,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z190,Z4103,(R (R (R Z7478 u16 16) u64 64) u80 80),Z190⟩,⟨(R u93 Z1076 93),Z4863,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1948 u40 40),Z5426,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u104 Z2872 104),(R (R Z6316 u16 16) u80 80),(R u104 Z2872 104),(R u104 Z2872 104)⟩⟩,⟨⟨(R u103 Z346 103),Z4276,(R Z7845 u64 64),(R u103 Z346 103)⟩,⟨(R u93 Z1286 93),(R Z4993 u91 91),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u60 (R u44 Z2245 44) 60),Z5577,(R u60 (R u44 Z2245 44) 60),(R u60 (R u44 Z2245 44) 60)⟩,⟨(R (R (R Z3313 u124 124) u126 126) u127 127),Z6548,(R (R (R Z3313 u124 124) u126 126) u127 127),(R (R (R Z3313 u124 124) u126 126) u127 127)⟩⟩,⟨⟨Z565,(R Z4492 u91 91),Z565,Z565⟩,⟨(R (R Z1464 u91 91) u124 124),Z5121,(R (R Z1464 u91 91) u124 124),(R (R Z1464 u91 91) u124 124)⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),Z5774,(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,⟨Z3572,(R (R Z6789 u16 16) u80 80),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3980,(R (R Z7298 u16 16) u80 80),(R u1 Z90 1)⟩,⟨Z969,Z4784,Z969,Z969⟩,⟨Z1736,(R Z5315 u91 91),Z1736,Z1736⟩,⟨Z2677,Z6150,Z2677,Z2677⟩⟩,⟨⟨Z263,Z4150,Z7519,Z263⟩,⟨(R Z1144 u88 88),Z4915,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u103 Z2021 103),Z5458,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2946,Z6358,Z2946,Z2946⟩⟩,⟨⟨(R u65 Z440 65),Z4326,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1344,Z5023,Z1344,Z1344⟩,⟨(R u45 Z2297 45),Z5619,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3352,Z6588,Z3352,Z3352⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4534,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u93 Z1493 93),(R Z5150 u106 106),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2513 113),(R (R Z5970 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3639,Z6852,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4022 u106 106),(R (R Z7409 u16 16) u80 80),(R u65 Z128 65)⟩,⟨Z997,Z4804,Z997,Z997⟩,⟨Z1815,(R Z5340 u91 91),Z1815,Z1815⟩,⟨Z2757,Z6210,Z2757,Z2757⟩⟩,⟨⟨Z288,Z4176,Z7623,Z288⟩,⟨(R Z1195 u88 88),Z4942,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u104 Z2069 104),Z5495,(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨(R (R Z3046 u124 124) u127 127),(R Z6400 u64 64),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z491,Z4382,Z491,Z491⟩,⟨Z1370,(R Z5066 u106 106),Z1370,Z1370⟩,⟨(R u109 Z2325 109),(R Z5667 u91 91),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3427,Z6677,Z3427,Z3427⟩⟩,⟨⟨(R Z719 u80 80),Z4598,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5198,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u49 Z2530 49),Z6016,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3741,(R (R Z6941 u16 16) u80 80),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3820,(R Z7094 u64 64),(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4740,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1582 93),Z5241,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2588 49),Z6066,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z178,Z4068,(R (R Z7447 u16 16) u80 80),Z178⟩,⟨Z1030,(R (R Z4842 u91 91) u106 106),Z1030,Z1030⟩,⟨Z1860,(R Z5397 u106 106),Z1860,Z1860⟩,⟨(R u103 Z2832 103),Z6282,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z331,Z4239,(R Z7765 u64 64),Z331⟩,⟨(R u24 Z1216 24),Z4973,(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨(R u44 Z2199 44),(R Z5544 u106 106),(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),Z6498,(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩,⟨⟨Z536,(R Z4444 u106 106),Z536,Z536⟩,⟨(R u60 Z1428 60),Z5096,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u63 (R u45 Z2385 45) 63),(R Z5732 u106 106),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3500,(R Z6763 u64 64),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3877,(R (R Z7199 u16 16) u80 80),(R u65 Z63 65)⟩,⟨Z930,Z4764,Z930,Z930⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5273,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u60 Z2646 60),(R (R Z6112 u16 16) u80 80),(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨Z194,Z4124,(R (R Z7483 u16 16) u80 80),Z194⟩,⟨Z1095,(R Z4884 u106 106),Z1095,Z1095⟩,⟨(R u104 Z1965 104),(R Z5436 u106 106),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u104 Z2880 104),(R (R Z6332 u16 16) u80 80),(R u104 Z2880 104),(R u104 Z2880 104)⟩⟩,⟨⟨(R u24 Z356 24),(R Z4288 u106 106),(R Z7851 u64 64),(R u24 Z356 24)⟩,⟨Z1307,(R Z4998 u91 91),Z1307,Z1307⟩,⟨(R u60 (R u44 Z2252 44) 60),(R Z5593 u91 91),(R u60 (R u44 Z2252 44) 60),(R u60 (R u44 Z2252 44) 60)⟩,⟨Z3317,Z6556,Z3317,Z3317⟩⟩,⟨⟨Z573,(R Z4496 u91 91),Z573,Z573⟩,⟨(R u29 Z1473 29),(R Z5128 u91 91),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u49 Z2490 49),(R Z5797 u106 106),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3591,Z6793,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3988,(R (R (R Z7306 u16 16) u64 64) u80 80),(R u1 Z100 1)⟩,⟨(R Z984 u91 91),Z4788,(R Z984 u91 91),(R Z984 u91 91)⟩,⟨Z1761,(R Z5320 u106 106),Z1761,Z1761⟩,⟨Z2681,Z6162,Z2681,Z2681⟩⟩,⟨⟨Z268,Z4155,(R Z7556 u64 64),Z268⟩,⟨(R u24 Z1149 24),Z4922,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨(R u104 (R u103 Z2057 103) 104),(R Z5466 u106 106),(R u104 (R u103 Z2057 103) 104),(R u104 (R u103 Z2057 103) 104)⟩,⟨(R u60 Z2962 60),Z6368,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z455,Z4336,Z455,Z455⟩,⟨Z1349,(R Z5037 u106 106),Z1349,Z1349⟩,⟨(R (R u45 Z2312 45) u61 61),(R Z5634 u106 106),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3359,Z6596,Z3359,Z3359⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4555,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1497 93),Z5159,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2517 113),Z5978,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3645,Z6871,Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z141,Z4031,(R (R Z7414 u16 16) u80 80),Z141⟩,⟨(R u24 Z1001 24),Z4809,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1822,(R Z5353 u91 91),Z1822,Z1822⟩,⟨Z2776,Z6218,Z2776,Z2776⟩⟩,⟨⟨Z292,Z4200,(R Z7631 u64 64),Z292⟩,⟨(R Z1199 u88 88),Z4947,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u104 Z2074 104),Z5515,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R (R (R Z3050 u91 91) u124 124) u127 127),Z6412,(R (R (R Z3050 u91 91) u124 124) u127 127),(R (R (R Z3050 u91 91) u124 124) u127 127)⟩⟩,⟨⟨Z502,(R Z4396 u106 106),Z502,Z502⟩,⟨Z1381,Z5073,Z1381,Z1381⟩,⟨(R u45 Z2330 45),(R Z5675 u91 91),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3452,Z6692,Z3452,Z3452⟩⟩,⟨⟨Z724,(R Z4652 u106 106),Z724,Z724⟩,⟨(R u93 Z1529 93),Z5204,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2550 113),Z6024,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3761,Z6956,Z3761,Z3761⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35991 ok35991)
