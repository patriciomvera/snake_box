import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1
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
private def s33888 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375425) (lf 107764488110136) (lf 57349)) (node (lf 15772000427) (lf 1135019264605519939) (lf 15772000427) (lf 15772000427)) (node (lf 110514274869385) (lf 7822239241346715402292) (lf 110514274869385) (lf 110514274869385)) (node (lf 6912794663) (lf 8560117987306438590472) (lf 6912794663) (lf 6912794663))) (node (node (lf 40134926082057) (lf 3408241) (lf 1153035866970128452) (lf 40134926082057)) (node (lf 134702322573461) (lf 1080959575597105176) (lf 134702322573461) (lf 134702322573461)) (node (lf 44535523156041) (lf 16845438984) (lf 44535523156041) (lf 44535523156041)) (node (lf 132507057627309) (lf 90169483231246) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1220629) (lf 12214362166) (lf 1220629) (lf 1220629)) (node (lf 106115288719529) (lf 112161863598126) (lf 106115288719529) (lf 106115288719529)) (node (lf 12618104419007622332438) (lf 1130531060959739942) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 8389566549) (lf 10066591766) (lf 8389566549) (lf 8389566549))) (node (node (lf 125905692598437) (lf 864790088998453300) (lf 125905692598437) (lf 125905692598437)) (node (lf 106115624304824) (lf 6715425583125804515368) (lf 106115624304824) (lf 106115624304824)) (node (lf 778327) (lf 6051171642093026263048) (lf 778327) (lf 778327)) (node (lf 141304224686273) (lf 1098987168514752544) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 1597587) (lf 3424585) (lf 129755660517446) (lf 1597587)) (node (lf 130304812884133) (lf 1135023662652096579) (lf 130304812884133) (lf 130304812884133)) (node (lf 8560226109437932765320) (lf 7379562420672666271798) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7584161833) (lf 8560226073697495678984) (lf 7584161833) (lf 7584161833))) (node (node (lf 909820592747806859) (lf 3416479) (lf 1153052359779008582) (lf 909820592747806859)) (node (lf 65424767508519) (lf 900825483422728216) (lf 65424767508519) (lf 65424767508519)) (node (lf 62128917192777) (lf 1130537656284774412) (lf 62128917192777) (lf 62128917192777)) (node (lf 7449960527) (lf 135249460641806) (lf 7449960527) (lf 7449960527))) (node (node (lf 10256777044238822162438) (lf 15033720928) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 11584834534455200006170) (lf 138550545711156) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 15101255881) (lf 2097403) (lf 15101255881) (lf 15101255881)) (node (lf 9298262528114529304756) (lf 7674674279463350894614) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 100617059377319) (lf 1008905283517022260) (lf 100617059377319) (lf 100617059377319)) (node (lf 97926681115943860034904130) (lf 8265042157312772997160) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1153045214564942032) (lf 6124994647185017716744) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3449251) (lf 91270471270436) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13221601413) (lf 3424597) (lf 17181802604) (lf 13221601413)) (node (lf 105015105872015) (lf 12080021528) (lf 105015105872015) (lf 105015105872015)) (node (lf 100344827939109294114897932) (lf 7896125303430559924288) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7449976939) (lf 8707502790911056789516) (lf 7449976939) (lf 7449976939))) (node (node (lf 5301723143) (lf 107213926793240) (lf 1153056760509939822) (lf 5301723143)) (node (lf 135802102669463) (lf 1008922871206674456) (lf 135802102669463) (lf 135802102669463)) (node (lf 16309199059) (lf 1130538756333289492) (lf 16309199059) (lf 16309199059)) (node (lf 62129722695761) (lf 82473304375316) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 31337759285257) (lf 900812289282998307) (lf 31337759285257) (lf 31337759285257)) (node (lf 4094074925) (lf 131954281152576) (lf 4094074925) (lf 4094074925)) (node (lf 1827037) (lf 1130534361507938372) (lf 1827037) (lf 1827037)) (node (lf 1112522164304265398) (lf 1153051257046138902) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 22542605918217) (lf 900827140743299136) (lf 22542605918217) (lf 22542605918217)) (node (lf 98531217821735768226848834) (lf 7379508371979579588652) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1990819) (lf 936823494652723208) (lf 1990819) (lf 1990819)) (node (lf 3424537) (lf 1153029267752779812) (lf 3424537) (lf 3424537)))) (node (node (node (lf 11208302727) (lf 3440993) (lf 8707800052675719594040) (lf 11208302727)) (node (lf 16308936883) (lf 810742494416699416) (lf 16308936883) (lf 16308936883)) (node (lf 8707800064226900869260) (lf 8265105227498765598796) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 68726792233005) (lf 1153035863212032012) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 5436088333) (lf 131948912074776) (lf 5436088333) (lf 5436088333)) (node (lf 4362543159) (lf 95669054717996) (lf 4362543159) (lf 4362543159)) (node (lf 14295916693) (lf 138001863180320) (lf 14295916693) (lf 14295916693)) (node (lf 1085498367919587536) (lf 134150351650836) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 53330676293657) (lf 900827139401121836) (lf 53330676293657) (lf 53330676293657)) (node (lf 532543) (lf 14362001486) (lf 532543) (lf 532543)) (node (lf 8389369933) (lf 1130534363923857512) (lf 8389369933) (lf 8389369933)) (node (lf 1711436585663037500) (lf 16509747232) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 128104447402121) (lf 954873077803057219) (lf 128104447402121) (lf 128104447402121)) (node (lf 57729259987013) (lf 7896026214343152943150) (lf 57729259987013) (lf 57729259987013)) (node (lf 16443613413) (lf 8560036922513145774088) (lf 16443613413) (lf 16443613413)) (node (lf 3440941) (lf 17181229094) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 1138821) (lf 3506497) (lf 129754720993336) (lf 1138821)) (node (lf 1417261) (lf 123151745400899) (lf 1417261) (lf 1417261)) (node (lf 15638012103) (lf 7822284277342989189172) (lf 15638012103) (lf 15638012103)) (node (lf 15638257831) (lf 1153022668803866632) (lf 15638257831) (lf 15638257831))) (node (node (lf 92368171745412) (lf 3506545) (lf 1153051260133146692) (lf 92368171745412)) (node (lf 101716973625493) (lf 900818886352863256) (lf 101716973625493) (lf 101716973625493)) (node (lf 53331750412361) (lf 891787497707888648) (lf 53331750412361) (lf 53331750412361)) (node (lf 139104127393965) (lf 91268994875406) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 12147925139) (lf 13087801408) (lf 12147925139) (lf 12147925139)) (node (lf 101717040857256) (lf 123156980039726) (lf 101717040857256) (lf 101717040857256)) (node (lf 14430134423) (lf 1130538757541249062) (lf 14430134423) (lf 14430134423)) (node (lf 68727329169461) (lf 1098960780235374614) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 125906229502117) (lf 900827139937992756) (lf 125906229502117) (lf 125906229502117)) (node (lf 140750441922744) (lf 8264952085320225423400) (lf 140750441922744) (lf 140750441922744)) (node (lf 1843297) (lf 8559928836122088685576) (lf 1843297) (lf 1843297)) (node (lf 141304157569216) (lf 1062963868517138464) (lf 141304157569216) (lf 141304157569216)))) (node (node (node (lf 4630585349) (lf 3391821) (lf 129756331606096) (lf 4630585349)) (node (lf 1062944631225090188) (lf 1135024762163740739) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 13758980235) (lf 8855337975369133785142) (lf 13758980235) (lf 13758980235)) (node (lf 132506789404873) (lf 9076734907762302648328) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 5167751181) (lf 3539325) (lf 8781695128555888640080) (lf 5167751181)) (node (lf 93696104730989123407855654) (lf 1135012667535654936) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 101553901350691461298487368) (lf 16845488142) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 132507192090799) (lf 8781478919489890746382) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 117657878806662) (lf 16107044931) (lf 117657878806662) (lf 117657878806662)) (node (lf 2056381) (lf 12214452278) (lf 2056381) (lf 2056381)) (node (lf 14363033800) (lf 1130531062167699512) (lf 14363033800) (lf 14363033800)) (node (lf 974951) (lf 8560172038198548529174) (lf 974951) (lf 974951))) (node (node (lf 127005875314855) (lf 1135006070465912884) (lf 127005875314855) (lf 127005875314855)) (node (lf 97926681115943859833552900) (lf 7896125290236420390952) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1925349) (lf 7305586267904576503816) (lf 1925349) (lf 1925349)) (node (lf 3178761) (lf 8707610890496253411364) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1105927) (lf 3408215) (lf 17181884534) (lf 1105927)) (node (lf 1071961176664260774) (lf 13690830872) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 130305886871749) (lf 1080969471202017344) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040943819) (lf 1062926485121400844) (lf 16040943819) (lf 16040943819))) (node (node (lf 95667109314694) (lf 107214597963800) (lf 95667109314694) (lf 95667109314694)) (node (lf 9076653869361651925158) (lf 95668786282536) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16309182611) (lf 1130504671606538262) (lf 16309182611) (lf 16309182611)) (node (lf 132507192107241) (lf 9932374036) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10330428896601853558792) (lf 954855490918711336) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12953559213) (lf 116561655005256) (lf 12953559213) (lf 12953559213)) (node (lf 1827019) (lf 140754334285892) (lf 1827019) (lf 1827019)) (node (lf 7986913337) (lf 11140382752) (lf 7986913337) (lf 7986913337))) (node (node (lf 57727112241161) (lf 954868679756480547) (lf 57727112241161) (lf 57727112241161)) (node (lf 98531217821735768159698950) (lf 9297969755648862617644) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7852597349) (lf 140746615422984) (lf 7852597349) (lf 7852597349)) (node (lf 3227941) (lf 8707908128071660404772) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13355835527) (lf 3539297) (lf 1153035866164822072) (lf 13355835527)) (node (lf 8929043885775664726162) (lf 918828887084204056) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 44535523139655) (lf 9298167931624653324364) (lf 44535523139655) (lf 44535523139655)) (node (lf 110016824881924623227781164) (lf 6789077437138304417806) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 1225023080049508360) (lf 11275624488) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 35737953542185) (lf 109962706092076) (lf 35737953542185) (lf 35737953542185)) (node (lf 16443416773) (lf 138004279394336) (lf 16443416773) (lf 16443416773)) (node (lf 7986913395) (lf 1153022669609173012) (lf 7986913395) (lf 7986913395))) (node (node (lf 1351843) (lf 954870334929666092) (lf 1351843) (lf 1351843)) (node (lf 12953575607) (lf 117661971955796) (lf 12953575607) (lf 12953575607)) (node (lf 1843421) (lf 1130534364192292972) (lf 1843421) (lf 1843421)) (node (lf 141304224719085) (lf 1062950674377408544) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 128105521160329) (lf 1080973874818842696) (lf 128105521160329) (lf 128105521160329)) (node (lf 57729259986953) (lf 8265006131814288850990) (lf 57729259986953) (lf 57729259986953)) (node (lf 16443547813) (lf 107761266884616) (lf 16443547813) (lf 16443547813)) (node (lf 3457327) (lf 7674728331454972461094) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1138823) (lf 3195205) (lf 108864805060676) (lf 1138823)) (node (lf 11068532865973856059428) (lf 138546787237955) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 128107132035269) (lf 7822320306140008218676) (lf 128107132035269) (lf 128107132035269)) (node (lf 16577781959) (lf 8707745983091911983112) (lf 16577781959) (lf 16577781959))) (node (node (lf 109962438189190) (lf 3424633) (lf 8560226107782356140102) (lf 109962438189190)) (node (lf 6936804533563976614036) (lf 1008905279020367896) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 6510223439) (lf 1130533257969762312) (lf 6510223439) (lf 6510223439)) (node (lf 9298240007368015970476) (lf 1153012773601722382) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 14295408773) (lf 13691805772) (lf 14295408773) (lf 14295408773)) (node (lf 499763) (lf 105565196386356) (lf 499763) (lf 499763)) (node (lf 16577650887) (lf 16845946950) (lf 16577650887) (lf 16577650887)) (node (lf 139104664461525) (lf 7305658333195195957270) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 8412526037914533249156) (lf 98966985883700) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 581699) (lf 7527091329569755938856) (lf 581699) (lf 581699)) (node (lf 12986944728738600452128) (lf 5534689829625983565832) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3162371) (lf 140751447654432) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4630683653) (lf 3539277) (lf 17181573200) (lf 4630683653)) (node (lf 61026049810471) (lf 1135030259721961539) (lf 61026049810471) (lf 61026049810471)) (node (lf 59928820162629) (lf 9298077847537477845046) (lf 59928820162629) (lf 59928820162629)) (node (lf 132506789388457) (lf 1153049057083326472) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 11610988677) (lf 3441023) (lf 1153051260938453072) (lf 11610988677)) (node (lf 101717107957927) (lf 1008918473160097816) (lf 101717107957927) (lf 101717107957927)) (node (lf 132506252353737) (lf 1130494775867523092) (lf 132506252353737) (lf 132506252353737)) (node (lf 1080995317913796782) (lf 8707800029585975410702) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 18143619768341) (lf 16912449603) (lf 18143619768341) (lf 18143619768341)) (node (lf 1466539) (lf 131953610063926) (lf 1466539) (lf 1466539)) (node (lf 761939) (lf 1130538758749208632) (lf 761939) (lf 761939)) (node (lf 7986896983) (lf 8707754997987748134934) (lf 7986896983) (lf 7986896983))) (node (node (lf 127005338427527) (lf 100066497511478) (lf 127005338427527) (lf 127005338427527)) (node (lf 117111747289221) (lf 963862685006020648) (lf 117111747289221) (lf 117111747289221)) (node (lf 1925351) (lf 9002686722688942260232) (lf 1925351) (lf 1925351)) (node (lf 3457291) (lf 114360215797796) (lf 3457291) (lf 3457291)))) (node (node (node (lf 1543626759) (lf 3359067) (lf 8707746009480191049784) (lf 1543626759)) (node (lf 8781505959233624260750) (lf 15033171992) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130306155323589) (lf 918844280381472840) (lf 130306155323589) (lf 130306155323589)) (node (lf 1941613) (lf 127552744914956) (lf 1941613) (lf 1941613))) (node (node (lf 1006739465) (lf 109955995164696) (lf 1006739465) (lf 1006739465)) (node (lf 9076653868811560468630) (lf 109962437656616) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 64327135043605) (lf 1130531059885998102) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507192074449) (lf 1098959680723746836) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 12684796045) (lf 1134999476013858856) (lf 12684796045) (lf 12684796045)) (node (lf 1548469) (lf 138551887888456) (lf 1548469) (lf 1548469)) (node (lf 2056395) (lf 1130538759688732742) (lf 2056395) (lf 2056395)) (node (lf 206716105818168) (lf 12348489760) (lf 206716105818168) (lf 206716105818168))) (node (node (lf 57728185999369) (lf 1008913531800387648) (lf 57728185999369) (lf 57728185999369)) (node (lf 127008023044231) (lf 8855301941074556616748) (lf 127008023044231) (lf 127008023044231)) (node (lf 7315693605) (lf 7305649318299359805448) (lf 7315693605) (lf 7315693605)) (node (lf 3162407) (lf 107763280150566) (lf 3162407) (lf 3162407)))) (node (node (node (lf 7305658333200028598407) (lf 3342691) (lf 8560181070686570725444) (lf 7305658333200028598407)) (node (lf 64325255864341) (lf 1135001672419213336) (lf 64325255864341) (lf 64325255864341)) (node (lf 61028331806735) (lf 1135039055815114830) (lf 61028331806735) (lf 61028331806735)) (node (lf 139104127639757) (lf 882783596853854222) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1204243) (lf 13087637548) (lf 1204243) (lf 1204243)) (node (lf 3825639465) (lf 117659287601196) (lf 3825639465) (lf 3825639465)) (node (lf 134704470204565) (lf 1130504672546062372) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577880275) (lf 8707754996888236507156) (lf 16577880275) (lf 16577880275))) (node (node (lf 1351717) (lf 1135001672419401772) (lf 1351717) (lf 1351717)) (node (lf 11806208975238779568160) (lf 123159664394326) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16980353229) (lf 1130538762373087342) (lf 16980353229) (lf 16980353229)) (node (lf 9445872513899808129212) (lf 936856480001851424) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 8560118005452542083208) (lf 112163272900684) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 57729796874249) (lf 8265060175009817395246) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449944167) (lf 129751499767816) (lf 7449944167) (lf 7449944167)) (node (lf 3424565) (lf 8707800042780114944038) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1204363) (lf 3211591) (lf 134153572876356) (lf 1204363)) (node (lf 95119232770189) (lf 1008922871206674499) (lf 95119232770189) (lf 95119232770189)) (node (lf 128106595131529) (lf 8265060178308352278580) (lf 128106595131529) (lf 128106595131529)) (node (lf 1908841) (lf 8560181037701221892104) (lf 1908841) (lf 1908841))) (node (node (lf 11476770955) (lf 3187075) (lf 1153035867104346182) (lf 11476770955)) (node (lf 9002857884217955877012) (lf 100060793061400) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 5436448841) (lf 140754333794312) (lf 5436448841) (lf 5436448841)) (node (lf 7584211047) (lf 114358739402766) (lf 7584211047) (lf 7584211047))) (node (node (lf 47832447000599) (lf 14228414548) (lf 47832447000599) (lf 47832447000599)) (node (lf 516139) (lf 116560312827956) (lf 516139) (lf 516139)) (node (lf 135804116066455) (lf 16846274670) (lf 135804116066455) (lf 135804116066455)) (node (lf 1135041812513980628) (lf 127553416003606) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 88859811120685952419553314) (lf 954870335466537012) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1630403) (lf 7527172394363048755240) (lf 1630403) (lf 1630403)) (node (lf 17248821471) (lf 8707529810309797806088) (lf 17248821471) (lf 17248821471)) (node (lf 3293443) (lf 140753326932000) (lf 3293443) (lf 3293443)))) (node (node (node (lf 11074084997) (lf 3178833) (lf 17181769832) (lf 11074084997)) (node (lf 11142328850567594852366) (lf 1135039060579942512) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 100344827939109294114947140) (lf 9298113876334496874550) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1080992019110461608) (lf 1153052355618258952) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 918828891447050372) (lf 1335320) (lf 1153056758496673872) (lf 918828891447050372)) (node (lf 105015777091735) (lf 117653516173336) (lf 105015777091735) (lf 105015777091735)) (node (lf 131956429430984) (lf 1130512368053829652) (lf 131956429430984) (lf 131956429430984)) (node (lf 1974385) (lf 1153049057485979662) (lf 1974385) (lf 1974385))) (node (node (lf 31338296188951) (lf 878297596123529256) (lf 31338296188951) (lf 31338296188951)) (node (lf 1548349) (lf 12885540928) (lf 1548349) (lf 1548349)) (node (lf 778315) (lf 936856480001851419) (lf 778315) (lf 778315)) (node (lf 135805189939383) (lf 8781587010278994346006) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 8486322021408760414342) (lf 1008906383028650038) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8412670170696942895236) (lf 8265105207707556298792) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1990891) (lf 9127067656) (lf 1990891) (lf 1990891)) (node (lf 3522833) (lf 134151425392676) (lf 3522833) (lf 3522833)))) (node (node (node (lf 4764917767) (lf 3490139) (lf 8781541992974418231352) (lf 4764917767)) (node (lf 7717953587) (lf 819747494782369816) (lf 7717953587) (lf 7717953587)) (node (lf 121509793800333) (lf 1008918473160114252) (lf 121509793800333) (lf 121509793800333)) (node (lf 68727060930637) (lf 7231952416195958210572) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 5435940873) (lf 116553870237720) (lf 5435940873) (lf 5435940873)) (node (lf 31339772813337) (lf 117659019165736) (lf 31339772813337) (lf 31339772813337)) (node (lf 12544308434414017740820) (lf 140754333909014) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 141303419347153) (lf 107762072190996) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 14765490316) (lf 878300894926897196) (lf 14765490316) (lf 14765490316)) (node (lf 2072765) (lf 123158993305676) (lf 2072765) (lf 2072765)) (node (lf 6510321741) (lf 1130537660848177232) (lf 6510321741) (lf 6510321741)) (node (lf 2056435) (lf 15570108448) (lf 2056435) (lf 2056435))) (node (node (lf 92919941079177) (lf 918844280247222339) (lf 92919941079177) (lf 92919941079177)) (node (lf 8486466154191170060422) (lf 8265060173910305767468) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15906709733) (lf 91268592222216) (lf 15906709733) (lf 15906709733)) (node (lf 3326247) (lf 129753513033766) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4899020805) (lf 3195245) (lf 8560226106682844512324) (lf 4899020805)) (node (lf 93091568025198314593222676) (lf 95662746484760) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 100948774286038799349235726) (lf 1130484879457419272) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 132507057823949) (lf 1062927584633028622) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 14161191059) (lf 12080021539) (lf 14161191059) (lf 14161191059)) (node (lf 4362543129) (lf 98967723868206) (lf 4362543129) (lf 4362543129)) (node (lf 65426780905495) (lf 16845684774) (lf 65426780905495) (lf 65426780905495)) (node (lf 8389566579) (lf 1153035863748902932) (lf 8389566579) (lf 8389566579))) (node (node (lf 88255274414891845003001860) (lf 900815593925050414) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1441187619047669792) (lf 138553498501216) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 6510338135) (lf 140754334695542) (lf 6510338135) (lf 6510338135)) (node (lf 210014640521278) (lf 140750642249760) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 3154485291) (lf 1080976071694614604) (lf 3154485291) (lf 3154485291)) (node (lf 12101532530700077023240) (lf 8855401021365870575662) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 7449927751) (lf 17180983304) (lf 7449927751) (lf 7449927751)) (node (lf 3424567) (lf 1153035864956862502) (lf 3424567) (lf 3424567)))))) (node (node (node (node (node (lf 155655) (lf 3408193) (lf 108863999754296) (lf 155655)) (node (lf 11745452171) (lf 1135019269370642508) (lf 11745452171) (lf 11745452171)) (node (lf 14027399367) (lf 8264961099116549947444) (lf 14027399367) (lf 14027399367)) (node (lf 16040927463) (lf 8707691939896383438856) (lf 16040927463) (lf 16040927463))) (node (node (lf 79791760605869319544422404) (lf 3441009) (lf 8707908145663846449220) (lf 79791760605869319544422404)) (node (lf 103916265447589) (lf 1135002771930857496) (lf 103916265447589) (lf 103916265447589)) (node (lf 53331750412365) (lf 1130504670667014152) (lf 53331750412365) (lf 53331750412365)) (node (lf 139104127590605) (lf 7305649321597894688782) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 29138736029715) (lf 13087719478) (lf 29138736029715) (lf 29138736029715)) (node (lf 106115288703145) (lf 11677581358) (lf 106115288703145) (lf 106115288703145)) (node (lf 12618104422856248573974) (lf 1130533259983028262) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 8389566517) (lf 828744798566613014) (lf 8389566517) (lf 8389566517))) (node (node (lf 99517145063557) (lf 878307492533633076) (lf 99517145063557) (lf 99517145063557)) (node (lf 1153027620231151800) (lf 7084360464600666636328) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 778319) (lf 6124958618387998687240) (lf 778319) (lf 778319)) (node (lf 141304224555201) (lf 1107994367903711264) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 7158066364012550996100) (lf 3457353) (lf 134153707094086) (lf 7158066364012550996100)) (node (lf 130303739076749) (lf 1135023667417153620) (lf 130303739076749) (lf 130303739076749)) (node (lf 5302231115) (lf 864791189248278582) (lf 5302231115) (lf 5302231115)) (node (lf 62129453998121) (lf 8707800026287440527368) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 1155085) (lf 3441021) (lf 1153055658313941062) (lf 1155085)) (node (lf 65424767508503) (lf 918839882200645656) (lf 65424767508503) (lf 65424767508503)) (node (lf 6510223433) (lf 1130538755796418572) (lf 6510223433) (lf 6510223433)) (node (lf 61030076637231) (lf 17181032462) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 118209782145171) (lf 15033172035) (lf 118209782145171) (lf 118209782145171)) (node (lf 1564861) (lf 105565330604086) (lf 1564861) (lf 1564861)) (node (lf 15101239497) (lf 1130511270958104632) (lf 15101239497) (lf 15101239497)) (node (lf 1135041811574325428) (lf 1153022669743390742) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 96218610196615) (lf 1008905279020490804) (lf 96218610196615) (lf 96218610196615)) (node (lf 97926090784102505085681668) (lf 9298059825442386935848) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 876645) (lf 82472499068936) (lf 876645) (lf 876645)) (node (lf 3482023) (lf 6789149506826970382372) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11074183301) (lf 3473749) (lf 135255903092846) (lf 11074183301)) (node (lf 131404458746023) (lf 12214255640) (lf 131404458746023) (lf 131404458746023)) (node (lf 114912724082885) (lf 8265060184905422045248) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040960235) (lf 9395503116) (lf 16040960235) (lf 16040960235))) (node (node (lf 5301985295) (lf 98966985670680) (lf 5301985295) (lf 5301985295)) (node (lf 100617327796375) (lf 1080987063388209176) (lf 100617327796375) (lf 100617327796375)) (node (lf 14295916691) (lf 140754333892628) (lf 14295916691) (lf 14295916691)) (node (lf 1657386792662171728) (lf 6789077440436839301140) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 31338296188937) (lf 900827139132686376) (lf 31338296188937) (lf 31338296188937)) (node (lf 8389107765) (lf 138551351017536) (lf 8389107765) (lf 8389107765)) (node (lf 1810643) (lf 1130537660042870852) (lf 1810643) (lf 1810643)) (node (lf 135805122822326) (lf 9076870023447705403414) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 57727112241189) (lf 918839882200670272) (lf 57727112241189) (lf 57727112241189)) (node (lf 98530627489893313900199942) (lf 7527082324569524437036) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8929278100447367282850) (lf 1044909887320227848) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3490073) (lf 8560181053094384680996) (lf 3490073) (lf 3490073)))) (node (node (node (lf 13355786375) (lf 3473761) (lf 8781587028970692018232) (lf 13355786375)) (node (lf 12282388627) (lf 819749693805658136) (lf 12282388627) (lf 12282388627)) (node (lf 8707854109071898132620) (lf 8855401037858544992332) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 110016824881924623630630956) (lf 1153049057351761932) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 5436088329) (lf 138549404860440) (lf 5436088329) (lf 5436088329)) (node (lf 31339772715033) (lf 98967589650476) (lf 31339772715033) (lf 31339772715033)) (node (lf 117112149942421) (lf 108856349032475) (lf 117112149942421) (lf 117112149942421)) (node (lf 1153054011731837136) (lf 135249863294996) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 6510092321) (lf 918841537910636588) (lf 6510092321) (lf 6510092321)) (node (lf 4228309039) (lf 15033172046) (lf 4228309039) (lf 4228309039)) (node (lf 15101305045) (lf 1130537662458789992) (lf 15101305045) (lf 15101305045)) (node (lf 1711436585662906428) (lf 2097184) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 101716168319113) (lf 963880277192015939) (lf 101716168319113) (lf 101716168319113)) (node (lf 40136939708425) (lf 8264961095818015064110) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906676933) (lf 8707610875103090622472) (lf 15906676933) (lf 15906676933)) (node (lf 3457325) (lf 7674674288259443916838) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1204357) (lf 3522881) (lf 130854232637496) (lf 1204357)) (node (lf 59926403964965) (lf 131952334995534) (lf 59926403964965) (lf 59926403964965)) (node (lf 13490512009) (lf 8265006135112823734324) (lf 13490512009) (lf 13490512009)) (node (lf 16577847527) (lf 7305793433487435923464) (lf 16577847527) (lf 16577847527))) (node (node (lf 109960357789828) (lf 3252619) (lf 1153052359644790852) (lf 109960357789828)) (node (lf 134702591025317) (lf 918833285130780696) (lf 134702591025317) (lf 134702591025317)) (node (lf 62127843434569) (lf 1130512367248523272) (lf 62127843434569) (lf 62127843434569)) (node (lf 9298240007368016167116) (lf 7674593210272011567118) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 14295408787) (lf 13422362691) (lf 14295408787) (lf 14295408787)) (node (lf 105565532897448) (lf 131953073193006) (lf 105565532897448) (lf 105565532897448)) (node (lf 14967038151) (lf 140754334040102) (lf 14967038151) (lf 14967038151)) (node (lf 139104664576213) (lf 140747554947094) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 6641602578041397330052) (lf 918833290969448500) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 140750441906360) (lf 9297969753449839362088) (lf 140750441906360) (lf 140750441906360)) (node (lf 1585320401457348688) (lf 8707502788712033533960) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 141304157438144) (lf 1071971067906097184) (lf 141304157438144) (lf 141304157438144)))) (node (node (node (lf 2483134469) (lf 3440973) (lf 130855843250256) (lf 2483134469)) (node (lf 1062952877763674252) (lf 1135024766928781398) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1053954476615417994) (lf 918834384776822838) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 132506789404841) (lf 1153035862943596552) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 11610988683) (lf 3359103) (lf 9076843033735778336848) (lf 11610988683)) (node (lf 93696104730989123407855638) (lf 109956397858840) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 123709085556937) (lf 1130531059349127182) (lf 123709085556937) (lf 123709085556937)) (node (lf 132507192058031) (lf 9076626824669780443150) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 117659959222418) (lf 16107724912) (lf 117659959222418) (lf 117659959222418)) (node (lf 1564851) (lf 116560447045686) (lf 1564851) (lf 1564851)) (node (lf 15034138824) (lf 1130533261190987832) (lf 15034138824) (lf 15034138824)) (node (lf 974935) (lf 8707745990788493377558) (lf 974935) (lf 974935))) (node (node (lf 127004935774343) (lf 1135014320561684532) (lf 127004935774343) (lf 127004935774343)) (node (lf 117111747322053) (lf 8265060171711282511912) (lf 117111747322053) (lf 117111747322053)) (node (lf 1990885) (lf 7674521149379438624776) (lf 1990885) (lf 1990885)) (node (lf 3211529) (lf 101166076067876) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1543577607) (lf 3424599) (lf 7305793459875714990136) (lf 1543577607)) (node (lf 1071952929991475342) (lf 639000) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 112713566560397) (lf 9298113881832055013440) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040943787) (lf 90169349013516) (lf 16040943787) (lf 16040943787))) (node (node (lf 11678113930) (lf 105564055535640) (lf 11678113930) (lf 11678113930)) (node (lf 9076653869361651925142) (lf 98967321215016) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8929188018558074372242) (lf 1130511268676403222) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 141303419363565) (lf 828743699054985236) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 10330428900450345598984) (lf 954870334661230632) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1581245) (lf 117661166649416) (lf 1581245) (lf 1581245)) (node (lf 2056415) (lf 1130517868967493702) (lf 2056415) (lf 2056415)) (node (lf 7986815033) (lf 828753594659684384) (lf 7986815033) (lf 7986815033))) (node (node (lf 31338833158153) (lf 954868679756505152) (lf 31338833158153) (lf 31338833158153)) (node (lf 127008023060679) (lf 7527091331768779194412) (lf 127008023060679) (lf 127008023060679)) (node (lf 7047258181) (lf 6125057697579801018376) (lf 7047258181) (lf 7047258181)) (node (lf 3260709) (lf 1153049058962374692) (lf 3260709) (lf 3260709)))) (node (node (node (lf 11208417415) (lf 3162467) (lf 1153049060304551992) (lf 11208417415)) (node (lf 1482805) (lf 954857684640038936) (lf 1482805) (lf 1482805)) (node (lf 52232238784583) (lf 1080981565829988430) (lf 52232238784583) (lf 52232238784583)) (node (lf 139104396091627) (lf 7674521152677973508110) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1225023081257484300) (lf 11274838056) (lf 1225023081257484300) (lf 1225023081257484300)) (node (lf 35737953542169) (lf 112161729380396) (lf 35737953542169) (lf 35737953542169)) (node (lf 14295802005) (lf 138005084799008) (lf 14295802005) (lf 14295802005)) (node (lf 16577896691) (lf 8707745989688981749780) (lf 16577896691) (lf 16577896691))) (node (node (lf 1368227) (lf 1080958476085649452) (lf 1368227) (lf 1368227)) (node (lf 12953575599) (lf 123159530176596) (lf 12953575599) (lf 12953575599)) (node (lf 14832804045) (lf 1130537662727225452) (lf 14832804045) (lf 14832804045)) (node (lf 141304224653501) (lf 1098979471933243424) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 828755251310133384) (lf 1135017065582231619) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 57729796874309) (lf 8855301942174068244526) (lf 57729796874309) (lf 57729796874309)) (node (lf 15369543845) (lf 108860778528776) (lf 15369543845) (lf 15369543845)) (node (lf 3522863) (lf 7674737338654227218470) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 1204359) (lf 3293509) (lf 114362363281476) (lf 1204359)) (node (lf 11068532857727317475340) (lf 138551552344142) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 114912455598217) (lf 8265042163909842763828) (lf 114912455598217) (lf 114912455598217)) (node (lf 16577781927) (lf 9076680864566774104072) (lf 16577781927) (lf 16577781927))) (node (node (lf 109962438189188) (lf 3449251) (lf 8707800060372300988486) (lf 109962438189188)) (node (lf 9002857885867424759972) (lf 1080962874132037656) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 7583965263) (lf 1130534357481406472) (lf 7583965263) (lf 7583965263)) (node (lf 9298226494919463764140) (lf 101164599672846) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 14295670933) (lf 1335374) (lf 14295670933) (lf 14295670933)) (node (lf 499755) (lf 109963242962996) (lf 499755) (lf 499755)) (node (lf 14430036119) (lf 16846028880) (lf 14430036119) (lf 14430036119)) (node (lf 139104664461493) (lf 101165136543766) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 8412526040113556504708) (lf 107214463942708) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 614467) (lf 7896026211044618059816) (lf 614467) (lf 614467)) (node (lf 1585320401457250336) (lf 666607513789169672) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3187075) (lf 1062977062656868384) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4630814725) (lf 3359055) (lf 129757942218856) (lf 4630814725)) (node (lf 61026049777679) (lf 1135030264486920288) (lf 61026049777679) (lf 61026049777679)) (node (lf 44535388872717) (lf 963870381587415094) (lf 44535388872717) (lf 44535388872717)) (node (lf 128108474212521) (lf 9003074032256896827400) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 13758472325) (lf 3473791) (lf 9076870055333542608976) (lf 13758472325)) (node (lf 101717107957911) (lf 1080976068271767576) (lf 101717107957911) (lf 101717107957911)) (node (lf 123159329734856) (lf 16845537300) (lf 123159329734856) (lf 123159329734856)) (node (lf 131957436268718) (lf 8781587005880947834894) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 13745439023113) (lf 16913031292) (lf 13745439023113) (lf 13745439023113)) (node (lf 2056371) (lf 138550679928886) (lf 2056371) (lf 2056371)) (node (lf 761931) (lf 140754334187576) (lf 761931) (lf 761931)) (node (lf 7986896951) (lf 1153030366324899862) (lf 7986896951) (lf 7986896951))) (node (node (lf 6715398561535624495238) (lf 963870386754863158) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 8412670172896167502018) (lf 1080956277062484008) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1990887) (lf 9076473698983914684424) (lf 1990887) (lf 1990887)) (node (lf 3375377) (lf 127554355527716) (lf 3375377) (lf 3375377)))) (node (node (node (lf 2617368583) (lf 3391835) (lf 1153029269094957112) (lf 2617368583)) (node (lf 1466419) (lf 16107044888) (lf 1466419) (lf 1466419)) (node (lf 114912724033677) (lf 9298077857433082495048) (lf 114912724033677) (lf 114912724033677)) (node (lf 68727060930667) (lf 129751768203276) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 2214715405) (lf 109964249595928) (lf 2214715405) (lf 2214715405)) (node (lf 1515577) (lf 112161460944936) (lf 1515577) (lf 1515577)) (node (lf 12544308438262509879364) (lf 1130534358420930582) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 141303419363537) (lf 140747420729364) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 12617678988) (lf 1135014319756378152) (lf 12617678988) (lf 12617678988)) (node (lf 16980091061) (lf 13690847308) (lf 16980091061) (lf 16980091061)) (node (lf 1126021967398977738) (lf 140754334302278) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 206716105719864) (lf 13153894432) (lf 206716105719864) (lf 206716105719864))) (node (node (lf 10920940896786378440712) (lf 1080969474624847936) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1035945575462789314) (lf 9298023798844391161900) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7852564549) (lf 8560027915313891016712) (lf 7852564549) (lf 7852564549)) (node (lf 3211559) (lf 108862791794726) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1122313) (lf 3178857) (lf 8707755023276515573828) (lf 1122313)) (node (lf 64324987297813) (lf 819750793317302296) (lf 64324987297813) (lf 64324987297813)) (node (lf 61028197556295) (lf 9298167936022699835476) (lf 61028197556295) (lf 61028197556295)) (node (lf 139104127639725) (lf 891790796242812942) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1543675923) (lf 11678277678) (lf 1543675923) (lf 1543675923)) (node (lf 3825639449) (lf 123156845821996) (lf 3825639449) (lf 3825639449)) (node (lf 9003002017000365523092) (lf 1130531060825522212) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577880243) (lf 1153030366190682132) (lf 16577880243) (lf 16577880243))) (node (node (lf 29140078370853) (lf 1135014320024813612) (lf 29140078370853) (lf 29140078370853)) (node (lf 1441187619047702584) (lf 131955757547606) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1810637) (lf 140754334629998) (lf 1810637) (lf 1810637)) (node (lf 9335178535360133824700) (lf 1044942872669356064) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1044936279962468488) (lf 954875276826345539) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 12101532530700077023300) (lf 963865983540903982) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 7986815079) (lf 130851011411976) (lf 7986815079) (lf 7986815079)) (node (lf 3473717) (lf 8781587019075087368230) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 1335435) (lf 3293511) (lf 17181474884) (lf 1335435)) (node (lf 130303739125925) (lf 1080980466318344259) (lf 130303739125925) (lf 130303739125925)) (node (lf 15638077641) (lf 1080962874132250676) (lf 15638077641) (lf 15638077641)) (node (lf 7584161895) (lf 8707754990291166740488) (lf 7584161895) (lf 7584161895))) (node (node (lf 13624254603) (lf 3219847) (lf 8707908146763358076998) (lf 13624254603)) (node (lf 9002857885867424645268) (lf 963870381587218456) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 62128917192781) (lf 16845471756) (lf 62128917192781) (lf 62128917192781)) (node (lf 7584211023) (lf 127552879132686) (lf 7584211023) (lf 7584211023))) (node (node (lf 10256777044238889312274) (lf 14227767363) (lf 10256777044238889312274) (lf 10256777044238889312274)) (node (lf 516123) (lf 117659824472116) (lf 516123) (lf 516123)) (node (lf 9076798001593970114710) (lf 16846323828) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1135041812513980596) (lf 134150485868566) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 88859811084653856798556166) (lf 963869287243235380) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1663171) (lf 900812289685913640) (lf 1663171) (lf 1663171)) (node (lf 15101305041) (lf 9002677715489687502856) (lf 15101305041) (lf 15101305041)) (node (lf 3326211) (lf 140753461166112) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13221568645) (lf 3211601) (lf 130857722298476) (lf 13221568645)) (node (lf 11142328850567594819598) (lf 11274616856) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 100344237589254090412032012) (lf 8855401025763917086774) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1049465172316979368) (lf 1153055654153191432) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1171471) (lf 548888) (lf 1153051262549065832) (lf 1171471)) (node (lf 135802505339063) (lf 123151745400856) (lf 135802505339063) (lf 135802505339063)) (node (lf 1080987069898653896) (lf 1130531059751780372) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 62129856946281) (lf 1153052356020912142) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 31337759301641) (lf 810740302842593320) (lf 31337759301641) (lf 31337759301641)) (node (lf 4362575925) (lf 116561118134336) (lf 4362575925) (lf 4362575925)) (node (lf 778267) (lf 1130517868833275972) (lf 778267) (lf 778267)) (node (lf 135805928259798) (lf 1153035863883120662) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 8486322024707295297670) (lf 1135007172595253302) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8412670172895966150788) (lf 9298167911833444024360) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1925315) (lf 828737101985218568) (lf 1925315) (lf 1925315)) (node (lf 3277077) (lf 135250937036836) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4765048839) (lf 3318163) (lf 9076689898154307928120) (lf 4765048839)) (node (lf 3691405331) (lf 864783491727163416) (lf 3691405331) (lf 3691405331)) (node (lf 130305886822541) (lf 1080976068271784012) (lf 130305886822541) (lf 130305886822541)) (node (lf 68727060930605) (lf 7674674273965792755724) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 5436088335) (lf 117653516083224) (lf 5436088335) (lf 5436088335)) (node (lf 3825655861) (lf 123156577386536) (lf 3825655861) (lf 3825655861)) (node (lf 12544308438262509764628) (lf 137999849668640) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 141303419314385) (lf 108861583835156) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 120958896734348) (lf 819749701120606252) (lf 120958896734348) (lf 120958896734348)) (node (lf 1564735) (lf 131955086458956) (lf 1564735) (lf 1564735)) (node (lf 8389402717) (lf 1130538760359821392) (lf 8389402717) (lf 8389402717)) (node (lf 2056427) (lf 15838576672) (lf 2056427) (lf 2056427))) (node (node (lf 128104447402149) (lf 918844288233209928) (lf 128104447402149) (lf 128104447402149)) (node (lf 1035945575395639430) (lf 9298077842039919706156) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16443580645) (lf 6789149491433807593480) (lf 16443580645) (lf 16443580645)) (node (lf 3457321) (lf 130853024677926) (lf 3457321) (lf 3457321)))) (node (node (node (lf 2751668233) (lf 3244397) (lf 8707800059272789360708) (lf 2751668233)) (node (lf 101716973740197) (lf 954858784151683096) (lf 101716973740197) (lf 101716973740197)) (node (lf 100949364644900102929465358) (lf 1130485978969063432) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132507057823917) (lf 1071934784021987342) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 12013723795) (lf 12080930868) (lf 12013723795) (lf 12013723795)) (node (lf 3825541145) (lf 100067235512366) (lf 3825541145) (lf 3825541145)) (node (lf 12618104422856248672326) (lf 1130504672680280102) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 7852679221) (lf 8707908119275567382548) (lf 7852679221) (lf 7852679221))) (node (node (lf 88255274414894044026257412) (lf 107214061289518) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1441187618913452064) (lf 138554572243056) (lf 1441187618913452064) (lf 1441187618913452064)) (node (lf 6510338127) (lf 76974940848136) (lf 6510338127) (lf 6510338127)) (node (lf 210014103650366) (lf 936857579513495584) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 3020251147) (lf 1080976068271767619) (lf 3020251147) (lf 3020251147)) (node (lf 12101532530700077006856) (lf 8855446057362144362542) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 7449927719) (lf 7231952413996934955016) (lf 7449927719) (lf 7449927719)) (node (lf 3359035) (lf 8707908129171172032550) (lf 3359035) (lf 3359035)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3440961) (lf 114361557975096) (lf 77978150488493595035746308)) (node (lf 15772016811) (lf 116553870327875) (lf 15772016811) (lf 15772016811)) (node (lf 128107132035271) (lf 9297978767246163886132) (lf 128107132035271) (lf 128107132035271)) (node (lf 16577798375) (lf 9002839845076273135624) (lf 16577798375) (lf 16577798375))) (node (node (lf 110512261111943) (lf 3457393) (lf 9076843027138708570180) (lf 110512261111943)) (node (lf 103916265447573) (lf 819754091852234776) (lf 103916265447573) (lf 103916265447573)) (node (lf 62127843434573) (lf 882780298318929928) (lf 62127843434573) (lf 62127843434573)) (node (lf 139104127590573) (lf 8560027918612425900046) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 46732801155093) (lf 12886237248) (lf 46732801155093) (lf 46732801155093)) (node (lf 864792845495992488) (lf 116559910174766) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 14430134471) (lf 1130534359494672422) (lf 14430134471) (lf 14430134471)) (node (lf 7852564533) (lf 936831191234117654) (lf 7852564533) (lf 7852564533))) (node (node (lf 125906229469349) (lf 900818892459933748) (lf 125906229469349) (lf 125906229469349)) (node (lf 1153027620231151800) (lf 7379508369780556333096) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15101321431) (lf 78074452492296) (lf 15101321431) (lf 15101321431)) (node (lf 141303419248833) (lf 140750776483872) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 1409359877) (lf 3490121) (lf 17181491270) (lf 1409359877)) (node (lf 846771849111306380) (lf 1080981565829988419) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 7181295691) (lf 8265006136212335362102) (lf 7181295691) (lf 7181295691)) (node (lf 7047028777) (lf 8781587002582412951560) (lf 7047028777) (lf 7047028777))) (node (node (lf 3020005387) (lf 3473789) (lf 1153056757825585222) (lf 3020005387)) (node (lf 65424633258023) (lf 105558351282200) (lf 65424633258023) (lf 65424633258023)) (node (lf 7583965257) (lf 140754333827084) (lf 7583965257) (lf 7583965257)) (node (lf 7449927759) (lf 7305739393590442262542) (lf 7449927759) (lf 7449927759))) (node (node (lf 118209782145159) (lf 15033983072) (lf 118209782145159) (lf 118209782145159)) (node (lf 1548467) (lf 109963377180726) (lf 1548467) (lf 1548467)) (node (lf 123159665344712) (lf 1130512370469748792) (lf 123159665344712) (lf 123159665344712)) (node (lf 2023543) (lf 7305793441184017317910) (lf 2023543) (lf 2023543))) (node (node (lf 127005338443943) (lf 1080962877555081268) (lf 127005338443943) (lf 127005338443943)) (node (lf 97926681079912863791333380) (lf 918826688195428392) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 106994141370981130044981282) (lf 6789077433839769534472) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3547567) (lf 7305658340891777351716) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221666949) (lf 3490133) (lf 17181818990) (lf 13221666949)) (node (lf 131403384938639) (lf 12885426200) (lf 131403384938639) (lf 131403384938639)) (node (lf 130306155323595) (lf 954868679756595264) (lf 130306155323595) (lf 130306155323595)) (node (lf 15906726091) (lf 882782497342226444) (lf 15906726091) (lf 15906726091))) (node (node (lf 95667109314694) (lf 98960543219736) (lf 95667109314694) (lf 95667109314694)) (node (lf 135801968320663) (lf 1135030259721961496) (lf 135801968320663) (lf 135801968320663)) (node (lf 16309215443) (lf 1130494776001740822) (lf 16309215443) (lf 16309215443)) (node (lf 1657386792662138960) (lf 8707538824106122330132) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 10330320810210796666888) (lf 918826688060915747) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 8389107757) (lf 112163608428616) (lf 8389107757) (lf 8389107757)) (node (lf 1810635) (lf 1130538759554515012) (lf 1810635) (lf 1810635)) (node (lf 1112522164304265398) (lf 1153056754604359702) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 31338833174537) (lf 105564055650368) (lf 31338833174537) (lf 31338833174537)) (node (lf 98531217785703672605851654) (lf 7822230229749414133804) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1876069) (lf 1062924286098145288) (lf 1876069) (lf 1876069)) (node (lf 3178789) (lf 8781541981979301953572) (lf 3178789) (lf 3178789)))) (node (node (node (lf 10134610055) (lf 3490145) (lf 9002947957855609290808) (lf 10134610055)) (node (lf 16308953267) (lf 864785690750451736) (lf 16308953267) (lf 16308953267)) (node (lf 8707854107422429315212) (lf 9298122895628379537484) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 110016824881924623630434348) (lf 81373390077966) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 1224996691770441736) (lf 138546787147800) (lf 1224996691770441736) (lf 1224996691770441736)) (node (lf 3825655849) (lf 100067101294636) (lf 3825655849) (lf 3825655849)) (node (lf 134704470319253) (lf 138001997414432) (lf 134704470319253) (lf 134704470319253)) (node (lf 1153054011731804368) (lf 17181081620) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 303139) (lf 94568939372588) (lf 303139) (lf 303139)) (node (lf 516151) (lf 16107044942) (lf 516151) (lf 516151)) (node (lf 15101305037) (lf 1130538761970434152) (lf 15101305037) (lf 15101305037)) (node (lf 1711436585126035516) (lf 891813885987192864) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 128105521160357) (lf 963880284506996808) (lf 128105521160357) (lf 128105521160357)) (node (lf 57729796874311) (lf 9297978763947629002798) (lf 57729796874311) (lf 57729796874311)) (node (lf 15906676901) (lf 1153012773199069192) (lf 15906676901) (lf 15906676901)) (node (lf 3522861) (lf 8560118003799113007142) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 1335429) (lf 3547567) (lf 135252279214136) (lf 1335429)) (node (lf 59926403915789) (lf 131948912164931) (lf 59926403915789) (lf 59926403915789)) (node (lf 128106595147913) (lf 9298023803242437673012) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040911047) (lf 7674728314962298044424) (lf 16040911047) (lf 16040911047))) (node (node (lf 900812293645844612) (lf 3375481) (lf 1153055658179723332) (lf 900812293645844612)) (node (lf 134702591025301) (lf 98961281417240) (lf 134702591025301) (lf 134702591025301)) (node (lf 5436465225) (lf 1130517864806744072) (lf 5436465225) (lf 5436465225)) (node (lf 9298240007368016167084) (lf 8560036925811680657422) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 117110136283283) (lf 13423370312) (lf 117110136283283) (lf 117110136283283)) (node (lf 105565532881064) (lf 138550143057966) (lf 105565532881064) (lf 105565532881064)) (node (lf 16577716439) (lf 16845832248) (lf 16577716439) (lf 16577716439)) (node (lf 139104664576181) (lf 90170020102166) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 8412526040113757855906) (lf 918833285130903604) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1597507) (lf 7084369471799921393704) (lf 1597507) (lf 1597507)) (node (lf 12986944728738600452128) (lf 9076437670186895654920) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 1157563658807279808) (lf 1098992666072973344) (lf 1157563658807279808) (lf 1157563658807279808)))) (node (node (node (lf 4630618117) (lf 3457357) (lf 134154378182736) (lf 4630618117)) (node (lf 1062952877763625100) (lf 1080987063388209219) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1679437) (lf 7896125297933001785398) (lf 1679437) (lf 1679437)) (node (lf 128108608430249) (lf 8707908112678497615880) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 13758472331) (lf 3383707) (lf 1153049061915164752) (lf 13758472331)) (node (lf 93696104703966975552176150) (lf 112155421147160) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 132505178579145) (lf 1130485979774369812) (lf 132505178579145) (lf 132505178579145)) (node (lf 131957436268774) (lf 8707745986390446866446) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 963870385950048390) (lf 16912449571) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1564843) (lf 117659958689846) (lf 1564843) (lf 1564843)) (node (lf 15034122440) (lf 1130534360702631992) (lf 15034122440) (lf 15034122440)) (node (lf 974903) (lf 7674737329858134196246) (lf 974903) (lf 974903))) (node (node (lf 100617059360903) (lf 900827140072210486) (lf 100617059360903) (lf 100617059360903)) (node (lf 125907840344261) (lf 8855355982071061905448) (lf 125907840344261) (lf 125907840344261)) (node (lf 1876163) (lf 8559964864919107715080) (lf 1876163) (lf 1876163)) (node (lf 3293449) (lf 107763145932836) (lf 3293449) (lf 3293449)))) (node (node (node (lf 2617319431) (lf 3473751) (lf 7674728341350577111096) (lf 2617319431)) (node (lf 1071961176664260750) (lf 14227767320) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 130305886871693) (lf 9298167925027583557696) (lf 130305886871693) (lf 130305886871693)) (node (lf 15772246187) (lf 101164465455116) (lf 15772246187) (lf 15772246187))) (node (node (lf 11678113926) (lf 105557613084696) (lf 11678113926) (lf 11678113926)) (node (lf 9076626847213796245654) (lf 100066832859176) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1744981) (lf 1130512368188047382) (lf 1744981) (lf 1744981)) (node (lf 132507192107217) (lf 936830091722489876) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10330428900450345582600) (lf 963862685005930536) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 16980123837) (lf 123158724870216) (lf 16980123837) (lf 16980123837)) (node (lf 1728715) (lf 1130531063107223622) (lf 1728715) (lf 1728715)) (node (lf 7852597305) (lf 936839987327189024) (lf 7852597305) (lf 7852597305))) (node (node (lf 57728185999397) (lf 963875879145463872) (lf 57728185999397) (lf 57728185999397)) (node (lf 118210990497927) (lf 9297978762848117375020) (lf 118210990497927) (lf 118210990497927)) (node (lf 7047258149) (lf 90169080578056) (lf 7047258149) (lf 7047258149)) (node (lf 3309861) (lf 1153055656032239652) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13355901063) (lf 3195235) (lf 1153055657374416952) (lf 13355901063)) (node (lf 31339638464533) (lf 1008900880973791256) (lf 31339638464533) (lf 31339638464533)) (node (lf 61028331806791) (lf 1080987063388209230) (lf 61028331806791) (lf 61028331806791)) (node (lf 132507057873101) (lf 738668406630514702) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1225023081257484296) (lf 11544059948) (lf 1225023081257484296) (lf 1225023081257484296)) (node (lf 4362543157) (lf 11543363628) (lf 4362543157) (lf 4362543157)) (node (lf 16443416725) (lf 17181925408) (lf 16443416725) (lf 16443416725)) (node (lf 16443662547) (lf 9002893894868871446548) (lf 16443662547) (lf 16443662547))) (node (node (lf 1400995) (lf 1080971124496269356) (lf 1400995) (lf 1400995)) (node (lf 12819292335) (lf 131955623329876) (lf 12819292335) (lf 12819292335)) (node (lf 16980353237) (lf 140754334613612) (lf 16980353237) (lf 16980353237)) (node (lf 9445872513900345131228) (lf 140749836845088) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1044936279962468516) (lf 1135017070347386952) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 44535120437257) (lf 900815588220796974) (lf 44535120437257) (lf 44535120437257)) (node (lf 9003074085041038983332) (lf 114358336749576) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3375413) (lf 8560181054193896308774) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1335431) (lf 3342661) (lf 127556503011396) (lf 1335431)) (node (lf 11068532865973856059404) (lf 963886874261880899) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 15638012101) (lf 918833285265195060) (lf 15638012101) (lf 15638012101)) (node (lf 15503777959) (lf 1153029265873731592) (lf 15503777959) (lf 15503777959))) (node (node (lf 80396297311661228071944203) (lf 3506553) (lf 8781587036667273412678) (lf 80396297311661228071944203)) (node (lf 9002857885867424759956) (lf 864791188308672536) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 53331750395977) (lf 1130537656016338952) (lf 53331750395977) (lf 53331750395977)) (node (lf 9298240007367613317292) (lf 107761669537806) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 954862087049461892) (lf 639043) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 499739) (lf 112162266251316) (lf 499739) (lf 499739)) (node (lf 16577650839) (lf 16846225512) (lf 16577650839) (lf 16577650839)) (node (lf 139104664330421) (lf 108861718052886) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1368103) (lf 954862087988478004) (lf 1368103) (lf 1368103)) (node (lf 680003) (lf 8264961092519480180776) (lf 680003) (lf 680003)) (node (lf 1585320401323032608) (lf 81372987424776) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3195139) (lf 1099005860212703264) (lf 3195139) (lf 3195139)))) (node (node (node (lf 9463472261) (lf 3457359) (lf 130857453863016) (lf 9463472261)) (node (lf 11142328850567594852390) (lf 1135039058432458864) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 59928820162573) (lf 1080963973643878454) (lf 59928820162573) (lf 59928820162573)) (node (lf 132506789159081) (lf 1153051256106614792) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 112711552835717) (lf 3506559) (lf 1153052360450097232) (lf 112711552835717)) (node (lf 135802102669491) (lf 1135019264605519896) (lf 135802102669491) (lf 135802102669491)) (node (lf 131955422757064) (lf 1130504671472320532) (lf 131955422757064) (lf 131955422757064)) (node (lf 131957436235950) (lf 9002947934765865107470) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 31337759301653) (lf 774711505823563816) (lf 31337759301653) (lf 31337759301653)) (node (lf 2056363) (lf 109964048269376) (lf 2056363) (lf 2056363)) (node (lf 761883) (lf 891820483057057819) (lf 761883) (lf 761883)) (node (lf 7986667575) (lf 8560226081394077073430) (lf 7986667575) (lf 7986667575))) (node (node (lf 8486322024707362447522) (lf 963870381587324982) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 7822338331541218279556) (lf 8855392010868080934952) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1892547) (lf 1153003977105915912) (lf 1892547) (lf 1892547)) (node (lf 3440913) (lf 129753378816036) (lf 3440913) (lf 3440913)))) (node (node (node (lf 4764852231) (lf 3440987) (lf 7674737348549831868472) (lf 4764852231)) (node (lf 3691421747) (lf 16912449560) (lf 3691421747) (lf 3691421747)) (node (lf 130306155323533) (lf 1080973869248528456) (lf 130306155323533) (lf 130306155323533)) (node (lf 62129722712109) (lf 130851279847436) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 5435940877) (lf 112155286855704) (lf 5435940877) (lf 5435940877)) (node (lf 35737953558581) (lf 11274928168) (lf 35737953558581) (lf 35737953558581)) (node (lf 12544200348022960848916) (lf 1130537656955863062) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 141303419347177) (lf 90169885884436) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 14765162636) (lf 878297596391964716) (lf 14765162636) (lf 14765162636)) (node (lf 1548461) (lf 116561923440716) (lf 1548461) (lf 1548461)) (node (lf 1810525) (lf 1130531063778312272) (lf 1810525) (lf 1810525)) (node (lf 206715971502136) (lf 13288128544) (lf 206715971502136) (lf 206715971502136))) (node (node (lf 10920940896786378424328) (lf 1080969471201927232) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 963880284776317062) (lf 7822320301741961707564) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7852564517) (lf 8707601867903835865096) (lf 7852564517) (lf 7852564517)) (node (lf 3260711) (lf 114360350015526) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1677795335) (lf 3211625) (lf 9076689904751377694788) (lf 1677795335)) (node (lf 93091568025198314593337380) (lf 864786790262095896) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 61028197523471) (lf 8855446079352376918102) (lf 61028197523471) (lf 61028197523471)) (node (lf 130307900154029) (lf 936826793187606542) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 10134659219) (lf 11677491246) (lf 10134659219) (lf 10134659219)) (node (lf 35737953443865) (lf 131952938975276) (lf 35737953443865) (lf 35737953443865)) (node (lf 1761367) (lf 1130537657895387172) (lf 1761367) (lf 1761367)) (node (lf 9224480056519836713138) (lf 8707800032884510294036) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 88255274414894044227608610) (lf 810743601377476654) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 11806208975238779568160) (lf 138552827412566) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 2072797) (lf 1130538762775740532) (lf 2072797) (lf 2072797)) (node (lf 210014640652382) (lf 1062957271447273504) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 1044936279962452104) (lf 954875284275494988) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 12101424440460528091144) (lf 1008901980485697582) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 7047274567) (lf 134149546344456) (lf 7047274567) (lf 7047274567)) (node (lf 3522869) (lf 9002947947960004640806) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1597579) (lf 3342663) (lf 114362497499206) (lf 1597579)) (node (lf 130303739125901) (lf 1080980471888609364) (lf 130303739125901) (lf 130303739125901)) (node (lf 14027399305) (lf 8265096207105371308084) (lf 14027399305) (lf 14027399305)) (node (lf 7584161893) (lf 9076689871766028861448) (lf 7584161893) (lf 7584161893))) (node (node (lf 11476787339) (lf 3375485) (lf 1153049061244076102) (lf 11476787339)) (node (lf 1499191) (lf 1008906378532012056) (lf 1499191) (lf 1499191)) (node (lf 6510223437) (lf 1130504670935449612) (lf 6510223437) (lf 6510223437)) (node (lf 7584210991) (lf 130851414065166) (lf 7584210991) (lf 7584210991))) (node (node (lf 84023517546404981246148614) (lf 14362001443) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 417835) (lf 123157382692916) (lf 417835) (lf 417835)) (node (lf 15101255893) (lf 16509747227) (lf 15101255893) (lf 15101255893)) (node (lf 1135041812513849524) (lf 135249997512726) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 88859811120682653817520134) (lf 963869282075697204) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1728707) (lf 7822320299542938452008) (lf 1728707) (lf 1728707)) (node (lf 17248821469) (lf 1153002877594271752) (lf 17248821469) (lf 17248821469)) (node (lf 3350935) (lf 140753863868448) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10000375941) (lf 3375445) (lf 134156257230956) (lf 10000375941)) (node (lf 96218744414351) (lf 11543085080) (lf 96218744414351) (lf 96218744414351)) (node (lf 100344827885064449117683724) (lf 9298122883533751631926) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1080992019110232232) (lf 1153056753664835592) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 3154239499) (lf 1597464) (lf 1153052362060709992) (lf 3154239499)) (node (lf 101717107859607) (lf 131948912164888) (lf 101717107859607) (lf 101717107859607)) (node (lf 5839167571) (lf 1130534358286712852) (lf 5839167571) (lf 5839167571)) (node (lf 62129856946257) (lf 1153056754067488782) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 18143619751945) (lf 878300894658461736) (lf 18143619751945) (lf 18143619751945)) (node (lf 4362575917) (lf 117660629778496) (lf 4362575917) (lf 4362575917)) (node (lf 680011) (lf 1130531062973005892) (lf 680011) (lf 680011)) (node (lf 135805928259766) (lf 8707908120375079010326) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 1384489) (lf 1135014320695902262) (lf 1384489) (lf 1384489)) (node (lf 1630279) (lf 8264925065921484406828) (lf 1630279) (lf 1630279)) (node (lf 1925283) (lf 882780298318970888) (lf 1925283) (lf 1925283)) (node (lf 3162391) (lf 17181212708) (lf 3162391) (lf 3162391)))) (node (node (node (lf 9597689991) (lf 3375457) (lf 1153030368606601272) (lf 9597689991)) (node (lf 12282405043) (lf 1008898681950502936) (lf 12282405043) (lf 12282405043)) (node (lf 8707854109071898132676) (lf 1135019264605536332) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 62129722466349) (lf 8707691942095406694412) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 2214699017) (lf 123151745310744) (lf 2214699017) (lf 2214699017)) (node (lf 35737953558569) (lf 131952670539816) (lf 35737953558569) (lf 35737953558569)) (node (lf 14295916741) (lf 2056224) (lf 14295916741) (lf 14295916741)) (node (lf 9445818464107210014928) (lf 114359142055956) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 4362346521) (lf 878301994438541356) (lf 4362346521) (lf 4362346521)) (node (lf 4362592311) (lf 138552156323916) (lf 4362592311) (lf 4362592311)) (node (lf 6241820749) (lf 140754334384208) (lf 6241820749) (lf 6241820749)) (node (lf 2072701) (lf 15972810784) (lf 2072701) (lf 2072701))) (node (node (lf 101716168335497) (lf 109962102161480) (lf 101716168335497) (lf 101716168335497)) (node (lf 1646665) (lf 9298167914032467279916) (lf 1646665) (lf 1646665)) (node (lf 15638241477) (lf 7305658325498614562824) (lf 15638241477) (lf 15638241477)) (node (lf 3375405) (lf 134151559610406) (lf 3375405) (lf 3375405)))) (node (node (node (lf 4899151881) (lf 3285391) (lf 8781587035567761784900) (lf 4899151881)) (node (lf 101716973740181) (lf 963865983540641816) (lf 101716973740181) (lf 101716973740181)) (node (lf 100949364644900102929432590) (lf 1130493675550572552) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 139104396091597) (lf 140747018076174) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 14161207443) (lf 12080144436) (lf 14161207443) (lf 14161207443)) (node (lf 106115288719541) (lf 105564793733166) (lf 106115288719541) (lf 106115288719541)) (node (lf 12617996332616565440534) (lf 1130511269750145062) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 68727329415253) (lf 1153049057888632852) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 99517413531813) (lf 954858784151855150) (lf 99517413531813) (lf 99517413531813)) (node (lf 141300197744825) (lf 7379481348182792060968) (lf 141300197744825) (lf 141300197744825)) (node (lf 794719) (lf 8707493781512778776584) (lf 794719) (lf 794719)) (node (lf 1720439936224313406) (lf 1044943972181000224) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 11745468587) (lf 1080976073842098252) (lf 11745468587) (lf 11745468587)) (node (lf 13490512069) (lf 9298167915131978907694) (lf 13490512069) (lf 13490512069)) (node (lf 7986798663) (lf 7305739390291907379208) (lf 7986798663) (lf 7986798663)) (node (lf 3391803) (lf 1153049059096592422) (lf 3391803) (lf 3391803)))))) (node (node (node (node (node (lf 1106053) (lf 3473729) (lf 127555697705016) (lf 1106053)) (node (lf 8633859947400709554314) (lf 117653516173379) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 114912455614601) (lf 864790089736650804) (lf 114912455614601) (lf 114912455614601)) (node (lf 15638257863) (lf 9076626821371245559816) (lf 15638257863) (lf 15638257863))) (node (node (lf 110512261111941) (lf 3482023) (lf 1153049061109858372) (lf 110512261111941)) (node (lf 134702859493557) (lf 864790088797028376) (lf 134702859493557) (lf 134702859493557)) (node (lf 5436465229) (lf 1130511267736879112) (lf 5436465229) (lf 5436465229)) (node (lf 130307497500845) (lf 8781388847497343172622) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 83418980840614172431630340) (lf 12885450816) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 105565532897460) (lf 117659421818926) (lf 105565532897460) (lf 105565532897460)) (node (lf 16577650899) (lf 1130537658029604902) (lf 16577650899) (lf 16577650899)) (node (lf 7852433461) (lf 1062931982679539734) (lf 7852433461) (lf 7852433461))) (node (node (lf 99517413499013) (lf 900818886352986164) (lf 99517413499013) (lf 99517413499013)) (node (lf 140750441922748) (lf 7822230227550390878248) (lf 140750441922748) (lf 140750441922748)) (node (lf 15034212566) (lf 6789041405042750504968) (lf 15034212566) (lf 15034212566)) (node (lf 141304157569248) (lf 1044949469739221024) (lf 141304157569248) (lf 141304157569248)))) (node (node (node (lf 2483101701) (lf 3375437) (lf 127557308317776) (lf 2483101701)) (node (lf 1062952877763674276) (lf 1135024764781297750) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 15772262603) (lf 7896107283534492270646) (lf 15772262603) (lf 15772262603)) (node (lf 108807456308923179341512744) (lf 9002947931467330224136) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 3020005381) (lf 3506557) (lf 8707908152260916215888) (lf 3020005381)) (node (lf 65424633159703) (lf 1008911876090232856) (lf 65424633159703) (lf 65424633159703)) (node (lf 7584096337) (lf 137998239006734) (lf 7584096337) (lf 7584096337)) (node (lf 7449731119) (lf 7674674275065304383502) (lf 7449731119) (lf 7449731119))) (node (node (lf 100065692762246) (lf 16107462768) (lf 100065692762246) (lf 100065692762246)) (node (lf 1548459) (lf 112162400469046) (lf 1548459) (lf 1548459)) (node (lf 15034138836) (lf 1130517868027969592) (lf 15034138836) (lf 15034138836)) (node (lf 974963) (lf 7674728322658879438870) (lf 974963) (lf 974963))) (node (node (lf 100616656707719) (lf 1135006073083625524) (lf 100616656707719) (lf 100616656707719)) (node (lf 97926681115941660810297348) (lf 7822338313941447966760) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892581) (lf 7231799291609604079624) (lf 1892581) (lf 1892581)) (node (lf 3383707) (lf 8560036937906308562980) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13221798021) (lf 3359063) (lf 17181868148) (lf 13221798021)) (node (lf 855780147877691534) (lf 13422362648) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 114912724082829) (lf 1008911876090347584) (lf 114912724082829) (lf 114912724082829)) (node (lf 15906726059) (lf 936825693675978764) (lf 15906726059) (lf 15906726059))) (node (node (lf 9597698182) (lf 107214463729688) (lf 9597698182) (lf 9597698182)) (node (lf 7010591510958326464662) (lf 94569274638376) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14430134419) (lf 16845553686) (lf 14430134419) (lf 14430134419)) (node (lf 1657386792527921232) (lf 1153003977911222292) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 10330428900450345598996) (lf 918841537642201128) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 12953559221) (lf 13422411848) (lf 12953559221) (lf 12953559221)) (node (lf 2056413) (lf 140750642249755) (lf 2056413) (lf 2056413)) (node (lf 7986913385) (lf 11006148640) (lf 7986913385) (lf 7986913385))) (node (node (lf 57728185999399) (lf 105558351306816) (lf 57728185999399) (lf 57728185999399)) (node (lf 98531217821732469624815622) (lf 8264952087519248678956) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7315726437) (lf 1098953083653980168) (lf 7315726437) (lf 7315726437)) (node (lf 3195173) (lf 1153030367264423972) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11208351879) (lf 3514795) (lf 9076734934150581715000) (lf 11208351879)) (node (lf 16308920467) (lf 900814488306286616) (lf 16308920467) (lf 16308920467)) (node (lf 8707854109071898083468) (lf 8855446073854818779212) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 110016824868412175078228012) (lf 82472901722126) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 10035389081661311385608) (lf 138551552344088) (lf 10035389081661311385608) (lf 10035389081661311385608)) (node (lf 3825655833) (lf 105564659515436) (lf 3825655833) (lf 3825655833)) (node (lf 14832803989) (lf 138002668584992) (lf 14832803989) (lf 14832803989)) (node (lf 1153054011597586640) (lf 8707691946493453205524) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 319523) (lf 94563235029036) (lf 319523) (lf 319523)) (node (lf 516143) (lf 16912449614) (lf 516143) (lf 516143)) (node (lf 16980386013) (lf 140754334580840) (lf 16980386013) (lf 16980386013)) (node (lf 14020088509751603462204) (lf 936849882931986464) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 128104447385737) (lf 1080973869248479299) (lf 128104447385737) (lf 128104447385737)) (node (lf 44535120453641) (lf 864786791201767470) (lf 44535120453641) (lf 44535120453641)) (node (lf 16443547845) (lf 101164197019656) (lf 16443547845) (lf 16443547845)) (node (lf 3359023) (lf 1153022670817132582) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1597573) (lf 3178821) (lf 17181376568) (lf 1597573)) (node (lf 11068316684945203691532) (lf 131954482479182) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 14027399365) (lf 900818886755680308) (lf 14027399365) (lf 14027399365)) (node (lf 16040911015) (lf 8560172030501967134728) (lf 16040911015) (lf 16040911015))) (node (node (lf 900812293645844612) (lf 3408249) (lf 1153056757691367492) (lf 900812293645844612)) (node (lf 134702322458773) (lf 963869282075574296) (lf 134702322458773) (lf 134702322458773)) (node (lf 62128917192783) (lf 1130531058946473992) (lf 62128917192783) (lf 62128917192783)) (node (lf 8855504637150434525356) (lf 8781397854696597929998) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 12147925125) (lf 13690830915) (lf 12147925125) (lf 12147925125)) (node (lf 516157) (lf 100067638165556) (lf 516157) (lf 516157)) (node (lf 14967038103) (lf 16845930564) (lf 14967038103) (lf 14967038103)) (node (lf 134706483601589) (lf 91269531746326) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 8412490009117514285188) (lf 918841538447507508) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 565315) (lf 7379517376979811090472) (lf 565315) (lf 565315)) (node (lf 1585320401457348640) (lf 1152999579059339272) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 141303352131776) (lf 1107999865461932064) (lf 141303352131776) (lf 141303352131776)))) (node (node (node (lf 2483200005) (lf 3490125) (lf 135253889826896) (lf 2483200005)) (node (lf 1433647) (lf 1135030262339436640) (lf 1433647) (lf 1433647)) (node (lf 59928551710789) (lf 8265060179407863906358) (lf 59928551710789) (lf 59928551710789)) (node (lf 132506789388489) (lf 9076842994153359736840) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 112711552835723) (lf 3408255) (lf 9003074071839315427408) (lf 112711552835723)) (node (lf 93696104730989123407757334) (lf 954875276826345496) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 132506252353741) (lf 1130493676355878932) (lf 132506252353741) (lf 132506252353741)) (node (lf 1080995317913796782) (lf 1153029266276384782) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 117659959222406) (lf 16912769148) (lf 117659959222406) (lf 117659959222406)) (node (lf 2056383) (lf 123157516910646) (lf 2056383) (lf 2056383)) (node (lf 778333) (lf 1130537659237564472) (lf 778333) (lf 778333)) (node (lf 7986667575) (lf 8560181045397803286550) (lf 7986667575) (lf 7986667575))) (node (node (lf 127005875364007) (lf 918841538581725238) (lf 127005875364007) (lf 127005875364007)) (node (lf 112713432342661) (lf 9298077839840896450600) (lf 112713432342661) (lf 112713432342661)) (node (lf 1876131) (lf 8707538817509052563464) (lf 1876131) (lf 1876131)) (node (lf 3326217) (lf 108862657576996) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4764803079) (lf 3490135) (lf 8560172056890246201400) (lf 4764803079)) (node (lf 1071961176664227982) (lf 14362001432) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 121510062301381) (lf 9298239982621621616704) (lf 121510062301381) (lf 121510062301381)) (node (lf 9224444023324234301610) (lf 114358605185036) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 95667109314694) (lf 107215269134360) (lf 95667109314694) (lf 95667109314694)) (node (lf 9076653869361651826838) (lf 105564391079976) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 64327672045637) (lf 1130517865746268182) (lf 64327672045637) (lf 64327672045637)) (node (lf 141303419363561) (lf 1062930883167911956) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 221195) (lf 1008898686447255592) (lf 221195) (lf 221195)) (node (lf 12685058221) (lf 131954818023496) (lf 12685058221) (lf 12685058221)) (node (lf 2056403) (lf 1130537660177088582) (lf 2056403) (lf 2056403)) (node (lf 1693418338862825528) (lf 140748628738080) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 57727112224777) (lf 1008911876090257472) (lf 57727112224777) (lf 57727112224777)) (node (lf 127007083520135) (lf 8265006130714777223212) (lf 127007083520135) (lf 127007083520135)) (node (lf 7315693637) (lf 6789140484234552836104) (lf 7315693637) (lf 7315693637)) (node (lf 3326245) (lf 101166210285606) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13356032135) (lf 3309923) (lf 7674737355146901635140) (lf 13356032135)) (node (lf 64325255864357) (lf 1080958476085461016) (lf 64325255864357) (lf 64325255864357)) (node (lf 44535523106831) (lf 1135030259721961550) (lf 44535523106831) (lf 44535523106831)) (node (lf 132507057873069) (lf 9529720846) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1225023081257467912) (lf 11543273516) (lf 1225023081257467912) (lf 1225023081257467912)) (node (lf 31339638497305) (lf 116559775957036) (lf 31339638497305) (lf 31339638497305)) (node (lf 121510330671253) (lf 16845668388) (lf 121510330671253) (lf 121510330671253)) (node (lf 16443662515) (lf 1153029266679037972) (lf 16443662515) (lf 16443662515))) (node (node (lf 1466531) (lf 1135001675037114412) (lf 1466531) (lf 1466531)) (node (lf 1581121) (lf 138552693194836) (lf 1581121) (lf 1581121)) (node (lf 1810645) (lf 1130537662861443182) (lf 1810645) (lf 1810645)) (node (lf 9445872513900345000124) (lf 891820483057057824) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1044928033423917192) (lf 112155421147203) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 57729259970569) (lf 8855337970971087274030) (lf 57729259970569) (lf 57729259970569)) (node (lf 1892455) (lf 127552476479496) (lf 1892455) (lf 1892455)) (node (lf 3391797) (lf 8560226090190170095654) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1597575) (lf 3162439) (lf 129755526299716) (lf 1597575)) (node (lf 11068532865973856010252) (lf 963886881576763476) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 13490495625) (lf 7896125296833490157620) (lf 13490495625) (lf 13490495625)) (node (lf 9076870068535266164902) (lf 7674737322161552801800) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 9597722763) (lf 3539321) (lf 9076734941847163109446) (lf 9597722763)) (node (lf 9002839869819446395028) (lf 900819985864507416) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 62127843418185) (lf 1130538755527983112) (lf 62127843418185) (lf 62127843418185)) (node (lf 1957999) (lf 108861181181966) (lf 1957999) (lf 1957999))) (node (node (lf 1237015) (lf 1597518) (lf 1237015) (lf 1237015)) (node (lf 516147) (lf 12080234548) (lf 516147) (lf 516147)) (node (lf 118211661586583) (lf 16846258284) (lf 118211661586583) (lf 118211661586583)) (node (lf 134705544077493) (lf 114359276273686) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 30239724216359) (lf 954862082686738484) (lf 30239724216359) (lf 30239724216359)) (node (lf 1614019) (lf 8265006128515753967656) (lf 1614019) (lf 1614019)) (node (lf 15101321425) (lf 6789068426640514777096) (lf 15101321425) (lf 15101321425)) (node (lf 3219847) (lf 140753058463776) (lf 3219847) (lf 3219847)))) (node (node (node (lf 10000343173) (lf 3539279) (lf 134155988795496) (lf 10000343173)) (node (lf 11142328842320922066958) (lf 1135039055815114819) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 59928551661581) (lf 1135007169977630774) (lf 59928551661581) (lf 59928551661581)) (node (lf 1080992019110461640) (lf 9076870015751124008968) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 13758734477) (lf 3539327) (lf 1153055658985029712) (lf 13758734477)) (node (lf 105015777091751) (lf 116553870327832) (lf 105015777091751) (lf 105015777091751)) (node (lf 131956429430988) (lf 1130511268542185492) (lf 131956429430988) (lf 131956429430988)) (node (lf 131407344877742) (lf 9076734911060837531662) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 18143619768329) (lf 878296496611885096) (lf 18143619768329) (lf 18143619768329)) (node (lf 1126004373065187498) (lf 112163071557696) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 778323) (lf 1130512371275055172) (lf 778323) (lf 778323)) (node (lf 135805995245751) (lf 8707800033984021921814) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 8486285992611741450374) (lf 963877534855512118) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8412634141899923931268) (lf 9298113868637915480104) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892515) (lf 738665108095631368) (lf 1892515) (lf 1892515)) (node (lf 3457297) (lf 130852890460196) (lf 3457297) (lf 3457297)))) (node (node (node (lf 2617434119) (lf 3473755) (lf 8560181064089500958776) (lf 2617434119)) (node (lf 3557187603) (lf 810740295393411096) (lf 3557187603) (lf 3557187603)) (node (lf 130306960629957) (lf 9298167929425630068808) (lf 130306960629957) (lf 130306960629957)) (node (lf 68726792478765) (lf 17181016076) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 2214715401) (lf 5235040280) (lf 2214715401) (lf 2214715401)) (node (lf 31339772813353) (lf 116559507521576) (lf 31339772813353) (lf 31339772813353)) (node (lf 12544308438262509879316) (lf 1130538756467507222) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 132507057856721) (lf 101165002326036) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 14765490324) (lf 810742501865848876) (lf 14765490324) (lf 14765490324)) (node (lf 16980091053) (lf 117661435084876) (lf 16980091053) (lf 16980091053)) (node (lf 6510321749) (lf 1130533262801600592) (lf 6510321749) (lf 6510321749)) (node (lf 2072827) (lf 13959299104) (lf 2072827) (lf 2072827))) (node (node (lf 101716168335525) (lf 1135014321366990912) (lf 101716168335525) (lf 101716168335525)) (node (lf 1035937878814244998) (lf 7822338316140471222316) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 6778560549) (lf 1153011673687425032) (lf 6778560549) (lf 6778560549)) (node (lf 3309863) (lf 127554489745446) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1677795333) (lf 3309929) (lf 1153030369411907652) (lf 1677795333)) (node (lf 93091568025198314593337364) (lf 918829986595848216) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 100949364644900102929465414) (lf 138005084799003) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 139104396091621) (lf 1044913185855111182) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 12013707411) (lf 13087653934) (lf 12013707411) (lf 12013707411)) (node (lf 4362543145) (lf 138550008840236) (lf 4362543145) (lf 4362543145)) (node (lf 65426781003847) (lf 140754334023716) (lf 65426781003847) (lf 65426781003847)) (node (lf 2007157) (lf 9002947938064399990804) (lf 2007157) (lf 2007157))) (node (node (lf 88255274378863047984037892) (lf 819750800632234030) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1441187619047702560) (lf 131956428636256) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 1826911) (lf 140754334679156) (lf 1826911) (lf 1826911)) (node (lf 210014640652350) (lf 1071964470836232224) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 1400875) (lf 963882476215304259) (lf 1400875) (lf 1400875)) (node (lf 12101532526851584983048) (lf 9298113871936450363438) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 7047274535) (lf 135249057988616) (lf 7047274535) (lf 7047274535)) (node (lf 3359031) (lf 9076734924254977064998) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1335443) (lf 3408201) (lf 127556637229126) (lf 1335443)) (node (lf 103915460010125) (lf 1135023665269669972) (lf 103915460010125) (lf 103915460010125)) (node (lf 15638012041) (lf 9298167918430513791028) (lf 15638012041) (lf 15638012041)) (node (lf 7584161865) (lf 1153030365385375752) (lf 7584161865) (lf 7584161865))) (node (node (lf 13624270987) (lf 3391869) (lf 1153051260267364422) (lf 13624270987)) (node (lf 31339772698647) (lf 1135007169977434136) (lf 31339772698647) (lf 31339772698647)) (node (lf 7583965261) (lf 1130531059214909452) (lf 7583965261) (lf 7583965261)) (node (lf 62129856700463) (lf 134149948997646) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 10256777044238889312262) (lf 14362001475) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 417819) (lf 131953475846196) (lf 417819) (lf 417819)) (node (lf 14430150857) (lf 16846340214) (lf 14430150857) (lf 14430150857)) (node (lf 1103514964915290292) (lf 17181098006) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 88859811120685952352403462) (lf 963877534721294388) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 46734412161093) (lf 7896107275837910876200) (lf 46734412161093) (lf 46734412161093)) (node (lf 17248821457) (lf 675614713043927048) (lf 17248821457) (lf 17248821457)) (node (lf 3416479) (lf 140753998102560) (lf 3416479) (lf 3416479)))) (node (node (node (lf 11074117765) (lf 3391829) (lf 135255768875116) (lf 11074117765)) (node (lf 131403384971431) (lf 11677319192) (lf 131403384971431) (lf 131403384971431)) (node (lf 100344827939109294114947084) (lf 9298167919530025418806) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1080992018976014504) (lf 78074720927756) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 5301723147) (lf 107213658325016) (lf 1153056760107286632) (lf 5301723147)) (node (lf 135802102669479) (lf 138546787237912) (lf 135802102669479) (lf 135802102669479)) (node (lf 14430150867) (lf 1130537656821645332) (lf 14430150867) (lf 14430150867)) (node (lf 62129856913489) (lf 675621310113693716) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 31338296188949) (lf 819747502097350696) (lf 31338296188949) (lf 31338296188949)) (node (lf 8389140541) (lf 123158187999296) (lf 8389140541) (lf 8389140541)) (node (lf 12765570287955020955674) (lf 1130533261996294212) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 135805928128694) (lf 1153049058022850582) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 31338833174565) (lf 900825483422752832) (lf 31338833174565) (lf 31338833174565)) (node (lf 47834058006599) (lf 7084360466799689891884) (lf 47834058006599) (lf 47834058006599)) (node (lf 1990851) (lf 891787497707929608) (lf 1990851) (lf 1990851)) (node (lf 3277079) (lf 8560118002699601379364) (lf 3277079) (lf 3277079)))) (node (node (node (lf 10134560903) (lf 3408225) (lf 8560226100085774745656) (lf 10134560903)) (node (lf 12148170899) (lf 783720896249823256) (lf 12148170899) (lf 12148170899)) (node (lf 8117504253868195217548) (lf 9298113888429124780108) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 68726792429613) (lf 8707800028486463782924) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 5435924489) (lf 123158389325848) (lf 5435924489) (lf 5435924489)) (node (lf 35737953558553) (lf 138549740404776) (lf 35737953558553) (lf 35737953558553)) (node (lf 16443416787) (lf 107756703186971) (lf 16443416787) (lf 16443416787)) (node (lf 1153054011731837160) (lf 127553281785876) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 6509830169) (lf 900814488306475052) (lf 6509830169) (lf 6509830169)) (node (lf 4362592303) (lf 14227767374) (lf 4362592303) (lf 4362592303)) (node (lf 8389369941) (lf 1130533264412213352) (lf 8389369941) (lf 8389369941)) (node (lf 1711436585663037532) (lf 16375513120) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 128105521160359) (lf 109956397858883) (lf 128105521160359) (lf 128105521160359)) (node (lf 44535120453701) (lf 819750794927980590) (lf 44535120453701) (lf 44535120453701)) (node (lf 15638241445) (lf 7674593206973476683784) (lf 15638241445) (lf 15638241445)) (node (lf 3391789) (lf 135251071254566) (lf 3391789) (lf 3391789)))) (node (node (node (lf 4899282953) (lf 3375473) (lf 9076734940747651481668) (lf 4899282953)) (node (lf 134702591025331) (lf 1008901980485435416) (lf 134702591025331) (lf 134702591025331)) (node (lf 1712209) (lf 1130494775062216712) (lf 1712209) (lf 1712209)) (node (lf 139104396091565) (lf 6125057700878335901710) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 945853788350218387) (lf 12215148598) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 101717107974313) (lf 109962840309806) (lf 101717107974313) (lf 101717107974313)) (node (lf 12618104422856248672278) (lf 1130512369261789222) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8389566565) (lf 1153051256911921172) (lf 8389566565) (lf 8389566565))) (node (node (lf 95119098552453) (lf 1008901980485607470) (lf 95119098552453) (lf 95119098552453)) (node (lf 141300197728441) (lf 9297942731852075089960) (lf 141300197728441) (lf 141300197728441)) (node (lf 6376054863) (lf 639585916024897544) (lf 6376054863) (lf 6376054863)) (node (lf 141304224686305) (lf 1062958370958917664) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 11611234443) (lf 1135019267223158860) (lf 11611234443) (lf 11611234443)) (node (lf 128106595147973) (lf 7084369478396991160372) (lf 128106595147973) (lf 128106595147973)) (node (lf 7986798631) (lf 7674674271766769500168) (lf 7986798631) (lf 7986798631)) (node (lf 3350935) (lf 1153056755678101542) (lf 3350935) (lf 3350935)))))))
set_option maxRecDepth 524288 in
private def p33888 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x5745a0524386da0b1a920c0f5025148fe2d385a90d5d48ee249923aa47b28fc0af8b08a477030c34f8eb2a473124c253849f18b148de2fa85f71fd505de0b2802b041a05da90ac0f50229484690892151d3148d60898294a467025c0625231812e02e23a1c7570f151cfe39f85b30e8548be814902b0d76409a916c6890f0d48ae085921ea453294c0af8b768377184c0dd522786d645d2912c49f0ee1488e196822685570aac45887f991261fe2910c3970bce0eec2b784f102ad487e2b78156a43b169c357521ba432486c0b18a44a437294490cc15f02ba2cfa90bc36b0d5d48560698e4e8983130437a5213812e031a908c0db01c238fa0ffc16d03fe008a907c6030d594836150819ca4170dac1c05209845e1ac2903c0150b85481630083c587220f12901c60d0d5948061c8805b078d47fe12e8336a3fb05ac30785c2a3f703f428484caa3f307743078061036d47de3e888729073205c41c48ab915622b441e51f58e8e347a8f9c7471ab547c61f883e5191547be0fe8246a3db34bc1368cbea3d7134c8f4c8a31083224c42051e7872e105c01d83b8a3cb1d1c7c651cb8b861d64378855284ff178436587690d1609fc22d91cb0d19478e20a8636a3c3180c31c4c2185ce0be4610489f86be0dca3cfc89f0f3e217c2c7489191461d443d0c7a11121477e19f8760a3bb156c3af43a5871e0e921e0c3910781205e44c8816a3b73d1c7ac81c31e9147660b28176a3af017c04551d581ba038c7274ec3827a04dc0a18ec2a3a7091c35851cf86861d8226fc6030c6d09fe36585e10ed21a3434587690d961e1c2ce85990f120d242f0827f08be1544066913d21c244b40fe91ce84ff0d242f0844d043a1bb438c871b09be154c197838104fe433c19b87590e32148c04891d199ba344c0718c80a39f1c6c13f8336a39b0e3c2e583eb0749472e3c48349019a44f4870912d03fa1c6c1458224813b07f404e80c4a3931c543b751c1a382163a8cfc56b0756117a388c35f233d1c2e388870b0b85471e3958774a38b0d143308764a38716448e0c377088321944338808887b10f429984408ee3158432c90da871715c43b843898eae1dbc3b886eb0bc2170a049c38b06460e22048c093000e02428dfc04507691e5e00c8013018d1e5600287970f2946f6324842aa377026c22380b8a37316448dbc77b236b434c42e51b390c21f0644987c0a36317741d951af82d60af40ef81b8a31f0e648c751ad89da149a8d5c609037146561629194a353027411e80c4a34f176c31c51a584ca0cda8d1c25d059146860228114a33f0cfc1bb519d81ea04b28cdc4bf0aa546660fe8224a32f17ac02383b69027216c40947c791361f1a8cac6eb0e81464e16a8a56a323181c8c3518f8a26100c1ec518d81ee0cda3e7c5110e811e763ce87cea317027c06351898aa60ca40ad43d587320f528c3c39907ad460e3068615049143a61cc9182906b43a441a51858c861ab28c1c61507ad460630981b8a2ff05ac0dd517d81f6049a8bdc0f5024d45e62b4837aa2ef04440858022a2eb07f412651738c220f6e1cc83daa2e3457c2c8516f873218541ed516d82d618540dd516b86960e1a8b4c5650956117a8b3c4bf09e5222e1a68386906722b441947bb90fa1eea43dc88b10f51fd637587188f4b1e943fa51658ace0d4c8b1c7570ee1204644d8810a2c318540dc4847915a211a3d1c7a310691f7e45087dea2bf435c42f515d908e22b444e484f90ce213a425c7a11095456e2b99159869605628abc81310b61f328aac3492241430e2b990c2a29f15d48a751539022226c43a51518c4240d28a7c35902b1453638183430ec5452e1a58380a29318840b98fb2a28f188403d8deea28b44ec321868ca26744cc36146ed8eb21bb42a9514383fa09228a0c6050c6d18fe2d3873c8c7b18f42d3863ea27f188489b513d8b6616e4356513b8b4e16a435650e38b06438a89cc60b0e7944de34d912f226b1b14899c8ab115a21fa442c7a3110944c6869889ca25f160c34d8774a25b0d241c0512b867a4322894c2d1224f0cc4128512581660562891c16d02de0cda88fd11f06e944860fe822aa23f43143bd50c98d36432288ec4290aa5446e3ab83570d121dca88cc6210d89445e03280c68f4f1e9c3fb82aaa22b43e41ba5113a1f20dca888c3071ea1443e0be834f0449443613b910b90061fbe45087eea2130e6c1ce8552a20f095413b5105897a135a881c4bd09fd436686c86c6a203196c10a50ff84ba43f60fe834f066d43ee176870306e61d8487cd0d7100543461a2865b0d8621fc44087a70f3e20cc44f87650a5e4342544c2f905da2a2287bc15902aa0d4408a50f58bb618da879c5e7077143c63e287d191321f42877c72d05c21ad63bc86b3a18a0de2066c6b30b621ad2065c0cb00220332876c8b706e6202e3d2880a8fd71e943f550eb8d3a1cb43bb486b8d36160c39687748f271e4c43585a4a1d3221c45950e78ef6439611c88b30fd3221c3f450e38d361dea870c36b0f11437e11c887f0fcf22b43f350dd81ea008a86dc6c30eca436644090d79142227a86ac05d018d434e45688aaa1a314cc23d50cf860643361a38380a1970d3c11350c986c2160c3bd90c786ee431645588ad1001430e05b837b86aa05621bcc37b061e0de22cac42708b9164e2ca852f0b25) (ReplayFast.packedGroup 6 0x4aa4984d28b078d4c1e27890f2a60b018c1ea530380c62282980c429014144a61b69128a5ff0cc416852fda2a64bca97dd2f30b9600c443a8811074d4be62fa83c4a5e7172c31352d3a50a4a52954c43323994a462f183b6a51f1b3c31e4fc586d6452a741ce871d0611c47e244dfa276137a93cd13d25d549564568fb0a3c71e1404951c98ad20552743c46f08da3a1a8e3cfb3038e3e82892c60f036d440630a83d8915b036c74048a18c0e0f6244cc05b2521224e2fc928e910f0d1492a427f8c8609fa438c345220121be1cb92f290cf016c9544865872249e242dc05b25a521663ab91c890af16048e348558bba478a406c573224905d60b2817482f705940bd417982ca05e21d0c38f07410e8e1c783a287530e3c1d4419f82ce067a1e3c391078d066e0b3819a8333059c0cc43c387220f0a1e4c39107911ee640687b88f63219c3d8484590ce2192417c86710892096433882e8fff219c41247c390ce1f0a3cdc7ff0f351ebe3ff87ae8f33216c3cc481b90b6206a04ac887012920b6443882c9047221c41147db910e1f6a3dbc8870f6d208644988208fe3224c3f8479191421e42190c8a1064120a645088288ffb22b43fe47f7915a1fda002c8990009169643885a490a721bc2d2453f90aa14fa428c8570a7d1ff6428853e8f63216429f479190a614fa190c7fd064102563d88094800b1e4400247998f3200123cdc79b000949f63b485e124f94bde2dc868ca5eb18341e9529580b64a5214dc399053549260b4924889831d6426041778ba205da8fdc39d23f5481602d9204a37b0e6c8de438b8eae0e2a8dfc397237d44b61b5912ca3630e5c8d8518f80da463a8d4c06723511bd63ac86f4840f05b410341b782d606da0dac16b036910ae1cd842a832705a40c9419182d206420c6c1690319063e0b4818e836705ac0d943b5872e0ed21ddc3970775193e3ad864e8edf1d5c3b7476d8eae1db21ecc39907b109a60b7826889970e74265418b82d2062a3b9c7570ee50ede1cb83b687670e5c1d942c580d60b1228cc6110a3146be03591aea2db01bc8b65197872e465a88dc57122354bce22983b6845b0cc419682c8845308a4193822ca5e3018c953c60d230d0b3e20583990a220b3a8fcc6430d1543fe2f192a684870db487f41b983ba01840b591f90c1e08fc12181b88fb31ffc3ec52b7838e4ada977c5730852118a0dcc1b925db0ac419b52eb8c161cea8fbd1f70c4d4ba601d841724e946e62be91b8a303022400480c8858b05ac1629180a4ff49fc31347bd8f7a21ca973c2a309f2309a972c2bf06154b8e0b582bf0c2606d234ac5730d2949863089260a5c3217c41fc8a1107d45be037916e89df03e42a944e389de138a96ac1670466066a1d3c38f074d06760b3819ca56f059c2fb92b6a51f059c96a8233251d06ee035816b058a06ea96fc06907b54b76309873aa5b71f642d287ff10e149be036926ea5b313842a94519873201b428c83d8a4cf015c933489b8c0e0f5e1cc806307ad21e644d887890fb013c09980f3054e13e443e9294a5af00dc04752938bba13ac94947fb915a1fec19052d58bf211d41e252d3853e4a52968c03701154b3e1cc8607081a0f5a8b0c16b22c146ae0b591aaa59b00dc04452cb822a15bc8ac43b9872e0ee2964c56f02a94b1e2ed92c58c0a18e2961c34b02a54b061988246a57f0c9c12352bd8c7616ac39d52bb86d20b1c1928380a57318240f0841925411ef644c87bca56f0a7c0ce52a7872e010495352b58a2a0b0409552b3851a13b438f52b1850a09f419b520d82ce4832957c0f3023949be3038399081249ba956c2b3066d4aae11780c8a5530e441539279252a4a16942881aa54f116c1db445988b2112c2a9486d913621b42d252a582d606e2951c60707fe4a862ee863aa53f059c026920d8bfe483294ec38f00520e9a949c39725254a6e1028336a533059c2ff82a703394a5e375873aa5270114949529582ce18040ce51af8c1246ba949c41507714a461c881670c0206741e3829d09ea1d02947c81b250a066a946c007002e179c27483b8a517204440c5289800e004c943c4ed051a0452942c85b0fad4a0e2a4845ca50316e435b450f8a1e14242a9527f902e21ca93ec68d0b721c62874c06f21d149ee2f384e923cd43ce1cb90f2a4d30a9c93452798bfa13e41e3527790ee020c3d6c85b0f5949d602f808e859f184403183d8859b0b3419582cea4e700d491852718bb618ea934c16724d149be28983d8a4db002c0038126a4d7001c09452698bee015c0ce43d387320f4a933c16701e604d414f819d10fb04743ea87bf90fa1efa932c1e924c7107c048429b80d20f5a14bc29b064a0a5a8b0c06f22c1498628883d2a4bf49746068345177d497619f833b067a2f22097c0350112004405c412b825e004c095525b82d200fc0c542d785de0b5c1748a949cab0bec17b8a868e47394472786bf1ca91c7639185ab0e391a5600c80ad21ed1a4634a85a90d2149662b384b10efe168292bc4ab0aca119a92ac56101524714330821524a722943f1c8870fc5494638187071895493e0aa80f521ed49369268abd090e2aca926c49f09262ab23f2c80d0fc9492e0fc8238a49317ac0c950d1858a0b040f644e389c6154a15dc49321a10ad615d82b5066d49169228a52a48f22e40ae8904a48b)) (q (ReplayFast.packedGroup 6 0x2cd441494690f061e045a68b4f0ab2197424d948aa92f07e410a5469a8162cd41a694690aea1dbaa34c57528162cd41a69468a92b028c8a754698dee1fbca058b3501260b4c0ab8101051a2c4c13b825528d11d9e33085610ecd524e03981f0a9230d648b1548f8ac24712418c80b1061523610a82770fe21f82a3fc7df0fde51faa45c43f08462d1aa44c31704ed521e08084d4a90b108c21f54838e021d42a40c5850b4151fe10a831d04ed51f61b0869b28f7160ca085409a8165022a3cc2770ea21e963d28896a8ef210426b546b9002434ca355475835a490a3ccc79910a519be33d866f0b8551ce1b0943b8b0250eaa38c72b28df0d843bc546ba1c62d1aa34cb2528cf0da41c352e3a0924b8c7f05409966a430c5a294090aaa15a42ba856f16a22d345a48b350afa51aca378b1328ce229c42294690b1551be866946da7ba2c92a34d469169951ae2be88b5108a162ca34c483168d519e1a187090ec5502652390c3168a0d240af8b4d281250a457f8387168e0da406184870b06108c3538b2508f61e8c45993dca8cb213c27f540da8221b0c29c940d110150261a481590146430c5a287830f0a2d445a794090ac251943af914d0e022c4c9f68b48a8cb127c2b08349113a2294869882d110a10fc29c93dd164a0da4a178ad128c70c041c0546190ba517e869945d8afa4f72a2dc72d0ea122ae25e872b09ae22ac3bc543d86ae50f2a2cc69d0ef5515e12e8294a8ab152423154538bc60ee2889d1130ec5514612a870928654f5e2af875127ae1d8aa27c3731002434c9ed544da1f21d92a25c54d08c551262b3876ea88f0954a19c343286550f62b3943ca88b183c0da54438ad2055aa20c1c11fad50fe4058896a87b1dfca0d543b8e561de2a1cc89d229950de11294358bca0642a19c2770fe250c64518762a85f188436350d9a1b21d7aa16c17d28561da4113542b82fa0a4aa14c34927cd509e3838750a84b1bdc14a5423832e0aa2613c72b0e5a309aa10c42308f5507e0338022a83b1a74a0853c58b564f12608c7010e063042a0dc67f22c5506645388450b15505e39693eb27b950562af914ca8270a3438e5411a2661deaa07cc95026e3352a06c829087d502e0ae8a46a8132d3ca03c659168950161b38afea8070d349f354018c220f4a41ac83508ed4ffe2c1842327e54ff6376871ea7f71a9c3bd53f98b6218da9fbc8af27eb435c8a653f38ef620d423d53f185320cc411353ef8abe1c043b153ed8226055a9ecd3d908754fae3a893e98f4222c29f3c36b070d4f9608093e38ad24c5a9f0c7350ef14f7e86993dd86ca4f6e3968778a7b3028c9dd48378c1206d23f5c7eb106d4f5e3d088a2909f213c45a53d5904a229a9e9c5e903194f4645187a10ea94f3e1b4916aa79b10ac2a953cb914a20b421f53c9808a4a429e3c5e10e364f162dc868aa19b0da417e90cca78713b438e53c18086062a9dfc1170e4a0b2a9dec1a1048d4eee2b491589e2315a40ac4da980da0f526d0cf111b52016c02c8da09b533c446ee80571b513c46025804d009e3c42981c039031d10362069302a6a303d401e9350a7731fa411c50dd80ca43729dbc60103354ed607b8268a767091406453a78926127c9d353b180d24a9a992c4d126494ebe2f5840f10dd4cf6033933ca75b1fb413b53ab8b721c7a9d4c03f031d4e9e1d293a5a51648129c8c5eb27214e260219388a747177c8f046ef8dde09a29abc5eb008e4d5a9d0c1b704864a929cfc06b057a4a929cec0430bd20a3c0c8539b80820ed29ccc5eb008e0eea9cbc09b23794e560148082a72716e42d4871ea723011c1dc538f8a1614142a94107820e05e29c6c4eb237d49fe2f886bf08da49fa9c5c5dd082221ba983c045260d21be020886e90a310fc4168850a71307942ef9387851206429c0c26f27014e160369190a707175c1d244058c0e10129c0c5d502f14dfe213864e8f77097416541078f76041a9bec5dd082a18ea9bdc29f171d4de620d863c880b101414d53778c2a06da10fc283043d4dd60308088a6e701840475371883a02429b7c369219d4db61a88152a6d7107c25c527fa4fe0f129b4c3a522a6189a9b3c057053e067229fc8410a7d4d962f48190a6c709741b682caa6c3177c0c7535f86d6433a9aec28902a5087e10f818aa62b180c98a535b807208a29acc5d723b2455c1d35357a54a06dc0c88243031d4d562f58190a6a717ac0c752cf8f8e05e23e5c063259d1eee3dd87caa6a313b408a446786a215cc0ab446188c2151423352aba556066a99ec24522494b6697e92a889cf139c96c51958c264652323c337043a191c99e534f86d20e0a9a6c58f0f22217a9a5c0f523414d2635f8fb6a68f184c0db5345840a170a9a1c74b1f7513c627883baa68316c4345533f8c964cf604c8206a67744ec8f053398c0617643648638a66f15cc98b533588624732999c5d90c714cc62b3876ca56f015c95b532f86aa056a996c36b07094cae30683daa6533ef47da827f1f71043608680fea55300b495453278dd64baa992c5d3074d4c8e09c8f46a64300ec98fc5dd076d4c762a485a0a637181431d531983d20242989d3131f62036c7a353178696055a989d3131f614af630292bca62b1b3c31b5313915a39b2988c605252d4c3e13180fea38f471c7d5530d8ae60552985c02d0bea) (q (ReplayFast.packedGroup 6 0x536e027950ea99b120ca6d542b8b06533213ac2f104e94d661a7942a829f00cc9ac4095829e02529f0c36527c14e0e0199382a76f016c9db532580624c929f6c56f27d9465628a9194843f00fc10f526187324982432c05910c943ee19f90fa862f179418b46ef85021bba278c5e709e14d4e0239352a8170d34a0553cb8aea4f2a990c419264144060379100a493011c9245551a32e43fc112554f82b2538c05c554d82ae056404b9176aa97069c02e81eeaa9304440ad55478342490a9f0c58127c155162c083610e5652cca9d5543867a0dc2a64c3b30ae65322aa0c57d0b1d54fe02e824aaa7b06943559142aa770be41bc42a5a1a61dec3bb853b054a1feaa9cc3651649222e3c0888aaa6f163ca9ad1b50ef14ef61b693bcaa6714c429783610e5651943bc541f8492093404b941eaa630cfc9f7552f8d0208aaa96c6890715115e0be81f4862f00fc1118192855f112422b8552855b0abc18b82ac8ddf03dc37744f1808a13c2a95cd851d36072474455298a221cfaa93c7692a4b167c3c3552384e605e2a90c72f2529547e4089518aa3b001c8c3551ba51a461a8fbd1f70335224e02d8892a413180402d87d1241153de01985d723b1481e00b920688231044a7b55198b960e928b8d1710ec9545e01f9516aa171764a8555178bca088c0c75515846611d45815513845e544a083c5d504e6041aa89c7d10335544687891d8aa1f0f8c1e2550d806a02329bbc5c70392189a228c06f26ed104e2f1803b08261142a85c6d50c7154263048638aa0b1824a82550783ca4de2a82c1df0c714fe62ec93f90d1d093e021824eaa07076c31c55018b721a4aa7fc60f0d5953f6365860b23094826904819aa9f7013c1e354f98c8647f2a7bc5e308a153d615f873ca9e7178c207845188a20edaa78c5b10d2553be20d863682ef43c40bb52af809604cc95754ed8c1206daa75c511059521662b6835310b153a633686790b85539e0d28616a9cb05b40b58246a9c7453c01e8fc8a9c3146c25f852c849f0a3c12754df84060932a6ec39707361172a6dc5592909536633b866b0b85535e38687130b8553562be945d236a163aa69c07b01dd53360fc80c3299953462d985a70e3d48868a7857506b2055c01e83bb244219dc3b954cf8f462132a66c3670d4e439a3dcc7b910d1532e03f80eea993179c98383b9042f02cc0ad4213842e0c4c1095079a0f238841f19090a98f16cc2da85b70e3e48ac0114dfd87be0fb46fe54c58342092aa5cc1a705995246322842aa7970d643b747678ac24f2c3b354198aea52427e4c57529713ea66ea8fc903923ea2390c5b90e41093e2f481928497093c196824aa38b1564a0c91c4a98719f422e54c183420b32a5fc22d0491509e3bc93e9284d52f632e848528f9509e1769426a9771cac88154b986b2055aa5bc359229e11541c554b58d4e08e213ac703068a196c3b088a3114a1fc43f18274a96743143bc54b1814610faa05c5672815439635390e50ef952be34b819506d60922a56c613036952ae2ad914ca95307e444354a7869a458aa52c34d0f060e1aa51c067036552863818750a8ef51dc451549f8c4240e2a4dc78701251e963d28754a9170d040b982f104f151e6414883f087e14f426b47eb84721fac23d53ab8f061dbc8b185e127561a3aa05c78322c550262b08764a7b7068c0d68308a7730af4035917aa43f1d449f48778a20f17940c64fcda8162cd48838b4f1f9a0b4c90f8a469f9b3f3452352e386d2452a7e6d107169e502c59a8fcd243f057c8f18b4c9f9b441c5a7940915d24f6c5a8834528162cd490f8b2505fa0c04a4593b916261fc438188a327de1d8c3b38b490aaa156c5a28b4d22b60d2c3c280b324b648ac0ab92871f99487ea058b35220e2d3ca048ae927b62d441a2872d243e2c4c1a3830325c61e140af8b4ca5c72b449f38aff032e4b8a90fd21f0e060954a3c53b9868a0bf4a458b13243e1c0c13c5107a8122ba49ed8b51068a502c59a865b27720b4c8838b1305fa0c0c5928ad10e5a1884a4d87a10ea5526e45888a327ba14bc3b2510785a6196c1a287030ec2228c45287f10fc609d45688301148e2c94883921f820204145a4834b243d09d60b98211063a09d2a45c2fd0602522c58953b9a8162cd4a4d838106d64ee2a4dd40b06962cd2a08c1a104910e161a58384a80b1c0c8e753b9a8122ba457f81f927b62d4432d83450d3a50149dc852f0eca436c44e80db0fce08e29dcc69d0ef6504445980db27714f6ea058b3528122ba41a693db06822c4c2ba93ed29360c0c04987830a5952763c08092a937502457493db06822c4c2ba940b166a0d340ab949b169e1e043b7828d0125526ea048ae927b60d04589857528162cd41a6815727da1ae4296834d0f061dbc146932d29354f6ea058b3527b61e0c5a6815f148d52662ab858aa8d317a42f28772a7b74f6ca058b35069a0e2c33e85710ede1bdca348aff29325014a058b352936024ca058b3505a60c04592872d27d61ddaa4dcb4f15fe5264568863d0c42033485e5469a8062cd29edd40b168a51a445793db169a2cd43c1834d28ce2c941b2872d070e0dac57f877729331a9c5a353dba8d2217c457940b166a0d342ac857d0b16126c5a7878127ce0e1ca02836927b62c92a45c17315a14f6e2be93daa8d3502457494952816) (ReplayFast.packedGroup 6 0xc0c1a7832b065a50b40494c3f813a1d5c61f8db306d643f413e8fc8a28f1d5cac24db39b662b6a875c36321d536ce61f82fd22da528ca228195036a06ccac7860900f636cc8a354a3987e0bf4ad5514794fe451c5fd549b9bf23f840e08fbca6bb0d3c13d9616a6b337340e18dd8a2db45b4445809ca2db30fc1be8f62987f44b461f51518b6a16ec3564e6d85ca0bec54e4db395861a748a84c3f813a2c24a4e8b770d3a30fc56d8b09053a065cb0281b5288a06cc3048df32016074481a4c3fa19a2cba152c781029f19fca0c409d854a30fc04e836b167d0276af28c3f06d20274181814f2946567a0a7c09d060630fc1b495aa813b526c61f83691b6645b4196832b069e08249ae81bd02fa4d6411382910d02178427880930daa1b640fa8061013a45fc2d9959d0e3239dc7398e6d1cea39c426683e5029d4d7661f83691b6606ccaea4db3987e0cb41a7949b1b6605f41138f4b83da1b540494db3987e0da45978f4b15b5027602e809c98cf1cd408c8db2987f0a9459f961f2c4205acb0081fd069e584c61f85b50c1e5764a0f935d044930feb0f960103fa30fc17e83032c4205acad792a52b72005caab84b72b4e319c7ab55d982125764b11c5472ab5385e1f08e16ac43587cb009143069e0e1c3c381fd0d963374ac2561fa25a5802b0ac25d058d5806b0096152bca065418182fd2b1e2b6c03d8a50ac3b01f40a556159ec658543c5561b893e10fab0ccee502663c7ab0bc21b066d5856b0082fd060656ae5848adb2b562cbab09c34f021e02c40a956118112583401b8152ac1f3d2473782331eb9583601a80889c7f361471f80df1d31582e6408d0d03a23452aeac195036a528c3048adb2b3a5752b04cd851af603546f655d59b0a57540e88e9aac0f18ac2e1560585ca3f3ab00c2a52c01580e01a808aac030d3c1c08b3eabf7434c3bb55678ade559aaf0c6050e793d2e7a58b08abbb187c36255cb86ce50ea636c6a718d93d2e0cb8f4aa30301748c055c185ce2a9a156c7f9055955f617295d4a68f01849a3556d80c24a92aabcc2f0d521aacaab95229e970b947a555578eb25702152c36f054922a6ab688a8854b0a94aee4c3f869e56fc05b828904490a961528b78985f19ecaab42a5854a07f41a78c3f02fa089c328910f016e57ec19f95cf06c20dd4400880321a6435c3b2852f0ac21de43968c2e987f573461f82a498af02c41124c3fabc20c2c7a84bbba77e052a152d5cb158a0be45fe835f0d72082413583791002201c86987b7177606f40be878b201e0bfc61f872d0eee0a9403e8c5703be5802152c6971bf207740f48fe10dca08cc1524c5780e601f40f7863518ad2eeeae58ac5177601ec5fe82f906f220143e088070f6e0d3c0a681012b7e31a4abe8c6eac033ef481c85cd02ea1f1c43a86270be617c43bb55ff80fa0532ae5c33f06c20ddc40190d72b9555fe2b7957eab974fb4ae555fd891a03b2afdc36d03fa0d3c0be82ff0342089c8a186c903d957e61ae82df06e957deafb82f505be2e52afbca9d05ba2972afac33f0ec557ce3c58f6cabe31d0c67655ef81765312af6c53b0ef1576e3a586c48cd31e3c7b14665ab3a576a2d1c6690b461992118c2310eed48e60be822898cf48e4633848718d9318624f8c60abd7157440188292af157a61a9942cabcf44241c4474f8dee1d3a0c1c18305210e2e33e838aa7f7160c9fd55e58f163d8aaf1c78b0dcd570e17b837882df05bcae155e184861d0c69055df886e4132a2ac54128a957763c68f62854b11fc07642018eb6080419b4235854a08d2ad8c33f2b620ddaadfc0b72b7d576e0658e6e84630c7411882a8abb3097c87e53d78e024f5aabdd48f27aa55eaaebc10f042d575674994a31f9d574e38c8294aba304240878022ab9f0be41708a9ca46b0d4491a55cd85ee0be452e557b8ac21984abd55cbaa622daaae4c331064e4d12ae3c331064e0a4aae2c293052a010c0c747c38f862022ae1c25f004557061a790fd224609842e1553f80c254faadfc57302b556f6a8b8298ab77042401155b9849256bc12655b7884e10a410355b59f0e3ec40e18f4cab67055cad68158a68b448c9a28336a6c300fc9b055b19006435ca9855af80ce4a92ad6c03d017156ae0cb8f48ab5305f40f755a79c863d5c06a8e6e813b0274919910eab4b037c72155a384c20cdaad0c5ab0b4e1d02ac2c34f2b09567e737959d9612030c5b1559b81121082accc0410775565e2b98f9108aa0562acac4b71f21564e22a84b6ab2315cc0ac84551ead563e6dc81b31e91563625b8f56836701840d94c67816e319aac5c4b7247240c2ac4c31d0469561e1d5845cab0b089cac1c27b066d560632d8f5aaaff044c0ad557d8186121c076554d8ade5532abdc0a92af3121ca42557784024dfaabac4930d8555ce1aa80b7045555c61aa80b7224155be19f948f110e22a418c956d90160ddaab5c2010c9d4fb61a893ecaad3153422e5567869e044c05b815aa8131964a045565830a07d2ab1d5230dbd55860c285c2aabf09749ac555d82e2084aaadc35102ad555e1a79556aab3121caa95557831255560fe8226aaa702a4a6955238d521aac2e1541d86ce50729d3c4a5274d4dde2fb9376a4ff0f9493f52d987d64b62985c3e526151a560048694a993179ca64545986ce5162a87c5d52a45)))) (q (q (ReplayFast.packedGroup 6 0x5cc7a356d78cb65b5a0fdc33b04ed02960fd80a504295b9619d833d178d5b8e2fd85ff0eed4b6e0b392db03315b868a794e32a9e48c4a6f56df8686046e869811b0a764f72b6ed6692c05472e30891caadb7041488256d98ac24532b6bc7030ec15b563409572ada7107496856d180e6052ab4ec6a72d394a062d99280a2671a745ac90eb093e44cab67d47b16c55b3616c8276ad97002400c8114ad93161c2a956c79f92538c08a56c5a27647e2a96c3572a595b0e0eb8224a9cb006c00a94e4ad830d5c19b56bf830208a2b5ec5e70e3d581e3189606ad77089432196b98bca1a2ab5bc01b002a0312b5ac01900260322639c70718e55ace1ab86890712446ab58c41d03e55abe0d096ad86da450a88fc361223d5aae203808aad53132437a4e579bf2395c06f90308d6b0b8435a56a7a15a1d3485b56a58eb2099c19b56a38d2e1dd2a31c33b2ce51df60668e9c84630da4a31411f8b021df208dc2550461000e08f800302355a861a19408ad3f05a40b581ecad3b108c243847a98db05fc05a822897f731b45fd969b8d362fd2636c69d18d95a6632c940c85570464155569786920e1a118c72d046159ce1b09672ad2b2004b49d0d328755a462498476ad1f18d4373568d86d6518ab45c69704915a260d782508e0b0da418083828df71bec38285a4ad0f1c1c13b56858c0e170ab41c6eb29a21cf25f1c36706ca2f8ab40c1a1225159ce176837485570d9439a82ab27c108ee2f2823aacbb07f489082272b9f00fc2ef8190ab83073c803423b8072064211bc23b063208daad7d13128754d5630495aea2db0d741ba50d18e4a51ba736c04726a927462ed871a8ccb002c0098088871308ac113824f807e4d9204ec09d0cca573c3ab83531cda09741b685751f920cdc101954f049e0b4c17e828d2baa5a02127c09d2b9e0d4c2ba86651cda0db412e8757066e080caa78fc902124a6c89194e322da551c0d090cd05920e2412788dfabaa1e3a127c36d04ba06841649547049e1e3c3b490d12ce61b6ca6e43899f920424a71857506a64f2c127838913a2237c7b643898712008c302805f03e145b673690cd22d939b6ae7914f2cba573cae08e6d2d031e3cb3fd5ab1ed939b6b2e95c12b9e39b4332809d29c63f242ba83531ea256ac14687732baa1b2c36c923104963d5c73781dd2cfb03646dc4e6dacba0c2c736565d8cca573cb3d836b06a61d5c04e965d0aea3f24146827d0ee60cdc101954f16ee56442498b62acf70dac445567986c2438aa7fc64329fd59de39693ea8d6b0d7439685830d6959d6909806900ba1082b39c25d0046535c3059646ace31af4805566f86ca51eab36c24d049259ae0339212acd3004400380b8accf0d4c38a856d0ee5598e3969136acb715ac232854d09e55706ae09662ab9f573c5bc538387ba4e0aae7d5e5219a573aaf9c3450c42596c9f755cfabe62cbc04e8af3068a0b4c9f6962116d539b67368f50ab83573cae056658b6618e2af9d65d165e2cfc52882df2be5598eae78c24acc345ec0ab565f868e482ab2ec35124161992b2dc70127a113fe29884fe81cb03bc23880e49c6f38dc2388d8cacb3080c0569300acaf02e40ad565588de4092a59c5832965594e1b0858306ea43149ee565182322dc2b27c10102b55936623957b1885592e035824aac9305b40b58248ac8f06b4a3a8065049559161a2865b10e2494c3b05643a0123eac1068e4cac4b0d44abf81132c49539606394e4ac830a44b0f818eac7f0174909563d8bca1a32b1dc1a504951df639a877ca5371d6c94d423d847a490aa3dc69b092651eab1cc5d90c7258de2d8868ca7bf22742c193deab471d64ad15635849a091c30792a4a33715ac8cd5633800e0322b04c009011156aead593ca9c7f582471f80d101b2393aaebc57306a2575ab18c6eb0c7e1c62108c651042158be42784faac5b131c2a9418386a2043c0c1562b867a0ddab14c715246956ee9f683510ae6203434a95bb2ab5589e2c0873527c212f408c9464ac4b587c9d48290abb3523c92995d8ac431cb49eb561f852217a414a47eb86ce030c3538583090e108c3f5561782023f22108c293066e05c40fb8210aac3044c91a829704c25582b02c2e727ad580614985e52b8943962c190e4abef0d149f755d98152198410955b7ab6e0cdaaeac5710cfa1dca11ac3670fce08d2ae6c63503e556760328126aafb0bec03d814c84630d8c86987f704621fea107c1f9041d52d602e8088a85b0d9c06194b49bc310c49c142398d3a08e20a2c0730289376e309873c9b97065cabe4c3f839a3f5a2d1cddb1b9607346f0409d813a0d3c2ba85a30ee619fc61f93ca8b47430c2d1959c91bf0be446f4c3f987e1e3a43dc5370e2720fc26b45a3813a1c4c38a942d0cfe48e405883bb0b451f262438663818603aa2d1d42d02fa027433f94190d7206f43ae820904d63d6c7a38f530ba205d43e4887b0b46198c21886411eae1b4c7ae55ab851a3f22a06c49f06ce1a74a06559f8f1e458aa16c09d285a19fcacecc3f0cd150b6a16809d069e563e2ba8fc9051a1dcaa20c72d1ec14d669ac8fb3288237ba9acd3590392073c7d053ff890e4ffa9f9c58327e539b6afb8e6d172d555e02e8061048d528e24f958ca85b30fc8b6cf512b9a2e5c17d8aa69b67088c0ad4c3f869e027461f83030702) (ReplayFast.packedGroup 6 0x5e861ee803923ad5e7e437822aaf3b079c68a57998bd21c6295bc1e71a2a5e640f181d9037a4ada66dcfcd19b55e6e692805b19f54ade3e88cf91a1a4adc663874b1a3e0b3c28a8d112ede1cfabccc1e303ce1d5c4078d151a1a1d3468d85e90e96347c93d8d0f0fea172c26683a709da00c465957978d7e3444bcac60d1a315e4e2d3873aaf231d6c3ac8169072e17ac2e1578f8e9635c2bc6c5f50bee33fabc5c7471a5d5e2669584131a4d5e1e6a68d3d07c6323abc2c5cb0b92350abc1d39109564e62bb2c34d2ec95e062cd938ea2e3126c32c9170aeff016427c83c8aefb0f7c21885cf078a00041d251f78bee47daafac3610ab657d2bbdc5572a815de634e91b8aeef0d1432d9170a2db0b848b657758052173c1d35773883a5432bb8c1d92c19093e145824ea4ef00a40e885f524ee4bcabb7c29d25295db602e808aa4031804900576b8bf21e4a0bdc03302f55c06b80946eaed3072c7da576790260ea2a9ac57d2a695d963c1876eaec715a40ad576184aa0aaaafac33f2a8254dc42f886921ae202cafa874906e9224644895f4885f1c042b084bd0af2526442e885f107e435c26987630ebe0c5421787fcaebf1b0cbaec88510c55d6e1ba97598882164ababc34d0f020e2a1b9c2d506e55d560b98fb0aea7181c1e957518b261104b39573985da43b29bfc67126fd51dea0a870928ed5aa603394ecab4f0d9ca9b535dae720fbc1f490109b674d742a38db2a4234844ad355278db2549a9fdc36727f5543e017950eaa0b176ca82564984ce5aa2b11c0271f61531e2d394c6a757159c9d5541fac92507a455c581115551fe1a0947ea2e3156c8b8542786c2509a141c2892c460a0aba7d4d5148546de2be91b70b1d5d36149930705215d2e1a28762ae930c8c16557479bda07047ea571f8bba5c7aba2d45d16595d0e07180db1b193ade71480d71d6d5d060359240ae7f18542e1573dacd20562b9dc5751f920a3cb9a4fe588b63f927f7c1cf03823fbab9cd01507c6407a6d9c34f051236cab9bcdef1bd20f846f5425f84be13cab9ac3530ee55c06b8088b4aa6b54d42c8573386560c8c14951c38afa0d848e157318b265cbe2208378ae5b006400580b89c8f10dc723571d82d25c72b78c1632de15cae2ba8772ae53072467c572786c246e2b92c33104ba56e2abfc3512afd130e7ac81cf1e8d0436261810cae4736e47ac81c91e91130613084c0ae4357440ab571f80820ee2b8ec16d044d5c6e2ba914f012e553ab8ccded038a3f52b8bd5c50b661c62b8ac5db0bbe0a4ab89c5dd0771563e1a9958eae230c0c3c5570f867e0cf457b570da18a51bab85d15f0ec55826269882f905e20224fac5590aae27d2ad2c35329ae1dcaa9bc57d2a6d47560af8a3a9af75694b0491d501c235eaa80c5ab2a0105be1a8816f052a0a4c0b495d0ae1315cc22e559982d2566212fd197052d043612f810cacfb179498154f18b4e53c2387c7170525130638784c0abbf577c830559982d607aa9f8c34f27e1560e2f183b29fcb178cacc4fbf806e0a62046c063007202327d3ce6f2cfa3d5a141c2832b053e8e2bc858e9ba729641708a5a8b47374c7d38fa30386073c2d14fa79ba607440e385a29f47373c0e48fa29ba7374c7d381bf0396168a7d3cfe5038238026e9cfbf1f4e07146e957078be2189aad2cf572b4a36e27ebd7071f9e3f5c0e88dd8ae0f5c1c6f781c71bcd5c1e0e481c5200d5c162d984caae07156c2ac8b5c98a7128c6295701908a1642b7fc5b30b4e1c62454c33f115257d288ad531067e4452b7ed0d7291d317e2ad85590aae317ab7dc5892435587e14a86eb2ba7587cae956f9908a164ab7bc07d09460fd2b7ac57909f51d9e33083450ecd5bce1a293d6ade3057c46750ed86c243b4a1d56ef8b7e16b438f44ff89fe4532883d353220e496c23056ed8ada1c2c3b756eba4b64f040a955e7866e0ac41234c5798ae2cba639c5752bcd307e2f4871a983b30746398c1e983b1c0c60e56df8ade0562b5bc301060609a2062d6b7018a170ab67c06502515b362f28192acaf49240c985e508b9594600c800b2cad5676b5a959c98af5944528417f82fe315ab4ec6c1206158ce00f812cac1347546f6558b80ba58240634e439c8636e40688e6eab130024b1954398012001c063542380720222062d207003a0312136c26f04da3b82912c58301865a7211acf63046a486a899c19705ca5624a1147e1a1a6215a11ad225046a0d343f0952d28525064328838716120da48998b2e8fc308d41a693e7229e028c7e48101283219449e586f7012656ac1a68b0915e62c743f09467165d1f8612a8341292e1f8452887f12d9948969148f62a1bf5b7ca1c423596f208d486f8b76846b08d45bb8b3f06c22bcc32d96cea1bf430cac54be38fbe21c211acb7901263d8c11a942916ee5bac5f190c316122d6434e849f0ac21964a0692250d86034c18990deadd70bf4584869d21862d64912834316394fa69f48752846b2ddc7b18af316f2024c11a8adb2dd62cbc5798b790cb60d94b6756eb85fa09d458e423581260d141a58301165e08d49f38b08846b1a7432d81f9046a1f7443f949701c21b0aadfc3552b7d5ba614e819eacb707247f055498ade0d5405895489c43070c710411f86ca047a9e9d3d3220e496c92493c12cb530763808c1cadcf)) (q (ReplayFast.packedGroup 6 0x76c0ec8cad191e0ef40eb832906660f741f091f1190e32349249390995b0ef41c181d703b607641948333195a33041ee83e72f0e4e446aa924989d213ac14a9248a56f0ca4197929d8b3e33fe1c0874299ab1d6c30786b70d5a0914655846f1aaa1b4c6b34cc18706076c656875b0eb233042f785fd0bf235946b0873d03421ada660c38303b6075c6568d29009e06f466085e90bd6358c69e8749005233fa660c38303b6075c6568d29009e06f46608d3d005233546b1874919ff35948fa84f529f620743d780830a2a04ec6684cd580520e0c0ed81d71a5206f43ad87590eae307c38c817d051e133465d814101061eac40897750746357c216869299830e0c0ed81d71a521d643ab97910c2633fc6b24cad870632b4bc8861319821d343a592b71ae933061c18cad2f22184c0eb8d4f1a6132b61c181d71a1a4a741c181d71a1e32b4660813b19aa1d2c6ba92778a2a47d2660c3e9009e49dc35c8ccb1aed32b60278383037a1d643ab85e925ba0a3c6568cb90f56204438c84cd23e532b60a0813b195a46543a58cc0a5bb1d643ab8c1ea53b0e0c0eb874d1a1947d63ac92dc9a132a84683919d0e8e34228cec7590b910e0e1c18cf8935b0f84992438383b20e0c64045c98c22144439d4383935a46743e888730b9206f48fa838299471d6c3ab903f1946088cb1e51f587d201342fb8aa11a361d1ca7984111a3d47ce2e583ef253917268ce87d110e626b42fb8383037a0ca42a38169154247d41cb85eb2f2217248f99249275e0a240ad57898e8e40fa2e4c5c91a3547ce8f983f12f2e189a8f9c75b0aa2152c2a38d4b1ab2472c8f951f587062a848ce87d110e61f4c40889ad037a5e148fa978907e20fbc69d57899a1e17dc31380292a32127c68951f587062a848ce87d3102226b48fa84031a2147d6bc291f507de4a74266852d0b3e34828fac7571a6e350c3a38d491a8a167ca9483010f1546764d68383233a0fc41f783e915425e240c28d0f072e05a48fa578d8e8e35c28fac75b0aa2152c2a38d111a36472c8fa57899a1e344c924d2490faf011c19a83290fad46760de8383135a4674bbfc5f7009a067414e87591a1e2a8468d977f0e8e347c39e952929e63442bbfc5cb10ea21dc40887ad253a4c9465c84cd1966010c144811501ea331c09b8cdc95431d643ab8aa0a9e71d5c2e487470c4e347c35c860b1a4234643c3927f0b3e344a8ced19d199a344a8ced3af1936037466e4ccd81c63372610c06523392a861458c1e952f1d6c19a832f0c1a4ec412386b6935b0e0c0f28d148faf4ebca79822a8c5b020c0a18ce888231d6439d873d09ea0a749694383870607640f94383aefe34340ec8329065e0ccc3eb862b0c0a18b4164841119960e0c4d649e58e5635e24d6cc21152e0b84550441182d2177caf08ccd272234441f38ccb008e0cd419483331aba4a4c274841127160a5411592488faf05a42ef95e12efe34344f2875b0eb25e442e18d110fae0f8cbc48d1f06660cbc16481bd2f1a5e7431a872d13595e766658d0aaf1b0a8439592d2af131d64b4252d3a5a648023ebc7590fae5a146a247d799fa18040de929f0fae206c027872b1a920f1c66583e70db634eabbfc1d919015a1628a873aabc31d6c3ac83992d0954960a08cb8a72b1d6c2a8854b0a8e351469b839923954b9e3ac87570e314ade2f587590eae335a933c74d192936863a58c969aa3181c0f94d4f8eae1d1c69784e92dfd34963ab952497df1a6c5f74cff8e92358c66bc4e90e3132f63ad920299730fbc9ca4c2987321d6c3ac81690b8617a461487cf2f6930a63ac87cf1ac92f861f483ef1a6d2796199832f058e07640de854b0a9e07cc65c89e50bde18ac31686030c0e146c5f08ccb1af12f866d08335065e092419982c71a1a344465e8ccd17c24b9c6624be18542219c6148be10d3a334a65ec335065e092465e8cc51a0a0a8c27c8be10d3a30ea65ed20d0fae206c65e8cc697c31cac5f04cbd854213e4bbf8c3b24ce1a6c9498cbc999b332c6a98cbf9a920f8c64c49e582d20ccc19782c703b207cc2ef8cb90eb61d64bc885c303e6152c2a783990a360ccc19782c7197e27946668cd7192e35441f18d4499af26dc15082a71991333663f8cff07c633f265fc39906660cbc16381bd07ba18d465f8ccb1a16152c2a783990a3635e415089b78e5626da665c329065e1d5c1c08788997f33ec6648d2510ce34c24f2c54b0a9e0e6428d8333065e0b1c4d689e50e6a34c4684829f19ad32e63ac95e083b306f40ec81e3256e5e74bd097a907ba00e41948333059e32e42f5939124f613ac14a8193197e5ecc6924cbf859e32e4275927b2f1a0ccc19782c707ba0cd419483e50e7e13d465f97891a4e1944bcf4cbf8e9a341c65f926719a932e6bc68333065e0b1c65c83e1199633f469187590eae1d3439e873f1a86169c27a871924ce13b465b4cb9af1a0ccc19782c70eb21d5c6928cff199a1cfc27a926719721d3439e8d4f0b4e5eb62768718af535e7495b81e32f525edcbdc97ad0e963492bd6c3e12f595ee66a883e11a895ede93d978baf1634c4bdac74d1ae95e2e3a5978aaf671d346a757b19ab65ebe3a58d26af5b3514bd5c74b1a455ea695b80630652151c1ee97a7a5a2055abd2c5131b515e86bd092b6af475e8c1f283eb1a6d5e8e6a583e11a75) (q (ReplayFast.packedGroup 6 0x2e74449c7011745020e04187a9804a344a316cbaf0e022e9a29fc6d51ab9020e0418431086611a2235c6d5194911a60ec8c9b2a2e345a208cc9d19421d3464f408399660094a7d83bd0b9207645cc8ba701064e24bdc842081070094a7d81d90eae2ebc3808cb303b20094a7d8757175e157c2e4939d0eb631dc0418d630bea10446b595170bca1a2c65086b925b110462e585f50d82189c43a88731022205c99a977d000211ac23483c7097a14fc88241c79ade11b45d240839a5e07644a3875b0eb20cbc19981690bbe170c30486050592341c6ba82a1172100960418025135a10440e3447388e61ff2208c9ad256d0f0e194832f19fd071e3a68d32838b20cc9124083af5234ec6b28d3d135a17243ac832f066607142d3873b0e7a13d428a8cd1058e020c6568c8e8107016469485c9005204ecbd980830f52205c1e383c30bf233546b041c5af5234ec6b289ad1a5234f401281d90eb61d640b481c70086071430992770b86481c668973f191e04ecbd988be838b34a42e481d9065e0ccc68081c5191e1074bcf8cd1058e5ecc9bd41c580b600a40e284110c1635844498cab12861ea431649438fa2205c42d92952402334414e84f51841071e6948d3d0dee07643ad87590652151c199854f02d20a542798cbb032209c4268800f00722e1c2e18c8f0c2607146804025804a34ec68a4025804a172c2e397851a7e549c6a4402598f621d4439887710221eb468d89ad2f5217240ec81690bd24e740e38c791a8a348c65b8943083a321c0278025190705040414943902e1f443ad87591286170c309860b19fa350490286a7276d31e60ec939d0bd217243ac87570e3213341d391f300624dc463c4c7b8bea26b42e481d90eb21d5c68d85e9273a071c31386b91a4a1c642668d491a66330c01883a7102a1ebc63d8c99083a3f346764c7b809e54920e3c1d9273a17a42fa89ad2f5217243ac8757038e34c46918cb500621c6426683a7101e205c63d919523ea332427a8059078d31ee2fa83bd0b92076419783332f3633ec1e381c909ea320c39f979f058d071e2e481d1038e31ec63f841d19b531ee0ec939d0bd217243ad87590eae05a46628c9718f24654309871923ea31ec2e1851f026a234a662c5c9198932c67e68cdc935b2a8468d97a91a3e34ec6588d15135a53d667c92678eb2184ca7a49ad95425e1435c85c924ce17240ec8d0f135a32cc9c385a726e25ef464052678bea204443a862703923204662ccdd083a3f32658cd3b0b921d6c3ac8d252f7e5eec2fa97970e761cf427a8515053a0afc658805b2f3a4804357881d045e499a658ccfd19623314992805926115e5e69286131a16182c3098aa10b9234ec69297bf2f765e7414e873f09ea5e5c900579d95423494be0805b0b925e7497c9797af2e2062be0d7970fa55e7602d8aa12f0a17d469285c9033e5f04bce88752f2f2044bcb57c18d3e35cabced79d083a353c6b957bb9a7a32ec992880f0fa2205cbe085ef0c26182c6808d6100b6480490284f52f761cfabe0c7590e761cf427a82bf24023402bdfcd3b0b9207649c382890b4e0c2415f93711a2a326468597bd83921042bced79d0c4d5eee14e86a7033d5ee601c82892f6f199408a57a9af522a8469d8d152f6b1d1c68d57a9af5234ec95b8d66af671724b058cad883a32b2bd4c74b1a195e863ab8786af3f00e420e9274af3b32640e48d0aaf2f35dc6a489ad19854e1e0219386ae7f107404754eb9ace1d1c6bb4d3b883634ea94fccb3273a346a924c1c5253d353e353869d18a934ee69d86db1a4134ee0ec863c8b930f746a7924929d6465c2e48d3b29e632faa97c75b0eae1b5c3454d3baa5e0f9c1f18d3aaa5f32341ef8c868b93353c1ee94eb232e17249248c8b1a6e0fb46a594f31aa553ae9248d4f0b920f740ec952f0c7a53ac9c58d112c7b3204af0c3e71a2554be92485c906520cbca7d952f2bc20e1ca79c59f29e557863ab8d530db61e22a97c1d9249253eca9784af26f154be6a7924929f632fca79c75729e553ee0ec85510a8e117ca8b845ca9e71b6c3c354eb83b215442a394eb26a6117c36b8464a9d70cd4194952ea49334542e48d4f17c20f748cb91f1249253ac2cf8c98a9d70fa42cf8d5297c32f8464583e1190d49268619248a75f1b641c3524983b20f74194854702ae5bac089852ca3e347c464683e91a95353e0ec83dd012135366a68d3d07be35522e4c3dd0b924ebca7945c9a49253ac1f881d90b924d4cbc894fb0e961d1c6a78aa10fae3562a7dc54b073205a42a3875b0aa217ac8e581d926a61f5c6ad45c98eb2350c2e48d449a871d2c3a38d231542350aa79c16929d6321c2f5854b0732151c3ad85512396325c6608c8f07ba4e442748747192953ae92483ef07ba32049d7c1d901194b760b386e9054e1694933c7d9033d492668a8cc182d2177caf047cf8eb218443e74383a2c253ac88041d98706076468843838706075c0ed8169051e17a46604da1809604ec65c4cc19a2a34343a68d1a995b3f346744c1f80524cd2147c75b0eb20e64b9f41d9995a07646d08c8719820e0c0ed8c8f0bea075c64181bd0eb21d5c924874d192a326460f8719051e332c2668c790d724bea924c38303b607646568c8f03ae320c2f492669b430e0c0ed81d9195a323c0eb8c832f22184c6d04cc18706) (ReplayFast.packedGroup 6 0x347a012cd0f070600942e483a3128a330468a86c1183e204443a8946804b345c235838303b2545c2fc8169128a179466080250ca634f2235cd0f128a330468a83a3005225141c1847f29f617242e591cd101e20443e888750a7e17c423585190d725c1a2f8c53f128a0e8c2f88d030bee01340ce829d0e5a1f3c81f45f1928a05a414785e90f5114fe4a28cc1074605a468a8d17039217941478cf8874725141d18c808a330e643ad875902d21794bca85c2874700e40ec80630816023a1c1c945198234541d180250a320e0c69b8d41197a1b4c6a443838a320e8c1c1853e8b8f017c044453f8eb614fc3998c930c1a1ab43698c988a7f009464585c9083a3f346724383928a14641d1853f0b8e17240ec8383154217c46b787310d7234946b947318eae1cc468281c926ee21d4408840311265dd2398d161057e5e322f8c75b0c1a1adc356822f0d7222fcb9485c91a1201348fb43838a320e8c20187af080618642e481d9065e0ccc69681d10be2463c1c182c719a62e3c1518c288be31844bc74519874614fc2e386190b92076432086bb0be2250c4a2894b1a1e3204686960b071e26b431388770f5a368466384030a26250428c8b9f10da1cc468f49ad8be21aec2e385c910ea189c9bb81d1117e33ea4a5c945128614fc35d894b10e61f442e48c81117e33e40e4977e929714fc2e48c81117e251e9bb8cf8928b00946884943804a3444399c1d90e6522fe30a806f0806461a29fc0251a22330468a83990eb61d640b4853f0c1a170c35685e50da635b23d7d0e9152d1ea66b58747233a40fa29fc1690a7e1ea45d1828e8f53076467c81c919021cce203808c8a7f14fc01281691a7e1794329cd43272914fe29f85c91a3217c497986b91a4a348229fc5c903b221d44088d172a2e326c0169519085a11ac36c8d20874700946a58cc11aaa0e8c0128d4b198235541cc875b0aa2152c2a381690bd2472c55097b0874735643a3919d1ab5009601287a881071d6c90740258eb60e8c01286030d5a1b3c69040258746343c29f8431086600940ec80832a2e1b2c65240839a1e14fc2188d16804b0094a7d846b1abe020c316c75b066a0cbc35680cd0c1e091a29fcd150746343c01294fb0b9207643ab85cb010632a423781c718ba20644089519074200c4380929e8107076499e8cf9010607640e48c8100ba508a208c60f0d6d0e8e68c802529f6343c23683a30822345c235c75b0eae5ae21d1c02529f6343c1d1846b1a1e0764a8b853f0bf310cc64d453f9a1e11b401294fb1a2a172c1de85c918a210842fc83a5102214fa2fcc1d92a2e00b464d453f88da17e42e481d910320f14024942288d70094a7d8d0f0dc20e8e2ef846d0eb61d5c1d1868b1a2e104621886bd18b50e8e2ef85c90eb61d640b486b9074610c42198d1703b2545c23543a398b631444f886290b85020e0418d0e838f015423792f881070094a7d83910b9207643ad87590eae05a40418031038e173c1d185df082210c45cc8baf128e25141d285c3101e17bc30186050c522eb435e86531ae21c9c3c944118746177c0e385cf010600c401294fb0b9207640b4841125ce13341d38aa1101e205469388170f5e14fc6468039083e49d498d8ccf10ca356a29fc04f19051046080875b0eb2151c3ab854f09e6356445f84d10c5a2edc4a586590b8618a45da43a3838e020c0188101004a53ec2e481d90a8e1d5c2a783a30bd213cc20885f508d235642688bb7174e196497d4469a66a454c61044119aaa358c21884d1174d0e8e0e385cf010600c401294fb072217240ec875b0eb21d5c0b483a3082235542188baf128e25141d28bad0ca6170c40786bd0bde1f446b0879323fa182c6808d650e664a52208c3a3038e0094a7d81d90f5210c43608bac8747071c2e78083006200942e487590eae1ae468a85f50c4e4bec43a84cd09a2204499a83a2838f020c01294fb0b921d6c3ac8757038e355c2f2868b0d7214fc6aa85f525f6133426883a38e3235620e3c083004a53ec1d18411128611a40ec8433174e13446b581c72672358a4a1c02529f60e8c208808303b2250c2198ba709a2346a4a1c083004a53ec1d184110bea04042e481d906521d5c1998b9d264a13443a3880f176e2e9c97d88170e061ae42428b8719464814a7a829488231d643ab97988747020c080802529f617240ec85470a9e13cc2f48aa10746104428f851d17322e842418b9a882317240ec841112861cac5cf85231772120c5d849438e562ea2208cd1f262234521d1c4cd0eb61d5c2fa92fb0d721afc3458d6d1a5635a43c3874b0a3a4c9c81f4083804a53ec2e481d9010613343d48411005a10cc5cc89470746147c291880f10222ea45d587d110ea1cac4a18b91135a17d496c848f17492e463ad87590eae05a42ef85c30c0a18a4345903e928717246108943135b35948fa873f2ede3402208c7a903b232cc9ce8083099a0094a7d85c90eb21d5c4d68b91082219442188b990742147c2918811175221d43958c211ace35943c392eb0dc130862fa86c125e510460ec8411270e2e8e2f28d16882307649ce8b9d135a2e8ca8b8410974734ac3a68d5e973b07646b5951719412e462e585d31ac526b623489438bbe17240ec875b0eb21d5c0b484311732251c28f85230b862ea430286290e561e1c6bc48bf8eae))))) (q (q (q (ReplayFast.packedGroup 6 0x26dc49c40cf9a4a44242cb85850b920d2c0ab86a30b6a0e642df83970dca024c1c3926527120da439d89370c6a26dc06790751f06425c70e83ed1f99033e3519043002e00740678ea1138311d448b4939802e16d48bf801d019e1a8c1cc90c1214a3af4a8a8ffe926f005c00e80cf122e270449c942b126d270600b85b522fe22fc351839913823a0c351839903822e947e949c18b6a16fc39d86a3136e38da45fd7471f611a8e2dd85b522a21a8c49288bf0f0a270245fc8bd0d4624946958ba7117d34b62af84bd020a51da695c9330d4624942b49151003a50f41ac8d298efe0e2cad94d278e561604a134c1f8b2e08ae1158c1e9a4b0cbc19483869a0f3f3c0e190068d471a8c6838ccd1ead06e61a481b88d471a8c3d44d23893a128c4ed4d0baf5a0a42684d08121320f8c715449587320e5c24a902720260f8480e456d868e15b2683c6970d4611fc68591510da6341c3668d0923720d6c8b54d0b92121a5c8a886a308fe1b4c3668d072e4e3426a0c8caa9a0f5bc41a591510da616ec2da93e70d6d341691196969a0715f43ba49c18b921ada351c7ad22a20e6c1cb86a32e121b2c81846a3a2a21eb42dd85b50da612b435b86a30b925bc2351d1510da616d42dd86b70b92454436986cd28321a5c681855b23720d8435189c09473385451c8e1e9a071a8c4f649ab886610c4724438d871a26aa51cc3e11c61258e4b18a3912e619745014cff9472527c4a94cfda18612da67dd3cb19ef13b47e44cd38b6a16b41cc8017001e0e5c6694ce99ee2391c7c44ce1aebe164a66dc319061e08524dbc72d136d3356012822699a718e4acd41b9973206e48964cd1861e50225f0cbe12f0d30a68668c28999f009419a8329044d2ed62538bb4999b057c45e4cc984ba5902351c3970d463de2661c399072e330c83c83e1198b0fa47064cc387320e5c8378941212133064168862997f46b47e44cbd88820dd265dc58b196f4fd442f4cad8cfa5062655c55b0ab2280a654c491142532962b9910899473f242d693cb0b7e4acc049414f829e453a650c7072209327e2ba835928320e2c64b4c9d86ae506a5d5c5711755325e33f954e99270d642ba8c8d803a553a5d8c39b072e1a045d84c8b8e063d7a643c4852909320e34e8f5c98f71e0463cc67f294d31de33f955498530dac2d6800f060206841c0912d064e064c12481ed0d9e11aa610c787070d28ce1818092945750fc3aa49e586c227920a7c00f003a5d5c3c0814f0171285e1ac815a8adb0bf49a74295868e0a521cec397073a1c542b684f293cb0cecb4a967293af1e3c11a499f86560e024ccc33f222526263ab857522110e36380838c852b097417e8294928f0cfcafc486584ba0bf41b482c68d470e647c2894707c23e5a267c367236d08ae1159108871b1c0c4cc422b8eae16d42df822b071a1cec6bc87010e5628aa1c6c22b071a1484194802506661334010800f072e35242688cc3022a0a4c26787570b6a16fc3808a3311ce1a8c392873d05fa275c1b081612a6d1a8e3ab8329004a0ccc1498cf707320e7428d8d790e5a53ac4de91af083e0bfc6858c990382254a1c6c75718521c044f6422b872e35242e9802506520ccc1c68c2113320a4c351822b07ba30a2115c4f5072e35240128cf700660e646a985b5073a08ac4078815102e1e740bc81bd2402342c933939f0a351a8e2da85bf142e1cec4f2438d872e0e742798113071a1a8c28f8c2913111a8e2da85bf0e7627944cf438d804a33dc0b283971a92174c1cc8d530b7616d41c68021002e16fc1378d3318ee0f7428f822b0e76203c4098d790fa2205c2fe86e910ca214c66c812d057a0a74685805b033e481411786a30d6e35ca63bc75718521c0c4f64c298732354c1cb8017001e022c65f4c21804a33dc010800f04d609cc08a8cc2983f0e6c1ce8d770aa52ed62488a0e976315cc05b8464975f12742c84bada36a162a5d5c39b072e530a5d4c8bf12652e9e0ae8908974b2e9423a846d1d152e967f9846f1d1d034e06980d71af92e8e6c580dd1c812e86861868c92c7258c4fe866112d9258e32c865b12c52e7e2a98b9d8eae1e225ccc36b23dd2e462fd9366971f4b8426a49ab94461c1c4d54aa188aa453a54bd4252e9527c69849518935b1d743c348bf8ad226b41cc8f8519ba1d7445f85b50b5a008400b839b0b7e0e742a98585121a148c39d871902523e7c7ce8f0b09f21c0450b49ad99ba224a4a5c56529b92516395903e917f252c45f839919ca0f841ef894719d122fe4498945117d252e1cb8ce111263de24a3cf6307ba16d42d686370db63d5a4a2c399072e3de41ef8f84928716d42d6863692830fbc70b4911a1a64fea45fc73319ce3e44449c59d0b3244223ebc36106e91ebe21a8f748f5b124448b47a9893a2442399c59f0b2e166c6769108874f11b41d3473189a20ea2329c2b725d917e62d385b10d1d17c603092d68b930d2c9f3453fa6ba5cda28cc3450cb6156c3b2446b81260e041a68786874f0f7c9d28de08747190c90e868a845700cc1d341d98ace5d92012c22b004a07649a987d71a2508ae01281d904560e0e20b8090845732040ec822b1a2e545c06f8c9a8457333464081d9004a4d4c3288335065208acb1f8ca901b63372147c065242500964a28cc11a2a05a44a28025051e17a468d8747233a) (ReplayFast.packedGroup 6 0xccc2ed8d0b13a123065c082e1170522f601b91d69127224c7818dbb02663b2a449cec31b2e04c46d247ad8f5a296c1768a568f5b0bcc17c8b828f53003c2f294f88f33002c93547338946164a351c1650bae00cc3cc4473a90e3f22010c841105500762c084bd0aae162c42e90d3108e1de43ba84fb063611ca007c021124a003c3998ba90eae224c00e400f801e1a8c5d388ce8d47057445e43998e02157c45540218d463334afa802107325decaa08593144627d423f84a7175628721cccccd117a21a4405953a80433334afa802111ce0be46549730804333341cc80212e5e164c23f849113260cecba88bb517561ea236ecf8b11a63dea351c00f12110e7625385928733044c1ce40cf86760bac1ba40218042003c17c82f31305008600788cf05da231a00ecf910dba245a00bc4f91ea9003e0678925199a1a8c010801d002e031c0678925001e2ed41cc90c3096e39d47c589c11ef503161b480c48b7f0bf48d145bb8afa51622dac4a70b5b0d9cbbc457786d6450a1c6cfdf0466410a0a7c57d175d003e0a780cf124a1eb42be892b002e003c1c6802106920da41c08301011243342d681912d2e1a8c2da801d176232ac2c8885f21ae15dc0639227036e22fc36d91da8aef254c8a6893c871b053c06789250f5a15f40108bb119560e340af88c9092b2eb4a2e438d819e24940a78021176232ac2be87ad0b22217486980cf092a2492062c2fd0f7500861a5838d0aea32340678925199a0d2c1c685750b761dcc06296ef019e053c010836905fa11aa010c021019e15da2ddc02115420e36067838d018a0084296841d095a033c492800f003a02e400b8ccd018e390a1c6c8f1019e2494010847f018a33342c9885f21ae16d42d685bb0f0e0e3431c8cfe8b7714641a293ef14390e3606780c50f0e28cc2d685bf0e320e348234397a0125da46f840c5818a15bc1a5801d2b6503161a580cf124a0e5c66693e701890e5e1a5856f02ae00848ac8455019e0e5c256878709da1dca1cbc5bb001e005c0458399072e14fc48645bb804216d42d686db29dd15de492847f0b2621748698495a8ba240a244d1c71a0e06fc61f439ba8ba08ae8da9498818b16d42dd85bf0b5a031435183991f363e144e08e7c8043122424a822b019e249401088c111ee0e6c4b68ca5094e15dc669859310ba434c1a580cf124a5164a2e89552d1a25721cdc4950042230447b80cf124a0e6c1cb975712e6156c2be97090ca2163ca6a885f12ba435c8a691dd12b21bdc380825d05fa48d44b44021804224ae0678ccd124923de067815f1249117e2b9845e8043008449580cf124a1254bab839b072e5c24328822b194a15dc49988f7142524ce248859310be435c499855b068a1d92469c4751ce91b7635183991f0a11b47cd40218d72033c4928bb5092a08ac65284950d72122435185bb0b5a0e6c1cb854108ba1a346698f8b1272328c06785b5004216fc1b58c29219e1cf4b638f8f0a3e26da244c90d0dba234c4a184891985234e24a801725a24cda244c0cf124a12242508a0e8dbb125446986dc91ef0d142ad879f8f3e1d92469c39b072e5c241a58573019e249400b815725a2128c1cc839719861b5468446dd819e249424a975707360e5c4b089ed0ab60d14b8486510eca229c42280cf124a156c2be88d302be163a24ac0cf124a252c6918495205216ec2d689370d1d12564c786510d4648bc4c7894b0d46194447b86dd12f6033c492849513f91b763c086dc91ef263c47b8962931f19444a580cf124a1a8c2da85ad13b61b8c3c08cab0c76263c4b9857d0b16217442f90d321ae4f748a6895d26de25624c7c0cf124a276c32886a30dc61e044a585ad0b6a18ec65589bd140615f42c5885d10be434c86b93dd229a26bc9b7898e937b16b44a585b513b6194435186e30c7619843c080cf124a32ac2be858b10ba434ca2e89bd13d30c0497149db9296250a4bdc96113b619744f4494b8b7616b44a5897b0d1e2e848148be1174a409a5f0c6a320552e96007801d01721aec4fe896d0152393a5d0c00f003a02e420f85bb0b5a25ec347894b1926258c72f8e2301ba3e224c4c65d283925ee4bd800f003a02e46bd497b883e23da4a5c0cf0f52249249bc14f0d2523de35185bb0b5a1b9437087810d25173e1b386a701864fca115c54b0a8e16d447b85cf083653cc4c490f50455173e47b8329065e1d5c2dd85ad126e25ec47b85470732005c007839b072e119468b85cf07ba252a2e7c42d072e343c1cc8d151a22173c01286a3002e17d46778d1900661aec9b481bd039e5dcc640497b92f6151c8ac498986520cbc36d838692f7003c00e80b89297022c5f04937a75e1a3247bcd130f5b033c3d68924819f16ec2d680cf0f0a1e0c2ce85990b3e23dc346894b12c6345c88448f78692033c2cc859d0f061e142dd85ad11ee430c34548f7a2121d1619a8cd4819f15a4067438587ca0fc470540cf8b7616b41a58157019e23dc1c28ba10d150e1649b89890b0a16b42df81d925660e141b485b50e8924de2dd85ad0b7e0daca1483850d1a4acc0ec48f78696055c9dd85ad001e16fc00e8937019e24ac00b801d019224e448b897b018623da4bdc6a31d7524e634e869b12f524de1b59429070a02e49598c1f1295033e2e48d25221216142da85bf019e5a5c1b487458e8a)) (q (ReplayFast.packedGroup 6 0x5c724e2d47b1389034e0698ba2975f0d84a0a90f9019d2e9e006801b287a0e2c05c496f8eae2e9a4abc9570e0625ba5d5c8c30e06238a49dc93b0e0625425d4cba911da23cca15891297530db4a724ba786b2448a50fc9a70e0e287a4cac70113292e961b48ba18696448a5cec16b1e9205a47a3816b23b607049328db893b70db40fe824d06aa0cdc131826513b602ac0588022972b1214a104b858342468a5bec4a709222af2550c24d127a091a52bc4a709222d923a2c025066a1d1411286cb1285288e21d853d09a92876102937e942706c41254a0f86765ce2501c15d2a7527f63dc80ec93eb0cfca268376842f0d642ba8111042d27b6344957093bb12f42c692e109ad276e0fe824722421ea411243f989f20fe24e8c14d0f860dd24e0c3530edd06761b09536804f009c0e0804d2a220672110c21b04420cda4dec2a3053e3f7a150cf1d05423c3a41cc3e5095220e497c49b780ce4eca4d7c097007a003a4c9c05d25a126461868f50931f01a41ea4985ae863ada4c1c5570b1d251e19f93ef21f2251a4bdc4bd0af213f244cc60b101e1f4440b92090b7222624bcc0411fca0eec2f3877292e7191404d842a801f003c86e496d801e5c820b7c00f02dd25a600795a492c7003cb764961801e57424aec00f2b752566007956092ab003c9a24953801e57224a5c00f2a99250e007941e927b003ca7c466f801e19ba49cc00f2a4524de00795629267003ca6c492b801e53a2492c00f29ad245e007917683ff003c0ff4909801e47f2385c00f0e15170e00785c28047003c01148c787225daa3a1d1870b6210aa1e1c787046909ce2758528810734840418273078632c495b87428f9f13ac9a547438e865e943a1832f06660b1c3e788c7122e24246ad83eb1a89242648483eb2f5d242648b97aa918f1d0c1978333058e1f3cbc548c189d646823a1c02506660ca48f88619121249ec3ac832f03da0e049748743058e5e2c39e873f0b4e14748f3489b8ab615f4a9b858f061e5c2a3cfc55b0afa1e7a1e1c3c31961152e02c927e87873484041827306520cbc1e1929d0c3243a4484803b00c2022a208c75b08210f0e13990e923e234842cf8083078512062af9476874f00ec1da42739a2a020c690875b0eb21d5c13983a713a253cc665854b004a343467789251902344c0e584808a97003cacc960689032e141f683e71a1e4a8c68843a7804a0ca419983a684e73454041802506520ccc13983a7918e0a4a139c00f1a42020c68a8273065e0ca41c0875b0aa21d642a38757074e017ca798b9d0f161b542a5845d090223042e18631113523062a3832900be18ac44dd2d702ad152e007805f0eb61d642ee803b25d20ee495c862b0a3a2324b1985c2874f003c19787591a42020c139832907021d6c5ce83a70bba4ae42a5862b11f6170a2a5c8c91a1a395446043a79a420cbc041832907022e7444d854b0c120e9a2a5c00f1a42020c13994f3065e0ca41c08b9d0daa151c2a8845d0d9e226c240854b0eae1d644e8854f09e6009419a822724be1d6c19985c30c6224ac16382cb00c253b4392824d24e6240c5308bc9178a2efc17c93d69257003c3ac875b29e61b542a3855108ba12042e186312ada0e9a2a5c32f06520e045ce92930a96226c1d3c6cf0daa53cc1d388f6890326144c589910902344a139c32f06520e0401283350aa21d642a3875704d62744139929329e62e7436a822708ba5cf49688272924b00946868cef04de346a139c02504e633c467a8271195d09ce8f6826f04e632d20bbc5d902ed240e0128cef1936083468b45f196ba0d1457543a7874e34422a5c06103c24b5a0cac60903c255b20bbc6d50d19020e4928903010634840bb8cf9032a32042a3854f0a960774030950d0aa217c48c4419599ba3f341f490e91a2105de012819502ee07bc66e88f702ee32040e1859f125634448ce8d1f19ba065419783330a56144c66382d1054e47545ca492b87d23f320bbc8f7038617dc3ab8cb10b3e1e1c36986d91a32345c295852d09ea05dc688805b07c2343c48b84eb1a3632cca8787c50fa2205c9db86a7079105de0e18063233a144cb018d1f198e326c0bb92689207240c658492581063452481c0831a2a020c689890307d646746878d1f2f6a245e3ac87570bce335a486d6fd10052426bd18d4c9207345468983e51a21234e01a88cf80c6022a041c00f1a42020c30481df2a1618f436d85470aa21d643ad816b0b86177422e86cf21d2344c68c8d11119e345c687846d08623142041cd210eb60cd41978083120653cc46949038c0e4ec436791d291a7234c0f491d091a7467493786072546542c938863b0b8a151c2a8845d06660cbc16880250eae33e46898d1719de346468f8d0f198e346c0b385fb0c8210c4019838f054e1ba461888530e025d9a041cd211a2253cc041863d0d9e499446943a799f2344c68b8d19074e343a47bc02519dd234e46988f1804a33e467781c11901234e19a832f04923204af08b7d11a62e6a041c00f29e634443ad83350eb20cbc0f480830d9e18ac31882490b863204af089dd12f2234e3538d18810707a4a798d11010658f419a832f0492234c68c48e791ce1a9c34d8bf891cf2fcc34e8c6a91a7353c5f78bec919f343c1ef8d1291931d64197833305920b1c3029684918f00943ac83290eae) (q (ReplayFast.packedGroup 6 0x3401141078442063a023c0572531006e0238bc4801b006c00685c1248e2e7200acf0f03863c62006c16b003605a424481070b6e06f42d786390daa05b400682f705e20bec4618127119500360068015003606f40448c76824f432c09345c1820e006c0de85b7024e0d2449f810706fa2e82083c01b02d605a4a4d88ed037a16dc2d7841f0c7500be017810682ef0d9c873416f89ce14a200fc15d13a1006e474801b02de491a00dc01f11d205bc0bb93ed00360bfc4a889051172240c47f41778b5e170438d892f0d1a3d7a0b7c5af024e007c2e0868b19520c0c38d8301124205bc8238bab132a05dc517416f8b5e170438d81270f0a0df40b78d1b175628be0af8a2e9953049c1a4971d02d605a47a54921824e0d24b8e8cdd1ec624845d04ca58e5e3d82651cfa919463fec0e08e2c9947073c0e18de292232444400471f86a61c7a64dc65b091e156c86d49ab935639123d7cce913561eba4c5c3670ab6262a0b7c3552245006e2d7800d002a170400d871902dd324e1af870311513236253977692a316dc2e0873d12a23d82641c72b1ec131fea98889d21a651ca63ed1fb0aa531e6176899898ef05ac0b48bb098e70604aaa4c6b8ae21dca61fc72b27d250ea614c5f529b5307e2dc868e8bd717ac9c34bf98076105c9b94bf389ea4aba5f7c5a7076d26de04b89b6820f03cc0834bed8136111c8de4be186b25caa5e4c44f088613742a94bc585164d925d9c4eb1fc92ea6005800702592e9e2cf841b0a55255e2b58956844300941104ba58afa51c2398c0310e6125061f58940970b0184bb845c7806e171a2dfc3690b7d071e1f281c6946b1764a97417b8bae05ea19ac32d066925ce2268972944f19d4abb4407880e4bc250fc02518f9285e0128cf294170b6c9f549ff837a372a4fcc75718e5274e1b695e6938b0d8c89949bd869a4eaa4b6c35112d926ee195972493630d04b6b49a786ce43924a9d79126ad0cd619a895292ef099437a497586b2565ca0c496f8922129c5d949658ab62b7a4adc1fd2da9252665e858e92431b541be969e8d17007c34549138eae5b02476c16b178a3f840e190388b7b1a74860435b8f1e506200fc01f0b7a241200fc5bd003e25d41ad46b385aa09540fd435b803e24841ad891306b215d400d86b32b6619fcb8e46b3a1862ea4359897712b650ac4d846b385c21acca2e435b922625bc1ad8169124e0db447688ff129258aa489c96f12260cf400f89650922269c4764965803e282c4b284a7134f430cac6491386b6244c1bb492786ae31da2dec01b0b7a1e04bab834d0aea31e4ad945bd92de0dac2de8757174a25dc4d385b70b821cf4a2045bd934e25bc2de85b706d61abc6418926934f007c490815f1171198e2488662803f006c2b38359003e50f469449139002434c4d38912803f007c1b7924712de0d6c45c82f9124e0de440090d321c6244a4d2c15d1ea1266eb868370803f007c3c18904803f4f2c006801f13364f8c943809293370d648a7899b283219444b7835b134926e61b682d093671b3412549a7acf2249a4d2c9c513a5268630f966293371dfc5d3498b894e5de24bac90502c624824a7cddd0386386249fd71d2a1624fa4a4d45f1001251e1b0911492770bfc5c24935838631fa448c55f0e0222423a0d15f1f4505de0b58fe10b6e005400f85c10a3a04b43a08f1f20920f6c15381772049246686b94aa9207251c48c48fb84663f52479c751287e0de2471c5150a550a862ba8a1684730dd4a1f875282ef13e44d941278b8205dc1b485b70e7a238c11c836b024e0c0c474872d02d63f7c0cb88f2824f17040bb83690b6e1cf4471816b024e23ec48182a11e25240e15389bd1f9d23ee80689bd1e39049e00a801f024d238e0bb836911fd0e362ad974a847308e40bb836b06d2005400f88ed11f623cc0fc8341024e22e41b488ff05b209541ad85b70b821cf43968d1d1ec23c743fd8131275908e647688e30b8205dc1b485b70e7a1bdc9e5836906d61bdc0ec892106b616f42db878106fa485c47f872d28ba22cc3f4890302d625d44d281f9071a08e2481c72d05b64032471c68d125d1d9626e84588d1b1c0c47d41778b5e00342e0801b17421d5c2a383290aa224d438d89490d1a0e1c3c380831a3626540bb890312ae02e20bbc93517421d5c3b289a70b5e170438d8329070e346c4ca808307020b4c2de8177127e24ec28f830111c6289cbb089ba8ecb2e8449a85af0b821d5c38d894906520e1c34687871a361c0c1c0894f0ab60d144ca80830eca1c0c3ab8995010615442a38d170cc2262c4abc4ad2b0d1d960b5816d0ca21b2c3b28249113a25d4869851f2b96266a4a7c5af0b821d5c38d85b702d226845178cf502e6253c180873d13721cb46ba468d97420ca41c38949126a16bc2e08ba10eae1c6c2a885470b7a1e14041868d1a2e27e42cf845d0756265468d4949926a16bc2e08ba10eae1c6c4ab8d1a926b433c5d0832907022e844a4893492a31cb44dd4949974205ac4ff88f0926b0bf416993ed126924fe0b581691a2a33bc0e18cf8926b1d5c4a88949126a24fc1a2962093ff003400a808893f327e451a865d13fd27e6330865b13f1265650f870313292f160b48fbc976b0fac9b44bb19f56379c0e08fce945f26843818a2e974704fc6c8468b8b7a16bc86183550d16) (ReplayFast.packedGroup 6 0x1e8c23b869b18ee28da47ac4fb072225723ffc4fb07ea1ffc2af857e8fff23d400f4021803e0fd43ff855f004223d63c1893080430fd43ff855f0f6200844f5848d1421008600f81d90dee0d343ff855507ea157401087b1071e0e4498b810109b220f442388f512ba27da47ac38b1996279c2468a0c8fff008448f857f87e60c6c47a44fb8042247a1fbc39507220e4c2bf8477299e13ea1fac0210f62007c1fa896b13c628549f688db133a0bcc44a8a290e06505c4da836907ee2534180914a87ef0e3c1c880810c4a0fdc3ff875492d7007c1fa891b27da25ac1ca83910e5613ec42388bb11fa22344b8c2f3294125ae49888958f0633ea41ac2f30ea10fd60108581123d0fce1ca8391072616045e24021803e14741c78895106a00841f989f311aa0fd440f883f11de314c50043f3804220d400f851d071e0e4c1f988d907ea207c41493bb014610ec21e85610ca2502c51043f3803e0e3c1ca855d07e6210c4b3d3e509a90fce41a801f071e0e4c1f94021906a225400f851d0f620e3c1c989d913c2157401089eb11de210c1f9c3f3277500862ae801f071e0e541c9940b03b2194437b8020906b1ec444a8967106a27624b3c895093212344f748958a3a225448d495f8b0a1e1425785a091df0e3c1ca8c12912b159400f85850f622254477847f0b421e0c3c289eb094a28da477c895003e159498b8101071e23bc26c86f703b224c2477c01f0f62210c41188ef0f0627ac1fa88e491df15942c285a1296e24c244ac01f0aca4c5c08090c3071e0e542af84d51086210441188a311de225466a48ef803e16143d8847f0b421e14afb896b094a257a44ac3f5117520d624389de8fff1ffc44a401f803e241a1f9c82d014610ea00fc3f3003e25c46698cd4803f1ec44b88cd511de32a48618ccd1f9204041b0883511ae259c17c833d003d20be41784d891df33544b8883511de28124b8c971195227ec17c82ed19ae23124fdc971195227ec46c83610a3a23d446d49fb92e233542b4836111de32a419f875d02ba007c080955b132e1c74645497199aa27ec8618971146e25ac1b08fc9067a040467782f911c133be00f88e093531c1c26c4971a18615a466a8cef0efe25c41b0833d11ea28a428e8a2111ca0be44d48101003d26a68618971067a556c4d48105003f01f400f4cef895e15a42d08585195a32d451449fb8ad20fcc3d8838f072227ec500836111ea1dfc3ab914f1f9250644fb8973279216142a9850520ed335e9f688d899ab1ec44854cd3906a27ba666c9eb142220d6245858307220e4c41a4ccb894a124c4ef48d190460fd2428c3d307aa169c00383b687eb0e3c1c8807d07e920860ab8159272e139a1f9c851199614741f9815d11b10fce1f9842d0f620e3c1ca83930aba33340ae88d119521264472877f229e488446b94191a8e028c2c18820999b05744704ccb90a20574661485190a223be28e8cb5123d2146428836107e60e3c1ca89291176246ca1e877f05f21574477833d27960dd437b960890a324c4654891a8f6b01f43da48218ca221423dac38f072203bc1fa88210f69330e65a88da997b00ec46747c38ca21bdc5f0402188720084269449785f254ec3e1961c87e724543d8890b092e0e3c1c8861f2cf20fcc3ff88b4911304144e84825904a222265ac36111e9329639f8ca48f631ec41b08521123e23d61ca83910e5650ec2c0962e9093212441f84d48f6323d449887b10abe148c48d47b1922a0e541c9858319861ff43d8889d116a32d41878cbc998f1e14b4b4cc386360c5465a889d21a632f6290943b123d32d68a693ef11fa4fb448d4cb38b060e441c9869b2d2123d64838915196650f4bab88ef121e245cb3d88f49967245449484931252502c32883910726160c34d8477106621fc3614cb1a92a10ea657c69b09264fca41ad6790d3620d2655c5610cb227d2454c701115132a61c783950e02157c8f59530978b1e445e24c77871e314e0ec86f727ca1362609c7010abe134a5e2c84912b12eae03d82ef02992e861a391fe89b3136429884da973b0be40a393bf0ea128be58580c316c9009e153802693f3086414149db8dee1d524d7c5930f72534a4d5d6670e2a56f24cac25d28ae0a6417f93a892db58646fc496983fa0c941318227224200fc011496392c6421c1f1909c92c70fbc1f4907692c3314c63444ef888613bc8d04533926614cc2e7495d8a6214bc4acc72b09f519c633881268903505424088a70a6e21144c1495186b215d4b70494b85c20b9c16d8a868f5f01a445046998ace1dca2eac7af135507562ad93f728b9074e3ae826b0e061c747b540518c4201ec17d942f0d8a052c07681d503a61d543a986410d3201442ea92dc927f0da4aa394c103420cc439296a3049124e644287db0f6e188403d94d305f650bc10681d4926f15f42c8493386ce1244497c6a7237124ae2ac814e924b0d64b8d4921867a470a48bc1f90fd5241604e8c129207008c08a80ab2dbd23fe195912691db438c2499134801b00344d748e9801a276a007c00d001d232e006896c918700344b448b9801a258a38dc00d12c11c2e00689f88d1b00344ae468b801a2562337c00d1295170e006866e8b83003449c45b7801a24da2d7c00d12650886006892a82db0034492416b801a245a0b4c00d0e15049e00685c28047)))) (q (q (ReplayFast.packedGroup 6 0x1d4a4acc36b069207f4956912c929b1964b0d45d58baa33a24a4c8c5167a252426a894d21862c1c5b0942b15e125365ab8b070f462d824a4c8c51292430c9dd80a316e62bc432d8b6109261a6ca3d86c306322f8c4404949918a4eec0518b7316ae2d84413c6590ac255e4413882d21a6229466890e292631584b4c49298d0202dca2a4923a73646fc8e4491f8b3e3de248dc69f01860aea48ac33f2385243e051957e921705740964907892204b23d1c7a3244924062bd8ab891fb0d1464d48f5875614aa477d5a30e7523ae86694d5185923969f6852691c3129c24e8c6291bb0d0c8b848db892214ca239c473187923165b888c524362dd42be855b167a0cfc46cc361238123164628b7091af0dac61048c58afa2dd42ad88c511ab057c52748c5918a4334a6a8b2c91a32c1c2da8b72919b1cb459648c596ea2c6c2ad831491771c0c63c47a58c42522c17887a490933f24006914e9087170c4b4482fab56024a415d3ef22625172250c4a12bb90b0eb7c88a6825b0be4b9840fb858603ec09647ff861a0b323fed3ef22be260a096c06b02591f0e24186a72e4d1ed62e0966c89fb0cfc9ee90c522d913eeb758f4689ab1e142e444798f0650a2239c73f28810a2e14590ca887318bc37343f785fa597a1f9c0a302020a821cac581223d0e4e88586b287230c7c31c438f815a02cc011431f8bb617645f0401f87e61ffc00f88bb123e15f40af855b0b1e217c4318823107e0e3c1c896f71216147c27e4315996e163a00fc3f3003e236c51487ff02be15f418a8a152c2e20ba18ac31513ee0c7c51297570cfa2734b338161133a0cec46e9750863f15f418f885d1066281c34d83f6863f1ae4421815f0b250c562be882b1f9211cc0808a1502261f0c4ce401f8ffe15f400f836f12620c7c45d839312361ec447e82f311a22174869883328ba24041b48395121e0c5424d888b12510c567e4810106290e56bab8929196624521c9c5570afa0e3c1ca898329aa20bc42f89010202041441f88fd09a61bdc14a431f82be22ea00fc9310ffe15f47e48101063e007c0b18393105e212424884a30a3e277a1c9c163071e0e441c987b10b26218c43488231016518c46296f70a3e261a1c9c39302c6164a1c9c10110be20fc26a88d902c20d84434880b019e265c2be885d21a61dec34b88330aea0e441c98a05087259e423c93fb143602ec4be867d143a284c46144d5871e0e542ab84d4887321a4405885d1066434c1b0857d07220e4c46c8a0502c2033c23c93fb132e02ec4be96590e35007e1b081010afa007c1c7839507220e4c27d87b50ab2162c42e885f0ffa20a421c865117c213c469a8d3909da100c29647b591aa0584417859313e621a43d8880b019e263227dc90f0ab2120c46b857d02c20be427d431f9f9204043ff857d119a1ed44e1831f08e6272c3d889810f870bcc18a431f8906271a18ac559071e0e541c9858b10ba217c3fe87ef10520c5418f84390f8609da3dad14f119a3f2408083590ffe15f40af87b513aa5754276882f13951ed60af80a3020215f4253882f0f6a272c28f89be91bb1244503484989222812417c38f072a155c5c789829057120c50347a38f4622cc9fd47ff803e248a3d8c4bf0ade147c38a9667022655fc87f84f28aff0cec383882f06e913f6477891a88e715641c7839319620e3c1ca882b108211ca1fbc3910726123c23b43f387e6007c46e857f0ab223542ad88e509ea330c466975711c2235c5be872b0d360fda27dc3950726163c3ff885d062a1ff21f9c4fd09f60fcc3d88cb5120d1d062ad874122991ffe1ca839312920c6c9a647b186961ec40ab856f12351ec63d8811112351ec6080811706960dbc08c8579123624042b793ed2456057c8ac88fd01461ec448780ad00461ffc2c785930ab6212449847ff82be0e541c8885d10c2211c3e096f517561c94475830129711ec61c783930ab212742c78cc1087513f627d815f09f60e441ca857909fa212c430858f0b26156c3d887ff07220e542bc84fd10962184468c5930b1e1564424484d8dee20d639588349093243c48397571087129c49447ff892228423d8c4fb0af20e441ca84fd10962184a99858e89f70fcc00f84fb14311e360b592c88a4b1e3411a44fb803e16041ca839109f628c450485251162212c4ac45258b021cac00f877906c20d9c4e7897f2cf644bc51644fb803e4fb44d184fb111a1cac4b844fb8b020e541c884fa87e7007c1f9892289f7211c4ac43f586b215d44bc82a1008a13c41dd85e317c10fce26684f5003e0e3c1c883f309f634d4292840b07ea321227dc4cd09ea007c27d852487eb1ec41fa44fb87e6155c2c0839109f61ec42c7838f072a0e4442e885f108e20fc27e813309a91ec62ab838f072a0e4409b813d109225ea27dc3fd082e32221f9c55707e50fd600f838f0722338c66f83fd0a49008608289a8803f1ffc2b284fb0042007c1fa87b1071e0e5498b81011216135445d88d110851ffe48784fb003e0fd41c783950ffe20ac42089668fff008400f838f07264f6227dc3f50aba243c00f83f50abe13ecbab893089f70fd42af855d0ffe008400f84cd0f620e3c27d8a1113de0d340ec94b72992420227dc4fb0b0200841c88393109a20f441984770d3624a2426c4fb07ea157c2c08021003e0e441c988f5109a) (ReplayFast.packedGroup 6 0x252c5b94b8f92962e3a5c9c1250246008a5c7c2f905da2a125b9ca9505e62ffa5a5d251181a1c0460446b785ce2e32100c355066e08040fe86b6965b27841bd468784ba0b4233ac6870cea049a518ca3100452c6e4ad80ca95e30d8406749fd93fa164a547c70109ad28e62538491093a316a51bd079128233148374481820a12023dcc5930f7203ba4b1c963147128c60ff9300945b128c248849d18a105fe0fe817e945343a49d89142944b00dc15041ab87a206ac30b4a218032131c9e6417f86aa05fa50dd45d18452866a2e8c36942b236c5af49e181562782509c2631225281e1aa8543098e0dec0ab80b1022917ce03196aa829f430c1cd814f0be64fb4502954110d2202cafa94d52a7629545218757048628fc500c8db149517ce0a790c30be6280458a849d0259280619d89f72ea117ce5248a410ab2281a0a7d0c3148a2cdc2ac814f29aa218459187c10be6584c50087571f92453c1218101021202ac57e957d0046569c5678125034e1c9417f82cc9403430c59b855929aa2c8c2c4878b19da090c57e88db167117ce8618b370ab2053c43087a10f82217c86b883f148a535424e84f516220bcc8a68b431f920404abe8147029a57fc03a8b350a3e453c0518fc90202291458882f316765b1c383802101e228043aa875102421ae42f987bd25e52846248849d155924562ad8914941b4f2c5f0867f0f1d28262ac8932940f0cec24e91c2940b155c2ac8b5493ef124424e8b52938b1cb44e249ad8b165d7488c439b93ee5bec896942906d607f486183550b12057c524849d0736229c52a87571f92453ca71891301ee4ac448189432aae4f6c25b913d22765adc0c888bf23a9229e2c489ac8737430c0af8a490ab244b4169942906d607f41aa82a514aa0e6c526856f27da48acaa4931714821d140808703066e094ca19439b82be0a9452a90c3149212741cd88a7148128062ab85890afa1e3ca4c941910be1944a3c49fb85ce505a1cdd0cd0736290a4fbc15f2186265e51f89f31491229e2ac914d114e21140af8997149508ae11585ba93e71e8c52549978af6120ca4c48e1966e2bf446ac7a31671233655a88c58f462afa410ca750f462a92342c9730d0a4ff20bec17d221e08a43b495c68ddf56cc04c833709cb1bbc9da8be10b56307a115c4a7045502fe05380bf01ca5d5c2ba8c7b22b21e047e493cb29c65cb4943949c817f029c072834d017e139441045bda8ce0c22272c0a701ca02fc1a6870527ce033439f8b73119a16f458340bf814e03943c18b71118a235427280bf11c1139607280a70f0602fca718fc90aea45641a6875713d21cfc5b888d51ec226a42538f570a4e46ec4cb959117c21394b64499781ca029c3c189e9132d239e2c991b50b7502fe05380e5069a239c05f8821870e024c393c3692b560c2205fc8e7014e03948618fc90aea45641a687570f0602fc393836b225a07f44f990cd0ca60cdc12480f72d8e161c410472796e2235439348e7814e039486189e913e650a447349f38f06265e05f8b7111aa265a4f7c6531302170412449eb8026001c08a47278e4e02dc47049e382663ba24cbc59310ba434cba2498d806e5eda483c20302d523865278b7315e22b642c9893910c523468d98baa8e4f2d5c2ac88d0817f02fc4708c748d4707f4958912c81cb039459e815d149d10f62e086e281cb029c483899701ca040e3bf8cac81cb029c48389970efe50f41ac9419279619443358b3d0dee27bc4f189eb1172293c2f7836115e2550c4008803100e434c3db898d067a1f7c052882916ae2d8458d80a9090e160c35080e528fe084c21e946f00ea040c39386a293df1c544f78a4e937306bc4dc49ef96ae2d845788b69015257aca9d49eb949e0d845ab8b6115e22c6c5b480a90846121c175855d087e20c4aa149e78e0e1d524cbc99716e5278e17c82ed151d265e5278b3d132e54ea4efd129035e2552483c90716e115fe17581050afd241e4ef8b3d16c2241c5274441888255024f0c0b10045277e0b18b3c93b31e3c4ba49d58152197410a49cf8d3e492a4e6c4b713971e3c7c849c78d0a19cc09349c3974e5ac20fdc707020a07ea4dfc69f172926d61b6941093531cb461d49a38e5a2e4a24ac57d09290ab615688b0933b16ac97b497ba78e0e22473c0cb019a125c4738e9c90e3494c43840038f7e000a1cdc57d073524761c7915a918b129c5b9479b8ab616448af948e892f2c1c0618b6081830d142be87fc817f129c63040a796ea293c4bd894902ba23141b08af12c5620044c6833f02ba58ac40190d727de200440287c1100e1edc3ef90d3123a2d845b485830d6a1a84352946f165a1c9c4ce865f0b4a029c2918b4a814f0be40ae807d00a2125caff80e5018202fc07980a70f35267619f93ef16d2477c87d86f716360d44089957f04ba028caae8298932f20044bfd0d312fd2636869877b0b062d824bdd0c312f5261e2c1911e93031d648d2497facf22d824bec17d219525ee4a4897b06c205745ab856113ea19445b08ccf0d6a22ec5968243163525ee4a48b0702ba2d84488c9110e21014603e95fc803f007c02846a3803e1a8a4b8c01f25b925ae00f92da8df7007c37d479b803e1e6a002c01f0009214e00f885290db007c43645a5803e16923c9c01f0f251e5600f879492d31cb461949678c3e)) (q (ReplayFast.packedGroup 6 0x24be667958488d30f7c234470b86b21c2a3b9c3570cfe1dca0a7c92f16a612440a7416982d22f82497c49d029d1f0e1a9816d0edd053e49787c314ca28fc1b08c49067a053c570492f95fa1f0e49787c314ca04b2497c92f0ab22cda45cc8b902d21b2c5f0492f94ca15f42c8885d21a64fec59c47c3925e299452485590f86292a64dc57b1605312617c975a94eb0d7cb1547c981521f22497caa514ea2a8c532855906ce24ba532c16314c92e1624a8b2294cb02bc0af8aa314ea299448b8aa4945b51842c94915945a248448a8b8498271a746244a2d8ab615645164b85825a29c2516c12d1569289e38d82a08327064c021803f0541289601a8a2493ef07b40f98039011502d60fe80b493e3073c7de49ef89023ec24f1d1972aa2089a18fc31f0c6d009e2ff802693a754f40fe81d703464664aaa89e12d4a170a4b2c1fd035e326c32949599c563cec0998ef8875f278c791439b875e1082057c0af07363d8a489c57b28410f2630083c88b771d1c85b45339d023a6c0e18e8889033f540e1902684d30da44c041b98692341205ac1ad09020cda057c14f015e0dac0fe8349073616240dc85bb22aa333c11380b5225a4334180966d2d66597473687870da609a4b3a8cd70a6502d60dc814f015e16242dd81fd0692089c1b5839b225a02d4141967b12ca12444f8426997322e147d340b58b7645540fe836b2cda02d41a482270f0e44ec8a3819103ae2e643cb8269122506e60a780af06d607f41a4839b0b12274c89690cd060206e449b94390f2e1d1464282b513de59b47b0867b0da61b3c11383891cda59d45168cb2926f489c5cc82b1126d06e64e9814f015e44b418090cd053a07f41178349073608242c48787096e28e43ab865303720ad44ac85771e9a50e47b08f052276478402b85ff033e32140c895b50fa6089c7d887c71f9253dc5d98f7091d32e640d688e893a7053c057836b03fa0d241cd8589225a27dc4e989f10506568c61787b5233127c6896836b06920c244f881d70aee1b4c7ab49f183fa4664aaa86cb2cd9274e896836b03fa1e1c25b8757122606e43cb826925623f22134c36b03fa0d241848269227a15dcb3696c292cb2c5c5b381d5165124de1b581fd122624dc3558786926f0dac0fe834925360cdc35686cb199d210e032917c8373489c0dc8fa68b771a049164533a25a07f41a482b512b2274c32994e1276215da240c265035e210a0dac0c315a902be0658ccd015e053c3c0847f073606d4866859310be435c2998cb6836b0e6c2408ccd08fe053c0578781196a12b44b286d90b7606d40d9851f2dfe390c2c9893718be21841be830913f21f049f881012afa5d3a2ddc39b0902333423f814f015e1e0465a84ad19a62592057c0cb015d130e1418224815f33342c484b708fe32d4240814f06920e6c2dd8369219a0e0406687871826289c344911b2d660cc405789f12a0a107472180a3049e130c3dc49f185a21cdc39c92c7024e17a48ed40af824a02bc05a8e43284608a22ddcccd0b1212dc216847f196a12041cd84f5019a304c66a94ad03663d84721859313e2028c42e8a2f0f72434c2dd807b1eba337e34d8a7899ab304c669c41d08365c8a609ccd319a924de23f84ad18be24dc42e90d319c6107436d8c13295a06d4b7f8cde99c7338ca2e8c7514e5337e03d82fb1c02337c7034ce3947e27fc5214cdf8e8e381266bc5412505334e8618cd292cb25942c68ac899ab25bc6314cd38ab22b4a499c4c5055d18fe2d5863e896707446f64481829e0d244998381065a12cc665949d199a1b64256897d0901334691589e0890311fc1cd851f18be24dc42f90d70a661202666c39b218627dc7ab4ccb8736162467e80cb218603344fb8e751f1628bc34e8cc58d362c0a259c14f12660e6c1a48381065a33142c48ccb09663d5a665d0c314590a8e1518bde89671b64ab984b2998b162450cc4b91431330e94893070ee514ce29994ab1983236c5b34cb7961a52ac57c4977898a25da611d0e91aa230524bbc73712ed30560f98c2303d524ce2c489330a3e305486184b2996747947c34a1998423d5a499c14f06060c041cd85890a5a305423f859310ba217c86990d719661e042568c5f090214cca558933143132ce60a858919f931762488b52982b053c1818cb3054a430c180839b1eae124424e8c2b18ba075460a4cb5a1861624259839b145a3d5a659d0c30736162451c958c99635c648024ca99fc240e40e18fbc99371d6433a8cce991704ec6c94c8980ce01740f94c8583fa0d24a1b915498f731845854c798b4e4d0263bc55b0ab22ad22c6c57d0b1a21744198ad5244a2b4a63ac0c3149512062408b0498c72b242d68adc940f12fc50340a1804627840504c6191b62d92240cb0d15f2120451f48d1820a23442c649f187ba1074201840f083635fc7398e711cee013c2fe802913e1316e24884a71891315659c80c315f9314e2a19568815f049409180ae98a32d7ca988b66939b16244e64c3d8ae2230a61dc6a715f914ce58b853315f130de3c58f90986715f4b804c2da72208a2611c5df0c6d308624884a3094e315260fd0311d4603646fc4a3180764a42057ca31015e008a609c6db1fad2f8e032917a978b0d540ab4ba78bfe175c0134b95a37e4e6c0a94b8f8ce64e4c5f04b738c92027c215494b971e) (q (ReplayFast.packedGroup 6 0x2d467c836910c21e843e088630f6e217c86b834b003a052c17e825d0f36060c49f81a112761c943ba86970496591c91892412afe587a00ec559093a007205ac14f017e02d42ac857d0b1e217486985890f0e572ca14885f21ae21748698b0b0f222c3205ac14f093a02fc2ac857d0b1e217486993e102e20dac0fe80b5166604ac217874110ae2cac58786972afe55240868942816b07f41b5885d21a60d2c13488570d2e15dc0d785c322aa333c05580b482e312742ac80bf003b15f42c7885d21a6236442f90d702e20d9c3958b0d196e2c0c44d801d05fa097437b923516091e463c8940882fb05f45194791861e50ea27bcce310c511de1a0943b0632085218dc4230d3644bc871847709ee0c6c3c848d9a7c223624e5d4e3242a3f224d5d5cb15f9258639f8c8291b3572c57d45f1ab962b820b8d1b928762d843538b0682d34324556414f82e229240b4817118ba053c17c80af02c217c419e896117961ec45eb94d48be30d840b087d718922004869945d092230aa0a7c5890be231740b0814f02d2453c1ad95931472272a0b4cc5d02e223620a7c14f06da16242f88c5d02c257c4057817111b215d41ac914f2b665cb410189811a0a5b1c36386ab0d5216bc0b44961867a0cec5e148d9815e05842c489ab06c257d462488d912c2147c62f4bd78aae2f5a62ec5f102e22cda2f8c17117ca17c40b88a488be302bc2f8814f02e215f45ad8aeb191a129c5ae85930eae15d45c2885d15a6434ca2e8b27060224fc092822d2316143a2f8c17118ba17c248cc91910bd33d6a6a8b268be317c42e4814e8be305c45f280af0f02164c42f90d72e062bac5f28b5d0be25d2c14ac6f7052933ce19e88d899b71e1caca4c6185ce0d0412a81052d0d27365b98cf3085524fe180893e91b315f446c417182e227345228559015e5bec51e849d124127360a78171015e28f40548c6114a619744e64c6198c259ec52a4c61aaf6292a4e6ca4b093615f42ac94cd1052217c2c5490b8d36292a363c36d12a11986181932c89071aacb1d421395ea19845bd417182be24ac0b8849d121627320b8c49d10c622143db885f10521f7c2ac814f19b6120c05495530cba55e410986c701de05c430c807318c22b5418081a103e1120e66d814f015e242c43187b70fb6221443087c10f42127442e88330ab208bc6688bbb06022bb4116869b0905336e057890b10c61edc24e855915ea5354aa98b3113d22b72116c1a1277a092c1028cdb04592eee00f8ac6970b21843d08863110a50bc31082fb0ca2276a48ac3612c55242e0af892b015e053c43188690f6e202c5dd8915124a15d41ac914f025b56cc04c849d0b1257c42ac890b025a2e12485c49d1a0a33d4aa993bd12162b3a67accf515cd24562be849d122a33c25ddc49d029e21843d087c110c61edc42f90d710ba434cb3d80af0ab215f467f857d06d6052c17e825d0f3624fc0d0893b0306048c09287250046340c101968a8f3709743cd96252aa601ec5778af705f62eeca41414b8afa156468391c52aa62c8456f82f30602068449f81170296587403995cd16a1341e57b914d15c51e6e56f879b158d34161b691fe99ff535467c4bdb8d562f6a67ecb672cf22dea67ccae50f362cca481d18d120533d65788ae299e7081412449db93b62f825e8c1a125fe4ef246ec79b17a223745df4a27804a02d24cac75706b20db412e833704064a6c2ba81af035a230c0b68a270e3619dc4ca4cf1968647145734cef861a3db4674c7ad05de3952671c885285d336e39c86ac914f0dac453916a890702ec24148fd8d3e23f23b3d3d1229916363818766829f16340a78cdb02be29da5f2c15f1491053e0a7858d0fe7057c51f414f8afa2f940a7858d015e28f43f98a5f8b1248a24c4cfc90eae0d2c1b48ba1231a5b1a3f9c49b1311053e0a78cdb14be453c0518fc902021e049e586f7283219441528ae122d6024c1b482d32b562bec57c834104aa09dc3f9882d299a2c0a52fccdb0b1a02bc0af8a8314be55ec53c4cdb97ca02bc6694cd5acee5172669ca3d2856292a5f2c15f0b192dfe2be8bad0ee9282656e955315e916362c68a091601239e25388e68587129c1618518852b15f4a6a87fd29562c9c5aa8b1502260a52504c58d11b62d4a2c6c49d0b1a02bc504857d029e15642c8885d15c202a4869945d238a2a0c5f289af13d22dfa668c49515c928262c680af14122bb4a548b6699872deca478af498c3125459448fba05623ec74c4bdf8cb2197457b4bdb8c521b922d6c65d0152336a2c6c49d029e0d342ac80af0b5a5064328857d0b22217442f886321a620a43db858d28ba2b8405494cd14f22f7caa98705159116362ac857d0b22218c3db885d21a64feca2e8a4b15da2ca4aa987050b1916b62ac814f0b121e0406684b70b5a2c2c6628f8a8b5b16b463049dd86ce28fa4d5c33d067e2f6a0ffc045198502860ff80a083f70be40fd494d8ac225324b8c3531355041e2f28106922715e44ee405780ae25c2241c483122533361aa8cd092931d744a44ba186d22e82578c16115e132f605780be8803100465e4cb580ba5832659c1fd27792fe60ee8bf892770db449d47318ba61cc25dac3030e39130e89681fd06d60d24261489987c222623a2c32f0e8927fe11789fe94cb172c5da49dd8aae27724b8c5ff12e1) (ReplayFast.packedGroup 6 0x147407244d98efe33ea269c561291e4534530443b949a15741b084d308762952269c5690eae1dfca1e83f5229e3f24a0c93cb2cd204044b986f7115603942c285a124b24e3cb0186d712c63f3221dc5610e0254c463f88a3114a0394420882d0a423f341cf84d309b214f408091c90146126421d47e98e5a2a6a359ca5102d21fa45228a49248a292c211849f0ad20d540ab810122f2028c4cb8a5506c21e8ca3d96790d364fcc51f8651115e23b405d86990fde188437b8a3b2aaa32ccb9d8a430d6629024cbc33f129a4f54a0447f994662a023f5c49f14191fa65248a53148a28f4a5e8a4a85d322cc3f488b10ff227120b4c16914a20ba43f589970f0a50a2475ca990e6a2ae23f5c2e914a205a426a8a49147a1fac51f48c59506245c55f48a98602478a388c72b14f913f63c293ce85d329440b488eb0e22291427e8a4885bb0ba416e919285d329641748a8489fb13f44108361067e27cc88a90ed14fd13f641088a909fa290a454c36103fa5abc9de869701764ffc5254821a87a295227ec36109fa0b842c0911514fd1c46528816911d650f43888ab5155a29dc4888aa28e232084528816911d628fc46285610e2220048698361115250ec53fc0e50a3a2932462d43d118923ae528816911d62922534c327040656ca475c8eb148928e6258968e945750e4bb648eb93b628ac538856106c222a445d88ea9457276c1b0962b1006435ca478a5492e325c41e94a138b5e458a4edc77f1ec51fae0fc87eb149523ae53093ed14d511e6913966d28723212134c1fd069a24ec13481af035a27844e3915482d305a455894a3158505a60b489db14a6284c23c88ea942728ac5098a8114de2acc519c917157928ae50988eb8f0623aa509c7832805276e4ed8a0914a52836a0e852f281928265228a3d2256292a4f9c2f71475276e52489db13e628fa4edca5313b629141b08a3b2b86200486990e31495276e5298a49148a0d844ed8cb30176292c2118cae93b7292c35a8a4293ab088c34c49ab861a34141854971931e23a249dc1fd06da284a475c0cd11ba3e6a474c60d21d2092a426c62114551eb63d682f11ca90e8e183900e82d305a4426878682d321345588ac5158619640b485c914fe1a741d1484d82d22954426869111d22accac08a6891d305a45298a55109a1a4432c8f5a909b29245298a550cb2158442693bb0146503451f43a39f320e8c7cd48dd8d3a337a426ca550cb2158489682d327c6040424f884d14825a8438188a5288e2214521942f13d228ea426c36b229607f466e92b08e83186c30f83c682d329540b48a448aab27848bc416994a60cfc0b48361195514c6b96966902510e762be83650e6a02d42989536821b04342c3801d17ca00745ad839d003a2174869872b225e2d4a0b0c72b16fd04360af8161021a053c00e80bf0aaa16245028741166e213423b953311370464593484d93ca2c523a0c3590f0232fc3b742958c321b544ed40b5a7c2046405a4161821a156c00e8b5c821b057c0b08295021a161a14ac359003a053c14a88dd1f4621748698b3719ea1e0417e95cb265a2c0214ac01d029e0d642ba8b571f462cdc58a88610f021e84426876e82c30a5400e814f02c20434afa8c64852b057c3a0801d029e23747d1885d10be434c86b8b3716ba50ec395830f052a226a46ec8eb18811d060af801d162a00740a788dd0e822d7246ec57d18ca0c5460b48b98406008a1b8c33d06be0dc23cdc71b02b51e4608c8b228be3046439a910285930b2413181288b5b0bfcb0a4587829e02fa23bc25d022655fcb1482ff12e110be2c4852683af3f8c0e4905e833b075ca1a417184063412096c1a106b24ef41258483040a22e200ec01d02c20dbc2ac814f093a03943958c32821b1cac0ce401d829e00742c4812d021a05c43c788590a4d0436096842f029e0074072857d0b121e3c086815f093a24ac46e858710ba217c6278bd321a61f7c054865d08ed05c624e801d085e15f4678412d829e0074217817106b215d40af892b10d2202c43187b710ba434c0a780e51356453c492812c82e3057c24e86b90b121e2c0b84587977e471460644bba31a0452217c01d0b12053c2178cbf141910be2178589093a057c66d442f803a16242178a0d029e162465f442f803a16243c5814f093a16240af86b902e33e4429585270806103c20e841b07ba13347c28f791b923e5c2fa807b25fa47ca0a5c31913a900760a5801d02e2053c05f815f1256217486993e110be1f7c24e8559097633442178b308977053c05f815f12562174869885f0fbe572c25d857d06d2215ca1d86970b0e24fc0d087990492092c1019231001e0a822c3c30f0632057c49588610f421f0443188850fb61edc42f87df093a28244ea8bba897717c4585842f8b5a50ea0b8c14b02be24ac42e90d310c21e843e08863110a1f6c3db849d003a15640a780bf02be572c4b0914f01563f243ab814f069616241b489e902e207f4474912d1312194c4e6858709cd05c60af8b0b003e318a0a5c14f003a16243c0810d997e4f2a00ec15f003902d639a9464803b02d424e814f017e15642be858f10ba434c42f90d71066162400e869119860c6c5ef8787216212ec20d8527083a100c20790bb099a38d484f908918524a2c8f9401d8ab2053c05f857d0b1e217486993e1093a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11343d8824b036255b47d347b18b125e848f0823f23b614b4287938f07ba53f44b78f7b1ec23c144338f4c8e8316243c387692b1e1624135821106d611aa38bc25d1a0a009414945438a86512a38ad03913e237e2354c0391f7d0ebe6fc965b20710d8e1d783628d1704d46454667a0625954751418589060d440c28247049a1aa448487170d1510f62568bdb044210e421e466392a21e2a330c4f512c1192e45c9634840b081412645a58e2a1e2a0c2c331030a0cd22bdcf3b20d204d477c4455a2b61154ac74519868e19821ceca45149a31fc52a4211842213d42c488e4846f0e74599422b8b121e3c1154211842202fa115c859085d084610880c50456053cbab80c5046e133c247857d0ab628ca11bc2370189030651e8a550182293211bc14f2eae330450080af046e0d142ad857d0b1e217486987fd142a147c9fd8b47094601f448787b8846f236c576422b815e053c1a385890ae608ac11b81590146133c91485190ad7057c51e451983f221c428c44cf82be295211bc22b015e08dc57a898b15ed08de2c48787019a08dc28f8c21097242d4220c6a70d3a2d9211bc23708820b0c5b24441868a15ec47e87fd16d908de5bd8b67046e2dba115c7b1088215f42c4815f245208ac526448f82be292a220c7b1091e155c220448f91ce2db2220c57d0b1e217486993fb0b6a2d92108c0e5029e123c10880c4871729d49fd8aec84230394b7d93ed0ae60d44220838b015e08440ac8803100e028c86b87b70cc63142220d6fb07162d0c9f68b3b015e0304573438badf619f4b3384cf0ae20e2c057844104223f2434a958f2e76155c40088050202232c52690d30f821e84a2e82f92afa2cac14a814d15ae069ca494441815e110410844cf8cfa599c59d85570ad65bec267456b8d4e2ce22a8c10d149d11de2ad855716dd08461af962b06f20be451e41a9aeae0432062caf90ad603143f98a3f021a5d5c58681a915c232f4ab395bf160a199c08089128353156c1a383450afa53542c787fd15f6217c582825d05fa435c0898a96818b1fcc2d280c5035232f4ab395bf0af20844080858f10be20fc58684bd160908462ad855717ed06a65868b0b05862b820bec64b1211031651f8b0b094e164c42e90d3170a2b240be81a9193603120d4c4770f62236405f417d860602dc0be40c5960a155c51f8b0b094e164c5c28ac9060621843d08863110a217c3ef885d108e434c3ab834715c2535457d836904ba1d041878551017e52ec08b80c510ca06a494b821117c115461a3836904ba1544585887918d61bdc46f8b03198a576c89748df8eae0da42b887510e4a143c3dd48798ca233143614741998a46da387c55910d915ae2b5848e87170d4c1c5469f895a30da2b5d3ed0ad6199e2488b028ad715ac2d2c10d147d15ae2c496fb1eae12b4296421b84360864230448f8b125bec334447d8fb2169211bc0c3046d11ee25388de875f0ebc0a0813b1d8d10962518491181d0d8e6da8e09026a367211bc48f0d3e15ec4c1885d10c61f9c4198885137e11f4670823722321b1423d805b0c3a187c3a0842525a620641b18879139e199a279c54d09e506160c2870e832f065c4a444f38ad623d42794439895a10e2537c6a7182527160fc89c494b30e3cb274a33a7f612445d64a0d85ce516a489c701122515462a895b693e74f8454a49c58e6a269a4dec2e119a926a639589a8920315e448048df8922306a3fcc5710d121fe238ac3530e2a237c42c486d9f465a4c42e44ff8e061d44446888f108e435c27f46a18d421a944364821839239fa390ce031ed204f4773469395e6208458e45f18bc21c84349411f8be2213c08f499783863f6a174c2e921d52136ae182f7109917c62c085f091d323a48c349898e8e3eea4a4cfe1295a4122462c2fd04ba5c5431c95090c0a16fa44aca0b0ef120c617d8621187d1e9e34e969a86230c443d342a1905252c415048278c3207b2410c17315b51fe61a9959e8fd30cdc11f82d08e271a0c61e467385d6443406745cf86da2f4226cd2c105a1064e1ac857528d2064a269c33104c22a8221dd4d1234d0876418843e82d305a4528843b043a161426987850a3a1364557856927764f8c26a8aad0b4204043398a7708fe2ad49fd87010b9e157c457853d0e25136610e84d30f0a147426a852101963f3449186af1d5e0e7c26c4673807a50f40ec972d250e478a269c4d31491190e16d90de89a74eec051821d09a61e0c5258a55104e294a269c5690b0a168429084b4843b292410e87850c86135405f93ed019619cc2698cc706d21abc39f872b1d79134e4ee84d28d5f31d451f4673843a208410e84d50c8619cc4628a708ce71e1467d46439492087433986428d1f1604395910322ba4fba339c36f12924f8c26a810113ba0e6426c464394aa08749dd8785287a5cb4b6395ab23c508765248a53043a29549dd80a3104e292a174c69d05d10876524889527761e0c0ec940b0c8650a4339821d01262624ad594d10d5e1fa45294643a7760764a0585e10f06159c1a687572b661a3c4de80990c862e849f387e90ff229ba4b1c72b217122ae2b387830b411fa639f88dd21821ace39587e889a756bc26944bd897a2a3a21dca450d6629440b4843b1491136653d87a3156d10ee21d93ed06c2136452a85611482453444e90d32876) (ReplayFast.packedGroup 6 0x3140b0869704a61b1c062414b94a60c6c0a580c11482031425380c113da064c5218a3d14960d94396825528ba0d0434d947b2a6a3d744578535227a44e4190820b1f750c6e0608a4102960c6c06080c513da064c4f48a3d2dce28ea2dac57d018a24fc18081a103d607b402f841f01150c6e0a584a71225052e2be80c1029e493405f814b15262a2c2ac892b10ba217c869883306362a322c3c9f30b0e2a8a0a5c7b114a6053c05f924d0b6a164c5248a3d10be156443683410fbe052a2dac0c506da053c05f81fd148a292413485592d1605822c3d1b5125515e60fe836d130217040fe836d1302450c0d78a270b86089a1c5c33b14c1094e33f877303fa5abc1c4421197d61a6c5f340c58422094c58683150189094e108825307162b8451f810d035219f457e83612c5620245f08fc9108a5dec2768b04871708440628253197a27941528afc8423236c108838b162e0c562ad857d06290e2e129857911b616d42c380bf14962d9c0d4851f071619e45a3458784a6161c33582530b0e13d42c4870f14aa55145a1470f86b232fcaea45b584a6161c2da866baeae33022dac8db122a15e446d857d0b1e0e2e434880b10ba434c1c58b388b0f0d9c08685870e1e29222bcc8db1496430c086425398f615e412984a7017e19ac473859310c62214250851f15fd15e6253859310ba434c220885684a7129c2bc8cbd0afa16d40628b0515c228fc2ab89830e661f0c42f886115fa318c3f787c10f4204141a0870718c20bcc13b8afb028e1d44129836906024efa2bcc8e7018a28fc2bc8b048b6b16d446d89158aae2d7a489c58913b1243e4e395549213057c55448fd81f2045247aca3d16fa5d52472c8e5200923b62c4903111cb147c25c48df8e0a0c040d089c3200911e60fe847887f301f4b0e861f07f2259a46ccb0d01862d9a468c1731b6d162e3ef858a918b496c9e0815a9173017c09448b594962d7c3e18ad490f3496c9e08154864b0c94ba445798af2260c2ab870725c25b6a438c9e51685219e1088a40888311043358b0a908f1cac4d144db8abe136a156c735055920ae17989e68ffb0db4a5f47f9868e231225ec55f097902d62c080b48fe7157ca28473382c6248233cc15f0e6510e633c84388fc31604a5d47d7942205a2108c26b04210076216801c89df113c27747c38aae23423dcc15f135d1d161aa89d28e731a6c476470986521d12361c29d13fd0e46a688391229119ae2208cc485873f345a882c3169d1986a2e8b2a872720a441f8a2286e70e4c1ae83728c9f2c840b98ade8b17525410a4571a7de2c8226dc709282a47a426d456b923216422a8c24d035e0cd228cc69b0d8513de2be85570b164b8465044f38fc22272247c0c1091e155c9f684cf82be2932247c48f2df60302259c3350c9d0ab615693e08937057c521448f81824fb42b5826b0422123cb3d965f099e0bf41a2815f149a20ac521448f818209ac108935f23aa15f42c49229091e295c34d89ac88ef197424d84f70b15119e2ba94190cd61f0a22ac25d2a8d0fde032964a8517415427c906685035c5431d41f1834607c2115c4b3204d05b67ee8df5039240da060c0c104d608442c4816d2be2090c0608661197905b60608cbd04d608441fb866081cf0434060834f04d608440fe80e70d0232f4667816c81cf0434060834f04d608440fe858901ce1e1ca148cbd2be205b6682866081cf07f43fc911b0d120a2cb2f40c1a7da039c08680c1148a0d840a78551140a21b2060c0e704d60844115810d2cf60302073d3ed01ce0304115826b04220d4caea86ad0e1a17040b6846705020a3405f85712c8e19820b6c3530456575413582110e1a1ab42e08a1d02da039c233828d08aa0d4caea86f7046e26f4521445586da265439c4237aeae29120c2c36d035a1a1a073c18501ce156c2be858f10be435cafa8ae7068a4fbc9f68b3a830b039c233810127da0d44115826b042206142ab847716762bbcaea82f9067a1bdc14682810fae26f44028b2b0f821e841b68b9c830b15f4073822b04d608442c794d510d2202c0c28b4319e62bda0c2c6ad06a2575438685c108ce0a0414693ed0ae2591c591891515c9039e86682370ab615f42c788630f6e217c86b885d21a608ac22a81130b12517457283452e961e7c37b865101ce13cc4ab852a81cf55fc05181130ae65d5c135821106d6162425f851f22ce2ca40418b2508b2124403e94cb0a1a039c56684c101761464b88818488ab08dc2ad857d0b1e217442f90d321ae517459595f715c908de1159757219a08dc59994d528ba11dc45a88450a3e1ccc5a84237846e2dd2115c4550456043463b85871f46217c86b8a4914aa523c51e422b88aa053c11590cd08aa04343d8c14f0cc21cfca208a9a8e731ce48d14741909622c442b4713a9aa2cc2356c5a70b521c4a334c5950d5916963cb96ce88ab3d8c2c484550b4a433426984550b12147c50c45718ae61a5446544558b1219a4866845509a7198405f445584d608441b58347070e09ac10884d326be09ac108836b08aa46a4122966d22b51156aeb94b50b121e1c13582112cbe456c22a958f2a2e15c452b88be8ae325bc7ab44d384d608441b58347070e09ac108935f0b121e1c2b897a104d608441b583470e8231ac34184d32c020bf419b82032bae232c8ad8455031e)) (q (ReplayFast.packedGroup 6 0x3168c1829a8183031400e80e70182057c08690c3091e29040868573262e0404861855b0eba007451e801f03aa1c0c451849b13d21fc4a4591d4821b229c0868a41091e0d2c1b581fd098630bcad187b481cf031400e815f029e430c073414f90ce04362ad814f12021f5c65d40c5818a00740af8a550b123f2406097570f02053c8d693ca818b031400e815f12120d2c0868a830b12235a086c01d02be04348618a7128562afa086c01d02be2332062c0c1003a297c0af80c5147a123c52084a7021a064c7e48101069a058452581a90416290cb31861f0a3e3f32105c01d02be28f42478a4114be5a3451d914926f223d20d4c01d02be129c52685570e0e12543d28a432d1a47520b0c01d02be297c06284a7091e29048a78161015a04340c98fc9020202fc39584f7099e05ac52591370c32188430f91d51f9a068c04281ee82c304341b580c5091e15d400e8fc9069a1d5c0af857d14d20cdc272968d003a297c5f28a3d1476156423b410d818a00740af80e799a628fa062c01d29c63f248a7834d0eae057c2c490c3249a332c1b581fd225a0cdc8c692b1128627849ed84b7227a44ecaab96b7032222fc51d40c1adf60072059ca6f0421014641a888d111e434c3f794890ef1007e8a68a54803b007c06080e7021a0584105801d162257d41298b20803b0314060810d02c2039c00f81a91642156c2be820b0b1e218c3db801d017e147c58b84251626014405d9659003e0304073857d0b1e21843e088630f6e2174869834b021a15cc06294d5161e02cc0ad8101022255f410b40b3814602cca698217972624fc565401d818a0304086816112b6039c00f8ae303522c842be855b0b1e217c86b838d10ba434c1a2879f0cae197c47c820b003a162427a88570df22c5c24886a510a6204c29584cd07ba12b41d583a11ee1082e06280c1021a05844ad801f01ce082c58c8ae30afa0d842ab833d2381082e06280c1021a05844ad801f01ce2c4458c8ae3035215f44c18b2110be0d1486b857082c30304073801f02c215f40868b1f191a430c5714161803e03040738b210b120304086816106de007c073847b13b1058600f80c101ce2c84060810d018a27b40b080c101ce007c23d859310c6221442e90d30182039c0c9801f08f60314a2e8b1f162e2c3c5c2869b07162b2a00fc31501820434105801f15e2202442286790b120dbc10b8b6716a2124434f4217803e03045788809108a164c23f820b021a15f440287a105d60cec88f86970cfa32b414a86e08417007c0608af1100220248698845041615f452b85910ab633f2105c01f018204341b7858914ae27620a2cb6d2cf22d7a057cad100f6234200fc3150416031400f80c1035204344ad834b0afa15cc0738145015e2d9c24882f30b26217443090d30f825174599893f022e04940918a59028d051605f89610182082c062801f035204344ad857301ce27a4057caf7069623143278f46803f0c5400f80af1662295c51640af818a0304105801f0afa039c0a280af16f6295c17981930b260c6c42e886115ba434c3e0893f0602068408b96d103d50516060810d003e02fc8618b7b0e56030410580e70326295c06082f3018a164c18d886115ba1e8418081a1104e1d4a00fc01f094e164c431888510ba434c11b84d328ba2ca434d90e30942147ca9c401f846e129c2c4801f028a1e1c47641458182082c2538593015e218c44280e703260c6c0a28ad50d36128428f8ad0828b164c2be80c50b120c04116814511ca02ec0a089fc803f031411b80c1021a082c253859310c21e843e08863110a208c3ed87b7069602fc861801f042e0bcc49c83f915be237c16142178182082c253859310ba434c08680bf01ce430c0c982170b6a0c6c395912f15a90c6e2c988610f8203043dc83f31755007e11782f3003e0fe456388df15d108de062820b0afa0304073842f015e08dc5bd8b6d0326155c082898310c21f045d58add028a1c4a11bc42f046e129c2c9885f0fde217486980af01821984082945d06362ca41a08320846f10bc05784a70b26217c3f7885d21a6082c1a580c1021a15cc0738589063608dc1a084a70b26218c44280c506ee2d7c49c869b15ae0e2e36283010342209a1bbc4a70b26217c3f7885d21a615f40628105028a22d4190d0e305e61c1ca44414590c21f0442e90d3060224fc0d08117028a07aa18dcaed15de438c08282f30e0e0c3ca444237832623143c3870484170c545a1823701820434105825386b233dcaea4237841608dc2be825310ba434c060810d01ce252c18385890a5a286c25684911ecd08de06080e70b1208dc3c58b4b0e3a411a11bc20b0afa08dc129c9830b26124462242378182039cb6380c5021a0d64aea87971f9204044e586f710c21f043d08bab159e0bcc3a887250b9d082e5a18161818204342c4878f18b625d20a5c1731b9d03060608a41029605842488a4a82c3156c2be856a82972954062816113da052c060820b100208dc86984910946094c18d8ba5017d0c6e28f8aaa84a703040a580c502c227b4105823709222024422857d13062ada105c361041508de0b080c1018a27b40a583612eb2082eb15838b06ed05860a5814f017e0d8406089e510da1564545414b829608dc0a581612cf603120b0caa3093a15640a780bf0b0e03040a583590aea) (q (ReplayFast.packedGroup 6 0x1a2e173872d141a487c447852f10f515668958b468283224c0a081390d15155e1718bfe85df155c17a82ef0b21155e2ab82eb0ab126b65a38aff168a245c57449a7a7225d32188c2e706211a0e2c0872b05f2235a324c3610d050816215864904091fee28e83b48fef1cfc6138f60894f120c253466b9bee038c81742a989a64fec39941978e5a065a152c72d06ca0b6c12a90d30fee046c3fd877705521ccc0fb94ae84a719e415281a902d25d5c40481692eae19ac2c9858f0cfa2f8437b961704a5268e0658e6f13371ccc06184d2854b0a94086867b24320b7c04e911089e715c40608657122e13ca152c679054a1e040d442a583520a9433c482f815219fa152c82f054a0d349f39757046e084433d867f0e6607e4054834128324f2c7e4825505b2194437b81012919265604f84e6847b0cc411e498b83d218f24c2d03f1307410c35e902e92eb0464594496f826e36624b4c5ab2f25259e9a48fb292ab12744aa42f192ce0bcc178856a92cf156417d859292c340cc35e903489b30db426c49578bf64b524a4c5d702f1250e09e81371d8d25066ce81311b6924feb01935a9273166c287490da09a41541f18dfe8ddf0b7c17586ee8d070cf448683748ce31a0c338474f8ca21aec3a78be092571c0c81e435f86be2b22490cf3f1c6204cc77e469d957a1a7453c48219042362474681c11d0920864108d8303863602410c1cf1041246648c8fed03823f0a48cc1cf03923e92231c64908c524567d88fef1c42377a489c40b26091ade17c86b68fff1a1c3ff490985320974185490599d233bc774813d1c11240628e85210771075e0eb8dfe91f30b7416b8a8691cf105431e438591ce28dc4a0838491eb3c1c6e281331d9d23b661f8b3c9137414483084331cb90d8e1b191968d33226c5ab45e78bce1a62473ca3711ce0fb41ef8e1891cf383c1f390708a8b151498e48e58b4e5c5a46fc15d2a89236e0b882432b6521b6436943a91af0d844cd44ff85e613fa25fc4bf098e0452468c36d13bd15b63c1856c919b159c4e048b5a0825a7481c48a78e5625a243cd5831859213e39587e1109e44ba438c2e710e113fe2c0872b09fd21c6396836506231c0450693d706222232436c84f0fc1115617f845490d30d94069d47b09a503460698dc51c92034473c48678b4e58da431cefd1e7e04d48354141912605045d18d9e828305047618ebe8cd34614334486197be2bac32d8b5c8427084c5ad485f82322cc242ec4af0dcd214e3c293e685230ccc0128290908b3e2406e8e5e90730a2443c48339c4a04dc79c47218e4220cc6e2813f1b3120ce0a081431d9d209e3968a0b225e134a3f8c78b0e3a1e947ce42ed821a1fc417685931013486c04e47f185f20bcc2c892190139178e2ee85e30dcd1f6e20c803b07711f5e0ee93748c8f2f841ac8647229d1f0e42588b127c1007600e8bfa8f4f00743d34169803a05a23dcc01d12091ed600e88388f63007462b47a5803a30723cfc01d14a11de600e8a6c8eb700745de4733803a2c22389c01d17f91c3e00e8c688df3007462c46ef803a300a363c01d18491a9600e8b6a8d3f00745604693803a2dc233fc01d16b119ee00e8b2e8cf300745bb466b803a2a9a330c01d1899195e00e8c428c9f00745e345b5803a30622c9c01d1521164600e8c0a8b1f007454e4589803a2b122c3c01d17b915f600e8bd88ae300745e7456b803a29722adc01d1771156600e8b888aaf00745cb44a9803a12a229ac01d18dd149600e8bf089ef00745fa44f3803a2fa2272c01d1575134e00e8b62899f5bfc87a44a180da017c21043958b3e1082147cd15039e3202131c3630841080613196af04020d54267420184c65abc1b6953d051e170424e826504010d8e2919398856b04cc769428f8cf65afa131ccb3012e0d5413184d318e615e2131ccb3051e27a413180a72d5e1a5c0d0836d0b5a0ad400e816902ba49145a1836316210ad600e89e904c6029c0b496af0d2e0ad4250833b05d60e52250d6af0d2e21c45a08363966e13ccb5042b596220d8458f8b2119562c52131c36d034205fc6598097172616b41aa96af140e5a343c48263056a5b14aaa42b5803a05fc659809717260d540fe8025242601a464482b50a3616142924263803a0d54b46836d034205fc6598097172616b40b481fd2d5e12846678227066e079c0f2826306c6045428e852489a719ec2bc44cf83fa5aec89044a78b82128e19a824c894317648fc449d8eb21d6c093449b8bbe540a24acc150c7912463408c6c891f15a4aad447b80d24caa161c2c316321c0459044779bea3a7c06b8f5e885f197459b4425813602e21fcc01d046a2de21f9c01d179e593462643c3803a2d321d5cde7200a037c726438d803a1a4a1c5c01d15b50dde00e96e486e70dcc5db8703170d0dce380870717150c8600e83c286373a4c80280db1ea10c56ab5812685871c1c3818b6e852b430c10b425386760dca116c01d0459085e00e8b09042e2d6211bc01d15e50756bd0878703aa3f2211ac01d15e62d64abd8b62845b327411a42178f462d8a04ec01d0139084600e8b1c82370b6c08d420b803a275a0ead14f06b215d437741a9803a2de20b1c72b130a3d820b0c69d0d4e31c20afc72b03f2269a0a7c72b1d41043600e8b3e81cf007411a40c1988e007600e81630181) (ReplayFast.packedGroup 6 0xfbe1f780ae80ff01fc057407980f202ba24cc499015d123624680ae894b129405743ed87da02ba1f5c3eb015d0fa61f480ae87cf0f9c05743e587ca02ba1f1c3e3015d0f861f080ae87bf0f7c05743f187e202ba312c625015d1dee3bd90068d47460c35144a987ca12a243cc33d21d921b64a1894090d707f453447e9a73621e23edc36110d9014e02989568937182424d475f8ebe230a148c32905211db62ee87da8e6b2334146471f8ebe5cd2339c36d0fd10bd619d867285d7027c4e642df85ea0bac16f8b8085bb0b7447c8a5a8ddf15a48e4803721ed0b5637782d48b7f430c0b4453ba00a402436090068a5f458c38f876c854b0d9439690d32bda0a92067c72d0eba1c0c1a1878b019e14bc29d8763054a227227ec1fd06920dac19b448b82ba02ca0dac1b5159101f603e80ae872715741c9415f82d2122c2578a5314961a6c0b4848b095602bc23f815f10d622cc44295dc891716fc29084fd02be02bc525848b134116fe0af80bf0e6a0a7427e873f1496124c81744fd869613f4357885314a513f60af8169218615a45298a4b147a13544af8a3f138a02fa0afc1692186057c51e42bb8c421ce20afc15f149605a427e868d057618842498739226e27745218725035a16fa15dc4fd02be292c34d86b914764d7c06586af019a3aec3c182bb126513f6520815f14961a6c0b490c309fa28ec4f48a42926727a454f44fd8d720d2c0de81732dd6452499d8fb687330e6425e87010abe0c3c420943082bf292c5298169218615a426a895f0d5e02fc27e8a6302be29ca430d0e31651084e4308212915748bc4558960921b37b46f786bf1be522ae91786bf0d8240ea44ace9b1bde0364813487b8c2a01bc2c283da90d30ff48744385815e33a41868091070921660058013011d187e30f80ae90770b941218ce8905b53448c347f78c2a1824174477b8ef640123dccdf303823f6a3cdc41f131510d621a95de8ef71afc80545e7a522179c1db475f8ace0a3235bc1e70c7914fe29f80ae8d4745bc96f8246877f0efc05744a989521ed441d80012a3d0eee2f183ba8cd71cac21045038e564032235c6ab0c56539a218c933044110863358f6085cb108417d82f705ca2a52210c6b71ba50e164868dfd1bf60f9c8254081810202ba16ac58f05aa164a196c89b1cb210c472d42e988420e14057428d8eba140c12986b9013a1d5c90d8fc9051a0dac235827d21fa0aa2146c09d1f921d7412986b901ce1d5c91e82e906fa09f414642e986a6267c3ae82530d72039c235832d055257a41c582e90cf5140e04e90cd24350a361468646873f0e7c05745018a0614dc280468b8b021cac90f44fb86a21e6a154c23727da1a94154873326be0dac8a5838b05a613ecaf981a889f70aa4399836b2296433433d958f0ca221a2154c68b046d083e86689e906960e3410786a309f5083e11b8211071a0d041e1820f0fba434c11782a88d4708dc1e1834b0e665a34b3d838b071a5bac3cf81a900f6392caec8dcd0cfe024465a84ad24a91a2ea1584d28787028c8ad882e8297137462940eb8a5e033e1b2889480a30bcc395858100a102ee1b2868a815f291c067814b07860d2c05d857301d62d443c194b70e0a5204057852881d7033c0a5834b01d62d2411880afa7da2c4c05d90c315d23f3404893d3015d03ae0a583c30176430c57480cf27c604047e6834b2bee228c3e0957d04622b42067c0bb02960f0c8618fcd164a1fdc2c2851d019e2ba45238b5116921cb417396f2819f1e0ca5b88aa817702ec59a80cf168a1e8c5a340cf8786033c1a5885315fd033e5a783c302964eec05180cf01d61dec5a28b5106d64f8c04185610f72523c3af96a10e0220b460886a317a920b69f68b128f73158424f93bb01460d2c44e88a5105a22144a68c87285e14e486993dd164a5a345cd477b968a1fac57f455982e25b2a075c0eb019f033c3c1814b81762cd2075d40716a1033e7e68f62817702ec06783611f9a2ba45a394b32c5502ee06783611f9a2ba45a3962b0b062004869946d06c22d1c2c180eb1f9a033c574962b1002434c3bd869712222bfc392836d017621640a581a128220cc4101911705a1052e0758fcd168e244457f83610b06033c574962b1002434c3bd869701762164515956f168a291c568807b148e2b4417a83c30ab22d3c25780cf15d203ac1b7872b0f722c4c1869107029521661b78a4701d65314568809100f60bd46c3830d0e561ee205dc361168e160c0758fcd019e2ba4b15880121a61dec34b83c30ab22d3cab78b45095e244457f8a47017611c4a628ad1012201ec6f640cf819e03ae0758b50819f033c589887b0f710876340885c819f03ac5a88fcd019e2bfc4888b46819f3f345238559169e0d84067880321ae256cb6c8b4481d703ac19d833d0ab22d3c7e683c3287a1dfc5e08a6705f259fa075c559169e0f0c3bf943d137a159c075835310b2458c3288b4706c23f345a28ae91692108c24380a92c56157410e40eb878650f44de8b471f9a0d845448375100e1edc0b49653130e2c9434b8fcd168a2ba44d69559090e02a456895ef01d526f62ac83c302062d3a4d7c72b01c915664d790c315d23f342ac49af86c23f340b4946b2a7521ee19f8fcd0d06291a3dccfcd04d61ee47e6836110f644541b780e50a3a2d2243dc2f9148d)))) (q (q (ReplayFast.packedGroup 6 0x113c7d6808f077a0ba49898cb5001b01740478fb30bea172c13881bd010e015405e887510e620443e892a91c96025c011800124fe3edcb5a89b7045e066c7d04001a552392c000805900b647347868fa1085a00340ee81691daa207c7d540bd837a023c7d985f50b9609c41ee896709260f1402c805b1e1a3e840ee82451f5606ec9a140558bea172c40c881b102221dc1ee849f0a4e13341d04031889e023c1de82e91f5a3ec41388fb309ea00c40de8085010e015405e881910224aa472580970f2e008a05ec5f5078e0f0400084870926299202ac8ad1e8d00c6138851f09ea113c04783bd05d23ecc2fa8fad1f6213dc7408055038e4c2c40c881d1c961f6401a93751f42059c044866501b6027402f811505e23c3476a8fab006203cc1848795053a02f40cf44f784e213d40478fb30bea32d472592a92616203c02d88171f420f0499e846d1f6d113e1388417086f37343828fb0859f113c229815484e3023c7d982711b9a0fa47d7864304e2023c7d98dcd07e23ec41f78fad059e114c72580dd1e8d0b3e0478fb304e237341f78fad02d24e343244271811e3ecc1388fab059e3e845fc84f71f590b3e0478fb30a560b3c78685130a2a3ebc7dd83e11f5a49ec3a38fb8859f20dc3d982cf1f5a49ec7dc88370a5623dc2758ed5086e3eec286883c886f023c3a38fb2859f14ac0478fb3106e0f847d782cf00c63eecb018e4b0f66133428e8fbd005a172c30f86250cf2011c36c87d31f6a204421b83a88f671ecc296452b906e1ecc295483d97923d1c0988168906f023c7d98fb107d60f947d68faf24f60b3c418c9891f71190ebd28f0c84e30b4c047827089ef0f848748fae84e33ecc04881ed00c243a40458faf00760f847d6408f8c863ebc3f28dcd083e023c7d883df1f5a00ecbb69312811f1ecc3f28dcd011e49947d582710db6024c17642718fca37349b5808f8fca373420f86431f5e3ec41ef8fad011e1f946e6841f0c863ebc7d883df1f5a49ec7dc92931daa13dc7d5829704e2164a27bc7e51b9a49947d5881f1daa13dc9918f0c89ef1f946e6841f0a5a13b427b8fb8903f04fc7a344f78e92238c7dd408f8fca373495c8fa10076107c3218faf03d24df4047860300ba3edc1258e811d0e08cc27b47e58e0a3ec43218faf08360f8c7d6938b25264c3496491b08f67167c7de47af90220e92382c0e31e8d19260998ed48c8710243e58dcd0c923ec41f6864325463eb2352c007077119263e587051b99190e0de926f1e1a10243e586a503be3e843248fbb008e1f543df82a71b9a0fb43218fad1d024a4c3d78bf31da91c162028e8101ae3d1a352d0e903d5192620492608c8707a406c8dcc8bc73b540068f0c8ad70cec4444519826e3e5a239cc8308e50e4e85f90b90d7e43021c8c5e322750b8e09587992482332203fc07f00fa15aa0fbd3ed046e07dc33d834505c658820e2c625072503a605180e9038a1eca13ac3d905d103ae0fb8aef028a2cec35280eb16de50f441b8b6c81d7051459d81f715de1a940cb834904622cac396875d04ea214c8f18b0506062c6416180eb0c8509d65268b6d028a2cec0fb8aef032e0d241188b2b05ce051459d81f715de1a940cb875d069208c459593e3107a430c0808b0516aa4d7c2b08b190586511a0fbc1f704ea2dbc1c88b6d12362d7a1c8c275028a2cec0cb86a50f0a478c1818bb50586411a13ac14516761a94a0586510f060d340cb881f0e0a2db428c8b2a83ef051459d86a5160a0dac0fb94a516dd07de0a28b3b160a1a940fb84d516d907de3ae814516762c141b581970d4a4f8c9dd834b007a028c8a590cf176a0b0c08a8d1b2c8a07dc8c64145949a0e4417c8203028a0de2101c2030c9209d45aa42038d4a19245aa810316de0cfc1c88a4d2a762004869954516d20be40cb8b5f130e1ad42c18697165651bc1b681a1298a26d439294390662080c5c982d084eb1a940818b6f072209d2324c6a506c2293417c8391032e54ecaa28803100e2da486b87b70fca2dbc324856113ea45345778651163248e4051852100fa126407747e58722276c352439182ba293213acb0512222d7a0cbcad7032e2cec3528a4d02ba01ecaa28b690a4202446dc4145828a20020cbcad70d4a065c577827516de07643c187e516da4f8c9ce80932b560e4458c47e5903e2bba13ac19715de09d45b686a516be50ac26a8b0484eb065c577834515ae293403d86a50c4209d432d8b192776028c46b87e516d214840488dee8fcb188417d872b10620c643a982150fca225a46bc6b9149a2b5c352863d0ff214845958b6906ca20c20cbcad70d4a065c5b68621106e2dbc46b8b0506d607f489693e321862d542b08659093e4364161892f2562344c51a8d1491af065c5b6883716de20f635293bb2186028c4988b54906f1a942b3940b0f0654b4328942916aa2c143f580a322b1065e352878506922b5c663885306d22c140cb8b2a903f5d5cb3d8b55160a245c5af4519acde2d7a0a2d0d3028912164bb8670873f121428c41b388a220dc0d982e887270e7c0578393103d1d8e41e884121a6228ca1d830f0ec523365678b39227e2d02461c64100ad189e312861f15b90fee2c0872b11ad0f761ee862687430f741d043a587ba0e921e3c3dd078d0f161ee83c487830f741e040af87f602ba311c623015d) (ReplayFast.packedGroup 6 0xfac1f78e2287b337247bc83e31f090f0e71a909f07c642221d0cae7085e2d021bfc5b30b4e17e429743779f62588c0198e0c86b70b84a27434d87d23702196c89b086a0cb21a0c8f5068204f40988dae868325bc762431187fa1fec1ec4245848a370217acf791f220f7c7c242db9ef23e5c1f58f9085b3108c16c8f7307be3df216cc3eb07ca3dba152c3e31c1109de318956484d3202c17b889e84ab0efc280420ba0be41341f0905483ab13fc0988050838f2f8437b9419038e1ccc0ea8781243604347ad828d032600042e8875d0d72094c176921b132206847a481bd1f92040414e837706f20d8440090d304221e7c17a96e304b225ac32083a083ab082c0e38679051a075410841c797c20d643ae81c70d72094c8a780ab0e66085649385e90af1071e1ad87330cf207f48aa941917c202c4055828d038e27b40b4821104aa0bcc10a42558e4a1cac39686930cf60c041348b930599085637b84d327d644ba0fcd1850339033e1a5867b27ce0d94396879f019e08449f680eb0e020c4405d81310139046e11b81f9042a19e4107867b04a60d1408d8887266e19fa08dc1010e5a046c10893ed0f3e5814075411b84aa046c38182db2759085611b81f907860d2c15482110682075432882150fba1f8c45282770352453c0cc811b046219ea13bc2a9042226c411b41d5846e09dc0ea83c31ca6196c8a781a884ef08dc16c81a90cb624ac11b82d90352196c1a086f70ec222943f182a50146525c13b42a5a2b60a9216cc237069a134ca15920b0e650a9611b867f105e19743f5827683ab066413582370d72039c1be830103aa0c0433d86b901ce0dfc15286f7104d0a9663581a90cb624aa13bcfc50e65066611b826b0716496c0cc40d386ca0a3410882d904aa0d0415287ed04ee1bdc5f0865101a510ce80d902507c637e2211cf7b1ee20f847c3440f9c560f8c84c43f9a7da29021f9c15f0f3d0a0e37596bc844b07f41b68243097506761b581fd0692489c2bb966d28724484112828303390f1e22184e287834fb418343a386464afa1b8c46d08de3aa2177c2ed1ea106660b980008183066406084b1095a0b5616a834b05de16f404942ef85aa1b4c3c08217078e0fe216ac6b9219a094c10b83c10865066625884ad021a06640ae816883330304258809d095a05a41778990818311e425883f305da20241d184b1095a0b5423c83f305da202431a80c102d205742118371045e06f435c829d034206a41bc8199100615f4207864e83330de481c8fe12ade200c2fb81990b6a435c3e8940510e6197c1ee437188d20dc4292956f0e250dc61b888070f6e130c38787c90a69130e1b888010fce07e4ab7942d0df111a62be864f0b0e1d6c2b08c928847085c35c875d08d2094a060c47f0d7215c432b80c10b2202a4211858d04a61984279846986da5064366895087e711e416a84b1095a1ae4176846904a61d741f9880902d20c1c4d244698da611e416a84ad096211a41b6866288f327a416a84ad09621ae411a8252878b4b2c96142d585aa0d24234836b078a1b4c1c34469896212b410b43158b860c5216ac4b11012113c256921b05aa3d8c36996ae85ab05a490d911105aa1b1c16c8590889f032c21bc99b243639ba219c21706d608d48a191752cd6130a207d0d72db10f1e1b58479078b0d2c1b5857703fa59b43a291550db24cb21e0c6d30b910e864c384d2871337dc06c902e86af0db40fe955685af1d94b89427f85ba09fc5c682d9170509fe16b855684e30b9418d40dd81360372122cf8707de3dc2070c0e11b7a370c1f08dbe838f0d5c3b48388837712341df8f7a81fb1bcc39d40f38e5602fa070c0e11ee60f8c7be40e187d20fbc7b740dd888e10aa047c1650bf6014c32087d30fb21bec96740598b0a466a000c08f1f6609c4000841d1b9a103c7d684031f5e013c00680590052172c65c81690f5610b43d7405984e2000420e8dcd1e8e037406b813d026e392c2f18e8080ab12ac0b4400d9f7a09c4000841d1b9a01ec0478fb30b3e188433c84ad02d1000621b802d04e23ec40478fb3082e102c9898fad1f5e01742e585f500aa003496c83dd1c9621d44398cb5012e20443e881dd1f420004955400d80aa09c40068521262601742058faf082e3eb40168fb1011e3ecc47b86b912ce1b047de8fb50b32167402c808703ba02fc7d080e11c96025c01194fd1f7613e478680fd0aa611345b940e1a552203c44c87d12a423eea02ccfb1196a4cf47258fa12552226413f883080ab4c4c7d881bd196a392c0708f46805b09c47d8808f1f6610dc20b840b26263eb47d7802d037a122465a933d1c964d247db8433017900b60478fb304e210dc2058faf0bea105c7d693131f563ec402a8cb51c9600b496c846912ce1d349944055811e3ecc1388437082e3eb42e5840b1f5e00342908fab1f6207b43a5874d1f763ee48ca93271e1a152c7db403188da1ed2006c271001a3ebc2058436801b113c7d68fb1011e0ef417480312626003402a8059196a392a02cc00d011e3ecc2198059267a4d247db80bd88da12a202cc08f1f664aa440787d1001a17d47d0848900b603848c0809d045e5ba418440559f62113c7d6808f077a0ba40189313001a3ecc2fa855b00aa392c95492d9101e1ae44b387d1267a3e8494a88990e5e3eea02ac0311f62)) (q (ReplayFast.packedGroup 6 0x26433e81c7045e268a04cc3590eba1ae4129914f0aea2494ad98099042e08bc0e3867706da26042d785c12d1108568a7857506b2430c055822d0ee6085410b422d8aea1e3c1164097813e025c8b44485a4fa1212297c63d003a45020cdc46903350bbe90d82ee8a1719c438f44bd8efe12f2272c2f30a6913461fd80a6827f050c09f81391c3e3bcc45e8f32897b159c50944bba0d6414c1f0905c897340941f0901a88fb1e2c6e4443383fa28a412342a5a0ba0a9482941758b9a05d2207c58106c2431ca37437580fa0532090c52107e6148c072839d020605a2057c4d1015d0436404810d24361fc490d840f0d721d747e496c704a60bb408080f1053a0484108414786b215d433e8c9682430d8419d8375100a1e843e086b901d61e7c383857f2afa20ac4e881470ea2172c03e80750e520f743de8120881f486c08689e504210f5e03482e886cf4a3c00e931484bf158c29184eb09ba13a412f41d7acf21a6c89a41c583ee0d4478880a3091e04049f6816902ba065c5678b3700f6071429081f7091e04041a88f1101464fb40b4819702ba2b3c59b807b07ae2d0c0e282fb0ad225e43ab840f06ce49143bf943d08ce56ac0978b390c521fdc24381d686cf2cf417d83510c4223b4b1383671646236c57e440f959e11fc06092451672188425d43d783ee05a40ae8b3727da065c1a88f110146123c080815d159e01ec2ae8701038a148459e87630979071624c81c483ef07dc04e93ed051a486c0b481970352433433d82a98e0221c409880ba83ef027490d838b218607dc154867883ef486c86693ed0d72094c1eb921b219a1ae40fb825287af1de434f858f09ca4f7cafb42df9c9a401406a8e9282e7164c0b9877884ff0b7c13f41df8a5e077a1bbc30d09e50a7e5d982e884df18f400e863682c312942ad4057a11642841f18e38809b018c968401d853e1774319804d003a078487483a880a715c47b8401d8bbe0a7c0268fb1003a17742ec85db0c6218cc2d381bd00ae418483d90af1fe200cc9c087c50fa205841eb829b1d6244ec0294161803a0a7c02685d900ae41842ed90af0bbe3ec40de85dd20f600cc9c087c50fa210ca02bc6312276177c14f804d1f6200742ee85db0c66169c2e281bd02c20f5c14d938506ee015c13780531d4e3acc5c88e6a84df3f8c7fa9261081d014e0298e2520c6492493090b280af1f4c3e3817904de41947f190631d4e3c84320823300ae4984833426f84de389c75a80d71f1905862ef829f1f6200742ee85db037a11f43e987c702c2404a23ec01d053e06f4219d0051faa407402d885b252a483478b829d205e1454ad0440f8e923fda1d4c58d2025066e207908082c300cc80293812059023e826905507c637fa03cc19b1c7501362ee8633009a023c03c8161075243a421943a99bca3a4406b8f4e82c301e40268160811f18c431984b90b3e0134047816183c23f82047c6330bba169c14d843280f318c431985f4809b18c431984b90b3e169c319808f053618c426f84b90bb2176c9988167096a10b400e85df0bba17140de804d208e01e41e18e091c7238546eb8e1f0c8200cc9c087c50f9a1f44463881302c24eda03cc00100ba406c807826f006605e43e696d310261cc4772404d80e601e41e1804d033742341f190a2809b01342e2819b20a63f0483b93810f8a1f449069295211e0a7431f419b809a059c1f190a120ba3f1c2fd864127021f143e687d10f26204c0cd816187521bf40b0408f8c6618c40de84df0bb2176c2ef85dd0b8a000475190412036411c8228033011d11963cc91d6880b484c8c584648793016c1e441df8afa41ea0b2c50b07a500760ef81e9053e177c2ee85d90bb618c431985c5037a000400e9013205a3f546f6858d24de3c5c0b281371ead05969378f172052404c0b28a5324c240bc37485ff174e011c32a847c803b18c431985f50c6218cc2f185e9247e10142d6801d208917d62cf84b88bd310140ef84df0495178e0f485dd0c66178c2cf84328bc718c431984b88b6b36e46d181311b2916b631881df03d216a42f185ad0b3e16d22f1d26f03be0a7c2ec85db0c6218cc2e29029205a3c5c930902f09be3f5447d88c3205516d66fc926f1d463c7c7b181370d5d16b6901824a8b2301f46f6458d9bda0f8c80e4587acd238fa2bed09307c6388a2b8cdc107c63dea2b0cf371f1204dc71145358e061d9a14fc6310c6614d414f855b89322d6a14fc29f0bba18c429a86330bbe176c7a980db0002156c0f490191d2a40044c9826f052e2c7a2adc5dd053e3d4c0718de88aaf36f41f38f6e8a970fb46e2429f8c660f7c1f685d90bba11fc3188535091a11842ef85db0b4e152c14f80008a970fb41eb829b1b0a036c6dc429fa04637ac0f481e1006a475c8018fd31e2a09bc14f8b1f186a5ccc2d645358c661292297c52f07be0f9c708452fa0e60fb470d452b8b3e0b62292c909061914362718e0920d20f9c1f8905d254641aa27bcdbd07d6370a279c4f709e60fb41f58e0089ef41346ff83ef20bd13ce6fd83f1209d138e704905307da41a2261c3ed1ee512ee34d91370d8a1cac43f897f167912c685a8e39217a0f9cba990a0895b500497a8da9225111e60758acf15b231fc56f446988d20f7c1f38e1488d3387c1f69076886b0fac1f78e26885f429c1f68e2c8847) (q (ReplayFast.packedGroup 6 0x7ac0ac82232832167c0b141e580ca1cfc18383550ad2079429183f503e6106c0ac95cf037e211c21041f380ca148c1aa856905d20e542cb944928321a140ac41e580ca05a40f28529070a167c67d409d80ca07fc0078051060e252c4f68169287a0d542c2851d0a422e3c1fa81f3070a18f42cf809d140e272c385851a83e70194290851d001e0144183943d06aa15a40f981eb092a53444ea815883ff07fc1fe806503fe0d542b482150c0e183420181592cea092a10ac06503fe148c29083db0423004cb6341ff80ca003c0288307129627b4a1e81e504220c7c0ff421180ca0794183894b287a181c0ffc4b509e50796032835507ea55242f3409d80ca15a404e859f02ae07fc279409d80ca512467d94d0801f027449d800f19662124b63806502fe32ccb5789ed06aa50f40fe836d1302051c3519279059a07943378065287a0d5402e954b0422148c25a41e583ca180c487421180ca0ba413185e6801f0274a71800f1f92027603283550ad202740ab420f849211ec1234201a2f201920c9ca1f126a323a04ec09d00ca003c058917882bf148c03241478a3a0192007c051061a01941aa856902b202ac0fe836d13020924123800f059a0b1c19982250a3a4baa028c06506aa07f49f1836b09aa44b486194a500a227a40a396ad227647e49c38226828f019426a835506d6529486181fd00a227a44bd93bb016202ac896815f27c61f5c0d68653277205ac08fc2c3281e33aa028c06506d652949dd80b1015644b49f1835503fa0c240a380510fae4f6c1c6816b231a2ed41618c9480a3019486193e302020daca52815f173215dc5b98201017e047c5998051161d047e03293e327762e642bb90c316e6080439f80bf0d2e2f8c1b581470156057c0fe811f18ce03acaab8192840301942b48585140e154c290808283bb04c477a41c7868e0a620dfc001176206fc0e58dd8835301848924153891208ec7eb412d8e064f448e7411ba6a64d62086c46d08de402c99e8e9281cf1b9cb91967d23b5033e71a90b107ce427a04ccfd1038237a2032c0650e66019404c829502350196096809906d6071c3cb94390696039c90583c52426019402e879f00fe03dc2da82110352134c067810d218619fc38189e905aa121c944902c825b039c04c85c906d6071c1a5920b021a24dc5cc874506110436073809901ee06a410780ce8133039c0868809243602640a982ef060e077402e844f025a57920eec15301320bbc0ee8809060e039c0868201242610dc2b783a3277a241c0ab420181ce026408681f5011603042b7914f06f648448c581a9233e08d20fac009000e00d43c641938f1a00d466680b882a7486c40482ed1321026690d88090f3e0bb404c830d02a636ea04cd21b10121e7c176819300fa36ec183847d01ce085404c41938402202407386b9018218d46bd81f5062e085c3ae8193042a094a10bd5e301cd07d60fa81ef060e06840d392328403080490d879f01ce01f40608fa68403486c6dc41f782aa055c1aa812e838f433c0fb40e781ce071c3c741f9a7c601fc048863d0c4e38c4294859f09d622544c782e8833b36d46e481391c1105ce08c8b3307322caa04ed0c3040101fe0a3807f0f3e03dc1a585270ade4fb40b9809d026e08c40ab8211035204ac27687031e3502760b9814700fe027418087b102563c0204ec173028e01fc293819d028e1e7c04e807c838f03dc3c3419d828e4fb43cf807d00e6067431a81c705e608420e3c31b07563224909419d828e03dc1904173828e1e7c0a9c07b071501fe0a3815327da14b403f8147013b03dc060832080ff051c0a9809d01ae038c03f8e9882a7051c0a9851f00fa1e7a0a9c07f028e01cc07b87a50e3a11da03fc14702a601fc1c5814701ee07dc0ce834b00f605a42b98b1b118a05cc000419d85e219e41c5807b0b12164c34f855f0c4214d203fc1470a3e01fa0a9c147038e02740ce80f7069607e40b4807d0a3e1e9438e8ceb042e054c76881331e1249b4ace884309fa48c210bc147013a5b2c4f580c683f3051c0e3809d06964cdc406821700fa147c0fc4217828e1e7a0fcc7970229071e0a3819d01ee0d2c0e380cb06d60e04169879f00fa04f428f8211035219ec3f980ea838f4d7c065419d86965a34065414f80d2462a0a3c15f00fa14840a3807301ee029c0a781638e7e19aa0a7c163028e03dc1a5807d014e01ec03985230b3e1cfc1c3836b0196053c1818bb503330b0c23b414f819606d40a74163828e03dc05381630b3e024a0b1c73f0256320c071813702863c820a3c07d00f64f8c08080f725c60c0417e81470a42029a0a3cacb15be01461a1870300a103de1a580d30eba0e1c1b480f701ce1ae412940f7a29e034ca0c897306960e1c1b580cb06d2024cad585750ede3f242f0815f09da5b2c0a380cd09da4d4495996830dda165c2c280bf02c61e6c220872b0726217c7a140d3842e156c06981fd0eae13f43c1822f038e1a241b587811f92453c8a580f713c212dc0ce81f92aae01a4301829e81a73f24080834b229e1e0c2ad87810cf20a343cf8211046e0664b4680d30cf5156e0658216871b05fc0d18022842f1e0c3c08679051a0d2c10b822f06d6071c328822d032600041c084d3071a59bc180867a845b489ca7f8b98842f1e0c3c0867913361e9c3be4099a436) (ReplayFast.packedGroup 6 0x1240b44175a02640541f2901082df0f947944111851a26543c6404982ea012436a825303e607fc08882d902de08249828fa68413020c16c8147271e020c111416f810607fc0f980490daa05d408882d900d205bc8c5938e82df012436a817503fe04444c782d88223012436a817503fe020c0f9825304621b2c11a820902de0ba413a8529220204449f6807d054604e4279830d03de0c5c1bd96cc854736ac6d383eb1b5909d602486d502ea07fc04181f304a61b2c11a820902de0ba40a3938f04471914a4889730357288400490f682df02449688011002652442a984e702de141c26284030356170cb3442098412051c1c2828d178a17c4b6e82c304463bdc77683ed1b35088e09e81311b6108261468bc52cd253c4b6e827482eb4e3487f828c816340741f09012809302c412981f303fe020c0b0804902ea12cc9fc826f18f21dac1d48363252243fc8cc958882eb01240ba89250d2105d6024805d25a212f2024c161016207fc0248f0502ea28c416c85d922820d9c137863d0c12262c7b0960f0dba58ec16682a31ecd05d62b88dc11ee24e34766813302d101260b4816103fe01241b3826f0c7a58ec63c80d3091620cc79c898b0272418a024c25302c202c40f981ff010612cc5188091037a12dc045804900c212bc26382090402088c7d89027246e13244b9805104d605d43e29513097513267f583e11fd1131e34896dd229d12be25784bd83e62f1225dc441019a425485483e120f912de04181ff03e6094c058848f09670ba4ac1844fa5221374004844e895f3f2434840b1a4c207fc25780bf10a24c14ba9872b016112be04181f3095e0044a48938e895f094c0f98083230e16c42fc8a21165912ae1189140892b049c2e084b2891f00dc01a828c88fb3f640e08df088f72ce42498b40872b17741ca4463820e4472227d4910aa507e661d8b3880cb07e40324097812e019221bc4bd00c90c46188806488434594032441da662019220dc52b00c9097e12f806482430484032405980b20192207c87b00c9100e3778064843b087403243fd927201921fac7fb00c90d8e1b18064878b52040324395920201921c9c54500c90e3642e8064871715b40324385891e0192081c10300c90d5645480648667248c03243219472019218fc91f00c90c1626a806485fb4f8c03241d983b20192178d78100c90bbebc1806485db529403242dda816019216ad43d00c90a7e788806485334eec0324295a3c60192146d1c900c909fe92b806484cf45a403242638b0a0192129c59900c909062cb80648477148403242378ac6019211ac77f00c908c63c28064844f12bc032421789560192108c5a100c907fe2cf806483e7167403241eb8b3601920edc56900c906962b38064820f1594032403999520ebc01c943504ba041a0cfc0650c1e159449e8463024d05fe395840e82af4b7c8b7824a8287181c874829b0495047e81a86bf132d042e6f58dd900b618040cf40f580ca15943018668816302c407a8e2907d638ba07ac3ef07da42aa058d0851c260fc483f405580ca02c49f6854702ae020c02a80650b3e1d5c6768083083a106c64c813702863364699941329d64ad46bc40b180ca02c42918082816301942a3815902ae00f43ab89eb242a5b4c04184ab0e3a047c0b440518aa6139c47e400f80ca15a41aa815700ca003c0d2835503fa01441b6918d0aa901460bf8051061a03d40ff81e4801f05fc028830d01ea069492083552c22003c1998757065e47d408582cb015602dc05892a502d605a4a63811e834b430c03281f313d601440bf800f035a07fc182806100d603d407281690a46027207ac06506aa15a40ab806501ea14744f540f580ca03d42aa410b83fa0cdc012919881eb01940bf800f06aa002c00984c7021603d40ed85210349076e03285850c26185428d41a5a54a020c112417f80ca003c2b4817f0342068c0f5895b03b616140d28ddb0b721d64108851d14420452108c0650eb216e42c2895b06aa15a4bb18a2113c1069603281db03d650f400781a302fe0d5428e81a50e3a59244f081152ec5076e0329179001e07ac10881a10256068c1aa89e100ca50f410b81a5834a170caaa81db18e601942e085b70b3e1b8210bc4c904ce1bd49e180fe8423068439f41eb801e068c0d0817f00a20d540fe894b060e07ac108854d0a9e0cdc12080a1098e0792108c06500a2003c0d08307034a068c0bf82170e7e18fca94851d0a420ee4045826f05d2167c108421780ca0c1c4a583550ad2598403281e50b0a146c290808b184507ae00781a302fe0d540fe832b0666240c0f9414f829e154a0c0d44300c9027603e8180801f003c028894b060e02740f241819b7636940ae8790813b01940078051060e252c86181690302027428e85210e3a01f41618e04830301941aa856903020244291898d02ad060603281810a42003c0f5418180ca05fc1aa81fd0ad25db4045824b048e018c0c08156842b3c9c79683e11e6908464a584ba83030194195801302fe02740078051022a230428e84e109da252c183873f0dea060400e85c109bd06060f681810b82438425d41ff84fe0b720f9c06506aa510a04ec00f013a07ac0328a250a3a1484108808a83d70144183894b03cb03940b1c73f0a050276032800f00a20c1c4f683550ad207fc04e80e503ca))))) (q (q (q (ReplayFast.packedGroup 6 0xf0c2438b65093e0f0e5ad849316a50ee62528a528417082c1f383f11ef90d064a78dd0839f37b40e79026848b09141a084f6869b3dec1a68f86876f38541f8908687633e447cb83e51f090ea65e280b90519005e00b8f00827f04fc82e438f844e1104822429583c228ac125421593d64b420b7c215052a05bc79243678122018c206910113ed07760ed81dc852b0fac1ef8f2e83bb0bf41a589eb2f4d05be0b7821482f72b3c0ae8a3a824731540ae86ae823b4e0c8ab817a808b019c063404180ca04740ee820904c60494091804503b6020c1998041051901169c687cf008a1c6c1c782948083010422583b90b5631f214ad45325dd0826032852883bb04740ee92e91af5077608e8065089e4e6c22580830a1e04aa08ec1dd00ca216408e927483bb5e941744065828e057c0ee93ed0696019414a82310b7907760ee81ff0752057c03e809127da0c343d68e0883bb057c1d4807d06ce0774048814727da0c343d68209257a381a1d4c14701ca0d9c0ee815f01220ec41d493ed0f590ec60b486190c3e294c11393ed04110ea62c08753111a434ca378a4486cf051c0794341848a0fc4261425f9b7a051c0af82271b820b5c1f597531b8507760af84dd09d60774129808304be07740af808304a613ac196c4dd052f08dc9648bc50aa60104212425f88c60ec425b420b9b860f946df41dd83ba13ac17e41dd8416077412f420b841601541208bc884bf13ac0af809102d2097c482420b841613ac27495bf26a60cb410584eb2b7e4d4c274815f052d0c5e1a084af062e0f9c7184341a15a42641f48e2a841713ac274815f232e082c196c30d06a2149218bc3e5095d082e0af809104be082a14bc091052e082e3d6850c8297052c1054311819a49e426c413d827a0ea216bc55707be0fb46df41f3865a2baa0efc3df07d6407a047c30d19d2023a0a5c14b07be0fac82b41dda7da0c320a5d04f07ca412a09ec13d07be0fb46f5413d9bd20f9c808400b8016047601a840281c7038c760813d1e01038e09981371d91033e0208316805707740bc802b023a077c07183e71aae033c129814b1089033e08e802b019d038e0ee802b023a424c0718f7e8297010498f9713029611620eec02b023a077c0bc92931922077471a8253051a010416b41dd805604740ef8179252605a498f91b1028e02fc1a0872117520b044a24179823a00ac0bc8e1b1c460f94716417982f20fc41f3909a82f3429c1f49092823b00ac08e817903e607740b482cf859e09b60f582410621077613681eb048204f40ee8311a71a13ac229844301a209d2136cf7f07d23e4a0eecefb07d23bc20bcc02b07864e2c949828c823b07fc71a40d1808a03e487b402b8056034408e81ff1c6a0fbc0ff90ba823b03440158423085d0346015860721d24e1414d80d102f204741b3824b0d5e158406d854a82f3034430386db04dd04766c583ed1d610346ba982630c0e0a6c8c880d1028e076c282821101e309bc0ed8007002209d4113842b0c9a46ec2d48bc50c7625f44f5404b83b60842015c02b2066012c06ad7532322001c0a39712809700ac841860701aa12cc01590830c0e0a6c756804b01b241ea06ac02b01e2420c9c280d481e321441fa8007230e169c0a383b281ab07740b44059a1e2543a025c02b1c2238b42ee8607009654741db404b8c0e1774648975323220a6c0038d8b07720164221844b1c4603546be402b80963844078851300564e341a08168805703c40a393911baa17342898daf0a2240fc28282631922186422c8d7d21d200ac6f18ca3008e1f4c3e3817904d61d1c719928d105903c61ea84e907c238ca025c26d00fa0fc40b48311086613d40a385110a264e4481f8f371f62588c874804b0b9a073c7f882a7008e1f4c3ea87c70f7e05e4957811d04d63bd407888c0886705a418883d509d242bc1f0d2612f110f561ea83d30b4e1a92188c1eb0482110c18882750a0a0f541e980132e0909b61f8907b03fe42220f9c1f3210638441f4907283e710cc1f783e11c3507767958f75026e38420b0c34102c2057c0a3826d03ba07cc77d840d26423bc41ef8eea83e70fac1f28eeb03e63bc2136c1ff1dfd05860af81471eb60d0409884ab03ba09b479e840d26420582255c1ff1e8109b61f583e51e5607cc79841dd9f12077479b41f380c600ec0f9402d81220ef476e8edf097600740f481e724f600ec0168ed7052e3b84bb6826d1cca1d242378ee31dca2a3425582f9180d12ee76c83df1db512de11b8bc52592116405c44b3844e09ba1f1d08f214a0f8c71e40b18162409a257d09d07e2387a247c30d0d0e0c2a227c237020e4e6a1e1c1ff07850dde1bb9040862308dc1884433a1360f8c7164377a0721aec8224363a1d210ca194cf771ede11d47384317808a0a32188c24109ba09d2151c60704dd088e111909d20ee0fbc70f422384460f841f48e1484eb154c02ac32900a9088e71883e3210d01ce039895907e22482104c7ad06ed07ce5f7831082c33cc41ef8f2a80930124bd282090092475c0f98161252207fc1d44209891e07cc02481ff04124f2401e97a505d208049fc4209895e07ce02481f303fe020c36a82090446051c287958305d2475c00494908447012436a820903fe088c174805f80be22f4b01828c844714a412981f30106113a104d7a50093) (ReplayFast.packedGroup 6 0x85c0de821f0399062604681bd042e068c0a0818b024e179413f823b25be102c10f8451031207368838289030106260de82170bca062c0c4830d035654ac35888ab145d062e083818a8347085c083860707fe177c093818b884e1654a8b845e82830504046416b8e56381a0a0c40b047645bc7eb408d837a43a40a081a3011a3f5c0b581bd034602340a0818b000e4a9c0ea94390399075600e834c839b43a4474952b0d5e28bc04086231bdd062e861818a835708c410e418b837a068c0b5818b05120bf20b5c141034605ac87481bd011a3f5a0b5c1bd0412098c0de81a3004a0c2c186816b0a2e118caeb8b9282d7068c0a081bd06160234874926102d6032ca9586af0c4a02046f741a3828243a40de809126b1053e131806d0a2e053c474416b86da123a0a0c1bd0c0e18ec2ef8141003a09ba0a0c7cb21d222fc099c2a30227123402140f18f121c52077c28f001903860708001039607346f740e1800257046f340dd826605ca061c41d08420a0a060c253055d02861a389a6813f0904222827480a316acb3240439496014400e804307aa0d2c1c3836902561cfc45380bf12ea3d12021cb3906c20be4028801d03b60f14072868b0dee4f2c0ae804280e31c0c1a181d480a3292c028815d00e1014604f82350462014204fc09f046a2d9a04fc07106c2027c88a82f91495027e0388147028902760a380ea80e308c459c4051817e2ce4525804385f20fec19f8b66803b030c182807103d6090402a814101de030c1138169018221ac00e814700ca044c0b584e701ca490404f93bd060e252c04e401d80e207ac0a080c3008600f400e91bb0136232c007401d8282010c01e8071018214a406e81eb048207fc02a81a301de030c113827500a2141c00e941908ce1b5c23581aa803b030c07781a300e2030429480dd0282010c01e805503d609040288151044e21ac6828275098a141c0ff80a10616088c36b801c8143030c077814100aa01c411381eb10d6010c909803d0482014406085292c5a09d426281511a0a068c06e80f10656028410281c511ca0a04070420583fe068c07780c3018209dc16b86d7044503c695880f08357071407040f1849a192c13b85c0808701c406085290186089c0f5886b048201540a081a3053e453c19183512d961c7406380f104ea0144262804303561b3412641ab849a1b442f685c081e301c40a0829f06a25b2c06383230186089c10240dd83d6090402a82270182461c17885b10e8603740d5407183d601540a080c30182004c003807121d201a44d982510a5227ac87b82f10a0a0f445f680f084a3051c4b84071828203bc0618251002207ac11380710a9a46f421594910b7216a42d880f1001e27acad980650646129a078c007002607ac12081ff0182044c87b80f10dbd01c60038013002207ac1208055044e030413a84e700a214a487b850f098a56b40388c2f0362170418a4251800e00440f5824100aa05040d180ef044e030402282510da22dcc07082eb00a248c4ad481c484a3001c00981eb048207fc02a8141034603bc061822701820944435827509ce014429490f706a2141c26292311a0a30bc18a846b06160b9415242eb800e004c27390f684a3004402281eb048205040618227018209441b682ea84a310ac2d885b90a9a011488b873d0a3614a417583232b66044c007401d88d6007424a414183d6090402a825101de030c1138169178a0ea40aa886b070a004400c809b2462154c1968141061a4ef4183432d8a1204a2128d4390012030c113824103d60cb4128926d0a120db4102827484a30944a1c80ef0186089c0b481410666173c1bdc38506190cce1c28306865b0944a1c80ef0186089c0b480c10a521e6403281410b9e0f02128d439001203bc0618227018209040f582510a5225a439f806506da129c10286f104e909460f58241044e05a42838515028209d421591bd0b7216c4326873d06da0afc12841a3844e0304199805504824e3419640ef86f61b340f580c10122030c11380ef2dba21ac4be800e81df030c0608091145603bc0d183a3053d03be0f580c101dd0dee0f580c3018228ac125806101df4b44b01815481db051c05f40c38186089c0b4829905fa00f41188093018201f4114826d012217cc0f480e9897240e2061c22701862bf459b83e101d2245c57340e98182089c0b480c315fa2cdc62a83e100fa076c23f80e906f5030e1f080c1044e05a403e847f02ba03b421180c309060de40ed8807100a1edc3e080ef029a028c0548101265e2b82076c227018205a403e815d08fe03b21f0c0c1044e05a403e847f16720574076822702d22ce40ae8b53018201f423f953b2a8a201c24b87b707c203bc16a80a915d903b607687b7100e54ea1d3c147074d08a60ff8df883e708a4b2181f2895f3f940af90fe895753c4a80873a89070be462a447588e23a92227c46d08ea3a9a221ce691d4e1a642438974886708ec8b741b59b4601ec0da8e66885f236462a8891032d103e20783db00da0b42212cc7f16b90d0648c834088472d4c0618b00802f005c7b0434d84621b9216bc4830929082e105834c80a70b5c029440d8e7e182c39d836d25010fd639f860b0e761bcc16343e7a14a42e41f38e3c87d31cb444843e196722d9c1b0815d05f244540a3820287ab076c11883c48787)) (q (ReplayFast.packedGroup 6 0x3f640159033042e239c8148461202e093c014903d0ba64e9a06fc015037a3f5c31e80e3009d02360de95170bca4e1c046936d031902360de8065002a1a24046937901be038e03d83f281bf545c3c48e56811b06f4a8b8015007e026472882ef01be409a00dc6b90062005401f81bd0c3207247eb80991fb2006c9a98e6d2236038c6d94031837a019400a803f085a37ac6ec8df100b61794a8b808d05de4e449a984150d1219d46f7871902da00c430587471bed038e1d7837d01fd00c66f78ded1be62434018408d807e00540de8099011a0074093813c81330ba410b853e811b06f4046863c81131ae423f82e901c606f431e800d0132175c9c18033101e205c23e93330bde02246f593a71bb102260e08fd30112536a071c1bd267247846f88fd90bbe07043f24097842e118401f801505d206f4027830d0616025ca4d958f0f11036607185b4812f093c2ef9361270e446c4fc8789057225b201cc217002a06f4027830d06160db4478825d21fa00fc174803908c24d8445f822f053a10b400680992706203c3e8810b017a07047ec86bd01ea3f6a01cc1bd009e0c34185836d002a097410b803f05d2041c2ec933900724b1404b82d107ee036427d40e78f72003206cc015007e057c10b81bd009e0c2c186825d06da0ba42ec92c505a247ec47890fd020e4d84226855304a6526a027c10d009e039c06c411f837a064a073c217002a06f408f80e7267a0c6c0e581d10002126c44a411f817a005401f81bd023e06bc0d6819103270ba44a980e0832306f424d9333072e00040e596712009047e1b68fd7037e1ff412485df0c0a0cd206cc10d042e0054066811f196201ec06c80bd0196237474e411f809e085c0de811f2a125aa40c887ad0635064612e83512e29047e066810d002a00fc10b82e901c2047c05e877b0e46037c115411f837a02dc9a9410d802a00fc10b810d023e061c0668217037a005401f804f021a1eb408f818701ce4cf4316825d06da08fc1a88336830f37cc6f6846d1bd5047e17d82f71549043600a8de681cf06f47eb93a3037d02f603d8a52809f06f417280bd042e00540de8de7200a013c805807b07560c6c529877b0d7a4d548049517037d013e10b9005007e400c00a8de7085a06f411d804f082a061c80085c50bbe568401483a5037e4034407810d0bfa205ca6d404f9bce013c80281bd01c23f5c80387a9021a14ec3da40bd837a0b9410b8015007e379c8019005017a402c91f944523c23f5a05ec46d00f6036454c86c314f100560de8091082e047c0de8193002a068c04881912302039c11a81ab039a199445c86b9007e10b4032812103523a5c73384f91d363a8497580bc835306f439582fb085d039e0de86e5087208740d480e6835706f41a68231035206ac21c80e781ce4c0c4f780db0a6507360729757014d06460c98191024d047e0de8193020e047c10881cd0122105c66b839304ce545c01a93751951047e0de80650346199426581cd002a079408f92eb043606f49a3866511721cfc432898d05f9047e0f281a3037a019433284cb002a0734102821b0882047c030891c823f06f40c988ab002a460401f86170cea59f4989811f13dd086e0de81931156094c3328065020e100c2268b9e840b005406641e5837a00548c08091082e07340c9803f145e03342168e9b017b3a7474a8e99017a3a5a0e6c1bd083e18f2093c6290c5e049a0d1c1bd031308ec048418589f20a2c2378eaa82a71cac82d414180ca05740cb8399168500e6125836d0aa1005600a81bd070500560de8039002a32d414c4015832a00e400a82310879005601c81bd002a54fc96682fc802b00e41b582ed037a00e40c4819500ca08ec00a822d228900560de866511720fcc1b58193020e118405f82dd006a58349ba953f17320e8c18282fd07020c44080883902e600549894039832a00fc0de8193031208ec216803908c200d465a960d26ea092c250814125d613620a0c30b05ca401c80090031d26401429d846f095100e60ca8141007102267e9846d1fb500e60de81890346054c03283a3039a0c2c1b6825d030a022435485e10e321da401c4185837a064c0ca81890476068c0e6830b0496054c25092eb030907360d18195037a062411d84892cfa508c1ab82e503c9054e0de830d02a5068e0de819300c258340d181cd061a1eb416f41cdabae4dd20d1c1bd26ea00240224195837a02420c4c193032206220c9c2170121064620c8090831306240c3819104960654304836d094506460838cb508c2117c2a4841f04221b5431e4189820e176466b8461196a5834030824b03124a3c10841898c5e03d20c3c5c101e9050604b90d4811b085c6bd403f828200fc046840b047645bc9ac4127820e049a0a0c4090119049e09385950cda18e2064c1932e52285c0e08d00807f06f401f808d034603240a040ff8f120eba064c1bd26a617acadf403f837a02340d18141031206f42d383cb079e00fca8b826708524e1c30a860d042e041c20580c909f6441a064c1bd2a2e099c214854d042e0324186830b030e36cc15c930f004503262bb80c91c7d00fe9c3821704fe5c24629803f085206440c7802304f627e407f818b857204aa0c4c1bd011a085c0c581a30282009409385e504fe087c11d92df031245bc0e6821b173226aa0e6c5e504fe) (q (ReplayFast.packedGroup 6 0x182430186070c0a006c6f28e3908d2387c1f3846d236213e41538065037a014200ac0031c620054715826f004e387c14d80031c6209bc01486c91c7238ac0598d8e8053000c71880151c5609bc0138e1f00524ec460f4029800638c4371826e804f0ef40228469028e46c200ac0031c6209bc7158083004e11a470f8015008a141c13184591cad009e08380b6803738ac2d986090c06181c302800d1bca38e470f83e7054e11b427c80508007020c78f8027215a000c9498ef912b205a406a9099005242e400a85b30c12006c43e8ff8802b035442a804504c6051c21880150a3500a6041816901aa42642ee931b0c0a14bc0228263028e10c428384592e264e4485880c31cc212447d8820d0fea29c45358701216d000e78f819b0c0e43a4ba992611ff213d485c82a7005205a4039804700061f52039c1bd001a16ac31d40298336498485c9753028e43a47fc9191210200a478f80810276256402384e313d61f4c9c4826b0f8e25247d84027804e01cc099819a80e701cc05ec113077102de0b28210816711c402140739e3e4a4c43682b4804f0fb41db802702d24e34039402787da0edc18b8f1f004e44041398ffd00e6263ca0092f51d7242fc2588471046623ac2568710804f0c5c0418263028e14442828459272242fc1578e631f9643a40bc8ffd0ba20834013405d80ba0f5a058c09109be0a541c7409788a60a7c1468351078e13ba046c08d0a52020c04484eb09ba039404b809904a60c5c23280b1077e01ac52540b1a1323bcc7998131077102669648459052d025e04680830a52022427584dd041600ec04580110762094c25b408d8a52020c044824109d613745e48296811302240ff80e8811305d40ef80b080d7057459c4067827205ba02cc0e503b2029a028d295250a0f22027c0592529011602183bf017d01061de801d08361b3c021832907be1b7201fc72b0d1e0e6409a93d68073160c0214031804a4d640de800d047645bc17480e1061a0c2c15f84c1057a1d6408380310e2a094c01c82af01a20e1201cc2610eb2150c37086f525020a1c339403185d20c3418582bf057a09843ac845b0dc24a041a88672804b06f40068051006200e401f886926a639b4012800d069e1d642d981bd0082047c121806704e101064b2830a807f10cc1744039806206f4006805101c20c3418582bf007200fc07881ad09821d642dc85b30e1a1cd43af848506a659248b781710736008a01fc039037a003402880e10eb216e42d981b7002203c410383530ca500e60de800d00a203c4386911a806306f400680510b6616ac7eb830d047603fc386911b00620ba41ed8007031e4d62018c1bd0235009606580b71c7d0056b8f8542801b005401f800d0132009410b82ce804b00540068025003608ec01883f3075a06f403280390082013c080806b017e0a6434a90c308b601149a982dd01c205cc0da834b061209f41b5895503621a32035c369219a041c460834b053203e41c3844b04a6154a027c2fd006101060de812b00d603ec15e924101c24d4c736838b0692574a01cc015001a006c1d681bd26b23f5c9a993872b7d00c601c801b006206f41bd804e807306f400d8031009e0c2c186825d002a003401283ad25664e1c14293590ca60af497282b7235205f400a800d004a234438a86470f1100c600d83ad047600340de8065002a00fc02180310072168c0648341122a0c34081835108de1c6429288210212032c26585c10dca030437040398062006c11d800d037a019400a8039004a1b9437080e104a60c2c15e8121055e132c07c80d88073006c1d6823b001a06f403285c1127a067c89284110026132c373825308b100c600d83ad037a4d4c0188039016e067a01cc681001a1b82018c681001a1b8416a823b01ca00340de8065002a1704065952b03521aba012c02501dd006e00681bd00ca00549c8801b006212342528b648063073c7d8401b837a003402080652722005408380e101de006c9ac860f04421b9c118830b061a4b9415b82b121860e141a88159256219cc99f401b83aa1b8418695d728a500360de800d011a00c495086090086007400d8015091a22fa018c1bd001a023400e8015007e04f2006c1bd0c7a085c4738031009e0c2c00d8015012e4cec01c80bd001a0afc3fb93331309003610b8015007e10b445f800d0ca20222006c00d08fa1af40734097837a18f411d8031135d00e60de933b0c7a08ec01880e5009e0c34135821711ce006c00a803f085a025c3569509117e00e40068df31bd637a4059846d023a0cf434e80b3009e0b4c24583fa812f1e246fc4031837a18f411d821711ce006c0328015007e10b41f980310ff21cfc99d80970fee06cc8d591a70a1626ec1fb80bf038e04040b9807b1b45025e45f809700f637da04bc9a900f637cc35e8088806306f4032843b03b2430cb1c88e703b206f40328015020e0bf4015c9eb080a066200dc02b093600c400d402b806206f400a8107003a023401582090daa0f12018c6510bbe06f404b863d0c7247840188217047618140798982812f019400e808d272211849b082192ae5023600e8415024d00c62ef8015037a239c31e863909364784529827f042e08ec30280972b9e4d843fc85771352032c05e83891b19006e01880bd0062005401f81bd0d72006c06f808d2042) (ReplayFast.packedGroup 6 0x1c0008169001e1eb40c684ab0dc61b9c02c9243047e2604039812f02a2224a039c41503e501a600e86652e5a38fa02cc1db009e16940949241058a0e8cb28405785921ffa023c1292482594200ac0e5000205a4021801d06160b94095873f02a60054ac580590e562b4c2439066802b0614221846f1e41004e027836d0059004600081690086007402b80eb00f6011c2438e2a800f013c11d802d035a000400a800d003a2f6c0ed8065000e1ffc1fa830d10d60d44477400780020034003805d009e08ec01681ad0026004400e85a5117212841d1862f0af2161a02ec01d077500b6072830b05ca058a00ac04f001a00745ed8007000254fc016830b05ca56e400a83ab03fa48c2016c1db035a21ac124400d801a08d411d800103b6013c00e8065005a01a402e8799249e01cc007853080e7076c4358351070a1c5c68292412e8213c446484a080d3000402781db10d6010c00e830d038a0d441c2810f021226ac0ac870919ca339c918846f194d01760278065005a0db400081db10d601743d6835126c658548fa8d0480bb0194072800102d2224c08081411b7601ec23c402d81ca00040b4830b05ca04ac39f805902d605ec06e8f02801b08d411d80e5000205a40ed804f0cca22e4032886b0806002c0fb812f0202054401a8709107608940b989ab1e0500060008189000208ec027800104c6076c00e8083001a0174001814f0a12066c15792a10d561b8a006c04f001a020c0bd800104c6076c00e8245041600b4282845902b101760068001009e00743678143006205ec0294031819e0e52006c001009e256c081801d001a16ac2d98069006208ec31d80e106160c3439b89770982504c1c2403183120006027810301ca017402b800d0b66000403986cf02ae498c02b8043003a057c0c3807b0739000600e804f12b6039402b800d0b5601a40008031041101a688395d7031d0006072800100af28ec0bd80568003013c4ad800d0b564c0cac58043003a0194034800b26ea000202ec043003a024c02e958b00d2199a000c001090214cc2378fd30386407a02ec38d003a395c60f80ad095e01740634093803a076c1048211082a1024021801d19ae4ce4818904508da4092046c04f05a6490c1724015803a0c2c1728014810f013c169947505c901a62058090809f013c118809300ca007403482fd07e60f541a580bf02020e1c1b4818b02e63c7a034c04f0462024c393888a809f01940218069009e08d40818fc9193e0714b65404f80ca048c0278085010e057451f40878b061a9c9fd8177116e0c4c134408595fa1e8ca158b3721862b9a034c08500ca032c021801d00d239bc7b186cf0d5e3d640278625035208ec0724085846a3d8a03cc665117101a67ab8e6f08e23d7202cc30b05ca1cfc03d816a80af55145674051838a014a027c19715be2b3c0bd835f2b61011e2128b36806b0714007402f927e022a016d0e906460c9c06283a28047021c0428022804b085c012402985f20de4403880510461f043d0807d094a187c0a680af0ea9009e1b683db22e61a8c19889b8803729ac53183e914e10056021801520aa113c831401586e211d482c40038052009c00d801d002a000c5298169020e03a4203930506ee141404f4029804e006c00a80031e3e00a47b181311dc900a601b85f30111009e001802702d2006c00e80b0804f000c04881e91e3e403c09c8f62803700540018393003605a4083845f078a00d4489976d0cce292a00dc0030122005478f8027026204e401481e90112018c968801a80533ba4829906925a20f7c031813e804f0bd416d806324ca4b447b681351da5006e7778ef907d63bf200ac01500061004048801b03d2409481c83e52061006e001803b01160184048801b004e051c3b681ec804f009c001803b01160184bb68401003600540ca8f1f262649ec2948059099a00a42bd8119005e3bcc1f2802c805f04d482e906d009e3f9a014c0bd1df200bc85b4027a71a005408383c504e5006e0019391004e13ac00d402783c6024200dc0152722051c001840100360114021848d2131006e001809103ce100400a927b00365a9c834401b9e3e0ee443183e51de604d482e40158006104c00e803b24f61004136841d059e0e9c0b4931f232e0ed404681610372084a001c00303d600542d3801b04da21bc0aa401b8006006c0f58241010600a4111802700d2484ca1c8797022243da014c0030036007452982a309be242c02b401b802a169c2d98003003a3c7c4b6801b00520a8c29784df0c7a18241ec83e300ae06f409b8e15033a387c6f29507256613e40b382a7008e375c03c80510fa6175c37486a08037000c4b680150b4e16cc78f8619012e088c0ce86112566006c71e4015800607ac00e808304de005411184b507a6461c0a382f10026001c22390f6812f0fbc09b831e805314647184027803a294c30f8e311f2e035c75c401580060904041826d12da025c0b440038006186418b8015005238ac1f58e150c320c5c01385290a2238f48c3928d003500a61f783f12102498485c87472a3642da013c14707a500560018619062e020c308802707de0fc484090b9002a16ea013c619062e18440418e2b1c7a0fac70a801500371d1c71d40158b4e16cc27494d10e3214a41d981a5084211249c740039e3e000c7158e31002a)))) (q (q (ReplayFast.packedGroup 6 0x7d446740258d660d84012402d802e290c003801d03b6084400b801102ba0be401a8c3906c200e411d807d0ad630141c2810113a20cf45e690c30fd201240168c3080731cfc239403585f20574008833f09a2057400b823b00fa0d8419f82f906de44544e88101070a0c1c0e98c00804f001c01340318462012a017c10509ca136c1f58435042a3bda00bc007002e009e118801d0095006e105803100a5005e14e8011002e006c0ae8027194a029a013c01700360574170835d053a0044000801d028e08ec3968f610a2218fcb1880270c3218ac01882390e7a014c19c833f06761bcc0f3926505262c82016c001003a12642ea8dc11ece5b7401781e900c60b62013c20b23ce0b6200dc01705c20d743968025028e0a740b482e106ba0044861801b067a00e41ad4025802205a409080a70a52160443c921f21864fb4538870314c1006608083390301005e52282e7002200040de86b90e5a005c00c8025014e0464013815f189627249f083650b0213fc45888b3243e302415580b5187e0ab43e0884b0dfe0d441c2831d04b614f42fb8501053e04041ee805b0146052443a80d700ee02543ca40278022009405381190e5a01143e18500804b1cb400b809c80330a7400b8f61013a1cfa00bc4cd05ce0a74008801d2c4e039400b8f612c6200643808f6b1f1a08eca94807d1f02371c1f292651f2900660088b42802f00441548b428023001c00e81a5046a0842004c69b093e1964a3d830f0ee1001e00482630022001c1b480090696094c1c340118e560042009c0f3000d004613180be801b4d8ca6087ac8013098c0728009001a237c0b4810304c60394006839d141e0fe2006ca450012010c00e826301ca00342468487166e24a40818ae716860d1401f8010801b098c072801d0e56003400b873f002600640658c5503f23aca00cc00104c653144da85a50479004e395801d002e1a5c3a08012802f094c85c40138086000439582630e7e4bac20692810de6068416381170fc20954008c15f01d5002613180e50e56002459c8b4108f61a6c1298241217249e485a400984c60394a3988b7101600245018a4a80130024008826301ca51cc45b880b02fe54ec2df970e802300241b0826301ca49140ae8739073a057c30f400986c2003413180e50a820044922815d229e124c15d947d0e7205a40048a3b141e194430c861f042e02b45208cd72e76232c20b81f08023098c0729473116e202ca9d816914a6430c504400d84c6004c2948253001a00740098011000218d400c801d002e3d8a00cc5410f2e50e487b8fe52ce9005e81880db1d450036008801704a6090400c886704c6267439d918501ca320c009826301ca0e74012800d21690096922869b00d5006613180e521860f0c9e28c790e76258a00bc24104a6004400982632b564f2c7e48307061a272cb6394d113d61e5c8c2929707b65a04004826301ca005c245800d2055004600c826302560af4009802504a6004417f8385051201e4a4d84788023004c00c854104c61e64927812b057a15241869215178a004410b845d2cae105420b81ee804b563c4e5401984a6006410b85410a921174a0c84150dce15042a4821708ba105c20a801304c603940128f1f004e25b4080941308f205cc17f82c31c7604dc7ce4027916a294a00cc2410032000418683c3038a563c3c48f908033004c00c82ff04a60c84a0c83c30e3a0b0c85b401982d2004c13180e5060e0e14ac7810102e6094c78f40138026098c129815f08ca000a009c01304a6057c00140158c6a0002009c26302560ae415982c100260054072815f04a6090439583e6802b098c303840e8027094c120815f2f4a0c5a008c2630a6100360ae847a8013294c06580cd11ba1abc74e40078e7e001c7b083f3026202fc08c80f702e62ccc9f68071161d001e39f812b1e3900060278305009e00740ed8001000e0244008800d03fa003c61789e30412004c1b1851300120cac197808707a226ac31d84f28027013c00080070122004400681fd13c600d400e80528013098c1b1850511d20cbc004401186a20d640218001000e12340488169003a019418687ad0e3a37fc832808106e5003600081db2e7a001c0488001009e00740328209172a0a7c909800d21d24a9c8c892610a2623fc894808d061613ca006c007000201945ca8043091a02440b4801d00a2023a004d18b0aa5001e003823b0059001e0278007001a002411d916f22e64cac3fe400d8012001c027806d079e01bc1e68157005a0db41fa87fe8013001c00081db009e0c2c1b6800900de0f34435820e80130c2c1868351009e001c000823b06da006401340078002013c11d800d0026001c00a8011061a0d44b08805706a200745ed81db09f655fc004817100ba011c24e405780220c341a8800d009e08ec009801503b6001cb089213119600745ed94df02e212741c880478c5e0ba200cc1db0b4a1e640949241057a091c00c815b03fa02e2008c04f001a00745ed823b002a004c003800100b2015c039800f00220c942d28069025100460278013002a015c039800f01ca00040ed9611008e0b2c0328265086e0042039c3510f764904171829127410166027800d003a2f6c11d801512d24a5c07e849d00b20d4412195c480b30034027823b003a2f6c94b93cb01fa1cec4b480150026) (ReplayFast.packedGroup 6 0x26c00695b3028e1134225871d0055003600281470019003e11d8004801b00041a4800b01a6000c38e82c300ae003cb5a8476800b002c00080d30006001438e82c300fe37d2002c001000a0192005c0030002076c03f82290045000e001823b00160014000400b8006057c00082fd0002000c4c685c7006e4dd4432823b00250026252848d0015000e0008003028e004c001814708ca0244000830106ce4aec048806103c2022c01d8088800b27a400940038122000407b829903ba017c86788d30606000c19580a1000a106c0ff80670295001602280432e65000600080050062057c0a3861f094a03943959137167100160028009001900160ae8001000a00bc19d868301d900260af8000800b4fb4000c00101d60014004815d002200b401c401185f205741bc880321ae54c40ae8b5d093e013a004c001001200160008011058610b40758019002a001401c8baf005d001617c8379109a003440188050fbe1fbc41f90d70f821e84a988755125a2c8430d861d020a00840fd833b04f2053412b8259270600cc03a880f102a00143c9879d23b219540524015800200440758b43162200c42af8d2d05e6005429a4019802203ac000815d00822d0c8618b1115ce34b432d82f3002a04b2008d0c3000200640084015803a187a008c3512bae015410b81ff0a52000c14f91bb00210036252807d02ba0be4028805326323d42000c01b06a600043ab81a501d6003400f8afd002a0394b1388db16450056006803100022cdc075855d002a2b9c02680a916720e7c4129578802b08ec00680010036007c57e801506a60124b9d9554803f235459b400d8002003400f8025006a1e8c005401f81d605740149545003b08ec05f400d8002006c1a98757034a236c0758001003a007c0ae800c803f057400f86b516a5007e1b0849f0aba0be40ae8379100a1e8440188291002434c39690ef0eee14e43a79495087d00761b082f902ba00fc1bc880121a6218200ac0eb00360004a0c93cb0ca21bdc00f8015003a012c593803f093e51f4594404b85f205749e586f70e5a23ca00ecb370062157424f8b2305ce1cb41b280bb141a487c080888f0a720a8200ad3cb0e1a50642f083530eae341400e80150669007e00088e102ba3d8a00dc0010eae06948a78fc92d8e5b2cb9680f9171e10ac003400186b200040ae82f906f220143e09545017e060411d810106e9003635a800a800303ac59c8583003e02fc02586f7000227ec5914001801a00c459c869b0002006c362400d80961bdc0188b390d36160c43f888321a61e843ba94590e4a2bf411d94e30d2a187c5c9875505a60032025c03116721a6c5f0911b0ca22b9caba947b11020c64187858a803f00c459c869b2c4e213c42b8b231166221400f86f717c21944aba401f80622ce434d885711621e8408b80010e56012c41a8751162204e422a801e80a7014c6e44055820e008a029c1ff1b81014630f8f9703fe187c2528f86809f3d5c0ff8f628003000423d401580020052026c0010741012e00088cc808f0004529404580021ada021c001099d01060009244807f0004598403980022dea01ac001161500c60008b40805f000458f4007800e154a013c001019900960008b5a8047001c108400980022ce45a18b4100122cda00fc0010196033462a8e7a803b090c007401b8476187a00cc0010f11005e1b2835a802b06941bf401180aa0ff2005c04316c9000600080150016057c01a400b803e009c00b8b23003e009c0088b43002a004400580a701d600fc00c83988017001c00e81db0476084400080eb0e02012c021801b091a002c7bd8f8d21e628ac0204015804e007c5224001800e0074018802f02d2004400f8b4303b6008c053801700022c8c038802516222f1410093ed05fe042400a8528805f007c5228011003e008c05390c3168601c4012cae716220d149f6803f01d5008e0a3801f000208ec011802506aa291400e801f00222d2c5a1871d16762c442af802e8047008c012c01d003e005c1ea8b22804708ec0418147003e00041aa82ff04ba060c1a8838500460214021401f80220004012803902ba05a41b0801f028e051452a855f2a621c0444e88a3133222ec869884105a629041c2868d020204940d384d7059a14dc868401f807205740908011014e011429493ed28e622bc45890d7109629044ae801e8073011c0af804f006b01f400e815f028e00440538083046e014401c8053006a263c026801d1f4d014e00e8bc5051a59a4b6e805311420912028c00709ba13ac04c404f808e051c00880a702d2013c861925d02fd013e9f68047800e0094000801d009e05a40908107042214a40258043091a3dec02382ff04ba14a400e8351070a006c4d389930081011e027812100861234008801d008d013e027801100a21c74161801d0476044c7c6405783020a7c01e811480a30074012800105fe0be47b3804f0476044a011c25d00020bfc0d085591726490a00ac01500460002027c20305f20044053802500020d8463f8d2710f21a2c37b8b2115ee0bfcaaf404b828e1444289801d0022000402190e9091a0b3417f80478e3a0b0c7c640398022029c29480391226097a01cc01d006b06ec021402d85f2251a011c0ab0046115c000402586de00b40af814727da01144a58307004a057403e8f651b76)) (q (ReplayFast.packedGroup 2 0x2e005800106c258ac0b490c31479000e065800280170d84afd880080130004023861f094a001e0028001008e29140eb8a4a800b00041f940038002292c0238027247628fa000c00105fa0014000800b219a004c11d8009000607fc2c840058002002c0698003000a076c1a58299007a12fc0078083000e) (q (ReplayFast.packedGroup 1 0x291469387db147a16045208117067a21e400b82f7148605ec22a8002800f00040b4847f042e0004023861f000d002e0008005148a0004005890b008d) (ReplayFast.packedGroup 0 0x40028009047626ba000c001000a002c00380090476057c07280eb0b7e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33888 : (runProg 6 (evenMask 217) (s33888,get4 s33888 0) p33888).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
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
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 58] [12] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h8 h15 h24 h60 h63 h64 h76 h78 h79 h80 h88 h103 h108 h124 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s33888 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3614,(R (R Z7633 u24 24) u88 88),(R u1 Z3 1)⟩,⟨(R u93 Z1077 93),Z4615,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1848,Z5591,Z1848,Z1848⟩,⟨(R u49 Z2591 49),Z6833,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z161,Z3827,(R Z7747 u64 64),Z161⟩,⟨Z1343,(R Z4975 u76 76),Z1343,Z1343⟩,⟨Z2031,(R (R Z5984 u24 24) u88 88),Z2031,Z2031⟩,⟨Z2776,(R (R Z7083 u24 24) u88 88),Z2776,Z2776⟩⟩,⟨⟨Z459,(R (R Z4207 u15 15) u79 79),Z459,Z459⟩,⟨Z1444,(R (R Z5226 u15 15) u79 79),Z1444,Z1444⟩,⟨(R Z2213 u44 44),Z6428,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R u60 Z2958 60),(R (R (R Z7295 u24 24) u80 80) u88 88),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z922,Z4427,Z922,Z922⟩,⟨(R (R Z1653 u80 80) u88 88),Z5340,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z6734,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3305,(R Z7458 u80 80),Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3654,(R (R Z7655 u24 24) u88 88),(R u65 Z32 65)⟩,⟨Z1139,Z4667,Z1139,Z1139⟩,⟨Z1867,Z5653,Z1867,Z1867⟩,⟨(R u60 Z2646 60),Z6857,(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨(R Z244 u77 77),Z3875,(R Z7793 u64 64),(R Z244 u77 77)⟩,⟨Z1369,(R Z5002 u76 76),Z1369,Z1369⟩,⟨Z2047,Z6092,Z2047,Z2047⟩,⟨(R u63 Z2801 63),(R (R Z7116 u24 24) u88 88),(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨(R Z538 u15 15),(R (R Z4234 u15 15) u79 79),(R Z538 u15 15),(R Z538 u15 15)⟩,⟨(R (R u29 Z1483 29) u61 61),(R (R Z5245 u15 15) u79 79),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u108 Z2273 108),(R (R (R Z6492 u24 24) u64 64) u88 88),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z2997,Z7345,Z2997,Z2997⟩⟩,⟨⟨Z967,Z4450,Z967,Z967⟩,⟨Z1733,Z5377,Z1733,Z1733⟩,⟨(R Z2485 u80 80),Z6766,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3333,(R (R Z7489 u24 24) u88 88),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3710,(R (R (R Z7681 u24 24) u64 64) u88 88),(R u65 Z68 65)⟩,⟨Z1191,(R (R (R Z4924 u15 15) u76 76) u79 79),Z1191,Z1191⟩,⟨Z1950,Z5719,Z1950,Z1950⟩,⟨(R u49 Z2682 49),Z6896,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u8 Z307 8),(R Z4064 u76 76),(R Z7851 u64 64),(R u8 Z307 8)⟩,⟨Z1396,(R Z5037 u76 76),Z1396,Z1396⟩,⟨(R u109 Z2115 109),Z6228,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2852,(R (R Z7176 u24 24) u88 88),Z2852,Z2852⟩⟩,⟨⟨Z579,Z4273,Z579,Z579⟩,⟨(R u29 Z1505 29),(R (R Z5264 u15 15) u79 79),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2313 109),Z6556,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3049 u124 124),(R Z7391 u64 64),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z992,Z4516,Z992,Z992⟩,⟨Z1786,Z5433,Z1786,Z1786⟩,⟨(R u113 Z2519 113),(R Z6785 u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3434,(R Z7530 u64 64),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3760,Z7707,(R u65 Z117 65)⟩,⟨(R u93 Z1287 93),(R Z4953 u76 76),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1973,Z5802,Z1973,Z1973⟩,⟨Z2754,(R Z7015 u64 64),Z2754,Z2754⟩⟩,⟨⟨(R u8 Z368 8),(R Z4107 u76 76),(R u8 Z368 8),(R u8 Z368 8)⟩,⟨(R u60 Z1420 60),(R (R Z5208 u15 15) u79 79),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u108 Z2166 108),(R Z6312 u80 80),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R Z2889 u88 88),(R (R Z7235 u24 24) u88 88),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨Z796,Z4332,Z796,Z796⟩,⟨(R u63 (R u29 Z1557 29) 63),(R (R (R Z5286 u15 15) u79 79) u103 103),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u45 Z2337 45),Z6660,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R (R Z3180 u61 61) u64 64),(R (R (R Z7432 u24 24) u80 80) u88 88),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨Z1025,Z4563,Z1025,Z1025⟩,⟨Z1821,Z5526,Z1821,Z1821⟩,⟨(R u113 Z2553 113),Z6812,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3530,(R (R (R Z7577 u24 24) u64 64) u88 88),Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3618,(R (R Z7638 u24 24) u88 88),(R u65 Z20 65)⟩,⟨Z1095,(R Z4631 u103 103),Z1095,Z1095⟩,⟨(R u108 Z1852 108),Z5601,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u113 Z2605 113),(R Z6838 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R (R Z188 u72 72) u76 76),Z3831,(R Z7762 u64 64),(R (R Z188 u72 72) u76 76)⟩,⟨Z1347,(R Z4981 u76 76),Z1347,Z1347⟩,⟨Z2035,Z5993,Z2035,Z2035⟩,⟨Z2780,(R (R Z7095 u24 24) u88 88),Z2780,Z2780⟩⟩,⟨⟨(R u78 Z491 78),(R (R Z4212 u15 15) u79 79),(R u78 Z491 78),(R u78 Z491 78)⟩,⟨(R (R Z1463 u76 76) u124 124),(R (R Z5230 u15 15) u79 79),(R (R Z1463 u76 76) u124 124),(R (R Z1463 u76 76) u124 124)⟩,⟨(R u108 Z2219 108),Z6444,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z2965,(R Z7304 u80 80),Z2965,Z2965⟩⟩,⟨⟨Z927,Z4432,Z927,Z927⟩,⟨(R (R Z1657 u80 80) u88 88),Z5347,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨Z2435,Z6742,Z2435,Z2435⟩,⟨(R (R Z3312 u124 124) u127 127),(R Z7463 u80 80),(R (R Z3312 u124 124) u127 127),(R (R Z3312 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3672,(R (R Z7662 u24 24) u88 88),(R u1 Z39 1)⟩,⟨(R Z1144 u88 88),Z4687,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u109 Z1906 109),Z5668,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2660,Z6861,Z2660,Z2660⟩⟩,⟨⟨(R u8 Z263 8),Z3879,Z7804,(R u8 Z263 8)⟩,⟨Z1382,(R Z5010 u76 76),Z1382,Z1382⟩,⟨Z2051,(R (R Z6124 u24 24) u88 88),Z2051,Z2051⟩,⟨Z2817,Z7124,Z2817,Z2817⟩⟩,⟨⟨(R (R Z560 u76 76) u79 79),(R (R Z4239 u15 15) u79 79),(R (R Z560 u76 76) u79 79),(R (R Z560 u76 76) u79 79)⟩,⟨(R u93 Z1488 93),(R (R (R Z5250 u15 15) u79 79) u103 103),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R (R u108 (R Z2292 u76 76) 108) u124 124),Z6512,(R (R u108 (R Z2292 u76 76) 108) u124 124),(R (R u108 (R Z2292 u76 76) 108) u124 124)⟩,⟨(R u63 (R u60 Z3004 60) 63),Z7356,(R u63 (R u60 Z3004 60) 63),(R u63 (R u60 Z3004 60) 63)⟩⟩,⟨⟨Z971,Z4463,Z971,Z971⟩,⟨Z1737,Z5384,Z1737,Z1737⟩,⟨(R u113 Z2507 113),Z6770,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3351,Z7496,Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z88,Z3718,(R (R (R Z7687 u24 24) u64 64) u88 88),Z88⟩,⟨(R Z1196 u88 88),(R (R (R Z4928 u15 15) u76 76) u79 79),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1956,(R Z5728 u103 103),Z1956,Z1956⟩,⟨(R u113 Z2719 113),(R Z6941 u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z4076 u76 76),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1408,(R (R Z5194 u15 15) u79 79),Z1408,Z1408⟩,⟨(R u109 Z2128 109),Z6252,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2867,(R (R (R Z7190 u24 24) u80 80) u88 88),Z2867,Z2867⟩⟩,⟨⟨(R Z589 u44 44),Z4286,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u93 Z1528 93),(R (R Z5270 u15 15) u79 79),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2319 109),(R Z6568 u64 64),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u60 Z3056 60),(R (R (R Z7411 u24 24) u80 80) u88 88),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z999,Z4525,Z999,Z999⟩,⟨Z1791,Z5441,Z1791,Z1791⟩,⟨(R u49 Z2524 49),(R (R Z6792 u64 64) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3491,Z7552,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3764,(R Z7711 u64 64),(R u65 Z127 65)⟩,⟨Z1304,(R Z4957 u76 76),Z1304,Z1304⟩,⟨Z1978,Z5809,Z1978,Z1978⟩,⟨Z2760,Z7057,Z2760,Z2760⟩⟩,⟨⟨(R (R u8 Z376 8) u24 24),(R (R Z4190 u15 15) u79 79),(R (R u8 Z376 8) u24 24),(R (R u8 Z376 8) u24 24)⟩,⟨Z1424,(R (R Z5212 u15 15) u79 79),Z1424,Z1424⟩,⟨(R u108 Z2176 108),(R Z6328 u80 80),(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u49 Z2895 49),(R Z7247 u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4344,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1580 93),(R (R Z5292 u15 15) u79 79),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 (R u78 Z2359 78) 109),Z6676,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3195,(R Z7439 u80 80),Z3195,Z3195⟩⟩,⟨⟨Z1035,Z4576,Z1035,Z1035⟩,⟨Z1828,Z5537,Z1828,Z1828⟩,⟨(R u113 Z2557 113),(R (R Z6819 u24 24) u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3540,Z7589,Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3633,(R (R Z7643 u24 24) u88 88),(R u65 Z24 65)⟩,⟨(R Z1117 u24 24),(R Z4643 u103 103),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1856,Z5610,Z1856,Z1856⟩,⟨(R u113 Z2615 113),Z6843,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R (R Z192 u72 72) u76 76),Z3860,Z7770,(R (R Z192 u72 72) u76 76)⟩,⟨Z1354,(R Z4986 u76 76),Z1354,Z1354⟩,⟨(R u8 Z2039 8),Z6012,(R u8 Z2039 8),(R u8 Z2039 8)⟩,⟨Z2784,(R Z7106 u64 64),Z2784,Z2784⟩⟩,⟨⟨(R u78 Z503 78),(R (R Z4220 u15 15) u79 79),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u29 Z1469 29),(R (R Z5236 u15 15) u79 79),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u108 Z2223 108),(R (R Z6460 u24 24) u88 88),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z2989,Z7323,Z2989,Z2989⟩⟩,⟨⟨Z933,(R Z4438 u103 103),Z933,Z933⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5354,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2459 u64 64),Z6748,(R Z2459 u64 64),(R Z2459 u64 64)⟩,⟨Z3317,(R (R Z7467 u64 64) u80 80),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3679,(R (R (R Z7666 u24 24) u64 64) u88 88),(R u1 Z44 1)⟩,⟨Z1161,Z4703,Z1161,Z1161⟩,⟨Z1936,Z5678,Z1936,Z1936⟩,⟨Z2667,(R Z6873 u64 64),Z2667,Z2667⟩⟩,⟨⟨(R u78 Z290 78),Z3883,(R Z7811 u64 64),(R u78 Z290 78)⟩,⟨Z1388,(R Z5024 u76 76),Z1388,Z1388⟩,⟨Z2073,Z6184,Z2073,Z2073⟩,⟨(R Z2836 u103 103),Z7147,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z566,(R (R Z4247 u15 15) u79 79),Z566,Z566⟩,⟨(R u93 Z1493 93),(R (R Z5254 u15 15) u79 79),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2298 45),Z6528,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u63 Z3011 63),Z7365,(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩,⟨⟨Z981,(R Z4482 u103 103),Z981,Z981⟩,⟨Z1756,(R Z5391 u103 103),Z1756,Z1756⟩,⟨(R u113 Z2511 113),Z6776,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3366,(R (R Z7504 u24 24) u88 88),Z3366,Z3366⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3733,Z7692,(R u1 Z99 1)⟩,⟨Z1200,(R (R (R Z4932 u15 15) u76 76) u79 79),Z1200,Z1200⟩,⟨Z1962,(R Z5753 u103 103),Z1962,Z1962⟩,⟨Z2734,(R (R Z6976 u24 24) u88 88),Z2734,Z2734⟩⟩,⟨⟨(R u8 Z354 8),(R Z4083 u76 76),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1412,(R (R Z5198 u15 15) u79 79),Z1412,Z1412⟩,⟨Z2156,Z6272,Z2156,Z2156⟩,⟨Z2872,(R Z7199 u80 80),Z2872,Z2872⟩⟩,⟨⟨(R u78 Z714 78),Z4306,(R u78 Z714 78),(R u78 Z714 78)⟩,⟨(R u93 (R u78 Z1532 78) 93),(R (R Z5275 u15 15) u79 79),(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R u109 Z2325 109),Z6596,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R (R Z7423 u24 24) u80 80) u88 88),(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩⟩,⟨⟨Z1009,Z4536,Z1009,Z1009⟩,⟨Z1811,Z5460,Z1811,Z1811⟩,⟨(R u49 Z2529 49),Z6797,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3498,(R (R Z7568 u24 24) u88 88),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z139,Z3774,Z7735,Z139⟩,⟨Z1323,(R Z4964 u76 76),Z1323,Z1323⟩,⟨Z1987,(R Z5833 u103 103),Z1987,Z1987⟩,⟨Z2768,(R Z7072 u80 80),Z2768,Z2768⟩⟩,⟨⟨Z406,(R (R Z4196 u15 15) u79 79),Z406,Z406⟩,⟨(R u60 Z1428 60),(R (R Z5216 u15 15) u79 79),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨Z2182,Z6360,Z2182,Z2182⟩,⟨(R u113 Z2933 113),Z7260,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z883,Z4363,Z883,Z883⟩,⟨(R Z1627 u24 24),(R (R Z5298 u15 15) u79 79),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u109 Z2363 109),Z6696,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3208,(R Z7445 u80 80),Z3208,Z3208⟩⟩,⟨⟨Z1039,(R Z4592 u103 103),Z1039,Z1039⟩,⟨Z1837,Z5554,Z1837,Z1837⟩,⟨(R u49 Z2576 49),(R (R Z6824 u24 24) u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3566,Z7607,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3644,(R (R Z7649 u24 24) u88 88),(R u65 Z28 65)⟩,⟨Z1127,Z4655,Z1127,Z1127⟩,⟨Z1860,Z5620,Z1860,Z1860⟩,⟨Z2628,Z6850,Z2628,Z2628⟩⟩,⟨⟨(R u65 Z226 65),Z3866,(R Z7775 u64 64),(R u65 Z226 65)⟩,⟨Z1358,(R (R Z4994 u76 76) u103 103),Z1358,Z1358⟩,⟨(R u8 Z2043 8),(R Z6028 u64 64),(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨(R u63 Z2792 63),(R (R Z7110 u24 24) u88 88),(R u63 Z2792 63),(R u63 Z2792 63)⟩⟩,⟨⟨Z522,(R (R Z4226 u15 15) u79 79),Z522,Z522⟩,⟨(R u29 Z1474 29),(R (R Z5240 u15 15) u79 79),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2235,(R (R Z6480 u24 24) u88 88),Z2235,Z2235⟩,⟨(R Z2993 u124 124),(R (R Z7337 u24 24) u88 88),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z958,Z4444,Z958,Z958⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5373,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u108 Z2467 108),Z6759,(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨Z3325,(R (R Z7482 u64 64) u80 80),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3689,(R (R (R Z7677 u24 24) u64 64) u88 88),(R u65 Z64 65)⟩,⟨(R Z1172 u24 24),Z4716,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1945,Z5691,Z1945,Z1945⟩,⟨(R Z2676 u124 124),(R Z6880 u64 64),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨(R Z296 u72 72),(R (R (R Z4054 u15 15) u76 76) u79 79),(R Z7817 u64 64),(R Z296 u72 72)⟩,⟨Z1392,(R (R Z5030 u76 76) u103 103),Z1392,Z1392⟩,⟨(R (R Z2081 u72 72) u103 103),Z6200,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨Z2840,(R Z7162 u64 64),Z2840,Z2840⟩⟩,⟨⟨Z571,Z4260,Z571,Z571⟩,⟨Z1500,(R (R (R Z5260 u15 15) u79 79) u103 103),Z1500,Z1500⟩,⟨(R u45 Z2303 45),Z6537,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3045,Z7373,Z3045,Z3045⟩⟩,⟨⟨Z986,Z4494,Z986,Z986⟩,⟨Z1762,Z5403,Z1762,Z1762⟩,⟨(R u113 Z2515 113),(R (R (R Z6781 u24 24) u80 80) u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3399,(R (R Z7509 u24 24) u88 88),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3739,Z7701,(R u1 Z103 1)⟩,⟨(R u29 Z1261 29),(R Z4940 u76 76),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z1968,(R Z5791 u103 103),Z1968,Z1968⟩,⟨Z2748,Z6982,Z2748,Z2748⟩⟩,⟨⟨(R u8 Z360 8),(R Z4095 u76 76),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1416,(R (R Z5202 u15 15) u79 79),Z1416,Z1416⟩,⟨(R Z2160 u44 44),(R Z6292 u64 64),(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨Z2880,(R (R Z7228 u24 24) u88 88),Z2880,Z2880⟩⟩,⟨⟨(R (R u78 (R Z721 u77 77) 78) u80 80),Z4320,(R (R u78 (R Z721 u77 77) 78) u80 80),(R (R u78 (R Z721 u77 77) 78) u80 80)⟩,⟨(R u93 (R u78 Z1536 78) 93),(R (R Z5280 u15 15) u79 79),(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,⟨(R u45 Z2331 45),Z6620,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R (R Z7428 u24 24) u80 80) u88 88),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z1018,Z4555,Z1018,Z1018⟩,⟨Z1815,Z5476,Z1815,Z1815⟩,⟨(R u113 Z2549 113),(R (R Z6806 u24 24) u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3506,(R (R Z7573 u24 24) u88 88),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u8 Z154 8),Z3811,Z7742,(R u8 Z154 8)⟩,⟨Z1333,(R (R Z4971 u76 76) u103 103),Z1333,Z1333⟩,⟨Z1999,Z5964,Z1999,Z1999⟩,⟨Z2772,(R Z7077 u80 80),Z2772,Z2772⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4201 u15 15) u79 79),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u60 Z1432 60),(R (R Z5222 u15 15) u79 79),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2209,(R (R Z6404 u24 24) u88 88),Z2209,Z2209⟩,⟨(R u60 Z2947 60),(R Z7271 u64 64),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z907,Z4382,Z907,Z907⟩,⟨(R (R Z1631 u24 24) u64 64),(R (R Z5305 u15 15) u79 79),(R (R Z1631 u24 24) u64 64),(R (R Z1631 u24 24) u64 64)⟩,⟨(R u45 Z2383 45),(R Z6712 u64 64),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R Z7452 u64 64) u80 80),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u29 Z1044 29),Z4606,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1843 u44 44),Z5573,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u49 Z2587 49),(R (R (R Z6828 u24 24) u64 64) u88 88),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3575,(R Z7611 u64 64),Z3575,Z3575⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3615,(R (R Z7634 u24 24) u88 88),(R u1 Z9 1)⟩,⟨(R u93 Z1082 93),Z4616,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u108 Z1849 108),Z5593,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u113 Z2602 113),Z6834,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z165,Z3828,Z7754,Z165⟩,⟨Z1344,(R Z4977 u76 76),Z1344,Z1344⟩,⟨Z2032,Z5988,Z2032,Z2032⟩,⟨Z2777,Z7086,Z2777,Z2777⟩⟩,⟨⟨Z462,(R (R Z4208 u15 15) u79 79),Z462,Z462⟩,⟨Z1450,(R (R (R Z5227 u15 15) u79 79) u103 103),Z1450,Z1450⟩,⟨(R Z2214 u44 44),Z6432,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u60 Z2959 60),(R Z7296 u80 80),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z923,Z4428,Z923,Z923⟩,⟨(R Z1654 u88 88),Z5341,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u63 (R u45 Z2396 45) 63),Z6735,(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,⟨Z3306,(R Z7459 u80 80),Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3656,(R (R Z7657 u24 24) u88 88),(R u65 Z34 65)⟩,⟨Z1140,Z4668,Z1140,Z1140⟩,⟨(R u45 Z1873 45),(R Z5655 u103 103),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2647,Z6858,Z2647,Z2647⟩⟩,⟨⟨Z247,Z3876,(R Z7795 u64 64),Z247⟩,⟨Z1370,(R Z5003 u76 76),Z1370,Z1370⟩,⟨(R u8 Z2048 8),Z6096,(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨Z2803,(R (R (R Z7117 u24 24) u64 64) u88 88),Z2803,Z2803⟩⟩,⟨⟨Z554,(R (R Z4235 u15 15) u79 79),Z554,Z554⟩,⟨(R u93 Z1484 93),(R (R Z5247 u15 15) u79 79),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u108 Z2279 108),Z6496,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨(R Z2998 u124 124),(R Z7352 u64 64),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z968,Z4451,Z968,Z968⟩,⟨Z1734,Z5380,Z1734,Z1734⟩,⟨(R u49 Z2491 49),(R (R Z6767 u24 24) u88 88),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3335,Z7490,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3712,(R (R Z7683 u24 24) u88 88),(R u65 Z69 65)⟩,⟨Z1192,(R (R (R Z4925 u15 15) u76 76) u79 79),Z1192,Z1192⟩,⟨Z1951,Z5720,Z1951,Z1951⟩,⟨(R u113 Z2708 113),(R (R (R Z6934 u24 24) u80 80) u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u8 Z310 8),(R Z4070 u76 76),(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1400,(R Z5047 u76 76),Z1400,Z1400⟩,⟨(R u109 Z2116 109),(R Z6232 u64 64),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R (R Z2864 u24 24) u64 64),Z7177,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨Z582,Z4276,Z582,Z582⟩,⟨(R u29 Z1507 29),(R (R Z5266 u15 15) u79 79),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2314 109),Z6560,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R (R Z3050 u124 124) u127 127),Z7393,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨Z993,Z4519,Z993,Z993⟩,⟨Z1787,Z5434,Z1787,Z1787⟩,⟨(R u113 Z2521 113),(R Z6787 u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3437,Z7533,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3761,Z7708,(R u65 Z118 65)⟩,⟨(R u93 Z1292 93),(R Z4954 u76 76),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1974,Z5803,Z1974,Z1974⟩,⟨Z2756,(R Z7026 u64 64),Z2756,Z2756⟩⟩,⟨⟨(R u8 Z371 8),(R Z4114 u76 76),(R u8 Z371 8),(R u8 Z371 8)⟩,⟨Z1421,(R (R Z5209 u15 15) u79 79),Z1421,Z1421⟩,⟨Z2171,(R Z6313 u80 80),Z2171,Z2171⟩,⟨(R Z2890 u88 88),(R (R Z7236 u24 24) u88 88),(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨(R u8 Z797 8),Z4336,(R u8 Z797 8),(R u8 Z797 8)⟩,⟨(R u29 Z1564 29),(R (R (R Z5287 u15 15) u79 79) u103 103),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2356 109),Z6664,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R (R Z3181 u61 61) u64 64),(R (R (R (R Z7433 u24 24) u64 64) u80 80) u88 88),(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨Z1029,Z4567,Z1029,Z1029⟩,⟨Z1822,Z5527,Z1822,Z1822⟩,⟨(R u113 Z2554 113),Z6813,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3531,Z7580,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3619,(R (R Z7639 u24 24) u88 88),(R u65 Z21 65)⟩,⟨Z1102,(R Z4634 u103 103),Z1102,Z1102⟩,⟨(R u108 Z1853 108),Z5603,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u113 Z2612 113),Z6839,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3854,(R Z7765 u64 64),(R (R Z189 u72 72) u76 76)⟩,⟨Z1348,(R Z4982 u76 76),Z1348,Z1348⟩,⟨Z2036,Z5996,Z2036,Z2036⟩,⟨Z2781,Z7099,Z2781,Z2781⟩⟩,⟨⟨(R u78 Z492 78),(R (R Z4215 u15 15) u79 79),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R (R Z1464 u76 76) u124 124),(R (R Z5231 u15 15) u79 79),(R (R Z1464 u76 76) u124 124),(R (R Z1464 u76 76) u124 124)⟩,⟨(R u108 Z2220 108),(R Z6448 u64 64),(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z2978,(R (R Z7306 u64 64) u80 80),Z2978,Z2978⟩⟩,⟨⟨Z930,Z4434,Z930,Z930⟩,⟨(R (R Z1658 u80 80) u88 88),Z5350,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R (R Z2456 u44 44) u64 64),Z6743,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨(R (R Z3313 u124 124) u127 127),(R Z7464 u80 80),(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3674,(R (R Z7663 u24 24) u88 88),(R u1 Z41 1)⟩,⟨(R Z1145 u88 88),Z4688,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R Z1920 u103 103),(R Z5672 u103 103),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2661,(R Z6862 u64 64),Z2661,Z2661⟩⟩,⟨⟨(R u78 Z281 78),Z3880,Z7806,(R u78 Z281 78)⟩,⟨Z1383,(R (R Z5013 u76 76) u103 103),Z1383,Z1383⟩,⟨Z2067,Z6148,Z2067,Z2067⟩,⟨Z2820,Z7126,Z2820,Z2820⟩⟩,⟨⟨(R (R Z561 u76 76) u79 79),(R (R Z4240 u15 15) u79 79),(R (R Z561 u76 76) u79 79),(R (R Z561 u76 76) u79 79)⟩,⟨(R u93 Z1489 93),(R (R Z5251 u15 15) u79 79),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R (R u108 (R Z2293 u76 76) 108) u124 124),Z6516,(R (R u108 (R Z2293 u76 76) 108) u124 124),(R (R u108 (R Z2293 u76 76) 108) u124 124)⟩,⟨(R u63 (R u60 Z3005 60) 63),Z7357,(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨Z972,Z4464,Z972,Z972⟩,⟨Z1749,Z5385,Z1749,Z1749⟩,⟨(R u113 Z2508 113),Z6771,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3352,(R (R Z7501 u24 24) u88 88),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3719,Z7688,(R u1 Z90 1)⟩,⟨(R Z1197 u88 88),(R (R (R (R Z4929 u15 15) u76 76) u79 79) u103 103),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1957,Z5736,Z1957,Z1957⟩,⟨(R u113 Z2720 113),(R (R Z6947 u24 24) u88 88),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),(R Z4078 u76 76),(R (R (R Z350 u72 72) u79 79) u103 103),(R (R (R Z350 u72 72) u79 79) u103 103)⟩,⟨Z1409,(R (R Z5195 u15 15) u79 79),Z1409,Z1409⟩,⟨Z2133,Z6256,Z2133,Z2133⟩,⟨Z2868,(R Z7191 u80 80),Z2868,Z2868⟩⟩,⟨⟨(R Z590 u44 44),Z4288,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u93 (R u78 Z1529 78) 93),(R (R Z5271 u15 15) u79 79),(R u93 (R u78 Z1529 78) 93),(R u93 (R u78 Z1529 78) 93)⟩,⟨(R u109 Z2320 109),Z6572,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u60 Z3061 60),(R Z7412 u80 80),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z1003,Z4527,Z1003,Z1003⟩,⟨Z1799,Z5445,Z1799,Z1799⟩,⟨(R u49 Z2525 49),Z6793,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3493,(R Z7556 u64 64),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3765,(R Z7722 u64 64),(R u65 Z128 65)⟩,⟨Z1307,(R Z4959 u76 76),Z1307,Z1307⟩,⟨Z1982,(R Z5824 u103 103),Z1982,Z1982⟩,⟨Z2762,Z7060,Z2762,Z2762⟩⟩,⟨⟨(R (R u8 Z377 8) u24 24),(R (R Z4191 u15 15) u79 79),(R (R u8 Z377 8) u24 24),(R (R u8 Z377 8) u24 24)⟩,⟨Z1425,(R (R Z5213 u15 15) u79 79),Z1425,Z1425⟩,⟨(R u108 Z2177 108),(R Z6340 u80 80),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u113 Z2921 113),Z7252,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4355,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1581 93),(R (R Z5293 u15 15) u79 79),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2360 109),Z6680,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3199,(R Z7441 u80 80),Z3199,Z3199⟩⟩,⟨⟨(R Z1036 u88 88),Z4583,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1830,Z5538,Z1830,Z1830⟩,⟨(R u113 Z2558 113),(R (R Z6820 u24 24) u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3543,Z7597,Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3639,(R (R Z7644 u24 24) u88 88),(R u65 Z25 65)⟩,⟨(R Z1118 u24 24),(R Z4644 u103 103),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1857,Z5612,Z1857,Z1857⟩,⟨(R u113 Z2616 113),Z6846,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R (R Z193 u72 72) u76 76),Z3861,Z7771,(R (R Z193 u72 72) u76 76)⟩,⟨Z1355,(R Z4987 u76 76),Z1355,Z1355⟩,⟨(R u8 Z2040 8),Z6016,(R u8 Z2040 8),(R u8 Z2040 8)⟩,⟨Z2785,(R (R Z7107 u24 24) u88 88),Z2785,Z2785⟩⟩,⟨⟨(R u78 Z504 78),(R (R (R Z4222 u15 15) u79 79) u103 103),(R u78 Z504 78),(R u78 Z504 78)⟩,⟨(R u29 Z1470 29),(R (R Z5237 u15 15) u79 79),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u108 Z2224 108),(R (R Z6464 u24 24) u88 88),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z2990,(R (R Z7332 u24 24) u88 88),Z2990,Z2990⟩⟩,⟨⟨Z934,(R Z4440 u103 103),Z934,Z934⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5357,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2460 u44 44) u64 64),(R Z6749 u80 80),(R (R Z2460 u44 44) u64 64),(R (R Z2460 u44 44) u64 64)⟩,⟨Z3318,(R Z7474 u80 80),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3680,(R (R Z7673 u24 24) u88 88),(R u1 Z45 1)⟩,⟨Z1167,Z4704,Z1167,Z1167⟩,⟨Z1937,(R Z5681 u103 103),Z1937,Z1937⟩,⟨Z2670,Z6875,Z2670,Z2670⟩⟩,⟨⟨(R u78 Z291 78),Z3884,Z7813,(R u78 Z291 78)⟩,⟨Z1389,(R Z5025 u76 76),Z1389,Z1389⟩,⟨(R (R Z2078 u72 72) u103 103),(R (R Z6188 u24 24) u88 88),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R (R Z2837 u103 103) u127 127),Z7148,(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨Z567,(R (R Z4248 u15 15) u79 79),Z567,Z567⟩,⟨(R u93 Z1495 93),(R (R Z5256 u15 15) u79 79),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2299 45),(R Z6532 u64 64),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u63 Z3012 63),(R Z7369 u64 64),(R u63 Z3012 63),(R u63 Z3012 63)⟩⟩,⟨⟨Z983,Z4490,Z983,Z983⟩,⟨Z1759,(R Z5393 u103 103),Z1759,Z1759⟩,⟨(R u113 Z2512 113),Z6777,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3392,(R (R Z7506 u24 24) u88 88),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3735,(R Z7696 u64 64),(R u1 Z100 1)⟩,⟨Z1254,(R (R (R Z4933 u15 15) u76 76) u79 79),Z1254,Z1254⟩,⟨Z1963,Z5759,Z1963,Z1963⟩,⟨Z2736,(R (R Z6977 u24 24) u88 88),Z2736,Z2736⟩⟩,⟨⟨(R u8 Z355 8),(R Z4084 u76 76),(R u8 Z355 8),(R u8 Z355 8)⟩,⟨Z1413,(R (R Z5199 u15 15) u79 79),Z1413,Z1413⟩,⟨(R Z2157 u44 44),Z6280,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z2874,(R (R Z7201 u64 64) u80 80),Z2874,Z2874⟩⟩,⟨⟨(R (R u78 (R Z718 u77 77) 78) u80 80),Z4308,(R (R u78 (R Z718 u77 77) 78) u80 80),(R (R u78 (R Z718 u77 77) 78) u80 80)⟩,⟨(R u93 Z1533 93),(R (R (R Z5277 u15 15) u79 79) u103 103),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 (R Z2328 u77 77) 109),(R Z6600 u64 64),(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R (R Z7424 u24 24) u80 80) u88 88),(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩⟩,⟨⟨(R Z1014 u24 24),Z4538,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R Z1812 u103 103),Z5462,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2530 49),Z6800,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3500,(R (R Z7569 u24 24) u88 88),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z141,Z3793,Z7736,Z141⟩,⟨Z1327,(R Z4967 u76 76),Z1327,Z1327⟩,⟨Z1989,Z5845,Z1989,Z1989⟩,⟨Z2769,(R Z7073 u80 80),Z2769,Z2769⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4198 u15 15) u79 79),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u60 Z1429 60),(R (R Z5217 u15 15) u79 79),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2187,Z6380,Z2187,Z2187⟩,⟨(R u113 Z2934 113),(R Z7264 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z894,Z4364,Z894,Z894⟩,⟨(R (R Z1628 u24 24) u64 64),(R (R Z5299 u15 15) u79 79),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z6700 u64 64),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3209,(R Z7447 u80 80),Z3209,Z3209⟩⟩,⟨⟨(R Z1040 u88 88),Z4595,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R Z1839 u44 44),(R Z5560 u103 103),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u49 Z2577 49),(R (R Z6825 u24 24) u88 88),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3568,Z7608,Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3649,(R (R (R Z7651 u24 24) u64 64) u88 88),(R u65 Z29 65)⟩,⟨Z1128,Z4659,Z1128,Z1128⟩,⟨(R u108 Z1861 108),(R Z5628 u103 103),(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R u60 Z2633 60),Z6851,(R u60 Z2633 60),(R u60 Z2633 60)⟩⟩,⟨⟨(R u65 Z227 65),Z3868,Z7782,(R u65 Z227 65)⟩,⟨Z1359,(R Z4996 u76 76),Z1359,Z1359⟩,⟨Z2044,(R (R Z6056 u24 24) u88 88),Z2044,Z2044⟩,⟨(R u63 Z2795 63),(R (R Z7112 u24 24) u88 88),(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨(R Z535 u15 15),(R (R Z4227 u15 15) u79 79),(R Z535 u15 15),(R Z535 u15 15)⟩,⟨(R u29 Z1475 29),(R (R Z5241 u15 15) u79 79),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2241,(R (R Z6484 u24 24) u88 88),Z2241,Z2241⟩,⟨(R Z2994 u124 124),(R (R Z7340 u24 24) u88 88),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z959,Z4446,Z959,Z959⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5374 u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u108 Z2472 108),Z6761,(R u108 Z2472 108),(R u108 Z2472 108)⟩,⟨Z3327,(R (R Z7485 u64 64) u80 80),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3690,(R (R Z7678 u24 24) u88 88),(R u65 Z65 65)⟩,⟨(R Z1173 u24 24),(R (R (R Z4921 u15 15) u76 76) u79 79),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1946,Z5694,Z1946,Z1946⟩,⟨(R Z2678 u124 124),(R Z6882 u64 64),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z300,(R (R (R Z4055 u15 15) u76 76) u79 79),(R Z7836 u64 64),Z300⟩,⟨Z1393,(R (R Z5031 u76 76) u103 103),Z1393,Z1393⟩,⟨(R Z2082 u72 72),Z6212,(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨Z2841,(R Z7169 u64 64),Z2841,Z2841⟩⟩,⟨⟨Z573,Z4262,Z573,Z573⟩,⟨(R u29 Z1501 29),(R (R Z5261 u15 15) u79 79),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2305 45),Z6540,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R (R Z3046 u124 124) u127 127),(R Z7376 u64 64),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z988,Z4506,Z988,Z988⟩,⟨Z1763,Z5410,Z1763,Z1763⟩,⟨(R u113 Z2516 113),(R Z6782 u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3417,(R (R Z7510 u24 24) u88 88),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3756,Z7703,(R u1 Z104 1)⟩,⟨(R u29 Z1266 29),(R Z4941 u76 76),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z1969,(R Z5792 u103 103),Z1969,Z1969⟩,⟨Z2749,Z6984,Z2749,Z2749⟩⟩,⟨⟨(R u8 Z362 8),(R Z4099 u76 76),(R u8 Z362 8),(R u8 Z362 8)⟩,⟨(R u60 Z1417 60),(R (R Z5203 u15 15) u79 79),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R Z2162 u44 44),(R Z6300 u80 80),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z2883,(R (R Z7229 u24 24) u88 88),Z2883,Z2883⟩⟩,⟨⟨(R u78 (R Z722 u77 77) 78),Z4322,(R u78 (R Z722 u77 77) 78),(R u78 (R Z722 u77 77) 78)⟩,⟨Z1553,(R (R Z5281 u15 15) u79 79),Z1553,Z1553⟩,⟨(R u45 Z2332 45),Z6624,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R (R Z7429 u24 24) u80 80) u88 88),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z1019,Z4556,Z1019,Z1019⟩,⟨(R Z1817 u103 103),Z5479,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2550 113),Z6807,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3512,(R (R Z7574 u24 24) u88 88),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3813,Z7743,(R u8 Z158 8)⟩,⟨Z1335,(R Z4972 u76 76),Z1335,Z1335⟩,⟨Z2001,Z5968,Z2001,Z2001⟩,⟨Z2773,(R Z7078 u80 80),Z2773,Z2773⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4202 u15 15) u79 79),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u60 Z1433 60),(R (R Z5223 u15 15) u79 79),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R Z2210 u44 44),Z6408,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u60 Z2950 60),Z7278,(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨Z908,(R Z4392 u103 103),Z908,Z908⟩,⟨(R (R Z1632 u24 24) u64 64),(R (R Z5308 u15 15) u79 79),(R (R Z1632 u24 24) u64 64),(R (R Z1632 u24 24) u64 64)⟩,⟨(R u45 Z2384 45),(R (R Z6719 u24 24) u88 88),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z7453 u80 80),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u29 Z1050 29),Z4607,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R Z1844 u44 44),Z5577,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u49 Z2588 49),Z6829,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3589,Z7618,Z3589,Z3589⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3616,(R (R Z7635 u24 24) u88 88),(R u1 Z18 1)⟩,⟨(R u93 Z1083 93),(R Z4623 u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1850,Z5596,Z1850,Z1850⟩,⟨(R u113 Z2603 113),Z6836,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z177,Z3829,Z7757,Z177⟩,⟨Z1345,(R Z4979 u76 76),Z1345,Z1345⟩,⟨Z2033,Z5989,Z2033,Z2033⟩,⟨Z2778,Z7089,Z2778,Z2778⟩⟩,⟨⟨Z475,(R (R Z4210 u15 15) u79 79),Z475,Z475⟩,⟨(R Z1460 u76 76),(R (R Z5228 u15 15) u79 79),(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨(R u108 Z2217 108),Z6436,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u60 Z2961 60),(R Z7299 u80 80),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨Z924,Z4430,Z924,Z924⟩,⟨(R Z1655 u80 80),Z5342,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u109 Z2409 109),(R (R Z6736 u24 24) u88 88),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3310,(R (R Z7460 u64 64) u80 80),Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3658,(R (R (R Z7659 u24 24) u64 64) u88 88),(R u1 Z37 1)⟩,⟨(R Z1142 u88 88),Z4679,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u45 Z1885 45),Z5658,(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨(R u60 Z2648 60),Z6859,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R u8 Z250 8),Z3877,(R Z7796 u64 64),(R u8 Z250 8)⟩,⟨Z1375,(R (R Z5004 u76 76) u103 103),Z1375,Z1375⟩,⟨(R u8 Z2049 8),(R Z6100 u64 64),(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨(R u63 Z2804 63),Z7119,(R u63 Z2804 63),(R u63 Z2804 63)⟩⟩,⟨⟨Z558,(R (R Z4236 u15 15) u79 79),Z558,Z558⟩,⟨(R u93 Z1485 93),(R (R Z5248 u15 15) u79 79),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u108 (R Z2290 u76 76) 108),Z6500,(R u108 (R Z2290 u76 76) 108),(R u108 (R Z2290 u76 76) 108)⟩,⟨Z2999,Z7353,Z2999,Z2999⟩⟩,⟨⟨Z969,Z4454,Z969,Z969⟩,⟨Z1735,(R Z5382 u103 103),Z1735,Z1735⟩,⟨(R u49 Z2505 49),Z6768,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3339,Z7492,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3713,(R (R (R Z7684 u24 24) u64 64) u88 88),(R u65 Z70 65)⟩,⟨Z1193,(R (R (R Z4926 u15 15) u76 76) u79 79),Z1193,Z1193⟩,⟨Z1953,(R Z5725 u103 103),Z1953,Z1953⟩,⟨(R u113 Z2713 113),(R Z6936 u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),(R Z4071 u76 76),(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,⟨Z1406,(R Z5049 u76 76),Z1406,Z1406⟩,⟨(R u109 Z2121 109),Z6244,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R (R Z2865 u24 24) u64 64),Z7183,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R Z587 u44 44),Z4277,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u29 Z1509 29),(R (R Z5268 u15 15) u79 79),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2315 109),Z6564,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3051 u127 127),(R Z7397 u64 64),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z997,(R Z4522 u103 103),Z997,Z997⟩,⟨Z1788,Z5436,Z1788,Z1788⟩,⟨Z2522,(R Z6788 u80 80),Z2522,Z2522⟩,⟨Z3488,Z7535,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3762,Z7709,(R u65 Z125 65)⟩,⟨(R u93 Z1293 93),(R Z4955 u76 76),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1975,Z5805,Z1975,Z1975⟩,⟨Z2758,(R (R Z7041 u24 24) u88 88),Z2758,Z2758⟩⟩,⟨⟨(R (R u8 Z374 8) u24 24),(R Z4115 u76 76),(R (R u8 Z374 8) u24 24),(R (R u8 Z374 8) u24 24)⟩,⟨(R u60 Z1422 60),(R (R Z5210 u15 15) u79 79),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨Z2172,(R Z6316 u80 80),Z2172,Z2172⟩,⟨(R Z2891 u88 88),(R (R (R Z7237 u24 24) u64 64) u88 88),(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4338 u103 103),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u63 (R u29 Z1566 29) 63),(R (R (R Z5288 u15 15) u79 79) u103 103),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u109 Z2357 109),Z6668,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R (R Z3182 u61 61) u64 64),(R Z7435 u80 80),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨Z1030,Z4568,Z1030,Z1030⟩,⟨Z1824,Z5530,Z1824,Z1824⟩,⟨(R u113 Z2555 113),(R Z6817 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3534,Z7582,Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3620,(R (R Z7641 u24 24) u88 88),(R u65 Z22 65)⟩,⟨Z1114,(R Z4635 u103 103),Z1114,Z1114⟩,⟨Z1854,Z5606,Z1854,Z1854⟩,⟨(R u113 Z2613 113),Z6840,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z190 u72 72),Z3858,(R Z7767 u64 64),(R Z190 u72 72)⟩,⟨Z1349,(R (R Z4983 u76 76) u103 103),Z1349,Z1349⟩,⟨(R u8 Z2037 8),Z6000,(R u8 Z2037 8),(R u8 Z2037 8)⟩,⟨Z2782,Z7101,Z2782,Z2782⟩⟩,⟨⟨Z495,(R (R Z4216 u15 15) u79 79),Z495,Z495⟩,⟨(R (R Z1465 u76 76) u124 124),(R (R Z5233 u15 15) u79 79),(R (R Z1465 u76 76) u124 124),(R (R Z1465 u76 76) u124 124)⟩,⟨(R u108 Z2221 108),(R (R Z6452 u24 24) u88 88),(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨Z2979,(R (R Z7308 u24 24) u88 88),Z2979,Z2979⟩⟩,⟨⟨Z931,Z4435,Z931,Z931⟩,⟨Z1659,Z5352,Z1659,Z1659⟩,⟨(R Z2457 u44 44),Z6746,(R Z2457 u44 44),(R Z2457 u44 44)⟩,⟨(R Z3314 u127 127),(R Z7465 u80 80),(R Z3314 u127 127),(R Z3314 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3675,(R (R Z7664 u24 24) u88 88),(R u1 Z42 1)⟩,⟨(R Z1147 u88 88),Z4695,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1924,Z5674,Z1924,Z1924⟩,⟨Z2664,Z6869,Z2664,Z2664⟩⟩,⟨⟨(R u78 Z282 78),Z3881,(R Z7807 u64 64),(R u78 Z282 78)⟩,⟨Z1384,(R (R Z5021 u76 76) u103 103),Z1384,Z1384⟩,⟨Z2068,Z6172,Z2068,Z2068⟩,⟨(R (R Z2834 u103 103) u127 127),Z7132,(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4245 u15 15) u79 79),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1490 93),(R (R Z5252 u15 15) u79 79),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R u108 (R Z2294 u76 76) 108) u124 124),Z6520,(R (R u108 (R Z2294 u76 76) 108) u124 124),(R (R u108 (R Z2294 u76 76) 108) u124 124)⟩,⟨(R u63 (R u60 Z3006 60) 63),Z7362,(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨Z979,Z4476,Z979,Z979⟩,⟨Z1750,Z5386,Z1750,Z1750⟩,⟨(R u113 Z2509 113),Z6773,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3357,(R (R Z7502 u24 24) u88 88),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3721,Z7689,(R u1 Z91 1)⟩,⟨(R Z1198 u88 88),(R (R (R Z4930 u15 15) u76 76) u79 79),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1960,Z5745,Z1960,Z1960⟩,⟨(R u113 Z2726 113),(R (R Z6971 u24 24) u88 88),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),(R Z4079 u76 76),(R (R (R Z351 u72 72) u79 79) u103 103),(R (R (R Z351 u72 72) u79 79) u103 103)⟩,⟨Z1410,(R (R Z5196 u15 15) u79 79),Z1410,Z1410⟩,⟨Z2136,Z6260,Z2136,Z2136⟩,⟨Z2869,(R Z7194 u80 80),Z2869,Z2869⟩⟩,⟨⟨(R Z591 u44 44),Z4291,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u93 Z1530 93),(R (R Z5272 u15 15) u79 79),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2322 109),Z6580,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u60 Z3067 60),(R Z7415 u80 80),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z1004,Z4531,Z1004,Z1004⟩,⟨Z1800,Z5452,Z1800,Z1800⟩,⟨(R u49 Z2526 49),(R (R Z6794 u24 24) u88 88),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3495,(R Z7565 u64 64),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3767,(R Z7731 u64 64),(R u65 Z129 65)⟩,⟨Z1321,(R Z4961 u76 76),Z1321,Z1321⟩,⟨Z1983,(R Z5828 u103 103),Z1983,Z1983⟩,⟨Z2763,(R Z7068 u80 80),Z2763,Z2763⟩⟩,⟨⟨(R (R u8 Z378 8) u24 24),(R (R Z4194 u15 15) u79 79),(R (R u8 Z378 8) u24 24),(R (R u8 Z378 8) u24 24)⟩,⟨(R u60 Z1426 60),(R (R (R Z5214 u15 15) u79 79) u103 103),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u108 Z2178 108),(R (R Z6348 u64 64) u80 80),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u113 Z2927 113),Z7254,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4356,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1590 93),(R (R Z5294 u15 15) u79 79),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2361 109),(R Z6688 u64 64),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3205,(R (R Z7443 u64 64) u80 80),Z3205,Z3205⟩⟩,⟨⟨(R Z1037 u88 88),Z4584,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1831,(R Z5543 u103 103),Z1831,Z1831⟩,⟨Z2574,(R (R Z6821 u24 24) u88 88),Z2574,Z2574⟩,⟨Z3563,Z7599,Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3641,(R (R Z7646 u24 24) u88 88),(R u65 Z26 65)⟩,⟨(R Z1119 u24 24),Z4651,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u108 Z1858 108),(R Z5617 u103 103),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u113 Z2617 113),(R Z6847 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z218,Z3863,Z7772,Z218⟩,⟨Z1356,(R Z4991 u76 76),Z1356,Z1356⟩,⟨Z2041,Z6020,Z2041,Z2041⟩,⟨Z2786,(R (R Z7108 u24 24) u88 88),Z2786,Z2786⟩⟩,⟨⟨(R Z509 u76 76),(R (R (R Z4223 u15 15) u79 79) u103 103),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u29 Z1471 29),(R (R Z5238 u15 15) u79 79),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u108 Z2225 108),(R (R Z6472 u24 24) u88 88),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z2991,(R (R Z7334 u24 24) u88 88),Z2991,Z2991⟩⟩,⟨⟨Z936,Z4442,Z936,Z936⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5358,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2461 u44 44) u64 64),(R (R Z6752 u24 24) u88 88),(R (R Z2461 u44 44) u64 64),(R (R Z2461 u44 44) u64 64)⟩,⟨Z3319,(R Z7476 u80 80),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3684,(R (R Z7674 u24 24) u88 88),(R u65 Z62 65)⟩,⟨(R Z1170 u24 24),Z4714,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1940,(R Z5683 u103 103),Z1940,Z1940⟩,⟨Z2673,(R Z6877 u64 64),Z2673,Z2673⟩⟩,⟨⟨Z292,Z3885,(R Z7814 u64 64),Z292⟩,⟨Z1390,(R Z5027 u76 76),Z1390,Z1390⟩,⟨(R (R Z2079 u72 72) u103 103),Z6192,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨(R (R Z2838 u103 103) u127 127),Z7149,(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨Z568,Z4254,Z568,Z568⟩,⟨(R u93 Z1497 93),(R (R Z5258 u15 15) u79 79),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2301 45),Z6533,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u63 Z3018 63),Z7371,(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨Z984,Z4491,Z984,Z984⟩,⟨Z1760,Z5399,Z1760,Z1760⟩,⟨(R u113 Z2513 113),(R Z6778 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3394,(R (R Z7507 u24 24) u88 88),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3737,Z7697,(R u1 Z101 1)⟩,⟨(R u29 Z1255 29),(R (R (R Z4935 u15 15) u76 76) u79 79),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1966,(R Z5764 u103 103),Z1966,Z1966⟩,⟨Z2738,(R (R Z6978 u24 24) u88 88),Z2738,Z2738⟩⟩,⟨⟨(R u8 Z357 8),(R Z4087 u76 76),(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1414,(R (R (R Z5200 u15 15) u79 79) u103 103),Z1414,Z1414⟩,⟨(R Z2158 u44 44),Z6284,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z2877,(R (R Z7203 u24 24) u88 88),Z2877,Z2877⟩⟩,⟨⟨(R (R u78 (R Z719 u77 77) 78) u80 80),Z4316,(R (R u78 (R Z719 u77 77) 78) u80 80),(R (R u78 (R Z719 u77 77) 78) u80 80)⟩,⟨(R u93 (R u78 Z1534 78) 93),(R (R Z5278 u15 15) u79 79),(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨Z2329,Z6608,Z2329,Z2329⟩,⟨(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R (R Z7425 u24 24) u80 80) u88 88),(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩⟩,⟨⟨(R Z1015 u24 24),Z4539,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R Z1813 u103 103),Z5466,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2531 49),Z6801,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3503,(R (R Z7570 u24 24) u88 88),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u8 Z146 8),Z3794,Z7739,(R u8 Z146 8)⟩,⟨Z1329,(R Z4968 u76 76),Z1329,Z1329⟩,⟨Z1996,Z5853,Z1996,Z1996⟩,⟨Z2770,(R Z7074 u80 80),Z2770,Z2770⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4199 u15 15) u79 79),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1430,(R (R Z5218 u15 15) u79 79),Z1430,Z1430⟩,⟨Z2189,Z6392,Z2189,Z2189⟩,⟨Z2942,Z7267,Z2942,Z2942⟩⟩,⟨⟨Z905,Z4370,Z905,Z905⟩,⟨(R Z1629 u64 64),(R (R Z5301 u15 15) u79 79),(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u109 (R u78 Z2365 78) 109),Z6704,(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7448 u80 80),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z1041 u88 88),Z4596,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R Z1840 u44 44),(R Z5561 u103 103),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u49 Z2578 49),(R (R Z6826 u24 24) u88 88),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3570,Z7609,Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3651,(R (R Z7652 u24 24) u88 88),(R u65 Z30 65)⟩,⟨Z1131,Z4660,Z1131,Z1131⟩,⟨(R u108 Z1862 108),Z5633,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u60 Z2639 60),Z6854,(R u60 Z2639 60),(R u60 Z2639 60)⟩⟩,⟨⟨(R u65 Z232 65),Z3873,(R Z7786 u64 64),(R u65 Z232 65)⟩,⟨Z1360,(R Z4997 u76 76),Z1360,Z1360⟩,⟨(R u8 Z2045 8),Z6060,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨(R u63 Z2796 63),(R (R Z7114 u24 24) u88 88),(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨Z536,(R (R Z4229 u15 15) u79 79),Z536,Z536⟩,⟨(R u29 Z1477 29),(R (R Z5242 u15 15) u79 79),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u108 Z2269 108),(R (R Z6485 u24 24) u88 88),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R Z2995 u124 124),(R (R Z7341 u24 24) u88 88),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z960,Z4447,Z960,Z960⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5375,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u108 Z2473 108),(R Z6763 u64 64),(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨Z3328,(R (R Z7487 u64 64) u80 80),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3707,(R (R Z7679 u24 24) u88 88),(R u65 Z66 65)⟩,⟨Z1186,(R (R (R Z4922 u15 15) u76 76) u79 79),Z1186,Z1186⟩,⟨Z1947,Z5696,Z1947,Z1947⟩,⟨(R Z2679 u124 124),(R Z6883 u64 64),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨(R u8 Z303 8),(R (R (R Z4056 u15 15) u76 76) u79 79),(R Z7839 u64 64),(R u8 Z303 8)⟩,⟨Z1394,(R (R Z5032 u76 76) u103 103),Z1394,Z1394⟩,⟨(R u45 Z2084 45),Z6220,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2843,(R Z7172 u64 64),Z2843,Z2843⟩⟩,⟨⟨Z576,Z4264,Z576,Z576⟩,⟨(R u29 Z1502 29),(R (R Z5262 u15 15) u79 79),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2306 45),Z6548,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R (R Z3047 u124 124) u127 127),Z7383,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z989,Z4508,Z989,Z989⟩,⟨Z1765,Z5426,Z1765,Z1765⟩,⟨(R u113 Z2517 113),(R Z6783 u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3422,(R (R (R Z7511 u24 24) u64 64) u88 88),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3758,(R Z7704 u64 64),(R u65 Z115 65)⟩,⟨(R u93 Z1281 93),(R Z4947 u76 76),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1971,(R Z5794 u103 103),Z1971,Z1971⟩,⟨Z2750,Z6987,Z2750,Z2750⟩⟩,⟨⟨(R u8 Z364 8),(R Z4103 u76 76),(R u8 Z364 8),(R u8 Z364 8)⟩,⟨Z1418,(R (R Z5204 u15 15) u79 79),Z1418,Z1418⟩,⟨(R u108 Z2164 108),(R (R (R Z6304 u24 24) u80 80) u88 88),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z2887,(R (R Z7230 u24 24) u88 88),Z2887,Z2887⟩⟩,⟨⟨(R u8 Z794 8),Z4324,(R u8 Z794 8),(R u8 Z794 8)⟩,⟨(R u29 Z1554 29),(R (R Z5283 u15 15) u79 79),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2334 45),(R Z6628 u64 64),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3158,(R (R (R Z7430 u24 24) u80 80) u88 88),Z3158,Z3158⟩⟩,⟨⟨Z1023,(R Z4558 u103 103),Z1023,Z1023⟩,⟨Z1818,Z5501,Z1818,Z1818⟩,⟨(R u113 Z2551 113),Z6809,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3527,(R (R Z7575 u24 24) u88 88),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3823,Z7744,(R u8 Z159 8)⟩,⟨Z1336,(R Z4973 u76 76),Z1336,Z1336⟩,⟨Z2002,Z5976,Z2002,Z2002⟩,⟨Z2774,(R (R Z7081 u64 64) u80 80),Z2774,Z2774⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4203 u15 15) u79 79),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1440,(R (R Z5224 u15 15) u79 79),Z1440,Z1440⟩,⟨(R Z2211 u44 44),Z6412,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z2952,(R Z7282 u64 64),Z2952,Z2952⟩⟩,⟨⟨Z920,Z4395,Z920,Z920⟩,⟨Z1639,Z5330,Z1639,Z1639⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6726,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨(R u63 (R Z3237 u61 61) 63),(R Z7455 u80 80),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨(R u93 Z1070 93),Z4608,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u108 Z1846 108),Z5579,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u49 Z2589 49),Z6830,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3591,(R Z7622 u64 64),Z3591,Z3591⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3617,(R (R Z7637 u24 24) u88 88),(R u65 Z19 65)⟩,⟨Z1091,(R Z4627 u103 103),Z1091,Z1091⟩,⟨Z1851,(R Z5600 u103 103),Z1851,Z1851⟩,⟨(R u113 Z2604 113),Z6837,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z183,Z3830,(R Z7758 u64 64),Z183⟩,⟨Z1346,(R Z4980 u76 76),Z1346,Z1346⟩,⟨(R u8 Z2034 8),Z5992,(R u8 Z2034 8),(R u8 Z2034 8)⟩,⟨Z2779,Z7091,Z2779,Z2779⟩⟩,⟨⟨Z483,(R (R Z4211 u15 15) u79 79),Z483,Z483⟩,⟨(R (R Z1462 u76 76) u124 124),(R (R Z5229 u15 15) u79 79),(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u108 Z2218 108),Z6440,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u60 Z2962 60),(R Z7302 u80 80),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z926,Z4431,Z926,Z926⟩,⟨(R (R Z1656 u80 80) u88 88),Z5345,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R (R (R Z2433 u79 79) u103 103) u127 127),Z6737,(R (R (R Z2433 u79 79) u103 103) u127 127),(R (R (R Z2433 u79 79) u103 103) u127 127)⟩,⟨(R (R Z3311 u124 124) u127 127),(R Z7462 u80 80),(R (R Z3311 u124 124) u127 127),(R (R Z3311 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3671,(R (R Z7661 u24 24) u88 88),(R u1 Z38 1)⟩,⟨(R Z1143 u88 88),Z4686,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u109 Z1905 109),Z5666,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2651,Z6860,Z2651,Z2651⟩⟩,⟨⟨(R u8 Z259 8),Z3878,Z7803,(R u8 Z259 8)⟩,⟨Z1380,(R Z5007 u76 76),Z1380,Z1380⟩,⟨(R u8 Z2050 8),(R Z6112 u80 80),(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨(R u63 Z2807 63),Z7120,(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨(R (R Z559 u76 76) u79 79),(R (R Z4238 u15 15) u79 79),(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,⟨(R u93 Z1486 93),(R (R Z5249 u15 15) u79 79),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R u108 (R Z2291 u76 76) 108) u124 124),Z6504,(R (R u108 (R Z2291 u76 76) 108) u124 124),(R (R u108 (R Z2291 u76 76) 108) u124 124)⟩,⟨(R u63 (R u60 Z3000 60) 63),Z7354,(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨Z970,Z4462,Z970,Z970⟩,⟨Z1736,Z5383,Z1736,Z1736⟩,⟨(R u113 Z2506 113),Z6769,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3341,Z7495,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3716,(R (R (R Z7686 u24 24) u64 64) u88 88),(R u65 Z71 65)⟩,⟨(R Z1195 u88 88),(R (R (R Z4927 u15 15) u76 76) u79 79),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1954,(R Z5727 u103 103),Z1954,Z1954⟩,⟨(R u113 Z2714 113),(R Z6938 u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),(R Z4072 u76 76),(R (R (R Z348 u72 72) u79 79) u103 103),(R (R (R Z348 u72 72) u79 79) u103 103)⟩,⟨Z1407,(R (R Z5193 u15 15) u79 79),Z1407,Z1407⟩,⟨(R u109 Z2122 109),(R (R Z6248 u24 24) u88 88),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R Z2866 u24 24) u64 64),(R Z7187 u64 64),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R Z588 u44 44),Z4280,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u93 Z1527 93),(R (R (R Z5269 u15 15) u79 79) u103 103),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2316 109),(R Z6565 u64 64),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u60 Z3054 60),(R (R (R Z7399 u24 24) u80 80) u88 88),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z998,(R Z4523 u103 103),Z998,Z998⟩,⟨Z1789,Z5438,Z1789,Z1789⟩,⟨(R u49 Z2523 49),(R Z6790 u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3489,(R Z7538 u64 64),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3763,Z7710,(R u65 Z126 65)⟩,⟨(R u93 Z1299 93),(R Z4956 u76 76),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z1976,Z5807,Z1976,Z1976⟩,⟨Z2759,(R (R Z7056 u24 24) u88 88),Z2759,Z2759⟩⟩,⟨⟨(R u8 Z375 8),(R Z4116 u76 76),(R u8 Z375 8),(R u8 Z375 8)⟩,⟨(R u60 Z1423 60),(R (R Z5211 u15 15) u79 79),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u108 Z2175 108),(R Z6320 u80 80),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R Z2892 u88 88),Z7243,(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4339 u103 103),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u63 (R u29 Z1568 29) 63),(R (R (R Z5290 u15 15) u79 79) u103 103),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u109 Z2358 109),(R Z6672 u64 64),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3183 u61 61),(R Z7436 u80 80),(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨Z1031,Z4575,Z1031,Z1031⟩,⟨Z1825,(R Z5534 u103 103),Z1825,Z1825⟩,⟨(R u113 Z2556 113),(R (R Z6818 u24 24) u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3536,(R Z7587 u64 64),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3632,(R (R (R Z7642 u24 24) u64 64) u88 88),(R u65 Z23 65)⟩,⟨(R Z1116 u24 24),(R Z4636 u103 103),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u108 Z1855 108),(R Z5609 u103 103),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u113 Z2614 113),Z6842,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z191 u76 76),Z3859,(R Z7768 u64 64),(R Z191 u76 76)⟩,⟨Z1353,(R Z4985 u76 76),Z1353,Z1353⟩,⟨Z2038,Z6008,Z2038,Z2038⟩,⟨Z2783,Z7103,Z2783,Z2783⟩⟩,⟨⟨(R u78 Z502 78),(R (R Z4219 u15 15) u79 79),(R u78 Z502 78),(R u78 Z502 78)⟩,⟨(R u29 Z1468 29),(R (R Z5235 u15 15) u79 79),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u108 Z2222 108),(R (R Z6456 u24 24) u88 88),(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z2982,(R (R Z7320 u24 24) u88 88),Z2982,Z2982⟩⟩,⟨⟨Z932,Z4436,Z932,Z932⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5353,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2458 u44 44) u64 64),(R Z6747 u64 64),(R (R Z2458 u44 44) u64 64),(R (R Z2458 u44 44) u64 64)⟩,⟨(R (R Z3315 u124 124) u127 127),(R Z7466 u80 80),(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3677,(R (R Z7665 u24 24) u88 88),(R u1 Z43 1)⟩,⟨Z1148,Z4702,Z1148,Z1148⟩,⟨Z1930,Z5675,Z1930,Z1930⟩,⟨Z2666,Z6872,Z2666,Z2666⟩⟩,⟨⟨Z283,Z3882,Z7809,Z283⟩,⟨Z1385,(R Z5022 u76 76),Z1385,Z1385⟩,⟨Z2070,Z6180,Z2070,Z2070⟩,⟨(R Z2835 u127 127),(R Z7136 u64 64),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R (R Z563 u76 76) u79 79),(R (R Z4246 u15 15) u79 79),(R (R Z563 u76 76) u79 79),(R (R Z563 u76 76) u79 79)⟩,⟨(R u93 Z1492 93),(R (R Z5253 u15 15) u79 79),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2297 45),Z6524,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u60 Z3009 60),Z7364,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z980,Z4480,Z980,Z980⟩,⟨Z1751,Z5388,Z1751,Z1751⟩,⟨(R u113 Z2510 113),Z6774,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3359,(R (R Z7503 u24 24) u88 88),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3722,Z7691,(R u1 Z92 1)⟩,⟨(R Z1199 u88 88),(R (R (R Z4931 u15 15) u76 76) u79 79),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1961,Z5748,Z1961,Z1961⟩,⟨Z2731,(R (R Z6974 u24 24) u88 88),Z2731,Z2731⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R Z4080 u76 76),(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨Z1411,(R (R Z5197 u15 15) u79 79),Z1411,Z1411⟩,⟨Z2153,Z6264,Z2153,Z2153⟩,⟨Z2871,(R Z7197 u80 80),Z2871,Z2871⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4294,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1531 93),(R (R Z5273 u15 15) u79 79),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2323 109),Z6592,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R (R u60 Z3074 60) u64 64),(R (R Z7422 u64 64) u80 80),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨Z1005,Z4535,Z1005,Z1005⟩,⟨Z1801,Z5459,Z1801,Z1801⟩,⟨(R u49 Z2528 49),Z6795,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3496,(R (R Z7567 u24 24) u88 88),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3773,Z7733,(R u65 Z130 65)⟩,⟨Z1322,(R Z4962 u76 76),Z1322,Z1322⟩,⟨Z1984,(R Z5830 u103 103),Z1984,Z1984⟩,⟨Z2764,(R (R (R Z7070 u24 24) u80 80) u88 88),Z2764,Z2764⟩⟩,⟨⟨(R (R u8 Z379 8) u24 24),(R (R Z4195 u15 15) u79 79),(R (R u8 Z379 8) u24 24),(R (R u8 Z379 8) u24 24)⟩,⟨Z1427,(R (R Z5215 u15 15) u79 79),Z1427,Z1427⟩,⟨Z2180,(R (R Z6356 u24 24) u88 88),Z2180,Z2180⟩,⟨(R u113 Z2928 113),(R Z7256 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4362,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1606,(R (R Z5296 u15 15) u79 79),Z1606,Z1606⟩,⟨(R u109 (R u78 Z2362 78) 109),Z6692,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3207,(R Z7444 u80 80),Z3207,Z3207⟩⟩,⟨⟨(R Z1038 u88 88),(R Z4591 u103 103),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1834,Z5547,Z1834,Z1834⟩,⟨Z2575,(R (R Z6823 u24 24) u88 88),Z2575,Z2575⟩,⟨Z3564,Z7606,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3642,(R (R Z7647 u24 24) u88 88),(R u65 Z27 65)⟩,⟨(R Z1121 u24 24),Z4652,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u108 Z1859 108),Z5619,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2626,Z6848,Z2626,Z2626⟩⟩,⟨⟨(R u65 Z221 65),Z3864,Z7774,(R u65 Z221 65)⟩,⟨Z1357,(R Z4992 u76 76),Z1357,Z1357⟩,⟨Z2042,Z6024,Z2042,Z2042⟩,⟨Z2787,(R (R Z7109 u24 24) u88 88),Z2787,Z2787⟩⟩,⟨⟨Z512,(R (R (R Z4224 u15 15) u79 79) u103 103),Z512,Z512⟩,⟨(R u29 Z1473 29),(R (R (R Z5239 u15 15) u79 79) u103 103),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2230,(R (R Z6476 u24 24) u88 88),Z2230,Z2230⟩,⟨Z2992,(R (R Z7335 u24 24) u88 88),Z2992,Z2992⟩⟩,⟨⟨Z941,Z4443,Z941,Z941⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5368,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u108 Z2466 108),Z6753,(R u108 Z2466 108),(R u108 Z2466 108)⟩,⟨Z3320,(R (R Z7478 u64 64) u80 80),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3688,(R (R Z7675 u24 24) u88 88),(R u65 Z63 65)⟩,⟨(R Z1171 u24 24),Z4715,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1943,(R Z5685 u103 103),Z1943,Z1943⟩,⟨(R Z2675 u124 124),Z6879,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u78 Z293 78),Z3886,(R Z7816 u64 64),(R u78 Z293 78)⟩,⟨Z1391,(R (R Z5029 u76 76) u103 103),Z1391,Z1391⟩,⟨(R (R Z2080 u72 72) u103 103),Z6196,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨(R (R Z2839 u103 103) u127 127),Z7150,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z570,Z4256,Z570,Z570⟩,⟨(R u93 (R Z1499 u77 77) 93),(R (R Z5259 u15 15) u79 79),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u45 Z2302 45),Z6536,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3041,Z7372,Z3041,Z3041⟩⟩,⟨⟨Z985,Z4492,Z985,Z985⟩,⟨Z1761,Z5401,Z1761,Z1761⟩,⟨(R u113 Z2514 113),(R Z6779 u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3395,(R (R Z7508 u24 24) u88 88),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3738,Z7699,(R u1 Z102 1)⟩,⟨(R u29 Z1260 29),(R Z4939 u76 76),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z1967,Z5781,Z1967,Z1967⟩,⟨Z2743,(R (R (R Z6981 u24 24) u64 64) u88 88),Z2743,Z2743⟩⟩,⟨⟨(R u8 Z358 8),(R (R Z4091 u76 76) u103 103),(R u8 Z358 8),(R u8 Z358 8)⟩,⟨Z1415,(R (R Z5201 u15 15) u79 79),Z1415,Z1415⟩,⟨(R Z2159 u44 44),Z6288,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2878,(R (R Z7227 u24 24) u88 88),Z2878,Z2878⟩⟩,⟨⟨(R (R u78 (R Z720 u77 77) 78) u80 80),Z4318,(R (R u78 (R Z720 u77 77) 78) u80 80),(R (R u78 (R Z720 u77 77) 78) u80 80)⟩,⟨(R u93 Z1535 93),(R (R Z5279 u15 15) u79 79),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2330 45),Z6612,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R (R Z7426 u24 24) u80 80) u88 88),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z1017,Z4548,Z1017,Z1017⟩,⟨(R Z1814 u103 103),Z5474,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2532 49),(R Z6805 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3505,(R (R Z7572 u24 24) u88 88),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u8 Z152 8),Z3799,(R Z7740 u64 64),(R u8 Z152 8)⟩,⟨Z1330,(R Z4970 u76 76),Z1330,Z1330⟩,⟨Z1998,Z5942,Z1998,Z1998⟩,⟨Z2771,(R Z7076 u80 80),Z2771,Z2771⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4200 u15 15) u79 79),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u60 Z1431 60),(R (R Z5220 u15 15) u79 79),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨Z2203,(R Z6400 u64 64),Z2203,Z2203⟩,⟨Z2946,Z7269,Z2946,Z2946⟩⟩,⟨⟨Z906,Z4374,Z906,Z906⟩,⟨(R (R Z1630 u24 24) u64 64),(R (R Z5303 u15 15) u79 79),(R (R Z1630 u24 24) u64 64),(R (R Z1630 u24 24) u64 64)⟩,⟨Z2382,(R Z6708 u64 64),Z2382,Z2382⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7449 u80 80),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z1042,Z4599,Z1042,Z1042⟩,⟨(R Z1842 u44 44),Z5570,(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R u49 Z2579 49),(R (R Z6827 u24 24) u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3572,Z7610,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3653,(R (R Z7654 u24 24) u88 88),(R u65 Z31 65)⟩,⟨Z1138,Z4666,Z1138,Z1138⟩,⟨(R u108 Z1864 108),Z5645,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R u60 Z2645 60),(R Z6855 u64 64),(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R u65 Z233 65),Z3874,(R Z7790 u64 64),(R u65 Z233 65)⟩,⟨Z1368,(R Z5000 u76 76),Z1368,Z1368⟩,⟨(R u8 Z2046 8),Z6080,(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨Z2797,(R (R Z7115 u24 24) u88 88),Z2797,Z2797⟩⟩,⟨⟨(R Z537 u15 15),(R (R Z4231 u15 15) u79 79),(R Z537 u15 15),(R Z537 u15 15)⟩,⟨(R u29 Z1478 29),(R (R Z5243 u15 15) u79 79),(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u108 Z2270 108),(R (R Z6488 u24 24) u88 88),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R Z2996 u124 124),(R (R (R Z7342 u24 24) u64 64) u88 88),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z962,Z4448,Z962,Z962⟩,⟨Z1723,Z5376,Z1723,Z1723⟩,⟨(R u108 Z2478 108),(R Z6764 u80 80),(R u108 Z2478 108),(R u108 Z2478 108)⟩,⟨Z3331,(R (R Z7488 u64 64) u80 80),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3708,(R (R Z7680 u24 24) u88 88),(R u65 Z67 65)⟩,⟨Z1187,(R (R (R Z4923 u15 15) u76 76) u79 79),Z1187,Z1187⟩,⟨Z1948,Z5700,Z1948,Z1948⟩,⟨(R Z2680 u124 124),(R (R Z6889 u24 24) u88 88),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨(R u8 Z304 8),(R Z4060 u76 76),(R Z7842 u64 64),(R u8 Z304 8)⟩,⟨Z1395,(R (R Z5034 u76 76) u103 103),Z1395,Z1395⟩,⟨(R u109 Z2110 109),Z6224,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2846,(R Z7173 u80 80),Z2846,Z2846⟩⟩,⟨⟨Z577,Z4266,Z577,Z577⟩,⟨(R u29 Z1504 29),(R (R Z5263 u15 15) u79 79),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R (R u45 Z2312 45) u61 61),Z6552,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨(R (R Z3048 u124 124) u127 127),(R Z7387 u64 64),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨Z991,Z4515,Z991,Z991⟩,⟨Z1770,Z5432,Z1770,Z1770⟩,⟨(R u113 Z2518 113),(R Z6784 u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3427,Z7516,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3759,Z7706,(R u65 Z116 65)⟩,⟨(R u93 Z1286 93),(R Z4952 u76 76),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1972,Z5800,Z1972,Z1972⟩,⟨Z2752,Z7011,Z2752,Z2752⟩⟩,⟨⟨(R u8 Z366 8),(R Z4104 u76 76),(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1419,(R (R Z5206 u15 15) u79 79),Z1419,Z1419⟩,⟨(R u108 Z2165 108),(R Z6309 u80 80),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R Z2888 u88 88),(R (R Z7232 u24 24) u88 88),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R u8 Z795 8),Z4331,(R u8 Z795 8),(R u8 Z795 8)⟩,⟨(R u29 Z1555 29),(R (R (R Z5285 u15 15) u79 79) u103 103),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2335 45),Z6656,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R (R Z3179 u61 61) u64 64),(R (R (R Z7431 u24 24) u80 80) u88 88),(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨Z1024,(R Z4559 u103 103),Z1024,Z1024⟩,⟨Z1819,(R Z5524 u103 103),Z1819,Z1819⟩,⟨(R u113 Z2552 113),Z6810,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3528,(R (R Z7576 u24 24) u88 88),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3826,Z7746,(R u8 Z160 8)⟩,⟨Z1337,(R Z4974 u76 76),Z1337,Z1337⟩,⟨Z2030,Z5980,Z2030,Z2030⟩,⟨Z2775,Z7082,Z2775,Z2775⟩⟩,⟨⟨(R Z455 u77 77),(R (R Z4206 u15 15) u79 79),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1441,(R (R Z5225 u15 15) u79 79),Z1441,Z1441⟩,⟨(R Z2212 u44 44),Z6416,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u60 Z2957 60),(R Z7286 u64 64),(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨Z921,Z4403,Z921,Z921⟩,⟨Z1645,Z5338,Z1645,Z1645⟩,⟨(R u45 Z2393 45),(R Z6733 u80 80),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3304,(R Z7456 u80 80),Z3304,Z3304⟩⟩,⟨⟨(R u93 Z1076 93),Z4614,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1847,Z5587,Z1847,Z1847⟩,⟨(R u49 Z2590 49),Z6831,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3613,(R Z7632 u64 64),Z3613,Z3613⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33888 ok33888)
