import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s30911 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440943) (lf 57349) (lf 57349)) (node (lf 88859811084653856798556166) (lf 8264925057125391384604) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 17114325167) (lf 1130504671069667342) (lf 17114325167) (lf 17114325167)) (node (lf 141302345474257) (lf 8707691942095406694412) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 1155085) (lf 3391851) (lf 1155085) (lf 1155085)) (node (lf 97318390243469) (lf 7822320299542938452008) (lf 97318390243469) (lf 97318390243469)) (node (lf 44535120453641) (lf 140754334040102) (lf 44535120453641) (lf 44535120453641)) (node (lf 15503777959) (lf 747687700647411744) (lf 15503777959) (lf 15503777959))) (node (node (lf 96766755192972) (lf 13087604776) (lf 96766755192972) (lf 96766755192972)) (node (lf 1482805) (lf 7896071250339426730030) (lf 1482805) (lf 1482805)) (node (lf 12322920488879407054918) (lf 1044912086343319560) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 16577896691) (lf 140753998102560) (lf 16577896691) (lf 16577896691))) (node (node (lf 85835946946058649289785356) (lf 6715317483540607893520) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 35737953542185) (lf 8265060184905422045248) (lf 35737953542185) (lf 35737953542185)) (node (lf 999917328870719638) (lf 114361021104136) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2089087) (lf 1071965574777389126) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1597587) (lf 3375425) (lf 1597587) (lf 1597587)) (node (lf 31338833174565) (lf 7527136358968959959068) (lf 31338833174565) (lf 31338833174565)) (node (lf 1153027620231151800) (lf 1130534358286712852) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1925351) (lf 675621310113693716) (lf 1925351) (lf 1925351))) (node (node (lf 86321394720901) (lf 3277175) (lf 86321394720901) (lf 86321394720901)) (node (lf 11142328842320922066958) (lf 6715398563727063498796) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 128107132035271) (lf 1130512370469748792) (lf 128107132035271) (lf 128107132035271)) (node (lf 15906726091) (lf 107763951239200) (lf 15906726091) (lf 15906726091))) (node (node (lf 3557007381) (lf 12080930868) (lf 3557007381) (lf 3557007381)) (node (lf 103916265447589) (lf 9371909855430677545006) (lf 103916265447589) (lf 103916265447589)) (node (lf 5436448841) (lf 1044916484389896200) (lf 5436448841) (lf 5436448841)) (node (lf 16443547861) (lf 8781478931584518651940) (lf 16443547861) (lf 16443547861))) (node (node (lf 14899724430) (lf 94567664025616) (lf 14899724430) (lf 14899724430)) (node (lf 499763) (lf 8265096218100487585864) (lf 499763) (lf 499763)) (node (lf 761939) (lf 1044942872669356040) (lf 761939) (lf 761939)) (node (lf 17248821441) (lf 1153029269094957112) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 13221798021) (lf 3375437) (lf 13221798021) (lf 13221798021)) (node (lf 128104984289447) (lf 123155772080156) (lf 128104984289447) (lf 128104984289447)) (node (lf 97926681115943859833552900) (lf 138001863180320) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7315693605) (lf 882802293920530452) (lf 7315693605) (lf 7315693605))) (node (node (lf 1171471) (lf 918841536031588368) (lf 1171471) (lf 1171471)) (node (lf 8781442908838841073806) (lf 8264961094718503436332) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1679437) (lf 1130533262130511942) (lf 1679437) (lf 1679437)) (node (lf 1067481769849749676) (lf 140749836845088) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 954862087519248516) (lf 954873085252239432) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 65424767508519) (lf 109963242962996) (lf 65424767508519) (lf 65424767508519)) (node (lf 14295916691) (lf 101158828113928) (lf 14295916691) (lf 14295916691)) (node (lf 17114783975) (lf 1107982276497424422) (lf 17114783975) (lf 17114783975))) (node (node (lf 1351843) (lf 8265006115321614434320) (lf 1351843) (lf 1351843)) (node (lf 2056371) (lf 123159664394326) (lf 2056371) (lf 2056371)) (node (lf 1126021967398977738) (lf 1099005860212703240) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 3211535) (lf 8707755023276515573828) (lf 3211535) (lf 3211535)))) (node (node (node (lf 13355901063) (lf 3375457) (lf 13355901063) (lf 13355901063)) (node (lf 15772000427) (lf 9371729708147047514152) (lf 15772000427) (lf 15772000427)) (node (lf 5839069255) (lf 1130511269615927332) (lf 5839069255) (lf 5839069255)) (node (lf 7449944167) (lf 96767089836054) (lf 7449944167) (lf 7449944167))) (node (node (lf 18143082831881) (lf 10469531676) (lf 18143082831881) (lf 18143082831881)) (node (lf 797232803100295312) (lf 117659287601196) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 114912724033677) (lf 140754334580840) (lf 114912724033677) (lf 114912724033677)) (node (lf 139654017663206) (lf 1071971067906097184) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 466967) (lf 1008922877850550356) (lf 466967) (lf 466967)) (node (lf 100617327796375) (lf 7822320307239519846454) (lf 100617327796375) (lf 100617327796375)) (node (lf 990909030104334484) (lf 1062939679260966920) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 17248985273) (lf 8781713119864653971494) (lf 17248985273) (lf 17248985273))) (node (node (lf 125906229469349) (lf 6346436651858344083484) (lf 125906229469349) (lf 125906229469349)) (node (lf 864795044384964764) (lf 138002668584968) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 6510338135) (lf 747674506507845644) (lf 6510338135) (lf 6510338135)) (node (lf 3260709) (lf 1153049061244076102) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1138821) (lf 3375413) (lf 1138821) (lf 1138821)) (node (lf 96218610196615) (lf 7084360458003596869660) (lf 96218610196615) (lf 96218610196615)) (node (lf 1441187619047702584) (lf 1130534357884059662) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1153045214564942032) (lf 8707908114877520871436) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 24740957921293) (lf 3457393) (lf 24740957921293) (lf 24740957921293)) (node (lf 130304007577741) (lf 7822338313941447966760) (lf 130304007577741) (lf 130304007577741)) (node (lf 5436416069) (lf 138001998282822) (lf 5436416069) (lf 5436416069)) (node (lf 7047028777) (lf 1044925280483049504) (lf 7047028777) (lf 7047028777))) (node (node (lf 1543675923) (lf 963877534184423468) (lf 1543675923) (lf 1543675923)) (node (lf 64325255864357) (lf 7822320302841473335342) (lf 64325255864357) (lf 64325255864357)) (node (lf 12322920488879407022094) (lf 828740400519954440) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 16577880243) (lf 8560036937906308562980) (lf 16577880243) (lf 16577880243))) (node (node (lf 103914386137229) (lf 8264843985735028801552) (lf 103914386137229) (lf 103914386137229)) (node (lf 106115288719541) (lf 116561118134336) (lf 106115288719541) (lf 106115288719541)) (node (lf 6510272597) (lf 134152230699016) (lf 6510272597) (lf 6510272597)) (node (lf 14093884496544365527102) (lf 140751448440912) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 2483101701) (lf 3506497) (lf 2483101701) (lf 2483101701)) (node (lf 57728185999399) (lf 105563585773596) (lf 57728185999399) (lf 57728185999399)) (node (lf 565315) (lf 1130493676490096662) (lf 565315) (lf 565315)) (node (lf 1990891) (lf 882786895388737556) (lf 1990891) (lf 1990891))) (node (node (lf 112710479126669) (lf 3219847) (lf 112710479126669) (lf 112710479126669)) (node (lf 97318524510351) (lf 95669054717996) (lf 97318524510351) (lf 97318524510351)) (node (lf 1044949476249747652) (lf 1130534360702631992) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 9224444023324234301610) (lf 129754184122400) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 99516339626131) (lf 12215148598) (lf 99516339626131) (lf 99516339626131)) (node (lf 134702591025301) (lf 7084369478396991160372) (lf 134702591025301) (lf 134702591025301)) (node (lf 6510223377) (lf 82465519747080) (lf 6510223377) (lf 6510223377)) (node (lf 1103514964915290292) (lf 8707745998485074772004) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 6509830173) (lf 95667175669776) (lf 6509830173) (lf 6509830173)) (node (lf 516123) (lf 117661166649416) (lf 516123) (lf 516123)) (node (lf 778267) (lf 936857579513495560) (lf 778267) (lf 778267)) (node (lf 3219847) (lf 8560226100085774745656) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1543577607) (lf 3359055) (lf 1543577607) (lf 1543577607)) (node (lf 128105521160357) (lf 7084324435803647606824) (lf 128105521160357) (lf 128105521160357)) (node (lf 125908377215173) (lf 138004547862560) (lf 125908377215173) (lf 125908377215173)) (node (lf 15906709733) (lf 7674674278363839266836) (lf 15906709733) (lf 15906709733))) (node (node (lf 9961448974183116652550) (lf 13087408144) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 97318524526761) (lf 7896071249239915102252) (lf 97318524526761) (lf 97318524526761)) (node (lf 59928551661581) (lf 140750776918086) (lf 59928551661581) (lf 59928551661581)) (node (lf 1957999) (lf 1062957271447273504) (lf 1957999) (lf 1957999))) (node (node (lf 14429642899) (lf 13423370312) (lf 14429642899) (lf 14429642899)) (node (lf 93696104730989123407855654) (lf 7896161325630509187124) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1744981) (lf 127550328406024) (lf 1744981) (lf 1744981)) (node (lf 16577781943) (lf 8560118003799113007142) (lf 16577781943) (lf 16577781943))) (node (node (lf 1351717) (lf 109960827043856) (lf 1351717) (lf 1351717)) (node (lf 4362575925) (lf 137998104625160) (lf 4362575925) (lf 4362575925)) (node (lf 6510321693) (lf 1108015258624950280) (lf 6510321693) (lf 6510321693)) (node (lf 3490065) (lf 1153030369411907652) (lf 3490065) (lf 3490065)))) (node (node (node (lf 2751602697) (lf 3514795) (lf 2751602697) (lf 2751602697)) (node (lf 8633859947400709554314) (lf 7822230227550390878248) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 127007083520135) (lf 1130538757407031332) (lf 127007083520135) (lf 127007083520135)) (node (lf 7986798663) (lf 1107967979624333334) (lf 7986798663) (lf 7986798663))) (node (node (lf 44531361882121) (lf 810740302842593320) (lf 44531361882121) (lf 44531361882121)) (node (lf 1466419) (lf 139649520484396) (lf 1466419) (lf 1466419)) (node (lf 121509793800333) (lf 1130537662727225452) (lf 121509793800333) (lf 121509793800333)) (node (lf 139654017630382) (lf 1062977062656868384) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 3825377289) (lf 14362632278) (lf 3825377289) (lf 3825377289)) (node (lf 7010591510958326464662) (lf 112162400469046) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1098999269653250196) (lf 96768163627016) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 1153056760913526968) (lf 936849889374634040) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 6641602578041397330052) (lf 7527028272577902870556) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8523358271) (lf 138005084798984) (lf 8523358271) (lf 8523358271)) (node (lf 8523604055) (lf 936825693675978764) (lf 8523604055) (lf 8523604055)) (node (lf 3211559) (lf 1153052359779008582) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1138823) (lf 3408183) (lf 1138823) (lf 1138823)) (node (lf 100617059360903) (lf 8264952078723155656732) (lf 100617059360903) (lf 100617059360903)) (node (lf 1441187618913452064) (lf 96766955577364) (lf 1441187618913452064) (lf 1441187618913452064)) (node (lf 942183) (lf 828740400520101902) (lf 942183) (lf 942183))) (node (node (lf 42334217805837) (lf 3178869) (lf 42334217805837) (lf 42334217805837)) (node (lf 8707655931444491223180) (lf 8265096200508301541416) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 4899512329) (lf 129754184245356) (lf 4899512329) (lf 4899512329)) (node (lf 15638241481) (lf 96768163627040) (lf 15638241481) (lf 15638241481))) (node (node (lf 12013707411) (lf 1144008874291871788) (lf 12013707411) (lf 12013707411)) (node (lf 93089501971846011145191444) (lf 8265060175009817395246) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 6510223437) (lf 81366008102920) (lf 6510223437) (lf 6510223437)) (node (lf 64329148440629) (lf 828759099465728036) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 120958896808084) (lf 6715371526736136437776) (lf 120958896808084) (lf 120958896808084)) (node (lf 12953526455) (lf 9371909865326282195008) (lf 12953526455) (lf 12953526455)) (node (lf 794711) (lf 936849882931986440) (lf 794711) (lf 794711)) (node (lf 9445881521099734106334) (lf 1071986465498316908) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 2483200005) (lf 3195205) (lf 2483200005) (lf 2483200005)) (node (lf 57727112224777) (lf 9371846795140289593372) (lf 57727112224777) (lf 57727112224777)) (node (lf 1614019) (lf 137999715434528) (lf 1614019) (lf 1614019)) (node (lf 8929278100447367282850) (lf 1071938082556870676) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 112711552835717) (lf 3408255) (lf 112711552835717) (lf 112711552835717)) (node (lf 131403519221927) (lf 7822230229749414133804) (lf 131403519221927) (lf 131403519221927)) (node (lf 1663051) (lf 1130517868833275972) (lf 1663051) (lf 1663051)) (node (lf 7315693645) (lf 17181311008) (lf 7315693645) (lf 7315693645))) (node (node (lf 117108525670533) (lf 1008913531800387648) (lf 117108525670533) (lf 117108525670533)) (node (lf 9002857885867424759972) (lf 8264961099116549947444) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 123709085524113) (lf 891795194289242120) (lf 123709085524113) (lf 123709085524113)) (node (lf 65427854778423) (lf 1153049058962374692) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 4362346513) (lf 8264952072126085890064) (lf 4362346513) (lf 4362346513)) (node (lf 1564861) (lf 116561923440716) (lf 1564861) (lf 1564861)) (node (lf 1810635) (lf 1098987168514752520) (lf 1810635) (lf 1810635)) (node (lf 3482023) (lf 1153035866164822072) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4764852231) (lf 3539279) (lf 4764852231) (lf 4764852231)) (node (lf 1044936279962468516) (lf 8264916056523206393896) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 117111747289221) (lf 135248185573408) (lf 117111747289221) (lf 117111747289221)) (node (lf 16443613413) (lf 7674728321559367811092) (lf 16443613413) (lf 16443613413))) (node (node (lf 96216999387271) (lf 810737553593761820) (lf 96216999387271) (lf 96216999387271)) (node (lf 97318524493969) (lf 9371846803936382615596) (lf 97318524493969) (lf 97318524493969)) (node (lf 100344827939109294114947084) (lf 1071971067906097179) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 8523735087) (lf 140750642249760) (lf 8523735087) (lf 8523735087))) (node (node (lf 963870385950048390) (lf 963882476215304259) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 93696104730988573316399126) (lf 117659824472116) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 64327135043605) (lf 135247849324552) (lf 64327135043605) (lf 64327135043605)) (node (lf 9372058511608756486326) (lf 1153022670817132582) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 88255274414894044227608610) (lf 9371864802941729341456) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 4094074909) (lf 16844587016) (lf 4094074909) (lf 4094074909)) (node (lf 15101305045) (lf 140753863868424) (lf 15101305045) (lf 15101305045)) (node (lf 3424537) (lf 1153049061109858372) (lf 3424537) (lf 3424537)))) (node (node (node (lf 79791760605864921497911300) (lf 3260771) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 59926403915789) (lf 7084369471799921393704) (lf 59926403915789) (lf 59926403915789)) (node (lf 8486466154191170060422) (lf 1130504672680280102) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16577798375) (lf 7674674279463350894614) (lf 16577798375) (lf 16577798375))) (node (node (lf 10035389073414974177288) (lf 900812289283219496) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 7717969971) (lf 98967723868206) (lf 7717969971) (lf 7717969971)) (node (lf 8707800064226900869260) (lf 140754334629998) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7449944145) (lf 1071986461069115424) (lf 7449944145) (lf 7449944145))) (node (node (lf 270345) (lf 15033172003) (lf 270345) (lf 270345)) (node (lf 9076653869361651826838) (lf 123157516910646) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 7986667543) (lf 1044926379994693640) (lf 7986667543) (lf 7986667543)) (node (lf 140753864818872) (lf 140749837828152) (lf 140753864818872) (lf 140753864818872))) (node (node (lf 8412526040113556504708) (lf 6641602571436743295004) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12953575607) (lf 138000521592844) (lf 12953575607) (lf 12953575607)) (node (lf 1843423) (lf 140746883858444) (lf 1843423) (lf 1843423)) (node (lf 3457321) (lf 1153052360450097232) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 1204363) (lf 3391803) (lf 1204363) (lf 1204363)) (node (lf 8486285992611741450374) (lf 7896026204447548293148) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 141300197728433) (lf 1130512368053829652) (lf 141300197728433) (lf 141300197728433)) (node (lf 1925349) (lf 140747018076174) (lf 1925349) (lf 1925349))) (node (node (lf 112709673787531) (lf 3309941) (lf 112709673787531) (lf 112709673787531)) (node (lf 1433647) (lf 117659019165736) (lf 1433647) (lf 1433647)) (node (lf 57729796874249) (lf 138005085290612) (lf 57729796874249) (lf 57729796874249)) (node (lf 1925227) (lf 1071947978161569824) (lf 1925227) (lf 1925227))) (node (node (lf 945853788350218387) (lf 11677491246) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 101716973740181) (lf 8265096203806836424750) (lf 101716973740181) (lf 101716973740181)) (node (lf 5436416017) (lf 828743699054886920) (lf 5436416017) (lf 5436416017)) (node (lf 13724904574675183108148) (lf 140749300858916) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 14966513807) (lf 92368640737296) (lf 14966513807) (lf 14966513807)) (node (lf 12416622761) (lf 7822338331533634011208) (lf 12416622761) (lf 12416622761)) (node (lf 696393) (lf 1098979471933243400) (lf 696393) (lf 696393)) (node (lf 9408965512754617893054) (lf 7305793459875714990136) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 11074117765) (lf 3162439) (lf 11074117765) (lf 11074117765)) (node (lf 97318121824421) (lf 116558702215196) (lf 97318121824421) (lf 97318121824421)) (node (lf 1613893) (lf 16845766688) (lf 1613893) (lf 1613893)) (node (lf 7047258181) (lf 792723704303091732) (lf 7047258181) (lf 7047258181))) (node (node (lf 7527046280383705464964) (lf 3539327) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 131403384971407) (lf 9371756731943835041836) (lf 131403384971407) (lf 131403384971407)) (node (lf 15772262603) (lf 1130538759554515012) (lf 15772262603) (lf 15772262603)) (node (lf 130307900154029) (lf 1062950674377408544) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 954848892909928580) (lf 1144019869408149568) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 9002857885867424645268) (lf 8265006135112823734324) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 123159329702032) (lf 140747554865160) (lf 123159329702032) (lf 123159329702032)) (node (lf 13798732086115580952630) (lf 828759099599945766) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 303139) (lf 8264961079325340647440) (lf 303139) (lf 303139)) (node (lf 1564851) (lf 139651667968076) (lf 1564851) (lf 1564851)) (node (lf 2056415) (lf 1071971067906097160) (lf 2056415) (lf 2056415)) (node (lf 3211529) (lf 1153052358839484472) (lf 3211529) (lf 3211529)))) (node (node (node (lf 10134610055) (lf 3473755) (lf 10134610055) (lf 10134610055)) (node (lf 3154485291) (lf 7084333443002902364200) (lf 3154485291) (lf 3154485291)) (node (lf 8412634141899923931268) (lf 17181925408) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16443547813) (lf 8707908119275567382548) (lf 16443547813) (lf 16443547813))) (node (node (lf 783705509597364358) (lf 954870333855924252) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 106114751766673) (lf 8265096202707324796972) (lf 106114751766673) (lf 106114751766673)) (node (lf 112713566560397) (lf 1130533264412213352) (lf 112713566560397) (lf 112713566560397)) (node (lf 69826438291503) (lf 1107994367903711264) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 3825475607) (lf 1144026463994478659) (lf 3825475607) (lf 3825475607)) (node (lf 105015777091751) (lf 139650057355316) (lf 105015777091751) (lf 105015777091751)) (node (lf 121510330671253) (lf 828752495148040200) (lf 121510330671253) (lf 121510330671253)) (node (lf 17249001705) (lf 8560226090190170095654) (lf 17249001705) (lf 17249001705))) (node (node (lf 99517413531813) (lf 117657408552976) (lf 99517413531813) (lf 99517413531813)) (node (lf 12953559197) (lf 16845766664) (lf 12953559197) (lf 12953559197)) (node (lf 14832803997) (lf 6789068428839538032652) (lf 14832803997) (lf 14832803997)) (node (lf 3473693) (lf 8707800060372300988486) (lf 3473693) (lf 3473693)))) (node (node (node (lf 13624254603) (lf 3211625) (lf 13624254603) (lf 13624254603)) (node (lf 97318390292645) (lf 8265006128515753967656) (lf 97318390292645) (lf 97318390292645)) (node (lf 4899528773) (lf 1130531060959739942) (lf 4899528773) (lf 4899528773)) (node (lf 16040911047) (lf 8707754997987748134934) (lf 16040911047) (lf 16040911047))) (node (node (lf 97316511015053) (lf 954870334661230632) (lf 97316511015053) (lf 97316511015053)) (node (lf 16308936883) (lf 8264961095818015064110) (lf 16308936883) (lf 16308936883)) (node (lf 7449747527) (lf 666609712007053320) (lf 7449747527) (lf 7449747527)) (node (lf 202317522337872) (lf 1108016358136594464) (lf 202317522337872) (lf 202317522337872))) (node (node (lf 237595) (lf 17046986878) (lf 237595) (lf 237595)) (node (lf 3825655861) (lf 8265042170506912530496) (lf 3825655861) (lf 3825655861)) (node (lf 135804653068487) (lf 140748628738056) (lf 135804653068487) (lf 135804653068487)) (node (lf 1007723) (lf 1071964475265761348) (lf 1007723) (lf 1007723))) (node (node (lf 30239724199943) (lf 6715398554930970476572) (lf 30239724199943) (lf 30239724199943)) (node (lf 12819292335) (lf 1130531059214909452) (lf 12819292335) (lf 12819292335)) (node (lf 1843297) (lf 936845488912203788) (lf 1843297) (lf 1843297)) (node (lf 3506477) (lf 1153051262549065832) (lf 3506477) (lf 3506477)))))) (node (node (node (node (node (lf 548875) (lf 3457327) (lf 548875) (lf 548875)) (node (lf 88859811120682653817520134) (lf 95667980976156) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 2089151) (lf 1130511268139532302) (lf 2089151) (lf 2089151)) (node (lf 1153045214564942032) (lf 8781478918390379118604) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 15944059559947) (lf 3244397) (lf 15944059559947) (lf 15944059559947)) (node (lf 130304007577765) (lf 7896107275837910876200) (lf 130304007577765) (lf 130304007577765)) (node (lf 7047028807) (lf 138001058758712) (lf 7047028807) (lf 7047028807)) (node (lf 9076870068535266164902) (lf 96768029392928) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 114358941237388) (lf 1144006675268616232) (lf 114358941237388) (lf 114358941237388)) (node (lf 29140480991253) (lf 8265006131814288850990) (lf 29140480991253) (lf 29140480991253)) (node (lf 12322848423588385046542) (lf 1062926485121237000) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 16443662547) (lf 792724804888477732) (lf 16443662547) (lf 16443662547))) (node (node (lf 85837127663781805736280084) (lf 7084252365015470014480) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 4362543157) (lf 112163071557696) (lf 4362543157) (lf 4362543157)) (node (lf 1108007568553951382) (lf 127555160834056) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 14093884496544902529118) (lf 140750777352262) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 7158066364012550996100) (lf 3408193) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 22542605918217) (lf 7822284264148849655836) (lf 22542605918217) (lf 22542605918217)) (node (lf 1153027620231151792) (lf 1130537656821645332) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1990887) (lf 747678904554356756) (lf 1990887) (lf 1990887))) (node (node (lf 95117487743109) (lf 3342711) (lf 95117487743109) (lf 95117487743109)) (node (lf 11142328850567594852366) (lf 7822203208151649861676) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 128107132035269) (lf 1130517868027969592) (lf 128107132035269) (lf 128107132035269)) (node (lf 15906726059) (lf 108863462883360) (lf 15906726059) (lf 15906726059))) (node (node (lf 5704491029) (lf 864791194952532022) (lf 5704491029) (lf 5704491029)) (node (lf 103916265447573) (lf 123156980039726) (lf 103916265447573) (lf 103916265447573)) (node (lf 6510223437) (lf 1062930883167813640) (lf 6510223437) (lf 6510223437)) (node (lf 16443547829) (lf 9002839860469435924516) (lf 16443547829) (lf 16443547829))) (node (node (lf 122058542596238) (lf 9371720687753653223440) (lf 122058542596238) (lf 122058542596238)) (node (lf 499755) (lf 116561655005256) (lf 499755) (lf 499755)) (node (lf 761931) (lf 1062957271447273480) (lf 761931) (lf 761931)) (node (lf 141304291655872) (lf 8560181064089500958776) (lf 141304291655872) (lf 141304291655872)))) (node (node (node (lf 882795696851353733) (lf 3391821) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 128105521160359) (lf 139648446742556) (lf 128105521160359) (lf 128105521160359)) (node (lf 117111747322053) (lf 138001997414432) (lf 117111747322053) (lf 117111747322053)) (node (lf 7852564549) (lf 1044931880506163220) (lf 7852564549) (lf 7852564549))) (node (node (lf 3154255887) (lf 1008913528579162128) (lf 3154255887) (lf 3154255887)) (node (lf 8781505959783715651726) (lf 100067101294636) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 59928820162629) (lf 1130534361642156102) (lf 59928820162629) (lf 59928820162629)) (node (lf 130307833036972) (lf 891820483057057824) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 1237015) (lf 963880284506996808) (lf 1237015) (lf 1237015)) (node (lf 65424633258023) (lf 9371846808334429126708) (lf 65424633258023) (lf 65424633258023)) (node (lf 16309215443) (lf 107756703186952) (lf 16309215443) (lf 16309215443)) (node (lf 17114783959) (lf 140749300875302) (lf 17114783959) (lf 17114783959))) (node (node (lf 1368227) (lf 105562780467216) (lf 1368227) (lf 1368227)) (node (lf 2056363) (lf 139652339056726) (lf 2056363) (lf 2056363)) (node (lf 1810525) (lf 140753058463752) (lf 1810525) (lf 1810525)) (node (lf 3375377) (lf 8781541999571487998020) (lf 3375377) (lf 3375377)))) (node (node (node (lf 13356032135) (lf 3408225) (lf 13356032135) (lf 13356032135)) (node (lf 11745452171) (lf 6715425583125804515368) (lf 11745452171) (lf 11745452171)) (node (lf 98531217821732469624815622) (lf 1130512369127571492) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7986815079) (lf 828744798566613014) (lf 7986815079) (lf 7986815079))) (node (node (lf 44531361898505) (lf 13087506460) (lf 44531361898505) (lf 44531361898505)) (node (lf 864788446912544912) (lf 9371909854331165917228) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 130306960662733) (lf 1130534364192292972) (lf 130306960662733) (lf 130306960662733)) (node (lf 1144045712696983726) (lf 1098992666072973344) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 2214764553) (lf 14228414548) (lf 2214764553) (lf 2214764553)) (node (lf 135801968418967) (lf 7896107283534492270646) (lf 135801968418967) (lf 135801968418967)) (node (lf 1098999269653364884) (lf 1071946878649925640) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16443580601) (lf 1153051258119880742) (lf 16443580601) (lf 16443580601))) (node (node (lf 125905424130181) (lf 6641584557038233780252) (lf 125905424130181) (lf 125905424130181)) (node (lf 1564735) (lf 138004279394312) (lf 1564735) (lf 1564735)) (node (lf 794719) (lf 96766418747404) (lf 794719) (lf 794719)) (node (lf 3309861) (lf 8781713137456840015942) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1204357) (lf 3391797) (lf 1204357) (lf 1204357)) (node (lf 127005338443943) (lf 7379508363183486566428) (lf 127005338443943) (lf 127005338443943)) (node (lf 11806208975238779568160) (lf 140754333843470) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 140752589668560) (lf 8781713105571002810380) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 42333143965709) (lf 3482023) (lf 42333143965709) (lf 42333143965709)) (node (lf 130303739076749) (lf 8265060171711282511912) (lf 130303739076749) (lf 130303739076749)) (node (lf 57729796874309) (lf 114361021456464) (lf 57729796874309) (lf 57729796874309)) (node (lf 13282128667113555558440) (lf 1071946878649925664) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 3422724115) (lf 11544059948) (lf 3422724115) (lf 3422724115)) (node (lf 64325255864341) (lf 7896107279136445759534) (lf 64325255864341) (lf 64325255864341)) (node (lf 12322920488879004368910) (lf 1062927584632881160) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 16309182643) (lf 8707610890496253411364) (lf 16309182643) (lf 16309182643))) (node (node (lf 121508719730837) (lf 85771570872336) (lf 121508719730837) (lf 121508719730837)) (node (lf 101717107974313) (lf 9371900858127027437632) (lf 101717107974313) (lf 101717107974313)) (node (lf 5839167561) (lf 17181310984) (lf 5839167561) (lf 5839167561)) (node (lf 115457101795695841518534718) (lf 1062977067220303976) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 4630585349) (lf 3522881) (lf 4630585349) (lf 4630585349)) (node (lf 57727112241161) (lf 9371810766343270563868) (lf 57727112241161) (lf 57727112241161)) (node (lf 581699) (lf 1130504671606538262) (lf 581699) (lf 581699)) (node (lf 1925315) (lf 936830091722489876) (lf 1925315) (lf 1925315))) (node (node (lf 112711552868493) (lf 3416479) (lf 112711552868493) (lf 112711552868493)) (node (lf 131403519221931) (lf 9371729710346070769708) (lf 131403519221931) (lf 131403519221931)) (node (lf 127556839325892) (lf 1130537659237564472) (lf 127556839325892) (lf 127556839325892)) (node (lf 1941613) (lf 130853695766560) (lf 1941613) (lf 1941613))) (node (node (lf 117108525670547) (lf 12214362166) (lf 117108525670547) (lf 117108525670547)) (node (lf 103915996881045) (lf 7379517383576880857140) (lf 103915996881045) (lf 103915996881045)) (node (lf 123709085556937) (lf 747680004065902600) (lf 123709085556937) (lf 123709085556937)) (node (lf 2023543) (lf 1153029267752779812) (lf 2023543) (lf 2023543))) (node (node (lf 35736342732817) (lf 9371729694952907980816) (lf 35736342732817) (lf 35736342732817)) (node (lf 1007679) (lf 9371909869724328706120) (lf 1007679) (lf 1007679)) (node (lf 104576584825608356753915930) (lf 1044943972181000200) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3293443) (lf 8707800052675719594040) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2617319431) (lf 3408207) (lf 2617319431) (lf 2617319431)) (node (lf 128105521225897) (lf 7379472340983537303592) (lf 128105521225897) (lf 128105521225897)) (node (lf 117111478853765) (lf 138004682096672) (lf 117111478853765) (lf 117111478853765)) (node (lf 16443580645) (lf 8707691946493453205524) (lf 16443580645) (lf 16443580645))) (node (node (lf 9731956875) (lf 1143993478645571600) (lf 9731956875) (lf 9731956875)) (node (lf 106114751783085) (lf 105564659515436) (lf 106114751783085) (lf 106114751783085)) (node (lf 100344827939109294114947140) (lf 140754334302278) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8523735147) (lf 1071964470836232224) (lf 8523735147) (lf 8523735147))) (node (node (lf 12282159239) (lf 1144024269602144328) (lf 12282159239) (lf 12282159239)) (node (lf 93696104730989123407855638) (lf 8265096207105371308084) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 7852433477) (lf 129749620097032) (lf 7852433477) (lf 7852433477)) (node (lf 16577650871) (lf 8707691956389057855526) (lf 16577650871) (lf 16577650871))) (node (node (lf 29140078370853) (lf 7822338300747308433424) (lf 29140078370853) (lf 29140078370853)) (node (lf 4362575917) (lf 137998238859272) (lf 4362575917) (lf 4362575917)) (node (lf 6241820749) (lf 140753326931976) (lf 6241820749) (lf 6241820749)) (node (lf 3522833) (lf 8560226106682844512324) (lf 3522833) (lf 3522833)))) (node (node (node (lf 4899086345) (lf 3539297) (lf 4899086345) (lf 4899086345)) (node (lf 1417261) (lf 7896017203845363302440) (lf 1417261) (lf 1417261)) (node (lf 1035945575462789314) (lf 140754334023716) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7986798631) (lf 140747554947094) (lf 7986798631) (lf 7986798631))) (node (node (lf 44532435656717) (lf 819747502097350696) (lf 44532435656717) (lf 44532435656717)) (node (lf 3691421747) (lf 6715425586424339398702) (lf 3691421747) (lf 3691421747)) (node (lf 130305886822541) (lf 1130537662861443182) (lf 130305886822541) (lf 130305886822541)) (node (lf 1144045712696983726) (lf 1071984262045827104) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 172041) (lf 14362001475) (lf 172041) (lf 172041)) (node (lf 9076653869361651925158) (lf 9371864823832450269238) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1761367) (lf 828753594659684360) (lf 1761367) (lf 1761367)) (node (lf 140753999134904) (lf 1044936280431722552) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 8412526040113757855906) (lf 7822176177757792567324) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 4228309039) (lf 138005219033096) (lf 4228309039) (lf 4228309039)) (node (lf 1040479) (lf 1062926485121400844) (lf 1040479) (lf 1040479)) (node (lf 3260711) (lf 8707908152260916215888) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1204359) (lf 3424567) (lf 1204359) (lf 1204359)) (node (lf 127005875364007) (lf 98966515908636) (lf 127005875364007) (lf 127005875364007)) (node (lf 141300197744817) (lf 96766956363796) (lf 141300197744817) (lf 141300197744817)) (node (lf 942187) (lf 936826793187606542) (lf 942187) (lf 942187))) (node (node (lf 81000834017446539126980612) (lf 3195253) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8707709976289488486540) (lf 116559507521576) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 57729259970569) (lf 138004548419692) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638241449) (lf 828753594659684384) (lf 15638241449) (lf 15638241449))) (node (node (lf 14161191059) (lf 864786796906020910) (lf 14161191059) (lf 14161191059)) (node (lf 93091568025198314593337380) (lf 112161863598126) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 663629) (lf 738671705165299720) (lf 663629) (lf 663629)) (node (lf 1675403390463279188) (lf 1044931881579905060) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 120958896808076) (lf 7379454313390888255504) (lf 120958896808076) (lf 120958896808076)) (node (lf 12416639145) (lf 123158187999296) (lf 12416639145) (lf 12416639145)) (node (lf 712777) (lf 1044936275599491080) (lf 712777) (lf 712777)) (node (lf 9445881521099734106302) (lf 140753327489132) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 4630683653) (lf 3227973) (lf 4630683653) (lf 4630683653)) (node (lf 57728185999369) (lf 7822338307344378200092) (lf 57728185999369) (lf 57728185999369)) (node (lf 1630403) (lf 137999849668640) (lf 1630403) (lf 1630403)) (node (lf 1876069) (lf 1098959680723746836) (lf 1876069) (lf 1876069))) (node (node (lf 112711552966797) (lf 3441023) (lf 112711552966797) (lf 112711552966797)) (node (lf 131404458762415) (lf 7896017206044386557996) (lf 131404458762415) (lf 131404458762415)) (node (lf 630859) (lf 1130531062973005892) (lf 630859) (lf 630859)) (node (lf 7315693613) (lf 891813885987192864) (lf 7315693613) (lf 7315693613))) (node (node (lf 117110136348821) (lf 12886237248) (lf 117110136348821) (lf 117110136348821)) (node (lf 9002857885867424759956) (lf 100067638165556) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 123159329734856) (lf 936831191234035720) (lf 123159329734856) (lf 123159329734856)) (node (lf 13798732086116386390102) (lf 1153051257985663012) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 6509830161) (lf 98965710602256) (lf 6509830161) (lf 6509830161)) (node (lf 1548467) (lf 8265105227498765598796) (lf 1548467) (lf 1548467)) (node (lf 2056413) (lf 140750776483848) (lf 2056413) (lf 2056413)) (node (lf 3514795) (lf 8707908139066776682552) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2617434119) (lf 3211609) (lf 2617434119) (lf 2617434119)) (node (lf 1044936280432255142) (lf 94569274638376) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 125907840311429) (lf 138005219033120) (lf 125907840311429) (lf 125907840311429)) (node (lf 15906676933) (lf 7674737328758622568468) (lf 15906676933) (lf 15906676933))) (node (node (lf 11745239183) (lf 864780749122306076) (lf 11745239183) (lf 11745239183)) (node (lf 106114751783057) (lf 7822338316140471222316) (lf 106114751783057) (lf 106114751783057)) (node (lf 100344827939109294114897932) (lf 1130534362313244752) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 909359) (lf 936857579513495584) (lf 909359) (lf 909359))) (node (node (lf 1543675913) (lf 13691543628) (lf 1543675913) (lf 1543675913)) (node (lf 101717107957927) (lf 9371909858729212428340) (lf 101717107957927) (lf 101717107957927)) (node (lf 134704470319301) (lf 17180131336) (lf 134704470319301) (lf 134704470319301)) (node (lf 17249001717) (lf 7305793449980110340134) (lf 17249001717) (lf 17249001717))) (node (node (lf 88255274378863047984037892) (lf 8265096187314162008080) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4094009373) (lf 137999715434504) (lf 4094009373) (lf 4094009373)) (node (lf 15101305037) (lf 8707502790911056789516) (lf 15101305037) (lf 15101305037)) (node (lf 3375389) (lf 9003074065242245660740) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1138699) (lf 3309923) (lf 1138699) (lf 1138699)) (node (lf 11068316684945203691532) (lf 7379517376979811090472) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 1035945575395639430) (lf 1130511269750145062) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15638257863) (lf 8781478923887937257494) (lf 15638257863) (lf 15638257863))) (node (node (lf 10035389081661512728588) (lf 918826693899681832) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 92487031301390908245950482) (lf 7527091332868290822190) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 8707854109071898132620) (lf 1130538762775740532) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7315726417) (lf 1108015258624950304) (lf 7315726417) (lf 7315726417))) (node (node (lf 466977) (lf 15033720928) (lf 466977) (lf 466977)) (node (lf 9076653868811560468630) (lf 9371954895824997842998) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 65426781003847) (lf 1062940778772611080) (lf 65426781003847) (lf 65426781003847)) (node (lf 2056315) (lf 891820490170613828) (lf 2056315) (lf 2056315))) (node (node (lf 1368103) (lf 6715389547731715719196) (lf 1368103) (lf 1368103)) (node (lf 12953575599) (lf 1130504670935449612) (lf 12953575599) (lf 12953575599)) (node (lf 17114587351) (lf 6789149493632830849036) (lf 17114587351) (lf 17114587351)) (node (lf 3375405) (lf 1153055658985029712) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 1335435) (lf 3506491) (lf 1335435) (lf 1335435)) (node (lf 8486322021408760414342) (lf 8264961085922410414108) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 141300197695665) (lf 1130517865612050452) (lf 141300197695665) (lf 141300197695665)) (node (lf 1990885) (lf 828759097989333006) (lf 1990885) (lf 1990885))) (node (node (lf 95118293049483) (lf 3162487) (lf 95118293049483) (lf 95118293049483)) (node (lf 61026049777679) (lf 123156577386536) (lf 61026049777679) (lf 61026049777679)) (node (lf 7047028745) (lf 138005219508342) (lf 7047028745) (lf 7047028745)) (node (lf 7449976939) (lf 1107976775717404704) (lf 7449976939) (lf 7449976939))) (node (node (lf 1220629) (lf 13087653934) (lf 1220629) (lf 1220629)) (node (lf 134702591025331) (lf 116559910174766) (lf 134702591025331) (lf 134702591025331)) (node (lf 794705) (lf 882786895388639240) (lf 794705) (lf 794705)) (node (lf 1675403389523623988) (lf 7231952429390097743908) (lf 1675403389523623988) (lf 1675403389523623988))) (node (node (lf 12751913102) (lf 9371702673355143708688) (lf 12751913102) (lf 12751913102)) (node (lf 12953526441) (lf 112163608428616) (lf 12953526441) (lf 12953526441)) (node (lf 794697) (lf 140749836845064) (lf 794697) (lf 794697)) (node (lf 17249067233) (lf 7674728341350577111096) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 13221601413) (lf 3211591) (lf 13221601413) (lf 13221601413)) (node (lf 101716168335525) (lf 9371900838335818137628) (lf 101716168335525) (lf 101716168335525)) (node (lf 46734412161093) (lf 101158828113947) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047258149) (lf 792724803814735892) (lf 7047258149) (lf 7047258149))) (node (node (lf 7527046286980976582794) (lf 864780748316999696) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 131403384938639) (lf 7084369473998944649260) (lf 131403384938639) (lf 131403384938639)) (node (lf 13758980235) (lf 140754334285892) (lf 13758980235) (lf 13758980235)) (node (lf 130307497500845) (lf 1071957873766367264) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 954862087519248530) (lf 1144019866924638272) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1499191) (lf 105565196386356) (lf 1499191) (lf 1499191)) (node (lf 5839167571) (lf 90162369658888) (lf 5839167571) (lf 5839167571)) (node (lf 17114783987) (lf 1044931881714122790) (lf 17114783987) (lf 17114783987))) (node (node (lf 319523) (lf 100065222246416) (lf 319523) (lf 319523)) (node (lf 1564843) (lf 117661971955796) (lf 1564843) (lf 1564843)) (node (lf 1728715) (lf 140751447654408) (lf 1728715) (lf 1728715)) (node (lf 3293449) (lf 1153055657374416952) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11208351879) (lf 3490139) (lf 11208351879) (lf 11208351879)) (node (lf 7181033515) (lf 7379481348182792060968) (lf 7181033515) (lf 7181033515)) (node (lf 8412670170696942895236) (lf 1130494776941264932) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15369543845) (lf 8781695095570539806740) (lf 15369543845) (lf 15369543845))) (node (node (lf 1187857) (lf 1008895937198424092) (lf 1187857) (lf 1187857)) (node (lf 106114751733905) (lf 116559775957036) (lf 106114751733905) (lf 106114751733905)) (node (lf 130305886871693) (lf 1130534363923857512) (lf 130305886871693) (lf 130305886871693)) (node (lf 8523735087) (lf 140750776483872) (lf 8523735087) (lf 8523735087))) (node (node (lf 270359) (lf 1144026468625399884) (lf 270359) (lf 270359)) (node (lf 135802505339063) (lf 7527136373262611120182) (lf 135802505339063) (lf 135802505339063)) (node (lf 134705007206549) (lf 882795691481792520) (lf 134705007206549) (lf 134705007206549)) (node (lf 17249001657) (lf 1153035864956862502) (lf 17249001657) (lf 17249001657))) (node (node (lf 95119098552453) (lf 123154966773776) (lf 95119098552453) (lf 95119098552453)) (node (lf 12685058221) (lf 138001057775624) (lf 12685058221) (lf 12685058221)) (node (lf 14832738461) (lf 8559955859918876213260) (lf 14832738461) (lf 14832738461)) (node (lf 3490077) (lf 1153035867104346182) (lf 3490077) (lf 3490077)))) (node (node (node (lf 11476787339) (lf 3260777) (lf 11476787339) (lf 11476787339)) (node (lf 97318390292621) (lf 105564391079976) (lf 97318390292621) (lf 97318390292621)) (node (lf 57729259987013) (lf 1130533259983028262) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040911015) (lf 8781587010278994346006) (lf 16040911015) (lf 16040911015))) (node (node (lf 114908697059469) (lf 963862690173468712) (lf 114908697059469) (lf 114908697059469)) (node (lf 12282388627) (lf 100067235512366) (lf 12282388627) (lf 12282388627)) (node (lf 5436399631) (lf 76967961526280) (lf 5436399631) (lf 5436399631)) (node (lf 7986913395) (lf 140753461166112) (lf 7986913395) (lf 7986913395))) (node (node (lf 221203) (lf 17046683715) (lf 221203) (lf 221203)) (node (lf 35737953558569) (lf 109964048269376) (lf 35737953558569) (lf 35737953558569)) (node (lf 122609976533143) (lf 101166881374216) (lf 122609976533143) (lf 122609976533143)) (node (lf 2089211) (lf 936857585956028486) (lf 2089211) (lf 2089211))) (node (node (lf 56628540203047) (lf 7527055294175667142684) (lf 56628540203047) (lf 56628540203047)) (node (lf 1564855) (lf 1130533258238197772) (lf 1564855) (lf 1564855)) (node (lf 6510321745) (lf 140749300662284) (lf 6510321745) (lf 6510321745)) (node (lf 3522861) (lf 1153055660998295662) (lf 3522861) (lf 3522861)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3522863) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88859811120685952352403462) (lf 9371729701549977747484) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1581121) (lf 1130512367651176462) (lf 1581121) (lf 1581121)) (node (lf 123709958095056) (lf 1153022669072302092) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 42333143932939) (lf 3285391) (lf 42333143932939) (lf 42333143932939)) (node (lf 103915728511117) (lf 109962437656616) (lf 103915728511117) (lf 103915728511117)) (node (lf 4899528713) (lf 107763951689796) (lf 4899528713) (lf 4899528713)) (node (lf 1908841) (lf 828752495148040224) (lf 1908841) (lf 1908841))) (node (node (lf 114361021636750) (lf 783720904101576748) (lf 114361021636750) (lf 114361021636750)) (node (lf 64324987412517) (lf 105564793733166) (lf 64324987412517) (lf 64324987412517)) (node (lf 12322920481182422974478) (lf 1071933684510195720) (lf 12322920481182422974478) (lf 12322920481182422974478)) (node (lf 16443662515) (lf 6789149506826970382372) (lf 16443662515) (lf 16443662515))) (node (node (lf 85837127663781805736280076) (lf 7526974222785304559632) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 3825639465) (lf 7896161332227578953792) (lf 3825639465) (lf 3825639465)) (node (lf 1108003719927611542) (lf 129754184122376) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 14093884496544902529086) (lf 1062963873080770640) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1089541) (lf 3440961) (lf 1089541) (lf 1089541)) (node (lf 57727112241189) (lf 7896071240443822080028) (lf 57727112241189) (lf 57727112241189)) (node (lf 1153027620231119024) (lf 1130538756333289492) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1892547) (lf 96766955618324) (lf 1892547) (lf 1892547))) (node (node (lf 112709673787525) (lf 3449251) (lf 112709673787525) (lf 112709673787525)) (node (lf 11142328850567594819598) (lf 7895990184446622285868) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1044949476249747652) (lf 1130531062167699512) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16040943819) (lf 114361021104160) (lf 16040943819) (lf 16040943819))) (node (node (lf 5704687637) (lf 864791188510081078) (lf 5704687637) (lf 5704687637)) (node (lf 101716973625493) (lf 9371954891426951331886) (lf 101716973625493) (lf 101716973625493)) (node (lf 5436448785) (lf 1071938082556772360) (lf 5436448785) (lf 5436448785)) (node (lf 16443416757) (lf 1153022670682914852) (lf 16443416757) (lf 16443416757))) (node (node (lf 2214830097) (lf 7527055287578597376016) (lf 2214830097) (lf 2214830097)) (node (lf 516147) (lf 9371900862525073948744) (lf 516147) (lf 516147)) (node (lf 761883) (lf 1071964470836232200) (lf 761883) (lf 761883)) (node (lf 3187075) (lf 8707755016679445807160) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1105927) (lf 3457357) (lf 1105927) (lf 1105927)) (node (lf 101716705222821) (lf 6420241649148895789096) (lf 101716705222821) (lf 101716705222821)) (node (lf 125907840344261) (lf 138002668584992) (lf 125907840344261) (lf 125907840344261)) (node (lf 7852564517) (lf 1062946279015677972) (lf 7852564517) (lf 7852564517))) (node (node (lf 3154239499) (lf 10939924496) (lf 3154239499) (lf 3154239499)) (node (lf 8781505959783715618958) (lf 9371765739143089799212) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 44535388872717) (lf 1130537660177088582) (lf 44535388872717) (lf 44535388872717)) (node (lf 1067481769849749676) (lf 936856480001851424) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 5838921751) (lf 13423108168) (lf 5838921751) (lf 5838921751)) (node (lf 65424633159703) (lf 8265060178308352278580) (lf 65424633159703) (lf 65424633159703)) (node (lf 14430134419) (lf 108856349032456) (lf 14430134419) (lf 14430134419)) (node (lf 17114783927) (lf 7231952430489609371686) (lf 17114783927) (lf 17114783927))) (node (node (lf 1400995) (lf 9371810759746200797200) (lf 1400995) (lf 1400995)) (node (lf 1126004373065187498) (lf 139653010145376) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 6510321749) (lf 1071986461069115400) (lf 6510321749) (lf 6510321749)) (node (lf 3408145) (lf 9002902928456405270596) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1140924423) (lf 3473761) (lf 1140924423) (lf 1140924423)) (node (lf 15772016811) (lf 7084360464600666636328) (lf 15772016811) (lf 15772016811)) (node (lf 127008023060679) (lf 1130534359360454692) (lf 127008023060679) (lf 127008023060679)) (node (lf 7047274567) (lf 891795194289324054) (lf 7047274567) (lf 7047274567))) (node (node (lf 44532435656719) (lf 774711505823563816) (lf 44532435656719) (lf 44532435656719)) (node (lf 864788446912512144) (lf 123156845821996) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 130306155323533) (lf 1099008059235991579) (lf 130306155323533) (lf 130306155323533)) (node (lf 131407344877742) (lf 1107999865461932064) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 3825475605) (lf 14227767363) (lf 3825475605) (lf 3825475605)) (node (lf 105015642742935) (lf 109963377180726) (lf 105015642742935) (lf 105015642742935)) (node (lf 1098995421161226388) (lf 1098968476816801800) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 17248886969) (lf 1153052357631524902) (lf 17248886969) (lf 17248886969))) (node (node (lf 99517413499013) (lf 7084306414808068325404) (lf 99517413499013) (lf 99517413499013)) (node (lf 4362592311) (lf 138004547862536) (lf 4362592311) (lf 4362592311)) (node (lf 8523620447) (lf 828739301008474124) (lf 8523620447) (lf 8523620447)) (node (lf 3326245) (lf 9003074066341757288518) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1335429) (lf 3424565) (lf 1335429) (lf 1335429)) (node (lf 100616656707719) (lf 7822230220953321111580) (lf 100616656707719) (lf 100616656707719)) (node (lf 1441187619047702560) (lf 137998641659924) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 140752589652176) (lf 738668406630514702) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 42334217707533) (lf 3506545) (lf 42334217707533) (lf 42334217707533)) (node (lf 6936768500368374268044) (lf 112161460944936) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 44535120437257) (lf 138002669371472) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638257865) (lf 1107975676205760544) (lf 15638257865) (lf 15638257865))) (node (node (lf 82814444134824463330082835) (lf 11543273516) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 64325524299813) (lf 109962840309806) (lf 64325524299813) (lf 64325524299813)) (node (lf 1712209) (lf 140747017928712) (lf 1712209) (lf 1712209)) (node (lf 9224480056519836713138) (lf 9002758795676143108132) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 103364630315148) (lf 6420223621556246741008) (lf 103364630315148) (lf 103364630315148)) (node (lf 12416639157) (lf 8265105220901695832128) (lf 12416639157) (lf 12416639157)) (node (lf 712789) (lf 882806686598234120) (lf 712789) (lf 712789)) (node (lf 141304358953199) (lf 1071984266475061352) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 2483134469) (lf 3547567) (lf 2483134469) (lf 2483134469)) (node (lf 31338833158153) (lf 7822320292945868685340) (lf 31338833158153) (lf 31338833158153)) (node (lf 614467) (lf 1130531059885998102) (lf 614467) (lf 614467)) (node (lf 1925283) (lf 1044916484389994516) (lf 1925283) (lf 1925283))) (node (node (lf 95118293049477) (lf 3359103) (lf 95118293049477) (lf 95118293049477)) (node (lf 105015240155303) (lf 6715425585324827770924) (lf 105015240155303) (lf 105015240155303)) (node (lf 127557309112518) (lf 1130538758749208632) (lf 127557309112518) (lf 127557309112518)) (node (lf 7315742797) (lf 134152230699040) (lf 7315742797) (lf 7315742797))) (node (node (lf 117110136283283) (lf 1008911880586788928) (lf 117110136283283) (lf 117110136283283)) (node (lf 134702322458773) (lf 7527091336166825705524) (lf 134702322458773) (lf 134702322458773)) (node (lf 114912724066449) (lf 96767089754120) (lf 114912724066449) (lf 114912724066449)) (node (lf 65428660084791) (lf 8707755005684329529380) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 53328528777233) (lf 7084360451406527102992) (lf 53328528777233) (lf 53328528777233)) (node (lf 417835) (lf 123158724870216) (lf 417835) (lf 417835)) (node (lf 1827037) (lf 1062958370958917640) (lf 1827037) (lf 1827037)) (node (lf 3318163) (lf 8781587028970692018232) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4764803079) (lf 3457359) (lf 4764803079) (lf 4764803079)) (node (lf 828759099802173604) (lf 7527046293573482151976) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 125907571875973) (lf 138005084799008) (lf 125907571875973) (lf 125907571875973)) (node (lf 15638241477) (lf 8781478922788425629716) (lf 15638241477) (lf 15638241477))) (node (node (lf 96216999387275) (lf 756694358065217564) (lf 96216999387275) (lf 96216999387275)) (node (lf 97318524526737) (lf 7527172396562072010796) (lf 97318524526737) (lf 97318524526737)) (node (lf 100344237589254090412032012) (lf 1130531063778312272) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7449960495) (lf 1098986069003108384) (lf 7449960495) (lf 7449960495))) (node (node (lf 14429642887) (lf 954875276826345539) (lf 14429642887) (lf 14429642887)) (node (lf 93696104703966975552176150) (lf 116560312827956) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 5704818709) (lf 130849265942536) (lf 5704818709) (lf 5704818709)) (node (lf 140204310421687) (lf 8781478932684030279718) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 24741763391493) (lf 8265060158517142978576) (lf 24741763391493) (lf 24741763391493)) (node (lf 4362575901) (lf 137998641561608) (lf 4362575901) (lf 4362575901)) (node (lf 6241820701) (lf 1108016358136594440) (lf 6241820701) (lf 6241820701)) (node (lf 3490067) (lf 8707800059272789360708) (lf 3490067) (lf 3490067)))) (node (node (node (lf 40134926016521) (lf 3162467) (lf 40134926016521) (lf 40134926016521)) (node (lf 24741897609229) (lf 8264952085320225423400) (lf 24741897609229) (lf 24741897609229)) (node (lf 963880284776317062) (lf 96768164323366) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 6912794663) (lf 828759098526203926) (lf 6912794663) (lf 6912794663))) (node (node (lf 44532435656713) (lf 864783498371137576) (lf 44532435656713) (lf 44532435656713)) (node (lf 3557187603) (lf 7896017207143898185774) (lf 3557187603) (lf 3557187603)) (node (lf 8707854109071898132676) (lf 1130538762373087342) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7449976937) (lf 1108013059601661984) (lf 7449976937) (lf 7449976937))) (node (node (lf 466965) (lf 14362894422) (lf 466965) (lf 466965)) (node (lf 9076653869361651925142) (lf 9371900852629469298742) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 7986667591) (lf 882796790993436680) (lf 7986667591) (lf 7986667591)) (node (lf 135256306679992) (lf 1062950678941237304) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 8412490009117514285188) (lf 8264898035527627112476) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8523341879) (lf 17181925384) (lf 8523341879) (lf 8523341879)) (node (lf 15101321431) (lf 1071933684510359564) (lf 15101321431) (lf 15101321431)) (node (lf 3309863) (lf 8781713142954398154832) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1335431) (lf 3473719) (lf 1335431) (lf 1335431)) (node (lf 6715398561535624495238) (lf 9371756723147742019612) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 106115557171377) (lf 138000521658388) (lf 106115557171377) (lf 106115557171377)) (node (lf 106994141370981130044981282) (lf 1062927584633028622) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 86321394720907) (lf 3228021) (lf 86321394720907) (lf 86321394720907)) (node (lf 8707709974640019669132) (lf 9371900844932887904296) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 7047094345) (lf 130853695873134) (lf 7047094345) (lf 7047094345)) (node (lf 15638012073) (lf 936839987327189024) (lf 15638012073) (lf 15638012073))) (node (node (lf 12013723795) (lf 11677319203) (lf 12013723795) (lf 12013723795)) (node (lf 93091568025198314593337364) (lf 9371864819434403758126) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5436448785) (lf 747678904554258440) (lf 5436448785) (lf 5436448785)) (node (lf 1675403390463279156) (lf 1062946280089419812) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 990895282651824268) (lf 7527028265980833103888) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 106115288703145) (lf 9371954901322555981888) (lf 106115288703145) (lf 106115288703145)) (node (lf 6510256201) (lf 1062950674377408520) (lf 6510256201) (lf 6510256201)) (node (lf 9445881521099733975230) (lf 140753461706862) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 4630814725) (lf 3260741) (lf 4630814725) (lf 4630814725)) (node (lf 10920724715757726105608) (lf 112160655638556) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 1663171) (lf 11811422235) (lf 1663171) (lf 1663171)) (node (lf 7315726437) (lf 1107966880112705556) (lf 7315726437) (lf 7315726437))) (node (node (lf 6346382602072256233604) (lf 3473791) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 131403519221903) (lf 8264952087519248678956) (lf 131403519221903) (lf 131403519221903)) (node (lf 7181279307) (lf 1130533261996294212) (lf 7181279307) (lf 7181279307)) (node (lf 7315497005) (lf 936849882931986464) (lf 7315497005) (lf 7315497005))) (node (node (lf 117110136283269) (lf 12885450816) (lf 117110136283269) (lf 117110136283269)) (node (lf 9002839869819446395028) (lf 7822284277342989189172) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 114912656949392) (lf 1062931982679457800) (lf 114912656949392) (lf 114912656949392)) (node (lf 13798732086116386258998) (lf 1153052357497307172) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 6510092321) (lf 7084369458605781860368) (lf 6510092321) (lf 6510092321)) (node (lf 1548459) (lf 117661435084876) (lf 1548459) (lf 1548459)) (node (lf 1827027) (lf 1044949469739221000) (lf 1827027) (lf 1827027)) (node (lf 3547567) (lf 1153051259327840312) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4764917767) (lf 3391835) (lf 4764917767) (lf 4764917767)) (node (lf 1044936280432255140) (lf 9371720700947792756776) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 8412670172896167502018) (lf 17180131355) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15906676901) (lf 8707754996888236507156) (lf 15906676901) (lf 15906676901))) (node (node (lf 11745222795) (lf 878307490923020316) (lf 11745222795) (lf 11745222795)) (node (lf 106114751766697) (lf 8265060173910305767468) (lf 106114751766697) (lf 106114751766697)) (node (lf 114912724082885) (lf 1130537660848177232) (lf 114912724082885) (lf 114912724082885)) (node (lf 69826438324271) (lf 1044943972181000224) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 188437) (lf 13690830915) (lf 188437) (lf 188437)) (node (lf 101717107957911) (lf 123157382692916) (lf 101717107957911) (lf 101717107957911)) (node (lf 117112149942421) (lf 747687700647411720) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577896681) (lf 8707745999584586399782) (lf 16577896681) (lf 16577896681))) (node (node (lf 88255274414891845003001860) (lf 116557896908816) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12953559221) (lf 137999849668616) (lf 12953559221) (lf 12953559221)) (node (lf 15101304989) (lf 666609712812425228) (lf 15101304989) (lf 15101304989)) (node (lf 3391773) (lf 1153051260133146692) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1006739467) (lf 3342691) (lf 1006739467) (lf 1006739467)) (node (lf 11068532865973856059428) (lf 8264961092519480180776) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 1646665) (lf 1130512369261789222) (lf 1646665) (lf 1646665)) (node (lf 15638257831) (lf 1153022669743390742) (lf 15638257831) (lf 15638257831))) (node (node (lf 10035389081661512728584) (lf 918841537642201128) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 12282405043) (lf 7822239238048180518958) (lf 12282405043) (lf 12282405043)) (node (lf 8707854107422429315212) (lf 140754334679156) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 202317522370664) (lf 140753326932000) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 466953) (lf 15033172035) (lf 466953) (lf 466953)) (node (lf 1515577) (lf 139650191573046) (lf 1515577) (lf 1515577)) (node (lf 135804116164807) (lf 1071947978161569800) (lf 135804116164807) (lf 135804116164807)) (node (lf 1040507) (lf 936856486444400708) (lf 1040507) (lf 1040507))) (node (node (lf 30239724216359) (lf 7527046286976412385308) (lf 30239724216359) (lf 30239724216359)) (node (lf 1581247) (lf 1130512367516958732) (lf 1581247) (lf 1581247)) (node (lf 1827031) (lf 8560036924712169029644) (lf 1827031) (lf 1827031)) (node (lf 3391789) (lf 8781713156148537688168) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1597579) (lf 3522875) (lf 1597579) (lf 1597579)) (node (lf 8486322024707295297670) (lf 100066027552796) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 869299194305118384) (lf 1130531059751780372) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1876163) (lf 8707908115977032499214) (lf 1876163) (lf 1876163))) (node (node (lf 112710479093899) (lf 3211639) (lf 112710479093899) (lf 112710479093899)) (node (lf 11142112669538808283150) (lf 9371954888128416448552) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 114912455614661) (lf 17181925552) (lf 114912455614661) (lf 114912455614661)) (node (lf 109412288176133265261412394) (lf 140748628738080) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 1946329107) (lf 819754099167117364) (lf 1946329107) (lf 1946329107)) (node (lf 99517816152213) (lf 9371900848231422787630) (lf 99517816152213) (lf 99517816152213)) (node (lf 6510223377) (lf 891794094777597960) (lf 6510223377) (lf 6510223377)) (node (lf 16443662549) (lf 8560118002699601379364) (lf 16443662549) (lf 16443662549))) (node (node (lf 14899396750) (lf 7527046280379342618640) (lf 14899396750) (lf 14899396750)) (node (lf 864792845495992488) (lf 9371864833728054919240) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 1549291054145634376) (lf 891820483057057800) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 17249067201) (lf 8560172056890246201400) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 11074183301) (lf 3293511) (lf 11074183301) (lf 11074183301)) (node (lf 128104447402149) (lf 117658213859356) (lf 128104447402149) (lf 128104447402149)) (node (lf 97926681079912863791333380) (lf 101163324604448) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852630117) (lf 6789149498030877360148) (lf 7852630117) (lf 7852630117))) (node (node (lf 7527046286980775231620) (lf 864770297789153296) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 7010555477762724118670) (lf 7527091331768779194412) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 15772246155) (lf 1130517868967493702) (lf 15772246155) (lf 15772246155)) (node (lf 130307833233612) (lf 1098979471933243424) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 954862087049461892) (lf 918844280247222339) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 31339772796967) (lf 7822320306140008218676) (lf 31339772796967) (lf 31339772796967)) (node (lf 7718232147) (lf 91262015504392) (lf 7718232147) (lf 7718232147)) (node (lf 16577880279) (lf 1071953479478394918) (lf 16577880279) (lf 16577880279))) (node (node (lf 352291) (lf 9371765723749927010320) (lf 352291) (lf 352291)) (node (lf 2056383) (lf 123159530176596) (lf 2056383) (lf 2056383)) (node (lf 2056403) (lf 1062977062656868360) (lf 2056403) (lf 2056403)) (node (lf 3326217) (lf 7674737355146901635140) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13355835527) (lf 3539291) (lf 13355835527) (lf 13355835527)) (node (lf 11745468587) (lf 7822203205952626606120) (lf 11745468587) (lf 11745468587)) (node (lf 8412670172895966150788) (lf 138000521789476) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9003074085041038983332) (lf 1153051256911921172) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 9346855575561) (lf 1008913529384468508) (lf 9346855575561) (lf 9346855575561)) (node (lf 7084346957107568115856) (lf 9371900847131911159852) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 121510062301381) (lf 1130537662458789992) (lf 121510062301381) (lf 121510062301381)) (node (lf 140203773485231) (lf 1044949469739221024) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 3825393673) (lf 963886874261880899) (lf 3825393673) (lf 3825393673)) (node (lf 101717107859607) (lf 8265006136212335362102) (lf 101717107859607) (lf 101717107859607)) (node (lf 134704470204565) (lf 936838887815544840) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577798329) (lf 8707908129171172032550) (lf 16577798329) (lf 16577798329))) (node (node (lf 125905692598437) (lf 9371954874934276915216) (lf 125905692598437) (lf 125905692598437)) (node (lf 12685058205) (lf 138001863180296) (lf 12685058205) (lf 12685058205)) (node (lf 1008927826794610844) (lf 8707529812508821061644) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3178789) (lf 8707908146763358076998) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13624270987) (lf 3309929) (lf 13624270987) (lf 13624270987)) (node (lf 130304007577771) (lf 9371810772940340330536) (lf 130304007577771) (lf 130304007577771)) (node (lf 40136939708425) (lf 1130534359494672422) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577781959) (lf 8707908120375079010326) (lf 16577781959) (lf 16577781959))) (node (node (lf 114910844559503) (lf 963877533915988008) (lf 114910844559503) (lf 114910844559503)) (node (lf 16308953267) (lf 9371765740242601426990) (lf 16308953267) (lf 16308953267)) (node (lf 7449698375) (lf 96766418583560) (lf 7449698375) (lf 7449698375)) (node (lf 7986896947) (lf 1108019656671526944) (lf 7986896947) (lf 7986896947))) (node (node (lf 1286173) (lf 17047249022) (lf 1286173) (lf 1286173)) (node (lf 4362543159) (lf 9371846814931498893376) (lf 4362543159) (lf 4362543159)) (node (lf 135804116066455) (lf 107763951239176) (lf 135804116066455) (lf 135804116066455)) (node (lf 2056435) (lf 1044943977013116998) (lf 2056435) (lf 2056435))) (node (node (lf 88858040197222780681601030) (lf 7822203199355556839452) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 17114325175) (lf 1130537656284774412) (lf 17114325175) (lf 17114325175)) (node (lf 12986944728738600452128) (lf 7674674273965792755724) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3359023))))) (node (node (node (node (node (lf 1106053) (lf 3277107) (lf 1106053) (lf 1106053)) (node (lf 100617059377319) (lf 6715425576528734748700) (lf 100617059377319) (lf 100617059377319)) (node (lf 11806208975238779568160) (lf 1130531059349127182) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 140752589668572) (lf 8707800028486463782924) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 15944059559941) (lf 3375473) (lf 15944059559941) (lf 15944059559941)) (node (lf 130304812916909) (lf 9371846801737359360040) (lf 130304812916909) (lf 130304812916909)) (node (lf 57729259986953) (lf 138001864065092) (lf 57729259986953) (lf 57729259986953)) (node (lf 7047274537) (lf 936838887815544864) (lf 7047274537) (lf 7047274537))) (node (node (lf 114361021636748) (lf 954870334929666092) (lf 114361021636748) (lf 114361021636748)) (node (lf 31339638464533) (lf 9371810776238875213870) (lf 31339638464533) (lf 31339638464533)) (node (lf 12322920488879407054862) (lf 140746883694600) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 16577880275) (lf 7231871364596804927524) (lf 16577880275) (lf 16577880275))) (node (node (lf 85837127663780156267462668) (lf 7822122127965194256400) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4362543145) (lf 8265096213702441074752) (lf 4362543145) (lf 4362543145)) (node (lf 1108007568553853078) (lf 130853695766536) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 14093884496544902398014) (lf 1071971072335528016) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 872488965) (lf 3473729) (lf 872488965) (lf 872488965)) (node (lf 31338833174537) (lf 8265006121918684200988) (lf 31338833174537) (lf 31338833174537)) (node (lf 1153027620096901296) (lf 137998775877654) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1892515) (lf 828743699054985236) (lf 1892515) (lf 1892515))) (node (node (lf 95118293082253) (lf 3187075) (lf 95118293082253) (lf 95118293082253)) (node (lf 97318524510375) (lf 8264925065921484406828) (lf 97318524510375) (lf 97318524510375)) (node (lf 114362699792580) (lf 1130533261190987832) (lf 114362699792580) (lf 114362699792580)) (node (lf 16040943787) (lf 127555160834080) (lf 16040943787) (lf 16040943787))) (node (node (lf 46732801187861) (lf 900827140072210486) (lf 46732801187861) (lf 46732801187861)) (node (lf 134702591025317) (lf 139649654702126) (lf 134702591025317) (lf 134702591025317)) (node (lf 6510223433) (lf 1107966880112607240) (lf 6510223433) (lf 6510223433)) (node (lf 134705544077493) (lf 7305793448880598712356) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 4362346525) (lf 8264925050528321617936) (lf 4362346525) (lf 4362346525)) (node (lf 516139) (lf 8265105225299742343240) (lf 516139) (lf 516139)) (node (lf 778315) (lf 140750642249736) (lf 778315) (lf 778315)) (node (lf 3195139) (lf 8781541992974418231352) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1006706695) (lf 3539277) (lf 1006706695) (lf 1006706695)) (node (lf 128104984289445) (lf 6641602578033813061672) (lf 128104984289445) (lf 128104984289445)) (node (lf 112713432342661) (lf 138004279394336) (lf 112713432342661) (lf 112713432342661)) (node (lf 6778560549) (lf 140749300727828) (lf 6778560549) (lf 6778560549))) (node (node (lf 3154239495) (lf 9664225296) (lf 3154239495) (lf 3154239495)) (node (lf 8781505959233624260750) (lf 7527136367765052981292) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 59928820162573) (lf 1130538759688732742) (lf 59928820162573) (lf 59928820162573)) (node (lf 130307430383788) (lf 1044942872669356064) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 12282159251) (lf 13422362691) (lf 12282159251) (lf 12282159251)) (node (lf 93694038668630720082395158) (lf 112162266251316) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 8929188018558074372242) (lf 114354578259976) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577781975) (lf 7674674288259443916838) (lf 16577781975) (lf 16577781975))) (node (node (lf 1466531) (lf 7822320286348798918672) (lf 1466531) (lf 1466531)) (node (lf 1548349) (lf 16844546056) (lf 1548349) (lf 1548349)) (node (lf 6510321741) (lf 1099008059235991560) (lf 6510321741) (lf 6510321741)) (node (lf 3457297) (lf 9076689904751377694788) (lf 3457297) (lf 3457297)))) (node (node (node (lf 40134925950981) (lf 3490145) (lf 40134925950981) (lf 40134925950981)) (node (lf 15771984011) (lf 7379508369780556333096) (lf 15771984011) (lf 15771984011)) (node (lf 118210990497927) (lf 1130537657895387172) (lf 118210990497927) (lf 118210990497927)) (node (lf 7047274535) (lf 1071939182068498454) (lf 7047274535) (lf 7047274535))) (node (node (lf 18143082815497) (lf 783718705078321192) (lf 18143082815497) (lf 18143082815497)) (node (lf 864788446778294416) (lf 9371954890327439704108) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 130306960629957) (lf 1099008059705819244) (lf 130306960629957) (lf 130306960629957)) (node (lf 139654017663150) (lf 140751447654432) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 270357) (lf 14228676692) (lf 270357) (lf 270357)) (node (lf 135801968320663) (lf 8265060179407863906358) (lf 135801968320663) (lf 135801968320663)) (node (lf 9003002017000365523092) (lf 140748494503944) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 140753999134952) (lf 882806693846089784) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 125906229502117) (lf 7379454319987958022172) (lf 125906229502117) (lf 125906229502117)) (node (lf 4362592303) (lf 138004682096648) (lf 4362592303) (lf 4362592303)) (node (lf 778327) (lf 882782497342226444) (lf 778327) (lf 778327)) (node (lf 3162407) (lf 1153051260267364422) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1597573) (lf 3359031) (lf 1597573) (lf 1597573)) (node (lf 127005875314855) (lf 7896017197248293535772) (lf 127005875314855) (lf 127005875314855)) (node (lf 1441187619047669792) (lf 1130493676355878932) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 942181) (lf 96766552965134) (lf 942181) (lf 942181))) (node (node (lf 24740957888517) (lf 3424627) (lf 24740957888517) (lf 24740957888517)) (node (lf 8707709976289488486564) (lf 7896161319033439420456) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 7047028805) (lf 138004279984232) (lf 7047028805) (lf 7047028805)) (node (lf 15638257833) (lf 140748494503968) (lf 15638257833) (lf 15638257833))) (node (node (lf 10134659219) (lf 13087637548) (lf 10134659219) (lf 10134659219)) (node (lf 64324987297813) (lf 9371846805035894243374) (lf 64324987297813) (lf 64324987297813)) (node (lf 5436448841) (lf 675621309442588680) (lf 5436448841) (lf 5436448841)) (node (lf 2007157) (lf 1153012775078117412) (lf 2007157) (lf 2007157))) (node (node (lf 120956816359564) (lf 6641584550441164013584) (lf 120956816359564) (lf 120956816359564)) (node (lf 106115288719529) (lf 117660629778496) (lf 106115288719529) (lf 106115288719529)) (node (lf 6510272585) (lf 891813885987192840) (lf 6510272585) (lf 6510272585)) (node (lf 141304358887615) (lf 140753059053672) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 4630618117) (lf 3178821) (lf 4630618117) (lf 4630618117)) (node (lf 57728185999397) (lf 109961632350236) (lf 57728185999397) (lf 57728185999397)) (node (lf 680003) (lf 1130533258909286422) (lf 680003) (lf 680003)) (node (lf 1990819) (lf 1062930883167911956) (lf 1990819) (lf 1990819))) (node (node (lf 112710479093893) (lf 3383707) (lf 112710479093893) (lf 112710479093893)) (node (lf 97318524477583) (lf 7527082324569524437036) (lf 97318524477583) (lf 97318524477583)) (node (lf 127557309112516) (lf 1130512371275055172) (lf 127557309112516) (lf 127557309112516)) (node (lf 7315742765) (lf 135251742343200) (lf 7315742765) (lf 7315742765))) (node (node (lf 99516339626117) (lf 1008911876090257472) (lf 99516339626117) (lf 99516339626117)) (node (lf 6936804533563976614036) (lf 7896026217641687826484) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 123709085556881) (lf 828744798566531080) (lf 123709085556881) (lf 123709085556881)) (node (lf 69826975031351) (lf 8707908128071660404772) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 53330676293661) (lf 7822230214356251344912) (lf 53330676293661) (lf 53330676293661)) (node (lf 94905178124558540946620442) (lf 139651399532616) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1810643) (lf 1071965570347876360) (lf 1810643) (lf 1810643)) (node (lf 3350935) (lf 9076734934150581715000) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2617368583) (lf 3490127) (lf 2617368583) (lf 2617368583)) (node (lf 1044931881915957412) (lf 7822194198753371848744) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 125908377247941) (lf 135247849324571) (lf 125908377247941) (lf 125908377247941)) (node (lf 15638241445) (lf 7305793440084505690132) (lf 15638241445) (lf 15638241445))) (node (node (lf 9731956871) (lf 783715955829489692) (lf 9731956871) (lf 9731956871)) (node (lf 106114751783081) (lf 109962706092076) (lf 106114751783081) (lf 106114751783081)) (node (lf 100344827885064449117683724) (lf 1130533262801600592) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1040495) (lf 1107993268392067104) (lf 1040495) (lf 1040495))) (node (node (lf 14429905047) (lf 954875284275494988) (lf 14429905047) (lf 14429905047)) (node (lf 93696104730989123407757334) (lf 9371900851529957670964) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 7852433429) (lf 134148203479048) (lf 7852433429) (lf 7852433429)) (node (lf 140204310192311) (lf 9002839861568947552294) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 29139809902597) (lf 112159850332176) (lf 29139809902597) (lf 29139809902597)) (node (lf 4094074925) (lf 137998775795720) (lf 4094074925) (lf 4094074925)) (node (lf 6241755165) (lf 140753461166088) (lf 6241755165) (lf 6241755165)) (node (lf 3522835) (lf 8707908145663846449220) (lf 3522835) (lf 3522835)))) (node (node (node (lf 4899282953) (lf 3195235) (lf 4899282953) (lf 4899282953)) (node (lf 59926403964965) (lf 98967321215016) (lf 59926403964965) (lf 59926403964965)) (node (lf 1035937878814244998) (lf 138000521805862) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16040927463) (lf 7305739397988488773654) (lf 16040927463) (lf 16040927463))) (node (node (lf 10035172900632860393480) (lf 900812295390167080) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 7717953587) (lf 8264952088618760306734) (lf 7717953587) (lf 7717953587)) (node (lf 8117504253868195217548) (lf 140753461166107) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7449976913) (lf 140753058463776) (lf 7449976913) (lf 7449976913))) (node (node (lf 3825475593) (lf 1144031966183538774) (lf 3825475593) (lf 3825475593)) (node (lf 9076626847213796245654) (lf 117659958689846) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 5839052823) (lf 936839987327189000) (lf 5839052823) (lf 5839052823)) (node (lf 140753999036600) (lf 1071957878195994680) (lf 140753999036600) (lf 140753999036600))) (node (node (lf 8412526037914533249156) (lf 92369446043676) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8523341871) (lf 137998104789004) (lf 8523341871) (lf 8523341871)) (node (lf 17114603743) (lf 1107962482066194444) (lf 17114603743) (lf 17114603743)) (node (lf 3326247) (lf 1153051260938453072) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1597575) (lf 3359035) (lf 1597575) (lf 1597575)) (node (lf 8486322024707362447522) (lf 7527091322972686172188) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 141300197728441) (lf 1130504671472320532) (lf 141300197728441) (lf 141300197728441)) (node (lf 1892581) (lf 1107963581577822222) (lf 1892581) (lf 1892581))) (node (node (lf 95117487743115) (lf 3277173) (lf 95117487743115) (lf 95117487743115)) (node (lf 8707709976289488437388) (lf 8265105207707556298792) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5436416009) (lf 138004682637422) (lf 5436416009) (lf 5436416009)) (node (lf 1049465172316979368) (lf 1044926379994693664) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 14161207443) (lf 11678277678) (lf 14161207443) (lf 14161207443)) (node (lf 101716973740197) (lf 7896161322331974303790) (lf 101716973740197) (lf 101716973740197)) (node (lf 663625) (lf 96766955520008) (lf 663625) (lf 663625)) (node (lf 1675403390463148084) (lf 1071953479344177188) (lf 1675403390463148084) (lf 1675403390463148084))) (node (node (lf 12819030159) (lf 7822176171160722800656) (lf 12819030159) (lf 12819030159)) (node (lf 12953526453) (lf 139650862661696) (lf 12953526453) (lf 12953526453)) (node (lf 794709) (lf 1071957873766367240) (lf 794709) (lf 794709)) (node (lf 9445881521099197104318) (lf 140753998577782) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 10000375941) (lf 3293509) (lf 10000375941) (lf 10000375941)) (node (lf 10920940896786378440712) (lf 8265096193911231774748) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1728707) (lf 11812167712) (lf 1728707) (lf 1728707)) (node (lf 7852597349) (lf 140747420729364) (lf 7852597349) (lf 7852597349))) (node (node (lf 7526974222789667537028) (lf 3506559) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 96218744414351) (lf 98967589650476) (lf 96218744414351) (lf 96218744414351)) (node (lf 876619) (lf 1130534361507938372) (lf 876619) (lf 876619)) (node (lf 13429720636300764741676) (lf 1044936275599491104) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 810733704834072708) (lf 13087801408) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 9002857884217955877012) (lf 7896071253637961613364) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 123159329734800) (lf 1071939182068416520) (lf 123159329734800) (lf 123159329734800)) (node (lf 13798700558169410289718) (lf 1153055656032239652) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 53330676293649) (lf 7822239221555506102288) (lf 53330676293649) (lf 53330676293649)) (node (lf 2056381) (lf 123158993305676) (lf 2056381) (lf 2056381)) (node (lf 1827019) (lf 1062963868517138440) (lf 1827019) (lf 1827019)) (node (lf 3178761) (lf 9076870042139403075640) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4765048839) (lf 3440987) (lf 4765048839) (lf 4765048839)) (node (lf 1400875) (lf 6715398561528040243240) (lf 1400875) (lf 1400875)) (node (lf 7822338331541218279556) (lf 17180876832) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16443547845) (lf 8781587009179482718228) (lf 16443547845) (lf 16443547845))) (node (node (lf 11745222791) (lf 918820090991370268) (lf 11745222791) (lf 11745222791)) (node (lf 97318390276241) (lf 112161729380396) (lf 97318390276241) (lf 97318390276241)) (node (lf 114912724082829) (lf 1130538760359821392) (lf 114912724082829) (lf 114912724082829)) (node (lf 7449960495) (lf 1071965570347876384) (lf 7449960495) (lf 7449960495))) (node (node (lf 2214780937) (lf 13691805772) (lf 2214780937) (lf 2214780937)) (node (lf 135802102669491) (lf 9371954894725486215220) (lf 135802102669491) (lf 135802102669491)) (node (lf 134705007206597) (lf 96768029392904) (lf 134705007206597) (lf 134705007206597)) (node (lf 16577896633) (lf 8707755006783841157158) (lf 16577896633) (lf 16577896633))) (node (node (lf 88255274414894044026257412) (lf 9371900831738748370960) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12953559213) (lf 11812167688) (lf 12953559213) (lf 12953559213)) (node (lf 14832804045) (lf 792714907673067532) (lf 14832804045) (lf 14832804045)) (node (lf 3440925) (lf 8560226107782356140102) (lf 3440925) (lf 3440925)))) (node (node (node (lf 9597722763) (lf 3178857) (lf 9597722763) (lf 9597722763)) (node (lf 11068532865973856059404) (lf 7527136365566029725736) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 44535120453701) (lf 1130517866820010022) (lf 44535120453701) (lf 44535120453701)) (node (lf 16577847527) (lf 8707745990788493377558) (lf 16577847527) (lf 16577847527))) (node (node (lf 10035389081661512712200) (lf 954855490918711336) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 12148170899) (lf 7896026214343152943150) (lf 12148170899) (lf 12148170899)) (node (lf 8707854109071898083468) (lf 140754334695542) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 202317522370640) (lf 1099009158747635744) (lf 202317522370640) (lf 202317522370640))) (node (node (lf 10330428900450144256008) (lf 15033983072) (lf 10330428900450144256008) (lf 10330428900450144256008)) (node (lf 35737953558581) (lf 7822320312737077985344) (lf 35737953558581) (lf 35737953558581)) (node (lf 118211661586583) (lf 1098969576328445960) (lf 118211661586583) (lf 118211661586583)) (node (lf 1007731) (lf 1044942877501489220) (lf 1007731) (lf 1007731))) (node (node (lf 56628003282983) (lf 94568469331996) (lf 56628003282983) (lf 56628003282983)) (node (lf 17114341567) (lf 1130517865075179532) (lf 17114341567) (lf 17114341567)) (node (lf 2089183) (lf 828759097855115276) (lf 2089183) (lf 2089183)) (node (lf 3457325) (lf 9003074085033454960744) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1335443) (lf 3350935) (lf 1335443) (lf 1335443)) (node (lf 1384489) (lf 7379562406379015110684) (lf 1384489) (lf 1384489)) (node (lf 9445602264933595545776) (lf 1130533258775068692) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1876131) (lf 8781713106670514438158) (lf 1876131) (lf 1876131))) (node (node (lf 112711552835723) (lf 3252619) (lf 112711552835723) (lf 112711552835723)) (node (lf 11142328850567594852390) (lf 139649252048936) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 128106595147973) (lf 1130511270958104632) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040960235) (lf 101166881374240) (lf 16040960235) (lf 16040960235))) (node (node (lf 1946329093) (lf 963877534721294388) (lf 1946329093) (lf 1946329093)) (node (lf 134702322573477) (lf 117659421818926) (lf 134702322573477) (lf 134702322573477)) (node (lf 663569) (lf 936830091722391560) (lf 663569) (lf 663569)) (node (lf 16443662517) (lf 8707691955289546227748) (lf 16443662517) (lf 16443662517))) (node (node (lf 14899724438) (lf 8264916043329066860560) (lf 14899724438) (lf 14899724438)) (node (lf 516157) (lf 7896161336625625464904) (lf 516157) (lf 516157)) (node (lf 778333) (lf 936856480001851400) (lf 778333) (lf 778333)) (node (lf 141304358772929) (lf 8707746009480191049784) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 13221666949) (lf 3342663) (lf 13221666949) (lf 13221666949)) (node (lf 101716705222823) (lf 9371909845535072895004) (lf 101716705222823) (lf 101716705222823)) (node (lf 97926681115941660810297348) (lf 138001057775648) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315693637) (lf 828759098391986196) (lf 7315693637) (lf 7315693637))) (node (node (lf 7527046286980976582788) (lf 900799095143686160) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 8781505959783715651750) (lf 7896026213243641315372) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1053954476615417994) (lf 1130531063107223622) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 130307833233580) (lf 1107986671322202144) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 7822230220957683957892) (lf 954873077803057219) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 31339772698647) (lf 7896107282434980642868) (lf 31339772698647) (lf 31339772698647)) (node (lf 14430150867) (lf 11811422216) (lf 14430150867) (lf 14430150867)) (node (lf 16577880247) (lf 1098975077242667046) (lf 16577880247) (lf 16577880247))) (node (node (lf 417827) (lf 7527136352371890192400) (lf 417827) (lf 417827)) (node (lf 1466539) (lf 139652204838996) (lf 1466539) (lf 1466539)) (node (lf 2056395) (lf 1071984262045827080) (lf 2056395) (lf 2056395)) (node (lf 3244301) (lf 8560181070686570725444) (lf 3244301) (lf 3244301)))) (node (node (node (lf 11208417415) (lf 3318163) (lf 11208417415) (lf 11208417415)) (node (lf 11611234443) (lf 8264925063722461151272) (lf 11611234443) (lf 11611234443)) (node (lf 1630279) (lf 1130504672546062372) (lf 1630279) (lf 1630279)) (node (lf 1892455) (lf 1153052356423565332) (lf 1892455) (lf 1892455))) (node (node (lf 18143082831885) (lf 10940022812) (lf 18143082831885) (lf 18143082831885)) (node (lf 864788446912544936) (lf 8265105209906579554348) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 130306155323589) (lf 1130538761970434152) (lf 130306155323589) (lf 130306155323589)) (node (lf 140203773452463) (lf 1062963868517138464) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 188425) (lf 963886881576763476) (lf 188425) (lf 188425)) (node (lf 135802102669463) (lf 105565330604086) (lf 135802102669463) (lf 135802102669463)) (node (lf 1098999269653364932) (lf 1044925280483049480) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 17248985321) (lf 1153049059096592422) (lf 17248985321) (lf 17248985321))) (node (node (lf 99517145063557) (lf 139647641436176) (lf 99517145063557) (lf 99517145063557)) (node (lf 12684992669) (lf 138001997414408) (lf 12684992669) (lf 12684992669)) (node (lf 1826911) (lf 738667307118886924) (lf 1826911) (lf 1826911)) (node (lf 3195173) (lf 8781695123058330501190) (lf 3195173) (lf 3195173)))) (node (node (node (lf 909820592747806859) (lf 3359083) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 103915728511141) (lf 7527172394363048755240) (lf 103915728511141) (lf 103915728511141)) (node (lf 5436416071) (lf 1130537658029604902) (lf 5436416071) (lf 5436416071)) (node (lf 16577781927) (lf 1153051257046138902) (lf 16577781927) (lf 16577781927))) (node (node (lf 114910844559501) (lf 11275624488) (lf 114910844559501) (lf 114910844559501)) (node (lf 8929043885775664726162) (lf 7822284274044454305838) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 7449665551) (lf 828739301008310280) (lf 7449665551) (lf 7449665551)) (node (lf 111830139851395719213236274) (lf 140753863868448) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 18143888187405) (lf 6641530507245635469328) (lf 18143888187405) (lf 18143888187405)) (node (lf 3825655849) (lf 7896125303430559924288) (lf 3825655849) (lf 3825655849)) (node (lf 1108007568553951430) (lf 108863462883336) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2056427) (lf 1062958375522631750) (lf 2056427) (lf 2056427))) (node (node (lf 88859811120685952419553314) (lf 7895990175650529263644) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1564847) (lf 1130493675953225742) (lf 1564847) (lf 1564847)) (node (lf 141302345490641) (lf 8560117989505461846028) (lf 141302345490641) (lf 141302345490641)) (lf 3408175))))))
set_option maxRecDepth 524288 in
private def p30911 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a7c372473984ca0f1239ad0ef1061184639c86110e6945de0158586a2eb06ec3358345040545ce0dd866d040542fe33a90bea2e310ac334856d08c545be201916d8bee067a8b5c87d0d1545a6142827b0789459e194813ca2cb217c3f651638b6e13b2144c28909d602e2743c6350d1535767438d5ca2c319dc3a886290dd5457e1cc82dc9d0f05c4743515d850a062489a45878852190c2a5843e8b0b16142da8586a11b018c846515b8a7e160a380c7010cae18c2436c54d087d1eee218886c86e3217c3dd436f86de0ee41b8515985321b9a235c43308d511be02e846e8673077c09a833586720ecc19a51578ba245562f68604a0e7018c83951538a56450a8a8c6150e6621bc454889ca29f2cec8a6c3c907962ada8a5c17502d6389a8a4d14922963a241168eb6a29708c41198e84a29335246a0822f1a75451e0e0803903d145160878136a287174430246c78032027481546c38d8e186436147f791161fda8a0c18f021e40aa3fdc82d0ff544fe0d28a40a27b1994345513b84b20a8a89cc65b03e144de2aa85c0a26b01dc05a5133876244c62f881a0a25f174c883512d8baa441a895c3f906d1447630b86190dc54096151877520491fd688e87f4a253194c82d41d3837200b413881d2a24f043c09e512580ee0362891c077017144860d0810f00ee008a88fc2d507ae0fd4884511d915622c281bd0370b81443e095910e843b19fc10e511b8f42182a269c3f309a5446606c825f00ee0a52306c4310c19445e1fa841c8c1b17442e9845c8c1718342d6860a903b22e41d7882d103944562fa857ea2270d2c888c8b310272294409510f8bb20642886c1b3221706c45c95109873610720a0c1b30281441e2f88604a20b01dc05b4893907622a44495103838a097c01151018682080a87fc3f3083943f614c86e4a1f7005431850f98856015c23150f78fc2225e4428896a1eb0bd41e250f3807e04e2878c1c30cf618c23efc0710fbe43be45487b8a1db1ba443b50eb84ba0af2611ccab060e308a383c6310efa1c1c2e050e987ce102221ec4290879439e4538838a1cb3a0c75382251d2129ce1a08a72a1c706e40e94df981ce03b46fc47038efa1c0a870c4290c72122c21e50df8dca09741e247038e06170286ec639091e1a2a86dc10f027143660cf840307fe1b9a86bc5f5034502fe2fb84030f2d02ee05d8009017d43562eb844309dd434e1fb877b0e761e743ca50d18bfa433e2068a2790ce21a441444278bde109a269c25d05960b0a267c4cf0b46134a213c77b0f3e0fdc3cb4141834a06c4513413b8276002c0a04425884e0ec421250cd807e115a3d4c5450042004c2c185810cfa11ba3d3c0050f521e9a865c07909ae02e2239c06108e543262fe878920362182863c2cb20911f4645287d088e710cc2be867d08e543162008798a187193422a50c18c9e08f434b50bf83860d74121821aa17b18ec0e950bb838608fc1ae821aa173154c2ab85c0a16f070c33a8241043142d617e83c4a167175c27950b18e4a1db2857c2f506d542b601f813ca157229c43b50a984d60b8a853c10f02a142961e5900e8f331dec3cc50a385061b02850c49d2125427e29f85c09133127c3f244e78ca6139c22e47ad8f5a226284ed09710f1426e32d804108b1426642f8836a12f22a43ef509589421f9633990928f5f04441e242ad8f5e1f92153c2ad054e0f12236c43308d9424e219846ea12319e434082bea11b10cc84650238bca1dd436785090f122136811884ca11f1dec10e867b0cfe1e62846c68108dd422e33f821aa113070c10e50878a561812842c5d5200d420e098812b004542062eb8560a0ff10cc239507d88661a04239507b83861a0410e50798ba614ac27750778f361e745c9489f8a7e159a3dfc89f0f7d212645788489107227c4415075915220c2839c681043541c63ea88628f631ec4426506f91561fd2836c5db20d70f640c95069906e217c3f1506787ae410a832c695095d214e41888a910a540262ed90088f271dec3c950638d16418641888a910f1417e0348d56a0bb414c82dc69f0d7d416682686f6915b19dc3704809862a22b44578808a0af097415f41dd84ba1aec0ee828ea0ab188c31486e0a0a7185c30c86e0a0a31b3c3c1904f8df2413645688af110d412e09a84510ad122263d888888f071dd42f586cf0f0541261eb841ca08f02bc0c95045838a071c1e2504384ba0a4a820c0c10341403e3ba86cf201d40fe25d85c0a04f0f94813503d90461f5645587d48f9320a407987b38f661f2281dc3cb159d40e606b81a0a06f045c0cf480b9156202a81ac435086e1702819c0b103ca0a52818c2f5205940be1e68a2ea05b09741ed83c4a02f167c80b502b8326063c1ee813ca0530a8c1d6834aa04f0bac1a5486d8cae116a415c7dd0dd3229c3f346e78dce188437447b58f6a20aa402c7b510091e963d2886d0c2940968108788a047222c45a5021916a200e44588028ffb22bc3fe501f821e008a80ec53f0ac5406e45788aca03310741d9836aa02f168c2835015872a404e1ea841ca0230f6c147500f87d217ac3c4900d881a402e45688af10414026059900787be064a3edc7b30fb540160bc8089030a400e07987d511561f12800c51b0823178c2fe440f88220e7c2074fff82f217241e681af03053ff61be83e5081d) (ReplayFast.packedGroup 6 0x17d40d047058e0a0bfa91fc05f06ba229a91ec03d065607a41ef9144a47700f432c832d03dd48e601d84568af715ec83f52378cb6010422e52358d4e09a2919c6610d1546b60138047235948c60878325027948be122832703dd48b6020845aa45713542e0516b86e245aa914c64d094621fa3ddc03f0f7521fe01d887ea42f193490b52278492193c912c32503dd487e184921ea44701843f252218c8e10f2250c6730941487e32281d4a43b128c34b46a989721aa2779c2f506d937266e481711de5486e07f82e689431284237521984fe0c840f45217893e116290ac6810431484e13c83c4a42319640f7520f8b5a160a906c6172125482e32781eca413153421f52078e4a1592902c64721c641a421f52038cb607ba900c65b03d947fe14081eca3fb425c0ea51fb87f60f128fcc2b501b12046333822b040113de3e68811069513c627885b109ed474e374916522e600648e951658cda015c3749165040147de15d867b2111470608791c091430aec45051ab87f60db2870c87920ea1454870405580aa46aa43dc85b10f547d61328630a3e715c439b455d8aba11728f8c6210d7947be1fa8422a3db1c942af51eb8cde20c28f4c3010739479e1fe83c4a3cb41543a851e3876a064a306c60d220d47861aa8150a3bf19e483f51dd8ba215828edc40323b317dc0d051d78c721a2a8ead07510f243728e9c33b02a147460968118a08f00bc82351cf8c8610fa8e6c64d08b147261ec8190a36b0bdc08c48a991523c428d2c5db031d45762f8819c8f7715743dd50bd8bee068a847c4bb00fd318e63185c0a097192434b44718cf211c2823c4c521c140e63298458a04f19bc34b879b20a5408e04a8022a00b1e6c30548af8baa063a455c5b50ac522a678982291e05229615888a18cf6086210dc23f043520de2488836911f0f4c802488b8cce46d2442c51b204522060e1908e90ff10c48e4487589064692439c341115121c607c915c8e0310c43804869837242f2433c5d72095060e0bc818290bf176c82341d1837207420ebc1b903ad07560dc81d4830b05e40c2418782f2061a0c0c17903011106214844090bb0ddc8134205837608120fec1bb03f9118e2158462840306ec10041ff837607fa416c3ff20711e163ba87848f171dd43c547878eea1e1a0eec2c903b91e263ba8788821b20b408647cb905a1f2a403c869100d1eae43487aa909f21a4433481f90d2213a3dec81f0f79001642f8004907b217c41e4845911621123f8c88b0fe11f1e44587c68dff229437f480d914a203242cc8ab10b11f3e45587ce8f9b22ac3e648439156210a34ec8af0d39203e457880e85e72214179485b910a228237fc88f0dfd1a7643f869c90b3220434e461590ea185242bc8730c29215643886148b5721742d5481b90ae16aa40cc8590b55201e42d85aa8f9f21542d543af90360eba3e6c819075d0bce40382f2821b1f3c08647ab8f9a0432002c7ab0009472e33c846aa2e7015c8b95181890a4602237c43308dd44e60e0913883a719040e950cd88624332863c3f3218d139e21884e6a18710c486150bb80be42ea860c67521811c363be870c84d3071413447918ef61e423cac77b0f291e5e3bd87968433070c10c42178386085a25fc435097d07c60e081f083df07040f741eb838207aa0f6c1c103d908560e1821488af10c422b445d88621172354c77f0d5111c6219847085ff071c17f4547886e151a0f4c1c103d11166218845888ab10c422a508b80be422a8cfc67d233d42fe02f90be8d470714351518980b6462205fc77b017d41ee031907aa13710c484d51c989c211628e3c3bf07760daa8e2c0230c4a08628e1c53f0afd47060658022a2cf17e43d1486d891e21b2101c667037643b41014297821e459a148c291076a0a5a8dfc137003202d2855c67921251f9e33287e7215644f2818c3f9206146f633d86e08fdf207c3f74839a056436a3f3c1bb08561f9c41c820308c60cec8ddc56b02a146e61ff81a0a36f0d4c1e250c582a2006406c50618be64312436c03321ba418443650c98bca43228dac22906b643b6876868aa367002406c508b83860d9c845421b8386086c10c8353054d1b1e2ed86c690db10a431c886ca36308fc83951afa07a101a8d5c42b235541f6031907ca26f044c2e045598ab244da21fc429087d46160dd82028d471a8c8c251ad81ba01c210ec05f03860d9c10e5073838641ca8d5c56f08c541ce1ae9072a35301e42e051a780ba41fa8d2c6372279468e35085c0a3431a7c35e45758af215d28cfc43300c215f4238519d8bae158a454c227009619ac454519b8cde1a5a40bc8af102e0eba8ccc6930c61465e31486e4a32b0fd40cd5193838641ca454c35b0df615a639b88a90fdd15962b285af0ad113a602b84e8a3231d2c2c2445b8862116a8c7c5d9031d463630c86e4a31716ec2db857ea2030f640c6432386460c641e244e9a2e213a41adc1bb22010d5e1ab835b22d1462615790b6a30f0d541e2516585320362274d1651079136627484d90b8115d62ba85c0a30b0aa413e807b04d1460e39d8630a30301348b8517f893e1a5a454c81f114521be454886f0c29229e0e1821a906f00ac2a585870e261eb63d688369137229c44d517d80ee03e406c517b8376012c880c66b220145e634f86c0a1df10a4015843e9063)) (q (ReplayFast.packedGroup 6 0xf4494b50dd845243728fcc3db25654786326921c8f5703f48fc4779806a4812019c03324110a2608a91e082f700ec144410d82f604323bbc17b0f551a763bc869c8dff1ddc37f48598ef22162179c1bf05e54ee61e992dea5070fb49415221806a4882927c057249d08261688208a6ab19649aa52558c9249528bbc49122ed473e01991ce8af719e42bd526b87be49aa946c5d925194866122921890e300dc43853b787ea44c22aec6570ab948060209200a273010489c53b58b8e4ece29185fca5bf173c96f53b18be2181a962c5e50a364b129d7c191032601dc84153ad82620652895c20722554a0e2f49282a75717bc1fe8794a7530f2c20353278b9a4c9a9cdc5cf27354e9e3928562a74b16cc0ca45a9a0361e243c285a90686205a9d1c2d90845497e1fc925ea74317dc20187948b5712cc2e585aaa73f0efc1d981d9051d4e762ed8192a737022c0c251838e82460a85ec40321790ebe1f28259080e0ebc19e829ca7331b6c58553978cca18e489e802b10f221dc83a90e7087e16349b2434f829e47da1a6c34f074a0d32408c04b1021157601f855ca72b19e43705393861e07529c8c00721254e3e26f86bca0d3191c01a9068a1fb19b402b86e921f94e3601a864721c543ee00b90faa0d310f483490e2a6bb128c9ae538b824a048c4bf53898c7210f29c3c49d270b137c84d428b80720a2a9c1c03d25f14e0602092f886e71d3c1b9537f8cf60ac4418428b8caa0a2c0f6537d8cee1b9297cc28325f145fe339917ea6f7193c1238696a6f320ac87147df8fbe438a9bbc22300e14dd602f937386ba0852917d22f03de0c942b1521580c648529b8c7f7104d4dbe3a1857ea6db289c8005321807a4c829b5c66f0dc14da62a588f8a6cf00fc8a2509da13a4d7a9b2c04d08c54d8e34f90f091b3153446c5361886210cc255535d8ca64d729afc6630d154d7626f8458906f190c41b535b8682298a39ac43d0e6a01c29acc67504314d5e099839ca6ab0c9c0f552df81220612422c5110b8e02440c2884525bd4d4e32986510abd4d462fa874b029e160a9a7c40b102620929a6c77f0d4a17029a5c5d900fa01dc2e083b703254d262e49296a40f04d490353478292053401153458bca1dd40bc85c90f9d4d0e29f8560a6430cb49905341886210d427652df8b8e4b7a99fc06901ed4cf612c80c326694cee1fd85f5029e067a99cc4af094e19cc83f53378b9206b4993533587de1b6c812533387f6052c0cd53318a3a178c997c5c9035a41c699390710bf94cb63e5886aa65702bc0ca53298b7616dc2c1532787a602240c248bb91a606b445d53259f9636d423e8fd69ecf3d9c2488d7aa5731a8425f4209876a0ec410492b8a6473584797822b1e154c8632c81f0a63f1004162c7430be61e52160c2c507760b0298ec08102054c6e103836ea633081c8e382bea51312cc94453178d6a144c96e53158bde1e6c2008796a6271b6c15153118812402c3c3530f8152063a986c2c3047e0b1a985c67f042d4c26040818ca60f4b8430585d30a694c163d08606a607016c10a530184b21ad40488276a5ff09640fa829ea5fb17bc30352fb87e60b4c20e52f98caa07b2402c2a3100a141a888d1110f154bde1cb8420a5eb017c10a5277873649da979c65503d54bc62e8927ea5df0fb495b52ed876a0ec41d98207057e1e341b552eb87b21082974c7fd05454b9e054906ca5cb171c35a852325bd4b8e12c8276a5c317bc3cd8606a5bf12cc26852dd87d21b3c2f59058a5b7102496cc82120364ada96bc21122554b560028856a5a70fa43c352d1870243a295bc5eb256d4b3e22f857ea59b14bc2e98604a597028c04b8022a5930bd419952c7841a0da2962c6cf20b14b0e1a591110f0d4b0633d8216a56b0f7c95a52bf8bde181295ec54102314aee1118f3aa573034415e52b78d9e1e2295ac5d524d54ace0ec8330a50f0f5c1659286a56314fc2c0434983ea0d22957c0a703194ab62598506a5571b4482c52638c36498a954c2a5254f200c40a5059a0b21e228f2c67723c94a961f8839108394a8e1f88391084149ee1ff927aa54319f4235529f909a140294ec5eb253712cc94a52998db61e2294bc12103054a563c4884d0a0d4a4e29f855ea5230eec147528f87ee1e7c211528b8f424a2a946c13303214a2e1cb8424a513201c45b528787e6108a942c5d5239109be13787cca5071cbc3c352818f4249e293fc5ed0c0d49f642284cc830f0f3c2e58091024e061a93dc0d3226149e62e88606a4ef0b6c212527589a221140c3527381a60b0a938d053233549be33a8216900b20144284845908a1f62936c65903d549ae0538192a4d30a34933c2610d79499601f9038a4c718a435e501387e20e248095261807a07a292fc2070579497632781eaa4b707ac0f48617000e086292cc5d50325495e030846ca2ff19348bf52558c9619347e95253806a487c8348586a03f016480f52518226008a927c66d0401044608882fea3ef016c8fb524b8c7600a43dc87b7212e1ba443481d510220f3c12c924aa49b17d40cf524b8cce012c408918505d60fac3e687ff054549262f78794a48f017485552458c9e1a5a8e7c551239d228602d88a0a487199c3455159a2b2080286ec66721b943f687e8200a32f188c8cb51d78926475a916c65b2459489e01e9226a483) (ReplayFast.packedGroup 6 0x1fc1e280c107fa0a943688bc48e2b103c410901b046e2c8c1f3823503b21a1c0358bad0d2a09448ec92b717891a1e20788250fa2209c3e38d9b080a08dc59181ff07b61e8c9ef811b02ee050ca1790bc846f08d41648e9f12ee25cc1be947b16e108d6a0f930916460f9c2028a9b070e103c41088270ffa1fc406d82e516462a6c034897512e20c041c69463046a08dc343863b0e2a1e8c6c5471591023ac43ad87611e824f9479f86fb0d921c5414f889104b61e92984ca9b070e103c410901b283e0e345b883e5256e101454d8387081e20943e888270f8e01a44bb897303fe0f6c9e58bc50802513ca4e941d176e149498480f6a83f101454d8387081e036ca3494a3080a25dc4b981ff28f62dc41f288250fa2209c3e38821101e0e1c03483db27962f14200902d289e0ba4a4e941d28a22edc29280f5018242f40a1834b0e564f94200941ea93b046c097817728565272a34ca9b070e1014a3454a38f021e8c76054a18a963e82a4fc0691b3552760a190bca93702b414654998e96053c1b653dfa83a4f7c5db53e38bb24f8aa4bc40d292b208480d9298a9274c2c83d821500be1612a48cd67044a370aa47c51901e951ee17a945520621df4a3d548d87ca0df420541ff83fe2904a45c3cd201d520e40787fd0342067c0608143053a0eb41a35481870e0df453a41ff978a52040ff948b071a520aa45c4010ef609ac1808eb1205a1d943ad876106320c5c7538eaf1d5a389474186370a9e1bec01881d7290b43dc38c5483a9021dec200944f080217dc416819f0342054415a906083ff07fc5e246118f464f420ffd4810ef640c4a40877b0802513c20082990bee20b40cf81a102a215ac8308743069e0ad47578e911d3e0d04308866b11460e1c3f781fea903036ca418399071a0b9475894810f4547662fb840323b1520e5e2948303b20f6c3bd85f70806067c8229489290a0bd43a283c528aa47e419793e506d60984392871f0cf618c40078138a90b5214a41548985ee043c19754858bee100c8ec9485290f0df45b8548583b2350403582510d2a2eb2a41c0db178a17dc20181a129060bd43a293e511420daaa41c2e5290322047489463a8c62dc2814c5f7017e4e840cf81a10d921cac0a180c120511d3e3a78798a8ff17a49a4547d8dce3beaa3dc2f520620fe43bf8212a64f4c9c5de47f9811205e43fc827303920cbc19a82e90e4a205c5de87d3264d1fe60bc87f30ff2205c3ed82e9264e0ccc3928bbca8f319dc3a854778a6e1ad476f541f8dbe1b74a0f47c5817e4e8436487431782030c28f85e701e61f0c3e288490faa141c2d18184a7af4f5c9f25475a87a4e6aa39c1c9066151c633f93e4a8df149429b8eb49103100c2fb92c111024f92801c08b200551b612d86cd054551ae28f80f2a8d30b9474f546787760a529e5c77b17894e8e57293cb27464ea2a32c3cd27354f2e59193cb15c9518e54d81f516454a662f59298a8c300ec2b053d9a7b222e2a2fc7c7104e101aa2ec5af0b7613d2a2dc1c9066951660e39422a8af147c75254378efe50daa2ac3db03ce1c8c19845a98b520a7a3d9c7b301e95076059941ca8a7100c9ea545183ce1c8c19a544f85ee40b2a15c0d7285551360fa8f3ca65704bc995544b8fee1f62a24c1a100ee4fe2a23c81f1051086602f8218a88b0f14a21c1a1288301ec9fc543f825204bc011543da07a10329f5c5d727d550ee45382c6a8734d1c0cf4881843a220402d90bca3b3220402d91d8a31b185c8c653cb84b24f2aa1bc261078950d612b83c48cbb1aec32e543383ea0dec79c542f818250baa18c3bf076a47d2a17c51f01e950b61df83b5066150ae06a8022a85312b426f84aaa84f067c81b81508e1b0be438654218d225082a12c331066600f40f650618e864182a11c2f7004541a61109068a8431c8c3b647698e461da2a0fc3db205a411417c8630a83b176c0ca528d8bb60f74946885f032220b4363941b8252008a3d9c7b31051506615f940b0585505e13182c6a82b00ec2575409832250240c951f5a08a47d41e254138072482aa08c5f7033e0d7c3cc540f807244d2a01c3e72805503602e84aaa817016c4535409806e02e2a03c193032200dc8915405a07a103aa01c3e515f150060748de2a7ff0be41e253bfa77e0cda9fec3c5208a098431853fb80be22029fcc19f0342016406c53f7a232017425653f587b60c5c90950c58bee100c9d0819f03421d0c02c90c4a7e700640a8482b905607529f8c5371dcd13962728536a7df14dc28f8f88a7db0b8c75853eb888613b29f4c2e71d614df69d0937d017d4f9e18b83c4a7cb17dc2018798a7c704cc0ca53e18dbe18c29efc0c30a2a03d29d7c5d9275d4f7613086a8a7b71c3c9e153d98f6a102a9ebc6c90a3e1bda9eac0c123b14f4e36e86a8a7a30b2475853cf8e8a4e829e6c7b5081947fe01c91fea797030c15153c987ba4a329e3c3db026602cc0ca41e183c209529e2c6c9053d1976222865ca787110c2b253c1870e103a109c6310e7e084c1b553bf877e0a529dec31d05294eee148829504ba0b9239fc73f0e9218c29d1c7fd104146ae17a91aaa72f0f740c852ab87de4aaa864c77521914e4e23d9396908b0f4c42246c780121b1a9a4c3ef25314cf61fa93a2a56718dc9af52978c8a4e4a90ec1a9269148262f5933ca40b))) (q (q (ReplayFast.packedGroup 6 0x4202a70c39720b14cfe2eb84f50b76159a82cc0ef07fe07fc572905917260f2c8078bc5267e538ca708b70a9c707fc5729059172603bc1e5900f178a476c06085f7105a147c4bb897301b60f941be93a91d6a209c29b87c7283635ac079533fa0b22e4c54d85a9070e350282cc0ef07fe10141ea842120ee03bc1ea83ff083a0b3c4bb897303fe2f14367905907da2dc417a87390b52084ca71505981de0f541ff841d178a1b3c2f5851f059e2a6c0ff8ae5256e416445a86b50f8e2edca72906d01024cfaa72c8b50f8e03bc1ea83ff083a147c16781ff1ad616a407b54e3a84a414c6a654e1840e3cfa415c0ef053207fc18080db0f460a74173823f0496091410f8e9d1dde354c74788110c7600a44155481a9022d741bf8a78a9bf16d40d154dd88ca12b2a6dc263013a423aa6cc3e5080d535e2c98b8ca02f1f0c4478849202d535629f94d38886420296bc14b25ad534605f875327c94f669ec8788a99307140e182be9bef3db478882711bed516e197945b03d9531632a86bea9871cbc3c5421385ea1c8c38f82128e731dfc39c54c18a7e52f62eb84430abd526631086bea8e7052c0a38022a2bf457c02f82bca7ff175c80e53c58efa4ffa8afc2c3057a229e33d88a681df4f140ff80ef01b6457c077839928e5427e2eb909e9a7b352469e82251a75521e00380d8a8e716a469f523580f648d29e2c39701dd4cae2ed83dd265538ee0fa8e3aa017402c9d1c3cb081903be0ff80db27462c8c07782e315ca2e4c12c83e70796103441087fd0bee100c9e294bd16e14f163a28f3f0f3207cc9e2541ba7920f742ed885f0d8e506a077d3a30f3a03ba9d1cb2327465312a0dd41b272d4e8e9048bc4925f0feca4c41338e4a176409940ef925e4f3c077892f03fe02fc3649403290e4e8aa2dc32f0cb20cca077c0ef17254f563618ea8a64f0fec1b552d580c20542106c3fb041944d617a91fa925f07fc07780db05e103be07783dd295904ce099901c8fb70cc432a94248b5301a454d4273a89609da077c0ef148107ee1f787fd0b5103be07781ff01b605e40fd8405079a2c8c1f38ae51ad6096413987fd05c630dc74f881706fa0ba45b887db07620a74a2994c28f8b0fa420641fb8f8a2e4a0fcc1fb03f24b5236ccc3d102d09ce1e987d30fe6060436c82728fb70f4c19883330392046c3ed47c596460f5407781ff0f8a0bd419883330392046c5728d6b07a624ba3fcc25904e51fde3ce93ce8f8b2c8c1ea80ef298a0f4c044825916e20fac3fb8775178a1e743e247f781120f4c0bc87f9023606043e987d9102e1fdc174947304e524be12c87dba982060236cc11b28b503be52093d503fe036c07782e31d3e514c7078ae50112378c89a8037075f38940b48d3e81df4f540ff8ae51646532407742f185c60a763d18eb081df2f1404483d302f20c040778725264d03be1f7877504b21f4c3ec87d50fb61ff440b87c70fee208c151829d037e03bc13b82730db21b5402582230c8200a40ea87dd0dd2461417883af125e1e92989c3ef01864c4aa67c4c32441532e1f79312a7ab4f54520546b87ea06829eacb232996531404493d528d6212428f86d3202e223aa66c5d709d94f561fa93d4a997290459194c504b202245e283ef0da2532415187fd28d553260618b22a98f17d40a781a2a98b07fc572546b8f8651aaa61cf3f03e60a72a60d44b04e535c61178f3a9ad72b940448a409aab35ac6aa822f1ae152fe2de85b30ac14c269848d411d2608ac75b54bd86fa3a7aa0fc66f283d52c628a94b0a96f1f643e394b1818603ca95dc25d05920a3a789c5cd296d3c0e7818f132576360a781d4b1045608c478152958bd64a52a5dc2f507f20f12a5cc5cd079a52de0918182a96b1494a59c5371d494a46948841e9e33362c7a182231e3152c66ab82251ad152be312862b0dc152b61fa8420a95719ec371470d8a861cf438f870ca95307d474e54a7817e1d6c9f254a59d3a0d0476054a38d9e3beaa4ec47b1b5152460618e16a8fb05147345469833e01640d0545187b604bc056818ca88b16d40cf543597b2320c1198c8ea85f320c637822717b1507e3388798a7bf52446bc53a587b64fd4140832527494f1e2ec93c6a7974f2c11682271d014f2e69e82211a754c269848229044e3522984ce97046634f218ec31d07894b1e40787d2a23320c488c52a99ea235e41168f0e9e8307d41bf8d6a9e7f0bd43a2836a91031b4411bc7a328f907fe0ff8b93072e08da3f8c81306991c5695483488d0f4b04985879286db002c0a8423783fe08dc5c983db222d08de1ed81ff17260fd434382f5286e08dc4bb897305964cec5918bc10e2a2f141f786d10bd2515439f934906da0dac45a814b03e62294401829f189650d238ac68703fe2e4c16582f507ea0f6c06d877b0bee5112343c1ff172608dc34383f507b610745c983f50596518c83b8715042a4c0c02f819a8e2b2c8c5e286d10dce3a62343c3f507b6108225ec2d5202908de0ff8b9305aa0fd480a423588ea1a2a0ffc235073208d44bb897307b607fc1be8b7105ea47e4a2a871f07f650dc318873f041e0daa106c14b258d07fe202840f10421ff411b8b2307ce08d40ec897712e607fc1ed871505ea47e4a2a832f0e3e04bc094868700d62eb434a825103e608341079103004618c404d84bd0efe) (ReplayFast.packedGroup 6 0xd7ca3491db017e1dec38483c5057245a40c682c5214d020e0418715028136066fc8d8081db37f407580ed19fd37f66fe80e71b2127b646d81ab12591c5604190e50b520fdc1eb8421250e108c16a837507220e5ca9d95372a7227b417583eb03ea4e8405f91db0e561b2406087148107020c75854878012521a041c083043e16a406d953f29f60b92a9fc5a921ca0b2c06d93cf218954f6a7d82e2a92b4f3c2d44709822a1c2417f513fa9f60b82872c0db21ca10140a08083043e4fa2872cb93227e16a41fb85f7033e51a48ed80bf274203bc041821f11425254a7d842506be0b143ae815121ca002c0f454958b52476c05f8083043e22841fb85f7033e4e8406d82e1084a3a441af94628b5316a45e254838da63e52976c5eb0186520a953c3cb25b54a6ea4a8408a217194439445a98b52442c9764ead87da17ac367929a8b5316a4a9e928716461b441ba83d707ea108c16a839116e2518c9538b7105d63ab2953c3ef22222f042fa819f0342050c0608347254e0a82a9ec5a907ae52b2810d021054116a6976913f07b252b42d48ead872e2d522d4c0db25da3ab489f83d923de0b84a56837507ea0e444bb89730b522dc417586cf0a3e44445e085f5033e06840a482b5285636e442f853693db06944f6553b834a2842756cead227e4bb2a9cc1a5140154de0d28a1aa87317d4a1c541d87be5072a9ac22b1e8554ce1ce94811ee14eb62ec83df015a4eb2a98c44709e94bb697685a91aa54fbe06d93eea9870fb4a61551d82425472936d26d25e6451c89c9261267d543e1f8950ea5db087c976431587920c52976d2ed1789515e17d9456a5db03bc5aa951f25d954ae4109523a036538aa8bc73d0a8615faa83cd83090635fa383c67d0e0d53d612c83cf0f9947be1ec91eea9071b6ca865457872644aa9ecc11b06294f461bc8314a5db4bb404151a1a0a64682976cb931d5b0f641fa839b084120de5db86b515c9020e0418a9a8c230e0ca029204854b14dca2b4083a7a2020c1528611080225cc16485f701de036c83b8a4116aa25dca41851f23b6067c75280c1028614e429b92ed16e20ddc1f294d91d3e4d3c41188270ec21f543e38ead2a4603d437d8443106e3a82976c2c90802081c9ec8745072653fc97682fd03ba4f82a41c3c9079a28429e8c2a527a2020e0418a9aa69f0ddc9a7485d8bae13d4a9884f28eef195435e45a18032004c06c41f98e86456a043c7450f31020e52080ef16aa1844a8b950716462dc45c983d107d61034411880b0faa208440787fd10520ddc175897512e217dc20180ef29ea476c0cf94830242481404180870182050ca9583150b4251b442e86450eee1bec0fc551781de2d5430884032a0e0f441c9874527ca1b245918b9307ce103441087fd29e6541c5c983d107ce103441287d1104e2224411880b0faa20843fe833b0c2217dc20180ef2a2e53d48ed933b033e04840608bc1028605dc18a83110542164c03280e90c8a080c37c5531888614e21a5c379069553de1eb82d529ed52c63e394b0aa5f00dc09b54f787ee1e74a7b470b8e16151417f46118c222a6aa96c2fd06d54f66164820707f2415a889c3e927b144461f694c30e5e0514889435187da44441a8552b90160baca8b8310a99315842b1872108b1442629c8ee691030ffc313862d0dc25322308d1091102184415255298c4e18b437055278032002c05b5525803202da884c88122120a92a91d4e9177953d61e894f4a2130fcc1eb82c9221154861e6840ca98717a4a615475879a51d2440cb2311022f12a8fc3c9201d54760928a369103541c440551b8bea456aa5bc3cd011652dc9cd5519870646bc902551796aa54561c18b92aa271b9c7ca5511a16e1dbaa87c391083d541ea838a9aa96f1494a5b54f3875a0ba4a79550d89661454283550b8d9e1b4c592550983b602c41485507a23e0a92a82c14529e1540e28f85008f931f2420755018e5653fe1c9836aa9fb14dc6f454fb817e0ad48ed474f87fa1d3aa7cc6730c61304e36985069823304460987cca98f0feca6352dfa5c6512c96f54f78736107aa77c69504a548d61fe87451ad71e743ca42a595ca0a945c98a411ad603bc5aa92350706103a91ac3d301de2d5441187d529e946fe01b91bea0330ad417146d98ef6100c2fb91db017e0b140cf946902a204541e282b9857248d2152ca9b148235ac077839b054a2dc436c8b23059e2d541bc8e9e8db30fac572825916aa0bac1e8817906f204840c086d90fa50a961cd8a4115ca35aca7782a516460b3c10390190eb2094aa77c39b15ca53bc59182a584b21fdc5e280ef16aa0f440bc83f50da20a943e994f582420602152c3ef0eea406c3fe8817053e0ba40f9892f054a0daa80cc207059e0fd480c54f386d607cc14f54f187da1cbc8899282a9df0b3c21254ed8c9e07ba152c72b178217a43c542a1854a0e9c150534fa69e2172a75c7210e3a4f82a74c3d10b9a049c0c154e78e821a5a901c0412405539639086308e3710dc218855e8e2f038c69f460f8e36183c38b54e387d24adaa70c3cb04e94f8636e93e086db07fc1b680b8a0b3001c09c5017a1b6516a415c333007a0cc20ffc011000e02e2077c0ef03fe036c82c897312ee2b9428f94e11056529c2fb91db0d920ad40608ea50a6e4a346b58a41202e03ca840c451026a)) (q (ReplayFast.packedGroup 6 0x381241acfb5045a372a3d6d1632b2a2ec2220cbbd299a2eda0e6c1cf0c9a192432786330eba1d540e68f6d1e2a36120e6c1cd03961ad47b3822d1afa362422087ad0c1d20ce79584911acd1ade326864f0eaa1d6435b87139e56152c79b46b78c9a193c3ae87550eb2526c309c22d2b3e152c6e841cf9ab21a445bd86930d222a143ac87550eba1a44327864d0d264c441c0949b0eb21d543ae86910c9e1934349931107023c943ac87550eba1a44327864d0d264c441c081cf03961934324864f0d2218cc3ae87550eb23eec7d08fb51ee210fc41988351106225c38986130d6e13242618e051fe603fca4f89c89e47100c0cf4f1b9e46152c78d53118c662d04ad58a8506f64c445b255ab9f763e84792949b006a183c3d6843ea6231cac3a5874505ea2ea45d794550bd20e1c1f4903b262156a693d86e4a87b3ffc0d7943cab3b1f54ac4c863200155862e992e0a943174c303549ba9423eea948c5d709e945a6a4d92d29b3336342a58d989ab31d643ae86910c9e193434995990d0a1d54324959d1ab135be1108d6e9af335f423c8d7e9ab335644e49561168201a41c28d41034a56245174d59a52235e456795611682072c1c2916902e235626bcc42505a635e2acfd59f1b4d569e1ec85a8ab4b16ec2d8855ea95b52b421283d705c13c2e7858d611b2a08846b94f0bab4a08b41138f0aab4b3c7c1118f4aab4705cc6a54f15845a3c52a66c5d70abe16eca6680ff09e956862eb855ea2c714bc8b14d799af21244acfcf2b045a3e826bccda71ace366c23c82211b6648546bc529185b24a427f9cd5d1fe60c247d8505980264162948c3d725215676ace817509223e82acecda71b3611e40b08db3233e34e2ab0c3d52ac21082accc7550d2619343488a852b3216642c98a931532566e2e89292ab2b1744aca5599950a166c54d55978d6a294a8b1c5d322c6180aacac55f0b6a181aa1cc3f528714efe2e8901ca6a70f6c0ec93bea3474d4c35e877f234554161759504ab27146c36790010dee2224432559187d24b6aac7c37708111e4e2008792ab1b19cc2354981a6762602ac5c68d094920763ba8259103a4d227d1cfa30926121c7b94f3f871a3cfaabec3cd2af956261ec94aca7a709949e9529987de4a6294bc031252d4cf61eb933ca43b0f4490e457b80c215ea925c22b24951f9e02b87e6a3a701648e951c180b247025bbc59b0b2e2ddaabdc3cd2af54946392871b240e47b49288564ab0f16442cd8597173d56161f483e707ca2bf2ac1c59b16f556063dd832eaaff1724471418587a60612abec3d3159547160e191c4aaf746bc0c2557990c617f2abbc011000e02d2abac6810c61271e2cd89c6aae7165c4cb5571a11615faab7cd8d08f6363a7d1cf7708fa3df27cecf9d08fa3e8aab6d56d15021624541556d8b2a163c547556b99fa115aab4cd831afa11ec6bf55678b7616c42b15565a33e0672ab1c3d30305526ea4d88b6aac30ee41d88330aabf17941f490d0944f289c207555d8032002c05c4de9899237a2aadc113027155667818f09191e2f641158c6eaaaf0fa486455558b8e2a3287fc3d521fd01ee03d83c4aaa717244c5545b80160bdc096945aa7c70f749f151d18a824742753cd3f1d4e08ac7485551816233f4278554fa87e0642aa6c3cd0309192e325864f06615006326845a9477165c51d4f3b8b2e2c725c2c5970b222e126fcc5970b222eea6c0c597177d28ce2e485c70b8a28ca67ec04128012a562cb8a9481d73cec6c08df901d633f2aa5c3dd28b20ccc19881c1287d552610e857eaa770704a9d5547814a008a8e8c2f723a155169008566aa8717242e38a34aa834f94201919f033d4ff61ed93fcaa7f17242e28a38aa7b0ec43cc411987720462a9dc1c304994f9e3ea93b8a3cf3a141388eb89e93194c22a4f1d87fa1d34a964e0f879a0f2c4fb47179c1e1c5c7524f0986424f9a6afc77b05ea479a6aacd5f1e3a3c2411282311aa93c766af823304523552784cd5904563c126afcd5f1e1208841168d549e133d241118d929abf3c7478482271abd260e2fc81b5028206a44c1540187b600ec01f93be9e773a94a008d3e9ad354ec79c8f3b046635a2a9dd53b1b0608a46bd553b8456089c7b5553984423a0aa9bc3cb121554ce2e38b82a9cb0f74a11d04528460f12a4dc84f0bf952560fa8f46a88702a49ce434987d60d229f9c5c70b8a2ec29f7c38706fa26424e3c597138d4f661e589a08f671ecc20753a580224fca9a7c5d924d51c7638e94e4a07b4ee481e93a28feb4b8c3fa9348a5bf024435a92dea2d33a1492e8eb6a27f096414f5119a28e13c238ac71523dd431638793d88e130baca7a46d9a28e49840c645a98bb2064a1cac3630789020e2d48403279e1dec04185f7072a47bc384819f28d2036c87281152a660f7436c83c5205a510a384c3950b52020c4bb949501b6431420185f7033e0b14a348151021e007c9d0873b017e1dec9f093ef0d26176c7c7818f0e12509a7c9c1db29351c2626d84d71f261bcc7c443958b52100c2fb80830ef60e54a34819f0e12439620193cf058a0542384c3df022a043c8b4818c872b0e542d480db2a790d8e1b187089bfb0f949a743958b524e8405f8677080617dc04180db07b252b48ed946929f61c541ca913f274a446238ad3a107b252b420185f7033e) (q (ReplayFast.packedGroup 6 0x3f464b916300061dec36980d3161d1dcea4d8bd880e71dcc0398be917ba193c22f80030efe1df42dc85b30b7a0704395855f0afe152c2b68b9f12be1fb634686308ee7013c91d8bcd0ec605b45ed47138efe1af2001c7730e26013c9018475245a000c3f692271036121441ecbd102e62f6a40dcbdf02e2310a389c00326ed13be02785bf0b66526c38984f489db013c2df85b309de0a2c27647ed8b6616f49d347738ee6000c5f18485197d1dce001849b09062f7a19ec141130627040d38988865b1c1c84d40038ee60cb411c8475009e126c659909b0f7e4e043838cd9000618f419e8cdc8f7f08e46474707809e16fc2d993810f5a13ca001c49b04720cb46598ff30cf2336c2dc8433038216cc3bf85bf0cb61c1c66f873718f2197c027920104d611d4916909b24064e1c43f8cd917f21a6c19e800319b90cf60278093a4760cf2001c0270376152426083010df61c640358891112a1e943df800301251dce1968bdd1fe619e45f3847504722f8c3788be11fe619e45f3804f2402196c11c8be307860edc9c3887f293e0a4a196c48f047212445f142398382193c02b404f809e0cb43b9823919111dce0e0804f0e6e19543408239047a323c649877f0ef61bb43708c968e6f1dfc3be84332ae91bfe3bd86e0865b0cb4027823917b10cb60278239047a0cb464746d78efe1dec8de432d809e08e410f877f0efa199424386d70862196c878832d1d0e1bac3bf8c93271e3232375c6f1192d0cb602786d71fe619fc11c887721ce0cb236bc21f2726013c11c8c8686cf1df43bd867f06ce1d422d5c03d246114f60b88c32848f12545f0404f809e09141238bd889fb18e424990ee848f013c122824689d305ac60a432da302326a123c171187104363ad8ce0809f091c027810d065a1baa21ec4ff180e0164853433d82d63072196c16f188d091e34781c10c9e015c123810d0dd61dfc3be8ff30c6232242dc83bd0ef60f042de832d08fa0cf41b58c9b0d2a252c493872f0afe250a19ec32d08fa16cc2de87590eaa1a542af89410a9633d2196c32d19721d6465d432d98e6087c8bd87ed107a4602086c04f17c6091c5ec407397d61d645f640578efe1df421994f8809f1bac954821f0d0a094c274915917aa2f7431c805717be01cc000804f179611cc5f58341021a490c23a949f248e2f9a086cbeb0c72199c10f877d10f221dc83a889b021a15ac39b86fb091e21b45f4843f179a1964196410d80c256ac83f407380ae2f7c333821f0efa1dec86e88770dd20d6c8c28beb0676486a02bc21f1ece18e423d805711162fac214866703762f1c0a187730ef621e443b887d20ea1ba48738201230a118c14c833b067a15ac2f3916117ce13fc27e84f90dae2f2c5f0886f00b245f407e91650a7a2f24039802f000a10fc21e85cb0b56206c08691cf0dfd0cb62a4832d0e5113a6375817509d156be15a86e6ab5b01643f344e9ab5a1a1412986eb17aa3fcc10f848309d22fac33b91d6ab5b3fcc342825322b22f7cad5c67923af527c5f3515982ea1bae3758c9f1fe6456465086730cf2094c8eb8ca4ab3f05c461f51598dd6327c7f991590d1e32928acc6eb193e3fcc5ed8c710096087c342848722b2094aaccc02701d201c2600c48700961dec43b86e921ce080423182990ad61b9c65484ff180203f48e951598cbe1deca4d8ca70dda32a474388770dd24562375c6eb194256646528bdb043e4e4aaccc24719052c3e3678b0ea95f1deca5746eb8efe1df40e084330dd6329432794f88dd731c40e092a917b6012cacc8cad08661a1412986eb0cf2475e65486ed2936329a375c6390cd62f6c214804b0376087c3bf877d0ef6070431886550cb2329c65591d70df621e443b886f0dd21a6c10086eb19515666219821f0efe16fc3be85b90b661dec8cf857d0cfa1c1c23a87510c661a4c19d8203194956563768ca8a99b132421e549b8efe526aa62c77f0ef64e52a4fc77f0dda2f94a4dc28329894dde9bb8bdd090a32ba9bbc47909222f7a988c7470afd4aa62dc83bd033d486e33e857d0ea132f663b80571979458e2dc90f9877a068287bcc970de232327f9c77f0efa0704218865b0c611bae14c86ea9fb719943338c749f7748b429592369f63195c9df4fa1a74a4fe27b8c6b5139d3d9e31c847b2279190e2a586430e313cde20d82de9d0334f4118822b1d013cae0d5939a9e2b0e8c1514e058da243226b5c3f71ad537462f883f5033d075e018864503ad220e1ed902d286e1b9241ac835110636ca6c4c1611a7115e62bc92a09acf036c29a4d598eb219b40ba81731aa534be0e686710d2d341e6838485092e3f6a683cdbb08fe36ca5d8d2a9044e08846b3488389223f2241ac479090a369a419c02926ed1eb614092008e270a04a09466d8eb21d746cd81711d81184e33690f887030a6492741cd839a56620e7d0f703a907360e681cf1ab2193434887550eb2560c2cc8b892b2a2e4a0e6c7590eaa1d74327864d039a526c3098712839b1d643aa875d0c9e19340e781cd0c660e0235bc15b1a5d183e7428e9304463502293cf990922363a220c03503ad0e06acf84911ace366c6e880350702183c87b81d6839b073c6ac86930c9a1924327875d0eaa1d6413586b71066073417388350d6a09c43d684410a4e220c1168dbb2436341a441cfb12436) (ReplayFast.packedGroup 6 0x16f4917458787860ef4aac943489df1bcc3778cda899313e466d410d89f2325a019c6f317c500be019810d005e2f8c11c8bde805f04340198587197e00bc3b28cca805f00cc31f868d00663284327802f0efe1df40e086310cb232243278033195e013c27791ff11ea13245fa4659809e07043be877f0c9e18c4007920b0042007487d8033195e089c6448c7509de46248ff91c5180a2fd416684c901ba230231fc003009e18fc9bd8c888c7f32841de83c10ce219d4663894318e9161e11c810d09d305c4623410d806613a40868caf298a32da086c4e9021a161c0198bde8b0f53145f3410d89d200cc2c38cc3005600cc644892718ea3f6c115810d02ea3282086c033000604340498cc48b0f13a4a628171189513a6376802e821b013c3be84e8805f00cc01780739982526c644402f8472222c3bf877b272a00bca4d8cb519c619845f2802b00e60432276c6cb0f49043665a8003009e024c674923b10da307a049d1d50b0d01cea4d8be5112208ac63d868121764aa2017c1c1005e01cc39b8655192501ce637822b0ee500be643802f0c72000c9198c96805f000c027887920ea324c1458bf1005e4e2426088ac806700cc2768073021a024c666877f0ef6323432c8ccf0dda334c44d8c7704562f82049c03309da193c389864f021a024c019845f0006013c3bf877d0382333c37f86310ce219d466b8cbd0c7e2fdca098281191918fe31f896f105e439c8b846ff821a00cc66786ff19a6024c32784ed009e1dec3bb91ff17ee1324367895a8eef043440d46ff8efe19bc37f410d8efe1dec086936b021a1fb4647877b2b5e1dda3f6c10d0fda249c01984ed115a01cc3798c7b04562f923f6c03309da22b43798c928eef13ec603410d89f201cc0868cdb192e2f9c27d8c09231231f41138ca9244e30840b18c4a821b13e401984ed115a1bcc6714093806613b43bf810d1966193c049810d196600cc658877f0ef61bbc9b58cb68cb31dfc32a90a2821b00cc6588073009e13e427d8cb718062284639822b17b9024e35e8cb480e700cc03984ed0efe024c3bb8cb4812700cc0398cb101261bcc65940938c9e00cc0398cb10efe1df40e086ef196e19bca57863080e700cc2768003009e1dfc3be81c1021a024c327807309861fb453f4073812601cc019804f0cb21d8c0b68ca28cb3046c2d985bd0ace2702049c10d00e6046c01984ed009e16cc2de80930cb2159c47c86f3138333542a88a9291f3333466e84c30aa22a22049c10d006613b40278093199a130c5464093821a1bcc086863f0066000c027881b23fe2fdc049896e903700cc646410d806613b43bf810d0eee333a086c073023600cc22f8003009e1dfc3be81c1297e206c32c854d150223e4086481b80e6046ca5f803309da117c001804f13d2206c2a88a81094a22b44e049e98236013c1db85b3010213140ca8a89024627a2049d07510f23d9a039c04f0b6616f4039923b0abe024a40dc04f19d20a2c5fe4093809e01cc01e803309da117c001809310362fdc52d84a914fe132466792f91919296e027923b19aa000c3bf877d0382193c5398ccf09921fb452d4a738c9e1c4a3f6c8f50fd9206e019881b1919296e2a58a80903700cc22f8003009e206c8ff496f805e5332456c77f0eed024e01984ed115a130c262896f01252706327804f0efe1df40e08ce926d218c4337898989f2338a4b7c04f0c9e25bc14591ff192525be327877f0d7a2fea456c04f006613b447a800314fe117c3bf877d0382129432787ec80e700cc22f8003009e0704039881b8c9e1294542407388be1dfc3be85b90b7a01cc2bf8c250ada23f4541810dab1618c2039cc1b0efe1dec27c88ad184100ce01980730127117c001804f09562a12019c073009e00cc5f1809300e600cc6598be319ba45dc41790e72302337c0ba810d194900ce0198bdd045631cc6438927293632dc3768cb4806725bc039804f0efa262401984e98cb248ec19394bf0e5100ce039896f1312013c01986ab0caa526c44a84e90ee500ce2de85b30abe01cc22f84ab000600cc4e08c98806716f42d9855f00e6117c25580030ef600cc6748be50a9608ac5d28c7b124e1b3c67140338b7a16cc2af807308be12ac4b789890066296c40d8be894b7000c4e0c54b174500ce49391d70dda249c678875b00652626a1a8bdb293608ac4488c710dda249c654496f80e6117c2558003009e16fc2d98375046608a4a1a8bdd17aa1dcca4d896f0cb248ec8ff94bf179a13d45e4854d09922e624b7c37502c22f3c845876c92bf08cc542494386d6089c53949278efe1dec44dc2b129551dce3b98be4912b00f49124891994e08cc5f2488b99b2526c647481b845631fa039c64f00e6206c448852d0e261a340e0877d0efe193c318801d21f616cc027800f29da49443bd86e1112a226c49386cf1115249e65b89018a96259a44dc89b0eb21d5467a489b99e61d7c67b489588be16e43bd85bd0e5615b42bf80330d9e25ba019c003009e32dc6718ced005618fc8c0883b20ea161c0198ceb24763082448c81b00e6193c027877f0efa07043468631119201a4480488b8ef625f240dc81b1122222c027864f2336000c1e183bd0ef6430415f8895285e1d9464e4895950e1b4452d4891809e193c8cd881b192e222e27785349037013c327919b22c6))))) (q (q (q (ReplayFast.packedGroup 6 0x223a1afc3fd0bee067c9d0835f084923d647a8f9d1b25250e010800f07be029c9a7813d031924c629b8ede924f14dc7704901aa461f4a308c1a70c2106562ed80a9032923761ea88dc91f3176c98748f5aade121c2498f9891bb0bd41c4833291870bd41c483f106d12306461933d11822372461c1a9034a069c461933d126123561fa92f6918306d446a48ad8732076419a489ba06a10c465d84370abe2402449c435086e33d42e048919aa6088c74e488daa1a21243e9488ba796183a439c3fd1e7d20ee2cb89668fdb179496946eb8eb24f922abc6b51bd5038637590050dd655842ab85310eed037e06f80e11a051a6e68580e71ba5155e00786eb0aae007405b877b11921a6c41d8df10fda255a41dc00f003a02dc41d91db002e007406c94fb1bf520ee4648017003a039c06f8d0d01b253ec6c547ed8116238a2abc5d50aad1efe16590668dd718ac31286e10f7e1a1411e882f0a1a20ec4a4897d12ae14c42f586cf1192222c44688730dd61fb2446cbe70d35222e77d8dcf10e7038437c950d103f207c446483b905e18ac31286e10f7e08f430e8435086210dc2e9852b0d2e252c10f86cf0be2181c2e0875f0eca000c65b8ceb1952494c632482f886610c4253877690373fb47f184fb1c3d1fb634d8efa8fbf1e6cad480be8f7f4d843bbc23d12911dce2f685808e330fd4920459587e643aa2c7c5f10aa7175430345278ea602fa11ec43108661c643a4855308ea189430e848509221a5c3b98527106a35643af8fc71f8a25dc37d821f0922121421984310b1e16544398f53047a3c9c0148645243e0c24a424773886210cc38c87490eca20d23a4c485093612447df473788f2120c6d047198e921c64218843308f2123c39b8daa8e93154c3a4858f12ed1d264b684330e3211e42478dab1b6210c421b87490abe16b46ac857e8e931c642a585530b36258239bc75f10691c6621887191af918fe2f9863e8e3310c46a184310866189423a8d9d0906368430e8697049605cc6c64713891e36aa2a9c553086210cc9bb869b10691c1e3ce933c8dff165c4a746eb8c56189437086cf18951a6e21a84370bfe18042e045538aa610cc218869a8d97124ca4e469b8d36367423f8d9e8d37122423c8da88aa712442a9467187fe067a32cc2d703b20a4231fc433086e4dba31ec08b24f9161e1f4840a898f131c76445578ef617bc81a4553886610c424b84851f7915361ac91b6839f191401a81cf0c8513be092812113d510fe534812313c5011e02380e3093201c21c0c04d00521f7a19ecfa32ad108e61ec93ae809f013c73285711db1013e2b7856d1cd100ce0198e290a9638ca019c54f0a9a3b32017c4df0ca211542ab8553234617fc2994027806a10fa001c003004e00bc651817517c100be0138003009e00bc901865b0b6616f419388950ac60e02001c02f0472000c24e80328007013c01792030006137c392923680670cf4019804f005e480c0018ff32402196c218877f07861df41db85b90b7a1c9491b84e105264c44277823304522f5487891d689df2a4c2c68a988473000c027802f0472480a19ec033009e00bc001923b067a48b4251816d18390cf6027802f24061c9400142398e4a48b2019c04f000648ec0179203064e305c0b58bda8007013c01792032402000c32d88950b6616f42b18fbb245a48dc296941d072e1dec3d1833d18b1000e0178003245a128c264802f000648b42518ff3006608e43b9443d8cfe1db211cc76d0cee18f2019c02f1fe6000c91684a3246e137c0ba8ca709de1db2001c02f1fe6197c02792030602000c2a482390946127421e8bdb194a32ac6508637009a00cc656867f18e208ac43a88771906439c6008055185510f60178239093a128c1db804f24060f04199812d1fe6000c2c386770cfe10f40ba8be917be2f9c5ea863702c208a427f8bcf2b5a2f2a21ec02f1fe619dc1db804f24060f041998cbf19b6058461687490e8e10f22c3c02f0472128c32c4239809e00bc9018ff3270a08e426485872162013c001895f005e3fcc33b804f24024e141e183b70cb621fc8eb82928c7b1bb45f345878992329c85884ef8cee565211cc02f270a3fcc32f8003047219bc338867509de2f6c6508ca7195232b4638842b0d3646040dd883b195618f437d886e89df0f041de86710cea0dac0ba85b90b7a15fc5ea8beb17be0d042b68b62899332940ba8be2870348dc3838c8c865b11942bf410d8c0a1e8a039cc890ada326a019c6fb22e2224c38c4027806600bc0278027021a01cc11c87bf27023362086c04f005e009c019810d19824e04644410d821a1434017832d0e0e18fc91b410d821a009c1c087bf19110e06086802719120cb60178ff30cf21baa086c033005e013c9c08be502ea329a013c0330a1a00bc7f9804f08be009c1969381131219bc25640278efe00bc218877d0cb6009c8788ff30cea1bac264402797b213bc0268033005e3fcc027920300061dec6498c6f05162fc4013810d191e1bac2c380710f6e1ba41c086e6821b19bc08644ef8066013c0748c9305162fc2019c4ef006600bc2778ff3047219bc5ef84f917cd196602790b1240513be0178ff30de613bc3778c8f0cde325a277c50d005e3fcc1968707246e18fc3778659095a19e427746598cde05d4654463f805e196c020804f0b66) (ReplayFast.packedGroup 6 0x21bc36b8c5e90df000c117822918b520ce1bb94d88daf08bc1128c708dab33141848ca089932d1c35a8ab680e713244878073021a000c1db85b3078216f436b8bdb17a61b54697875f06622fa418487110cea1a5c326855f17ba152c5a6471197d6000c5e98bdb077a0f045ea836b04424d6a36ac2410daa1d7c5f446d597aa000c5e98bdb0efe1df41db83bd07821c3c18483310daa1d645f546d5801e1cac1a0836b123a1b5236bc10d02ea567a039c4c9121e0434388875f0b6616f4039864d0abe326436b8bd9190e152c2488b3c80e71df43bf883300e6189c34b4073801e1df43bf88330eb21c443af85b90b7a015c318857f0cea1b5c039942f14d520ce007953b0da91c4600183b707821d7c19846d78006320c62e830919310c2e00186d718be319c1858c0e8daf308c184830f182d1b56347919889d3000c634830718491326264810d928204342748be28a7b012c41944ed8cc621b2086c941121e04342768c6f17b21d6c38886d70462326c24d935f10ee439c8c0908d191113b638881b90dae000c3bd81f30cce08945ec824f0ec21d6c64c8c9b0df6126c4788a870d1621e443b886f0dd213b440886d5192d13b6873877f298a322487e86130cee01ca086c90f021a1c4436b841b0ec214f4276849b0efe120c2478bdf17ba53145f386ed17ca194c9c744ed801e089433385b9077a1dec345887910ee21f484b86e906e2250c0d0819f00b22fa494b8bcd021e1f9c5ef94c508de2f9c31384ed124e2f7401f942a928708940258029102220cc434829901b642a229ec9430a791c460018c3100061c424a1c23f0b720ef40d0819f00b60abc9b9471182e22f4a36bc7610e21043648789410dae04346478c8d092a0434647800318ba31bc112824f15091c46001863b0c6e319a123c49b048d1b5e36b89410e2243dc6474711921e04362dc85b30ef6106c08644ed806a425c0ea9075004e06e4214877b0e2213b45d749418eca243a29ec53d17a924de36986cf1641249e3698b0e923f088c5f6491b8ada2ea2487cbed02e23162484c10f23764d92483c113206e23f61d8819091c7147420848d9801e0264aa344ef801e0284811443f89de10fa464c8c91522164454748c98b2e163454b482f970a20ba460c00f0caa4d8a417cb870b1a2e3238dc59715b9196628e90d08c7f09742c3462b81a60ffc12e82cd058518761e483830815161e1ff9272886b1d2c4b744338bea2e92007c00f123d03862f78790801f18fc070897d0c7e17e400789eb08631e8ca5140e181c225dc00781b5126d08f61e68586801f08f4315800f086a0b641eb80e10c3a0fd420e88c1086610c44a48765095518ae07089770a36187441780e112ee10d42f183f5001e0b641eb841d2afe17f41cd88610e36406c94c891a8c3b10d4315861d25ce1962417c9c112f9196635e83f5001e10d416c83d7083a1874053894322020a4432c88948c4b16b49fc4435919203844bb863f086a25f4471800f201223641fa800f07ae27ac312882f0596097486392a507365062471c6cf11b203844f5892691b303840d98976905f03844bb85292afe25f400e891a8dff0b2c14646c580d203d2360c5e5269100761f78e04802f0fcc1659056801f003c00b80e112ee23244719331121d003e0708017001e1b144bb400f905e14340708977001e00742e4862b0c3a1afc4878bcb277206144ab80811731007600b88e2801f03844bb882f001e14b400e402187a63c4a00ec23d1211003e00b80e112ee1bfc007801d017a18ac30e86c1004204e421888fd120e38bc46c8ec8920f18ac30e86c111fa38bc6f581230122241a47ec5970d6a241a41dc2cf13d1005e00b80e1107625da46ad3df044608c47af489191223a3a00bc5d9002e40d407089770bea25b2454c8a9128208846b8489b9bda3a2c1388ef091273bec76d84ff1c3120761f7881c8eef0f5446a471b87ea27ac31280d30586465416083b5247e1072362c1a911c516261ec9116886f36ec1118f5a886b038428d8976802f03844bb80170b6618ac30e86bf26821b1200bc5b921f20384315861d0d7e005c2d98435086210dc27a80fb26c214e221bc0e10c56187435f8b9f192603f429b441f87de1b6c0619294802f27ac00b8777086610dc3af841e886f038400183b70b7216cc1e08977086610c421b871b1126259c3b287590d2a0cc42bf8589000623f220fcc0b199613fc6784017876e16e41de85b3002e007420f80fd01b20b3c44d88930ec6108244dc61d00060edc2d983c101c225dc218841b0ebe1d6438d942512ce226c47ecc610a96319a44dc437086616e42bf85898b1223f220fc3b7077a107c3b2841c883f0edc2dc83bd0b66224c3b1841e8d8b18ac30e86c50a362e7c66748939136224a4a0cf39044a3daa48fc0e112ed24262cb894091fb23f448f81cb12112f2e3ea886308212f1e1f690c888f7369c23d8db2974b034c8dc44c3898a130c6f5447b88f6370a5cfc90f0d6a255a5ccc43508624a42544d0090a6d29ce16c83d7251d29a67628de91dbd296e1e992de908b1ad442249eb8c5618944e086e08b2b0b2c2ca49e987b210724e0c0e112ee18fe31f896d8b2225b24c4c0d323b525be1c9931a8dd71bac05f4961890e367a4afd0e51e45256e2308500929f4f9c431494b88060b12212c5c9035a)) (q (ReplayFast.packedGroup 6 0x704741818907ba389418188e883fb2fbc6f18c0b05b9019606d862d0c3e07043078065011a07f41b488cd11e60f6416e86bf18390da61b481fd01b61d568ed8015003603621b4c1fd00ca0224488860f01b6005400d83fb01b24fe42d685b90bbe41141e38369119e1d540618e1086d30204835836912724824489436992f2070c0e383e9080e208480d95010f0d07f6032808d1222183c06d836903fa18b430f81c10d7e0b9c1c991e686d30da44404755872623321b4c3f900ca187c0e181c503820da460e905b057d0da6a29891100ca305c1fc81c123ce0da415a941086d338341388e1483fb0b3c46683d911e5019630788e507260fec03281c312223a4c0e08e850c1e18b430f81c706760dac1b481fd0fba1ba48b98eb3233e1afc48241fd805a438c43486451d6e1d5475e40658382244474281c31d26183c316861f06760a6403287e9212e074c35f8eb880cb07f40328d40970f05846944911982a242a482c90508ea239431686270386070419d87450d2a244437186d11de23a2c74c8eeb0c82199c5c3868a982b0fec0e28c15038e30641e24c1d9d52306e1388e829833022446f83dd07b224841c18932982f18b430f86be982b18b430f81c118621afc1388c4891e70204466939d11e5183e602860e981f0fc41ec90448c1f183c6034c0b87e210548224c09843e0b9a307c1c30382183c1fd821f01b601a45e89045082a0b9a603c1c31d22070474182231a7d30160e181c12795300e0e181c12a723a42466c8e5011223321a5c2eb06950bf61fc825d05860f7c1e282fb05fa2e6404d80ad0045300628992ac97ff1b548ed4bfd8ce6469a5fdc207215d2fe67b889a097ef0b0c23182bc97eb03d499685fc97e71cdc6ce4bf18ba2110c83c85bb0ac125b62f8896c97db0ffc898488d911a4e6a28cc5e70a322f9e230850897c30ffc069819a97bf0ffc59f4b2b8f362caa5edc3f3059e40525cfc3d90baa49645cf819097970684a34856e90770e6c41d4bab8a8a05242c14b9f9ba22b749db4b9984ba0af482188c105191e562f7879f07ee1e525c6c56326ce157a5c3c87910ee425c37490e30002461259fc5f12262003c0cf4b2b8baa4bf2587c0290446012c9bc91848e6b00ac246804b0e692b7603b8037001d2a5e0d08a8f8762064a543c3d525f5291e3a293aa93d704841c194050301270602e846c92fb1a7c33c82468e071c0c85c872892ef3b9470b80e31aa125be2f691c292db174c2978608915722ac93c49678cf60ac42a6821692af1a8403c84be801f003c80f4239801e08e24a4c00f2871250e007954e9283003caa5491d801e4ff248dc00f28b1243e007942291e3003ca72486f801e50fa38ec00f0e391dfe00794728427003c109473f801e4f82388c00f29d51c06007941a8daf003c94646d5801e50aa33fc00f23e9194600794308c63003ca3d456f801e4eba274c00f2305118e0079362887b003c39f43c1801e4d1a1b3c00f21050c2e00792ca8613003c8e04307801e440a123c00f0c61008e00780228417424c31084be821b012c925853c80e70f9c4018827081100be0178d4508f2350a017c491090a3b0a013c02700e60434001802f0ca2317a017c003045e08cc5e94027805e42340134035800630c2013c00f004e091c01781c300e61a1408680030efe16fc3be85b90b6616f401a8c630cca0c1c184820b0cfe18c43808633061644f401f887721ce01542318c2900a20874087942b17fd082e00785bd0b7e000c2dc85b318c60c1c0e1877f0efa1dec2bf8a8317561db432b90f10c6231941059398861300bc01a85bd0b7e000c2dc85b318c60c1c0868073004e091c34283b707820c24395857f167e56043b64309805e00d4001810d004e091c0e1877f076e0f04634867f0e020cc45a04307800615ac2b6856f18d20d9c6144035801e0434039802f004e091c0e180030efe1df41db85b90ef60f042de863b006a195c3dd8631065e197c33f868b0afe21e484b830714ce2d0c59f81d5041e00c4595872f18490c1e007810d005e091c3be877f0386009c01a86570c621eec2de85b90cfe15fc184891b19420c1c60c430989d232b201ac00f00e60434017802703861a143bf877d006a194c21e8630806b0434039863b005e091c3428035194e33046748665227a0c2443c8877212e439c3b681d500aa000461784630ad60d9a01ac00f021a01cc31d802f004e091c0e185b9077a00d436a830b0cca44f401f887910ee425c87381d300aa1b5c5f98c2b00be448236bc30902ea2fa201ac00307820edc0868331048e2d02013c24700e6043448786d70e22009c64f817517b9009e0138ca1006a19461188bda806b4e4c5ed40278c7608bc92988f12726331443780350c761df483a9097004e48849c681d50a920c0439486510d6a3302478c5b90b7a2f7c5f487530afe246c5f5486f90f24d7c3a98cc68e23000c62f8c3102de2f4a36bd08d005d091e039802f0936120c8468bde805f01cc342810d121e000c1e183b707821b5c128886f048e23c448e871109362f4c5f4848f17ba195c3dd802f10fe0cbc5e68be517920a541838271148d247624d8bda91e3126c5ea471180060f041db870f06621a1412886d7077a126c5e9830909061c445ef919f06d22f3c19f8a6290df01cc342810d0006094454286d78006) (ReplayFast.packedGroup 6 0x29ba47bc5f9080a1e043d1826b27d123ae25d8366900b0f9c2cf85a30a0e201442883a327991e3e0e281c70ef60fdc1e2434388020f121a0c6d31df50ace1598efb07ea0acc1d8840300031e8c000801f12650006019830103823a2c0e18e990c3e00342ea8191279200041ba87650eb61d841cc838d11ca3be477b890311ee23ac1a183450df6073ca7885991d9623ec477845d0a564552000c30103823a2c0e18e99038e3aec19882210ebe1d4c7758ef90682000423a848f0f763b2a159c2b30f1e54a2159ceb10c5a189c15986e498bf191c39a4c5d8b9e55ea18ac37705d60c524f6c3e50bc6434245dc9ed01b606dc45d4c5b879a50f261bc0c3084930d62e4907098130f449cd4c07a00651924f5c3cd13d52fee2948e0492271b442919556920b172480048e58386070474c8e8b044a3baa3efc01f0f451e1e316861f20121af2203c1c303820e2e488876511150c0e4b9801f880e007c46f840512260c0c1d881a7079a1e1c3cd838a8f0f0b141c5440791be069c3ef840686e70fa41f2897906e624a2203c37511be0f342028913071a24a41f28407080a244c00f88df10461f543c385d10e4a4a4c4b788e5220d1f7e00f88df079a1d0c603838a8f0f52e44b1438ba01e25e2032c1c5038e312c1e2401f803e237c316862700ca06ac3ef88c480cb1014489801f00ca0f6c60c40bd87162fea032c01f121617bc46f879b148e24a41f2903d2942254a00fc4051226007c1ba830307b625e44b4890b0bd230241be8929120a1cac1f4900b0f0d007e202891311be189c317801f0ea20e340d3840512260c0c1ed890b11be1014489830307b6003400d8c3500ca0c0c1ed800d0036302c05e8de4986b022404888c51816254a00fc8df034e1014489801f002a24140a8892912d225e4397947c920b070c1c6890506dd30c61c18c2fa6da103a60ed4a51e01306e60e8c1b1bd530ae61583992a7530ae615953b038607047588765049d306e60d8de2985b1d947584c2b882e244c614c1b512e530960e181c707fa53fa611c3cd235e52e21b9c3fb0386071c0a783728c0717b43014c11824a3042610c5e50f1107ee3ba82590da207ea0c0c089030130663bd84032089108e71c8dd704e2391220bc3f5082e0edc2118c210736105c3b28c1911fd308620b83b7083930660e181c1191e31741128c6e91b7236c4854939872e1072496c5312285236e35a8952882f105c46d83d907aa24b4006801f026e391a496ceb102c6362a46dc423082f07140e383c5082e0f641ea81c30382236c445800d003e04dc60f413f801a007c09f8c1e91b7105ca9d88fe91a7072c0908e38910322040da81a911a5220646d81a7125900ce48980330c3e18bc60c8729001a007c09e888108b622043d086270c3e307c1cd86970ece30548cf81c3002a007c0e0816702e2344c68e8d211a2a346c3238737044a1f9a440c7a100360cbc2f883f512724fe430388810b66411420a8c1f82ce05c40b98d189833244c60bc5f1250130560b3817102b6343a197c531223500ce00f800d12260cbc1ec81370f4217c494086070ba600ca197c913038a071c60a85b3065d30564898c0f8f424ec2489c8cd126524160e18015003e071c9938150919b2414006801f1242244c09b88df024223342e892e112f254a43678e30919b241400f800d026e233446280331817174c29791069227175497089128067187c006862f0e5211740198962920b302449989210baa4b841c183c912f20fa448249398f3624e2604c933180f069c46f4c05876e0642466c8cd180706c449948cd919a1e6c4898932919b036c46685f10baa49fc006801f0c5e49e4304813d2056151c0c883b707be257e86585c0919b23340d881a511a523362f89279003e003409b8963119a38da49cc015003e17c44af49139242547c4bc49119d0234f474b82231d111a6e3cd930681bf037c34d4905a5c24b6c4bc48f383860704476cf111e72088c6bd48e98ba24b82473c79b129523963138015214123461c986950ed9233e2e88602919b048c09288d088ef11dc4668e53091a393a466c47d0902394223bcd1d1a3611dc68f467f8a56180a307c8b7256d16061e881a72a310da62bf85810e56050c96141f98be607e2197c3f507890c0e006801f038e0704198832f0e4a04e2000c63b2486080c43c800123f907f6295912c80cb02d46f2402f860607f403280db0382070c1268251038e1a5430782e307f244ac1b5919f06d225140178eb3090a3502017c02f02ea3512017c61f005e121423f887f1a8d183e0e1800d038e006c1f8836b0eb24a8c1ec80b506d337940ba8cfa86070e4c0fec0db00ca07f418188e507223024603430391ca003400d8303016a0da461f8e9f181e0b9a1b4cc0511c907f647f81fd00ca036c0e1800d0382006c18180b506d20b9c1f883d9208a4f2c61f436998063a7a181c1c30382377c6f082211bc907f603281fd01b60e441738de283fb036c006801b016a0e440fe818901b60c0c1738d3e8607036c0b582e71c4907f606d83910c4e187c0e1862f038e07040fe8c0705ba0fe433f8c311866088c5e841fd81b60e440fe86270c3e18bc0e388e707f219fc1738c3883fb0e4406d800d0036019414c81fd016a09641ba81c5038e0b746038c35187230dc47683cb07ce4ea4410881723f6))) (q (q (ReplayFast.packedGroup 6 0x8cc1188eaf1d7e0134746417b821a05ec77640719d5e043477680711d3605ee1158d5080e304347768c87043e04347768071114a31ea038c21f021a3bb46298011000e016c0318e171aa23b641198ebf243201c413c88ee80e348640f481ed062e185c30c82a7042e09a42a640479aa2011c629821f021a3bb475782331d7e08ac74d82311d1a01346e486ed1e023be427b82b12582001c79b835306b24864909404d8caa0a0c97c81eb0012001c190831704360a9c31082690a9a0852023c197009a3b6402a8ecf1aa200ac0868eed10fa0dc403880471dc901c60388def021a3bb402a8ecf1aa200ac43c90752712130475780ff0a6901c60868eed00aa3b3c6a8802b10f241d49c484c110fa0dc40268ed9208e46b47728e1708de1a0474d804b1ace01c2026c0551d9e3544015810d1dda01347b3887910fa41d41b8938900e2130406d90e102f5011e0238e17248e259a0cbc0551d9e04347768639227a1a2c76c810d1dda199c0cb40498096012474d91b11cd105ee29a8ee4821b35440ba810c80f7016403d410d9d7e1d94780405580aa354206ec0611131015624c80551dda037474692270f79037602a8eed01ba3b6424f922318a1037602a8eed01ba087c1118eaf1d36462433a8e1723c220fa06ec0551dda037474d84f91c2e13ec772899304823aba06ec49900aa3bb4242810d0c9a00fc629815f1cd205ec772922909464d7426a8def08b637242ac864104e20e0406e81991c2d05ee02a817b1dd9043624c80551dda193401f921708b23b642518ee5021a3a6c0bdc15f1cd213ec70b805902f5043602a8eed02ea3afc1218eaf231221c430940558932080423a80551d360c3476c8665021a157477e81d31d1a08c443a817502be21dc75f8e6921ce017c1ae890883a7126402a8e9b0cb608fc627805f1d7e0584734410d821a3b9402a8e9b061a3b6427d8e1700b608fa086c4dd09c2080422180551d36126401f823f002640ac09c4055840211d424c866704561ef418287b90f6e425c873853d0886043424e84e109be3b646f78dc900aa074c73485ab1d190436100853d088a1ef424c810d04063a32086cee50a7a0c143db86e910220a643dc90970f7a08ac0148869021a3abc13586f31e02372420d84eb02060b8a29ec30506e221f4115820108ea12642ae8efd0c6e490a182c22b040211d424c83051d1a18ec29e8977093a3b640af8e69021e20e42ae8efd10ea21dc3f386e900b252444084839821e00fc22184e109ba20e24bbcee5021a25da182c7bd060a1262101c203112908fe11f8eae989f08ec44a423f847e3be463b87bc847f0c3476c81751d7e08fc6278c5182be39a2627c1c3093200fc087835d042a1b5427f8e16861b080424e8ee5061a259a27bc21f114a3aba186c201093a3b94757937f18f1080610083750d0a12643dd876c8403126475f82011d1a0c166418203848a3aba100cebf1912080474d823f1d5d08066468c7f09321eec77e8637189e31443338d510052012c921820310f221dc84b86e910d207541008305061a0fac12c815f09ed323624d8d509913322474d8d51093200fc0af8e6920e648fc02f835d0c2e429c22d85f50aaa4c42644ceaf1aa2012c0148c7f09321eec77e86370d0a126c921820310f20cec3b39097083647a40ea4c7f8932087c63f8ebf1906321e74682311aa1320e32d889498ff08cc6a849678de23be2477c96711dd31de11f88a4832f423474d407b81b2065c03d46139c2e193430984a3233645fc77c84ff1db1184e70b8ee509f6184a4c9c64d0946466c477c4ff1df121c670b867500c6478476c883f89f63b9224cc4991c6913e68c48eae82f73abc6a8822302f6120406d80f90a7a13e46f787b91df2425c15a91eb03a637220bdc10d1dda3abc6a8817b04961ef60ba8ebe8c27226476c417b9d5e04347768d510446012c24b817b093e3b64438856b0c2620fc3f787bd249e566414c917d1bdd21c67578d510446057c7348497093238d4087804b18a623bc3db95991bde31dc438815107f64112477c10d1dda3544111817b093e3b640af91d31cd112660b58d5082f735441118497132623bc0748c771bdd0436757810d1bde01dc07c817b18f104360608c4f18a2354424c80e90de2043263dc6ed1df131e63798dc898ef05ac0af8e3515ba39a263ac76b1ab21dc2547c19d033616b45474327864e4842639c00b000e054261bc66f26f5084e1c682129077147461b473787e620ea365c4850e6d122e24586ca98e30de4a824c258e8a3092301c5d10c052eae2fa8baa8c8f069ca5c44418c8e1102523c3cd1e55075e18781d68ca30eec32849578f36291a26dc4db12ad31be35c93dc98cb000c6324bd380062f4a635c00318d531a61f5902898cf51a4a1343a5874a53ca1b6d3a506d9084e1fc821298c73d24ab5494387ba250a630c3c91bf92a4e00193f48c630e3431849038bee550247dc0031e1119461e18650858b0fdc3ce82c491d717244f785c5152623fcaaa88eb133202a497393e314f623e4a218a6f036a04c41d888f72a3e2a7a47bd16d0612476a475c5c5152623fc2e489ef11d629ec1ec83f5179617d42c88a9891d717244f795550b8a2a4c06d81b711ee2a7c2fb877b11fe170c2c8859b15322a140fc853f029a534c47585c091ef23dc52993c72a3e) (ReplayFast.packedGroup 6 0x10b452385cf0c791a2ea7186818d9e4a7a33fc5d50c0919962e9867e8cc3174c843460f900e183a320c5f5256118c61ea90f48c5f030c1f3851d036e178c40290d111c60e8c97488608c5b0c0c0d1449389263f4423e8fe08927124c2438fc88c4f135489b90ac83d307a42d1841e8c3f4814963834a8c271ed47fe45ab885a10bc3e745a987f24c62141c37123c601fa137c26f05050d6e110835a8adf00dca9281388a7b0b2492f44fd8be20c840cf44fb8796102227cc9070b8113de35a959289df008c09b813d013616a2275c03d29d90b0606982c089d31e6c07044c7a56e147c82744c38a5230d2187c30f02420494516430f9416048c59e410d861e043224fc6fb23e50436a4281d4800300040864071800201c2024c0010091126600088f6887b000456e4437800225f220bc00117bd101e0008b3e85fb000417e43c180022ffa1c5c00117950dce0008b9e86e30004277436780022362007c001001d08e6000823886cb00044a440578002015a1acc00112850d4e000886e864f000438e432180021dfa109c00104250c36000873e86170004388430980021c02182c0010dad0c0e00086d485c300043184247800215ba11fc00109d1086e000843c838f00041e041c380020d9a0e0c0010615065e000830882f7000412340238002008a029c05322e9007e02083268003000400f817b0436070400081c3038e0b841b5823f082e065a170c23f07ea0fec0cb423f800223cc00f41c18002070c00f81c111521d640bd421b838607040e9c7651e0507162d6819e832f007c1c3837f124505ee00f80010386070478c413f8e864f92017c3ef2049007e0008417126623fc0008c2a80374c8c00d8f5d044636f200dc231044a35ca00ac3dd28850006017862d0c4e187c0e181c100020b4c16d82d90dca005400d820304361afc34b823f11b61bbc29684371ab9006e017800105b623fa00ac02f00020b6416d841b0832104c47f861f0c5a1afc31381c3038e07040cb8d551e16411434b875f11b616fc19892e70a5a4fac09f4001800224ca006c38b11210006000801f001a00bc31686270c3e07044b983032b5249ec17091db122e1afc48580f90da6226a006c00118320f1c201801f0ef600bc3168627001a071400a801b0bc6146c0bd90d10b92237c478916f131224840a186e503a60c120bdc3730b2225a2019d36d0819007e0008c29003e00cc1ee8c18800324cc4bc94e311721ed4a9480010d9e00bc18682e107d218b430f81b512e600cc35f953707ba1024a21816f11b63712000c9790d9e0c3449989792a5205ec01983dd00023bea0bdc3e9005e403c4b992c50d5605eca9b430d92f21b3c499801f110254a477d87df12650c1616f82e18f0e05ea159c3db22690a5e12c94ca8507130c6f3417b838a0704053817a84df29a426184c684872ec47a88f250446366a120c2030eba2ec4336423f838607047b18f330446372a10dc1c303823d9479a82231b9d080e46a93df1e1e08ac79841e987de2fea0ccc51d1dcd01961ed8d5e805f23140328933033207a4200802f11be0c0c0d583cd0b9214a48ed85f7056a1e642f1874521a20f94494402f80ca24cc0cc877b03d21004462862d0c3e00340e280150382006c478904512420f1c1ef86bf1216080c4b981b7005e24a41f282eb06ee102441188290436213c11f87610b22166c2cb85e312d225144b193b52982254a11fceb91d0a30ec61e826e840706643bd81e90802071400d8015001a080a10dcc551d1e315c1378ef4840723c401941e98eaa06620e9c93327ca1cac6308c25125106660328933118a18b4313861f0c5e071c4bc819903a6245c37186d11806312c77d82b3123a23343d141d392f224cc31686270386071416483ff11fe1b8428f85eb0d9e538c16388b501821ec44448c010df2254c342900911ca007c45d419980ca24cc4629537126625e40d8900e80cb231431686270386086c4b9806511fe080c4bc81d312160b841f986e10d9e4cc446f83d903d206620e9c20312f2019447f83d70596245c1fa81e903a5080e10183d70f1d080e462821b12e614a4101890a80cb231410d89730a520b54485806504071e3c8ed83d90182109446f4065918a086c4b982d5059e06cc032841907b2080a10dc7a10eee00ca032c9790c5a189c48b86e30da20acc032420391be003400d890b016a02246f84201a3b603043d941e98836070c8228c81123e31aa0e9c62d0c4e070c3c086e30da206668228c651952088463e419783860704203889082f70f7c14a410d8e3a01c2049cc2d1d4d01c62ec83672039018e8c9957080ab4b049858790809b079448d404981ae0354011877f28ad011e1b28361078900ae0868eed00aa3b3c247810d00aa011c257802b00aa0434255804680573abc0868eed0056197c33386611d363be4158806320f64cec83f402b80aa3b3c026810d1dda18e4876810d1dda013402a8ecf1aa200ac0498efd1d5e01c470b80fd00ba05d40af816b1d7e39a471a8049065246c40878e9b1022461414c833b01b2429c00481990aee04f49a5914480e30434776804d00aa3b3c6a8802b01263bf431c807109fa15248b58d51009a05ac71a91ad1bde05d40af80371d7e0a5c7344071809a043477680551d9e18e4831404d80e237246a8817b1d36087c0868eed18a6)) (q (ReplayFast.packedGroup 6 0x171c1e483cb17762ed45a893c715c11846a27903102a110961a489d902822e3c51e85c9079a14a4aaf861117862d443bd85f7080645bc8ed94690182109457083db118e2c7c12e80d505c231cc48748c78a521724426c3cd1077178c2d5434986922f0230fd2ed109a4a62290d3f90d8e14da261c79d0eed11261bf94948693130c1a485f70f3a35ac86980bf07ee0c340e6859b1bf22ea422484aa8693130c3ce8521163e1fdc5b783eb0bee35ac39589d90a5206cc51e85c910762d4490e837905d6187c3e98143101e42f41a480c11532223ca7b8ae090771fdc8ec8b6f163e27641cb883b29ee2a640348f40907720ec4ec44c393b206cc5e181e9163e130c29487371532232c5a88385118e0b2c80494b2918f2d4454c83d915c21b640e58e83118e3a3a465d3c91bf1130e2948bc30bca06cc2618a3d059617242fe88630faa48742148b5083d314740f448c788363a12261ca3d09862b8241dca3d163e20ec5704215a606085402f9194918b1b6c41f48bf8baa49640c88037115122f61f492a691770f7492c85d5272e04bc454940706da4572454c3fb09fa01dc898489b8db6144494e489987e20e3c4f4488187d240349a4436186c2140e08a850290330fa41e594968b570f9c868450380be0542260c51b0d9e555a217c12b29a510b64a793b488570b2c214c39721fd0fde33e8880875710b41fb83ab08550fde21483f7126a0f34217840c885b20a4427842f08522414281442b885e10a428185c902f2178c2d543f7885a0fdc2fb819f085e10ac3ce84c11ad51ef632b84548e831c94a60442f8e8210b62818429085e10b44bd85e3268a212c3de47418a06178c21481af0b9205e4217842b085a476c0608899017e4e8436487410a161ec440c894b1102332244cc79d1269220683f847300ba42f2403c7470e7a05ea3a6c3fd0e9a1e6238ec3f50bea201c38c442988521c744ba487d831204c4420843d048e017432048718642066a0d1c5f5038e068a38ec71d11c116ae2d587218a3655e238ec71d0e4121be04e80af00451c862cb89648e3b1c742c8896a8e3b119c2cd89468e0717640a681c703861c722b0c63d0afd119e2fa93c90a7e1764233901d032215840c7872107620edc2258703033e01e40e344678bea14fc095813110824d2c0e3802308ce1902420c5f50a7e17640ce81a1152e071c1de91a8907f0964017483987be4aba3dec6cf0f79204629f9350900f10f40cf47e78f3a14823efc545029204a48da47bd885610b428d85008f732a3c3dbc0cf0196008a3d9c3ff0606066a3c8c78f07f617640cd81a1028e16dc1b882830e291e3e06793328f0f03e495244cd899a476a38ac1c3231d1bce3d18082899b033c26646d587b20fd41c5468b87ea07148e445218eee1c52281c42912e913062398eda869b07d41a64429898225ac2c684290982140c60b8521127d183e16c9012898317b426085d50c0e1e84214c4291269130621484c10c1e239c49d460f89820b144bd44c18bda1a2c36a860f02f20ea426088d68c1f1b3c2f58775085610b42d5860f10960f8c820850a8dab23842e789548d1717b42e986050a5e10a434588bd26762494473893b07da1b52345c5d3260918f68ed92471205133606581c311f110a6266863d0852140c605895911ce1a2a31ec7810c7a44bc3c0863d0852140c49e85f1228616644a6468b927a164c4a8463d88521434297863d12b11a0601385c0899b1a04281869b09991a0628188bf0a2e1a6c465863d8bd610ac216868a8bdf11ac2368617000e11622e5c4592b3514862cc859312b9133e33e846e882f0f7c842809b032202b420b44cb88ae1154003920c898310ac21685130bd61a0495b44298bde140c21488e1128e175429084c10996172c4b2863d121a1ad426792dd010202344bd818f118e100c09884988c7b17c41ef92b50716231c20184cd8de625ea260c5ef11c217542f884c10a06251c29088470ff6210480d84cd121a1ad41e5863d152e0304424842b085a538c282897b0d921c463cd80be8c7b2434361850308520204971891924f62fb429a912300763f32266c5d507be421404d8191015a101c20194e312f5132e28189470a4210a421684cb099a1ad40409085121917be0d385ee8c1f1dd4217842d0c1d17be2f783cd201e25ea307c5eb0c1d17be3c7863d0f0e24ac1fe85ef079a231c388927b07ce24623c7c5030a42251a3c3c3e528ea0f342f784030e23140c215842d128e231c290927b0342246406086d3081a511c28245038be219843888531220e1c442f88ba50f0e1b9c29885030b8617544bd8775085e10b42f586cf29c622c43e7817919a2144c46b47878dae1c423bfc1a718451c4638888c68ebb3c548744755828a3182388c5030de61c4429589550a061c44286863d12f62cac470473f8baa0f7c842843d03211c46388912d11c11c4638888c68e3b112c9a147118a061c4489789548e23149431e470185ea24ba379c3e90dab4adc42686d48a07140c463832f12691b8e28992948daf14c480245038a06446c49a46d58bd610ac21686cf2a05140e286852b0dae24d44aa8429085610b49db86d50182173c04584cd1082212428185eb12f51b5e49a852b12aa109c364850d085210ac21686d50b9e022c26688411092141406093b68dab0dcc470463d8852) (q (ReplayFast.packedGroup 6 0xac06086c90df6141c28484b70cd223ba59fc12b142529a622f8508930329a44e1851b025629a408889b31302554c2f185fd10c621ac3ea87b51ffe20cc3a9853f167b4d444dd4981aaa625fc2f185fd10d61ed4419898095bb17245144abf8b9217145114a998976071ca8d89458e8e2512547c5e522d129a628e85f90a7217d40888a69144e3b9a534c5f90a7204ac0888a6895131e8c7734a698a5204ec715859b061d28b609d87531c6d289e29f87a30ac31d0c2b049af879a262a4c9c7430f45138e27185c092fb0f342d5493f927e027c0114753a716261c09089ae86871dec12e8342894f521c3a984a69243178c60042618c2e186c30c82ff21bd04ae490826103f21d0c2f9853f0afe01842ec8133275a0f7c4b2812b09dd25961ef819090af1d0c2f98964833314dc0cc44ed9d8a38ac2768edc84c324843a185f327ca09844be893d029a42ac42b497d92fa1612130c92107be45bc49e8261031925268cb89490dc90986490874327ca17cc20185f922de259433c8a89127a2eac3bd83df201209842ae90ad007e485c3b68319110509863a193e5095e1a5434882610c521c3435e84eb2775259649e885792ca15fa130c4af20ca1a444a78437061a098442b497da7ca491c85e497b8d4a25e603e84be92ef094491b84aa92eb50b414649739052213c9da492190fa2482380c38d0e0125ae2cb89d6924324844b4c59713a9259e2d7920e92cb16bc8034963877e4ef24b0c6bb0d7205ea49fc93f004525762e289d492b30fa430e41d9873207623a9c45d246e193432993f686671d4c3ad833292ab50dc35e431d80060c72245d325091625847de493d813624f24a9c1db0085254685684aa929f1a34348817a8c5b0ffc316494d9cea057c6cd45438a86160a4a4c2ff286d124e10585c088f7124c23d4947a69a31ba4a2c53f064e201c4a1c44f2b4124fe183908e927b02b40e3493b8b7a15fa49ac5b100fd248e12e82c9124524ce846924720ad243648691b3027924be0ed829092470f7c7c94833879220ca423c09b108d248680481110bf214a43d193f091370eeca3483068a4317d41ff81a1033e0524181444983ea0d1a088c5f5267624641ef900908920ffc12e81a1033e03540e380ad28a20634803803d0b660a541e292630221112648c891f036617d41fa819f02921b5438c9009267617e444d89bb1352277c4e791d90a46248c490852113d2112416a899892570a34148864924cd226e38c80c120124cec4dd89a9139e0fb444d492987de226a492c5f507ea067c0a4871912470fd4a3483df01b2512400484ef220124862fa83f5033e0524a349451060e512483591010b660c8a48fc1b3036a270a43ec3df0bb2401c43e8190923b026c03f85b1200d24660d981a9131518561568614922f1b6c8109298921b004c003813c90ef1b3c94a47a58f4a21da485c5030579211e05680228e771cec186442f8a8210ba3fdd4db064113461e585290b8e023435a890d276a169c26888470f6a1fec485490d8796218c435906f0f6a242e13b83a7274509de04686b504ed2426369913a920f017c30849058b8e0072481d1451c4d23fe35a86f6835b17240d69453111d1fc63f888b291b7174c2ff852b0d012366165825d07ae1efc1468655112a480c2b248d78ba6303a45dc3b1289110961f48424900b111c278460990de41b21d5c60905fd001600283aa8e7f4bbc55f427984f209fc1e241d983b209443af83348c4716b4a0346098c4618a437293e48a2b23645c789d9017a1cfc3048515100a03045f648058e7e20148078bc311ae255c5d48b6f11b60df41f2945e900b0f341e58a3d20122b8239fc1b111fe2e3a304c73f163e18241f384050a2a02f44ec80c30a3e1b4c40288bb147a0f342068823104e1f543e386472a9a060c46d8ba91776020408d8bf0917740249f6473f963e276430480c30da61cfc5e185eb201e0e8c017473f8f3602f2304cb8f017a14541b986088a2b276446c8b8f03622ed405e8515147a51d41f483e51786255c5b7451593b202f45da88d9171e1cfc58f81b1082e2fb457088bb018202345a8851507061f2239fc1b10e7e187c5e1473fa96e28f41f391db22de1cfc570808d274652c441348d9817a276446c88ff834a0dcc51e455781761b0c2ab48d9817a0dcc46c8a3c91ef05441b6810f115d23ce2f591128efb1df485a44178baa105a478c3db26a6215e172829287570eac42b46158756185242ac3ab10a91e961d587a4800b0eac00247a787561e9a477c3ab22a1239612f832091c30f7c45f48df87e60f5c12e9187218d236e035948e8c131e842e989d90be21ddc97e92790c121b9c49b813b0a5638c4187806b1a9909be1378a6891b317c43d0877724f204ec71b812102462d2246bc5d30a564afa44cc2d5113123561ee88be817b02f45e048c78706289a212c3e716410d261f5834a817b27642128349171e231c5e184030ef614a40d885e3119a2c7c46a85fd017a21ac1e483cb0f6a2d445708ffd20622dba46ac9d906922e3c21288cd163e178c4638bc3036214a42d185c50b8e2eec5da88d5104221242cd8ba923b6030406b80d50a0e070c36494d1278523565c7840f07064f245a840bd8bfa434443583e50f6a2dbc2078745070e0e0c54c80bd16a12336369862e918f06c4260900f0b8a) (ReplayFast.packedGroup 6 0x114146928701d1138e2ee8ef4886f16bc2d69310884335742108d9104463d1a210c22d1add104e2098421086e08846b6854b1aed10de6b2854b1ab5108611682271e1a152c78344139e36104c1118d9888273d3c2a58f44855b3574156822f04423d62156cfa9044a3d1a0eed4c118de0c9a074c04507ea0a341eb80e9084104ae911857e81d301140ee83f50e320e5c146812b02220ab42fa819f029217e4a249487026e535429b80e8855b0114095828d02220ab2074cd531be203a477342ad872e04ec6a9816b1c6d0776146811103b90a3602282ad0ac2035420990c7002f17d41f982cb0856097416283d707220e6c3ad81e70afe067c1b280630162005c3df828d20aa10da209c2ad008a044416585f90a6e147475242ad8ac201141fa82ad07ae0444209841d290e16841fa85f507ae0e441cb83652892226c03e80eb1872079c271829288271584a43812b055a17e429b910501d50ab60228413083615840958111290e17d40cf82ad0ade451433490da855b17e429b82ac8adf452c688816d1a81158638c804489df16b42db84f489db185c8f844b784ba17d40f389330afd129ea4984419d6a351c1138e9486b72bd45e38b1c855b1474156432da4d20a4218bd11f008904ae80485f90a6e14740958045072e0444156ceb502ea351a146c2930caa0a320f3c5bd0e160f120ecc5c71625066612f891c825701141eb85f507ea067ca34893d02924404277803d0256097437f412b924a011204fc2eb02424f4203dc49b091e367a022c4b7138601140ec807a808b011404f931f096e0cb409581110332554c4e2851b0d9e2f1c38089b4833301ec04f832d096e06620eec5f91065066612e870d07b617d41ff852103420794058856f16ee0a3435c86bb12c20ad4157880709d9027e08884b7008a252c3738efb0b2e2bfc3688b8a80f7044402285f903310116022807b065a17e42b087a2808b12dc4e1916700f610043bd878104ba0cb4088826b0ad61c348308743061a079c39180450d225084015865d0bf214a429b8d5d1dc63b7419186fb0cc638ac39981d7055a228a022c32d00f64184386830d0e46079c3a1877b0802513c3c0825d07b60444135856b0bf2147429c8d5d062e1aec0ee955127760a3c04f82b1004601140158ee31d2a1bec3358733113a228c84b87ef03ae0d6c71583231d690c5e3a1830104d6250c0158ee31d8a1bec22087e1112e190a03dc4a700f60766334832c80f717e4095832d0f4617cc3bd899307b64cec8ed840322de47649f2948700f6512486d831703b20b92272c7c710ca238a253c5f90f46139419685f90c5e1d0c3bd832d07b604ac2fc8537094d139625b832d0bf218bc5bb44b7896e13922eecefb18de253c3768eee8adf0f6c81944b7896e0cb2276c94f08ca1a0a272c96322ce0cb438685dd20c20c340f381110e8600ac12e83db025617e48ed8561056a0aec147828d0d76194c32484e50ade146c48884ec92d317e428d91088bbb0cb42ee84b78cd212dc4b44317877e0f6c1468293062e0c7c8f5876c8bbb258c2ee87430e5604ac25b9553065a04442fc862f0a362a3c4b545dd8bba258e08889478bf214dc28d8ee68bbb0cb42fc85dd0c5f18bc3d145dd928e04ac25b9553065a0f6c08885f90a6e146c62284a7098225aa253c5f523b645bc9f2897b0bba17042bb84a6928f17d419684b7128e271c29f88f10e4a15fc3f28766928f17d42fc8a27138d250e22a865718c51c9e393894291e314fc2bf806122b519a62fa87250a7e53048ce85d72b42219c0138559128e2a6225bc32d096e04442fc86690ac21e8c47881988ac30ffc2fa853f0ef6476ca2783030ac2112c9034669865a12dc380812b022217e431795850f4623c433483cd219e0444095832d096e17e431787a311e2550c47148f1865a1c9408885f9298220ce28e91088cd3550c2948a430bca19a42fe462f8bea1c9429f83db0ef607e43a191db08064f942bf867900f6512441883bf12c623c225bc4b70a3a172408888e310ca1f1c43587b510c61f547ff862f07fe17d408881a10182103c0b480f48c5f044425b85c90bc60f3419687010c5e561432c462f8b92238c43587b510c61f541e6874327ca1b24323840d0c5e0f9457a4633838e45ba25bc32d07b618cc1ff825d278a17d425b812b022217e4380953f11c621ac3da852103420794058828d052a0abc15a8961081e41843a383750f46307450e46338256233450144b7825628cc08888e310c221242f1851d065a04ac2fc853710662a2438691db20c20aec1868e950c661c8c0dd84b71dc520ce4718861109220cc46684c1140919a6430901b0cd120ce2f1874323b64f9406088cd0d9254344fd466994861b04501432d865a270c4c0897f0a7e04ac196955302224d44334886b0f6a20cc4dd4981865a26ca4bfc97f022204ac196898b1302218c43587d50f6a53a4419933b136d2606095832d0222554c800497f865a04ac4bf95530cd2218c3ea87531ffd19a60889000865b19a4088898102560cb4514466996760cb63348111065a26062e4894591c6218c3ea921c865b26040958b3f0b8617d4a9f95430a7e53044a38945065a0c9a59fc111025619a4471886b0f6a20cc99d8a1c8cd32cfc08885c911c621ac3da83cd2676523459944b78ad61e043a191db27ca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb143e0485787ae20ee16c92a48fdf044402281d90efa011416286e70a361b4c38c8ee101fa3aaa0ecc1111076076428d86cf178e1fba41dc5e5008a0fbc36d8789116a1ec432a85a30e32030428d85068fdf4cec579477d858a2c52088c511022110de23284368223171c022877d02221ad416287e1ab262c9a088c77d0222005c554477d8222011448282c50e36296c2fa8a430daa360238dc2c5002e2ba2225c59b175d1106893818c86b7218436487ee82231c6c3f0804507ea17d438c94692676032c0cf81c702220b6416d80fd22fa1b0c773844104de165c2258a5c8223011438d82c52676171c0888597163a1b3c1ad41118fc20114162871b07ea17d40cf933b0b8e14fc2b08111083a53bc1eb86c306560fd420e83d70bea067c91e871d1836222c52241118736024c530811114ad1c6e022871b058a1c6437380fd0ef91c6e3f08045058a171c38d83d9254a0fd438c846723de27a41cd876526063a9c00e8a948e37011416285c707ea1c6499d8857003a28ec52d871b07ae10741cd93031075215e3f08045058a0fd42fa819f0e324cec2e3853f0ac23a9407d801d10761074a77832b07ae48f43618c1b15d120ee2e3801d0736024c54f48338bc64ed4369880790c21fbe42489208fc301142fc82c50a661b9c770859b124d1f06373877d8da63b823a7c67b04311a0e35a8ac28cb30b6c80a46318b36165c584461d8bc64ed2220c21f26063a9420d84408adf0f2c56b44e38a3a138a29ec22318bd13f60d389ea8657307c2b7409f87a2027a18ec32b063912662dc893a87e30fc4318436f87f613f21b4c1b512b10cb600b851484c3097429e423d87da0da20eec40318d106de0db8658823f06aca3a411d8ba222aa064c017133902161be877c80a306a450f40458a361d3c0ee8051010a2c4c0228ad710322ee2022c5e3008a03242fe886120364a645dc40c9aa864d3c9f9408580a22c4c028874f03ba02142f183e70bea2b5c1e587bf21a220843a1813f0b464fcc42486c90a7e4b3c2804085880601443a781dd008a02141ef84b722de04fc99d8149129219e442b40858bc6550c4be8a3480a31d3c0ee8051010a1f842e385e3276621ac3da8b2701920fa430e870115e1021602881dd0e9e02142e385e32766218443588490f6a1a0c064caa915f60f2ca46408580a207743a785c70bc602149d983cb10c221ac42487b50d063ff4561405183ba1d3c02885c7008a4d3c25b933b0192561408e811f1052213c2fe85e51e75047e30e8af0823b12dc2e385e312264ecc43587b50c3a2d62064c04524d616cc1ef80a7031a4cec25b840322de476c24c813f029200f401f826112920cb431080fd0d7a09ba028c0510192280c2e385e3276621ac3da88630faa48145938af1047a0df43808afa81930f9c2e385e312264ecc43587b5148618741e6840b06fa2d643808b7480a3014406485c70bc64ecc43187d514064ee455440c99c1e02162e3883a80a3011406d85c70bc612cc9d9886110c621ac42487d50f6a1a0c09f86c90a020dbc02887ef14063ffcaa6811f023a021406487c1122a1e9a3f7c5c712fa3ff450e47e187ce171c2f18913276621ac3da861d0f7e2ae4380862e8f7f0f9c9d1477d879a53623a7cb05170654cc0ee85970e9e12cc2f185f50e8604fc36493b310c22124280845f0afe14fc5c4474f803a2e5a319c0a3012e18ca341c5f50e9e531c36486828e97048c59a41dd836a07723a3c1c7033d1c2e1e590e88d7717d429f87472696033c07d871483bb0a4c2fc86bb03ba1c2c3d147478bb217d442080a1152d1c2e2fa840323b645bca3480cb02920dc438a86ff8b2e2e2235dc94b172e2c1436d81710dce373a25bc5f50fbe12dc05080950f6e1ae60e3819c896f17d43ef865d0f72071c3db84b6852706a451441c183820a4a341c0c106dd19761ee812f0319077632e801703b919a64e886d1134919760d9851d002e17e417194b28c5f3ff456244e38a2226fa25bc1a1077624d454b44a78ec2094a215c5f508ca15dc2be85c127ca1a9437241dd8bf214dc171851b03b90c5e0a690aa83bb1b0c5fc8f8481d31d6c2c14017808a0774943804503ba10ac02281dd05960f5c95280e9008a07741f982cb07ae17e486385210e320e6c3ad87610eca002425b88d9002e14dca0a41118d9e2f1a074c04503ba10ac99d804503ba0fcc12e83d703ce431c2fa804503ba0fcc16580e902220e6c3b2819f00c63a9cab941dd89c6129c18b804507ae0444162862f0dce19a44a3868303b9138e2538317008a0f5c16292a30dce524c074811112d2251c3419009145a1c344b084e28c8704ec71b462fa42a524c8c8950f0e960e4402f9510894f0c5c321811101d20c5c02282c50c5e19a432e86e70d060774253841b01251a0e232868d0a9519a637385f90a3614e47708d47124e121424d84911da63b748bf8ec48cbb26344cd88eb0cab146c00e462f808a0c5c07483d7022255cc31792a52926024c88b462f862e18bc321d33b292518be02282c50dce044407483172ae618bc20d84a718de4024984894f0e1a1d4c09d8e271c46089c68844a7862e04442fc85370a364cec253462f81d2271a2eed309248a222a2b0d07b2a91152e3a3868286df178c95642fd87e21df2108c2cb0b2a084417e428da98e053c15d836e81d3) (ReplayFast.packedGroup 6 0x326064826d006616440da861d10c61f549dc8ae0819309b400e80330b2206d43bd85150806134c12e82cd01a642f415e805f0c2203240da85c70faa1342269c511036a171c58f884d147909b6019826d09a50d262fb84032882476a12fc1450691019612f80652749134e01984d3008a164400e803303521f9c51e44d38066134c27bc59113b1134e00e80330b22476c060898909a5138e053916f23b631cc0cb818c87530fac1d44441814e0f7c8b7934f18e61102269c833163d134651e920516a10d6613194ba8507034c5d2878f17c216b42db814705060d62260c0a707be5144803818d0f1e16cc0948307860e44d2231c92306060982224c3e7164d09b606d8314803b007413642f385e6215221ac8e5235510b680d86c0803b130400e4411875a0c421f8c9230092098207bc3f505aa03da1d4c37f08910c562c8851486271644196401d803a16440198514803b0074136c0330b222f0a07bc39b13d1007600e8033008b16445c7401d8b2200cc13680f7003a08ec02282d3174a2f842d691c9214e017c160905322f205c457086b51b09011611d8523126e011445a888911fe2b8211dc3f5014e49ac88085ad28d2429c0cf40f7806609b43c785611bf1007613685e50b8e00cc00e8523276a2184431901b10920c4c2f293b510c6210c430901b008a2e9411d85ad0e7e1de4835401d8bca171c18a80f70a464ed443088632036212418985230b8e007427b8aa481ef0b4c06980f6862b0f6441d426d8b2209b2189c77509661b3c3c192b70a0215cc1d487ce84db171c019826d172228fc1fa81a90bc64ed4422886315c61f541eb82d9240a10741cb8b5284db171c01985e504da289429181a9085a17f400e8ac910c62c0416687d507fe034c5d28be104ba48142dc82bd120e2cda136c03304da06a451e426d8bca09b49da886110c6406c3ea804504761cfc9dc92ef143108ee06982d307ea0f5c12e90c709a616540db905520a6118c11d92ba808b4bbc022426d8bca171c291801d147a4ed443187d50b8e10b4902826d05a62e945f090130b72237c559426d95da183c55240f787f603dc0cd41b781a6457c5f040f78f1e051c1b88100808b4a6457b4033886a011427181b510ca005c01985f320c21d0c2b786c90a364cec5b4837d07ca5364414884f0822168c9f980f70a7e4b3a07bc56f081620844148849109e10442cf8500806710d427183f101ee219400b856f00664fcc0db85e5177106de2cb81b7139500ce21a84e307e200cc07bc3e907ca2daa019c43507e22ee427181b5086a00cc099855f10ca005c2b7840b1052213c41387c71046202c410901b09ca01143ba85e50fda1e2439586c909a21c3c5b489cf15ae2d1c17583150a3a238c18985a502d61f3413680f687e3219400b84e5008a17e43d183f10a3614dc1738f888abf0e0c39b44e389ca10d45c144d18bea0ffc29f85d9026640742bf855f175623c4098921700e20c0c3b68263261a0e72019c4e310ca10d40198985002e1c6c268933b142e0f942f1851d2a864342019c43510ca138c268933b0065138e27285f910ca005c05d843509a228844df8ac70112138ca7e403380660f945b44033879a172401947efab3a487239bc37d16591c6e1e583cd13e913962728435036621944e7462f8a524cba272c2c5086a2ee40228433086a17e4272851b0a6e1cdc44e8d4700d22a32272c51b086617944e795430bfa218c3ea88612036005c272932f14691396272870125de2af2272c7ef13e913460d481b3130909ce35a8272886b10d443282c5123e10d402290610d92476c06085e3100e4ed221ac511086a06d443280450e36139431784d109ca18bc1e581b50b8e27b44de462f836a005c2e3936d0c5d13960da85c7298e030444b886b011a1394079486b836a178c9da886b0f6a0fc49e0899a912f531c06081b5002e268c2f18bf507e2225a38dc4350983171c0da84c0886b144421a81b310ca005c2fc85370d862fe40b88db6886b146c38d43f1829e10d215bc3f1056e230a38dc865002e17e4361947710ca227400b8acb0bea171ca35871b0182238c43088490d9e248244ec0170d8617e45fc8930912f01a452a48658bea2e940224273879640f41d382728f8300f4127477d840e09423bcc08125c919a61c982d1040e53ba2b0c3d92b4e443c1b840c990c61872022c045058a0322088c3eb25fd03262b0811101922c4a088c561177103262b08111008a1de438c80c10bca06cc06482590cd200ba3bcc1110352011438c83f50bea067c0a487b701824ceca3483ef0bca158451a83710db644043c4803d007e22d440187b10efa1de416d82a122762af40fa8a4c8ef30fd42fc91ef13d2041c3b287788efb0f642fc82d91256041c3bcc50d0a6629a425545618ac22c9c2b08111008a1c64060933b0bea148c0d487790daa17943678c010f6222d4977859715e91de675689f88ac30114088877d0f8206cc4ef871901820fd42fa819f02921b5499d9469096e0dc43db86e7220241ac2f18511215a00f42d786d31802212444388ff02e2166c2cb85611b4a35d46b18b6d03ea1de23bec1110efa01123e0c719018224a23bec719018206a44948a4284e74ee40488272869b1b6c77041d986fe0d32088c1110f8201140ec877c8fdf481455747c18fde01142fc851b0a6e)) (q (ReplayFast.packedGroup 6 0x1e7405f88a102ee1fd412141779062185c82d413797262d541c183c90016062c1668b2321d2208480d813707920b3459190e9104a1f44411880b10421ff41f3900914820b5c54d916f0286476c06086d3034e048415082a302ee088c208418b83160f244c4822e83172b941e48b2307ce43a4410901b0ffa4adc48494531789002e107800b05b62a6a005cb55041e002c1688a9a8017002c1078a9b05ae54545c98b23229a062c204420f841e092c16c8ae484972d540058b930792087c3f6822fab222f12107c00b04d61b0c41b822f05a6083c5aa826b106e1b0c0e583850495083e10f81eb223a542c107424b9e66106c78f422f84d620dc361821f0f461fb47da839d045e3ccc0e58b54845f087c930925d1cba3fe46e58153045639fc1ae8f62841f087c92e925b1fea37141158f608317208480d8137a5322f12005d16f0856062c00582db05ae21ac41b8137041e053c0a588370dd61a542388bad11b2220c422420f8e7e36547d58695092e2eb209bc00b05b60b5c43582d1031610ac421916f026e4764107821d27ca47643bd86e50d4e011c1f082470e521db210ccd951d72058c7254137906e087c2fb80db04a244e409b873f029e052c04391df09522eb4245850f10ca0e0c5a241379b2a3ecc7008fab1e963e7c31c84c50e69002e0c5916f00160b644c486c3106e476c54d813724ba462478541378ade08bc10c861703d5002e0c5842b108645bc2fb840311be0b34125941f043209f4375800b029e052c09b9203267230da09bc403279e1d648e3836b07660a52005c24b0dd645bc46f827d059a17dc201941f04322a6c3f6818b08560d8c09b827f001653b209bc4031e1610845c984410ad62eac09b83df129104dea0183ab100e20cc09b813b007e07d47a085491e8a3c14037859d10a6533a220c44118e645141d5d403100e20cc0fa8f4102d638f21b1c18b22de100c3bd83630f1a09e4121427d88061dec143827d0c920f1435e83630d3e4f92125c8df059a2a6c0c5916f0496052c1d5821d114a4f921d5d16f0316237c54d824b0296053c3f6842b08061dec6aa920304f20d8c9f291df11ea12a45d6424b859a45bc201877b23b2355413c811506c60eaa0c5c42b22de062c16c82d7294e2a6c1ce93cf029e052c3b291df095a2eb40378593112e143c5d9418b914610ac8b788e511be0b44125818a885703f48ed418b843e529c1ba885527421d841c993a116aa20dc6e484030ef61e048cb8871101e12b433c80610dca41fc353856b08562eac17f83c507c2062c455907710f6500c3998ce719ca1a745914855906e11cc42a48e5a2de100c3bd841b082a476c9d080bf072b0ae41ca48df8bee2e9416f48a3a2de100c3bd886b0d860a1c13e82d9078a0d541ce456f914615bc11482331ae515be7ae82271b7908be2b788df045a08bc6de48df9b2a08c47d9456f9e3e3cbc1198d6080f7237c03d856e91bf122424a84971b4123666ca8fab09023e92455cd4b02d638ba451cfb31b2a08ac7a5489d9c42057c68848979b6a120c6d4488d807e116242ac4ad101f21c45d647ed90aa1fb453c473f901e1cfc59c488387062d52394d197231a1ca2399c6630df61ccc959487b82e236f2438c5171b6e126c7f5486b85ae1b0a432c513170121561c283871671213608790f2908b535c5bc484381f2476a41dcc73228920ce5988a1b0d5a2d9a407c37d07062cc22b9cf490ae51cce43d8732900f2c4450086ad15dd1fd689c91188d7317d435c47ed870629b23e7d14702011e463c8816f02b234da3c8cd9702ae39ca3c5c259005e030495587f50a1a4c723c1c3d326011de65928b7303ea2a723a7c53f17191d361fd88708e8f086c0bd44e38eea406c3fe881709c61e1239fc37916b91cde0d3952b01091c2629681028dc7145c5f34409881243a41f48b248d9b465c3a646af84b21efc9b894e08d5b173c2c04273834e09ca285c1cb14e9023e25987750b9e05e429d87cf1162212c3c5856d0a15001635986af011e00121fec1cb1e2d0dee1bd959083ef0304307400583ee0012043c3fd010d1a761e490e910462b943848b70896b00fc007425b87fa42bc779874f0f3106fe25a86cd0d5a096c34e41bd837a06fc40b467b8a7e17442f8882d17da035429081c328c21c5230ec5f122de100c4ab88e71f410706898913322ba0eec0a681490381077687488210ffa203c0ee460f89661b3c37145fd8ffa476c060913a8bb3179c259850f12b5171e2fa874687f349ac2d68ba484370fe41038393043654b22d2c3dd272e04a41b881928ae748dc14a456f9f9612446da456188de04122afc74917e5148e37394828a3b1e8499e439f873e22321c5c3df071514462c880bc88c714dc256410d8c8a04321a1d16f0f1e476c0a383710cba1eda17dc34305f6118a271c72b0749134e3a293e510e619ec17a83fd0ef6220a00ec01d006616445da4435863a098c011435b87aa4a8a123c78f0f22032c123871503860ecc050837106424af2136c3db07f60e3417a92c910560cc4a1b9455063a086c21a400b80162522064c7250ee1007613681b509a600cc00e826d019206d42c885f70a2a2e9457087bf163d0326019801d04da03240da85910a2a138c8ed87450182178c9da835b27c9138e1ef84e289a7178c4b940c980660324268c5911479) (ReplayFast.packedGroup 6 0x20b427291db09860ffc20882e708e235a4375941f0dba222c2ee920b129e1c3463944e587fe005c3084441860200842fc844117b61e8a220c301004217e4220850f150e1e8a220c301004217e4272844505ce0e5c220444585961e8a220c4450eb20c0401083ff09ca0b9c1ea85f90a221454220804f83362ff4027444198e64e94905844100be222c464451186020084173836b0a421c641578471111600f41954445860200841ff84e5088a066c06b82af061214422ced05d058d111627282e707aa0c0401085a90b3a31cc9d285ab0882035c030844488830c2422045ab8bf214e428d8edd1d6a351c119956c888b16ac22284aa8b570c0401083ff07aa50941df82f90a060b1ca3c876c8b5317e4391859d18e607b48a488c88b3b0c0401082e706d61c641578511a61211c2272c5f909ca143e1cb87a289a717e4a1484d289cb0c0401085f921fe1e8a269c5390a363a920f0c39903c113463678b8a891715ac6fc447193de26649988a528883246c80b4437877e242a208c2bb28e2502a205c4bb03450fde06983ff20fa0b0415e905520a619e432840ab81a60ffc166825d07b618fc05593c517310ece0308064875f098c84743ab8a7e42021b5c3ff0fbe4cac18194db03450cd61a9818c852f186c30b875084cf551419a41af873253ba0d6c69504a9062e9738514830b1a1c7a141338b8a2eea05ecbf927a901160558290804304cc02280bd15e2007458283f507aa0e5c20e82d91552005426183f507aa0e5c20e82d914060f4c0d485c90cb25674010818503062c6c040811b0e4a0cd4900933f0d561f8205ec04515e2062c02281ad135206bc18981b30bf2164405e870114061724471886110c6406c3ea933715564bbc55041af87aa4f241ca8266835b130c0c5c04502662c120aec15d17e9011600e81ad075e17dc0c592e7008a1e7491a82c524ee47642c883aa835b062c1d786e7008a06bc16c81ad06d628540d486d31d5506b600e83af03164b9c94c86db116e213c1d7804503161b9c0d783d707ea0b6420e8857073608540d689e3289a281a0d7c40916b20a5c06087190b2206bc5074297a53222d44018297035e27c21d7c04502662cea1d5ca0f14d62cbc0d494a887533b7c70380e71b6d062e0228133031617e41d4856b06290ea605e82c516750dae804801c831701140c542ef87b20e5418a418b93660dac5ac406587ee477c9f24045831604cc0328045098645bc20185f728d217e4177801d09a60544125882e85df130c01982ef0dfd01162618045098612dc01982ef14522afc0d49589145255f40d487d51e262e22177c5f70ef604fc3a182ee86931a2437c406580ca130c0c540938182068a032c18b0bee100c3bd80930732476c8b7946906924fe42d0948700fa0ea428a815100ca21cc6af874505c641f41ee8983005615b475143a9802e00cc84f82e30612260c86d83af1d3d024e0c581330bee100c172825b23b2476c8b794690b42521c0a8801700660c244c18a7b1d4e024c905888a84b70e343a2825a831704cc0c583ab0816290c1d9840b0bc60fd432c83d5072e107416c86db253222cc45a8813100613441fa83ef0bea1c0438c819f0182050c017913b075a27841d489f288170ecc204d2e700390ece00e801514510eae0c5813307560ecc1b589c287672e5c1d5c3d5003a0eac179831487570eac1b5898a875700741ea831505e6290a1cac2f309c90dae0d981e885e7176c8e4871d0325062e0d485c90caa062c00e41afa53222dc42781ad8b9206a4800416d8e4a09b2099c13302da2bc2085c10b05e504ce00e81ad035e05b409981b5080a284c80484cd0a36178c8a78b4d0b8a16aa13ec53f213e12e43a1813f0dca19e42bf41af803a06b40b68133036a2d6440c929911721ed42028597035e284c8048247229e523455641af941a4024558416d803a04cc13e816d002a280a0b6c27d02da06ba133c5910b2e2c5a0d7c591163d05b613e813302da1dec2fa8743027e0bbc09f86310a5a099c41891eb29b905b699d836b1ffe56141e681af072a05b420543958b924db21b5c1af06c71724ace427d826609f400e8015035a13440d685f70ef612dc3a1813f05de0d062cb8a3884cf04fc3a1852d17560bc485e814d06ce13c422381c70976423c13384f3086e1b92178c52d019e1edc1b3880485df427c3a088f105db42ac8c5427f828e47420d6c3cd035e06b213ec1b5080a09d62fc87a30dce0d02125c72504871504096919c8317166c2c88597175e062c5e141ad8b9206b2117c5c9142506b62f181ac841f030c3e441ad8a3616aa099c1b5026626cc4668af0826706b44d48313003a0f9c2fc93d9081a20a4427820f13161444099895d2001083e9ec840d10461f544d0802118b616444ea811b0a2a1c949ff41ad8626083c4668529155206b42c885970a2a04cc58d41ad835a280a107c3130bf21014178418b8e822efa09bd145006e0402063c20707261d1478e85a9061a1a4c12940c58be641843a186df11e2000205fc77b080602fc9d091db072a45ba005cf8f2a6a362a002cb55031604dc16d82d300164b9c16c950b15ca0f3c4b88a4116462a6c5e2817904b2072c1f785eb253200bc40e88b1116a031406382ef05da41bc40182750ff2001489f418b826e0b6c169800b05b210ac47291db1536))) (q (q (ReplayFast.packedGroup 6 0x449c01f8591032a04cc617419591f245bc08785f7080651a48ed9009174a176c0548743027e05dc17882ed09e9000601981b50bee00cc3bd8195003a0e0c00080938b2214543a1813f0d920c5c00e85db080614a420785970b3620844138ba310921f1c44485e3185e024c37b85a30d56141c28080c108be42f4a6d918b2a62071a18bc597119a2c6a0cac5f70ef600740ca80018b2214543a1909f027e23c425c84bb231619e40004195806625746184033860200cc00e80a90bb60c5c2f98743032a2e948b791db027e402447c814902ee42b417884f50c7a462a0cac7430be61dec29f909f0afe12e425d88f10002070c33c953d03290c5e019801d081617e4266882e80671dec2fb83150e8604fc0198435213e07e425d918b0e060c5a21ac40b0dfd10461da908e81270204057809d012603ca205c40b13121042214c05114264cc455b44118042164400e840b25ce10441628a3c882317240d487ee88170b1418a418fa28e49840c743c187ea49321dfc3ab0e950ebe236925700ba066a1d5c121024a288a1cac46d071b017408040ab8156110c25c83272b490dae2fb808686cf1e8c291433f87924b4209ac72f02690ce660a889c866348e42b9431b87ce0a7a182c5e70dc50bee1ef82fa818f0b4406342f387b20e5213cc00304f1086e30d821a810b069c04242c387b20bca15bc02115dd099e26e8626821b1b3c263403180620432132c6d31409090e1e4824284971b443c5424387ca563a0c3c18728961e0a11fc23f06164f9211fc30b0a4d08863ea872083474cec28a412d86ce0402028c12d00a2005c00e898327920c0401085f906d606d4417405180a200720aec0a50e11014600b8301004204b45d285ad0b6a10cc00a81b5170a47b42cd844300a104b61808021042604b209ac7f1250504b61ea812d072a232a096c919002d03361f6860e813321cc158808680ff098c06684bb013201fa068c52d020a041c0688366815714b486a4017803a0c04010812d05c2057439283ff026a005c055824b060502ae055872507fe17e48ed81a1088a16d4a5e8968802f0c04010812d0156057400b83ff0e4a0b8409a825d04420e640d18243060508861ed825d07fe088406a80d70606243c8e880032911088612e83ff0336068c21b91f8826b175c2288135113e159c6399444825b00741808021025a057439283ff04ce0b0c110877b0856210ca5382ab06461594ab3912921650886180802107fe0574392812d01a60884161838d04ca099c16882b7060a1d94905823f11222f84186c675217508fe2cd823e860b04b416183010042057411083ff0e4a0e3415b85f904261e8c3b392a123ca034c44942c3825a0c040108989060200840ae8725025a084c2fc87a318e90ade2eb84432b4256942da85bd18cd099e096830100422624133429d8abe1d24365871284ff110c29684a484cf0c04010812d0bf2084c14e42658bae114409a8c7329be159a11fc591150508861d5814c84270e5c543412d803a05749e4815d0e4a0c0401085f9025a084c17383990672099a109c12d02ba0c0401083d5072e0b3ca2d823f0606476c180802102ba17e41cb823f05861c9409682cf07aa516c181822107fe51ac3d985b7274a054405a805f10ba1f6c1df859c825b0574392830100420ffc2fc8213025a0e341cc824310ce1ecc18182c3274a06840d180b50b6a16dc13287270d7e2172096c15d0e4a0c0401083ff0bf208fc09682f504fe4b5c3d983030782008c3d18263060a0af4845876a825b17e40ae823f0bae1c941808021056e0ed40968267860a1e8c12183c0825b068c1818541025a099a15bc301004205742fc823f05860adc18287a304960f02182c9690d2a032215bc72507fe516c3d98303078210dc15b87a3284a09543b442c38e4a0ffc2fa87410486009c181840b213d08fe392886684430f541ff82f525ae2374198882b0869084e18084290041078621b83c482bb057400e41d7a122469a0aec15d0e0237e20aec30100420c140ae81e112d2084c23a8c59060200841ff829904d60974816944f002e23ec191831b1d1e38dc77f81d70fba1f8c3749099239e3b4422383030f6624fc030850311223b6c9278e9c842707840ae83990eee4fa20aec1e1060200840ae821305a23ac2109c969047e1a541ff85f50a42084c0cf415d83c21ddc161815d002a4024173415d858607847608c59060200841ff953f061a02ac196902d002e17841d780c101aa035c15784e5009a3a747358e8f067e08844c8851b02b90ebe1ff819b18e6436c6a981691c6d0c360f082c30eee0c0401082e7060b10cc6fc42c383c23ac20d1c3ff22be066a0a6c0d307fe435c0a6814903460d9c1d742b7852e50941df82f928f20b0a12ac64b2849084e22384ab0afa1dba0f0c301004217e40f082f5071a4b5c18482130f4617dc8ed88730576021a109c38d05ea0ffc1ea873904262374415833121b6000c15b819a83c30c0401084410ef617dc261898923b645bc182882d09ca07841cc876508220b9c753847083c30c0401084410bee0c1428781e10d2a1a4c375830d0e1a561a0f0c441060200842fb83050a1e26248ed81e1056a04fc11fc48b0a290786180802122de07844c491db04aa094c0ef82bb0a424f941d9823f09a64f4a287c30100421dec4c4916f0bee) (ReplayFast.packedGroup 6 0x11960008bbc88a300045d3444b80022f02223c001170111160008ab4888300045a24437800226c221ac001169510c60008b38885f00045ab442d8002267a214c001158110460008ad48817000456c4409800229b2200c00114bd0f860008a50879f000453a43c1800229e21b4c00114210d8e0008a36869b000454e434180022a42196c00115150c5e0008b10862b0004581431380022eb2179c00117290bbe00089dc8573000459241c180022b9a0c0c3d30301053616b8106826707040998b8f057205320e0c001172617c49668b8324f62c140998b8f05722dec2e886d30bb21ec445a947f25c22e5a099c2b916f604cc2cc8b88826700045c985ed22861744978850d0a7e4b345c182b916f61e6c5cb86cf02660bbc58283ef2532183c45a80c11112468c1a481c105ae29ea177c00124f62e4a099c0010bd62e4c09992ab24f62c1215cc00117260ae42f68661170600045c98531200a00045c985310a262e5c367927b0dce3b84176c1711b710ae60008b8f17261b5c5cb80010bd21dd45c985310be20ae4883927b1816450c51485c3160a2e0c5c4817907de1b4429d92890f110ae6000912d17250a4e2f891312696101a146d3ef06fe26d213ac69104ea1b5c30e42758f3609d413ec401249109d639d931480ff000403f8af8847b000454d422f8baa4e5a110c00115821cbc56f420980022b7c553947f15cd079e000950b2a2506d602e91de8367000437941a980022b920cac0011789062e2ed886f004610440c9412d800204b20a6cb7b0b162e22099cacb0d6a2e0a041c001010504b637989da818f00045c940c580022d52055d15d033e0ec4a0340a58baa17c445788bb032101fe0008b730c3e2d9a028c00113b5005e000850b1581000600b81b5000206a400b402180be1652000c0170366000200ec05d00c24652000c0210002262c514801d00a2284c03f82d317c2034c2198a3d18e22874049c78f028e04b203fc51b00a2284c00e85e514060fbc36088b3116a204c3d88591147a4cec2fa87190782287406081430696304c442872b0962117c2cb8499213e28e2000c1e70bca00042fc87a313860074a21801520120f1c59d8acb0d9e01fc5af8c7105d62e3c2198b050dce33bc40e407f8bf24cec123882e8043005c0d98001018a2e5c2048a42802f005c03f80210866024c2c88b5080ff024c03f80a50bca26cc3178313156d0296049823c80ff024c03f8a12812704cc049801d00fe00842c885970b3628f451c8a2f0a5a110c06380ab014a0532063c4652b15024e00e80930b9225142c885970b36487428a89d513921f5c29f94c1101a1c3c04f8b3c81270074049807f0b22165c2cd832d0a2a28e451789f729aa530408d870f079e14fc9a88a1d05d60de440492ee8127024c00089df0b2209d2049c22f00ff08840638001003a062c0548409004201fc04980170bf2091c3d194430e2a0654104837d070e298a110c18b0126005c01085910b2e10cc5a440c783161024063418b804200741108093002e062c2c8859b0a2a17d45a094d5085e1c0c098862c847b00045ac418b8126005c000818b0b22165c1968b4f214a2ac20c5c093002e16442cb851505e62cd2063c0171676024e0108001003a024c20283830316031c2fc87a3032b02a403f8247288623e4760871504124d5a063c093032a031a110c0d529b5031e18a818b012614fc1e48383081e208c4059351000200742258b7505d6031a0c5c18b01260656a958368831700046c04093803a024c2c882f30315031ea6a90c52981024e04985e5018e036c0ca86ff16be14a42c8837905d6145429f86cf25de2f1c45a85f50b461ec40f4c50108be08f20cac0c701b6007401086ff0b221454a6380d701aa070ca6a9582818f164401089c308662e3a049c093051a031a049c0c5000210245cb4033872601243fd931a804300cc2f2802101261724110921c8127024c0ca81e788120bba0cac0010dce17e421880328127024c50140338066024e0f381e90002079c01086e7032a09f4049801d253222dc42790010b3617ec517852d069909f60ca81e707de008436d8c2111621f5490e898a832b065400e82c325ce13da13ac32d04f9079e0f38275051a0004010813314850a3606d82ee84fb4cc4574427583ce036c00085f90b220cb4171836683cf008409981e7045f000452141e7832a000400e92e713bd06560008274818f00045cb40c58002277a049d21d085a1f4a019cb27000300cc0288001012626240104093836a000420581b3135900ce028819500660004049822f018a0004617837d070e2ccc0638a6e818b00040498313085226ca049c033131200cc000801d0bee164428a89b3018a00cc8308743032a00040f38092818b418436e877b213e12ec06241e786ea0df41468b32832b00042058b3a80670084000c001081600cc0da8292806700cc099c363243900ce019813301a642f400e800106020d042eb823f0b221d3c51e41338bee04cc00e80010ef6231c2c89001147a09f4a9f40338002102c8ed916f080600cc4c1801d06021dec2c88515065a04fc99d814907c20ae40f383c50e0a06542eb8b8c832b0e0ca9f8c2e80670004205898315ba00cc099c001081628a2019d21d0faa218c47189c2800300cc0da8001003a1334019838300020074180916f11f2)) (q (ReplayFast.packedGroup 6 0x3c28a837301660084287850b0e5e1b6ca61858d116611c440993c904be10da010c0b3002e003c28a802f06e6008407684d2804302cc010802f001e14541b99209085231c42c68445279203ca059c37307ea005c007802f01664e949fc85f7032902ce00b802f001e14541fa8373232a067c8b785ad20d6449402d80b301ca16240788499028a0e6c06b40f186e6005c01080b3005e03c408640e581ca02cc010916f002e00bc1b98499021b134c904842881cb005c007916f0a2a0dcc0a280e508361b9c2af87911ccd03c6078800f0a2a02cc010837318e2163407993c924121112079d209081503c6007851522de005c1b982b901db31c415b93c90b1a11b2072c0b306e6020a06bc541069a01a469540b3a2de03c2010c00f2012005c07683d907ea00bc086800f002e0dcc010843d03c20142010c3d907ea00bc086837328d6476c2d691c9021e02cc0784017805e0fd41ec801704ba0434056809b01ae1ecc42383030041005e00b802f001e0fd41ec8c7310be4654311819e802f005c1ec813501e603c400782cf005e0dcc0a5946b232a16b49d291c92812043c0c592d500be054415580e50d9e12641a6837f00d2342427f8d8e81cb147c017837301ca12641a6837f00d2365a072c02f001e14541b980e5038241443428d5504790396017800f0a2a0dcc0f6829701ca070639784a482a3005c0a5919528d616b48e4810f001e145401793a507b250240c5805f028616e41fa80f3059e0dcc1e282c705d2415417f93c9094a0654a78858d06fe0d020a5c0d50552035c18140f3805e476c8b7805901aa0aa463980d702a103c60178373001e145407893c901e504d6017800f0a2a0dcc1ba841b010653ec28782ef0d9e1634888847105d64f2421b4017805e0fd41ec8017021b064c0e285ad28d1005e2c48397002d03ce2c68470802f47bc2c48375005e003c28a83730fce0e6c3b2914701e2005c0e0842f069a01a40e58d56802f005c2668409028a04d40f98f02802f31c41e7801720bd03c6287843718e20bba071c32d0c3e1002017c3f501c6067c8b783730432157c0a590090bbe4654060800f005e0bbc216883f0a1500be1b9800f01c645bc8ca80c107ea067c2ef814b201208642af85ad20d601dc06c805b11860204345811b067608e422281c10a06082428f83ef005e245c45888b5255604341d183ad10161f1c31a866701e603c40b78b0f062108e61b980e322de0654071919507ea067c10c916f06e6157c2ef80c1107e140210cc0e3232a0fd40cf85ad20d601dc345803707b20c0c06b82a92549052e071919507ea067c2d6906b00ee1a2c01b800f07b2501c076830304ba035a076c37307ea067c29b83d9232a16b4a03906b22de1b9c2af85a1016613742898ee11b72055c73d40e3829603b4a3585ad20d6051c42386090d86038a072c02b1b9a05bc7db40e3828e052c304837301da51ac2d6906b108e14ec007814b01da051c304837301ca05c429b8e151dbe038c17940e58a6e352c6858db701ca0bca076c147029618241b980ed2202211c1c8853b0d86084610c82111a960594691421182d205bc71740ed87220f641fa841d042210f40c985b3029608e4007814706e608ec44c823d04de449c856803d04d21a8c17e80472216222c209817301da11c2134c3d9087a08ec1378373001e051c0a58609113208f4108823900a209a40768385018909be0c985b30296051c32e830684d301a407790ad1a8209bc1c2844084770dcc007814702961824108823b0d8614ec134851f05e7144c26e426982e63eaa11dc6c30a763b7c28f80508423052c00781470c120dcc29b400f87b2003c10882f3032616b4a3580fd2549003e00782692329003e007823b25ce0dcc134946b23b616b48e4810f25aa054402f831501fe16248f7839b0eca0e5c3e7853b0d860fc600d823c862b041416986e70abe14ec361881a84d34b9c0078095014208ec1b980d3019e03e407d82390f6e16248f780d704d2186422e8765267201ec228858d0915003e1fa83d9031a064c2d6946b033e032c639800e85e70dcc1ec878f042206340c985ad28d6032c1a98005020d08461ec80a1012a1e1c3a641c5831a064c85381c480ff01fc28741e181b6026c1fa86252391035e1fa83d901ae51ac0cf8115001e0f142d991c881af0fd41ec85ad0b721ebc8e440b38166036c041809b07ea02b42e383d9108e51a42dc85f70a6e147c179831507e2106c20f825d01ae08440f087b2883f1b9c2af8f8687e3431c373855f1f590c561ba816f218e1b9c2af8db885e702cc28f80db0a6e0bcc1ba90c706290bce05988470a3e036c29b840501060bcc75a80c108361c5a179c0b30a3e036c29b82f307ea51a470985f701ae0c56373855f1dc10bce059851f0106111c259851b05e61b3c20f85eb019a0c5460084c707e221441e087cb0d890c6e41087fd063515ce01f845c8acf13b48254001800254722afc0012a1515060008778800b0004002453b800220da294c001290103be00080ee8a4f0004a3145238002500a28dc00120ed144600089708a1f00044dc450b8002269a281c001154d14060008b2289ef00045db44e58002290226ec0011399134e0008af8899b000459844c780022d72252c00116e112660008b72891700045d044718002274a236c0011631) (q (ReplayFast.packedGroup 6 0x2f8421992571fd212146e7417f9b163e0c2438f8e82a3415482980d307fe009c0a882cd04ba40b48188bf7273e06da0a8cbe1174a15ec06987a301ce05441688105020214cc270883482a32f845d2857b01a61e8c073927108f64804683853309c2040415882030479052e28b8ff0822b157c3738114826b14ec36185330a2e3fba08acf81090a361a086c5af220d03de6bc8491090a3dca078d507090a126c7be40e78626023c5bd831301e2255c073831301e217c408688e716c216345b140e7862603b4078916f0be2100ca34877b24f60df43cd879726fa4394353811501cd03c609a80f1175e0c4c07683e720764a6c07880f706fa2d9209ac313256a28bc07881a701e20f348078bae81ef0c4c07680f107ce49ec1fd9131124e030409a80f715a244ec401882707960f9c206870b034e0e0c51888d5168503de0788313026a4ad407b8a30826b009c18983fb2262030407694e30bd622e446293350f6a095c1d190e9029603dc09a414ba56a2b3a09ac9f705660e0c50540f1862603b40478b7d07de03c207bc31324f60fec89881a701ee03f44ab86e7124e3aaa07bc313267617c48a18ba30b1a2ea2078cc0b011e2dec5d78b9b01da4a6445c87b5262e2b3c95a902f145e069c20640bf82e23712047c32f011e03c428e80bf276e446c07e928a817f023c60b93b701960d94007813b017e430c88d80fb00864974124832a817f023c0078c1702761b0c93d93b72676033c05f8455247248b430b90890f4249dc88d80fd1e0610fc2118a4b0b32293a05fc08f276e032c1b2800f027602fc3d0927722361dbc07d876726aa010a05fc08f001e04ec93d88e70dce374423987a1053a249c1878e5e811f3744076927b0be2023c3cf84270f2a29cc9be896d0cee087430c86d70eee49dc08681eb0d2e11543bb80bf24ee0ecc007813b01ee0a747818a811496279c53f818714cd03de007842b082a355421f84771509023e197927b0dce4edc060800f07ea03b41d787a10eee305c4b6933d01ee052c09a808f02a22b342c58ad282a31b442f4883e826b1b442f4883f13ed023e1f786d10bd21b0c0608135011e2b6a09ac6b50269052e36180210da63f8c0a58f9101fa05446e28fed026a12045ce415188c228c20a5c46115a104d60488f9101f2382a07bcbbb147a2ed4570818716a103b60768c1701da003c93d8b1b1406173409187a124f603b40078a0312da4cf45898aa90a2612cc1e980910d6a49d2076c0ed24f62c6c07b812724f62c7c2c98b0c824f17c4496410d8f3649e207bc8e7026603b493d933b15f649ec593927b06fa03dc99d95850e6e04344fe92a7256a2a8a086d27b0d76280a07bd157225a2c744fe86cf0bd60f340d3911281db049c09980f70b1a043493d933b2b0a03b41be877f140503b6ac280ed13f1049e099858d01ee043499d927b256a12dc093837d07062baa093d585164e4a9c554410da4f62c84212810d13fe4ad455292a706fa0e0c57b88d515d90436480864681ef163493d86d711ce166458540f387d221da078c5d30a5e4552076c6470efe1f4c1be901b29c62bf2075c7a10eed039e0ee83c7078901fe91188348073140403f80b301ce00e4072c1a5001e139201cc03901ca020c034841917a2222c15782a7232a1c641b040e780fe08f2059c0b30a01039616980e480730b4c01c80e58836037e041805080730b2c01c80b30106106436c80df035208f4930925d228e031429d84e524da022423281271bb637641198cf881bf02cc1658039228e4bcc92e823d0ade0abc06f8d4b1d7208cc77440b385a6014201cc2d300a203941ea82cb24020b4c1f9800f016600e4073823c8073000cabb803923fe503c05a86170c32476c13183590dc250ea073c00309e214e427781a105520abc15a93c5063a0f14354831f267e253c07380eb1bea34041138dfe81d70abc0758233045637ca075c0eb19fd039e15780030ade0aa41e2831f063a0ad407780e701da03ac3768d9681db34846d08dc102fe15441b140eb855e1a14114856f055e0ad43768d74816714ec05d80b281cb0f549c1828b031a0b4c02880ef034a1392071c88b26b2452203fc2cf0a020b3c16a82db01c6235c0078a031352069403f85571625038e16a82cf1551035e2e993b0819b185ca4c407f9352280c0448aa880432ba435a8bb8802f0e7c307400f80fe003c1fa85f5033e0524a34837307b2005c25b8371000a00840c94017802e0dcc00782c30e32137499d850f01821f9c06682ee80ff005c007871901820b0c99d837300fe137406b82c505dd035e066850e80ff03dc1ec83f5001e17d40cf893d031a052438c80c105864cec1b984330f6e0b6410a803d12561f9c781834d065a03341e74017801e0b141b98017032900be7228ea902c6361200bc00f05860dcc00b802f00fe14ec36182110e3a02ce06d85370a3e0ea203fc41b010500be1ec800f0586036c38c8017280e00862d791ef0b12003c16183f50bea067c99d837307b214ec361839b072e1d9436c806307e1005e06d800f07ea17d40cf82c306e624f400b853701d5005e00b800f0e320304161933b06e60b2c26980cd062d005e14c878101b6003c38c80c107ea17d40cf86d505864cec1b983d90bd61b6ca439449031a449c03f8917107e187c0fa8411097a038a007c017005e) (ReplayFast.packedGroup 6 0x12aa04bc055032a1dd406984a507da003c272817907ea062c06282eb07a24bbc45887cd04ae22d440185eb0d9e08f40db85270dce140410a913f012d034e1fa805501c6062c00784e510ae06a41e9933b032a17ac00e80d3071e53bc0d686690d2a41f489c85010952092c296853a81a70fd402a80e30316031442b81a9032a17ac367800f09ca08f40a5850101a62f843e7813711a5052e14c883f0dce03043e783fc81c7003c272805510ae06a41e981950bd61b3c0bc801d07ea036c00280b307aa0e2417a835b04b20fbc99a92b709c6207406088b50fe6066c4018783028e0e9427b875908e60ccc0ae827f027101560a580550bee1e7491a933d01c60f820cbc00d209101563ce8054831b422c450879880ab130c002818d043e0fd42fb946922de2624007933d06be4e8402a80e30e86111421489f70242429c71d418d8bee48d44c480e30e0e140a071c98901c614020a5c79d24ed038e2618045001e13948ed80c1094a0fac48487ff20de1e0c27b852d02f21b4c135898923b245bc2fb877b01b6001406282eb29ea31b46458c9503ea05dc1788c91020e2f5c08b86b309b21cd4642409787ea07d479e829f054200341d680c10e32066c110814306a10136738815f1b2100960128497092a11fc6d54025912e126c2428fd6801b0b3416c8025012e00342af8236801b025c012800505ae0b348ed84030196033c026823d23b6033c8b780e326ea003204bc025000a0f6c16c80971086476c06580cf066a061a081c2412741025e01282d9030e009416c82cd0abe1b9c3d18cf1000a0f6c16b826b01b60054a28926b014e20e409484b709821ee42d68197113614a402392d51f723d940818dcf1fd20ca419285331ff63cd423a864504460e02012c0250da603b2012c0250f3610ac305407f84ea539c27440258be201fc04b82cd0dce00940b88da480ff025c16686e7004a01fc286814b091206e20a5c4890f22143401292b505ae0b34073892d0296485402f90b70951052e3c880db0296058c0b78e4d1e9a043c09c813b014607947018f21098a14f20a5c79104d635d46cb81651a4a043c09c813b014607946828d63098a41a203fc097059a1b9c03f814b031a14c4073418d8f2211d40c69223039605cc6cb41cb82de11f47d3407f859a1b9c04b82ed059a1b9c01280fd0a620674073818d0eca01fa0a5cdb902de3eb204bc2cd0dce025c16686e7004a052c7658ee11a9a12340dcc60b0eca12bc073414b8dce3b2c6a685310922039a07ccd4d02be399a04bcebb02ea3532012c5f1004a03fc07e852f0a6244c40ce913321360eec0f083fb066240e42e88c73008314fc8d140258be24ad402091430c0a009401f884d09ce457407c819e804b025c30587610eb61d9416690050dce17c48a18c0b00820b5c135814b07b609b44a1833708ea0ee417b819f22621edc97a802519fa113435e86990372076448841b9839600ac0dc816b1c6238ac3788e2c8373352469d8d4f0c7621a433181b903cd072e0b381ca83cf1bec30a41cb82e234846938d130c764274434414b8be2025c3058765059a401437391431816010495a82d705b20e741fd819f22620d741aa81470f6e079c0a581cb03b210fc0b88d231a3e1bbc69241e78ca611340e581d9087e05c46908d1f092a2a1204bcc0b008217c48a181eb0ca6079c04b80cb03c244c20f5c1eb08b9079e0f381eb06dd079e0f381eb807e0caa0f3c6570c9a194c02090050eda0a5c0e385c722ba03e607c81e08083196c020860c83c30ec4a3341dda46e0cdc329857283b3059c0b88d151a42089468941cb801a22ac21f8e310dde38aa0e2cc15038901360268278838b0ce40b581551a51070636786d31629063624784911b7d05fe36786d3160d052e1438954822b259c8aa4047808e4bd2022c045022a4cec22541158b26039a022c01d094a0454202851b0089045600e91db094a031c1f2801d01ce030406780cb01a61404369813510421ff415081150a4d04d61f2837d010a13ec12184e5035203141a98838822b1b4c28b84031042209c3fe88491112242418286f70352112c35582d70b8e18cc4974073875a0e8403982a2812720544098803104a1d72022d3a10e56100c4c4933d23b645bc28081a90182050c1f589091002204c0ec834b047a1964062401d82960074069800517c204d42998093008a0fd400e8433075e2f840a5800501ce0454364858705820ed497d90bf01e10456073801d0a2e2e942ef81150d0a1be4443901b032a1e241f684a4826b034c0028104822b011400e80e70296001406983f508660ebc082833d02021384299401d82960014073855f0dce00747c6849b1b0d0076373855f008a052c002801d022a3e0200ec01d0fc90456073814b000a117c08a4045829600143d181e70f46052c00283ff01a606348299055026a097415e8bf7211a039c0bf80450a66145c7c4417fa18205fa09ac14b000a1e8c0a880d301ce0fe409a80a9020106363d1814b000a039c3158587026a0ed4a21862b02a1052e073814b0d92157c31582130f4604d400a8151818e06a40ca81872149052e07380db02960fd432c818b0166145c0ca81510479062e1ea893882a30d2482692988297039c3d181510dce052c00a86e70f463bec0c3c0c7034e13920a5c533029505460a887a301ce))))) (q (q (q (ReplayFast.packedGroup 6 0x15ac3c0813f10221b24855809708ea034c3b0839d2982087c28f85370362103c41388890df23b8c399802a81a707e4000824b1022025c2f987430a7e15fc478813f215619e45d58403000a0144041915b0ef6074c06e94d306160c9c3af87050a3e14dc06993fb0d4a3ea47b48e491f5e09e415690b90cc621b47cd41d38a7e15fc33c88f103a60c9c2ad934c83a742ac028876d0d2a13ac84a851f114e108411e41418a12169c282400184960014028894b027e07e416291db267645bc0cb80970002074c28f853703623a9475a82b50eca01ec8c6948708b900060fc824b2676025c8b78005027e476c1a780c100a2252c16287430ad61e040a0813b000200ac2078e231c4e389441081bb0cd61d943b082b50ffa38b471985230a0218dc37d946d11dd074e0a4933b012e0d3c02886c7201221bc0e39019234a00f40e981b11d3d074e3b281d2849f015404b424b858a031a088c1110479090e07385170a66034a0fcc8e7058a090c028910d01dd01360fc804c8257456c29f812a849301440a0819a8487239c002424185be0034172402f9e0604d4017423b8b32039a11cc73d0a8508de12e83d707e60f12115c5d305223eec279422982fe06c41094227844e08ac114823389560094295855c84531e84239876f072e003c114422b8f421dc41c883970455089e1138391072e1d8c115c00f027620ec2e8874e844f1e8411383f325d61ddc114cc170275024604889a0844f1a543d094ac84431b3c13242198d9e275a035c06b01cd085628c80e684271b3c36989aa84231b9c0bf8d86841b41640e2420989b612fc03e8100840705c40ad8d3683f305d40fc407b80f612bc07342019b723b840b18e5683f3058469941ed8006426c91684d5213d07ae0d281a181de031205ac1a1033e319c05a843d180902d69d28c73016901be03780e6804b12b401280e683cb1bec018417d834e05f20e4c29d01cd03ae21d80e783d6039c07581ed039228ba075c0eb06261e840f68c1703ca190a075c0eb062507d6a93952e83db003c0f5cb7b01ce07b40f58bae83e70b9420b82e683db0fa40f98a2f25b20f341f481ed081907ce0fa900903e507d60fa8a2f03f22e6c18981ed0a4a08045b283fb11aa22fc8988b4107be03041c18acf011a1f22100c3e903da4b647fe41f981ce27220fac0e707d2272408f8b9a83e740ec80781ed81ce06c44e441eb8d360c4a0f3c6b50a4a1bda0f2c11b250a0c3a0edc37f165107662db86068127024c1c383850861024e1e0838308110006000809306d1074e127839c839711647d88456839306944e441b980320f74184955d066906de02f88a721161e4c97a41afa4f600120cdc0ef00a1065e8b7805923b5062e007836882fb05f4090890281bb14fc2f9874303f21db42bf80dd0ac9061e1c2818580d235020aec121011238948df8de282a303bc60484308297424484941478d6a28d20a1d279027504de09d832a826b565c5464111818e04441c3800500a201a40d9851f040104460d880e3800a014202ac0c701c6015406240e38a3e031c0d983830362103c41387c701c608f4a2986c481c7147c06383830362103c413888903660dac36486f90d0a081c1c980e3056a094a071d1db0365034e361853b1f5502ce05985ca81a30efc1d58a088167566c01f93be81330264737815f1b1d02660b081751a61025e1be83830999024e091843480e7022c04689f680ab06c407740458d2a110c255401d82e23612002c05513120074063819507d21e8c02a8005008a538c36788b90f6a01cc82a809303524c5c27b843317c203440a380968127031c1fc84e5030e5482039c01d0f4600147ca4055800a00742808367008a001420185f700e60dac3668055072606b4a7788c1034245bc065814706420bc401e81db0a76084202ac0730bee00740638501047a096c062833f104221243fe80730bee100c28086d3008a007406383e7000a06848b7933b0182032c225913b0642179c0d480a3180201540834073a3b21294022801d0a020014063837d00e6046c04981af003a0014280804523b21294063837d00e6046c0498403047a149ca198185064a074a049c4a5018e03141e4824305d6208c40583110392024c11e839d2865024e34a824e80e7129400e80c706fa47642fb84030a021b4c02283e7000a06848b794690182032c0a1809300e604d41a388211046149c3fe880b0d2a0a8c89d94ef049e0e8c0d48399039220e406283110242139204bc4a50f02112ca3c872f1f2d015629684f6800b015428086d30009015602a89890329001600e80c7000a12941f2800d035202cc006801d0a02031c00284a507ca01540ca81a90bfa2082002c055032a17dc00681a9000a0074063834306d6061c3648873013207cc280825906361efa02ac01d018e0fa400681a9079601541688501012e12940fd882101670df427d409780aa0b4428086d1000a0e6400e80c7001a06a41e5870107f60bd4225820d0bd2220441f8187018206842d685a480ab00743c0800d000a0b7c02a84a50506054202ac00d003a08f406381a907960dea00ec0db00aa065436780d3094a007400682db016606a411e8111100622d4977401d80aa007404b80d3094a06541fa818b018a0bac00784e507a217ac0bc839b0d2a065c0d681a922722074280843307ee) (ReplayFast.packedGroup 6 0x2aa05ac1ef02de0252057c5d50be202bc43784d71152043c0a488fd016903fe10b88af021e03fc09840eb949a03ac52741318b1e085a07fc217115e49641d88157076a17c42ea8a97008e07bc0c7816f02fe03fc098890c82ff085c0f7804702de055c18180ff02cb07bc0b78165029607220b7c00f05cd05960f7800f0956521c17381d7012a4cec1ce4131842e49641d885f10baa2a5c45781ef001e04c40e185bb0a7e035416e815909560a2c0da907d0d8608a478181351f2105661d7827e82af42b42aa813081ff1d9404a40fb89aa00fc2ac9400812b05cc1604047801e085c0b288bf073a17540c89259001a011c082843d012a35ec0ab8e6c812b05bc0ac8d2c808f085c00685d502ca064492c80950142101c1de83bb001e22fc1ce9443035e07bc07d915d008e05fc07f81af0dce003479c8e1b1ede0a6c076417f8dce0e740ed817f1edd05960d7800d042e17540f7818f001e44cc153839d260602a4147816503b603ec47686c31bee2922153d1330196003499d824706de028408385310a5e270406e428f801a17540c7839d260602a436180ff11da04d47b640ff8d8605bc07f8d8482cb0034083818902c7058c0b781651a2d058e6bd81631c7d085e0028211036201420f7c00f03de00141534211801e031a0f7c2bd0422105c10b8617256a105c007824107be22fc804824b210a026c05685d50322101c1dd84ed051e225491d81ef1af625049e4806f08d2117434684aa84230af4842809b015a0f7c2ea8191080e100c0078417036201a41208210857b421404d80ad07be17540c884070806003c804841703ee06c453b8a590c3e29f20fbd009256a0f7c45f8991210a026c05685d50322101c201899b132a0f8c15e89d9038e07dc8ae42bd98e216344c793c9132d085e1ef88bf042e003c12082bd07be17540c888bf05720b060b88d7a857b0dfc1c38b5e857317542f8800f073a0c9478182b78eca181a156c2ad09c90386337869724e2409c0e680e0856714bc00242b18a62001214ec00d020d0a6614c80e704d23b0a149c07d00ee13d213ec27d04d2039c7e4427d9b66096c6d341bd8cd606f213ac2751b3e09a47de427581ce096c6d4425f8aea4a82093c6010d010386070827d2319023e04780a9024e2dfc2ea926b15921ad45958b91001a06bc07686d104ea02844548293226645740c8810f020a1b9c96a85311f22361c7c0903904be3de2149cb2b024e2e4407683ef015207dc5bf42758baa49ac0938ac901da17c45958b91152e030414940a9801a14bc0548106824f44b42978bb504ea44b428685d524d6049c96e427596562f0a124c88d0ab2004630b82490022424a100c54f1ca904ce7e182691b49049e35a8ae08217042c13282571b59018e2f6919300c61dca085cdbd04d23f7207fc0ff06ee132207fc68316d103f607e8da304f236f207ec0e704ae3f3a05fc0bf1b5a096c6d140bf81ce09a47e0400d800a03f480280fd000a04cc08580ff035e1b9c0068c0b225a383c807800d017d042e07f81af0dce03f4002810b04ea17c400692cd0d8600847f6410b81fe06bc37380fd011e09040768005001a049c34a807b181644b407c884d0042042c289820081ff1b4c07640fd81da1b4c00280fd0a5e14c48ae81af08561b9c07f8133001a0a7405fc1a70d8602fa14ecd4d04d23b5c91182571dd502fe0a380be8493186422784be828f051c4fb4133811e04ca090ca390242048e5a68123142507ae1328d4482fb0a746a4405582fa07ac02a805083d706bc0bec17d09ca001402881eb0706031a0bec24909ca476c063800522de04440628393290e05f2156c12103d50aae002812c84930014124428583d60da2129c25304c313940d280e284a7094c1b481eb01c5094e23284a509ca0f442c68f1308961f4c000901b25de065210dc7a50469081e26a855880930b241c982610436081c024950904a61a3c4b0428384d2096c6be427f850609e413f427b80d22f4469f8281050a09ec2a68910854f44340284097812e131c1bc843085470be438f825483b7076c538837914c9076e1c281da8543370c13c8da6853f369413c8dbe853b09e46a142999a8a096c6a1407980f2135c25f42978bda427a0fdc0d900b237420dec053068a15a20bcc9c10209042e5dc810b000a17c433f80ff800a17542f880ff01fa2a5a085c08f0266003438d8a350da20fbc3ba8179034e220420685a70b3e208441188270b022b5c80d87fd03f606f43ea888904b21abc3c2829f2ac61bd442c88170c761bf4335810a852717ac46242919a82057c731418b83d6062a146c88b24de4522145c52b21a90a1e2e894c883b316c40ec42839eee096c7be427f84ca3dca073c49101cd09e624780e680db01b4073406780ce039a13ac51701cd09be24b80e684db164c0734269890a039a132c48301cd098e23f80e684bf11f4073425b88f2039a12bc49b01cd080e24a80e683730f6c4ba4013802606e20a8ca4702a103e610180f8826304c4149424b843e0a32113c32f044d0536051814c843718a410d41f98266270a047c08f000903b6076800483a70e1c09fc38306fa298a07bd58d00f503c6326888c81bb039c07b90c301e10006473800081a71224073408383d613f404584f68003092c0028051000217cc3a1853f0afe020c47881f9058a)) (q (ReplayFast.packedGroup 6 0x2f940b88c488127051c3618be48123211c0434059929a05d46c4404980920162047c4ab0391021e8428004810705c4735407d882e0012037c29100921ada032d093001a0e3202ac05505063dca02ac28301ce35fa022c00d0ce61582002c00501c500cea008015801a00ca007c2571ef9001600780c7008a003c03280ef01b6037c00a851500aa021c00287a30b1a119411f826d278601bc03e808309c901f606d80df001e1e8c11f8065081e209c4448045002a14543aa826d00fa1cac9e1853b27ad001606d80150a2a0194077800f00aa103c136808f010e208c4058045000a01bc04980910a01024e272825327b6027a048c2eb01be1e8c002852323b20f24a0e801305c61a5425393c3035209646088464811f13dc002800f03660194077800f00aa021c280800f00ca103c41187d502a21394009821f0a4a036c00a851504da209c4448821037e129428887550e561cb439893e50d921bdc37c86b10435021e03281a080fb004c022806501b6507416482a480ab001404b4045808a45bc043404580aa004c03280ef000a036c00a851518e6449c08792d504da1a54022846280ab003c03280ef002a021c02a807c810f003c0d9407d907645ba007c0db01be1e7403280ef001e0a1406d80150a2a0654638806f800a129200ac01500cb06c40d2821109c9005600a8005000201940ca92ef0949019600280ef001e094c29f818b09ca0f4415685f5000222c445a87d50f62060c0ca84a50b46167c28f86cf06f20bac0f440599a520584148405182ea30fa024c17102ea0a42023c25701ce3f4201cc26f04c6034c6ce40338076041a017c9cf0122262a00ec63b03a1001600285f7246a0072015c0d5282d007600e800500aa091c01780c70056004c17d8051279208fc3a2839311a2093c121402b805e00740028055048e004c06f836b0f1a1b7c36e802b0e8d00be00291db000a007402a85f707f60e2c00e800500aa091ca4380512792004c2fb83fb018e0b8c0438393231a05dc0d881f12892306c74f83830889001600282ab005e00cc007839109ca0fec0cd80c500a210741eb815d035100ce00e82ab005e066c06280511022112c0ca8391001e139401c947f055a22c43ea818103520b540c3823c805f098400e8247001e04b2015c01307261a4c01981e30ef90076002802b00020072015c005025a00ac00280e500a100ae007800509ca1fdc01584650b9a531c060819b032a01440c583d11e261f4c3ec851f0d9e17ac80d88490f8e223c60093490d8a06a427b8501009208f2015c005003b14542c68464802b00040d94013803a004c10b802b002a066a015c013000a003c0098051003a085c804809301be0b9c74f839d0eb64cec01585150ae215b47308ea300c201940d94013803a176c883801d201202a4017801327920c242ed80470322217c92c809d080e02d4865852b09c20ee42f8860700b2457402e81c90eca1d7c12a40598be2181c2e081c700c2151c0e48765054500be00e90090152176c023819110be496404e80b50be200bc865852b09f2170409e853f009f09b428a4047803a02a480485f10bb60ec4a34819f008e02bc88340478be20ec40cf83dd22660edc00e80a92012176c8d2810f02ae00bc29580a7008e1b1c03e8293213e03348258158808f007405483b1076a44cc1ee91a50be2067c0878157005e14aca3480d9008e101c07f818d057e03840b240478be251a40a58298805f00742ed9106803b00bc00e8217000a066a00ec02f045e04a4097801d001a12dc3db808f020a14c4136401d808e00740538e9f02ea34fa023c01d014e025200ec0a7005e08bc46a83dd0baa011c0f780ab280e2fb497a86c3057204d400e4047805e003c89680a7008e01bc05e4047845e0c9418c8329025e04a49e483dd24b217542f88847113640440ee85350c0e1d94255940d00c24572017c02f001e016406d8047009e02841ce80a702ea3a7a053c00f03e5028602c802f008e036c00788e100dd013e06d800f1a7e013c47082e6809f0e746a081d303b5011e0078059005e024c023839d030a003c0498059005e011c1ce80db28de0cb2023c00f01260164023802f009e3a7c6a08069014d013e02c8047005e0284053800f01b6032c173806917a2036c99d851507f6026c1ab827b0642013a065c0db001e033a053c00f01b60f0420483c90196029c067c0ad05cd029e19080a68197003c04d82e6814f003c1e0916f201e0d32050c05901b600bc69f8069296a0cb202cc047005e032c00280a7228e02840d7800d001e22a41ce80591d3d032e023802f001e032c05680bc819701442ea8047005e003c454839d019607fc055912311ee44cc42091270321032e028800f03ee105c125828d05023a7a02cc28d027e076a023c0cb00b24214023802f001e02f617380bc819701648428047005e003c037c2e70d8634fc7548069026901660078110808f0014006802f256a17c42ea9259115e2a5c0c783b1019e032c20381c3007e041c29886c3183634fc750806f01d500be0178059008d02d62ea83bd076e101c0c840599656085a017c217165607bc10b80ab0baa063c007813100b2501c07f8189029202d41ce835d05ce1b0c0174149842e17542f881ef001e0adc1738162826307bc10b800f22662fb445f82dd073a0252055c5d50be2) (q (ReplayFast.packedGroup 6 0x17042bb81551a69012632b87bd08b2002400385ef0416065201bc2031b6e2f9401b8dc90af2011c33e92a10066424c0038174808f018c26a825e806f080c6db801517ca1a1437d803700c613548468d73008a15ac05a81ed0b82006c2bb80471a69011628a92570ae234d201bcbe50d0a426c6b084cb0a92423400d80311a4617bc05a80338492433200ac019001a04140228019002a0a740248037004a4734019810d01421d943af919d087a0264131804c809302bc0319238808b006400680e10032011400c807a808f1bec0de40378032003404e80b502f1006602382b1001a040400c805500ca011c15982b1001a01241ca862112f2039200cc2b1001a006430b864d0092003a00cc00d00ca0acc158888d08b200240038019041605fcab3875f001d006615982b1111a019419580e50bde006405780a90eca027a00cc2b301ba019405782b1001a02a404f8019006e014408540dd80ca058c08b4079a3ee0aec0a386e680cb01e406e82b10566019422a80de81bb011c00684a1020101e615882b300ca115407340658c2e0acc158800d00920372007c06504d2003a032cd7f04ca360a024c04705620192023c2b100f2011c05a809701ee563413e40478092026c057809300f20ac4023827d0fca488c1064047813601e415880470541012615880f70092027c3b28133244601ba099c0790562037a08bc1af0dcd04560e5825b0265012607b811500f20ac407582990eca488c024411581ee01e4158958d053103de03c82b101cf003401c406f82e601ba03cd22905620acc91c800d10fe186403c861701cd039605a80e50a7e049a073c0af01ee323c6c1826901ce3df207bc0af04ae2f641328d7f01cf424c2f78061016a15d48ad40518dda3df41348d82807301447bb80e71b05006627680f70656499400c807b00721d6423592230229006600c853481ef00643b28535004a01ec07b8f4881a705f412b80e71d8d028e12b81ea8033029c8d0814d00321d94047926501da1b4c01bc0371dd6095c6a6403782ce396c12b8d248033498c069800d012e00dc09381910032028c2a3814d0656155406fc00d00a9028e06981910032053436180411e92023c3b2875f0ace0cac06f800d027204dc05181df0371006604b8019022e4ae40934191814e46840c880a701f209b40d789368323053402085851e921d64047414d8d86037c276846b21260104030820c81a700342768561032205340694191802a40e20a6c6c30c92159c0a68459007100460e785ef004e14fc05a80af0b82004422c888d000e06420e7d0c308aa115c30b9391004900e601c827481ef031c2f780f6839704cc0738dae839315b46d741bf81ae14d20dacf5d1c3a0a6c7fa41b38f4e1fa410240d381a6080c0d940d3836a098c0698fbe836b3f2c12d8fd68367099413c8fbc832302bc0c88009092506a6031903e8343144c28f89ce808302d4020418f8a7e063a020c0af0081066e7ef82691b7d065605a90b881c3038413180d31ee503867bd825b1ee900160708004824f049c00240ab815600120c9c8f7000906461438004831f4774002418d852e001206bc0d70009062e0fd8004831323840024187844e00120c2c23300090606115800482ff076400241778cca00120bac1cb000902ce05980048287050c002416fa00a001208ac115000905ae467800482cb305c002416391d2001203fc07f000905863888004821b043400240a5814a00120afd31500090576595800482b7187400241598cf600120abc8db000905462a98004829722fc00241498cc200120a3c957000904fe4b78004823b0474002413597da0012098c1fd000904be2c78004825b566c0024129a77e001208ccdd1000904467dd8004820f4edc00240ffa2aa0012077d259000903ae93f800481cb4bc400240e3a5c2001206fd2b50009036e8ae8004819f22bc00240cba25a0012063d157000903168a98004817b441c00240bba236001205ac5ed000902be2e88004815317c400240a78f360012050c60b0009027e3038004813b1814002409b8c02001204bc5ff0009024e2ea800480c7174c002405184ae09e46be40378d42082201ac3cd11e500b600285ed0c061d6409540238046171c0e3811880531e840024003800a16e42d986070b7e16f446d81270a6200a40019407077a44c2014c0050b66000c0c88193006e026c05a401d828e06945fc4003800a000c18085b90b66181c04f809d005200d441e815b06522f3c5f4801d0eca2f8a00ec00517a616f400e821f044a2f5402f835d00c6429a00ec00517a619142dc85bf0b7a049c29888db00a22f54333823510f2425c00e81d504d600b405d8bc880a300145e985b90b7e16f4093805f06ba1d6c8538beb0afe1bec24e81cf17b900d600181710053001404f809d060216e42df85bd0b66181c0938bd1006a01440af8329184e313401482310446311c85f8c32805300d4322802903aa1f8c84b909910f245dc62084a3093a311c43a8c42800700142df85bd0b7216cc30388db024e14c400183c3012e027c04e81f50276468c14a8093006a2fbc624807304e22b5a049c1a502e2024a04fc16702d62f4204bc0050b7e16f42dc85b30c0e236c0938531012e0cac3b0809d0ac61d4a04ecc0d02e22f3204bc003078616e42d985bd03ea04ec8d1829517f2) (ReplayFast.packedGroup 6 0x69c4c54033805600d41be8032806b02a400681490056013411d8034809b00344ef404380ae003401dc26d13b100d64c38219006900e603180e2806700344dd402b802207e2014c093228100960d58c068047029c872401f8006311200ec0a702050046054800d0052054400f800707220e5c0bb80110176041c08c83f502ca51a40018143274a31cc144818b016e00ac11b802f00390046054800d0052054400f8397004a04ec0038177002200cc94386c30045007600686c31baa00746ee4033804a00ae054801f072e00a40a88032802302a40148151003e0e5c01280330152003400f839b07ea512400380010dce00a40a88397004a04ec0bb802b0022084c72f401182e21b9c7188dd500220702015c00d0dce34946888213034a0882012c0a9003e001c014816b004a456c3208757093a04b2012c0a90a7e00a40b580af003e0e5c0038151030e2e340c7875700e5008e71b801d1cb9007e1958029003e061c02c401f801a01d429a80ba8023022c03489ee801f003405480130d2a003c338819d007602ac2d080a5010e211c09e805d00b60e644bb400f801a1a540498c73274a4504028836d021e449c42392d50732017c4bb4007812e001c0128011001a013c006800f000e025c00086e700da08a40cd826504ae36ba007c135001a14d404b8007001e00340038097011e137c15782b505521aa400f845304da145405a80d50606071c3d4401f801a02a4032804e803302a4016401180ea0122003c0070013270492b80da800f001c04b801100fe001e006801f073214d400c875b0ec2009c01c8007027600ac00480430b7612ec26b932900c2254c0114043801a007c00c875b004e0e6429a87610072001c09d80b5024e15dc0e24009801a14d405a84df09c21354088818103c20b24a34800d016a424c30b845b00124fe2015c00d000e007c29a8019004e018c05a80710aee48ac00683990a6a1d6c3b08027007204ec1cd80b5012e034c00a81270a42135c0218245027600ac006804c80e3003400f8019073214d43ad8761004e00e4003813b0389001e006801f073214d400c875b0ec2009c01c86c700e2001c02e86b880e3003400c80270a6a02d400f802d20120e643ad876100720e6c04b9093019a011c074854510de5172023c00d0a6a009c05a802d01a642ac031850d000215dc09384b109ae2a5c060800d00e207e4079804680e301ac0d8829f009708ec268403980c602d429f951b11e206a40388b8c8057390413c8e42803f00340258079004e1d843ad80290002025c8468535003e04b40158038803f003429a809b09c2135404c80b50b06546c00f81c4813302d42bb812680f302d403c80970021012e05a80970096003429a8010812f00343b281bf0141006604b8048801b0064076800d0da63aac0b88d86803300640b781168107020c69c402d89c203bc06783dd040e099a00ac0150059025e03180ea81130f3450e407f80c603fa029c1a10a1a014a03dcb05172e2e0c30f81f880f3018c04e40758052035a039c49d222901b60518d4904d23b52033c11922de19c4114405781520522017c02f00ae01cc0448a3480cb545c2a5817a80af00bc0398ad680070edc0014055a446128406d401180f60044012404b80c6027a015c00d05ce4024120825d016a19c41ff804b0056171c0a7805501620e7447d80428097012c3734055864604ea029c063017901464b280b9019d013606881b10ea5012e15a8134808f2e5c0d889de800b001403c82b5049901161578134807706740cf83ff290d00de01d803f019d00ce0918301024a0482018c1b1034a004c4f2402d85c600e200dc03304d200cc00d802d04de3f62016c01b021600b400d80be805b006c019802d0eb209a47f3402d8066006c1348cc1006e00c43dd9227005a025c3b54031806609a400d8dc9006201143b287630239011672a81691f4900de0198269003637240188019027e14542b88e791e5a011c0258045006e559a025c223045a3d5c7d2830d1efd011e1348cc1005a025c7f340458a92395402281e51fc9011666080a9217100c6134864d245a5004796803f00623f9401bc75f1fcd00c672a801904021bec018821f00da466c03f82191fc500ce00d810b00661d946e54033ab463652016c0fb01e1007e01f81132056556a00dc01f003610e407e401f8ce611bc91180da803700cc01b8045005a423402680511eba06ec0258047043e019c00d856f1f1648b400f8c830f5a04a472c8e0908d6495c4e091cb2542197c73e8e1d036a37241a2810900ea06ca023d08d1eba018c00a826f1fd613540238dc900a6495c28a85711cf9014e33580b50b8215dc73e834500a61fac42d8153093e39643dd8ff680a301340198037008a56343f280072802063426a80c6809b00dc7e78673244639dcac6856b005a42347aa803300c6011402685751b92014434b821f037a1bec7e9875f1fa9014632792551e521bec11181bc809b02d411c84b9265207340bd4033806e01140168033009209bc7e64049803214d2019c5ef016a00cc0ba8009000e424c105861708aa42e4059404599b232d43268056805b00dc6d18dbd0c9a19cc016939108b100b63268be52b1a1f94003845b031a1354016403784ae368c5f28015040636dc01b8dc70f76348c024806309aa011c6e48045016a)))) (q (q (ReplayFast.packedGroup 5 0x69400881b100c6052404f809d24ae15dc0ab84d7145202a40a4802724ae15dc0d480610fca018c04e809f00221c54023400180160002007c0a9001a024c096857712be00a2005c00f0126038c00d80110016005c00485eb0d9e01ec5c1807d026a12cc56580c10a0e207c0f340178016003c00b80090c3e0fa480794e30c1e0f1c45c80c102961ed409a8ffd15f5005e80794e3078e22e40a5861316d1003e04980e3003600440058b97177200240078087031201f40408b75164e0df4107400f8012003401086c315d202ac754808d05c637ac09a843d1155002e0548093013a006c00f8131005a0142000c017001600440008b968017005c0058a43000305bc0538001028e05848b7819723b63ac49d287aa8017005c054800d001e052400d8025003a056c0058bb8803b0074004402581520024007814900363ac4053802b026a03040128bb880571b9c00581c11d55007609a80c1056a00940af8bb8801f002400680a9000e006c035802b0092018c00e80e31a8209b411d837d170e145499d800f02562db2015c00900d6351a00ec0a900c6027c0a48759003a133cab2401d815205240364017803a522c05480090036004400b814900d6002401580c1018604d4582402b8012003436780f50f86406c42492ef042a068c5af401780121b3c2f5878100f62e0c09a80c1002d00760048015214a538c80789f7116a22e41d183c910061ed49898a131ffa280c1708088803700340294015802228a2007c0a900c60274013806d01a615dc915400b8892002408f8a42801300440fc800d0012273c00589bb028e277c007898b03124c5c4d0400f801a002c4dd814713be0fa400789d50012273c3568273136605b44d0400b801a003c4ea8009139e0cec1f2837d003600544c581a70b9e31743568085005e26cc41088230e4a406c3ea8183023604a445689d913324a0c0a289df014e4e8420180830cda06dc064801d1526002a00dc00d001e2754006815d13be00249e489b318e2145443e804108ce2fe400d400f801a003c32387d51046069c1e680851376051c3e289de801f00344c5815d009a15240068093017a143400489cf009212cc98b80f3134203040438189033202b435c800e801300e40044015801a26ba004c00d13be00cc021804f0012003401a802a801302a40068063013a027c0158405004e0064004808f0eb204fc01d400981524024031809d00aa00240ac8014809f010c013804f01960064028c0d300aa0a62027c02b001a522c4c5404381520314019c00d0056010c99d803306fa26ea019c00d00864cec01990090056013445e89a0806700340158033006b) (ReplayFast.packedGroup 3 0x2544233851502e207246e64017815200340a4807d105a064c2908037011d003e054800d21b2019c07c400b815200340048011001606740cf867100ba03641d8807701de06c40d28a288017002400680a900c2002c003814908be006c00881b1002a024c00980cb025e05741c9869500061d845cb800f00fa04d40c980c1280e15dc1e385c1096200240d880090d9e050494a884b074e0fb48378b5b04ee2aea007c00d093a000c0098061014a41ec08790a70122003c17187c080170034008806f08e6018400580150026032c84a80490eda307c0878091264209440d6804505c5005600481a503620052005c0a90012)) (q (ReplayFast.packedGroup 2 0x4409a882d01aa0c0c25a81c3011e1a5402580048027065c0114005807e00f404781150dce001409a400f801202a40378c1f021e06940d88011002600c404a8069048204d441682b5004628ac0b986cf1b2d001e000800d000e002c008800f002a004c097815d07260e6434a875b002e1b9c11480a5021e) (q (ReplayFast.packedGroup 1 0x307c087800f002600540658003000a08a437380090d2a06143b6821d29de09441718281010d0026065804900320452002c0a9001201bc60f810f0362) (ReplayFast.packedGroup 0 0x1000e0034005801100de)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30911 : (runProg 6 (evenMask 217) (s30911,get4 s30911 0) p30911).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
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
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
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
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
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
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5983 := (m.poolC false [3, 23] [60] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [12] 0 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6403 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6455 := (m.poolC false [23, 33] [60] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6463 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6475 := (m.poolC false [23, 53] [60] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6479 := (m.poolC false [23, 54] [60] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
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
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6613 := (m.poolC false [39, 54] [12] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [53, 57] [12] 0 0 (by decide))
  have Z6679 := (m.poolC false [53, 57] [60] 0 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6697 := (m.poolC false [54, 63] [12] 0 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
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
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h12 h24 h39 h44 h56 h62 h64 h68 h79 h80 h103 h108 h120 h124 h126
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u15 := (R u79 Z724 79)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s30911 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3539,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z959,Z5110,Z959,Z959⟩,⟨(R u93 Z1594 93),Z6128,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2475,Z6987,Z2475,Z2475⟩⟩,⟨⟨Z247,Z3803,Z247,Z247⟩,⟨Z1133,Z5375,Z1133,Z1133⟩,⟨Z1825,(R Z6448 u64 64),Z1825,Z1825⟩,⟨(R u113 Z2617 113),(R Z7398 u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R (R Z400 u68 68) u80 80),(R (R Z4308 u62 62) u126 126),(R (R Z400 u68 68) u80 80),(R (R Z400 u68 68) u80 80)⟩,⟨Z1307,Z5536,Z1307,Z1307⟩,⟨(R u39 Z1998 39),(R Z6725 u68 68),(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R u113 Z2921 113),(R (R Z7488 u64 64) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z692,Z4756,Z692,Z692⟩,⟨Z1424,Z5720,Z1424,Z1424⟩,⟨(R Z2237 u108 108),(R (R Z6821 u24 24) u68 68),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3211,(R Z7656 u24 24),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3614,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z991,Z5139,Z991,Z991⟩,⟨(R Z1655 u80 80),Z6220,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2511 113),(R Z7173 u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z284,Z3855,Z284,Z284⟩,⟨(R Z1171 u24 24),Z5419,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1850,Z6500,Z1850,Z1850⟩,⟨(R u113 Z2713 113),(R (R Z7424 u24 24) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u12 Z471 12),(R (R Z4462 u62 62) u126 126),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1344,Z5576,Z1344,Z1344⟩,⟨(R u56 Z2042 56),(R Z6758 u68 68),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u124 Z2986 124),Z7518,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R (R u79 (R Z774 u77 77) 79) u80 80),(R (R Z4811 u62 62) u126 126),(R (R u79 (R Z774 u77 77) 79) u80 80),(R (R u79 (R Z774 u77 77) 79) u80 80)⟩,⟨(R u29 Z1469 29),Z5769,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2298 45),(R Z6842 u68 68),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u124 Z3309 124),(R Z7696 u64 64),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3671,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1022,(R (R Z5185 u62 62) u126 126),Z1022,Z1022⟩,⟨Z1737,(R Z6312 u80 80),Z1737,Z1737⟩,⟨(R u49 Z2529 49),(R Z7228 u24 24),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z300,Z4016,Z300,Z300⟩,⟨Z1197,Z5449,Z1197,Z1197⟩,⟨Z1924,Z6584,Z1924,Z1924⟩,⟨(R Z2783 u120 120),(R (R Z7443 u64 64) u80 80),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R Z511 u76 76),Z4564,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨Z1369,(R (R Z5615 u62 62) u126 126),Z1369,Z1369⟩,⟨(R u109 Z2116 109),(R (R Z6782 u68 68) u80 80),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 Z3030 124),(R Z7576 u24 24),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4854,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1495 93),(R (R Z5855 u62 62) u126 126),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 (R Z2328 u77 77) 109),(R Z6871 u68 68),(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨Z3384,Z7736,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3758,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u93 Z1077 93),Z5339,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u39 Z1770 39),Z6364,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u49 Z2576 49),(R (R Z7295 u24 24) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z358,(R (R Z4183 u62 62) u126 126),Z358,Z358⟩,⟨(R Z1250 u120 120),(R (R Z5497 u62 62) u126 126),(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨Z1963,(R Z6672 u64 64),Z1963,Z1963⟩,⟨(R (R Z2834 u103 103) u120 120),(R Z7464 u80 80),(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨(R u44 (R u12 Z575 12) 44),Z4656,(R u44 (R u12 Z575 12) 44),(R u44 (R u12 Z575 12) 44)⟩,⟨Z1400,Z5665,Z1400,Z1400⟩,⟨(R Z2184 u108 108),(R Z6801 u68 68),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u124 Z3091 124),Z7623,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨Z924,Z5073,Z924,Z924⟩,⟨(R Z1552 u126 126),(R Z6000 u68 68),(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u45 Z2383 45),(R Z6933 u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3493,(R Z7786 u64 64),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3563,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z968,Z5116,Z968,Z968⟩,⟨(R (R Z1628 u24 24) u64 64),Z6156,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R Z2485 u80 80),Z7022,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z261,Z3829,Z261,Z261⟩,⟨Z1137,Z5383,Z1137,Z1137⟩,⟨(R u44 Z1829 44),(R Z6460 u24 24),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u56 Z2647 56),(R Z7405 u80 80),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨(R u1 Z408 1),Z4348,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1322,Z5544,Z1322,Z1322⟩,⟨(R u39 Z2002 39),(R Z6737 u68 68),(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨(R u113 Z2934 113),Z7495,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z714,Z4763,Z714,Z714⟩,⟨Z1440,(R (R Z5736 u62 62) u126 126),Z1440,Z1440⟩,⟨(R u44 Z2243 44),(R (R Z6826 u24 24) u68 68),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R Z3235 u64 64),(R (R Z7666 u24 24) u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3618,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z998,(R (R Z5146 u62 62) u126 126),Z998,Z998⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6240,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2515 113),(R Z7192 u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z288,Z3868,Z288,Z288⟩,⟨Z1177,(R (R Z5429 u62 62) u126 126),Z1177,Z1177⟩,⟨(R Z1867 u68 68),Z6520,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨Z2731,(R (R Z7429 u24 24) u80 80),Z2731,Z2731⟩⟩,⟨⟨Z491,(R (R Z4506 u62 62) u126 126),Z491,Z491⟩,⟨Z1349,Z5587,Z1349,Z1349⟩,⟨(R u56 Z2050 56),(R (R Z6764 u68 68) u80 80),(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R Z2997 u126 126),Z7526,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R u12 Z790 12),(R (R Z4824 u62 62) u126 126),(R u12 Z790 12),(R u12 Z790 12)⟩,⟨(R u29 Z1475 29),(R (R Z5777 u62 62) u126 126),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2305 45),(R Z6848 u68 68),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3320,Z7706,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3680,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1030,Z5316,Z1030,Z1030⟩,⟨Z1752,(R Z6332 u80 80),Z1752,Z1752⟩,⟨(R u113 Z2549 113),Z7240,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z321 u15 15),(R (R Z4044 u62 62) u126 126),(R Z321 u15 15),(R Z321 u15 15)⟩,⟨Z1228,Z5458,Z1228,Z1228⟩,⟨Z1943,(R Z6599 u64 64),Z1943,Z1943⟩,⟨Z2787,(R Z7448 u80 80),Z2787,Z2787⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4584 u62 62) u126 126),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1382,Z5632,Z1382,Z1382⟩,⟨Z2136,(R (R Z6787 u68 68) u80 80),Z2136,Z2136⟩,⟨(R u124 Z3034 124),Z7582,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z883,(R (R Z4866 u62 62) u126 126),Z883,Z883⟩,⟨(R u29 Z1501 29),(R Z5956 u68 68),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2333 45),(R Z6876 u68 68),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3397,(R Z7740 u64 64),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3763,(R u12 Z158 12),(R u12 Z158 12)⟩,⟨Z1091,Z5345,Z1091,Z1091⟩,⟨Z1801,Z6396,Z1801,Z1801⟩,⟨(R u49 Z2589 49),(R Z7305 u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z366,Z4262,Z366,Z366⟩,⟨Z1254,(R (R Z5508 u62 62) u126 126),Z1254,Z1254⟩,⟨Z1968,Z6680,Z1968,Z1968⟩,⟨(R (R Z2838 u103 103) u120 120),(R Z7474 u80 80),(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨(R u12 Z579 12),(R (R Z4686 u62 62) u126 126),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨Z1407,(R (R Z5678 u62 62) u126 126),Z1407,Z1407⟩,⟨(R Z2188 u108 108),(R (R Z6806 u24 24) u68 68),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u124 Z3100 124),(R Z7635 u24 24),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨Z930,Z5079,Z930,Z930⟩,⟨(R u29 Z1557 29),(R Z6020 u68 68),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2394 45),(R Z6938 u80 80),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3500,(R Z7793 u64 64),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3574,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z979,Z5122,Z979,Z979⟩,⟨(R (R Z1632 u24 24) u64 64),(R Z6185 u24 24),(R (R Z1632 u24 24) u64 64),(R (R Z1632 u24 24) u64 64)⟩,⟨(R u49 Z2496 49),(R Z7071 u80 80),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z267,Z3842,Z267,Z267⟩,⟨Z1144,Z5398,Z1144,Z1144⟩,⟨(R u44 Z1833 44),(R Z6475 u24 24),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u124 Z2668 124),(R (R Z7411 u24 24) u80 80),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R u65 Z440 65),Z4366,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1328,Z5554,Z1328,Z1328⟩,⟨(R u39 Z2032 39),(R (R Z6749 u68 68) u80 80),(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨Z2956,(R Z7501 u24 24),Z2956,Z2956⟩⟩,⟨⟨(R (R Z720 u77 77) u80 80),Z4787,(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,⟨(R u124 Z1446 124),Z5742,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u44 (R u12 Z2249 12) 44),(R Z6831 u68 68),(R u44 (R u12 Z2249 12) 44),(R u44 (R u12 Z2249 12) 44)⟩,⟨Z3258,(R Z7678 u24 24),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3633,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1005,Z5156,Z1005,Z1005⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6296 u80 80),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2521 113),(R Z7198 u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z292,Z3882,Z292,Z292⟩,⟨Z1181,Z5436,Z1181,Z1181⟩,⟨Z1871,Z6540,Z1871,Z1871⟩,⟨(R u56 Z2746 56),(R (R (R Z7433 u24 24) u64 64) u80 80),(R u56 Z2746 56),(R u56 Z2746 56)⟩⟩,⟨⟨Z503,Z4536,Z503,Z503⟩,⟨Z1355,Z5593,Z1355,Z1355⟩,⟨Z2074,(R Z6770 u68 68),Z2074,Z2074⟩,⟨Z3019,(R Z7556 u64 64),Z3019,Z3019⟩⟩,⟨⟨(R u12 Z794 12),Z4833,(R u12 Z794 12),(R u12 Z794 12)⟩,⟨(R u93 Z1484 93),(R (R Z5800 u62 62) u126 126),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2315 109),(R Z6853 u68 68),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3335,(R Z7711 u64 64),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3688,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1039 u68 68),Z5322,(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨Z1756,(R Z6343 u80 80),Z1756,Z1756⟩,⟨(R u113 Z2553 113),Z7249,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z332,Z4138,Z332,Z332⟩,⟨Z1233,Z5472,Z1233,Z1233⟩,⟨Z1948,Z6613,Z1948,Z1948⟩,⟨(R u56 Z2796 56),(R (R Z7452 u64 64) u80 80),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R Z562 u76 76),Z4599,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1386,(R (R Z5641 u62 62) u126 126),Z1386,Z1386⟩,⟨Z2156,(R (R Z6791 u68 68) u80 80),Z2156,Z2156⟩,⟨Z3051,(R Z7587 u64 64),Z3051,Z3051⟩⟩,⟨⟨Z905,Z4875,Z905,Z905⟩,⟨(R u29 Z1506 29),(R (R Z5972 u68 68) u80 80),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2356 109),(R (R Z6882 u64 64) u68 68),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3434,(R Z7758 u64 64),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z164,Z3771,Z164,Z164⟩,⟨Z1114,Z5352,Z1114,Z1114⟩,⟨Z1815,Z6408,Z1815,Z1815⟩,⟨(R u113 Z2603 113),Z7345,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z376 u24 24),Z4275,(R Z376 u24 24),(R Z376 u24 24)⟩,⟨(R u29 Z1267 29),(R (R Z5519 u62 62) u126 126),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z1973,(R Z6700 u64 64),Z1973,Z1973⟩,⟨(R u56 Z2846 56),(R Z7479 u80 80),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R u44 (R u12 Z583 12) 44),(R (R Z4701 u62 62) u126 126),(R u44 (R u12 Z583 12) 44),(R u44 (R u12 Z583 12) 44)⟩,⟨Z1411,(R (R Z5700 u62 62) u126 126),Z1411,Z1411⟩,⟨(R u44 Z2199 44),(R Z6812 u68 68),(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R u124 (R Z3104 u108 108) 124),(R (R Z7642 u24 24) u64 64),(R u124 (R Z3104 u108 108) 124),(R u124 (R Z3104 u108 108) 124)⟩⟩,⟨⟨Z934,Z5089,Z934,Z934⟩,⟨(R u93 Z1580 93),(R Z6056 u24 24),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 (R u79 Z2412 79) 109),(R (R Z6945 u64 64) u80 80),(R u109 (R u79 Z2412 79) 109),(R u109 (R u79 Z2412 79) 109)⟩,⟨Z3512,(R Z7814 u64 64),Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3591,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z985,Z5132,Z985,Z985⟩,⟨Z1647,Z6200,Z1647,Z1647⟩,⟨(R u113 Z2507 113),(R (R Z7081 u64 64) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z277,Z3848,Z277,Z277⟩,⟨Z1148,(R (R Z5406 u62 62) u126 126),Z1148,Z1148⟩,⟨Z1837,(R Z6484 u24 24),Z1837,Z1837⟩,⟨Z2681,(R Z7419 u80 80),Z2681,Z2681⟩⟩,⟨⟨(R Z455 u77 77),(R (R Z4415 u62 62) u126 126),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1336,Z5567,Z1336,Z1336⟩,⟨(R u39 Z2037 39),(R Z6753 u68 68),(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨(R Z2970 u60 60),(R (R Z7511 u24 24) u64 64),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u79 Z768 79),(R (R Z4797 u62 62) u126 126),(R u79 Z768 79),(R u79 Z768 79)⟩,⟨(R u124 Z1454 124),Z5754,(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R u44 (R u12 Z2257 12) 44),(R Z6836 u68 68),(R u44 (R u12 Z2257 12) 44),(R u44 (R u12 Z2257 12) 44)⟩,⟨Z3263,Z7688,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3642,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1016,(R (R Z5176 u62 62) u126 126),Z1016,Z1016⟩,⟨Z1712,(R (R Z6304 u24 24) u80 80),Z1712,Z1712⟩,⟨(R u49 Z2525 49),(R Z7203 u24 24),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z296,Z3886,Z296,Z296⟩,⟨Z1190,Z5442,Z1190,Z1190⟩,⟨(R u109 Z1905 109),Z6564,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2770,(R Z7439 u80 80),Z2770,Z2770⟩⟩,⟨⟨(R Z507 u76 76),Z4550,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1359,Z5603,Z1359,Z1359⟩,⟨(R (R Z2081 u103 103) u120 120),(R (R Z6778 u64 64) u68 68),(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨(R Z3024 u60 60),(R Z7567 u24 24),(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4844,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1489 93),(R (R Z5816 u62 62) u126 126),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2320 109),(R Z6859 u68 68),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3352,(R Z7729 u64 64),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3738,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u29 Z1044 29),Z5329,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1761,(R (R Z6348 u64 64) u80 80),Z1761,Z1761⟩,⟨(R u113 Z2557 113),Z7278,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z349 u103 103),Z4164,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1241,Z5489,Z1241,Z1241⟩,⟨Z1957,Z6656,Z1957,Z1957⟩,⟨Z2805,(R Z7459 u80 80),Z2805,Z2805⟩⟩,⟨⟨(R u12 Z571 12),Z4619,(R u12 Z571 12),(R u12 Z571 12)⟩,⟨Z1391,(R (R Z5652 u62 62) u126 126),Z1391,Z1391⟩,⟨Z2180,(R Z6795 u68 68),Z2180,Z2180⟩,⟨(R u124 Z3083 124),Z7606,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z920,(R (R Z4892 u62 62) u126 126),Z920,Z920⟩,⟨(R u93 Z1529 93),(R (R Z5984 u24 24) u68 68),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2362 109),Z6906,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3455,Z7771,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3794,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1122,Z5368,Z1122,Z1122⟩,⟨(R u44 Z1820 44),Z6428,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u113 Z2613 113),Z7365,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z382,Z4288,Z382,Z382⟩,⟨(R u93 Z1287 93),Z5527,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u39 Z1983 39),(R Z6714 u68 68),(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R (R u56 (R Z2865 u24 24) 56) u64 64),(R Z7484 u80 80),(R (R u56 (R Z2865 u24 24) 56) u64 64),(R (R u56 (R Z2865 u24 24) 56) u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4730 u62 62) u126 126),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u12 Z1416 12),Z5712,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨Z2232,(R (R Z6817 u64 64) u68 68),Z2232,Z2232⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z7648 u24 24),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨Z953,Z5103,Z953,Z953⟩,⟨(R u93 Z1590 93),Z6080,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2435,(R Z6974 u24 24),Z2435,Z2435⟩,⟨Z3533,(R Z7836 u64 64),Z3533,Z3533⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3540,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z960,(R (R Z5113 u62 62) u126 126),Z960,Z960⟩,⟨(R u93 (R u79 Z1595 79) 93),Z6132,(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,⟨(R Z2482 u108 108),Z6988,(R Z2482 u108 108),(R Z2482 u108 108)⟩⟩,⟨⟨Z249,Z3813,Z249,Z249⟩,⟨Z1134,Z5376,Z1134,Z1134⟩,⟨(R u44 Z1826 44),(R Z6452 u24 24),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2626,(R (R Z7399 u24 24) u80 80),Z2626,Z2626⟩⟩,⟨⟨(R (R Z401 u68 68) u80 80),Z4310,(R (R Z401 u68 68) u80 80),(R (R Z401 u68 68) u80 80)⟩,⟨Z1315,Z5537,Z1315,Z1315⟩,⟨(R u39 Z1999 39),(R Z6726 u68 68),(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨(R u113 Z2927 113),(R Z7489 u24 24),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z694,Z4757,Z694,Z694⟩,⟨(R u12 Z1425 12),(R (R Z5723 u62 62) u126 126),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R Z2238 u108 108),(R (R Z6823 u24 24) u68 68),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R Z3232 u64 64),(R (R Z7659 u24 24) u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3615,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z992,Z5141,Z992,Z992⟩,⟨(R Z1656 u80 80),Z6224,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u113 Z2512 113),(R Z7189 u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z285,Z3857,Z285,Z285⟩,⟨(R Z1172 u24 24),Z5424,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1856,Z6504,Z1856,Z1856⟩,⟨(R u113 Z2714 113),(R (R Z7425 u24 24) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u12 Z472 12),Z4470,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1345,(R (R Z5579 u62 62) u126 126),Z1345,Z1345⟩,⟨(R u56 Z2044 56),(R Z6759 u68 68),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u124 Z2987 124),Z7519,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u79 (R Z776 u77 77) 79),Z4812,(R u79 (R Z776 u77 77) 79),(R u79 (R Z776 u77 77) 79)⟩,⟨(R u29 Z1470 29),(R (R Z5772 u62 62) u126 126),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2299 45),(R Z6843 u68 68),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R (R Z3314 u120 120) u126 126),Z7699,(R (R Z3314 u120 120) u126 126),(R (R Z3314 u120 120) u126 126)⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3672,(R Z87 u68 68),(R Z87 u68 68)⟩,⟨Z1024,(R (R Z5192 u62 62) u126 126),Z1024,Z1024⟩,⟨Z1749,(R Z6316 u80 80),Z1749,Z1749⟩,⟨(R u49 Z2530 49),(R Z7232 u24 24),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u39 Z310 39),Z4032,(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1198,(R (R Z5452 u62 62) u126 126),Z1198,Z1198⟩,⟨Z1936,Z6588,Z1936,Z1936⟩,⟨(R (R Z2784 u120 120) u126 126),(R Z7444 u80 80),(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨Z512,Z4568,Z512,Z512⟩,⟨Z1375,Z5616,Z1375,Z1375⟩,⟨(R u109 Z2121 109),(R (R Z6783 u68 68) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 Z3031 124),(R (R Z7577 u24 24) u64 64),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4857 u62 62) u126 126),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1497 93),(R (R Z5862 u62 62) u126 126),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2329,(R (R Z6873 u64 64) u68 68),Z2329,Z2329⟩,⟨Z3392,Z7737,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3759,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1082 93),Z5340,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1789,Z6368,Z1789,Z1789⟩,⟨(R u49 Z2577 49),(R Z7296 u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z360,(R (R Z4184 u62 62) u126 126),Z360,Z360⟩,⟨(R Z1251 u120 120),Z5498,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨Z1964,Z6676,Z1964,Z1964⟩,⟨(R Z2835 u120 120),(R Z7465 u80 80),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R u12 Z576 12),(R (R Z4666 u62 62) u126 126),(R u12 Z576 12),(R u12 Z576 12)⟩,⟨Z1402,Z5666,Z1402,Z1402⟩,⟨(R Z2185 u108 108),(R Z6802 u68 68),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u124 Z3093 124),(R Z7626 u64 64),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z925,Z5075,Z925,Z925⟩,⟨Z1553,(R Z6008 u68 68),Z1553,Z1553⟩,⟨(R u45 (R u39 Z2384 39) 45),(R (R Z6934 u24 24) u80 80),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨Z3495,Z7787,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3564,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z969,Z5117,Z969,Z969⟩,⟨(R Z1629 u64 64),(R Z6168 u64 64),(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R (R Z2486 u80 80) u108 108),Z7027,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩⟩,⟨⟨Z262,Z3830,Z262,Z262⟩,⟨Z1140,Z5385,Z1140,Z1140⟩,⟨Z1830,(R Z6463 u24 24),Z1830,Z1830⟩,⟨(R Z2652 u60 60),(R Z7407 u80 80),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4362 u62 62) u126 126),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1323,Z5545,Z1323,Z1323⟩,⟨(R u39 Z2003 39),(R Z6743 u68 68),(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨(R u113 Z2939 113),Z7496,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z716,(R (R Z4766 u62 62) u126 126),Z716,Z716⟩,⟨Z1441,Z5737,Z1441,Z1441⟩,⟨(R u44 Z2244 44),(R (R (R Z6828 u24 24) u64 64) u68 68),(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z3237,(R Z7673 u24 24),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3619,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z999,Z5147,Z999,Z999⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6252,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2516 113),(R Z7194 u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z289,Z3875,Z289,Z289⟩,⟨Z1178,Z5430,Z1178,Z1178⟩,⟨(R (R Z1868 u68 68) u108 108),Z6524,(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,⟨Z2734,(R (R Z7430 u24 24) u80 80),Z2734,Z2734⟩⟩,⟨⟨Z492,(R (R Z4507 u62 62) u126 126),Z492,Z492⟩,⟨Z1350,Z5588,Z1350,Z1350⟩,⟨Z2067,(R Z6766 u68 68),Z2067,Z2067⟩,⟨Z2999,(R Z7530 u64 64),Z2999,Z2999⟩⟩,⟨⟨Z791,Z4825,Z791,Z791⟩,⟨(R u29 Z1476 29),Z5778,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2312 45),(R Z6850 u68 68),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3325,Z7707,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3682,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1033,Z5317,Z1033,Z1033⟩,⟨Z1753,(R Z6336 u80 80),Z1753,Z1753⟩,⟨(R u113 Z2550 113),Z7243,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u79 Z328 79),Z4047,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1229,(R (R Z5462 u62 62) u126 126),Z1229,Z1229⟩,⟨Z1945,(R Z6600 u64 64),Z1945,Z1945⟩,⟨(R u56 Z2789 56),(R Z7449 u80 80),(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨(R u79 Z555 79),Z4588,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1383,Z5633,Z1383,Z1383⟩,⟨(R u44 Z2150 44),(R (R Z6788 u68 68) u80 80),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u124 Z3035 124),Z7583,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z894,Z4869,Z894,Z894⟩,⟨(R u29 Z1502 29),(R Z5960 u68 68),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2334 45),(R (R Z6877 u64 64) u68 68),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3399,Z7742,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3764,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z1095,Z5346,Z1095,Z1095⟩,⟨(R Z1812 u103 103),(R Z6400 u64 64),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2590 49),(R (R Z7306 u64 64) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z368,Z4266,Z368,Z368⟩,⟨(R u29 Z1255 29),Z5509,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1969,Z6692,Z1969,Z1969⟩,⟨(R Z2839 u103 103),(R Z7475 u80 80),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u44 (R u12 Z580 12) 44),(R (R Z4687 u62 62) u126 126),(R u44 (R u12 Z580 12) 44),(R u44 (R u12 Z580 12) 44)⟩,⟨Z1408,Z5679,Z1408,Z1408⟩,⟨Z2189,(R Z6807 u68 68),Z2189,Z2189⟩,⟨(R u124 (R Z3101 u108 108) 124),(R Z7637 u24 24),(R u124 (R Z3101 u108 108) 124),(R u124 (R Z3101 u108 108) 124)⟩⟩,⟨⟨Z931,Z5081,Z931,Z931⟩,⟨(R u29 Z1564 29),(R Z6024 u68 68),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 (R u39 Z2396 39) 45),(R Z6941 u80 80),(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨Z3503,Z7803,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3575,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z980,(R (R Z5125 u62 62) u126 126),Z980,Z980⟩,⟨Z1641,(R Z6187 u24 24),Z1641,Z1641⟩,⟨(R u49 Z2499 49),(R Z7074 u80 80),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z270,Z3843,Z270,Z270⟩,⟨Z1145,(R (R Z5401 u62 62) u126 126),Z1145,Z1145⟩,⟨Z1834,(R Z6476 u24 24),Z1834,Z1834⟩,⟨(R u124 Z2669 124),(R Z7412 u80 80),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨(R u65 Z441 65),Z4378,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1329,(R (R Z5557 u62 62) u126 126),Z1329,Z1329⟩,⟨(R u56 (R u39 Z2033 39) 56),(R Z6750 u68 68),(R u56 (R u39 Z2033 39) 56),(R u56 (R u39 Z2033 39) 56)⟩,⟨(R (R Z2967 u60 60) u62 62),(R Z7506 u24 24),(R (R Z2967 u60 60) u62 62),(R (R Z2967 u60 60) u62 62)⟩⟩,⟨⟨(R (R Z721 u77 77) u80 80),Z4789,(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,⟨(R u124 Z1448 124),(R (R Z5745 u62 62) u126 126),(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u44 (R u12 Z2251 12) 44),(R Z6833 u68 68),(R u44 (R u12 Z2251 12) 44),(R u44 (R u12 Z2251 12) 44)⟩,⟨Z3259,(R (R Z7681 u24 24) u64 64),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3635,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1009,Z5158,Z1009,Z1009⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6300 u80 80),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2522,(R Z7199 u80 80),Z2522,Z2522⟩⟩,⟨⟨Z293,Z3883,Z293,Z293⟩,⟨Z1183,Z5437,Z1183,Z1183⟩,⟨(R u45 (R u39 Z1873 39) 45),Z6548,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u56 Z2747 56),(R Z7435 u80 80),(R u56 Z2747 56),(R u56 Z2747 56)⟩⟩,⟨⟨Z504,(R (R Z4546 u62 62) u126 126),Z504,Z504⟩,⟨Z1356,(R (R Z5596 u62 62) u126 126),Z1356,Z1356⟩,⟨(R (R Z2077 u103 103) u120 120),(R Z6771 u68 68),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R Z3020 u60 60),(R Z7560 u64 64),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R u12 Z795 12),(R (R Z4836 u62 62) u126 126),(R u12 Z795 12),(R u12 Z795 12)⟩,⟨(R u93 Z1485 93),Z5802,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2316 109),(R (R Z6855 u64 64) u68 68),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3337,Z7718,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3726,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1040 u68 68),(R (R Z5325 u62 62) u126 126),(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨Z1757,(R Z6344 u80 80),Z1757,Z1757⟩,⟨(R u113 Z2554 113),Z7257,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u79 Z334 79),Z4146,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1235,Z5474,Z1235,Z1235⟩,⟨Z1950,Z6616,Z1950,Z1950⟩,⟨(R u56 (R u39 Z2797 39) 56),(R Z7453 u80 80),(R u56 (R u39 Z2797 39) 56),(R u56 (R u39 Z2797 39) 56)⟩⟩,⟨⟨(R u12 Z567 12),(R (R Z4614 u62 62) u126 126),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨Z1388,Z5642,Z1388,Z1388⟩,⟨Z2170,(R (R (R Z6792 u64 64) u68 68) u80 80),Z2170,Z2170⟩,⟨(R u124 Z3079 124),Z7588,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z906,Z4884,Z906,Z906⟩,⟨(R u29 Z1508 29),(R Z5976 u68 68),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2357 109),Z6896,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3451,Z7760,Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z194,Z3773,Z194,Z194⟩,⟨(R Z1116 u24 24),Z5353,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R Z1817 u103 103),Z6412,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2604 113),Z7349,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z377 u24 24),Z4278,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1278,Z5523,Z1278,Z1278⟩,⟨Z1974,Z6704,Z1974,Z1974⟩,⟨(R u56 Z2852 56),(R Z7481 u80 80),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R u44 (R u12 Z584 12) 44),(R (R Z4702 u62 62) u126 126),(R u44 (R u12 Z584 12) 44),(R u44 (R u12 Z584 12) 44)⟩,⟨Z1412,Z5701,Z1412,Z1412⟩,⟨Z2203,(R Z6813 u68 68),Z2203,Z2203⟩,⟨Z3105,(R Z7643 u24 24),Z3105,Z3105⟩⟩,⟨⟨Z936,Z5090,Z936,Z936⟩,⟨(R u93 Z1581 93),Z6060,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2420 109),Z6960,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3527,(R Z7816 u64 64),Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3595,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z986,Z5133,Z986,Z986⟩,⟨Z1650,Z6204,Z1650,Z1650⟩,⟨(R u113 Z2508 113),(R Z7107 u24 24),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z281,Z3850,Z281,Z281⟩,⟨Z1167,(R (R Z5410 u62 62) u126 126),Z1167,Z1167⟩,⟨(R u44 Z1838 44),(R Z6488 u24 24),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u49 Z2682 49),(R Z7421 u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z459,(R (R Z4416 u62 62) u126 126),Z459,Z459⟩,⟨Z1337,(R (R Z5570 u62 62) u126 126),Z1337,Z1337⟩,⟨(R u56 (R u39 Z2038 39) 56),(R Z6754 u68 68),(R u56 (R u39 Z2038 39) 56),(R u56 (R u39 Z2038 39) 56)⟩,⟨(R (R Z2972 u60 60) u62 62),Z7512,(R (R Z2972 u60 60) u62 62),(R (R Z2972 u60 60) u62 62)⟩⟩,⟨⟨(R (R u79 (R Z771 u77 77) 79) u80 80),Z4798,(R (R u79 (R Z771 u77 77) 79) u80 80),(R (R u79 (R Z771 u77 77) 79) u80 80)⟩,⟨(R u124 Z1457 124),(R (R Z5759 u62 62) u126 126),(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u44 (R u12 Z2260 12) 44),(R (R Z6838 u64 64) u68 68),(R u44 (R u12 Z2260 12) 44),(R u44 (R u12 Z2260 12) 44)⟩,⟨(R u124 Z3296 124),Z7689,(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3644,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1017,Z5177,Z1017,Z1017⟩,⟨Z1723,(R Z6305 u80 80),Z1723,Z1723⟩,⟨(R u49 Z2526 49),(R Z7215 u24 24),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z297,Z4006,Z297,Z297⟩,⟨Z1193,Z5443,Z1193,Z1193⟩,⟨(R u109 Z1906 109),(R Z6568 u64 64),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2779,(R Z7440 u80 80),Z2779,Z2779⟩⟩,⟨⟨(R Z508 u76 76),Z4551,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨Z1360,(R (R Z5606 u62 62) u126 126),Z1360,Z1360⟩,⟨(R u45 Z2084 45),(R (R Z6779 u68 68) u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u124 Z3026 124),(R Z7572 u24 24),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4847 u62 62) u126 126),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1490 93),(R (R Z5841 u62 62) u126 126),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2322 109),(R (R Z6862 u64 64) u68 68),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3357,(R Z7731 u64 64),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3739,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u29 Z1057 29),Z5330,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1762,Z6352,Z1762,Z1762⟩,⟨(R u113 Z2558 113),Z7279,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z353,Z4170,Z353,Z353⟩,⟨Z1244,(R (R Z5492 u62 62) u126 126),Z1244,Z1244⟩,⟨Z1960,Z6660,Z1960,Z1960⟩,⟨(R u39 Z2807 39),(R (R Z7460 u64 64) u80 80),(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R u44 (R u12 Z572 12) 44),Z4620,(R u44 (R u12 Z572 12) 44),(R u44 (R u12 Z572 12) 44)⟩,⟨Z1393,Z5654,Z1393,Z1393⟩,⟨Z2181,(R Z6796 u68 68),Z2181,Z2181⟩,⟨(R u124 Z3085 124),(R Z7611 u64 64),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z921,(R (R Z4896 u62 62) u126 126),Z921,Z921⟩,⟨(R u93 Z1531 93),(R Z5988 u68 68),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2364 109),Z6911,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3456,(R Z7775 u64 64),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3797,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1124,(R (R Z5371 u62 62) u126 126),Z1124,Z1124⟩,⟨Z1821,Z6432,Z1821,Z1821⟩,⟨(R u113 Z2614 113),Z7373,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z383,Z4290,Z383,Z383⟩,⟨(R u93 Z1292 93),(R (R Z5530 u62 62) u126 126),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u39 Z1984 39),(R (R Z6716 u68 68) u80 80),(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u49 Z2895 49),(R (R Z7485 u64 64) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z4731 u62 62) u126 126),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1418,(R (R Z5715 u62 62) u126 126),Z1418,Z1418⟩,⟨Z2233,(R (R Z6818 u24 24) u68 68),Z2233,Z2233⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7652 u24 24),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z954,Z5106,Z954,Z954⟩,⟨(R u93 (R u79 Z1591 79) 93),Z6084,(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R u44 Z2446 44),(R (R Z6981 u24 24) u64 64),(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3534,(R Z7850 u64 64),Z3534,Z3534⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3543,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z962,Z5114,Z962,Z962⟩,⟨Z1606,Z6136,Z1606,Z1606⟩,⟨(R (R Z2483 u80 80) u108 108),(R Z6991 u64 64),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩⟩,⟨⟨Z256,Z3823,Z256,Z256⟩,⟨Z1135,(R (R Z5380 u62 62) u126 126),Z1135,Z1135⟩,⟨(R u44 Z1827 44),(R Z6455 u24 24),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2628,(R Z7400 u80 80),Z2628,Z2628⟩⟩,⟨⟨(R (R Z404 u68 68) u80 80),Z4314,(R (R Z404 u68 68) u80 80),(R (R Z404 u68 68) u80 80)⟩,⟨Z1316,(R (R Z5540 u62 62) u126 126),Z1316,Z1316⟩,⟨(R u39 Z2000 39),(R Z6727 u68 68),(R u39 Z2000 39),(R u39 Z2000 39)⟩,⟨(R u113 Z2928 113),Z7490,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z695,Z4759,Z695,Z695⟩,⟨(R u12 Z1427 12),Z5732,(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R Z2239 u108 108),(R (R Z6824 u24 24) u68 68),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R Z3233 u64 64),(R Z7662 u24 24),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨Z35,Z3616,Z35,Z35⟩,⟨Z993,Z5142,Z993,Z993⟩,⟨(R Z1657 u80 80),Z6228,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u113 Z2513 113),(R (R Z7190 u24 24) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z286,Z3861,Z286,Z286⟩,⟨(R Z1173 u24 24),Z5425,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R Z1865 u108 108),Z6512,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u113 Z2719 113),(R (R Z7426 u24 24) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u12 Z475 12),Z4471,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1347,Z5580,Z1347,Z1347⟩,⟨(R u56 Z2046 56),(R Z6760 u68 68),(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R u124 Z2988 124),(R Z7521 u64 64),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u12 Z788 12),Z4817,(R u12 Z788 12),(R u12 Z788 12)⟩,⟨(R u29 Z1473 29),Z5773,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2301 45),(R Z6844 u68 68),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3318,Z7700,Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z88,Z3675,Z88,Z88⟩,⟨Z1026,Z5313,Z1026,Z1026⟩,⟨Z1750,(R Z6320 u80 80),Z1750,Z1750⟩,⟨(R u49 Z2531 49),(R Z7233 u24 24),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u39 Z316 39),(R (R Z4042 u62 62) u126 126),(R u39 Z316 39),(R u39 Z316 39)⟩,⟨Z1199,Z5453,Z1199,Z1199⟩,⟨Z1937,Z6592,Z1937,Z1937⟩,⟨(R Z2785 u126 126),(R Z7445 u80 80),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u12 Z522 12),(R (R Z4582 u62 62) u126 126),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨Z1380,Z5620,Z1380,Z1380⟩,⟨(R u109 Z2122 109),(R (R Z6784 u68 68) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 Z3032 124),Z7578,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4858,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 (R Z1499 u77 77) 93),(R (R Z5868 u62 62) u126 126),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u45 Z2330 45),(R Z6874 u68 68),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3393,Z7738,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3761,(R u12 Z146 12),(R u12 Z146 12)⟩,⟨(R u93 Z1083 93),Z5341,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1799,Z6388,Z1799,Z1799⟩,⟨(R u49 Z2578 49),(R Z7298 u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z362,Z4254,Z362,Z362⟩,⟨(R Z1252 u120 120),(R (R Z5501 u62 62) u126 126),(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨Z1966,Z6677,Z1966,Z1966⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z7466 u80 80),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R u12 Z577 12),(R (R Z4667 u62 62) u126 126),(R u12 Z577 12),(R u12 Z577 12)⟩,⟨Z1403,(R (R Z5670 u62 62) u126 126),Z1403,Z1403⟩,⟨(R Z2186 u108 108),(R Z6803 u68 68),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u124 Z3096 124),(R Z7629 u64 64),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨Z926,Z5077,Z926,Z926⟩,⟨(R u29 Z1554 29),(R Z6012 u68 68),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2385 45),(R Z6935 u80 80),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3496,Z7788,Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3566,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z970,Z5120,Z970,Z970⟩,⟨(R (R Z1630 u24 24) u64 64),(R Z6176 u80 80),(R (R Z1630 u24 24) u64 64),(R (R Z1630 u24 24) u64 64)⟩,⟨(R (R Z2487 u80 80) u108 108),(R Z7068 u80 80),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩⟩,⟨⟨Z263,Z3831,Z263,Z263⟩,⟨Z1142,(R (R Z5388 u62 62) u126 126),Z1142,Z1142⟩,⟨Z1831,(R Z6464 u24 24),Z1831,Z1831⟩,⟨(R u124 Z2662 124),(R Z7409 u80 80),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z429,(R (R Z4363 u62 62) u126 126),Z429,Z429⟩,⟨Z1325,(R (R Z5549 u62 62) u126 126),Z1325,Z1325⟩,⟨Z2030,(R (R Z6747 u64 64) u68 68),Z2030,Z2030⟩,⟨Z2942,Z7498,Z2942,Z2942⟩⟩,⟨⟨(R (R Z718 u77 77) u80 80),Z4785,(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,⟨(R u124 Z1443 124),Z5738,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u44 (R u12 Z2246 12) 44),(R Z6829 u68 68),(R u44 (R u12 Z2246 12) 44),(R u44 (R u12 Z2246 12) 44)⟩,⟨Z3242,(R Z7674 u24 24),Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3620,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1003,Z5150,Z1003,Z1003⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6272,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2517 113),(R Z7196 u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z290,Z3880,Z290,Z290⟩,⟨Z1179,Z5431,Z1179,Z1179⟩,⟨(R (R Z1869 u68 68) u108 108),Z6528,(R (R Z1869 u68 68) u108 108),(R (R Z1869 u68 68) u108 108)⟩,⟨(R u56 Z2737 56),(R (R Z7431 u24 24) u80 80),(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩,⟨⟨Z495,Z4534,Z495,Z495⟩,⟨Z1353,Z5589,Z1353,Z1353⟩,⟨Z2069,(R (R Z6767 u24 24) u68 68),Z2069,Z2069⟩,⟨Z3015,Z7534,Z3015,Z3015⟩⟩,⟨⟨Z792,Z4827,Z792,Z792⟩,⟨(R u29 Z1477 29),(R (R Z5781 u62 62) u126 126),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2313 109),(R Z6851 u68 68),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3326,Z7708,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3684,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1036 u68 68),Z5318,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨Z1754,(R Z6340 u80 80),Z1754,Z1754⟩,⟨(R u113 Z2551 113),Z7244,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z329,Z4126,Z329,Z329⟩,⟨Z1230,Z5464,Z1230,Z1230⟩,⟨Z1946,Z6608,Z1946,Z1946⟩,⟨(R u56 Z2791 56),(R Z7450 u80 80),(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩,⟨⟨(R u79 Z556 79),Z4595,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1384,(R (R Z5636 u62 62) u126 126),Z1384,Z1384⟩,⟨(R u44 Z2151 44),(R (R Z6789 u68 68) u80 80),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3038,Z7584,Z3038,Z3038⟩⟩,⟨⟨Z895,Z4871,Z895,Z895⟩,⟨(R u29 Z1503 29),(R Z5964 u68 68),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2336 45),(R Z6879 u68 68),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3408,Z7743,Z3408,Z3408⟩⟩⟩,⟨⟨⟨Z160,Z3765,Z160,Z160⟩,⟨Z1101,Z5347,Z1101,Z1101⟩,⟨(R Z1813 u103 103),(R Z6403 u24 24),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2591 49),(R Z7332 u24 24),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z371,Z4270,Z371,Z371⟩,⟨(R u29 Z1260 29),Z5515,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z1971,Z6696,Z1971,Z1971⟩,⟨(R u56 Z2841 56),(R Z7477 u80 80),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u44 (R u12 Z581 12) 44),(R (R Z4688 u62 62) u126 126),(R u44 (R u12 Z581 12) 44),(R u44 (R u12 Z581 12) 44)⟩,⟨Z1409,Z5692,Z1409,Z1409⟩,⟨(R u44 Z2197 44),(R Z6808 u68 68),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u124 (R Z3102 u108 108) 124),(R Z7638 u24 24),(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩,⟨⟨Z932,Z5083,Z932,Z932⟩,⟨(R u29 Z1566 29),(R (R Z6028 u64 64) u68 68),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2409 109),(R Z6942 u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3505,Z7808,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3577,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z983,Z5126,Z983,Z983⟩,⟨Z1643,(R Z6188 u24 24),Z1643,Z1643⟩,⟨(R u49 Z2505 49),(R Z7077 u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z275,Z3845,Z275,Z275⟩,⟨Z1146,Z5402,Z1146,Z1146⟩,⟨(R u44 Z1835 44),(R Z6479 u24 24),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u124 Z2674 124),(R Z7415 u80 80),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4413 u62 62) u126 126),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1330,Z5558,Z1330,Z1330⟩,⟨(R u39 Z2034 39),(R Z6751 u68 68),(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨(R (R Z2968 u60 60) u62 62),(R Z7507 u24 24),(R (R Z2968 u60 60) u62 62),(R (R Z2968 u60 60) u62 62)⟩⟩,⟨⟨(R Z722 u77 77),Z4790,(R Z722 u77 77),(R Z722 u77 77)⟩,⟨Z1450,Z5746,Z1450,Z1450⟩,⟨(R u44 Z2253 44),(R Z6834 u68 68),(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3260,(R (R Z7684 u24 24) u64 64),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3637,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1010 u24 24),(R (R Z5163 u62 62) u126 126),(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6301 u24 24) u80 80),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2523 49),(R Z7200 u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z294,Z3884,Z294,Z294⟩,⟨Z1184,Z5438,Z1184,Z1184⟩,⟨(R u45 Z1879 45),Z6552,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u56 Z2750 56),(R Z7436 u80 80),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z505,(R (R Z4547 u62 62) u126 126),Z505,Z505⟩,⟨Z1357,Z5601,Z1357,Z1357⟩,⟨(R (R Z2079 u103 103) u120 120),(R Z6774 u68 68),(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨(R Z3022 u60 60),(R Z7563 u64 64),(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨(R u12 Z796 12),Z4838,(R u12 Z796 12),(R u12 Z796 12)⟩,⟨(R u93 Z1486 93),(R (R Z5805 u62 62) u126 126),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2318 109),(R Z6857 u68 68),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3339,(R Z7726 u64 64),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3735,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1041 u68 68),Z5326,(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨Z1759,(R (R Z6345 u64 64) u80 80),Z1759,Z1759⟩,⟨(R u113 Z2555 113),Z7260,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u79 Z340 79),Z4148,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1238,Z5476,Z1238,Z1238⟩,⟨Z1951,Z6620,Z1951,Z1951⟩,⟨Z2802,(R Z7455 u80 80),Z2802,Z2802⟩⟩,⟨⟨(R u44 (R u12 Z569 12) 44),(R (R Z4615 u62 62) u126 126),(R u44 (R u12 Z569 12) 44),(R u44 (R u12 Z569 12) 44)⟩,⟨Z1389,(R (R Z5645 u62 62) u126 126),Z1389,Z1389⟩,⟨Z2171,(R Z6793 u68 68),Z2171,Z2171⟩,⟨(R u124 Z3080 124),Z7592,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z907,(R (R Z4887 u62 62) u126 126),Z907,Z907⟩,⟨(R u93 Z1527 93),(R Z5980 u68 68),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2359 109),(R Z6902 u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3452,(R Z7762 u64 64),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3774,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1117 u24 24),Z5358,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1818,Z6416,Z1818,Z1818⟩,⟨(R u113 Z2605 113),(R Z7352 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z378 u24 24),Z4280,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨(R u93 Z1281 93),Z5525,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1975,(R Z6708 u64 64),Z1975,Z1975⟩,⟨(R (R u56 (R Z2862 u24 24) 56) u64 64),(R (R Z7482 u64 64) u80 80),(R (R u56 (R Z2862 u24 24) 56) u64 64),(R (R u56 (R Z2862 u24 24) 56) u64 64)⟩⟩,⟨⟨(R u44 (R u12 Z585 12) 44),(R (R Z4703 u62 62) u126 126),(R u44 (R u12 Z585 12) 44),(R u44 (R u12 Z585 12) 44)⟩,⟨Z1413,(R (R Z5707 u62 62) u126 126),Z1413,Z1413⟩,⟨Z2229,(R Z6814 u68 68),Z2229,Z2229⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7644 u24 24),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z941,Z5093,Z941,Z941⟩,⟨(R u93 (R u79 Z1582 79) 93),Z6068,(R u93 (R u79 Z1582 79) 93),(R u93 (R u79 Z1582 79) 93)⟩,⟨(R u109 (R u79 Z2421 79) 109),Z6965,(R u109 (R u79 Z2421 79) 109),(R u109 (R u79 Z2421 79) 109)⟩,⟨Z3528,Z7833,Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3596,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z988,(R (R Z5136 u62 62) u126 126),Z988,Z988⟩,⟨(R Z1653 u80 80),Z6212,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2509 113),Z7158,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z282,Z3852,Z282,Z282⟩,⟨(R Z1169 u24 24),Z5411,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1845,(R (R Z6492 u24 24) u64 64),Z1845,Z1845⟩,⟨Z2705,(R (R Z7422 u64 64) u80 80),Z2705,Z2705⟩⟩,⟨⟨(R u12 Z460 12),Z4422,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨Z1341,Z5571,Z1341,Z1341⟩,⟨(R u39 Z2039 39),(R Z6755 u68 68),(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨(R u124 Z2975 124),Z7516,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R (R u79 (R Z772 u77 77) 79) u80 80),Z4804,(R (R u79 (R Z772 u77 77) 79) u80 80),(R (R u79 (R Z772 u77 77) 79) u80 80)⟩,⟨(R Z1460 u76 76),Z5760,(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨(R (R u44 Z2263 44) u60 60),(R Z6839 u68 68),(R (R u44 Z2263 44) u60 60),(R (R u44 Z2263 44) u60 60)⟩,⟨(R u124 Z3297 124),Z7691,(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3649,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1019,(R (R Z5181 u62 62) u126 126),Z1019,Z1019⟩,⟨Z1735,(R Z6307 u80 80),Z1735,Z1735⟩,⟨(R u49 Z2527 49),Z7216,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z298,Z4007,Z298,Z298⟩,⟨Z1195,Z5445,Z1195,Z1195⟩,⟨(R u109 Z1917 109),Z6572,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R (R Z2781 u120 120) u126 126),(R Z7441 u80 80),(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨(R Z509 u76 76),Z4555,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1362,Z5610,Z1362,Z1362⟩,⟨(R u45 Z2095 45),(R (R Z6780 u68 68) u80 80),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u124 Z3028 124),(R Z7574 u24 24),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4848,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1492 93),(R (R Z5845 u62 62) u126 126),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2323 109),(R Z6869 u68 68),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3359,Z7733,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3741,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u93 Z1070 93),Z5333,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1763,(R Z6356 u24 24),Z1763,Z1763⟩,⟨Z2574,(R Z7286 u64 64),Z2574,Z2574⟩⟩,⟨⟨Z354,Z4172,Z354,Z354⟩,⟨Z1248,Z5493,Z1248,Z1248⟩,⟨Z1961,Z6664,Z1961,Z1961⟩,⟨Z2828,(R Z7462 u80 80),Z2828,Z2828⟩⟩,⟨⟨(R u12 Z573 12),Z4651,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨Z1394,Z5658,Z1394,Z1394⟩,⟨Z2182,(R Z6798 u68 68),Z2182,Z2182⟩,⟨(R u124 Z3087 124),Z7618,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z922,Z4897,Z922,Z922⟩,⟨(R u93 Z1532 93),(R Z5992 u68 68),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R Z2381 u126 126),Z6912,(R Z2381 u126 126),(R Z2381 u126 126)⟩,⟨Z3488,Z7782,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3799,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1125,Z5372,Z1125,Z1125⟩,⟨Z1822,Z6436,Z1822,Z1822⟩,⟨(R u113 Z2615 113),Z7383,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z389,Z4292,Z389,Z389⟩,⟨(R u93 Z1293 93),Z5531,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u39 Z1989 39),(R (R Z6719 u24 24) u68 68),(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R u49 Z2908 49),(R Z7486 u80 80),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z671,(R (R Z4732 u62 62) u126 126),Z671,Z671⟩,⟨(R u12 Z1419 12),Z5716,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨Z2235,(R (R Z6819 u24 24) u68 68),Z2235,Z2235⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7654 u24 24),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z957,Z5108,Z957,Z957⟩,⟨(R u93 Z1592 93),Z6092,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R Z2459 u64 64),Z6984,(R Z2459 u64 64),(R Z2459 u64 64)⟩,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3559,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z967,Z5115,Z967,Z967⟩,⟨(R Z1627 u24 24),Z6148,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R (R Z2484 u80 80) u108 108),Z7011,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩⟩,⟨⟨Z258,Z3826,Z258,Z258⟩,⟨Z1136,Z5381,Z1136,Z1136⟩,⟨Z1828,(R Z6456 u24 24),Z1828,Z1828⟩,⟨(R u56 Z2635 56),(R Z7403 u80 80),(R u56 Z2635 56),(R u56 Z2635 56)⟩⟩,⟨⟨(R (R Z405 u68 68) u80 80),Z4344,(R (R Z405 u68 68) u80 80),(R (R Z405 u68 68) u80 80)⟩,⟨Z1321,Z5541,Z1321,Z1321⟩,⟨(R u39 Z2001 39),(R (R Z6730 u64 64) u68 68),(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R u113 Z2933 113),Z7491,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z696,Z4761,Z696,Z696⟩,⟨(R u12 Z1430 12),Z5733,(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R Z2240 u108 108),(R (R Z6825 u24 24) u68 68),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R Z3234 u64 64),(R Z7663 u24 24),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3617,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z997,Z5143,Z997,Z997⟩,⟨(R Z1658 u80 80),(R Z6236 u80 80),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u113 Z2514 113),(R Z7191 u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z287,Z3866,Z287,Z287⟩,⟨Z1175,Z5426,Z1175,Z1175⟩,⟨(R (R Z1866 u68 68) u108 108),Z6516,(R (R Z1866 u68 68) u108 108),(R (R Z1866 u68 68) u108 108)⟩,⟨(R u113 Z2720 113),(R (R Z7428 u24 24) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z478,Z4476,Z478,Z478⟩,⟨Z1348,(R (R Z5586 u62 62) u126 126),Z1348,Z1348⟩,⟨(R u56 Z2047 56),(R Z6762 u68 68),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z2992,Z7522,Z2992,Z2992⟩⟩,⟨⟨(R u12 Z789 12),Z4821,(R u12 Z789 12),(R u12 Z789 12)⟩,⟨(R u29 Z1474 29),Z5774,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2303 45),(R (R Z6847 u64 64) u68 68),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3319,Z7701,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3679,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1028,Z5314,Z1028,Z1028⟩,⟨Z1751,(R Z6328 u80 80),Z1751,Z1751⟩,⟨(R u49 Z2532 49),(R (R Z7237 u24 24) u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u39 Z319 39),(R (R Z4043 u62 62) u126 126),(R u39 Z319 39),(R u39 Z319 39)⟩,⟨Z1200,Z5455,Z1200,Z1200⟩,⟨Z1940,Z6596,Z1940,Z1940⟩,⟨(R (R Z2786 u120 120) u126 126),(R Z7447 u80 80),(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4583 u62 62) u126 126),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1381,(R (R Z5623 u62 62) u126 126),Z1381,Z1381⟩,⟨Z2133,(R (R Z6785 u68 68) u80 80),Z2133,Z2133⟩,⟨(R u124 Z3033 124),Z7580,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4861,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1500,(R Z5874 u68 68),Z1500,Z1500⟩,⟨(R u45 Z2331 45),(R Z6875 u68 68),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3395,Z7739,Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z157,Z3762,Z157,Z157⟩,⟨(R u93 Z1088 93),Z5342,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1800,Z6392,Z1800,Z1800⟩,⟨(R u49 Z2579 49),(R Z7303 u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z364,Z4258,Z364,Z364⟩,⟨(R Z1253 u120 120),Z5502,(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨Z1967,Z6679,Z1967,Z1967⟩,⟨(R (R Z2837 u103 103) u120 120),(R (R Z7467 u64 64) u80 80),(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨(R u44 (R u12 Z578 12) 44),(R (R Z4668 u62 62) u126 126),(R u44 (R u12 Z578 12) 44),(R u44 (R u12 Z578 12) 44)⟩,⟨Z1406,Z5675,Z1406,Z1406⟩,⟨Z2187,(R (R Z6805 u64 64) u68 68),Z2187,Z2187⟩,⟨(R u124 (R Z3099 u108 108) 124),(R Z7633 u24 24),(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩,⟨⟨Z927,Z5078,Z927,Z927⟩,⟨(R u29 Z1555 29),(R Z6016 u68 68),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 (R u39 Z2393 39) 45),(R Z6936 u80 80),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨Z3498,(R Z7790 u64 64),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3572,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z971,Z5121,Z971,Z971⟩,⟨(R (R Z1631 u24 24) u64 64),Z6180,(R (R Z1631 u24 24) u64 64),(R (R Z1631 u24 24) u64 64)⟩,⟨(R u49 Z2492 49),(R (R Z7070 u24 24) u80 80),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z264,Z3837,Z264,Z264⟩,⟨Z1143,Z5397,Z1143,Z1143⟩,⟨(R u44 Z1832 44),(R Z6472 u24 24),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u124 Z2663 124),(R (R Z7410 u64 64) u80 80),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4364 u62 62) u126 126),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1327,Z5550,Z1327,Z1327⟩,⟨(R u39 Z2031 39),(R Z6748 u68 68),(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨Z2946,(R Z7500 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R (R Z719 u77 77) u80 80),Z4786,(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,⟨Z1444,(R (R Z5741 u62 62) u126 126),Z1444,Z1444⟩,⟨(R u44 Z2247 44),(R Z6830 u68 68),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3246,(R (R Z7677 u24 24) u64 64),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3632,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1004,(R (R Z5155 u62 62) u126 126),Z1004,Z1004⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6276,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2519 113),(R Z7197 u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z291,Z3881,Z291,Z291⟩,⟨Z1180,Z5434,Z1180,Z1180⟩,⟨(R (R Z1870 u68 68) u108 108),Z6536,(R (R Z1870 u68 68) u108 108),(R (R Z1870 u68 68) u108 108)⟩,⟨(R u56 Z2738 56),(R (R Z7432 u24 24) u80 80),(R u56 Z2738 56),(R u56 Z2738 56)⟩⟩,⟨⟨Z502,Z4535,Z502,Z502⟩,⟨Z1354,Z5592,Z1354,Z1354⟩,⟨Z2071,(R Z6768 u68 68),Z2071,Z2071⟩,⟨Z3018,Z7552,Z3018,Z3018⟩⟩,⟨⟨Z793,Z4831,Z793,Z793⟩,⟨(R u29 Z1483 29),(R (R Z5788 u62 62) u126 126),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2314 109),(R Z6852 u68 68),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3328,Z7710,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3686,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1038 u68 68),Z5320,(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨Z1755,(R Z6341 u80 80),Z1755,Z1755⟩,⟨(R u113 Z2552 113),Z7248,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u79 Z331 79),Z4134,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1232,(R (R Z5471 u62 62) u126 126),Z1232,Z1232⟩,⟨Z1947,Z6612,Z1947,Z1947⟩,⟨(R u56 (R u39 Z2795 39) 56),(R Z7451 u80 80),(R u56 (R u39 Z2795 39) 56),(R u56 (R u39 Z2795 39) 56)⟩⟩,⟨⟨(R u79 Z557 79),Z4596,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1385,Z5637,Z1385,Z1385⟩,⟨(R u44 Z2152 44),(R (R Z6790 u68 68) u80 80),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z3044,Z7585,Z3044,Z3044⟩⟩,⟨⟨Z897,(R (R Z4874 u62 62) u126 126),Z897,Z897⟩,⟨(R u29 Z1505 29),(R Z5968 u68 68),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2338 45),(R (R Z6880 u64 64) u68 68),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3410,Z7754,Z3410,Z3410⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3767,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1102,(R (R Z5350 u62 62) u126 126),Z1102,Z1102⟩,⟨(R Z1814 u103 103),(R Z6404 u24 24),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2602 113),Z7344,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z374 u24 24),Z4274,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R u29 Z1261 29),Z5516,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z1972,(R Z6697 u64 64),Z1972,Z1972⟩,⟨(R u56 Z2843 56),(R (R Z7478 u64 64) u80 80),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R u12 Z582 12),Z4692,(R u12 Z582 12),(R u12 Z582 12)⟩,⟨Z1410,(R (R Z5696 u62 62) u126 126),Z1410,Z1410⟩,⟨(R u44 Z2198 44),(R Z6810 u68 68),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u124 (R Z3103 u108 108) 124),(R Z7639 u24 24),(R u124 (R Z3103 u108 108) 124),(R u124 (R Z3103 u108 108) 124)⟩⟩,⟨⟨Z933,(R (R Z5086 u62 62) u126 126),Z933,Z933⟩,⟨(R u29 Z1568 29),(R Z6044 u80 80),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2411 109),(R Z6944 u80 80),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3506,(R Z7811 u64 64),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3589,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z984,Z5129,Z984,Z984⟩,⟨Z1645,Z6192,Z1645,Z1645⟩,⟨(R u113 Z2506 113),(R Z7080 u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z276,Z3847,Z276,Z276⟩,⟨Z1147,Z5403,Z1147,Z1147⟩,⟨(R u44 Z1836 44),(R Z6480 u24 24),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R Z2677 u120 120),(R Z7417 u80 80),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4414 u62 62) u126 126),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1335,Z5566,Z1335,Z1335⟩,⟨(R u56 (R u39 Z2036 39) 56),(R (R Z6752 u24 24) u68 68),(R u56 (R u39 Z2036 39) 56),(R u56 (R u39 Z2036 39) 56)⟩,⟨(R (R Z2969 u60 60) u62 62),(R Z7508 u24 24),(R (R Z2969 u60 60) u62 62),(R (R Z2969 u60 60) u62 62)⟩⟩,⟨⟨(R u79 Z767 79),Z4792,(R u79 Z767 79),(R u79 Z767 79)⟩,⟨(R u124 Z1452 124),(R (R Z5752 u62 62) u126 126),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u44 (R u12 Z2255 12) 44),(R Z6835 u68 68),(R u44 (R u12 Z2255 12) 44),(R u44 (R u12 Z2255 12) 44)⟩,⟨Z3261,(R (R Z7687 u24 24) u64 64),Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3639,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1014 u24 24),Z5173,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6303 u24 24) u80 80),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2524 49),(R (R Z7201 u64 64) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z295,Z3885,Z295,Z295⟩,⟨Z1186,(R (R Z5441 u62 62) u126 126),Z1186,Z1186⟩,⟨(R u45 (R u39 Z1885 39) 45),Z6556,(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨(R Z2759 u62 62),(R Z7438 u80 80),(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨(R Z506 u76 76),(R (R Z4548 u62 62) u126 126),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1358,Z5602,Z1358,Z1358⟩,⟨(R (R Z2080 u103 103) u120 120),(R Z6775 u68 68),(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨(R Z3023 u60 60),(R Z7565 u64 64),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z797,Z4842,Z797,Z797⟩,⟨(R u93 Z1488 93),(R (R Z5809 u62 62) u126 126),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2319 109),(R Z6858 u68 68),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3351,Z7728,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3737,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1042,Z5328,Z1042,Z1042⟩,⟨Z1760,(R (R Z6347 u64 64) u80 80),Z1760,Z1760⟩,⟨(R u113 Z2556 113),Z7268,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u79 Z343 79),Z4155,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1239,(R (R Z5479 u62 62) u126 126),Z1239,Z1239⟩,⟨Z1954,Z6624,Z1954,Z1954⟩,⟨(R u39 Z2803 39),(R Z7457 u80 80),(R u39 Z2803 39),(R u39 Z2803 39)⟩⟩,⟨⟨(R u12 Z570 12),(R (R Z4616 u62 62) u126 126),(R u12 Z570 12),(R u12 Z570 12)⟩,⟨Z1390,Z5646,Z1390,Z1390⟩,⟨Z2179,(R (R Z6794 u24 24) u68 68),Z2179,Z2179⟩,⟨(R u124 Z3082 124),Z7600,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z908,Z4888,Z908,Z908⟩,⟨(R u93 Z1528 93),(R (R Z5983 u24 24) u68 68),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2360 109),(R Z6905 u24 24),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3454,Z7770,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3793,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1119 u24 24),Z5364,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1819,Z6420,Z1819,Z1819⟩,⟨(R u113 Z2612 113),Z7357,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z379 u24 24),Z4286,(R Z379 u24 24),(R Z379 u24 24)⟩,⟨(R u93 Z1286 93),Z5526,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1976,(R Z6712 u64 64),Z1976,Z1976⟩,⟨(R (R u56 (R Z2864 u24 24) 56) u64 64),(R Z7483 u80 80),(R (R u56 (R Z2864 u24 24) 56) u64 64),(R (R u56 (R Z2864 u24 24) 56) u64 64)⟩⟩,⟨⟨(R u12 Z586 12),(R (R Z4704 u62 62) u126 126),(R u12 Z586 12),(R u12 Z586 12)⟩,⟨Z1414,Z5710,Z1414,Z1414⟩,⟨Z2230,(R Z6815 u68 68),Z2230,Z2230⟩,⟨(R u45 (R u29 Z3124 29) 45),(R Z7646 u24 24),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨Z943,(R (R Z5100 u62 62) u126 126),Z943,Z943⟩,⟨(R u93 Z1583 93),Z6072,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 (R u79 Z2424 79) 109),(R Z6971 u24 24),(R u109 (R u79 Z2424 79) 109),(R u109 (R u79 Z2424 79) 109)⟩,⟨Z3531,Z7834,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3613,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z989,Z5138,Z989,Z989⟩,⟨Z1654,Z6216,Z1654,Z1654⟩,⟨(R u113 Z2510 113),Z7163,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z283,Z3854,Z283,Z283⟩,⟨(R Z1170 u24 24),(R (R Z5417 u62 62) u126 126),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1847,Z6496,Z1847,Z1847⟩,⟨(R u113 Z2708 113),(R (R Z7423 u24 24) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u12 Z470 12),Z4448,(R u12 Z470 12),(R u12 Z470 12)⟩,⟨Z1342,(R (R Z5575 u62 62) u126 126),Z1342,Z1342⟩,⟨(R u56 (R u39 Z2040 39) 56),(R Z6756 u68 68),(R u56 (R u39 Z2040 39) 56),(R u56 (R u39 Z2040 39) 56)⟩,⟨(R u124 Z2976 124),Z7517,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R (R u79 (R Z773 u77 77) 79) u80 80),Z4808,(R (R u79 (R Z773 u77 77) 79) u80 80),(R (R u79 (R Z773 u77 77) 79) u80 80)⟩,⟨(R u29 Z1468 29),Z5768,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2297 45),(R Z6840 u68 68),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3300,Z7692,Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3651,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1020,Z5182,Z1020,Z1020⟩,⟨Z1736,(R Z6308 u80 80),Z1736,Z1736⟩,⟨(R u49 Z2528 49),(R Z7227 u24 24),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z299,Z4011,Z299,Z299⟩,⟨Z1196,Z5448,Z1196,Z1196⟩,⟨(R Z1920 u103 103),Z6580,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R (R Z2782 u120 120) u126 126),(R Z7442 u80 80),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨Z510,Z4563,Z510,Z510⟩,⟨Z1368,Z5611,Z1368,Z1368⟩,⟨(R u109 Z2110 109),(R (R (R Z6781 u24 24) u68 68) u80 80),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 Z3029 124),(R Z7575 u24 24),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4850,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1493 93),(R (R Z5852 u62 62) u126 126),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2325 109),(R Z6870 u68 68),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3375,Z7735,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3756,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u93 Z1076 93),Z5335,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1765,Z6360,Z1765,Z1765⟩,⟨Z2575,(R Z7289 u64 64),Z2575,Z2575⟩⟩,⟨⟨Z355,(R (R Z4182 u62 62) u126 126),Z355,Z355⟩,⟨(R Z1249 u120 120),Z5494,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨Z1962,Z6668,Z1962,Z1962⟩,⟨Z2831,(R Z7463 u80 80),Z2831,Z2831⟩⟩,⟨⟨(R u44 (R u12 Z574 12) 44),Z4652,(R u44 (R u12 Z574 12) 44),(R u44 (R u12 Z574 12) 44)⟩,⟨Z1396,(R (R Z5661 u62 62) u126 126),Z1396,Z1396⟩,⟨(R Z2183 u108 108),(R Z6800 u68 68),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u124 Z3089 124),(R Z7622 u64 64),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z923,(R (R Z4903 u62 62) u126 126),Z923,Z923⟩,⟨(R u93 Z1534 93),(R Z5996 u68 68),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2382,(R Z6932 u80 80),Z2382,Z2382⟩,⟨Z3489,Z7783,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R Z244 u77 77),Z3801,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1132,Z5373,Z1132,Z1132⟩,⟨(R u44 Z1823 44),Z6440,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u113 Z2616 113),(R Z7391 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z395,(R (R Z4306 u62 62) u126 126),Z395,Z395⟩,⟨Z1304,Z5535,Z1304,Z1304⟩,⟨(R u39 Z1996 39),(R Z6720 u68 68),(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨Z2916,(R (R Z7487 u64 64) u80 80),Z2916,Z2916⟩⟩,⟨⟨Z682,Z4755,Z682,Z682⟩,⟨(R u12 Z1421 12),Z5719,(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R Z2236 u108 108),(R (R Z6820 u24 24) u68 68),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7655 u24 24),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z958,Z5109,Z958,Z958⟩,⟨(R u93 (R u79 Z1593 79) 93),Z6116,(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨Z2469,Z6986,Z2469,Z2469⟩,Z3538⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30911 ok30911)
