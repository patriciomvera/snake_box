import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1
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
private def s42613 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 2056427) (lf 7969822176946659196936) (lf 57349)) (node (lf 1026919682631073957) (lf 1015875) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 97926090784102505085681668) (lf 105565196386356) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 17114587351) (lf 117654187327566) (lf 17114587351) (lf 17114587351))) (node (node (lf 13624254603) (lf 3490077) (lf 9002749776382260445198) (lf 13624254603)) (node (lf 1062952877763625100) (lf 963877535526600768) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 59928551710789) (lf 17046683772) (lf 59928551710789) (lf 59928551710789)) (node (lf 16577781959) (lf 1130531059214909452) (lf 16577781959) (lf 16577781959))) (node (node (lf 1140973581) (lf 3424597) (lf 9076861023945032040484) (lf 1140973581)) (node (lf 9002857885867424759972) (lf 702640711941718032) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14430134419) (lf 7896125284738862252062) (lf 14430134419) (lf 14430134419)) (node (lf 1144045712696983726) (lf 90170355908644) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 118208171532435) (lf 3473791) (lf 9076897076931306881104) (lf 118208171532435)) (node (lf 1466523) (lf 109961632350236) (lf 1466523) (lf 1466523)) (node (lf 66526963769431) (lf 864785691690139692) (lf 66526963769431) (lf 66526963769431)) (node (lf 113039213253971785714155574) (lf 1098987171132375110) (lf 113039213253971785714155574) (lf 113039213253971785714155574)))) (node (node (node (lf 1597587) (lf 17114800321) (lf 8707800026287440527368) (lf 1597587)) (node (lf 7046766629) (lf 878296495940796446) (lf 7046766629) (lf 7046766629)) (node (lf 1035945575462789314) (lf 12214599734) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 876611) (lf 698134917183275016) (lf 876611) (lf 876611))) (node (node (lf 81000833945388945089052676) (lf 3457327) (lf 7305649324896429572116) (lf 81000833945388945089052676)) (node (lf 532527) (lf 1144026468625399884) (lf 532527) (lf 532527)) (node (lf 1062963875027697804) (lf 6641602571436743295004) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 136904835670185) (lf 137998239301646) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 114908697043081) (lf 3375457) (lf 8560262128882793775160) (lf 114908697043081)) (node (lf 16577405111) (lf 7822176171160722800656) (lf 16577405111) (lf 16577405111)) (node (lf 119311307530389) (lf 774711500119310376) (lf 119311307530389) (lf 119311307530389)) (node (lf 16577896691) (lf 1071946881670430756) (lf 16577896691) (lf 16577896691))) (node (node (lf 10478164998020038606868) (lf 900827137522073616) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 8389107741) (lf 112160789856286) (lf 8389107741) (lf 8389107741)) (node (lf 136354006204616) (lf 1144008871808598060) (lf 136354006204616) (lf 136354006204616)) (node (lf 9372063017957968363734) (lf 1044953871208480856) (lf 9372063017957968363734) (lf 9372063017957968363734)))) (node (node (node (lf 10000375941) (lf 3326211) (lf 7674512144379207122956) (lf 10000375941)) (node (lf 128105521160357) (lf 963877533915988008) (lf 128105521160357) (lf 128105521160357)) (node (lf 57730333745221) (lf 117661166649416) (lf 57730333745221) (lf 57730333745221)) (node (lf 7315726437) (lf 972852292208517128) (lf 7315726437) (lf 7315726437))) (node (node (lf 112711552835717) (lf 3506491) (lf 936831191234412566) (lf 112711552835717)) (node (lf 12148170899) (lf 1144030866671910996) (lf 12148170899) (lf 12148170899)) (node (lf 100948774286038799349235726) (lf 9371864809538799108124) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 8389501035) (lf 85222083821588) (lf 8389501035) (lf 8389501035))) (node (node (lf 29139004465171) (lf 3309929) (lf 1098992666072973380) (lf 29139004465171)) (node (lf 66524816023605) (lf 810727102998806544) (lf 66524816023605) (lf 66524816023605)) (node (lf 48934106488855) (lf 7896107275837910876200) (lf 48934106488855) (lf 48934106488855)) (node (lf 68727329300565) (lf 1130533261190987832) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 14966579351) (lf 13087604776) (lf 14966579351) (lf 14966579351)) (node (lf 8523341855) (lf 116559507521576) (lf 8523341855) (lf 8523341855)) (node (lf 1728715) (lf 7527172400960118521908) (lf 1728715) (lf 1728715)) (node (lf 66527500640313) (lf 1108013062084804712) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 9740205152083120300038) (lf 3244301) (lf 8707800028486463782924) (lf 9740205152083120300038)) (node (lf 3020201997) (lf 95665833664558) (lf 3020201997) (lf 3020201997)) (node (lf 128107668906121) (lf 1015886) (lf 128107668906121) (lf 128107668906121)) (node (lf 1099008067021611172) (lf 698139315498287116) (lf 1099008067021611172) (lf 1099008067021611172))) (node (node (lf 43433863667727) (lf 3227975) (lf 8707755005684329529380) (lf 43433863667727)) (node (lf 101716973740197) (lf 98965710602256) (lf 101716973740197) (lf 101716973740197)) (node (lf 6510223433) (lf 9150359766565317345310) (lf 6510223433) (lf 6510223433)) (node (lf 1067481769849749676) (lf 1130538756333289492) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 954862087519248530) (lf 3342711) (lf 9076770970644182138950) (lf 954862087519248530)) (node (lf 1116994424628740264) (lf 918813494055895056) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 135804250415255) (lf 1144006672785195048) (lf 135804250415255) (lf 135804250415255)) (node (lf 1117027413064843444) (lf 130852286480452) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 29140078370853) (lf 13691805772) (lf 29140078370853) (lf 29140078370853)) (node (lf 12953559225) (lf 136350985551916) (lf 12953559225) (lf 12953559225)) (node (lf 8389369885) (lf 963880277192065096) (lf 8389369885) (lf 8389369885)) (node (lf 16712114361) (lf 5239505895649074839560) (lf 16712114361) (lf 16712114361))))) (node (node (node (node (lf 90119) (lf 14020088513050138345532) (lf 936823494653018120) (lf 90119)) (node (lf 12282355881) (lf 17047249022) (lf 12282355881) (lf 12282355881)) (node (lf 1630279) (lf 116560312827956) (lf 1630279) (lf 1630279)) (node (lf 12986944728738600517712) (lf 9150548947436481200212) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 1155085) (lf 3440927) (lf 972855590743736334) (lf 1155085)) (node (lf 11745452175) (lf 918844288233209928) (lf 11745452175) (lf 11745452175)) (node (lf 59928820162573) (lf 711654508266242076) (lf 59928820162573) (lf 59928820162573)) (node (lf 7047274569) (lf 1130534357749841932) (lf 7047274569) (lf 7047274569))) (node (node (lf 1140957193) (lf 3178841) (lf 972878680487919672) (lf 1140957193)) (node (lf 9002857885867424645268) (lf 6420178585559972954128) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 48933972369477) (lf 1116979577060179998) (lf 48933972369477) (lf 48933972369477)) (node (lf 7449944145) (lf 891802894427799588) (lf 7449944145) (lf 7449944145))) (node (node (lf 117658348609682) (lf 116561319460899) (lf 8781713147352444665944) (lf 117658348609682)) (node (lf 2056347) (lf 117658213859356) (lf 2056347) (lf 2056347)) (node (lf 66526426865737) (lf 900814488709169196) (lf 66526426865737) (lf 66526426865737)) (node (lf 140204444672231) (lf 972891879123910736) (lf 140204444672231) (lf 140204444672231)))) (node (node (node (lf 1409359877) (lf 2080960) (lf 8707836055084459556872) (lf 1409359877)) (node (lf 3825541129) (lf 954870333990141982) (lf 3825541129) (lf 3825541129)) (node (lf 48933166964805) (lf 109964048269376) (lf 48933166964805) (lf 48933166964805)) (node (lf 1892581) (lf 1130484879457419272) (lf 1892581) (lf 1892581))) (node (node (lf 112709673787531) (lf 3309873) (lf 891794094777991188) (lf 112709673787531)) (node (lf 368681) (lf 117660831105102) (lf 368681) (lf 368681)) (node (lf 44535523139599) (lf 7379508363183486566428) (lf 44535523139599) (lf 44535523139599)) (node (lf 9150634525732254580904) (lf 972862741193359374) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 1204243) (lf 3490145) (lf 9076861034940148318264) (lf 1204243)) (node (lf 135801968418967) (lf 7084324422609508073488) (lf 135801968418967) (lf 135801968418967)) (node (lf 134704738771093) (lf 9371720700947792756776) (lf 134704738771093) (lf 134704738771093)) (node (lf 16577880243) (lf 1107975678689460260) (lf 16577880243) (lf 16577880243))) (node (node (lf 14832345237) (lf 954870333050617872) (lf 14832345237) (lf 14832345237)) (node (lf 12685058221) (lf 10603986974) (lf 12685058221) (lf 12685058221)) (node (lf 778323) (lf 7822230230848925761582) (lf 778323) (lf 778323)) (node (lf 9372063017957162926262) (lf 1071975468972752984) (lf 9372063017957162926262) (lf 9372063017957162926262)))) (node (node (node (lf 1006706695) (lf 3482023) (lf 738667309266403340) (lf 1006706695)) (node (lf 1400875) (lf 878297596391964716) (lf 1400875) (lf 1400875)) (node (lf 48933703852041) (lf 139651399532616) (lf 48933703852041) (lf 48933703852041)) (node (lf 7852630117) (lf 1044920334828765192) (lf 7852630117) (lf 7852630117))) (node (node (lf 7527046280383705464964) (lf 3440961) (lf 9076861016248450646038) (lf 7527046280383705464964)) (node (lf 16308920467) (lf 1144031966183538774) (lf 16308920467) (lf 16308920467)) (node (lf 53331750412365) (lf 954848889352650780) (lf 53331750412365) (lf 53331750412365)) (node (lf 8389501029) (lf 1130517865612050452) (lf 8389501029) (lf 8389501029))) (node (node (lf 46732801187861) (lf 3408241) (lf 1098997064119550020) (lf 46732801187861)) (node (lf 11511308769138242404392) (lf 819734302253563920) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 65426781003799) (lf 9371846801737359360040) (lf 65426781003799) (lf 65426781003799)) (node (lf 136905641320661) (lf 1107986673805738040) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 12953313437) (lf 13087653934) (lf 12953313437) (lf 12953313437)) (node (lf 17114341567) (lf 11275305000) (lf 17114341567) (lf 17114341567)) (node (lf 1663131) (lf 1116991671688233012) (lf 1663131) (lf 1663131)) (node (lf 13872496542763149099064) (lf 1099008061853302892) (lf 13872496542763149099064) (lf 13872496542763149099064)))) (node (node (node (lf 110512261111941) (lf 3457297) (lf 9002983962463372509196) (lf 110512261111941)) (node (lf 59926403915789) (lf 900827139937992756) (lf 59926403915789) (lf 59926403915789)) (node (lf 1044953874296258696) (lf 136353669906516) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 7047274567) (lf 1130493675819008012) (lf 7047274567) (lf 7047274567))) (node (node (lf 81605370723245044590043142) (lf 3244363) (lf 7969930278730879074340) (lf 81605370723245044590043142)) (node (lf 134702322573477) (lf 112159850332176) (lf 134702322573477) (lf 134702322573477)) (node (lf 14027423944) (lf 783713204902936606) (lf 14027423944) (lf 14027423944)) (node (lf 7449960527) (lf 137998776172566) (lf 7449960527) (lf 7449960527))) (node (node (lf 1237015) (lf 3219847) (lf 8560262142076933308496) (lf 1237015)) (node (lf 499739) (lf 79171280289808) (lf 499739) (lf 499739)) (node (lf 135804116066455) (lf 963862685677174824) (lf 135804116066455) (lf 135804116066455)) (node (lf 69827109511255) (lf 135250333057092) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 88255274414891845003001860) (lf 14227767363) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1597507) (lf 100067235512366) (lf 1597507) (lf 1597507)) (node (lf 121510263619740) (lf 963880279742267464) (lf 121510263619740) (lf 121510263619740)) (node (lf 16712016089) (lf 7674485120582419595272) (lf 16712016089) (lf 16712016089))))) (node (node (node (node (lf 548875) (lf 14093884496544902398014) (lf 7674737322161552801800) (lf 548875)) (node (lf 12215238824) (lf 878300893853155356) (lf 12215238824) (lf 12215238824)) (node (lf 47834057990151) (lf 12080611380) (lf 47834057990151) (lf 47834057990151)) (node (lf 1585320401457315920) (lf 1144030862041382996) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 42334217674763) (lf 3178789) (lf 7969885230639977381902) (lf 42334217674763)) (node (lf 16040583343) (lf 1144024269602144328) (lf 16040583343) (lf 16040583343)) (node (lf 100344827939109294114947084) (lf 9371657643955939688476) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7047028777) (lf 698139315632504846) (lf 7047028777) (lf 7047028777))) (node (node (lf 10035389073414974177288) (lf 3342681) (lf 8560181064089500958776) (lf 10035389073414974177288)) (node (lf 65424767508503) (lf 7822131135164449013776) (lf 65424767508503) (lf 65424767508503)) (node (lf 64327403610181) (lf 9150548917749667250206) (lf 64327403610181) (lf 64327403610181)) (node (lf 893033) (lf 936838890701586468) (lf 893033) (lf 893033))) (node (node (lf 237595) (lf 9664225296) (lf 9076897092324469669996) (lf 237595)) (node (lf 4362575917) (lf 139648446742556) (lf 4362575917) (lf 4362575917)) (node (lf 12691900407449987481672) (lf 918828890305691692) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 136905775440055) (lf 1062963871671484496) (lf 136905775440055) (lf 136905775440055)))) (node (node (node (lf 2483134469) (lf 3187075) (lf 8707908112678497615880) (lf 2483134469)) (node (lf 10920940896786378424328) (lf 810740295393411107) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 57729796874311) (lf 117660629778496) (lf 57729796874311) (lf 57729796874311)) (node (lf 1925351) (lf 828747552714588168) (lf 1925351) (lf 1925351))) (node (node (lf 86321394720901) (lf 3522869) (lf 8560226080294565445652) (lf 86321394720901)) (node (lf 4362412049) (lf 13087244366) (lf 4362412049) (lf 4362412049)) (node (lf 61028331806735) (lf 819740902410338332) (lf 61028331806735) (lf 61028331806735)) (node (lf 7449976939) (lf 1130533258372415502) (lf 7449976939) (lf 7449976939))) (node (node (lf 10134659219) (lf 3195235) (lf 1062958370958917700) (lf 10134659219)) (node (lf 9076653869361651925142) (lf 774698309066784784) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9003002018649834406036) (lf 7822230227550390878248) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 68727597867123) (lf 1130512370469748792) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 121506572181645) (lf 107212048400400) (lf 121506572181645) (lf 121506572181645)) (node (lf 4362592311) (lf 94569274638376) (lf 4362592311) (lf 4362592311)) (node (lf 1810643) (lf 864786794288775214) (lf 1810643) (lf 1810643)) (node (lf 66528440393817) (lf 1108004265991782488) (lf 66528440393817) (lf 66528440393817)))) (node (node (node (lf 4764852231) (lf 3178761) (lf 8560027917512914272268) (lf 4764852231)) (node (lf 11611234443) (lf 954870334929666092) (lf 11611234443) (lf 11611234443)) (node (lf 128107132035271) (lf 13690994764) (lf 128107132035271) (lf 128107132035271)) (node (lf 7852564517) (lf 1071941932593037320) (lf 7852564517) (lf 7852564517))) (node (node (lf 1171471) (lf 3178821) (lf 891802890871013412) (lf 1171471)) (node (lf 31339638464533) (lf 136352529088632) (lf 31339638464533) (lf 31339638464533)) (node (lf 5436465225) (lf 1116978477548699676) (lf 5436465225) (lf 5436465225)) (node (lf 68726792429645) (lf 1130531059751780372) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 117108525670547) (lf 3228021) (lf 8560226107782356140102) (lf 117108525670547)) (node (lf 136901614297269) (lf 864770298527350800) (lf 136901614297269) (lf 136901614297269)) (node (lf 103367511432038939215151126) (lf 918826689403387944) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 136905641205941) (lf 114359611818052) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 10604478608) (lf 12214255651) (lf 10604478608) (lf 10604478608)) (node (lf 12819226783) (lf 100067101294636) (lf 12819226783) (lf 12819226783)) (node (lf 6510321741) (lf 954863184882860086) (lf 6510321741) (lf 6510321741)) (node (lf 136905775554745) (lf 1108015258960576620) (lf 136905775554745) (lf 136905775554745)))) (node (node (node (lf 109962438189188) (lf 3162391) (lf 6051207674188580175886) (lf 109962438189188)) (node (lf 130304812884133) (lf 963877534721294388) (lf 130304812884133) (lf 130304812884133)) (node (lf 5167996939) (lf 136353804124246) (lf 5167996939) (lf 5167996939)) (node (lf 13208400242012188368966) (lf 137998105083916) (lf 13208400242012188368966) (lf 13208400242012188368966))) (node (node (lf 96217938911371) (lf 3457357) (lf 9002947946860493013028) (lf 96217938911371)) (node (lf 101716973625493) (lf 9664462864) (lf 101716973625493) (lf 101716973625493)) (node (lf 14027391120) (lf 9150395795362336374814) (lf 14027391120) (lf 14027391120)) (node (lf 7449731119) (lf 972862741730230294) (lf 7449731119) (lf 7449731119))) (node (node (lf 47830836371463) (lf 3441021) (lf 9076770976141740277840) (lf 47830836371463)) (node (lf 1548467) (lf 1116971880747565072) (lf 1548467) (lf 1548467)) (node (lf 9076770979996205891734) (lf 92367299018792) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 66528440148023) (lf 972886381565771846) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 99517145063557) (lf 14362894422) (lf 99517145063557) (lf 99517145063557)) (node (lf 680003) (lf 11677581358) (lf 680003) (lf 680003)) (node (lf 8523620447) (lf 112156629123148) (lf 8523620447) (lf 8523620447)) (node (lf 9187586568371679461560) (lf 7969669054559328321544) (lf 9187586568371679461560) (lf 9187586568371679461560))))) (node (node (node (node (lf 1204357) (lf 17114783967) (lf 9002902895471056437256) (lf 1204357)) (node (lf 15436529838) (lf 107212853329948) (lf 15436529838) (lf 15436529838)) (node (lf 98531217821732469624815622) (lf 112162400469046) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 827459) (lf 129752774959212) (lf 827459) (lf 827459))) (node (node (lf 24740957888517) (lf 3309861) (lf 8781587005880947834894) (lf 24740957888517)) (node (lf 3154485265) (lf 112163273048140) (lf 3154485265) (lf 3154485265)) (node (lf 130306155323533) (lf 756690504540028956) (lf 130306155323533) (lf 130306155323533)) (node (lf 128108608430249) (lf 738675560569667598) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 9731956873) (lf 3473755) (lf 8707800052675719594040) (lf 9731956873)) (node (lf 11437512784544503578646) (lf 6346436645261274316816) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 64327135043605) (lf 6641602578033813061672) (lf 64327135043605) (lf 64327135043605)) (node (lf 1990771) (lf 1044925283906158628) (lf 1990771) (lf 1990771))) (node (node (lf 1269907) (lf 878294295977984016) (lf 1269907) (lf 1269907)) (node (lf 4094074909) (lf 98966650126366) (lf 4094074909) (lf 4094074909)) (node (lf 136903762026697) (lf 954857687324721196) (lf 136903762026697) (lf 136903762026697)) (node (lf 135805995245751) (lf 1098992668690514000) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 4630814725) (lf 3260675) (lf 7969633027961332547596) (lf 4630814725)) (node (lf 12416524425) (lf 918826688060915747) (lf 12416524425) (lf 12416524425)) (node (lf 57729259986953) (lf 139650862661696) (lf 57729259986953) (lf 57729259986953)) (node (lf 1925315) (lf 891797947497889800) (lf 1925315) (lf 1925315))) (node (node (lf 112710479126669) (lf 3277113) (lf 7305649325995941199894) (lf 112710479126669)) (node (lf 11215908652483279650832) (lf 1117009268907638868) (lf 11215908652483279650832) (lf 11215908652483279650832)) (node (lf 61029271330887) (lf 900805695703154716) (lf 61029271330887) (lf 61029271330887)) (node (lf 15906726059) (lf 1130485979774369812) (lf 15906726059) (lf 15906726059))) (node (node (lf 14161207443) (lf 3424615) (lf 972891874627551300) (lf 14161207443)) (node (lf 66524279136309) (lf 783705505234534416) (lf 66524279136309) (lf 66524279136309)) (node (lf 1761367) (lf 819747499480105000) (lf 1761367) (lf 1761367)) (node (lf 68727597867093) (lf 1130522266074546232) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10551960982613777399830) (lf 10603749406) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4228309023) (lf 105564391079976) (lf 4228309023) (lf 4228309023)) (node (lf 1827027) (lf 954858786836348974) (lf 1827027) (lf 1827027)) (node (lf 66528440164409) (lf 1071984265065775208) (lf 66528440164409) (lf 66528440164409)))) (node (node (node (lf 9740061023700435124228) (lf 3293449) (lf 936825693676273676) (lf 9740061023700435124228)) (node (lf 15771984011) (lf 107213927448620) (lf 15771984011) (lf 15771984011)) (node (lf 128106595147913) (lf 14227767374) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638241445) (lf 1107970729612066824) (lf 15638241445) (lf 15638241445))) (node (node (lf 43433863553039) (lf 3293509) (lf 1107975676206022692) (lf 43433863553039)) (node (lf 93089501971846011145191444) (lf 86871082516496) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 53331750395977) (lf 756691607138664478) (lf 53331750395977) (lf 53331750395977)) (node (lf 130307833233612) (lf 1130534358286712852) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 117110136348821) (lf 3211639) (lf 9076734941847163109446) (lf 117110136348821)) (node (lf 106115288703145) (lf 900799095546380304) (lf 106115288703145) (lf 106115288703145)) (node (lf 122610110881991) (lf 963862685006020648) (lf 122610110881991) (lf 122610110881991)) (node (lf 1117027414004498612) (lf 127553751547972) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 303139) (lf 13087801408) (lf 303139) (lf 303139)) (node (lf 4362592313) (lf 11543363628) (lf 4362592313) (lf 4362592313)) (node (lf 8389369941) (lf 954868682440998976) (lf 8389369941) (lf 8389369941)) (node (lf 136905775456473) (lf 1108016360619688046) (lf 136905775456473) (lf 136905775456473)))) (node (node (node (lf 2885787659) (lf 3375389) (lf 7674584203072756809742) (lf 2885787659)) (node (lf 1062952877763674276) (lf 107214598537270) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 13758980235) (lf 1015904) (lf 13758980235) (lf 13758980235)) (node (lf 1908967) (lf 1130517865075179532) (lf 1908967) (lf 1908967))) (node (node (lf 95668115996815) (lf 3293523) (lf 8707908128071660404772) (lf 95668115996815)) (node (lf 134702859460773) (lf 6198808649475800924176) (lf 134702859460773) (lf 134702859460773)) (node (lf 14430150867) (lf 819742000042917918) (lf 14430150867) (lf 14430150867)) (node (lf 139654017663206) (lf 1062934734277804054) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 10256777044239291965458) (lf 3359103) (lf 9076843033735778336848) (lf 10256777044239291965458)) (node (lf 1564843) (lf 95667980976156) (lf 1564843) (lf 1564843)) (node (lf 53332287348821) (lf 783720899605282860) (lf 53332287348821) (lf 53332287348821)) (node (lf 113039213253971786519593046) (lf 1062958374113345606) (lf 113039213253971786519593046) (lf 113039213253971786519593046))) (node (node (lf 125906229502117) (lf 16643981347) (lf 125906229502117) (lf 125906229502117)) (node (lf 46734412161093) (lf 136351119769646) (lf 46734412161093) (lf 46734412161093)) (node (lf 6376054815) (lf 112158508318796) (lf 6376054815) (lf 6376054815)) (node (lf 1007731) (lf 8560027915313891016712) (lf 1007731) (lf 1007731)))))) (node (node (node (node (node (lf 90117) (lf 14020088513050675347548) (lf 8560117987306438590472) (lf 90117)) (node (lf 1026915284316102788) (lf 1597564) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 97926681079912863791333380) (lf 109963242962996) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 14967038111) (lf 117656066375758) (lf 14967038111) (lf 14967038111))) (node (node (lf 11476787339) (lf 3522845) (lf 9076536752677232869390) (lf 11476787339)) (node (lf 1433647) (lf 107215269625920) (lf 1433647) (lf 1433647)) (node (lf 59928551710733) (lf 6346391615862070296604) (lf 59928551710733) (lf 59928551710733)) (node (lf 2023655) (lf 1062934733606715404) (lf 2023655) (lf 2023655))) (node (node (lf 1140973577) (lf 3539285) (lf 9076897052742051069988) (lf 1140973577)) (node (lf 9002857885867424759956) (lf 7822122127965194256400) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16309182611) (lf 918821193724297246) (lf 16309182611) (lf 16309182611)) (node (lf 7449976937) (lf 137999715696676) (lf 7449976937) (lf 7449976937))) (node (node (lf 118209782145171) (lf 3506559) (lf 8707908156658962727000) (lf 118209782145171)) (node (lf 2056371) (lf 112160655638556) (lf 2056371) (lf 2056371)) (node (lf 66526426882121) (lf 7822284272944942678060) (lf 66526426882121) (lf 66526426882121)) (node (lf 140204444672243) (lf 1130537660177088582) (lf 140204444672243) (lf 140204444672243)))) (node (node (node (lf 106662426919044) (lf 2081016) (lf 9002947931467330224136) (lf 106662426919044)) (node (lf 31338833158153) (lf 878297595452440606) (lf 31338833158153) (lf 31338833158153)) (node (lf 126458200121538) (lf 136351656640566) (lf 126458200121538) (lf 126458200121538)) (node (lf 942147) (lf 1130480481410842632) (lf 942147) (lf 942147))) (node (node (lf 81000834017446539126980612) (lf 3178801) (lf 7674584206371291693076) (lf 81000834017446539126980612)) (node (lf 385041) (lf 116561319460942) (lf 385041) (lf 385041)) (node (lf 8707854109071898132620) (lf 7895981168451274506268) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1117020816129425608) (lf 891797947900542990) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 14026940557) (lf 3408225) (lf 8707908139066776682552) (lf 14026940557)) (node (lf 135802102669463) (lf 6420241635954756255760) (lf 135802102669463) (lf 135802102669463)) (node (lf 134704470319253) (lf 7822194198753371848744) (lf 134704470319253) (lf 134704470319253)) (node (lf 16443662547) (lf 1130534359360454692) (lf 16443662547) (lf 16443662547))) (node (node (lf 10478164998020038606860) (lf 918813493921603600) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12953559221) (lf 10603839518) (lf 12953559221) (lf 12953559221)) (node (lf 778333) (lf 1116987273910353964) (lf 778333) (lf 778333)) (node (lf 9372063017957968363702) (lf 1130531064315183192) (lf 9372063017957968363702) (lf 9372063017957968363702)))) (node (node (node (lf 11074117765) (lf 3350935) (lf 6051207673089068548108) (lf 11074117765)) (node (lf 128104447385737) (lf 107213658783784) (lf 128104447385737) (lf 128104447385737)) (node (lf 48933166948361) (lf 13422559304) (lf 48933166948361) (lf 48933166948361)) (node (lf 7852597349) (lf 972862740790706184) (lf 7852597349) (lf 7852597349))) (node (node (lf 112711552966797) (lf 3350935) (lf 972859988790247446) (lf 112711552966797)) (node (lf 16308936883) (lf 117660831187030) (lf 16308936883) (lf 16308936883)) (node (lf 100949364644900102929465358) (lf 954848888547295260) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7315742797) (lf 137998641954836) (lf 7315742797) (lf 7315742797))) (node (node (lf 46731190509587) (lf 3342697) (lf 1107999865461932100) (lf 46731190509587)) (node (lf 66524279119913) (lf 7822230214356251344912) (lf 66524279119913) (lf 66524279119913)) (node (lf 65426915254295) (lf 900812290893873192) (lf 65426915254295) (lf 65426915254295)) (node (lf 68727329300533) (lf 1071957876786708536) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 14966579343) (lf 13087637548) (lf 14966579343) (lf 14966579343)) (node (lf 12953575607) (lf 117659019165736) (lf 12953575607) (lf 12953575607)) (node (lf 2056403) (lf 900818889842688052) (lf 2056403) (lf 2056403)) (node (lf 13872496543863466164312) (lf 1130538761970434152) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 9740205152083120300036) (lf 3162383) (lf 8781587004781436207116) (lf 9740205152083120300036)) (node (lf 7315234853) (lf 107214061666350) (lf 7315234853) (lf 7315234853)) (node (lf 1044953874766045382) (lf 17046683726) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 1892455) (lf 1130484879725854732) (lf 1892455) (lf 1892455))) (node (node (lf 81604190059559036492267526) (lf 3260743) (lf 8781541981979301953572) (lf 81604190059559036492267526)) (node (lf 101716973740181) (lf 100065222246416) (lf 101716973740181) (lf 101716973740181)) (node (lf 53331750363153) (lf 774706005648179230) (lf 53331750363153) (lf 53331750363153)) (node (lf 130307430383788) (lf 738675561106538518) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 954862087049461892) (lf 3424633) (lf 9003056051943247773766) (lf 954862087049461892)) (node (lf 1116998273120780456) (lf 7896125277042280857616) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 135804116164807) (lf 9150539916047970631720) (lf 135804116164807) (lf 135804116164807)) (node (lf 2023543) (lf 138004682096708) (lf 2023543) (lf 2023543))) (node (node (lf 88253503491431971867082756) (lf 639011) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12953559225) (lf 11543740460) (lf 12953559225) (lf 12953559225)) (node (lf 14832804045) (lf 1117002666804363336) (lf 14832804045) (lf 14832804045)) (node (lf 136905641238745) (lf 630578719186059272) (lf 136905641238745) (lf 136905641238745))))) (node (node (node (node (lf 155655) (lf 114852565098911132447113276) (lf 972852292208853000) (lf 155655)) (node (lf 15503581353) (lf 878288799225069596) (lf 15503581353) (lf 15503581353)) (node (lf 47834058006599) (lf 117659824472116) (lf 47834058006599) (lf 47834058006599)) (node (lf 12986944728738600517712) (lf 1117009263874277460) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 15944059559947) (lf 3473695) (lf 1044913185855406094) (lf 15944059559947)) (node (lf 16040452267) (lf 109964249645128) (lf 16040452267) (lf 16040452267)) (node (lf 59928551661581) (lf 711654509474201628) (lf 59928551661581) (lf 59928551661581)) (node (lf 7047258185) (lf 1098963530625744908) (lf 7047258185) (lf 7047258185))) (node (node (lf 44531361882121) (lf 3211609) (lf 1044936275599589432) (lf 44531361882121)) (node (lf 1499191) (lf 6641539514444890226704) (lf 1499191) (lf 1499191)) (node (lf 64327135158341) (lf 86869740732446) (lf 64327135158341) (lf 64327135158341)) (node (lf 909417) (lf 1130512369127571492) (lf 909417) (lf 909417))) (node (node (lf 117659959222418) (lf 117660831105059) (lf 9076861052532334362712) (lf 117659959222418)) (node (lf 9224227824150015983770) (lf 10469769244) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 66526963769417) (lf 918828887218683948) (lf 66526963769417) (lf 66526963769417)) (node (lf 140204444672215) (lf 1130522267685158992) (lf 140204444672215) (lf 140204444672215)))) (node (node (node (lf 2483101701) (lf 17047683264) (lf 8781623031379431981064) (lf 2483101701)) (node (lf 7046897705) (lf 107212987924510) (lf 7046897705) (lf 7046897705)) (node (lf 57729259987013) (lf 112163071557696) (lf 57729259987013) (lf 57729259987013)) (node (lf 1925349) (lf 698140414741495816) (lf 1925349) (lf 1925349))) (node (node (lf 95118293049483) (lf 3391797) (lf 936830091722784788) (lf 95118293049483)) (node (lf 4362444817) (lf 13087014990) (lf 4362444817) (lf 4362444817)) (node (lf 61028331806791) (lf 810733701276532764) (lf 61028331806791) (lf 61028331806791)) (node (lf 1117020816129196200) (lf 1044920335231418382) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 1543675923) (lf 3514795) (lf 936857579513495620) (lf 1543675923)) (node (lf 12819292311) (lf 7379472327789397770256) (lf 12819292311) (lf 12819292311)) (node (lf 134705007206549) (lf 7379481348182792060968) (lf 134705007206549) (lf 134705007206549)) (node (lf 16309182643) (lf 101165472186424) (lf 16309182643) (lf 16309182643))) (node (node (lf 12684861581) (lf 963877532305375248) (lf 12684861581) (lf 12684861581)) (node (lf 12685058205) (lf 136350046027806) (lf 12685058205) (lf 12685058205)) (node (lf 778315) (lf 9150395804158429397038) (lf 778315) (lf 778315)) (node (lf 9372058511608756486326) (lf 1130534362850115672) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 1543577607) (lf 3514795) (lf 7305649320498383061004) (lf 1543577607)) (node (lf 3154485291) (lf 900827139401121836) (lf 3154485291) (lf 3154485291)) (node (lf 57729796874249) (lf 13690847308) (lf 57729796874249) (lf 57729796874249)) (node (lf 7315693637) (lf 1130531058946473992) (lf 7315693637) (lf 7315693637))) (node (node (lf 7527046286980976582794) (lf 3506497) (lf 7674674287159932289060) (lf 7527046286980976582794)) (node (lf 1089971177462849682) (lf 13087244384) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 5436465229) (lf 954848891231698972) (lf 5436465229) (lf 5436465229)) (node (lf 8389501005) (lf 972862741596012564) (lf 8389501005) (lf 8389501005))) (node (node (lf 10182981059645083369476) (lf 3457393) (lf 1108004263508508740) (lf 10182981059645083369476)) (node (lf 11511308769138242388008) (lf 7822239221555506102288) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 65426780905495) (lf 918826688195428392) (lf 65426780905495) (lf 65426780905495)) (node (lf 136905641320629) (lf 1130538758749208632) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 12953313425) (lf 12080021539) (lf 12953313425) (lf 12953313425)) (node (lf 12819292335) (lf 139649252048936) (lf 12819292335) (lf 12819292335)) (node (lf 9224371956932425629850) (lf 98964368785460) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 16712130805) (lf 1130537662727225452) (lf 16712130805) (lf 16712130805)))) (node (node (node (lf 110512261177481) (lf 3195157) (lf 9076861010750892507148) (lf 110512261177481)) (node (lf 95119232770189) (lf 918841538447507508) (lf 95119232770189) (lf 95119232770189)) (node (lf 1044953874766045320) (lf 14228095060) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 7986864231) (lf 828747552983023628) (lf 7986864231) (lf 7986864231))) (node (node (lf 87420906365067) (lf 3293515) (lf 8560226089090658467876) (lf 87420906365067)) (node (lf 134702322573461) (lf 9664315408) (lf 134702322573461) (lf 134702322573461)) (node (lf 114912656949392) (lf 7527082316872943042590) (lf 114912656949392) (lf 114912656949392)) (node (lf 7449927759) (lf 891797948437413910) (lf 7449927759) (lf 7449927759))) (node (node (lf 30238650327059) (lf 3375485) (lf 8707836094666878156880) (lf 30238650327059)) (node (lf 516123) (lf 79173159338000) (lf 516123) (lf 516123)) (node (lf 9076798002144061571270) (lf 9150548923247225389096) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 69827109511223) (lf 138005219033156) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 99517413531813) (lf 14228676692) (lf 99517413531813) (lf 99517413531813)) (node (lf 565315) (lf 105564793733166) (lf 565315) (lf 565315)) (node (lf 1826911) (lf 1117002666804510792) (lf 1826911) (lf 1826911)) (node (lf 16712016057) (lf 7969633025762309292040) (lf 16712016057) (lf 16712016057))))) (node (node (node (node (lf 286739) (lf 14093884496544365527102) (lf 7969885227341442498568) (lf 286739)) (node (lf 126456052433064) (lf 878307490923020316) (lf 126456052433064) (lf 126456052433064)) (node (lf 56630151012359) (lf 139650057355316) (lf 56630151012359) (lf 56630151012359)) (node (lf 1585320401323098192) (lf 136347764326496) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 24740957921293) (lf 3195173) (lf 8560181040999756775438) (lf 24740957921293)) (node (lf 16040452239) (lf 112163272900684) (lf 16040452239) (lf 16040452239)) (node (lf 130306155323595) (lf 6346436651858344083484) (lf 130306155323595) (lf 130306155323595)) (node (lf 108807751456828358694338600) (lf 1130484879860072462) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 79724190736521) (lf 3359067) (lf 9076689898154307928120) (lf 79724190736521)) (node (lf 65424633258007) (lf 9150296708473952649232) (lf 65424633258007) (lf 65424633258007)) (node (lf 48933972254741) (lf 963857189998084126) (lf 48933972254741) (lf 48933972254741)) (node (lf 893009) (lf 1130517866685792292) (lf 893009) (lf 893009))) (node (node (lf 253979) (lf 13087408144) (lf 253979) (lf 253979)) (node (lf 4362575901) (lf 92369580261406) (lf 4362575901) (lf 4362575901)) (node (lf 119311441764553) (lf 963864884029276204) (lf 119311441764553) (lf 119311441764553)) (node (lf 136905775308983) (lf 1130533262801600592) (lf 136905775308983) (lf 136905775308983)))) (node (node (node (lf 4630618117) (lf 3195139) (lf 9076861008551869251592) (lf 4630618117)) (node (lf 12416524453) (lf 810740296400142376) (lf 12416524453) (lf 12416524453)) (node (lf 44535120453641) (lf 12885688384) (lf 44535120453641) (lf 44535120453641)) (node (lf 1990887) (lf 1130504670667014152) (lf 1990887) (lf 1990887))) (node (node (lf 95117487743109) (lf 3424567) (lf 8781587009179482718228) (lf 95117487743109)) (node (lf 532521) (lf 139651063988302) (lf 532521) (lf 532521)) (node (lf 61028197556295) (lf 864776898684125212) (lf 61028197556295) (lf 61028197556295)) (node (lf 7315742795) (lf 1071941932995690510) (lf 7315742795) (lf 7315742795))) (node (node (lf 12013707411) (lf 3228003) (lf 1071965570347876420) (lf 12013707411)) (node (lf 1515577) (lf 9371720687753653223440) (lf 1515577) (lf 1515577)) (node (lf 1098997070630109332) (lf 810740298346299432) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 66528306159669) (lf 936849887965347896) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 8117414155484147122316) (lf 1144021517400522768) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4362592303) (lf 95668786282536) (lf 4362592303) (lf 4362592303)) (node (lf 1810635) (lf 918829989817319470) (lf 1810635) (lf 1810635)) (node (lf 66528440393785) (lf 1130538760896692312) (lf 66528440393785) (lf 66528440393785)))) (node (node (node (lf 4764917767) (lf 3211529) (lf 9076536751577721241612) (lf 4764917767)) (node (lf 15772000427) (lf 963877534184423468) (lf 15772000427) (lf 15772000427)) (node (lf 114912455614601) (lf 136353133035596) (lf 114912455614601) (lf 114912455614601)) (node (lf 6778560549) (lf 1130534357481406472) (lf 6778560549) (lf 6778560549))) (node (node (lf 43431850270727) (lf 3195205) (lf 936838887815807012) (lf 43431850270727)) (node (lf 64325255864357) (lf 139646433460291) (lf 64325255864357) (lf 64325255864357)) (node (lf 6510223439) (lf 1116978477817331740) (lf 6510223439) (lf 6510223439)) (node (lf 68726792233005) (lf 1062934734143586324) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 117110136283283) (lf 3277173) (lf 8707800060372300988486) (lf 117110136283283)) (node (lf 106115288719529) (lf 7822284257551779889168) (lf 106115288719529) (lf 106115288719529)) (node (lf 119311441748167) (lf 9150503887250951602216) (lf 119311441748167) (lf 119311441748167)) (node (lf 136905641074869) (lf 138002668585028) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 12886196380) (lf 12214362166) (lf 12886196380) (lf 12886196380)) (node (lf 17114325167) (lf 105564659515436) (lf 17114325167) (lf 17114325167)) (node (lf 8389402717) (lf 954868679756595264) (lf 8389402717) (lf 8389402717)) (node (lf 16712130793) (lf 1130538762238869612) (lf 16712130793) (lf 16712130793)))) (node (node (node (lf 109962438246537) (lf 3211543) (lf 6789140487533087719438) (lf 109962438246537)) (node (lf 130303739076749) (lf 107214464090164) (lf 130303739076749) (lf 130303739076749)) (node (lf 5302214667) (lf 14362312790) (lf 5302214667) (lf 5302214667)) (node (lf 16040927463) (lf 891797947766325260) (lf 16040927463) (lf 16040927463))) (node (node (lf 783713206245908618) (lf 3490125) (lf 9076734923155465437220) (lf 783713206245908618)) (node (lf 134702591025317) (lf 136349106503696) (lf 134702591025317) (lf 134702591025317)) (node (lf 114912656949392) (lf 9371756724247253647390) (lf 114912656949392) (lf 114912656949392)) (node (lf 69826438094895) (lf 1130522263792844822) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 47832447049751) (lf 3473789) (lf 8707908152260916215888) (lf 47832447049751)) (node (lf 1548459) (lf 86871887822876) (lf 1548459) (lf 1548459)) (node (lf 9076798002144061472918) (lf 1144006672785342504) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 69826975260727) (lf 1130522267014070342) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 125906229469349) (lf 786467) (lf 125906229469349) (lf 125906229469349)) (node (lf 1630403) (lf 116559910174766) (lf 1630403) (lf 1630403)) (node (lf 6510338079) (lf 1117004865827618892) (lf 6510338079) (lf 6510338079)) (node (lf 2056315) (lf 6789140484234552836104) (lf 2056315) (lf 2056315))))) (node (node (node (node (lf 1597573) (lf 17114783935) (lf 9076689871766028861448) (lf 1597573)) (node (lf 1384489) (lf 954870333855924252) (lf 1384489) (lf 1384489)) (node (lf 127008023060679) (lf 12214452278) (lf 127008023060679) (lf 127008023060679)) (node (lf 827427) (lf 130852286586990) (lf 827427) (lf 827427))) (node (node (lf 42333143932933) (lf 3326245) (lf 9002947934765865107470) (lf 42333143932933)) (node (lf 385069) (lf 1117004870861127756) (lf 385069) (lf 385069)) (node (lf 130306960629901) (lf 756690505747988508) (lf 130306960629901) (lf 130306960629901)) (node (lf 136904835899593) (lf 1130493675953225742) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 114908697059465) (lf 3490139) (lf 8781587028970692018232) (lf 114908697059465)) (node (lf 12416639155) (lf 7379454313390888255504) (lf 12416639155) (lf 12416639155)) (node (lf 102762974726248130400632900) (lf 6715389554328785485864) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7986913395) (lf 1130531060825522212) (lf 7986913395) (lf 7986913395))) (node (node (lf 1269899) (lf 878296495001272336) (lf 1269899) (lf 1269899)) (node (lf 8389107765) (lf 100066161770526) (lf 8389107765) (lf 8389107765)) (node (lf 119311374647496) (lf 9371900847131911159852) (lf 119311374647496) (lf 119311374647496)) (node (lf 140204310323415) (lf 1130537660848177232) (lf 140204310323415) (lf 140204310323415)))) (node (node (node (lf 9463472261) (lf 3285391) (lf 6051198665889813790732) (lf 9463472261)) (node (lf 15637881001) (lf 918841537642201128) (lf 15637881001) (lf 15637881001)) (node (lf 48933703852101) (lf 112163608428616) (lf 48933703852101) (lf 48933703852101)) (node (lf 1990851) (lf 1130512367248523272) (lf 1990851) (lf 1990851))) (node (node (lf 112711552868493) (lf 3309881) (lf 7674584207470803320854) (lf 112711552868493)) (node (lf 1466419) (lf 116556554731587) (lf 1466419) (lf 1466419)) (node (lf 52232104501263) (lf 918820092333621276) (lf 52232104501263) (lf 52232104501263)) (node (lf 16040943819) (lf 738675560972320788) (lf 16040943819) (lf 16040943819))) (node (node (lf 14161436819) (lf 3178857) (lf 1044949469739221060) (lf 14161436819)) (node (lf 35737953558569) (lf 783705508321542160) (lf 35737953558569) (lf 35737953558569)) (node (lf 48934106587207) (lf 7527172394363048755240) (lf 48934106587207) (lf 48934106587207)) (node (lf 68727597867061) (lf 1044936279022436408) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10551960982613777399822) (lf 13087522846) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8523341879) (lf 109962437656616) (lf 8523341879) (lf 8523341879)) (node (lf 1827019) (lf 963865984212058158) (lf 1827019) (lf 1827019)) (node (lf 66528306077785) (lf 1130534363923857512) (lf 66528306077785) (lf 66528306077785)))) (node (node (node (lf 9740205138888510980100) (lf 3326217) (lf 8560181039900245147660) (lf 9740205138888510980100)) (node (lf 1053937981860438154) (lf 107214061289518) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 128107668971721) (lf 14362001486) (lf 128107668971721) (lf 128107668971721)) (node (lf 16443613413) (lf 1130538755527983112) (lf 16443613413) (lf 16443613413))) (node (node (lf 25840603750411) (lf 3342661) (lf 7674737337554715590692) (lf 25840603750411)) (node (lf 93091568025198314593337380) (lf 92368640737296) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6510223437) (lf 774706002561171486) (lf 6510223437) (lf 6510223437)) (node (lf 130307833233580) (lf 1098963531162615828) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 117110136283269) (lf 3252619) (lf 8560262136579375169606) (lf 117110136283269)) (node (lf 136902151184565) (lf 9150485859658302554128) (lf 136902151184565) (lf 136902151184565)) (node (lf 122610110881943) (lf 92365419823144) (lf 122610110881943) (lf 122610110881943)) (node (lf 1117027414004367540) (lf 138004279394372) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 352291) (lf 13423370312) (lf 352291) (lf 352291)) (node (lf 4362575929) (lf 116559775957036) (lf 4362575929) (lf 4362575929)) (node (lf 6241820701) (lf 963875879816708160) (lf 6241820701) (lf 6241820701)) (node (lf 136905775456441) (lf 1130538762373087342) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 5033287691) (lf 3391773) (lf 7969732108252646506510) (lf 5033287691)) (node (lf 1062944631225090188) (lf 107215269249088) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 15772246155) (lf 17046683744) (lf 15772246155) (lf 15772246155)) (node (lf 16577847527) (lf 972862741059141644) (lf 16577847527) (lf 16577847527))) (node (node (lf 95668115988618) (lf 3342675) (lf 8781695104366632828964) (lf 95668115988618)) (node (lf 134702859460757) (lf 6346382602065745772560) (lf 134702859460757) (lf 134702859460757)) (node (lf 16309199059) (lf 819742001921966110) (lf 16309199059) (lf 16309199059)) (node (lf 131407344877742) (lf 1071941933532561430) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 10256777044238822162438) (lf 3383707) (lf 8781713142954398154832) (lf 10256777044238822162438)) (node (lf 1564827) (lf 98966515908636) (lf 1564827) (lf 1564827)) (node (lf 48934106603593) (lf 7822230229749414133804) (lf 48934106603593) (lf 48934106603593)) (node (lf 113039213253971786519593014) (lf 1130533262130511942) (lf 113039213253971786519593014) (lf 113039213253971786519593014))) (node (node (lf 125905692565637) (lf 16643981379) (lf 125905692565637) (lf 125905692565637)) (node (lf 55531042086981) (lf 11677958190) (lf 55531042086981) (lf 55531042086981)) (node (lf 8523604047) (lf 116554675683406) (lf 8523604047) (lf 8523604047)) (node (lf 1007723) (lf 828737102790721544) (lf 1007723) (lf 1007723)))))) (node (node (node (node (node (lf 155653) (lf 14020088513050675347516) (lf 8707691939896383438856) (lf 155653)) (node (lf 1026919682362613892) (lf 17046683683) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 97926681115941660810297348) (lf 112162266251316) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 17114587295) (lf 1144031961552699470) (lf 17114587295) (lf 17114587295))) (node (node (lf 13624270987) (lf 3359007) (lf 7674674275065304383502) (lf 13624270987)) (node (lf 7449468943) (lf 1144021520621748288) (lf 7449468943) (lf 7449468943)) (node (lf 59928820162629) (lf 6420178592157042720796) (lf 59928820162629) (lf 59928820162629)) (node (lf 1892551) (lf 1130533258238197772) (lf 1892551) (lf 1892551))) (node (node (lf 44531361898505) (lf 3359063) (lf 891813885987291192) (lf 44531361898505)) (node (lf 9002839869819446395028) (lf 702640715028725776) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 8929188018558074372242) (lf 9371864810638310735902) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7449976913) (lf 891802890870751259) (lf 7449976913) (lf 7449976913))) (node (node (lf 118209782210711) (lf 3539327) (lf 8781695132953935151192) (lf 118209782210711)) (node (lf 1400987) (lf 10469621788) (lf 1400987) (lf 1400987)) (node (lf 53332287332425) (lf 864785692898099244) (lf 53332287332425) (lf 53332287332425)) (node (lf 136905775538391) (lf 1107994370387132486) (lf 136905775538391) (lf 136905775538391)))) (node (node (node (lf 1089541) (lf 17047683264) (lf 9076734907762302648328) (lf 1089541)) (node (lf 57728185999397) (lf 878307491057238046) (lf 57728185999397) (lf 57728185999397)) (node (lf 1646665) (lf 12214829110) (lf 1646665) (lf 1646665)) (node (lf 548899) (lf 698136016694919176) (lf 548899) (lf 548899))) (node (node (lf 86321394720907) (lf 3211569) (lf 9076536755975767752724) (lf 86321394720907)) (node (lf 4362444841) (lf 117653516173347) (lf 4362444841) (lf 4362444841)) (node (lf 1062970472097464460) (lf 774704906136551452) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1117020816129425576) (lf 936833944174329870) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 14026940553) (lf 3440993) (lf 8781695115361749106744) (lf 14026940553)) (node (lf 12282388631) (lf 6641602564839673528336) (lf 12282388631) (lf 12282388631)) (node (lf 134705007239381) (lf 774711501327269928) (lf 134705007239381) (lf 134705007239381)) (node (lf 16443662515) (lf 1098968479434702884) (lf 16443662515) (lf 16443662515))) (node (node (lf 10537312397) (lf 918841536031588368) (lf 10537312397) (lf 10537312397)) (node (lf 12953559213) (lf 116558836432926) (lf 12953559213) (lf 12953559213)) (node (lf 761939) (lf 1144008871808827436) (lf 761939) (lf 761939)) (node (lf 9372063017957968232630) (lf 1062968269717995608) (lf 9372063017957968232630) (lf 9372063017957968232630)))) (node (node (node (lf 11074183301) (lf 3416479) (lf 7969669056758351577100) (lf 11074183301)) (node (lf 128105521160329) (lf 1116999921246863400) (lf 128105521160329) (lf 128105521160329)) (node (lf 57729259970569) (lf 136352864600136) (lf 57729259970569) (lf 57729259970569)) (node (lf 7047258181) (lf 972852294557827080) (lf 7047258181) (lf 7047258181))) (node (node (lf 6346382602072256233604) (lf 3375425) (lf 7969885235038023893014) (lf 6346382602072256233604)) (node (lf 12282388627) (lf 117656066375747) (lf 12282388627) (lf 12282388627)) (node (lf 100949364644900102929432590) (lf 963856087936253980) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7315742765) (lf 891797948303196180) (lf 7315742765) (lf 7315742765))) (node (node (lf 46732801122323) (lf 3285391) (lf 1044953867785797700) (lf 46732801122323)) (node (lf 11511056563710617616424) (lf 810727106085814288) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 65426781003847) (lf 9150485872852442087464) (lf 65426781003847) (lf 65426781003847)) (node (lf 68727329169461) (lf 1130534360702631992) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 8191210140077751713934) (lf 11677319203) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953575599) (lf 11275075624) (lf 12953575599) (lf 12953575599)) (node (lf 1728667) (lf 918833288352202804) (lf 1728667) (lf 1728667)) (node (lf 13872496543863466033208) (lf 1071986464089030764) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 92918464454789) (lf 3211535) (lf 9002947933666353479692) (lf 92918464454789)) (node (lf 4094009357) (lf 1144021519413788718) (lf 4094009357) (lf 4094009357)) (node (lf 972891882211819656) (lf 117661971955796) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 7449944167) (lf 1130485979237498892) (lf 7449944167) (lf 7449944167))) (node (node (lf 81605370723237347941498886) (lf 3293511) (lf 9002902910864219226148) (lf 81605370723237347941498886)) (node (lf 134702591025331) (lf 105562780467216) (lf 134702591025331) (lf 134702591025331)) (node (lf 6510223377) (lf 783713201815928862) (lf 6510223377) (lf 6510223377)) (node (lf 1957999) (lf 1130504671606538262) (lf 1957999) (lf 1957999))) (node (node (lf 7822230220957683957892) (lf 3449251) (lf 9076843028238220197958) (lf 7822230220957683957892)) (node (lf 1116998273120764072) (lf 9150503874056812068880) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 118211661586583) (lf 954855488301465640) (lf 118211661586583) (lf 118211661586583)) (node (lf 69827109511283) (lf 134150821412932) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 88255274414894044227608610) (lf 639043) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1581245) (lf 139649520484396) (lf 1581245) (lf 1581245)) (node (lf 14832803997) (lf 109959484915784) (lf 14832803997) (lf 14832803997)) (node (lf 136905641238713) (lf 7674476113383164837896) (lf 136905641238713) (lf 136905641238713))))) (node (node (node (node (lf 548871) (lf 2089087) (lf 1044909887320522760) (lf 548871)) (node (lf 15503646889) (lf 878294296783290396) (lf 15503646889) (lf 15503646889)) (node (lf 56630151028807) (lf 12080382004) (lf 56630151028807) (lf 56630151028807)) (node (lf 1585320401457348696) (lf 116556554829908) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 24740957888523) (lf 3490079) (lf 1071934784022282254) (lf 24740957888523)) (node (lf 131403384971407) (lf 954873085252239432) (lf 131403384971407) (lf 131403384971407)) (node (lf 100344827939109294114947140) (lf 9150296715071022415900) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8121032777) (lf 1130537656284774412) (lf 8121032777) (lf 8121032777))) (node (node (lf 5435957261) (lf 3277145) (lf 7674737348549831868472) (lf 5435957261)) (node (lf 65424767508531) (lf 7379409277394614468624) (lf 65424767508531) (lf 65424767508531)) (node (lf 64327135158293) (lf 1144001175227056158) (lf 64327135158293) (lf 64327135158293)) (node (lf 909393) (lf 936838887815544859) (lf 909393) (lf 909393))) (node (node (lf 117659959279767) (lf 139651063988259) (lf 9076861061328427384936) (lf 117659959279767)) (node (lf 1548349) (lf 136349911810076) (lf 1548349) (lf 1548349)) (node (lf 12691900403601495457864) (lf 918828888426643500) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 140204444672183) (lf 1044949473161969744) (lf 140204444672183) (lf 140204444672183)))) (node (node (node (lf 4630585349) (lf 2031808) (lf 9002983960264349253640) (lf 4630585349)) (node (lf 7046766601) (lf 1144021518340046878) (lf 7046766601) (lf 7046766601)) (node (lf 40136939708425) (lf 12885540928) (lf 40136939708425) (lf 40136939708425)) (node (lf 1990885) (lf 738675560167014408) (lf 1990885) (lf 1990885))) (node (node (lf 112710479093899) (lf 3424565) (lf 8560181044298291658772) (lf 112710479093899)) (node (lf 532525) (lf 136352529055822) (lf 532525) (lf 532525)) (node (lf 44535523106831) (lf 810733703155580956) (lf 44535523106831) (lf 44535523106831)) (node (lf 1117020815994978472) (lf 1130531059349127182) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 5570207763) (lf 3539297) (lf 972886377069330500) (lf 5570207763)) (node (lf 16577454263) (lf 7527046280379342618640) (lf 16577454263) (lf 16577454263)) (node (lf 1098999269854716114) (lf 7379508369780556333096) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 9224480056519836713138) (lf 138001057873976) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14832345229) (lf 107212048171024) (lf 14832345229) (lf 14832345229)) (node (lf 12684992669) (lf 10604216350) (lf 12684992669) (lf 12684992669)) (node (lf 104576584825608356753915930) (lf 7822284274044454305838) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 2039929) (lf 1098997066737025112) (lf 2039929) (lf 2039929)))) (node (node (node (lf 4764803079) (lf 3547567) (lf 7674584201973245181964) (lf 4764803079)) (node (lf 90068884478223274941366282) (lf 918841537910636588) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 57730333745161) (lf 116561923440716) (lf 57730333745161) (lf 57730333745161)) (node (lf 7315693605) (lf 1062934733338279944) (lf 7315693605) (lf 7315693605))) (node (node (lf 7527046286980775231620) (lf 3522881) (lf 8560118002699601379364) (lf 7527046286980775231620)) (node (lf 1482805) (lf 139651063988320) (lf 1482805) (lf 1482805)) (node (lf 44535523155985) (lf 9371900838335818137628) (lf 44535523155985) (lf 44535523155985)) (node (lf 8389500973) (lf 1130522263658627092) (lf 8389500973) (lf 8389500973))) (node (node (lf 10182981059645553156100) (lf 3482023) (lf 1108015258624950340) (lf 10182981059645553156100)) (node (lf 106115288719541) (lf 819734305340571664) (lf 106115288719541) (lf 106115288719541)) (node (lf 103367511432038939215151174) (lf 7822338313941447966760) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 134706483601589) (lf 108862053597252) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 12953297041) (lf 12080144436) (lf 12953297041) (lf 12953297041)) (node (lf 12819292319) (lf 95669054717996) (lf 12819292319) (lf 12819292319)) (node (lf 1810525) (lf 1144013269855109172) (lf 1810525) (lf 1810525)) (node (lf 136905775554793) (lf 1108015258624950299) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 92368641532036) (lf 3277077) (lf 6051198666989325418510) (lf 92368641532036)) (node (lf 130303739125925) (lf 107214463942708) (lf 130303739125925) (lf 130303739125925)) (node (lf 1663051) (lf 139652204838996) (lf 1663051) (lf 1663051)) (node (lf 7449927751) (lf 1130504670935449612) (lf 7449927751) (lf 7449927751))) (node (node (lf 96216999387275) (lf 3375437) (lf 8707800041680603316260) (lf 96216999387275)) (node (lf 103916265447589) (lf 116557896908816) (lf 103916265447589) (lf 103916265447589)) (node (lf 114912656949392) (lf 7896017198347805163550) (lf 114912656949392) (lf 114912656949392)) (node (lf 8523735119) (lf 936833944711200790) (lf 8523735119) (lf 8523735119))) (node (node (lf 47830836371475) (lf 3391869) (lf 8781623070961850581072) (lf 47830836371475)) (node (lf 94905178124558540946620442) (lf 1143993478645661712) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 8191327264458147414166) (lf 963862687556223016) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 66528440279127) (lf 936857584546742342) (lf 66528440279127) (lf 66528440279127))) (node (node (lf 95119098552453) (lf 14362001443) (lf 95119098552453) (lf 95119098552453)) (node (lf 581699) (lf 109962840309806) (lf 581699) (lf 581699)) (node (lf 6510338135) (lf 1117002667073142856) (lf 6510338135) (lf 6510338135)) (node (lf 16711884985) (lf 7674512142180183867400) (lf 16711884985) (lf 16711884985))))) (node (node (node (node (lf 77978150488493595035746308) (lf 115457101795695841518534718) (lf 8560181037701221892104) (lf 77978150488493595035746308)) (node (lf 15436464296) (lf 900827138327379996) (lf 15436464296) (lf 15436464296)) (node (lf 98530627489893313900199942) (lf 105565330604086) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 843877) (lf 85221547401228) (lf 843877) (lf 843877))) (node (node (lf 42333143965709) (lf 3227941) (lf 7969930266636251168782) (lf 42333143965709)) (node (lf 1071961176664260750) (lf 954875284275494988) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 114912724082829) (lf 6641584557038233780252) (lf 114912724082829) (lf 114912724082829)) (node (lf 136904835915977) (lf 698140415144149006) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 9731956877) (lf 3391835) (lf 7969930289725995352120) (lf 9731956877)) (node (lf 11437260579666835947542) (lf 711647914283483152) (lf 11437260579666835947542) (lf 11437260579666835947542)) (node (lf 64327403610133) (lf 1116979577328959518) (lf 64327403610133) (lf 64327403610133)) (node (lf 860241) (lf 972867689868099620) (lf 860241) (lf 860241))) (node (node (lf 1286299) (lf 878287698908119056) (lf 1286299) (lf 1286299)) (node (lf 8389140541) (lf 94568603549726) (lf 8389140541) (lf 8389140541)) (node (lf 136903762043093) (lf 94566322126892) (lf 136903762043093) (lf 136903762043093)) (node (lf 140204310421719) (lf 1071971070926241872) (lf 140204310421719) (lf 140204310421719)))) (node (node (node (lf 2483200005) (lf 3219847) (lf 6051171644292049518604) (lf 2483200005)) (node (lf 11342749833) (lf 878307491728326696) (lf 11342749833) (lf 11342749833)) (node (lf 57730333745223) (lf 136352327729216) (lf 57730333745223) (lf 57730333745223)) (node (lf 1892547) (lf 85221278515208) (lf 1892547) (lf 1892547))) (node (node (lf 112709673787525) (lf 3522871) (lf 9076861015148939018260) (lf 112709673787525)) (node (lf 335889) (lf 963886881576763476) (lf 335889) (lf 335889)) (node (lf 43435743043599) (lf 7527172387765978988572) (lf 43435743043599) (lf 43435743043599)) (node (lf 16040960235) (lf 1130534357884059662) (lf 16040960235) (lf 16040960235))) (node (node (lf 14161191059) (lf 3309923) (lf 1098987168514752580) (lf 14161191059)) (node (lf 35737953558581) (lf 7084333429808762830864) (lf 35737953558581) (lf 35737953558581)) (node (lf 1098999269653364884) (lf 9150395800859894513704) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 68727329415253) (lf 1130517868027969592) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1302559) (lf 10469531676) (lf 1302559) (lf 1302559)) (node (lf 4362592287) (lf 98967321215016) (lf 4362592287) (lf 4362592287)) (node (lf 2056413) (lf 963865983540903982) (lf 2056413) (lf 2056413)) (node (lf 66528440295513) (lf 1062977065811017832) (lf 66528440295513) (lf 66528440295513)))) (node (node (node (lf 1122313) (lf 3227913) (lf 7674674273965792755724) (lf 1122313)) (node (lf 11745452171) (lf 107213927219244) (lf 11745452171) (lf 11745452171)) (node (lf 128107668906183) (lf 13691224140) (lf 128107668906183) (lf 128107668906183)) (node (lf 15906709733) (lf 1098963530357309448) (lf 15906709733) (lf 15906709733))) (node (node (lf 25840603766799) (lf 3227973) (lf 972867685371641892) (lf 25840603766799)) (node (lf 64325255864341) (lf 139651063988348) (lf 64325255864341) (lf 64325255864341)) (node (lf 53331750412305) (lf 6346436652957855711262) (lf 53331750412305) (lf 53331750412305)) (node (lf 130307900154029) (lf 1130533258775068692) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 99516339626117) (lf 3309941) (lf 8781587036667273412678) (lf 99516339626117)) (node (lf 136902151184567) (lf 864770301614358544) (lf 136902151184567) (lf 136902151184567)) (node (lf 135804250415315) (lf 918826691282436136) (lf 135804250415315) (lf 135804250415315)) (node (lf 134705544077493) (lf 118757658394692) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 12886196368) (lf 13087719478) (lf 12886196368) (lf 12886196368)) (node (lf 17114325151) (lf 109962706092076) (lf 17114325151) (lf 17114325151)) (node (lf 6510321693) (lf 105561438404672) (lf 6510321693) (lf 6510321693)) (node (lf 16712130777) (lf 1099009161364930670) (lf 16712130777) (lf 16712130777)))) (node (node (node (lf 1138699) (lf 3277079) (lf 738668408778031118) (lf 1138699)) (node (lf 130304812884109) (lf 1116999922052169780) (lf 130304812884109) (lf 130304812884109)) (node (lf 99740291179273090748661770) (lf 139652339056726) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16577798375) (lf 1130512367516958732) (lf 16577798375) (lf 16577798375))) (node (node (lf 86871083442314) (lf 3359055) (lf 8560262117887677497380) (lf 86871083442314)) (node (lf 134702591025301) (lf 9664692240) (lf 134702591025301) (lf 134702591025301)) (node (lf 5839167571) (lf 7527091324072197799966) (lf 5839167571) (lf 5839167571)) (node (lf 140203773485231) (lf 1044920335768289302) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10256632915856606773254) (lf 3506557) (lf 8781695128555888640080) (lf 10256632915856606773254)) (node (lf 1548443) (lf 92369446043676) (lf 1548443) (lf 1548443)) (node (lf 9076798001593970114710) (lf 1116985074887098408) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 65428660084791) (lf 1044943975603830854) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 125905424130181) (lf 786499) (lf 125905424130181) (lf 125905424130181)) (node (lf 1663171) (lf 117659421818926) (lf 1663171) (lf 1663171)) (node (lf 6376054863) (lf 954875277631717452) (lf 6376054863) (lf 6376054863)) (node (lf 1024123) (lf 7674584199774221926408) (lf 1024123) (lf 1024123))))) (node (node (node (node (lf 1204363) (lf 17114718431) (lf 7969930263337716285448) (lf 1204363)) (node (lf 3825541157) (lf 1116999920441557020) (lf 3825541157) (lf 3825541157)) (node (lf 117661167575234) (lf 116560447045686) (lf 117661167575234) (lf 117661167575234)) (node (lf 942183) (lf 138005084799003) (lf 942183) (lf 942183))) (node (node (lf 42334217805837) (lf 3457321) (lf 9076861011850404134926) (lf 42334217805837)) (node (lf 385065) (lf 112163273277516) (lf 385065) (lf 385065)) (node (lf 1062970472298815690) (lf 9150341751067296202780) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 136904835899561) (lf 828747553117241358) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 14026940559) (lf 3539291) (lf 9002947957855609290808) (lf 14026940559)) (node (lf 12819308727) (lf 7527028265980833103888) (lf 12819308727) (lf 12819308727)) (node (lf 102762974726248130400632852) (lf 7379472340983537303592) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7852679251) (lf 1062939682415673380) (lf 7852679251) (lf 7852679251))) (node (node (lf 1286173) (lf 878297594512916496) (lf 1286173) (lf 1286173)) (node (lf 4094009373) (lf 105563719991326) (lf 4094009373) (lf 4094009373)) (node (lf 136354006221012) (lf 1116987273641721900) (lf 136354006221012) (lf 136354006221012)) (node (lf 140204310323383) (lf 1107999867945271376) (lf 140204310323383) (lf 140204310323383)))) (node (node (node (lf 10000343173) (lf 3293443) (lf 666609715228344332) (lf 10000343173)) (node (lf 15637749897) (lf 107213658636328) (lf 15637749897) (lf 15637749897)) (node (lf 57729796874309) (lf 13422411848) (lf 57729796874309) (lf 57729796874309)) (node (lf 1089999768121016514) (lf 936833943771676680) (lf 1089999768121016514) (lf 1089999768121016514))) (node (node (lf 95118293049477) (lf 3359035) (lf 8560027923010472411158) (lf 95118293049477)) (node (lf 3691421747) (lf 116561319788628) (lf 3691421747) (lf 3691421747)) (node (lf 61028197523471) (lf 9150503880653881835548) (lf 61028197523471) (lf 61028197523471)) (node (lf 9224444023324234301610) (lf 1130493676355878932) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 7748434236364146507923) (lf 3211625) (lf 1062963868517138500) (lf 7748434236364146507923)) (node (lf 66524816023607) (lf 9371729694952907980816) (lf 66524816023607) (lf 66524816023607)) (node (lf 48934106587159) (lf 900812289685913640) (lf 48934106587159) (lf 48934106587159)) (node (lf 66528306044981) (lf 1130531062167699512) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 86441664369572064459407374) (lf 11274616867) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4228243487) (lf 112161460944936) (lf 4228243487) (lf 4228243487)) (node (lf 2056415) (lf 963865986091106350) (lf 2056415) (lf 2056415)) (node (lf 66528306077753) (lf 1099005862830047336) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 79791760605864921497911300) (lf 3178765) (lf 8707754992490189996044) (lf 79791760605864921497911300)) (node (lf 1417261) (lf 954870335063883822) (lf 1417261) (lf 1417261)) (node (lf 119311039013001) (lf 786510) (lf 119311039013001) (lf 119311039013001)) (node (lf 15906676901) (lf 698136016963354636) (lf 15906676901) (lf 15906676901))) (node (node (lf 43432789794827) (lf 3162439) (lf 7969885242734605287460) (lf 43432789794827)) (node (lf 93091568025198314593337364) (lf 94567664025616) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 53331750395921) (lf 7822194193255813709854) (lf 53331750395921) (lf 53331750395921)) (node (lf 1067481769849749676) (lf 1130537656821645332) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 810733704834072708) (lf 3277175) (lf 8707836089169320017990) (lf 810733704834072708)) (node (lf 136901614280873) (lf 900799098633388048) (lf 136901614280873) (lf 136901614280873)) (node (lf 135804250415303) (lf 1116985074618318888) (lf 135804250415303) (lf 135804250415303)) (node (lf 9150688575524852891828) (lf 129752774836292) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 417827) (lf 13690830883) (lf 417827) (lf 417827)) (node (lf 1441187619047702584) (lf 117659287601196) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 8389369933) (lf 918844280381472840) (lf 8389369933) (lf 8389369933)) (node (lf 16712114409) (lf 1108019659154571380) (lf 16712114409) (lf 16712114409)))) (node (node (node (lf 9597722763) (lf 3440925) (lf 8560027918612425900046) (lf 9597722763)) (node (lf 1062952877763674252) (lf 954868679756505152) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1053954476615417994) (lf 16644014200) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16040911047) (lf 1130522263121756172) (lf 16040911047) (lf 16040911047))) (node (node (lf 1187857) (lf 3375445) (lf 9003056033251550101540) (lf 1187857)) (node (lf 134702322458773) (lf 6641530507245635469328) (lf 134702322458773) (lf 134702322458773)) (node (lf 14295916691) (lf 864777995108745246) (lf 14295916691) (lf 14295916691)) (node (lf 139654017663150) (lf 828752501791981604) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 10256777044239291965446) (lf 3408255) (lf 9003074071839315427408) (lf 10256777044239291965446)) (node (lf 2056383) (lf 100066027552796) (lf 2056383) (lf 2056383)) (node (lf 66526426882133) (lf 810742499248603180) (lf 66526426882133) (lf 66526426882133)) (node (lf 113039213253971786519461942) (lf 1071965573368102982) (lf 113039213253971786519461942) (lf 113039213253971786519461942))) (node (node (lf 125906229436549) (lf 16644595832) (lf 125906229436549) (lf 125906229436549)) (node (lf 46734412128261) (lf 139649654702126) (lf 46734412128261) (lf 46734412128261)) (node (lf 6375989279) (lf 116556554731598) (lf 6375989279) (lf 6375989279)) (node (lf 2089211) (lf 7305739390291907379208) (lf 2089211) (lf 2089211)))))) (node (node (node (node (node (lf 548869) (lf 14020088513050675216444) (lf 891787497708224520) (lf 548869)) (node (lf 1026919682631049348) (lf 17046683715) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 97926681115943859833552900) (lf 12080234548) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 53332555800657) (lf 136347764326478) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 7453250302387237781643) (lf 3408159) (lf 936826793187901454) (lf 7453250302387237781643)) (node (lf 11142328850567594852366) (lf 918844280247222307) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 44535388872717) (lf 6641539521041959993372) (lf 44535388872717) (lf 44535388872717)) (node (lf 1908841) (lf 1071941932861472780) (lf 1908841) (lf 1908841))) (node (node (lf 5435957263) (lf 3424599) (lf 936849882932084792) (lf 5435957263)) (node (lf 9002857884217955877012) (lf 6346391609265000529936) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1744981) (lf 963857187447881758) (lf 1744981) (lf 1744981)) (node (lf 909421) (lf 891802896575283236) (lf 909421) (lf 909421))) (node (node (lf 100066162565266) (lf 13086867491) (lf 9003056061838852423768) (lf 100066162565266)) (node (lf 2056363) (lf 116558702215196) (lf 2056363) (lf 2056363)) (node (lf 66526963769429) (lf 7527172396562072010796) (lf 66526963769429) (lf 66526963769429)) (node (lf 136905775538359) (lf 1130538759688732742) (lf 136905775538359) (lf 136905775538359)))) (node (node (node (lf 872488965) (lf 17047683264) (lf 8560262102494514708488) (lf 872488965)) (node (lf 57727112224777) (lf 107212987547678) (lf 57727112224777) (lf 57727112224777)) (node (lf 44535120453701) (lf 139650191573046) (lf 44535120453701) (lf 44535120453701)) (node (lf 106994141370981130044981282) (lf 698139315229851656) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 95117487743115) (lf 3244337) (lf 7674674278363839266836) (lf 95117487743115)) (node (lf 3020234769) (lf 117653516173379) (lf 3020234769) (lf 3020234769)) (node (lf 1062970472298815628) (lf 6715425576528734748700) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 1049465172316979368) (lf 1130517865209397262) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 936828446616682632) (lf 3473761) (lf 9003074058645175894072) (lf 936828446616682632)) (node (lf 16577388723) (lf 6715389541134645952528) (lf 16577388723) (lf 16577388723)) (node (lf 121510599237781) (lf 774711503206318120) (lf 121510599237781) (lf 121510599237781)) (node (lf 16577880275) (lf 1130537657895387172) (lf 16577880275) (lf 16577880275))) (node (node (lf 12684861589) (lf 107212048023568) (lf 12684861589) (lf 12684861589)) (node (lf 12953559197) (lf 117658348077086) (lf 12953559197) (lf 12953559197)) (node (lf 761931) (lf 7527082325669036064814) (lf 761931) (lf 761931)) (node (lf 9150697582724241866934) (lf 1130533263338471512) (lf 9150697582724241866934) (lf 9150697582724241866934)))) (node (node (node (lf 738671712145571973) (lf 3449251) (lf 6789140486433576091660) (lf 738671712145571973)) (node (lf 1044936279962452104) (lf 107213659013160) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 57730333810761) (lf 13422788680) (lf 57730333810761) (lf 57730333810761)) (node (lf 7047258149) (lf 1130522262853320712) (lf 7047258149) (lf 7047258149))) (node (node (lf 7526974222789667537028) (lf 3408193) (lf 7969930271034297679894) (lf 7526974222789667537028)) (node (lf 16308953267) (lf 117660831416406) (lf 16308953267) (lf 16308953267)) (node (lf 1712209) (lf 85770229104668) (lf 1712209) (lf 1712209)) (node (lf 68726792478797) (lf 936833944576983060) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 29139004465157) (lf 3375473) (lf 1071975465952673860) (lf 29139004465157)) (node (lf 11511308765289750364200) (lf 7527091316375616405520) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 47834326425623) (lf 900812292772921384) (lf 47834326425623) (lf 47834326425623)) (node (lf 112434528969722038816768052) (lf 1130537659237564472) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 10671595665) (lf 11677491246) (lf 10671595665) (lf 10671595665)) (node (lf 12953575583) (lf 136350717116456) (lf 12953575583) (lf 12953575583)) (node (lf 2056395) (lf 954862083492184116) (lf 2056395) (lf 2056395)) (node (lf 13872496543862660726840) (lf 1130534364192292972) (lf 13872496543862660726840) (lf 13872496543862660726840)))) (node (node (node (lf 110510650499205) (lf 3244303) (lf 9076734909961325903884) (lf 110510650499205)) (node (lf 7315234829) (lf 878307492533633076) (lf 7315234829) (lf 7315234829)) (node (lf 1044949476249747592) (lf 14227865684) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 7986815079) (lf 738675560435449868) (lf 7986815079) (lf 7986815079))) (node (node (lf 81605370723245044590043146) (lf 3342663) (lf 9076689887159191650340) (lf 81605370723245044590043146)) (node (lf 99517816152213) (lf 109960827043856) (lf 99517816152213) (lf 99517816152213)) (node (lf 114912724066449) (lf 7895990176750040891422) (lf 114912724066449) (lf 114912724066449)) (node (lf 8523735147) (lf 85222218039318) (lf 8523735147) (lf 8523735147))) (node (node (lf 954862087519248516) (lf 3187075) (lf 9076861042636729712710) (lf 954862087519248516)) (node (lf 516157) (lf 918813497142902800) (lf 516157) (lf 516157)) (node (lf 135804653068487) (lf 9371900844932887904296) (lf 135804653068487) (lf 135804653068487)) (node (lf 66528440377431) (lf 138005084799044) (lf 66528440377431) (lf 66528440377431))) (node (node (lf 88255274378863047984037892) (lf 1597518) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1581241) (lf 98967723868206) (lf 1581241) (lf 1581241)) (node (lf 14832738461) (lf 7896161336625625464904) (lf 14832738461) (lf 14832738461)) (node (lf 136905641107641) (lf 7969624018563054534664) (lf 136905641107641) (lf 136905641107641))))) (node (node (node (node (lf 155659) (lf 14093884496544902529118) (lf 1062924286098440200) (lf 155659)) (node (lf 15503646895) (lf 878296495806578716) (lf 15503646895) (lf 15503646895)) (node (lf 56630687948871) (lf 136351522422836) (lf 56630687948871) (lf 56630687948871)) (node (lf 1585320401457348688) (lf 1144030862041153620) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 42333143932939) (lf 3522847) (lf 7674737325460087685134) (lf 42333143932939)) (node (lf 12819226767) (lf 109964250021960) (lf 12819226767) (lf 12819226767)) (node (lf 100344237589254090412032012) (lf 711654511353249820) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 8121032745) (lf 1107970729880502284) (lf 8121032745) (lf 8121032745))) (node (node (lf 5435957257) (lf 3293529) (lf 7969885253729721565240) (lf 5435957257)) (node (lf 65425170178103) (lf 711647911196475408) (lf 65425170178103) (lf 65425170178103)) (node (lf 51133264076869) (lf 963857188119035934) (lf 51133264076869) (lf 51133264076869)) (node (lf 7315726417) (lf 936838892849070116) (lf 7315726417) (lf 7315726417))) (node (node (lf 1269787) (lf 9663963152) (lf 9076870070726705397868) (lf 1269787)) (node (lf 4362575925) (lf 10469998620) (lf 4362575925) (lf 4362575925)) (node (lf 12691900407449987498056) (lf 9150503889449974857772) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 136905775440087) (lf 1130531063778312272) (lf 136905775440087) (lf 136905775440087)))) (node (node (node (lf 1409392645) (lf 3162371) (lf 9076770936559321677832) (lf 1409392645)) (node (lf 57728185999369) (lf 878296496611885096) (lf 57728185999369) (lf 57728185999369)) (node (lf 48933703852103) (lf 116561118134336) (lf 48933703852103) (lf 48933703852103)) (node (lf 1876163) (lf 1130493675550572552) (lf 1876163) (lf 1876163))) (node (node (lf 112711552835723) (lf 3473717) (lf 9076689878363098628116) (lf 112711552835723)) (node (lf 368657) (lf 8322138179) (lf 368657) (lf 368657)) (node (lf 52232238784527) (lf 7084369465202851627036) (lf 52232238784527) (lf 52232238784527)) (node (lf 1925227) (lf 1062934733740933134) (lf 1925227) (lf 1925227))) (node (node (lf 3422740499) (lf 3162467) (lf 1044943972181000260) (lf 3422740499)) (node (lf 16577388695) (lf 774698305979777040) (lf 16577388695) (lf 16577388695)) (node (lf 990910679573217428) (lf 7527082322370501181480) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 2007157) (lf 891813891691561016) (lf 2007157) (lf 2007157))) (node (node (lf 103914386137229) (lf 1116999919636250640) (lf 103914386137229) (lf 103914386137229)) (node (lf 864795044384964764) (lf 139648580960286) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 1827037) (lf 864786792409727022) (lf 1827037) (lf 1827037)) (node (lf 66528440393833) (lf 1130537661385048152) (lf 66528440393833) (lf 66528440393833)))) (node (node (node (lf 1543626759) (lf 3383707) (lf 7969732107153134878732) (lf 1543626759)) (node (lf 11745468587) (lf 107213927071788) (lf 11745468587) (lf 11745468587)) (node (lf 119311039013063) (lf 117661435084876) (lf 119311039013063) (lf 119311039013063)) (node (lf 7852564549) (lf 1130533257969762312) (lf 7852564549) (lf 7852564549))) (node (node (lf 7527046286980976582788) (lf 3547567) (lf 8707691955289546227748) (lf 7527046286980976582788)) (node (lf 64324987412501) (lf 136347764326467) (lf 64324987412501) (lf 64324987412501)) (node (lf 53331750412361) (lf 963856090486456348) (lf 53331750412361) (lf 53331750412361)) (node (lf 7315497005) (lf 1044920335634071572) (lf 7315497005) (lf 7315497005))) (node (node (lf 99516339626131) (lf 3178869) (lf 7969930297422576746566) (lf 99516339626131)) (node (lf 101717107974313) (lf 7379562399781945344016) (lf 101717107974313) (lf 101717107974313)) (node (lf 103366625961301253300994070) (lf 7896125290236420390952) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 136905641205973) (lf 138001997414468) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 105563720745104) (lf 13087703092) (lf 105563720745104) (lf 105563720745104)) (node (lf 17114325175) (lf 98967589650476) (lf 17114325175) (lf 17114325175)) (node (lf 6510321749) (lf 864791190456238134) (lf 6510321749) (lf 6510321749)) (node (lf 136905775554777) (lf 1108015261108060268) (lf 136905775554777) (lf 136905775554777)))) (node (node (node (lf 109960827576452) (lf 3326229) (lf 7674512145478718750734) (lf 109960827576452)) (node (lf 130303739125901) (lf 954870335466537012) (lf 130303739125901) (lf 130303739125901)) (node (lf 5302231115) (lf 14362083414) (lf 5302231115) (lf 5302231115)) (node (lf 7986798663) (lf 85221546950668) (lf 7986798663) (lf 7986798663))) (node (node (lf 96217938927759) (lf 3391821) (lf 8781587017975575740452) (lf 96217938927759)) (node (lf 103916265447573) (lf 117657408552976) (lf 103916265447573) (lf 103916265447573)) (node (lf 14027423888) (lf 810734800788160542) (lf 14027423888) (lf 14027423888)) (node (lf 8523735087) (lf 1130517865746268182) (lf 8523735087) (lf 8523735087))) (node (node (lf 30238650327047) (lf 3416479) (lf 9002983999846767853648) (lf 30238650327047)) (node (lf 1564861) (lf 954842294161932304) (lf 1564861) (lf 1564861)) (node (lf 9076798002144061571222) (lf 1116985074618466344) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 66528440279095) (lf 1130517868967493702) (lf 66528440279095) (lf 66528440279095))) (node (node (lf 125905692598437) (lf 14362001475) (lf 125905692598437) (lf 125905692598437)) (node (lf 614467) (lf 112161863598126) (lf 614467) (lf 614467)) (node (lf 6510338127) (lf 9372062992111659581512) (lf 6510338127) (lf 6510338127)) (node (lf 136904835801273) (lf 7969660047360073564168) (lf 136904835801273) (lf 136904835801273))))) (node (node (node (node (lf 1138821) (lf 17114783983) (lf 8707754990291166740488) (lf 1138821)) (node (lf 15436529832) (lf 918841536836894748) (lf 15436529832) (lf 15436529832)) (node (lf 98531217785703672605851654) (lf 109963377180726) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 942181) (lf 90170356359204) (lf 942181) (lf 942181))) (node (node (lf 42334217707533) (lf 3260709) (lf 8560226076996030562318) (lf 42334217707533)) (node (lf 4362461229) (lf 963882483530252364) (lf 4362461229) (lf 4362461229)) (node (lf 130306960662733) (lf 7527028272577902870556) (lf 130306960662733) (lf 130306960662733)) (node (lf 136904835915945) (lf 1130485979371716622) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 114908697059469) (lf 3440987) (lf 8560226100085774745656) (lf 114908697059469)) (node (lf 93696104730989123407855638) (lf 9371657637358869921808) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 64327672045637) (lf 1144001175227432990) (lf 64327672045637) (lf 64327672045637)) (node (lf 1657385143260479568) (lf 1130522264732368932) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 1302683) (lf 878288798419763216) (lf 1302683) (lf 1302683)) (node (lf 4094074925) (lf 95668115193886) (lf 4094074925) (lf 4094074925)) (node (lf 136903762043081) (lf 954857685445673004) (lf 136903762043081) (lf 136903762043081)) (node (lf 140204310421687) (lf 1130534362313244752) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 4630683653) (lf 3227907) (lf 7674485122781442850828) (lf 4630683653)) (node (lf 15637749925) (lf 900827139132686376) (lf 15637749925) (lf 15637749925)) (node (lf 48933166964745) (lf 12885917760) (lf 48933166964745) (lf 48933166964745)) (node (lf 1990891) (lf 137997836648456) (lf 1990891) (lf 1990891))) (node (node (lf 95118293082253) (lf 3178809) (lf 738672806824542230) (lf 95118293082253)) (node (lf 532497) (lf 116561319559252) (lf 532497) (lf 532497)) (node (lf 61028197556239) (lf 9150485866255372320796) (lf 61028197556239) (lf 61028197556239)) (node (lf 15906726091) (lf 1107970730014720014) (lf 15906726091) (lf 15906726091))) (node (node (lf 12013723795) (lf 3342691) (lf 1107994367903711300) (lf 12013723795)) (node (lf 31339772813353) (lf 7379481334988652527632) (lf 31339772813353) (lf 31339772813353)) (node (lf 1098999269854716052) (lf 7896026211044618059816) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 68727329415221) (lf 972878684984377400) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 10551960965571011592206) (lf 13087506460) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 8523358271) (lf 100066832859176) (lf 8523358271) (lf 8523358271)) (node (lf 1810587) (lf 954858784957300782) (lf 1810587) (lf 1810587)) (node (lf 66528440295481) (lf 1130533264412213352) (lf 66528440295481) (lf 66528440295481)))) (node (node (node (lf 22541129293831) (lf 3260681) (lf 7969822179145682452492) (lf 22541129293831)) (node (lf 15772016811) (lf 1116999921515298860) (lf 15772016811) (lf 15772016811)) (node (lf 119310502125705) (lf 139651667968076) (lf 119310502125705) (lf 119310502125705)) (node (lf 16443580645) (lf 1130537656016338952) (lf 16443580645) (lf 16443580645))) (node (node (lf 43432789811215) (lf 3260741) (lf 1044925280483311652) (lf 43432789811215)) (node (lf 64324987297813) (lf 85771570872336) (lf 64324987297813) (lf 64324987297813)) (node (lf 5436465169) (lf 7379454321087469649950) (lf 5436465169) (lf 5436465169)) (node (lf 130307497500845) (lf 1071941933398343700) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 117108525670533) (lf 3162487) (lf 9002947965552190685254) (lf 117108525670533)) (node (lf 136901614297257) (lf 7527172381168909221904) (lf 136901614297257) (lf 136901614297257)) (node (lf 119311441748119) (lf 9371864816135868874792) (lf 119311441748119) (lf 119311441748119)) (node (lf 1117027414004498644) (lf 138003205521476) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 12886179984) (lf 12885450816) (lf 12886179984) (lf 12886179984)) (node (lf 1581121) (lf 112161729380396) (lf 1581121) (lf 1581121)) (node (lf 6241820749) (lf 1144019866924728384) (lf 6241820749) (lf 6241820749)) (node (lf 16712130745) (lf 1130537662861443182) (lf 16712130745) (lf 16712130745)))) (node (node (node (lf 1006739467) (lf 3326231) (lf 7305649321597894688782) (lf 1006739467)) (node (lf 846771849111306380) (lf 107214464319540) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 15772262603) (lf 16643981408) (lf 15772262603) (lf 15772262603)) (node (lf 15638257863) (lf 936833944040112140) (lf 15638257863) (lf 15638257863))) (node (node (lf 95667176464522) (lf 3457359) (lf 9076770951952484466724) (lf 95667176464522)) (node (lf 103915996881045) (lf 139647641436176) (lf 103915996881045) (lf 103915996881045)) (node (lf 102158438002440724053245970) (lf 7896026205547059920926) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 140203773452463) (lf 1130531059885998102) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10256777031044682629126) (lf 3539325) (lf 9003056057440805912656) (lf 10256777031044682629126)) (node (lf 2056381) (lf 94568469331996) (lf 2056381) (lf 2056381)) (node (lf 1777753) (lf 7084333445201925619756) (lf 1777753) (lf 1777753)) (node (lf 69826975031351) (lf 1130531063107223622) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 99517413499013) (lf 1597536) (lf 99517413499013) (lf 99517413499013)) (node (lf 1728707) (lf 11677728814) (lf 1728707) (lf 1728707)) (node (lf 8523604055) (lf 954875279510765644) (lf 8523604055) (lf 8523604055)) (node (lf 1040507) (lf 7969732104954111623176) (lf 1040507) (lf 1040507))))) (node (node (node (node (lf 1597579) (lf 9408965512754617893054) (lf 8560226073697495678984) (lf 1597579)) (node (lf 2751766537) (lf 107212853706780) (lf 2751766537) (lf 2751766537)) (node (lf 126457260597442) (lf 117659958689846) (lf 126457260597442) (lf 126457260597442)) (node (lf 843843) (lf 138005219033115) (lf 843843) (lf 843843))) (node (node (lf 80999653353768227677749252) (lf 3195179) (lf 7674521155976508391444) (lf 80999653353768227677749252)) (node (lf 4362461201) (lf 1144026463994478659) (lf 4362461201) (lf 4362461201)) (node (lf 990906280989769868) (lf 756690507627036700) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 128108474212521) (lf 85221681168398) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 9731940489) (lf 3318163) (lf 9076734934150581715000) (lf 9731940489)) (node (lf 12416639127) (lf 756683907470262288) (lf 12416639127) (lf 12416639127)) (node (lf 134704738771155) (lf 7527046293573482151976) (lf 134704738771155) (lf 134704738771155)) (node (lf 7986896979) (lf 1130533259848810532) (lf 7986896979) (lf 7986896979))) (node (node (lf 10478164980977407000588) (lf 878307490117713936) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 8389107757) (lf 109961766567966) (lf 8389107757) (lf 8389107757)) (node (lf 136354006221000) (lf 94566322274348) (lf 136354006221000) (lf 136354006221000)) (node (lf 140204310192311) (lf 1130538760359821392) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 11074084997) (lf 3318163) (lf 7305577262904345001996) (lf 11074084997)) (node (lf 101716168319113) (lf 954870334661230632) (lf 101716168319113) (lf 101716168319113)) (node (lf 44535120437257) (lf 116561655005256) (lf 44535120437257) (lf 44535120437257)) (node (lf 1876069) (lf 1130517864806744072) (lf 1876069) (lf 1876069))) (node (node (lf 112710479093893) (lf 3391803) (lf 7674674279463350894614) (lf 112710479093893)) (node (lf 12282405043) (lf 1144030862041055299) (lf 12282405043) (lf 12282405043)) (node (lf 100949364644900102929465414) (lf 918820094212669468) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1941613) (lf 1130504671472320532) (lf 1941613) (lf 1941613))) (node (node (lf 1220629) (lf 3260777) (lf 1071971067906097220) (lf 1220629)) (node (lf 35737953542185) (lf 6715425569931664982032) (lf 35737953542185) (lf 35737953542185)) (node (lf 65426915254343) (lf 7822320299542938452008) (lf 65426915254343) (lf 65426915254343)) (node (lf 66528305913909) (lf 1062950677531951160) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 10671546511) (lf 11274838056) (lf 10671546511) (lf 10671546511)) (node (lf 8523341871) (lf 11274928168) (lf 8523341871) (lf 8523341871)) (node (lf 1826971) (lf 864790090944610356) (lf 1826971) (lf 1826971)) (node (lf 66528305946681) (lf 1130537662458789992) (lf 66528305946681) (lf 66528305946681)))) (node (node (node (lf 9740205152082650513412) (lf 3195149) (lf 7969930265536739541004) (lf 9740205152082650513412)) (node (lf 3020251149) (lf 1116999921649516590) (lf 3020251149) (lf 3020251149)) (node (lf 128107132035209) (lf 16643981390) (lf 128107132035209) (lf 128107132035209)) (node (lf 16443547813) (lf 1130481581190922252) (lf 16443547813) (lf 16443547813))) (node (node (lf 43432789794823) (lf 3211591) (lf 8560181053094384680996) (lf 43432789794823)) (node (lf 93091568007182266614972436) (lf 95667175669776) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 5436448785) (lf 774706003769131038) (lf 5436448785) (lf 5436448785)) (node (lf 130307833036972) (lf 1107970730417373204) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 954848892909928580) (lf 3309943) (lf 9002983994349209714758) (lf 954848892909928580)) (node (lf 136902151184553) (lf 9371846788543219826704) (lf 136902151184553) (lf 136902151184553)) (node (lf 119311441649815) (lf 92367298871336) (lf 119311441649815) (lf 119311441649815)) (node (lf 1103514964915290292) (lf 138004547862596) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 1351717) (lf 13690830915) (lf 1351717) (lf 1351717)) (node (lf 1581247) (lf 11543511084) (lf 1581247) (lf 1581247)) (node (lf 6241755165) (lf 918844283468480584) (lf 6241755165) (lf 6241755165)) (node (lf 16712114393) (lf 1130538762775740532) (lf 16712114393) (lf 16712114393)))) (node (node (node (lf 11476770955) (lf 3473693) (lf 8781388847497343172622) (lf 11476770955)) (node (lf 8707709974640019669132) (lf 954870336271843392) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1679437) (lf 139654620758136) (lf 1679437) (lf 1679437)) (node (lf 1958119) (lf 1044920335097200652) (lf 1958119) (lf 1958119))) (node (node (lf 9346855575561) (lf 3391829) (lf 9076843009546522525732) (lf 9346855575561)) (node (lf 6936804533563976614036) (lf 7379400270195359711248) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16309215443) (lf 918821190637289502) (lf 16309215443) (lf 16309215443)) (node (lf 139654017630382) (lf 1130504672546062372) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 100615985488019) (lf 3441023) (lf 9076861048134287851600) (lf 100615985488019)) (node (lf 1466539) (lf 105563585773596) (lf 1466539) (lf 1466539)) (node (lf 53332287348809) (lf 819749698503360556) (lf 53332287348809) (lf 53332287348809)) (node (lf 113038991888536552793096246) (lf 1130534361642156102) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 810742502202318980) (lf 1015843) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 97926681115943860034904130) (lf 100067638165556) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 8523603999) (lf 1144030862041055310) (lf 8523603999) (lf 8523603999)) (node (lf 2056435) (lf 7674674271766769500168) (lf 2056435) (lf 2056435)))))))
set_option maxRecDepth 524288 in
private def p42613 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f4639087d10f4d4c2e4a28874a61309142308072861307c40ad830586120dc418253078c0615ba6bec6270ef224c44b4895887230e541c783911af94c164b389570ef51d8602181fe8eb704c40ae46e38ec218b43ad46df8dc618ac36f53038cd21a4a980c07d01894bfe3908758a5f7025c83052f9879a0f4410c516fa2de4bec97c9168a5fb04c40c4509989ae426297dd16f222d4be63df9176a133036437890989be3135c27284df1be14bde8b691690e0645aa134c8c31285079e0ec803104d2079a8b7d2f722de1ef488a52f78f821eec88e52f582b20c0a979c07d01e54bc603e80c88f531c843ae47a58f4a18cc3d452ef8d060862976c3c5241d4bae07b825100fa09fa974c97f1167259445952e78cf6205c3d152e584f20a0412880c6a5c71e8c3d0832f0ad94b8603e80c6a5bf066c0ca80c6a5bb13ec39652db80fa03d296cc2e302b94b5e1288022a5ab4afc03052c3809a4b0a969c2830df5105e1f68416a5a3225c4a9c94512a54b3e15f838aa59b19fc31e52cb84724b2633f821496874b245a2873916854b2639d873f16dd4b1e02e889391264b164b48852914f256c45352c387da105c960c05d257f23744b38850a57b112c2188e3a963f134c2728b1ea5773d1c1688edca5730e9475a490192ca24024b6c6730d4921164b68845256f248c306496387260f723e2c9710f8a211e4238962a56b174c40152b387d6100a81ec031007240f2958c891255f259c46e52ad8b6e172424f48439086236a955c1d903cd20163fa8804a5532bbc571817315b14a9e33986a2a53f1ffc94f52a587d6191421e8402a547218444a52a18df6093c1c5529f8e46172a94ec2d10c8e00d40f4529b8c8a11043494083849e020c07940cf8262057a065c0cb002e033a94cc5e3093d4a5e0c983bd01c206ea94ac39f0da62022465c9291256232a949c5cf0b0a18228f9c55123e62222948c1910c1a14540d0416182c200640b3423f807e197c179823f040920d600a883510654a3e35d847ca51b183c409928b92f224828f3c00d0002479a944c3f30ad24a1e3408422a50b0f4c40f52838cb208dc3535281863e08ec10b527f80c616349188856a4fb191c0f3523d87e648f293dc5290b3949e637d86b504fd49de3cf882aa4eb157421048b78cf2085a41dc083051203ca418c8b7117220c441d8957127e49ce3bf86170d2549c632b86a4a4df06fc936c18924d7007407a5233801a00049195269858e0e2a933c5e3094549963a987f0a4c70fcc2288677084149869309115222e1ed488f5261a4c245a43dc9178a4c31f043db9170a4bf157c211525d803a062292dc83b121a16328fac19523e94966098818a903f1ff440f5257928a22e292ac4f90b95494e283858c9d6b093c13b48b180160004458495592d221aa41fc83f12a93ace75a8eb30b954946924893ca49f247c46c524d837e061c925c01d01e522c60a588b10b1949264b48892a48f20d4211890b0a721632922c1bf01f1490e39087a6a483114491fc677245948f62af844f084148ee2898c3ea47304cc1c55237808a0bf40b14981837e260244dc843113521be421886ea46b066c04352338c8a1a4c8f18404a3cf16348f38404a4632514486522f810a03d28fac5cb06ee06ca442d1f5110910761f9841ca45b0fcc20f522b87e6486a914c2e90cbe1c943af522783da008a909d213110948963728294a4471304910c8491115213e427888490071fd4401498181ea00740c348f7930223da90fc6b50df148763fe82190cfe1a0c40f521b8d0a107a90cc683042d485e09b8186a42b04c40c348f591ea484e4bd8920a423055c0a88022a41f093c14a520d8bc614ba905c3f3084548268fb860ea40f0fcc3428422a40b1a1410c520389f214d2900c8d510c3256c43051e592f623d2436c94510d922c68f2886a909b213445851ff92d2234a8fec685042d47ee490890592f624128fcc87b1245212642488f6909f213c490860ea3ef469c49151f592f625aa8f9c847120d47c65d78c3903922e428f7c8d9123e22628f6c3a5238d47ae350846aa3d316348f3c8d323cb25a448551e391a625a449e51e1832e066c07a51df8e760e6c40351dd8d6a1b6a8edc8ad12ca25c2356c24f0dae07bc13c45238a46172a355c6ab0c521ab28ecc6330c6e1be28ebc6290c561be28eac84b12e9474e04491d18d7e471a8e7c15b0a6d252e424894aa3730e748dc51cd92f225aa8e5d1a7238947263fb85fb0dda203a8e2c3992389471e127827c8dff1fd437f51c58fea178439d880690f725bc43d51c38752093c0f591c1093209e28e0c1eb075209da455c96f115546fe1fa83f70b9546f62be84f50a3946ee09f872f0a6146e62f086cd101146de15f91b5849e0ea41c551b3832217840d051b1a34e231a8d7c2bd062d1bfe2f088068dfb1bf431886fea35b035c8d048cd909a2332497c831125e189a4c0c94d130122864a688a0a3570f4c1e28824a35313e429851a792de25b28d0c7f72341469646291a392f622128d0c5fd03261bb41e088130376467e4c1888d925622324bcc97b12f14676044827ca3370ea413c4d0992f225ec46248818bde17cc684484b90962202831d0610e0e418a8ccc4d3232f17bc3075195832217541c981a08c27064c2f983b50371184630985a30c21464e26984db1be5) (q (ReplayFast.packedGroup 6 0xdb29bcd341049e4704371533786164cda9bac25d0db94d7e86d804d26c6017442c891f11764d7c611936b8cf219541a4936b0d494d7e86d935f21961eb432a867926c308ec352535f809a4d84874936300ba216448f88a91176216c46188e710a625a446987ad07da195433c927706160cf410c828305720974869840308fe1b7431b86b521de19b420c877126be43ca93bd3630f5a0fb432a90d3080a100c283847f24ee43cc3d990f1267f4cfc36c52778cf24d8c02683ed24ee0fb432a87ad21a6100c23f9337a6be4b9e31b86d8a4ef4d8c32a87ad21a61014283876721e21cfc1a283d724ee16723b3c7210ead159e87585670ecd206e3e990f28acf1dd487486770ace432c11d8217064243cc40d87eb178d206e11d86770f5a1ec42c7d27121e1159e876856725ce163c85d877521d2434c016806310a625a446983eb080a100c28385130916428c9ac904c8b1f159c8fe92050eea43a433b83f31e263c3c025806110a6216c42c89691186247c46989111152163c18890f30fa64d6c29c858d245a1a7c86983eb005a1ea499d8513266e43c485183d70e420bec175882b0c7a206c9b3c25707154d6e33b87a70e424dd2973d0ed0eea43a43d687b90f7e43cc87887210f034b9c9ad45678eea43a41f9830b0ace1e0485d83250656434c016936700c64b1696288d2a6cf3c4c78783eb005a1014201851300c6141c24590a310b24134098891f008222ec011834700fe0b341c581af02c91e06185858f8eea43a4025806110a6216c42c885112d2230c48f896711a624444b088bb10e20d241a382cd26ce4ddc87985430b1a163c0be85cf0be60ed49bc477d8f0218743be53799e221f74878871b0efe1df4335928ca6ef1f349bad0f121a64dc6016933aa6cf012c87490d307d600b420284030f52141c289848b21e6428c8268543008205ec09481a502c91ea601684052676141c87886570f51159e185877521d219dc1f987ad0f721efc87990f1065e195c39090bb0c7a012c030885112ce21c487990f10e42195c33b8f131e1e482c29c85630ace05ec09590a316b6172c35d935a96b714ac3ab47758cee0fcc22a841e8ecf43b487590db07da01345ad936300ba216c46188e726e21d9c8658321063e43cc99090ba8ecf43ac026936300ba4dc433c87750f5a216c46188e707da1d9c85d932121e64d9c33690ef102e1bf410491d70d494d9e02690eb26c6017442d88c311ce0fb43ba87ad10a625a446984190a724dbc2ce4767809a4d8c02e93710cf21dd43d6885b1186239c429896911a624c41f6936721e619bc3d9841921e21d9c32b86a50cf208249ba862721a6100c36589fea6eb1abc35886fb21dd4dc63ba804d26c6017442c891f1152214c4b488d326e14dce33c9280a6e31eb41f6933726db0f5c41653378cf2086414182b90d9e100c8694775809a4d8c02e885b1186239c1f6933721e64c8485d87750fd219e494090cb009a4d8c02e8859123e22ec9b6536f8a0e1014869536d86160d249b58bc68eeb4cdc87987e90cde27e43ba5337809a4d8c02e8859123e22ec42d88c311ce1f6499b832121960c2c1a48bc70fb24dae10482a117f14da60ba8015036a01d406e80fb20f14cde33c935f26ca19b499b90eea6cb0fb420c853926c94d9e3ec832f0ac24d963d2881726b54d8e01690d2a5ab19cc37d4775809a0fb40308c2310a6216c4b488c321a624c446988e7005a100c20c86c30eea189a5add0db009a43a45ad9361219619e411d821706424b529b0c7ad009a0fb43dc87bf00c243cc878885b0cea195c39088c311ce4d7c19790bb0a82106433690ef102e1a9410486fca6bf0fb43d392e70a7243bc3368418a6ab0a0c07d52d5a1e64b549ab4b5ba1da43a486d867916b608ec940821721760c842a0857117852d6e86d804d21d2432c030885b1186239c9ab90f310a2259c4388859123e22ec488867916b641e49aa90bb065e08649aec29326b71c1c8775355a0f24d5c87983ed1e1a150420c84150b1a163c33685ef0b9e43bc14992ef06160d240be83d9109e06ea5add0db009a43a4030885b1186239c9ab90f310a625a446983ed00aa03449aa90bb16b6049c869802d080a144c28390a326b3069402080cea6af0fb4337853f08312d6e23287d316b54d5686d804d21d2018442d88c31222239c429896911a60fb402a8f111e1a150499084150b1a163c87984bb096a173c8698465005a100c99d85090a26122c87885ad214641343e68913034a25ec65b8879033d4d4e0958174a6a347fc46f534f845e1114016931ea69b16ec24e534b805a100a9a4c6410d254d1e2ad85570b954d16349841726874abc49d53418db64cfe31b8756a67b0fac15c870704ba43b436d86df0c6e11fc3ab850708014cee1f5864f0a2210122b9c10320f206fc2b95339834e1d6a99bc81723b115ce07e810325b641e22b8c5710b7215ca99ac4f90add4cce2898404a64b0fac029842b0a964c84992817aa663012c0bd800500bd4cbe020932d834a4b82995c4250d264ca632290d2a64f00ac013904ca64b4c2c47153238a823102990c66f0a9610620e0c1c125f94c7e981804d12824c7602f931b923e216298cc68108414c5e32b87e30d514c5601d811325e14a760ec929ca6271d5c16186e2a623256c433530f8abe1082986c019030d) (ReplayFast.packedGroup 6 0x5f487942e385de0b8c1c548eda6c6017a13ac0fd00ae436c0819079021209d482648e7809a4d5c29f87b911ca237448f896712be21443bf805f06160c4401490bb214606fc90a427580fa01349b1805f10b62144461896711ce21c433c927521e603d407b81b525f206fc14490bb04ea0c2c1048175025204ac85180411382008a13ac6190c2a106429c863f1e263c3c3d386370e524d941c590ed04ea1b6a02bc0570fd623b493f90db26c64d7c85d804b266e017a9afc1090ae6413293fc0570fa649fa02bc05711b3042482648a985ea0582158c4650d5501e6095817a80af19e403c821b042e0c2c10a83cb00ae03f47898f0f04520ac408190cb20f24a04190831b00fa0a2485d90f307160f840be90db07e64d7c87488a90a8623444b3887102f604a409588d900454d7e22a8c2882fb19e410d8217061649d42a588e3128a21d40be81b525b501e607e80790096012408490bb20f246ac826530f8cee0fcc987535d8a4e168203cd36300f14c3e22a930ea6b706fc07a533d820641e203cc05f00f2436c99bc8530eea25a446988a9915243a2996c635004501e603c927fa1e6013407e8103021241e4826927511ba259c428936324ef013402f527587da4c8485d91ab837e4b6a421c8d312d220ce429805e80f301e441947a98096017a03cd3630cea1ea4026810320f201e48d5884321d122a645490d2a357013402f804d07da19d47898f0f10b6230c47391ab04320a3c144829321de19b420c85390f4e1ca41c583e5105946ae42c891f1176216c46188e710a625a4469830b24ee4daa421c05f21a6216c42188a892af146487848d98082428a419d0db106643a4869802d1152234c4b4885300be012c94490ba915300b41f58109209a100c202847f0a262094851483387e619d422a927480f343b433a8079042a040c9ae9078904b010407e8103265a41e203cc0fd0206042483c807920991e060d28041018d159e10487a480f343b433a85670e523c4c787807904320a24147838b07ca06ac0eb45678f0201e603e820901ed0016875800500f2159c03c821b0c7e1e0e33c86a480f301e486987dd0c9e43c21a2d2bf00c10cb63c1863c849b01349ab40798c7e01e4126877521d219dc196881b2196018442c891f1176216c461896121e61ee47898f0f0d4a434c32790f1068a0c2c902802d07e6018c28388d924fd0d1630b86150ef60d2440683d710490cb60308859123e22a4429896911a618fc03c824d0cee0fcc7898f0f21a600b432790f10e4218f435a86b921de0d14193920505064db499e4327864e0cb41c543458c7e18643ac87570752141c36f847f0801093633c90db049a434c026936300ba216448f88a910a625a446980790c7e193c878834504320a0c9b6933d057243bc12e91dc868b43cc026861926c6017442d88c311ce4c8485d8859123e22ec429896911a601e494090cb26c60c2c32790f10c7e186441986370db211fc2008507068a1b8a419c759068b20b416683d70689093686d863f106601541264833809a186430a936325860174429885b10a225a446189671066239c43884190a7218fc352936312ae3c46878864f21a5255e31f861b0c321c843d3830b04120cbc85d93690256428c294876680f343b432590d2800b43ac03c85670009236629c8422800b001433c88d8929325a4498862691b3195410d86a4907f20fc46c48c1929e06be4b38956800b0014460894921e6086c86990e90cee0fcc8768217042a08a418583cb21964a0418d90bb0a8606ba786c85300b5252633b821b1292085a0d7c04b1e263c3c1f5802d00b6214c428896912ce234c438933b080610140bd90f10916141c2898129209a428c02082f50046059403f81af0715252619088ed8452432a460c7750009159e11488c0800b436c11490cb043601341f686792502085c85d830b064243cc990854b11ba238c4b3894510a221d402d800502f50c3e7898f0f080611fc245904d008206940b3815f236e00740664079a1d6159c187807891831fac865430f8eea43a4187806110a625a446990d3005a0fac20285110fba43c2187c677061e432c40dc65526c10c3e3ba90e900c2214c4b488d3061e43cc3dc86770caa3c4c787881b0616481410b90d307d600b499d840521e2141c031489f8d6a1b72031d379268209d4137931323560e2a030c0610002018a40dc85310b225a448f88d311760d1c166881b07d6434a40dd0d3005a4cec20290f10a0e1b8a187c677061e1ea6865823b07b70c8410b430f8eea43a418780010096018c85d88530ad20cbc4b488d326b50c3e3ba90e90caa0184429885b12d2230c4698911061e0f6c9ad85390b1a141c869802d26761d9c87843dba1d2018442c891f1176214c4b488d306160d1c16690d307d61ea2187c6550f7e43c43b3850721a60c361f5802d0809097e35a86fa80f343ac03c90db009a1fa4874806110b6230c4739357103501e687586790ace195403c93612195093623286a280f343ac33c856721b601341f686550d7e3c44786936300ba214c42d885912d2230c48f88d3113e239c454935f0616086414190d3080a100c23f85d7266e43cc337830d061e4b0c20c846f0bea15142d689151236244c4b7892b12f6252446088ed0922097c15c83db0e2e0db437481db00f2093212fc26504be))) (q (ReplayFast.packedGroup 6 0x14116927b0aba43cc3db8bc6a4f743a40d58ff5000a08b45e387bd24f643c2926d24d21d14c9e084805ca4bf4c843ea90f287b71a0c1ed524da1b63fd40028439035608b43438467177541369c0841890b34c84412d0f30d060d1600287110e1643b4877828f8d6a205c37c42758d6e172a0d5c0050d0e091c3f68345217606ac1f9868524bd06ae0028687048e0d1485d8ff521b6119c0268005087219a41f6859f0a72106446e896710a206ac85181310ab601347898f0f26ba4d1c8df8275004a4c9c0408022835701340028439063e08b47898f0f0052017407e8103021241e482681bf249a485c41d828f071606ac1f081ce880700b4002864507d608b449e894112d2247c46988590806017423f8109104a413213ac0050cd20fb421c859f0a72106446f896911a609d42d047a5a3c64c0a1a2cff5009600141168345084a1e941f9868521a60fac322802d00be214c42d89691186234c4a1840308fe4e14879855d08454e16002866726561ebc388870b21e243b4877865b26fb1ad436c47a5868a10947fa804b000a1a1c12390db07da19a49c09321083243cc29c83210f490d167fa80050d0e091c1a2830b270a4df2134c26910b54e16025800507da19a421c93812642106487985390f4b1e9440b93838e1643ba9c0c005087208b446e896710a223b29bfc71121d90d161a2937da456436a1a2c04b000a08b41f68439182e0c841a9820921e630a45f69321053e0d12290c5210b9543ae33b841f87e6107a45bc10300b1001687588b70cee0fcc20f8004a6d7178c298441f884a107a946c5f1251919ae2c28c68802719ac358877f12b225844b488c3126221dc313801302f522de86d936b116e1fa487553618c9e14643a348b7a1b64d8445b486392ce218a9b0d0eb26c2091400284250d5643aa9b0d3611fe94dae9b590e8916f22dc86d537b807a01c29bcc1bf03114dde037936f802e4d6a45bd36b116e43a29b5c0050852434a9b1c23d0d5522de87586792196001421293611fea08f4354931721a6195487890ed00e200f401d90a3060a413445b82d5091630249b18c04a6c34d8400248bd92f622f41b65365a6ca22e29b4c87526cb251442b53638bc6129a9b0c42d21a54cf634e863ca5730c2c1f383629a6314542c649578e421e8245bc65712ae434a433c655113d09d613a936e8ae719b425e8416810f428c86590f1060a0b5428c8d30800b43ac0028ff505be021a187c3eb266d04be01e806e810f021c0028ff521d60c3c9b980051fea43ac043830f01fa4c243f5812e861f436c07e90cb061e42ec11e807300da118401e90e921a6219c851430f87da03f4029823d00e601b42b98461007a43a486990a30a820c3c3d688ae90cf0fb433c821706160cbc879866f0a7e1ee499b4573861622da187c8af02fa18fc2b94087800a3fd4875808705bf0fcc33b8459083d021e0028ff521d6021c3f590db05be4ae4350869508c243a418790d28a6f00f403645338a6616c429b430f8f5a0fb410b830b065e43cc337853f266e428c01e806d042a0a0c19588710232413483c803300a201dc9ab88df11ca23744708969123e259c4ad88d312be2424433877d0efe1634072880d0c2e141c25e830f21de487c87653378a2600dc2c6890b121e25a448f88d312be101430b877ea5730b7c3f490e921b608f433c821700e20cbc01e90f321a6428c29f8513187e310427c852f0b5e15aa16fd0db21760b7c23090e90a821a543508217042a08c45e1887105660aa461892b917b94c8e1d28276915f04ac289889d82f6163443b88c312210b7e85d90db047a19e410b8071007a0b7c3f190e904624c8a16fd0a3219643c418282d5180508c63c98570810f43ac0028ff5010e4dcc87580051fea021c99b8461025f436c87490bb0a82014c87580051fea091419983ed0cf2085c185832121e615c49908bc318e2238c11887b1128a22748788875129a05ec457812f02560b7c85182f518154cde12286aaa503105c93fc0e50b1f4c4447045738f7249d48794087a19615cc2c790bb047a021c35552758cea1a92043c46121d2436c7878679042e085419790f30f7214fc579806718e227f40c1802301da09540438f118b8216ec2b5458f847a15cc35590db08c243a42a08679219643a482690d30066163c352865721e214448f4933a8b1f1efc2c748e7891623661338bd68ae715cc10d8871807621ae08f806c903700ec08f806e8ae708f408f8ada82fb00dc289812b080a05ec468805792ce21c2002d0eb000a015c2b9817d0fca3c420bec57302fa015c33b90d30c96206c876457391b2432c114886b02fa015c30b86150ae61eb49b1867707e6012c02f885b1186258447390f306221dfc29c85430842115487448e790a625a446987d926ee43a2435c22911b221ac2b9c573217521ae02b817d0eea43a49b186170c2a012c02f885310b625a4461886b12c2239c87987b90a860c443bf48e782fa4d8c33b83f300ae18fc869864b0c9e43b487887210c7a239c85185130256052c166875891cf040c83c80fd0082069441286d5260105f60be87eb219608a4865927521d2436c02b86170c2a49fc87988e7267949fe3e9817ca4eb05f402b87e31e2109d62948f1082fb436c13a821b009a03f411481030212432c83c904d0cf24a0410b90bb0642) (q (ReplayFast.packedGroup 6 0xb3443b807902f6428c094803d02c6141c2c6890d121e251448f893f12be49ca8dbc07701c943be8798345010d27e601b921a926306940ae801d0189241e03188dd810e00149c18457117319f49164403800a1f0420190e890b30f2c8db455184724b2c33f828b052222e21f1c13110b10d861668162810f018c00283e3010e43a43e087b521960b948794087a1b600142a8808685cb08e41ed408780c6021c1f187ad007a436c00282e521762374865823907b643cc3d790d321e214a417a836102c60c2c094932491bb021c1f187ad000a1ef43db90f121e614a40d5937e85cb0f8c00282e52196100e3db90f30d061584197840287c70f8c002868721b643a421a88dd08c6311246ec063000a436c1f190e9086a021c01e890704720f6c03690f30a7e4d5c46e89671212163428389310ae2018c11c8bc3000a0acc3858c3121de0d544a1c67f042d24c618f80cf038e4852483d0db07c643a404390cb120e42ec002866907da10d42a089310831241e86590e921b604c4483893191ca247c4a080050cd208ac9a54907800a10d433483ed08324d5c29c90f310b30cbc0c543e3810e436c0028551120e2164865806304722f1c0028f131e1e0a7438582b317f243bc61a867f05220a2c1f188b9842e0c6c1c54859917242ec49880050cd20fb411586931276259c46e88589173018c4838931000a04c4622866907da08ac5e3869300d624ec49f8af312ce251446e88b9083214e40c5830b04120d2414f8bf8920f1fb48658907217624c4002866907da08ac349893b12ce237492f490792620014334822b120e1a4a498d3290009241e002822b0262018c01e866907da24ec49f8967128a237445c84190a724bf40c5830b068e0b343ad8163038e1664097489d80da21d600b80f686c719ec4a14087810e428c00290db00c608e41ed90f306c643a421a853f0f6a22723b9c6170ef10d8e86d80050aa2018c043823907b643cc851800521b61dcc3d690d305ca42ec09592b926490b96002806304720f6c87987af21e21eb486d8f131e1e0c7c108821706c20d8c33f83a305ca0f14877838b120e0a242ad9079250a12f4631876b18351dce031823907b643cc002866907da4ccc85d812b0a964c8446f88e511c625a448f89451262257c43a817b0616084410b867f21de27e487790f30fce1dcc4128c70a667018c11c83db21e6001433483ed063e084410b867f21de241c29c855b08324a1446f88e512d2247c498895f0ee627e687886430e361de437386270fda27e23b9c0050cd20fb43f389f9184631fc86987730c8a1b9c31349078506018c0c6818b036a006403680fd01de41e42b984bd11c24c4407448258c024a121a5c3d70695021e86d808721d2428c865890710494a7e01b929b23c6486a483c0050f8210d429f889da6ae23744b389090b1a144c8694087810e001486d85518856434a202c5ad120e1542043d0a3113a42ec86990cb21b6101490c808721e548661979218810f428c86590d3080a001486587b721a608ac5dd8bc70b321f7c0434405806e0014322866907da086c94f90f30f6e1a4c49e893b12d2259c46988dd080a106428385190a7243c4998c7df0b3949be08c926ea53f086c2b0832f0d064a7a44ed0db214604ac865800521a62274412529f806e0014322866907da100c349893d12d2234c202851921e2490e3e79242913b0c4499242ef85de069c0b3815d0a0e04a444e524d8d06084a0b3c2ef034e059a47fc96f11fd486e1f58645266543b6016805ea09b0fb490d4ff5a53e172c09c85049223199c488496187d610124a1c8170f4123b607f805c8ecf0cbc9774403800a1eb43de87a70e4243c20d5c65b0ecd018e7fa8005045a06ac9268539209a436c201806311d924464a1896124e523b6002844d23fa4d7418593872176230c42d88772661018e2018ff50356493429c904d21b623b485d8569000a43cc3da8667209a436c18f9205089a08b403188c310b64d7c0304063800a3c4c78789111286018a476c005089a08b402588ed0a72413486d8005089a08b47898f0f10b6230c4888943270e48149c690f30cce1ed4031c6932692163431f864321da141c031538d8a7241349c5d0db068b1a141a2538792c2250c002830b064243cc33387b524e54136002844d07da19a4026904ca70b06940ae53818c861eec981534ba536434a926d20724994cae014805e80c743c43f08062880700140d585770d0e11ac0d58ff5000a1a1c2015287845a2eea926cff50356436c0268005089a4e049ab8824a437150420c4403889a08b41238bba835706ac92683f321d24e142cb921a83573fd400281ab088a434a0d5cff521d206ac926840321464a1c8658029249a43a40d58ff5000a08b45dd938700be4cac429885b21e625a446188d312864d2a995c32123f94a1e8748005045a2f1c3de87b721e243cc390855d0d021e9c943832f21754a1e0148005045a012c02f885310b625a446188d3128649ec87987b72696351293dc3f3250d241e4838965122d100e92690e903563fd4002822d24f6432c9c2855d0abe43cc85d866700964e2c6a2840326554e2e00287af21e20bd41f38364a70b481c926534b800a08b49c290d308fe0fac322934aa71319f49c144038806434a9c3c04b21764d7618f91fca4f7493487481ab1fea) (ReplayFast.packedGroup 6 0x437c23090dca5bb115c22c90f4a5b311844ae52cb8ea614b2900c64b00ee00cc1338ff581464804959490b8ce619543524909890a4a922c8c0370a261644485890923fe4abc7fa8960a573144c200529f8fba1cb294ec3cf07154a5e8ec87aa86cb1f841b252958cfa482a948c8bf10f124ce4998c5aa51f150457752898e2a0012941c58115dd49f60d28160a4e705b441a526f8e421f2c1b1496988fe03224b3c23d12b924c6498800512ce25a292fc0e504f61002929d0b9216e410c256805100ee121c81ed03d01c9491e0a9813ca4371c543ea90fea3bf190c3de869292cb00cc4b251cf8c9e25824b4c9311879253692b8014906f20dc0724931929a25a4498494d883a25340024931926200128dcc2c10279255e33a87cd12ad20de9888836a1f34d4420c50f38bc643c629790ef8b82127a6f0c5411bc13c4e2a0854321cd24c649882fb1e26435421e90f4a1d308f435350dba086150482750d380ee20d2865c4b1095a438a85dc605010d428e23c9234a0ff3c1c78585ca90cb12b402892190cf2085414180e910ca4c448ff88e1082e185433790d920a641e624392b2a07b219498891ff11c24acc7fac615082d256e6a184db1a7525364ad894c9e27111c21d90d69e1f160462049f9a34606e24bdc669082d25be38a870d21f525a63f4859e92cf134c6214965890e4a924aec71520f9256e218842721ad253686f843d21a1251638a871321f124e60528022926f47641b1493586161eaa499c4ad095641fa498c93121ba109c86a4931887610bc868492b8e2a437a436c86d00290bee33b82fa92531754948491fa37e3fd248ec68325c5246e21c931e923301044984917886a4e0248ac3ed2641244e09992d89223076493e490f8fea4a52486c5e3239d06860c881a08377064c0dd480b8fea202a0f2c1d903c9078e0ec81e283d307640f441a38322068a0cfc191033d0ffe1f583fe88030fac200440787d6101a0dec193037906e60c981b8836f064c0db441987da106240ac7f7102920463fb8810901f1fdc40749078fea46e247dc7f523bd201e3fa8806882b0fb420a48098fea2022409c7f71025233e22089f883571f2c0d548b5919e22d2447c8cf111d220e467888290ef24ac43b48f3925624a2461c92b11e51f4646187d090b7230c42d483d923e20f241cc91f107120c648f883091cb247c47248f1929a23c2434c94d10d119c64b28670915b2594456484192de21021b6c96f06d923be4b788ee917f25ec45f48f9928a257223ac95b08e9217e4b4885e905f259c4174671927219c2313c9370c4d23ae49a862691d324cc31345ad923a16b246ec9170b59234e48c85ac917f244c2d64877923616b2420c9150b5913de47d84f6907b23e427b447591d211d241cc8eb08e90db645f836c802b20e400a4837906e0052417c82f002920c641e80148fa3210400a472d8cb64d0237fc6370db51af625684168ae701442b9424d886e09322a8c7ff25b9079e32681e6806b00d481e452b87ea4a3a282c5fd252d11f6112929c884719e4941413d833204f2210c7ff0e59100e1fa847c836706540d9431b90021af217dc3f3084107161fb8504810f065c0e2400b87421bfa002c00521b6021c028907900c6046400290db010e018c00582fb00a241e49b7806c85f7001486d808700a241e4031800b05f60c6c0358981068b061410480f88637018c00290db010e014483c811900c6001486d808700a241e49bb800a85f7018c00290db010e014483c926f00150bbe17d9338850306a429580ce84f7218c4684005800a243a0bcc0eb00450036220929e800b018c005845721d205e414090cb04f604c401e8685001a00148698645084a0fcc944842321e614e433382ef0d2620c449f8347128a0b34486925302c50bbe031800b0502432c1158004850308e49ae427b80c6115c87481790d0a0014869842507e6428c28989f9248e234a0bcc00b000a1f043da87bb219643cc87885690d020c8c3e8400d800a018c869864508ae43a421283f300163c3c789830b0d0a47f4902821b047201a486584032512108c87985390cce1a4c94f893f214625140989215121a008c97c858d04aa141c28880cf02c643c40d382eb0715002e85d827b00a6436c342922d000a00348658063217609ec027907900a6436c342822b07e6002c212845721d2434c3e086450502108c29c91e70a0e144c851803d05de01ac18d90f30cce20c4488834711860b3443b816302f20074877431ba176014c9c542ef8d0a0fcc8fe8215178e01b41e5879301da0cc41628022850342ec13d805321b600348658311068a43ca13dc00d010e241c0bec685083d059e13d837305010036031800d21d22374031800d21d242ec02990db0d0a115c916400d800a42ec0be804f20f2018c11c805321b61a1410a8f131e1e47f418d831d05120e2c185800d05ca43cc2a187b5245a109417790d3214619148f3803d0a0e059a177c0050f6a199c212933721a505f60318239010e47f418582e521e642ec2a180050f6a3c3c789817d084a434c45790a3007a0bbc2a89382a1df06d407a495f8882486a487d22d271200120bec087121e018c002937b2146434c1f58645088205f2487c3f30a72150c98c90f2920f0014865822b120e43a485d87c100c643bc3338543062220c448883471186)))) (q (q (ReplayFast.packedGroup 6 0x49408f909d22fe41ac21d8261090e01dc7fa4967898e45340ef906b02ce1284130848717ad24ce01c865312ba0b44495c8db113607a2472c12522fd185e8c5861711ca459c4958931220224cc012803d0076453485a906b0852144c130877e9267462c30b88e522ce24c449949458ca64532499c933128a46324aec51312c1251611e806c926744044958669086a191c4a2893322521f04349893d23fe492423e90b5026225661b0914c928b009401e803b229a42d48358513126f098448f4933847201b2498c03f046a01b2495c21b1216149c880490b844208748c69373225123968c588e5004a00fc01e803b229a440485a906b0a2609844858261123e48fc8c6491f844211043bf490b884a11643bf822123192396472806e91f3129c8c6458f8e16163a470c4c915d5185e30b906b007601b4864918b043608d488088e1084a08e411e9129231a1f04323852122ce014c2a0866908324d0c98148e588b214848c648e18c2e41ac3bec03b00dd185e8c58617229a01cc044877d11c2098411a910091c301bc5ea88af807e059a3bfc653255647bc4b0477d88761104214917f0a46463230bc0892192462c30b88af0efa1dfc8b3477da31643243be909d0c2e22bc20485410ae22394470918c91cb022422f914d22fe12842438b6291c30bbc46ac70b231d22be212810d22fe114c22f853722ce45348c690b500a61504019866921f2257a30bc4252192462c10d8617021a45fc229845f22ce15c48c6914d00a6150433480330c8a106446f88e523fe25044b086930b0e31ba30bc089046a185a432c6790cb21e9610b8215040a2164101477d8efa0404864918b0f4a459c2b8928e8f4b02243bfc453229a45fc250848715d11df6080808900de00fc30bd10102ce098456e4591a4b6238a2c7c8b9231d159e92481e88a4f00fc0364523a482459a290c453094d143e95592b304ba25a2253c71522fd0d8601c896103d2141c1b044a1894216cc2534509902e24da257c037257112a632287a512c91056149830f8cfe08620bcc13102f24bf2177c293259103a6334893d127647fc95792a5099a105a050c5270a41000e07480fd00060014050806d0076043481a41c180a641320d3c683065e490a074c003240e41dc0749071034e41ec2a0800512ce24cc5e1867f042a0a2c43882a905662f749918c30834f000c4988461034d03a6001920720ee3a6c74c8931084a0014050921910e2420c81a866f25b241ec29f81c10cf24dcc10a821720ea41cc18583cb064a00cc3dc8aef00ce0994840830f20da03a41778522861f1ee418742658e364cec3bf88f911ad070600181a792ba0012050c00312ce0012007c67f04bd000e0028107000608f44388679042a0a0c498845908c2109400280a1095a01440d381c1001e413c03b8487006640f2007c23d0cf208541418871095a070402882170616099486d9043082a2384471931126160394007817a84cb014425680770066039492993110a82238420a41c180a224ac48f858f0829069e0508051000a12b4001823d10e219e410b830b042a0a0c4988461084a4dcc90c81a7209e43dc03b866f2501069e02884ad034e070497e81b501ce2194988803311c24d5c82941c180a212b40e090472076414c88186170b21070602884ad00ee00cc07285672622144c47093572149069e028904921b201dc93f935681d300f429b813103824bf40cb81c7052a1d6c1b9838704aa0c0401183f501d10286001823d10e219e410b830b042a24c422c8687084a001496e8f051e1243448258077090e00cc4a284a9095e432c145920121c21ad448586f90f5a20343c690e7034e42e40278f13115e1df44ac91ff10be100405180a10a1e142413292910341069e32a823d10e2412c7858f070cf2085410b83cb064a0e2c46a81a7007a25bc3ad494588b2434411e8871209600cc002848700ee1a1c96e8679042a0a0c21289450516480487086b512162da485c804f0ace14443ee90e496d3195411e887108b2412c8688f0b1e0e1a1c96e8679042a085c1e58425000a0c941c58aeb00ce235409881a702ba25be42c86da91ab00cc24390a10a26100446a88610146097436d4945800a1c34871492ba1aa150485b456780ee121c92f427b8c1a21044914003800a24c4212892b217a1c5408390d700a212b44b7867f000601ac08f821520a20a0c03b803304f5000e85e800512621094495871512de19fc08390d700a212b4001806d10e208540129051050601dc13dc48701ca09ec87a4003a17a0014498842512561c544b7867f128a041c86b8051095a159c46f88e123fe4c4412f8b690506136c072800321e9159e4b784170cde43fc90d88170ace1bf287ad2b30802193c283933121f942f600281071256014400284ad1262109494490f5263e01ac08f905100ee4c8487d867f042a085c14180e52622238420a93570a8243fc19790bca64301442b9828524fd4c7e4958005095a2baa98cc2bf05fd46de341821492570014903892a8aa30b1c2a8491fa16e412402791b68a470a2c1c5428184ae18f2074c2810a46247a073c0e90012039a865d207219549c609e8022a2071eb43df87b924e2440a97cc6690c8a4d1230bc051095a19bc9ab853f11be238447191ff262223e4072877f0006185c26d92b2a5c718c436c52dda5ba) (q (ReplayFast.packedGroup 6 0x45340168645253615f44b0507384363f46000806120653f36323858e8a5702042954b5b884a10e4916916692df14a43ef86e292570394905922d0df614e431b862b0d7624ac4b7918b0b1a141c3af496f8a52165c3ae492b9fa63f3c3d687c116b615648c548ed804e0124476490b821201822acc5590aa6172a46ac47f2565148e02081a526b21d6c28382cd12562582287c94126360182072c0e511aa463225cc64511a503964858001206612e4087810922fe41ac9209167009a34d48a6802d0a1e116c8c580e5000240cc0168d35008601042919101216a210e329895c8a1f000481984b9021e45fc084906b229a00b492091671a6a03f4485850f008644043298523256611fc2754523800240cc0168d35009a210a287c001206612e4087917f229a00b492091671a6a013448580e580be000481984b9021e45fc084906b229a00b4072924122ce34d403e80fd12163f4c7e7885323fe492483891010ca6143a25cc0012066148c8b3896f229a463c29191670cda0004819804d01ca242c7e68fd1005a4b0c02e84b3097212ac429885122fe47fc92492af00ae106483991010ca6163c469c9612566175c27a849111e2234a839c679000240cc0268fd31f9e41c411b8017008a085c85a830b20e643240958175036a047407a50739fa63f3c8388017023a4d6a838c23710c9148e8c7924120e10c760d28115260103968c78001206642740248285020641cc89490a5255e218c33c823b0a46039403a807720d641dc8b391fd042a0c7414a824f2172069402080c5024641c285cd09d20e644a40009033231e429411d92af009241dc8b391fd061619e49b990c900ae42d409590b782f614e49054523896212f4291917ea14b41cc89490a1000240cc08180491216214402c50a1800240cc012802b0052440485a908384821964840c2f1040941ce000903320e641ee016914ca0e700048198103231e0124485906d10a6214492492af0cf241dc8b390730846440483cd075209a464283bcd350ae54136169904ca0eb195c3ee86a2a0e7463c22890718e1a45fa836c00100b240ca829d31b00b1414632992b2a09b19440f4503d8ca641e2085c66d004e042c25592c2863711dc18d5035857e0cc2789c5130efd242e8c780012066242c81e918d209a40d483580431e254136212821b000240cc114821f2252440433c86590d5245343f790438886462a81ad03d231a009410d8001206608a410f81092252440433c9373008a196410b90c9229a42d4185804b0256016c429885123fe015c0bd8539206a45fc93191670a82462c3f7845b0d5140d60009033206a410c8b3504b8fde116c35550498cee1fbc22a86a8a08f1fbc3525043a48248fc8bf8455090e12bc8c5503d800208b4819503b8d0a085281ac66d009a009c255810b1feb148420b490b800240cc4858f13843e440269ac001206625be216914c8d7b012435e490b843600048198fd31f9e08b4432918c8d7b15cc290d2bf00b511c608f807280031af42908001225211c48c6811f261111c635e803b000244a4238823900e111c623885208d7b000489482390d7923e643a806e8d7b148435e917f08ba239609280728d7b41ac08686bd219245341f58033090e239447c909d00ee013c35e90c920d64dec03890b5007e04ac88081d904c22176417885d014523e608c807291cb148423088e48d7b148435e845d08c223e2472c71523191af683586bd229a01cc038803f2202059c485826111ca131c24384a11a3d23762438bbc8d7b08f435e40018a421af423080010f5a4d8a35ed18d1a6a4634290871522fe1174278458f806209849554567806e0b440f440018a421af48c6800108e3117425340018d7a463411580010a4215dc7e68fd112de08d488081d90c8e159c16982d1232242d401e8529229a058c01c812902624324238858f22cd11c61f586690856014c98192f9127a24ec8ff8835255e4acc4b084710832175c27a85f50a3a240446e458f8d7a163a2b3c6bd231a08ac2b3806f1a6b0494253496f80024dec85a896f05aa0b448c89101007e2da632f820492df1af48c6822b00e2159e01f914d0ace440235ec0010a423f4c7e78461047a2da433c937b22024c5c85a821d23220b5c3f48d348003148400086bd231a118411e89698cf24c5a35ec521229a0b3411586450ace440401f823512d1159e3228f0b0ace3c4a000c2cd066646444b79101060a087432886bd047a46342b380011e2748ac8b34001a202087435e823d231a159c097800108622392000c669260624f449d9249255e07a40008031082e41ac0898121213a12b48bf4f0b807210ac0f492512605159e290842508ae459c8a693030072159c49e46bd8a4200f49bd806d08ae11848b386bd231925be8c885211fa63f3c01f823516d24634115864312d325a48b3806d00e21af63348521084a1174981917f229a24ec25492af20d6044c84e80510d7925a611a803f08ae01c230bc2bf07960cc2290c96f12d2463429086169e0b16bc2b746178c2e3c12784c3a9238d25a616f896e8c2f25bc30b806b12d24404121858f8b1e46324b7c969220208d44b78f0592d2440474dc03f00e12da6121803f10c92d8e32c820292df185c472861700d625a4880803f1fa63f3c263886508c525a68a680390ca6185c07e918b0232) (ReplayFast.packedGroup 6 0x4819804b009a43248b3823711721144880920b21b645fc03e896680eb42e404f80e5000240cc03a804b009a43248b3867f0526481445c920b0abe0d1408e846a80eb01d48b3918d02ea42d425380e50cfa107c45c8fd1000240cc22790e682eb01d48b380e50cfa107c7e88001206605d48358027263a4634000903300ea459c4b7817520d6009c072867d013e107c45c90a1220242e47e888bb052608cc90291290616427438a83470692215c8bf82cd054248c4227892b0fe22fe20bad14d2142440402283f3013e01f40118131219203948c6867d083e22e40009033005a4364429885723fe48c40ba8715232245fc9b890ca92df4284880918d217a44a43e087bd2316464417e896ea13b3f44000903300ba438484e50bda17242841199100a0f704cc1654175a142440417e918d01ca19f404f841f21720a4c119892b225101d6000903320f60004819918d087219a41f690a1220242e47e8809f01ca42f4429885126364abc02b8941083243940e0918b21ea0a4c119841522520c2c8ef9191013e01d40da817480eb271407d8b9700ea49ca87ac09f01ca43d41858414a1eb428488080012066463421c90bd10a24abc33490e50382462c20c84172636250402b885307da42e47e8809f01ca1b94119912923be464487a8175a6a605d485a81290a5248da87ac28301a206d4282816d077a03ec4458075114220d40ed8286a1cb439486450e7a29a41b48c550e5813e0004819918d087242f44288669255e106429c80e5082a0a4c872801d02fe03ea872d379013d42f67e8800100be40ca850c001206646348509167087201347e890bd20d6438e0158109258e3f3285ed18d013e039403e829301ee045c25350a1813e039485e906b00fa0a4c85050e1813e01f4072867d2416436486490db882a0a4c0c280faa1b33f4400087a92065432e227918aa17b4634072867d013e107c00090330056077c85c8fd102123f341238899082a4c6c18f805d0096432285cc0e505de027a850c11501ed4276084906aa107195c839c6730fba1a9269ac0e5084a22e469a9166a0db00a499592c512bd3f4e28c91ce9fa3027c072821b05dd26f616681e8928b09a434949378052110c4ae49138086080a0a6c51905aa05321b2c2d103c50a4698d805c813f0004819909d009203940818365231a027c89490a1047641cc8c88291216a21948808659084625b421287ef00b6462c42991ff26764532432c21f0ca20b5c49b429186ca463404f9129000240cc1f09101043e0a448a643e1808a420a148c365231a027c894823b21420004819909d0206012414888992636017421284430d561fbc8c5429181ca0d948c6809f225241cc8c8865121424aac2c7906b00820d948c6809f225208ec0728fd31f9e0a6c1568bb317720a4414581a507c2244c1c5409f800240cc84e8103009208a404f9101005641b442991ff249241348c88945229a0b341688653216a163c7e8927d20d50d863298360813f0004819822906ca463484e810301ca19fc0248fd31f9e196411b896d0f5a45341f5802d20da214c42b885f24ae219410b8043008a0c2c83590b500ee26f41a48347106a0ab40a0809ea0e7195c11d87e512d9410e11b82049fa30004819802d0a0e14a4821896096b71c941654945800240cc114802b0206012402c8853249225140f449bf842a216410b436596b641cc0009033045a427408180e50cfe01247e98fcf06ca42d4014805d10a2218c4df8169042a085c141829105160c941c58adb17761c548bf84e7177a2efc5e285d102460f948cc906b1772248403b91a30c26038a4dfcb5b000240cc84e8049045a040c1b290b5005201744299073219204ac56d89bd137e20d438a807722fe048c8354959863e085a1b2cb5b20e60004819822d213a040c072867f00923f4c7e783650262085410b829105160c941c58919220200ac32390b900ba214c8ff924912b1246602282f703fe0eb43ad4365800240cc83d800120664274024810320e62d6c1b28fd1045a01744299249217a44047e6891120d6097448c8123094d42f65ad800120664274024822d0206017442991ff20e60d947e891910c86039433f804503fe45344b0850702c20eb410a81a5238d3f468c88643000240cc1168687059a3f44429924920a607a488082f1177644a438a87bd22fe2f1c48d87f1089e459a829c00120f640ca5adc0e50cfe00045ad903286cb41cc0009033045a42740818049214a4404015864706ca0b3449bc1e920a622621b2d09d20e6429488090b906ca24da85cc001206608b4020906b229a3f342228899263623b249bc001206600ac0b1815d0a0e14a40d2914d231624dc83550a5808a197c17e820486cb41cc072867f1fa63f3c0998215042e0a44145833107160bd41f08364a0e70004819822d213a040c072867f00923f4c7e7907322ce107c8a6802d00ba214c8ff9249094e482c916844f2316257c99d90b5232242940988135026615bc40e86fd05220a2c1c583e5105142963228001206600b44b08507045a48dc8808fcd06c201048355073a29a41cc8c58669000240cc21c822d213a040c024802d0c8a01744298851263647fc957894112c2106498185070a7241de3d6859ca0e719a40009033087208b484e8103009241cc4298851263647fc95789410832))) (q (ReplayFast.packedGroup 6 0x4806429885f0146122c78044a3894608dc11d8efc89474edc339810904ce0dd41c2827d05de085c251865920a61a942118351084a3a74795904b89164802251c2ef00aa0dd41c2827d0b7e171477e937307b63b8c79484a320963c542b7854317b9128e1ba838504fa17242db84a3024e00142448b2ca7a30e042e283db276210826bdc51905ae35ea9e4c31f26194c5e22d9316a77f17cc9c453bd82124ed401285c90b7e16dc2e28059009a41fc92084a3000a12245eb53bb823a03ca9dbc375070a09f42e485b7094a1c1c7b088e71d0d288633c821484d309a4485411b86ea0e1413e93bd02364f3451093b704ce4efa9dbcfc5046e29263858fb494430dd41c2827d0336066401185b70b9212949de819506f64f245078a211d063f147ae8095090e266c7c893b71492047414a53b7850a04747574a2186ea0e1413e85b70b92066c0cc811b094a008c0ef93b682374ef41ba838504fa06641bd819b27a64ed49e48a21052a008c08d93c727764efe3838e86a77706545078095023a266a08dd3b5032a283c7418f1d1eba025404d848713364efc7c88fb502364eec10f8e4c94434ed40cc819b032e29249e88a211f8a3c7414280311d5e03cc01180fd0c6a4efc10a8fb504364eea510ca490336065c07d81990336288401153d19492066c0cb8e87050a03ec72e53b5a7a24ed474153d38b9216dc25253d184c2099c78e53cd8332066c9e653cf8e2639da9e6c2030c5e008a9e5c3b507b94f260cc819b149a008a9e3d3c70912121473753c79cee122c7a853c582324782510c197149e293451080e11d3e122c72e53c3823647829e0c11d23c14ef61ba838504fa17240cc85b7033619fc01183f30c5e18e425293bd1d063d747bc803327823c74101821b046608d411b8f3f1c9a3ed40848445009a19a4322805d2636250434987b70df2205c7e753c19eba00cc317867f032a09845268a0f090e02547c893bf1f6a4eec10d821f0d4e117c72653bb9eba194c130803307e63de4517823d1c9a10b49dd53bf93360fcc7bc8f5d085608844888a4b145e2264035931b1c9a013402e53bd8b6e172425293b70b6e17242528263149a1b2c52c53bb809a24aa9dbc62f276e099c526848b1e02080c11b93b98e223d629dbce67040608dc3888e7e949306640cd8a4900454ed61318e66a76703f48f053578336065c03081b101fa03d472e45918a7e16449ab53b185e608029d7c20b24154eb604e81a2a1b313242e8809d034643649cd48c98cb614b2459c6030f2606142b7431587620c541ee88b311914eae40086bb0b954ea60ad87530a654e9e0c08022a74b17c43fb81910baa21029d1c5710aea13e42d053a189f2164c297420785fa081a9cfc25505294e761fa849ca7371744992539988d6119433b920aa72f17549c150e78776439a9cac5d5270647e4306539389aa17bc9c8c5d527064e3e8fc860ea71b484c30840bf817e06ca9c5c5c10b7615ba9c4c1bb270f484c3065383873a024c0d1538189e212829bfd13b203e10b48a853798a56172a999c5dd21724cca9a1c3c126854dde98982fe840f197c103490f8ba2486c487536f89ea22fa9b1c5d311f54d7e280813ca68b17fc1e08777268924064808970a6b71bbc9a9c3c10bfe204a921c13f24854d462ee8808a6970bd43ac53498e5241ea3e2c7c500154ba69748814a68b05cc40a9343a33e06f2912c0d124494d0632e8200a3b7476c16d53398b9e161c3045337827e1472873c5f121cd4cce36985dd10154cc64bc9280a6531774487532588de1242480c9010a3949fe2fb927ea50317ec940532392ee43fa98fc39b0e8a201a96cc0b325b14c4612783d305294c262fe83c125014b9e33c86a2a5bb1bbc40952d9814e008a481c5bb094521364268902a1eb17fc87a52bf8a62170425148c38d9611bc404848d9186123295cc46f091945fe15e8889873645fc4034317877217e40b98771037a0c5c4598888a54b19fc109529792f2204a947c88312054a063768812a4ff1da440852738bfa03840de526384ee497e32e8204a4b70e842f086bf1011494e0f58300a4a313e42b64ca991f632a2921c72f060548de23784c2a43725d44798608a3d3488426151cf8cf64a5a8c8c5810c21463e1e08811231b467c0dd48f791ee12fa8c5c6f3102545fe8ed82dca2cf25f48a6d1a711f544a640988f70985440e1bf8278a203176439c8806a1ff1ce400550fda39a201a87dc877130543e61e282948a3f147c2e550f78eee204287ac3bb21cf1dac40850e5a1b2123a870c0ef05294366478887e9187230c4ba50cb8cbe0802864c971108e1f2285ec4030b9542e64b988f1092142d613b90a184a61b6284ec65b25ce1d6283cc04503fd41ae0b487630661414e32c8200a06721a44454fd180be4afc20c4d358ca6163a4b7c21d01c9259e289803723d2258245bcaeb15be038456c44a78cb20d1601f82028363012445b41758ace224c03040e5807241348f7933a80eb01040b281950362172a000c0752172000411d9128800334d4253905301ca0d140ba80750ce63f44000903300be214c9249078917704d40114345a29a0004819802d084a05d47e8809f068a4404329892b20d601f408a809f11760392495c58f02124b1a45dc29301ed129e880834580ea08dc85c417581ca01d433990b9013e) (q (ReplayFast.packedGroup 6 0x3f1286dcfd903563f527eec67d0e16214c8ff8e618c8a3f72454c04d08310bd617a822d1152214c98d91ff12824cb494d48a985ea08b498b8645115247fc49e870b25362cb498186631cc23d247398f7d1f0a23b419084151d453d262bb85bf0b8a066c9058f490ade3f6474790db11da3ada7a4c28f276939867a1828f1e9122a6116802d0c8a233c4b0933b0a0e22a44858e6a9153242c0ca8e6111523a2a9dbc199032a01140af42f5a62e3884718803305ea086c1108e2d276e233c99d8e27214a39529dbc3db1cb2199c2bb85bf0b8a2344957870b1ca219fc4ac8e2b0ade07049058e3885eb0bd43338e5907b608cc7168fcd1132493c99642f5806619140cc81950d26003449e8e2723fe49244b0933b1a6a141c72a8e2d05ea01140b253178c8a06640ca822b262e1a4c006893d128247fc924931b26ae388471380331a6a258499d8e2d0a0e395402282fd02c94c5e11586630cca199c9dc8853276e4d5c98b53b9a3fe4cb29abc02d12164d5a9dbce51276b242c743532d8cce199433186451fba394498bc28f1cb13f7601693712566258423f8507262e3f541478fdca62f196c0d5937d1fb14c3e35a92cc9f8b3e140d58f809b1f04940374d8987e611a26bdc56f24152cb633387b50d252926290891492cb06640cb855f0311257e1c283750e5a1b8c48fc1f704ed24261f381d291cf013446cc22300bd046e3f4811a912b06640cd932c8d5f1abc49742df8c621b820d8c67921d1046e32a845b0d4501663f486a28013046c0128375070a09f42e485b700123a0c2528f5d00b2393401f803d276a3c7476981b105be019c2768f9108be11747da8fa50a26247a276c10d090e2cb216fcf7905be3abc9e18f91090e109c6c342df8c823de47c88427095a36220d8c00906ea0e1413e811b1eba0164726803f276a16dc2e484a51d0606c416f8eaf020222e40338453165a121c7c842df8336065c45c806701e906c60048fc51492002408d80591c9a00fc78e8f5d1d060b7c01290eb03610b7e11082df1f6906c669a8899249e40f43208f9080b300241ba838504fa046c7ae8e83004a13b478e804500b23ed40d893d30e163f120d8c00906ea0e1413e811b1eba009474184ed1e3a011402c8fb5088a08b43228ed31d5e0124476906d10a6214498d8fa523fe4abc4a0896512c23e44283870b1f8a06c434987ad04023de420c85390b39080622788b88363199c3348fcf1ef21574227841c80b33d742768f1d03620164212842d247e3de20d8c659043608a41008f3f0cf2225410b40599eba13b478e86591da60164429885723fe495c7e98fc9046e19e410093b1042e0b3479f830b068e1eb43524059821206c402c805d1f4a3be4026930f1ef113b6084821f1a6a226498d88d91f6a13b47bc804d085a017246cc21f1a6a226498d844511da1c2c75793d31f8913b610f8d351132493c875903d24823e4202cc04b00b106c64858437089211347bc8f9124823ed2004c11b06ea0e1413e85c90b6e4edc00481b104ce236425284ed00ce239c4848f51278e0434596490988be4ee2276c5b70b9212940d8826712120494276493780ee040405148d982364edc0048375070a09f40d885c90b6e38d424584a502364edc0048375070a09f446c81b08c8306540cb812503a106c62e485b71c4200fc01e84a5276a1c4473f81b10c8224269e38bd68c8319cc22f9074836339847338e6f06ea16dc1c085c51d160c1c29a8d7a80134edc08d8025001224dc739867d1b1e39fc320822d121206c444c922d263610949ab4909845a00940228e6f1cc2257c73b810f1211257e222822d0cfa48b42278e7b12be236c42d9356921339bc2228e77121241ce46d885b00c1363e00489371ce649049e7493780124edc08d93d31cba1c4473f86731b1e24dc2168e6e926f009408187111cfe013402e885323fe49248398237126d41ce733864d036124de01280451cde398432592b3126e3f4c9e38e7b262e3a2a6c7ce7f06ea0e1413e821b043e08a47338e6b042e1964100889586a21a920d8d3b52556399a004d3b7001206c444a8d8f0e22414e9e98eaa9b1f1c447ac8109085a412a44ac8950e223dd244ac67d245a109444a93c10e223aaa44ac10920964ee20d8c0090e261c447c6400982124edc08d80250362193410f858f11324c6c6c793d7043e19342c7889926362254430810904ce0094829842500b20024051848920e5414e10f864d0b1e2254430810904ce24ac00493c70145363e0d8821f0c9a163c44c931b276e046c012819b032e49046c7892b11da01349008ea29b1f414c10f864d0b1e226498d8109004a363c9ebc04d00b136463f58f369b1f0dd410f864d0b1e22649278267004a0e1413e8f8127aa1fa42e485b7094a3d3424584071b1e1ce46c853d59ee2110c7a65053843e19342c7889926362254430810904ce009482980a3001201629ded3bd1eda11247b853bd886610dc7c45053804a414a839c8b91ed9414e245864d0ce64f1c83a821f084a1144495804d1e993b6e3a281491db5128e962805c83634edc08d8375070a09f41c084a3066606c49de80450cb2414c8398302a77b0bbc74c8077277906c69db823703624f4e0cd819724030a4c07d41b189460424133811b004a3a6403b9201045200940d853bd845204241338025277a) (ReplayFast.packedGroup 6 0x16c429885123fe015c99d80791f7a4294767467b84ba19744a281650212009c33d8fa1033606647ac865d0d6a16dc2e28fc110aa3dd41f988b9004601140f6852f1d9e144c36c84e71641215602692c10499059633f82011eea0134084802702ca3f0442a821b04523cec4ac8a491de92156337804d0332065c02e8851255e24544548f491de905961008f750faa0f640b283d7102e20aa1ecc21b04520f6c79d4165809a0424013805d04be215414188a70571038e75b826900120dd41c282770cba251412e81651db6490433980090cba1ad426386bf023619cc73d8f711f62009c084804d0cde3644961805d10a221549578863114e245445485f525a63bc437282b90e2e08dc1779373128e3aa479b91a300ee038c1ec81b89b23086c1148d910d49267e33986f882cb3adc134800906ea0e1413b865d128a3b6c7c285c50aee19cc1ba838504ee002432e86b50b6e0e043ee852d084218f437c801b0fba19cc0048375070a09dc32e86b50336065c41086d902ca470435384e701ea3f744cc82b3133d3e16339865d14d13b6e339800906ea0e1413b865d0fa629a611b86a482cb06640ca820502ca1a845468a8f14d23b6c50a4eb784d2002435a8375070a09dc32e89450336066471a8e490ce6490475b8e431f0a008c31e804503da389c35285130f5a390c71c821705de1e1c7128e5900a216427c2ceb7248219cc32e801b046e085c82186a506a21f4c0cc85bf06f60e042e281971ed315ac77dc18906613ade22d8422928b109445c89451c7238d472484290ce61a8c3f48e42928b10944a2842d08863dd47b889658ce601624a2c4251e9a3d6421b86730d461fa47aa426984d225144b28e61884a22e4730844d088a10e475b4e619c7210ac71a496584d22594222844b1ea1259671e843d1c6925161348fd9088a12e63858f6084d309a4730822d12ca12e40138109128a3bec5a78669009a01744298851263647fc957894111523a5429c870b1ec219144b086930a0e41da77dc94504d2259474a844f24553b9e76b8efb025605ec18582189d2b1c2c7d44e158092012c754923d1d292d3e3858f7c928b09a44b28b4f1c2a3adc73084b9001219741168945040219fc32286b5004e1bec773885323fe4acc23f86d89dcf23b41498ea2928b00241348e6112ca2d3c25c8e151d6e191411686871ee219f445c828f1f0a3ec479b86670f6e25144854eb79eaa08047a64e1580121ad4730826912ca2d3c25c8109004e19741168669009a0174429885110aa4c6c42f92af114e250445485391c2a3d5475b86431eca066c0cb87df0db61b64416825d08fe0f5c49b82b926aa3a7a75bc6690332065c34987ad0a123da448a81891dcd3856730826912ca12e4084822d004e19a4026805d10a24abc45485392636250442991ff08121a1c322896125661a4c283847f20ee11a427444b9845a002435f8e7b1cde00b43858e8704023f3425c8e730cd2013496088a8897300b426382011f9a12e47394b4f92ca131c730822d04d2002435f870b169e39ec7338e87005608047398669009a3f3402e8851255e22a473784b9809a19a470a822d031e4b0c02e85f510a64f4c8ff8e5d096a12e25a7c70b06ea0e1413b89651cc208b41348009004e04245a7929b0cd20134871805d1e42214c428931b23fe4abc4a088a90a723c0432289610d26141c3d6872d0a123c943d78eb6969f08b42e485bf0b6e17149378201169e3c848718049023a3aca937d26f1e293f3607e91e11fb925964b287151ced25962e485b712ca127c004865d26fa1c543858f9492cb398486d822d04d24c5c94d92891f9a1c2c937889926361c544b28f94a62f009c116819b032e19a402692c321c6001408584ad1e42480474c529b845a1a1c2e485bf0b6e171483f90e30e1601240258f7d1d463bac1778415063e091a937c22d21c61c2c0248fa927a63aa24b2c02711da0174025896527a63a5286dc10f021239da5a7d1e1089e0e141ba837b07020a547ee8b1b166e1a1410c841d247a1574198823306a609dc5a7829716553f7608181091cb939867308fd98e1639427e2c077020212f49904e61801238d41348e431c420bd435a819b032e080471c86690cf639647308fd901f638940288fc49fb33f1402882931c493f160cc8197122a10647158f498a720622730c0330c8a237c8ff924925661dcc23f8e2d122f197436c467b8cf60a3a3b9c2211f990bd638a8e3c84d30bd471a8009045a398473782690e161c547b08f510d6a3d2442892af035e245c7a6867d24160a3c37c85391ed2203433387731659245e334824d122e22a47b48f650a7249ba7c2c0090cba1ad40cc85b7070217140cd8d8908d2008c33e80450c7a0a3c29784210fc2257a7a4c8ed27823a7a134c22d04d139862bb80090f5a1f043dd87b51cc13ade1168e8f1e52438c38580491fb24f4c75b43238646061a730c5b70b8a3cac7b28f491ed10bd62bb800905ea1eb43e087bb0f6a3e141168e609f0b16dc2e28e311caa39647a4c65b03561c849a5852e9cc3002417a87b50f761eb42bb802d1cc21c2c7a492771f0a3e027a4cf490cfa1a047ec4f858b7e17147be8f85102e1c8448e4e61805a1ed43dd864510a647fc4b0870b0afa3f143318e609f8b1c2c016864510a647fc4b0850721b6214495788a91fba))))) (q (q (q (ReplayFast.packedGroup 6 0x194c7a8424180f209a417d83d9004e38f47b690db1ed2186c33c82411f2a19b402680090caa08dc7a88217085a017442892af115214e43f7885f24323bb40e08f890fb21a9242fc19906f60e040cb8efa8fdf4dcc1ed8eed122a3e7230dc04d043608a4799937307b63d447768f9d085a2922120c079004e38f4004826905f60f6432a861b0436087c114800504823cca30dc0090d6a09a403c82fb07b219cc37d80271c7a436c1c283750526049c30d8277046e2b6a290cf4d095612b47b08e9f0d6a19cc103c2930df5009e01382071ed2132c290416582ca39ca290c20705f61484739843300f2436c00487ef0cc619b43378e87051e3a3a3f7c04d1fe91486134807905f60f64013848708fe002432a870d26fa3d82103c0271c42121c71a4027801209a403c82fb07b217242db8027093e23b402dc65526f9009e004826900f20bec1ec8655004e109421993bd0e1a25947be402780f2436c004826905f60f6432a80271ce6016c10d821f0452399c1208e6a82cb12ac743405b809a3da4737805d10a647fc959870d0c2a3a1c96184ad27a63972013c26900f20bec1ec80090b920e141ba85b7004e016c0ef821f040e09dc24f8f4d10ce042c7b0405b804e01e486d826905f60f6400485c9070a0dd42df85b70b8a016c13b907f009a05941148521196905960858c9680b701e4004826905f60f6432a85c90b6e127c02d8237177a08a41208f2e80b701e401390db009a148403c805b21b609a417d83d90012059411482370b9201e42db849f1a96134c6a84165846e059432a82418cf2108c35287ef08c9059602680271e563c348ff885f256624dc30a8e9d082e0bbc2558f4280b7009c03c800904d20bec1ec86550b9216dc12e826100b6214c42891ff255e2a1c65a849f10ce29a410d82411e5e01340b24a698e1a3d845348f431fa64ec47ea4cb58b9216fc2db85c520fe3bf4026823b26e60f6c77189151e512a1e02d885304c209740138079001209a417d83d904522a1c65a810b02ca325e790861ba55a219a0b2c10b07da47fc12e80270b9206542db849f10ce3d84959861b0c9e3f540b28ed7046e325a65ad1ff04c209742e481950b6e3c1c24f8f4d07d64acc30d864f1f02059411b8ec5192f325c0468d7a950f08a403c826905f60f642e485b7009a3c1c11b849f1779016e03c90db04d20bec1ec805b009a012c77593731e5e08a4030405b804e01e486d805a94d33c847a183e11dad0f662e48199032a16dc0cd8e7f1c923e347ba802721b610cc1f6804d07b229a41308f19093e119c7ac8cb5150e2a240468023008a3b3c7868d7ba3fe20d40a1840094d339fc7248f8d1eea436c1ec804d0866009c2e48199032a16dc0cd8a691e32127c2338f59196a361c5448023008a07dc7678dc10292016c962840094d30f640268433004e066c0cb821f021601747dc885310be24dc9008eaa87b3121c7ac42fb80f209a417d8f8d07b21c347dc495f809604ac02d885100ae42da1ecc07904d20bec72490db1f1a39fc0cd819907e6008c01280090b9216dc24f8f59090e081c78c83d905de049c57443d98d6a19740f686dc840f10fc1ec820685f701e400482fb0caa1ad42e485b7093e1b6217dc0090caa01e42df85c512be08ec9ae904907b615bc9cc82fa92bf43ac6bd923f08aa172403c85b7093e066c0cc83f30046009400485c514d239ac7378e7b04524d5c42991ff26763a2c3ee895f213a056c2974a699af648fc22a80090caa066c0cc83f30046009434280791e923d447998f8904524d5c42991ff24924cec1038f99000a1f745344f499af648fc22a819b03320fcc0118f490e1a3d827a4cf490e1a3ea27a4c487004a1c347a1822926ae214c8ff903d095e3c840228ed69db709dc36f4d7b80f238f4476c70d1ca1107e3868f5087b347bc81e407984d23b6c73f8e4900f20f641f9819903361a1401180451eb23c6410f8d3511324c6c20f93c11d55107e20f88ec87b309a476d8e4900f248ac76785bf0b6e1714227852f1e92086c11483d91e761a149ae8d7a9e9339fc2128f59089e3e842898109004e0184429885723fe48c47e98fbd033606641f98023089e3e8421280090d0a482c29c858d0f5a257a03cc2691db601e41c2837b1eea3d247d84fc584523cea77ad3c91de93ec61348edb1c9201e47dc8e7f0336065c7ac842d1f8a4eec7554edb8cf24f041c2807906f60a5410a838506ea3b6c11b82769f0b232c8cc4f69804e00b47374edb80f20e141bd8edb1e934f0414a4edb9db600247a48655248206642df837b070217140cb8679042a08ec10c86a30fa61fa47b44f4989ce2cd2591cb231de30a8414d8b28966b06540cb81d096472c8c1568b349db71b7c0044eb78cda4b0a6d4c21f04523bf26c8c4bd248238e2590d2a30145251e27391e0928b0b546d448a786a20c0a071c7eb0d4901e600486b500f2038c42ac6550db519ee9ea8437085a3d52103c21f1a69038e004807904d239fc7248f5901c6081c78c8d3511324c6c33d88ed20a519ee212842d11723dd2103c65d23b90596022820681c71ad410d821f04523c6479d867f0cba4f349e8801b0c7901e60048269070a0dd412e82770cba251475b80e31cfe3d64013810902ca3e8433d821b04520f6479d8fc10cfe0bbc10b89591d560c2c77a80490a86) (q (ReplayFast.packedGroup 6 0x3de40268f5d05fa3c7401c8909084a087c02e400989763b4c1f981050082002225dc2fd1e3a027c7c8890908a23ed4113844f1f4a3d743298039084a257483688db0092216c75793b300c10bf617e804300110bf617e8fb50976190411b90a48c830bf47da82371212109417e8fb5013e3e4422d8fa508a23de422f8e4d009a12ec7698f5d0a26190432c820505e63cfc57f92751f9d2bfe3dc85908c831eb43e68591000112ee04f8f9112120bf47da845f1c9a11447bc804d1eba116c7d28659084a0dd41c08fc926e2234446d92af10b609347e7867509763b4c995821b040a190418144bb9212027c7c8845b0b8a16dc29693b685fb242404f8f910b6e171425d8e4d08ba0bf429693b7013e3e4448484bb1c9a11747d282fd1f921eec7ae85110b8a16dc29684531ef219a4322842503320dd41c0819b032e3b4c01b895d001a234410d92af03823be4011862f157208141818351030d0bf6484809f1f2212ec72684531ef219a422e8fa51eba1914212823f1e7e1f0417e8ed3001a259c10d853f0a823f3c90c8ef885fb06640ca82fd02b912ee25d8f79128f0fcc08244bb845a19a47ae8645164a242404f8f91032a066c74184bb1d5e045c4a380c689773d744848425013e38640c78103009a00b402e92c310a6214425d84b523fe4abc46988a89213027c7c885c90b6e13c42748123094909062168416820b06640cd8022813f2bfc757809f1e3a2c9474184c70b9216dc7ae849d007209047bc84ad084e041c5b08e4d020a087c79f92c30cd219bc7da8fcf04760f6a082caff1d5e04147ae82411ef2109c028809f1e3a194c26385b70b9212745928e83032a066c1118175165e3b4c12e80410199090604f8f1d1eba194c26385b70b92127457f8eaf164a3a0c0ca819b048203f45b08e4d087e012458e8b2f04ba03340208ed302ea3cfc0ca819712112d861c28375032a066c01d827901992c7610d809f163a3c72120c4c70b6e172424e8f5d15fe3abc04f8f1d164a3a0c12092df04ba00ec7268105087e0124597821b163b089c1118fb5163a3cfa597c65300722cae96392aa95ff027c5928e83098e0e141ba8279022a09062e481950b6e1274065409f813e2bfc726824107e63d742138f7895ff2bfc04fcb251d06010c26381990336008c1f98f7916563abc2568a8b013e08d411b8466813f066c0cc8b251d06010c01185c907e6131c7bc8eaf095a16dc24e92df147a047c72682291e7e0f6c04f8b2f26e6119a597c3f31ef216fc2e285751df2152c5544b2b964a3a0c02184c70b6e172424e811525bd09060cc819b04812c960448026963b4dcc33c85bf0b8a0f6c916920b08aa15ba57fc43f1eb92be62ff81ba94d301149e64a498bc20e844044a2fa34a0f724b2c85f096212b47be486d8bc2202242fc5c90b7e16dc2e28ea51d6612ac75147db83421f6644189771011042e219810a8c831f6c35244ed90da052a1ecc2f51c910bee3c5856a84d303f459a42398072194c5178d3480f308e403c842b08823dc211ccf4d1eb210d47aa407980f23dd20b2c4e71331009e013864100b501e62148fa080b700242e485b7093e0594134807900b63e3203cc02704d23d440b2867f001206642df85b70b8a066c11c821700f2197401f820500460fcc7b689c104563ccc1ed8959047e0bc41a88f9d1dda15d47cc8ec70a6a152c3d785191c1101e61348e7702ca08e41778ea50202009c7a880090d6a17242db849f070a0dd40ca85c504ee1f64002822100f2347c01e82fb1a3a0fe436e8d230cb614d211cc02704d239dc00481650d6a17242db849f070a06641ba819b047208d413b87d907b2008c31786dc87b300147998375032a0e0401e80651d8e0bfc5eb82d11942025459242698b9216dc013849f070a06641ba81950336217c0868965043608f411a827714920fcc011806500d20f64276843d04d22b72276cf591e3209842764a498e2a3d6478c8f75090e00cc13086532556109c517d1ef2565259638a80090b9216dc013849f02ca016c177885f021a0e140cc837503363d64243896507e6008c01f82771e3209845eb49659d563d640cc819b1eea109c2568a931bba2d84033802290bf059400486b50b9216dc24f87151cfe107e32a86d882cb25940b28e7f0e163a1a0b2c02712ca107c11a885f145e172401385b7093e259420f8375070a08d413b885f149204340048af900ca05945974a498332066c1f98685004601a4916441f92ca107c42fcf950e163e3220fc027070a0dec0cd8197083e00fc44a885e883f009c4b28a490b9216dc24f8009070a0dd413b8af915fe1a14534841f09da019c916441f883e3d8257fc5c90b6e127c0b28d8b1a422bfc2438e67044239fa57fcf5904423c020b2c16515fe121c27680671b0e109c21e8f7495ff3d342558f6095f306640cd8023150f18bc31c86dc949309745438a490fb12a1e01f93cc94d31c5473f4a49945e39fc3848e86945f09843868f2092cb009c1c2837b0336065c11e867910bf085414a811901e91f6673b8261000909a61348e6e8c371ad496a43d996ae2bfc04e8b2a85f701a40338af9163a027458c426984c23c02120c03f004501e60cc819b145e008a013c079004e38f417d8f6d009a3da486d8e7704d20f6430d8241000a1f642168f508fdf0b4c68c47d99256) (ReplayFast.packedGroup 6 0x3cbc329810302e9219608a92da9087214c4289249255e105c30a866d25563c823bac7f9004d12be2558eb6823719e433d811b095d1d7602b802706ca002225cc1030c8112be257842d087e3db2257cf4d08663d421b2c6550d6a073e36c80c10db5038e02b9241039e015c33b80270086010402d80090eea0d9408784b90476038a1b2c057004e010c0e78775004a016c3ae83db10ca018442991ff24920d9479588431df90d96013804100860dd41c082ff0b8a16dc297802500120d947808fd3095e3c9423f87dd21390d9602d80090ace0d94826825d253e3d92432cf551e2a3cdc32981748acf194c2b3483395c2052456b43db8b8a16fc1ed475d839e1d721edc23b26e60f6c2b792068ebb009c02180411d763b043298ec7004a015c02d800900c2214c8ff924920a24aac23f825d10ce009c020870d1dad12e67a88ec7000a3ccc4998f88839f43ac02bc057084a073c21c844524563d320e7c057039e3d62100c123013d073e216817d1ee9063e021802280af015c0138f5900b6065c0c783f3020a01040218ecf1e32194c1008175039e3cec0258ef4840303f408191e11d55073e02b80271eb2063c1f9810500863c6432980411d9e00b402d805d02ea214c79d91ff249225847e9895d03d2141c7de8fa1059a1f9c371418f9eb200b402d8009032a066c7ba804d039e3c641398043019a03140c7847f093201747c6885323fe4acc08a86151d5612b496141cf809a3d640cb81cf00823b3c10080fd02064b6c75542018ca60134016805b0012065c02e817510a6214479d91ff24924abc4b08fd312ba07a42838fbd1f420b3432d87e70eba1c847e089151de9073e7ac8653005a016c00481950336063c02e8b2f10a609748ff88d50199063e07e810f013e3e3202bc18f07e6015c012810480af1c540c7802700ae073c00489bd07e6016c08293d30082010c74f8ec11e020124081805d10a62194924889f1ec9073e25c80578e2a063c1f98027020a010c02b820101fa01541c2819506f6065c8f08295207648141238353039d08061f98105008601049e9828f0402143e0818ea4840303f402d8009032a126410080cb04ba040c74c8f131d510a3e0818e9080af009c0c783f3020a010434286450e2a016c004850f00ae3b1c3858ed704023b2c596828f1dbd015e02d818f07e6041401380430e2a0024030885310a247fc924805711a63f4c46788330d6a24240028f991222196c9ba490980b600241008f151f5a227e488865b04ba227a419c3f3020a010c0208055070a0dec419829520764814123831f0d0a24243858e951f2a3b9c2278539083920ce068870b106524260248e151d4920ce2e485bf0b6e171475989691f291fe608a819725b5063e01389ab031e0094016802b0e2a00240ca819b137a03341398f00831f015402d8009032a066c3fc8715031e03f4063809f018a234c12e827311b62c94031418f8e2a1fe402d80091066013402e885323fe063c469c47f121226f20c7c05b009a0174429924923fe002404481950336033412e82731222063c780483380b600240ca819b1eda126404f8117019a3a8c12e827300923c1c02e889312211fee02487fb022a3a8a3fcc0090d6a016c46987f908fe02d441991ff12121c544de48d38086022402a805b0b9216fc2db85c504ba02cc41991ff2492244483f8f01031e040c0878e992782018a419c8330ff7066c0cb804d00923a8c14980f28ff3010c020808900b606540cb80cb01fa1fe4429805d009a012c7a68ec51e0e3bac322817527923cba3fcc05b001249243fc8ec11e02191c0f486dd05ae196c7b247f9a3fe00240c78ec51fa63e0432d86dc831f19141f5805b031e0134334805d25862144957841911a61fe43fd8e1703b224ba592c89b122126ae4d580fd0b9216fc2db85c502061c2c8f08eb29357009c4d58b4f0112016c0c7804d0cd24b0c02e885310a247fc95784190e16386c4698f60963b097406648d38bea191438a92b308de234a4dec4991ea126ae01684b892d3045c8f049098c8a4aca47ece990ae63c82320c4bd258512ee904880880b7002410d84bb00b61904116821f1e31016e25d805b0436009c72482fd044238b241ac22d1f8912ee10d84bb0c83009c17ec04305f912ee02d821b0cf212ec716821d01c638c225dc21b1b5219e4071c65501c5114e41f93608647116c4b442fd8cba09cc1014227856a26aa0a2c11f004d027e24c92de80b7016c048c03b004d016e048821b00da047c02d4091824a086c0364009813e3e4448482fd1e3a0024726845f1f6a0884484809f1f22002472684531ef2117c7da866908ba3e947ae82fd1e3a194c2128199032e024446891ff255e24f40e08b2d26063be47e787c106463cfa048c909013e3e440048e4d08ba3e947ae82fd1e3a194c01c8425033206544b0895d0a0e3b4c01e815e80133d7417e8f1d0ca600e40ec83eb1212109404f8f911c32063c0048f79009a2cd407e84bb10a6214498d91ff24924abc4a089612566175c320857708b63ed4334822726064b0c20c8b2f03d217d423784f50e7e22fc46988fd012214740a288348c833d7417e8f1d0ca600e448484250976214c8ff89610a0e2144957924900123de402a8fa508d24dc41268fc91f9e195c3e686750e421a943ae821b137912ee59a80fd0012))) (q (ReplayFast.packedGroup 6 0x46e215811a8363117c0d849118fbe208a484c443247523f61ce90d891cf10dc473414d806e0532476c6531e1512a621884a891ab10ac97c45c58ea61712469c3bf25b909060268240919f13249cd48a78202412a44fc5ff231d226e1d492528eff00e43bf4899806e257242fc58b1e1d20f61f8883c89ef0fc427b447587de11d241cc3ef1071177e1ce85de8b7f17fc2df4529877614a211dc3a10475210e01c90508ff7176498f47f988864dc23c4c0371fa5069e2b081a68eeb1964821475d80a62452071c2eb01c5129e12184a68d7b4c2494591988d5f05a42b746418ba2136c30745df8bbe4eb230ac2fd0cba08142e4c1570365171615f8159114d16fe1e088108afb0e842f0887b234e0684921800a8acf05a44fc45298bee43da290c5db2705143e2ff91a312f206e418888108403177c10044ed8be2183225cc3a9032a02dc42c85b5036511462f685d50c190f6e8f981b887b301dc01784ec871317cc3fb860f251a248437291a325da03440dd437b8c1a0d96945881086c30dfc1b881eb04f10cb614a807d00450bd61d4835d03d6440c929423b8bc2068a100c0950345063e3c4832c82eb0f5485d41458cb64c3a08dc02d0c8a19a402f891b10a621448ff92af12c215f44544105822a4cba071c13316b5027e8ff924906c101e60cc819b031d01d633e86f880b7196c99f404980ea012403c8e43013e38f407180270012046c71c8e3508760fcc02d8105097201047168e2712660f6c718411b81c601e4024809f1c7a1dd47128075004e016c00484ad097238b471a8e431c7a10bc20485bf0b8a194c01c84651a7a08ec71889331c4e148c715856d1bc1038e03c804907b2027e3ba8075009201e4721802700b600241c2819506f6126407182950236392404f8e3907e604140128041008638d473081ab1c4e38b4065851304ba1dfa04fc04900f2046c72480751c86009c21a8669013d046e0048775070a0dec07182950d6a009c24c841e81c71dd403a804900f2009c02d800901c612e408d83650401046e33c8215047638c40138e351c5a38947218199033639441428d91023638e42148a5b1266008c0208e26823738c471a86791c860dd42db83810b8a0fcc0828451008241d4713852f05fe3954289894481c7012403c8e491fb2003c0044091822a009a03cc1450122016c0048199032a066c17a8425004e038c96f80c50a4211fc12e802307e601e49e2823d133205d4147811a85eb02440374079a5be00240cd8195018a097423f852100ea016c03c83891e323d64147c653051d01d617a807508ae143a1b1c0bb0db10bd603a804905ea113c22a83d885eb012403a82f5247e392217ac049004e0d8c17a4075804e01d41b1c123166901d61b1804905ea01d40248e4906c70d8c287c81b004d0d8e03a805b0332066c1b1845d0122143c7ba8f8d00464f147558107095a28f403589a68a1f00242878145004e14860ca819b04e60312287c027084a016c08f8389832a066c063847f018a09741c48645051e4a221c4c7151ea10a3e01c828e86c701d40248e391c92119c3348049004e109404fce35013e06ae0918026813f1914004849900b6065404f80cb004a0104021825d1c4e38b4031877f1132492428c924f127a3954349865b0f5a185203ac0490a1e118471a845b1c7a38e401384250012195402d84b90a521fa4290807511da1c841b18593035501d67188e2d0072194c1c485c903320dd42df83810b8a0c0472a904d1132493c4b08fd30a0e01d471345218012195429483ed08c2012472c866f0a4114a633c823b208d148623080491c6a002401384b91c5a00e43298679084a195402d8e310fd2148430a88db1136018c2b3825d1c4e14a494f46158072194c828896108fe141c99f45219c62396471681d906ea0e042e283011caa10843d9871b05a6413453a88910d5e18f2287c0090caa19e402c41759ea2041c74f411b800a041c74c40e38242027a031c0390ca64aaa02bc2950429012600480490a42046c02b404981c6251c03180e30a1e3d34013805b001206540cd8499013e045c06680fd1d4609cc02481751e0d143e03185211eda143c29080630012015c01384b91e0e038c02d8f4d1eda043c3fd81758056017442991ff032a066c597817520a114861f980e30209143e3868f7c80c7018c7b48063005600b478080090972015a031c04d01c6016c00481950336009c031850f0932027c08b80cd01fa0974139805d10a24abc47e8b2f1d3e15cc7b0450f80c6009c026840901c6015c02d800909721fe4287805d10a24abc47e852110be25942b98f948a43013402d805d10a647fc0ca819b2586210c336825d019a11fc8288f60897308dc17e4063804e002402b865500b61ad433986d90db611fc24c825d04e6018c00484990ce61ad437d82930972143e087850e80c7013402a80631e02043c02e885323fe4acc30a92c3095a1bec1498e988973013402d805d10a64924204800925562cbc30a8f510a424b0a147d2b323de4aaa0bac47f1639038e01380430082009402b805b00120e141bd80e30cf21d7408d8775052a085411d8175009a12e4147864100be219c42892af11f919067b08e9f02061af2147c0270082009476b828f1d2219b432044b99e863a7433684b890cf159c98e889882eb3d347628f071d46) (q (ReplayFast.packedGroup 6 0xee459251d38e7639da8b3c23b23a6202287ac5e122ce43d28f0c3bb250121f643d81a085b321f445682d8a35321ec8d391b305aa002a8d2c6570eb1463e00c806c91131784444518d8e9e18f27aac5e107423d5411d4b6980862da28c5c221043e400a894c3f70a59440e021804105fd43de1db92809b0f1bd46c350eb8cfe1be2871c0cf1fa5436e18180450601436600f801b018942ee2ff83c10371143e1e0850e95f30f0457c50b782b6483283bc5e3094a170429a4acd959a1bb4555506d9fa600fc17f458998ee319c2c48c4286770cec619506b84aa02b485150538cb2195c18250518c6e18c43d3504b8b2613e490650498cb61b6a823c155208707f4182503d8d061e9a757ceaf10253fd6300881e9fbb0eac6c8815912253f669a983c10bfe46327ead2db05293f4e17f8f9d04053f3e32e86da902b1ddc40a4fcd8ea21d2c4b24fc990024d9a7e2c4f90b263f062f1852c9ec325e47b087f70772064c8d1897915f20c4c06888bd04920a527dec17f0045137e15784de9f730ee46ee4313877617fc2df8313037138863ff8e209f6b010402183049f63178c92a4fad8e6224ba05fc5e7075602fa73fc3d5030a39fa7d4c5010b953be61e68ef89f4b2a640114fa18ea639827ccc7530bca3e62489cf9d12260bfa754c5ff0782468c4bc8ea89f3b0bfc32f8302965f0afc5974f9982b23e327cac1f306013e460a983029f1b16548d44f898c06021a7c0c78d06613bd615f8ef49efb178c24e44df89be2f7a7bcc603030a021a73bce7713553d564418f549eeb170c2da852e9e6718148df45f98ce63cca1edc5f907b53dc638d84529edb17ec8944f698c6a18e437c4f15875207dc78a4f65874208027b0c6e526a53d661d091b289bf0adc26f8c329e3313fc3c2874b1c71137e1ef84de9e1f1f744114eab9b521f5c4164e9f878217fc75593529c63117c03944df9e320f9c7a4824f01fa137c71881eb238207444fb8f0e9c63137c7a480fd1d3e07440ca8e3110b239263fe88229c633d2407e84df03a23a7c10b86290c6219fc97692db0752471c0ca88230db21ff43938e59236920d641a8e49045638c274fc4df104231ec5d491ad18b9137e63c81c909be3a7c5c544df9e92137c41181970ffa3b044df44df9e9207240cb8c7910423d6426f4f5d87764cc27acc9f71d293326215901089bf308463d83bb171631749988cc88923137c2484f2181123c8274ec3a10bc23a727aac97710153d3601d806c9e930a8c5fb4f4381fa074279fc6d925c93cee719822b1c953a7e0f583a907423a7c44d82ff0e5e04fc00591d523653a7e2f083a106fe0d848e086bf1d3d33262f083a1075221e44b591b304763324404813f01120c0c35f837f04f93cde4b686a51e6719d440f4a758bca29d2797c3a12366220c9914f2b8bf20f0429481731d553c1e1de8f069e530b9c1c54f258b76021a790c84b04753c761d481f702aa0bfa787c0bd1e1d3c6615b8c329e2b00ec13b4f138032062a4a1c94305293c3e1d481a5015638b417f45238072148a786c12f06093c2e01e83049e0f1bbc70d919f26a538ae1e98e2a9e0317dc4694efd87a246d277dc0bd04ed3be63c98ef5830a0cc26c8c5e51b213b3e2ee848910113a5615f8e9510b21ffc7674eed8bc64afa19dcc2106762f12775d2d10e8d3b9e30283d524393b8e160813105fd3b7e1ca88069daf1e7c40f4ed382d206e2767c85910022592765c1eb02cd38ae37b86f51c553b1e3a881f306093b1625e8aaa9d831bdc75dc6831b513ade2fd918a9d5f348c4c24eaba33e06e2754c5bf20d606e2752c5b10b821292751d353244a2be274fc0891d3b20248ea823a920713c42d789029d332004129838a9d2b0ea40fc87510601386e2ff8e1a9d23143c691472781861c9a747c3bd03753a2e0cc82c123693a1e2f083a11cee0682741c69b0ea21fc273fc79f066102fe0aa80be9cf703541de8cb4916b22d44bb4e77a3aa002a739c71b0f5e114a737c1ad01864de2735c7570605399e0a78155004539861d592f49cbb1ad413c4e5987520dfc17382769cab022411d4e5186fe0dcc1c282809c9b31bc0b98ba89c870dfc1b983009c7b03c40114e3985861082229c4530f1138d61808303008a080a6c6c6cd1b1933263978753100e002c2ec8cc8904b1e2c4124e2d8582008a715d1b5058618f258ec5e3163a14b23ecc39f0bc21f644d547278bce06ca340c47708f2096a2b1c7fd250a172c34087270ac61e9a140c281071533e61da83b119f1389e02193009c4b18f400f80f69c430b0c1c54e1b81aa06ea13fc27f060d37061d48dc09c3301b42334e17803a062a70ac49909dd378690584629bbb035c2fe81ba9b8309e4170c2e1071536a630283d5103d36460ac81b29b170ea42f380c303660bc40b34d878dee18f26bdc0971aa313349924d4b84a60c6a69ac5990a65348e46683dc9a3f002c09f872f0a6532d62fc81ba99430ed40dd4c97875a030c13e4b618dea0c6a5a7c3ad0186471a597c3cd07152c960b985f903712c762e0849c94eb0ea40ac80c3036528f6365935093f316640ac8532937b07cc12349ab8bc24e0a4b4c9070bc247549c14965841e18f213fc37f04fd252639a894892bb07ac1234947849e09e2495c21f125503a621380e8928b1f7c41649158fee4a3230ac5e50c29) (ReplayFast.packedGroup 6 0xb5422950ef8bc643bc29a542b8dde2452a14c4e501aa5092a13c39f0d9a12ea715c7fd1c5550962f985d32761508e2f984baa8430e948b3541f90f6469c479892900150cf619e91f2a83b00b43258960a557098c10f92aa96d30bcc5b4541b875246d474c86fa9127224c826461d8c3a1d1aa0cc21b00bd16362a0858ca5a34b440f44ffda21e44142218ffc907f20fc20354178b8216cc296517da2d645f4288913ca82b047c25043658be20d92a09c4e109ca2d5a99cc79323f948265c98bbf15b646b45e5427f875207ac13f48c98bc218248fb800a8a37248c43d91a704762924044920884eb232436c880104e9120676f87b307b90da62c387390bba1fd427a85ed2672248449188ff234e146c403880306d2120445f54119296249aa07c5d515ad503634a8462a4ff0f0493f4341871e0d02a05c0e123d13ade2f685810c1924063fd874512012d861cc81a0837b0f040de411b809a046a4fcc75313f1239e01588e68b8b095c5b04503877e3ada1c2c3ab0b890b26164850286eb0e1402486bf06ea09f24afc02b000900a6014895e87130f041c442658f62099225dc5d3097550261d58e671c5a0c1a98bc199262d4b2e1df8a22a52f17c494b860c91771d4c89493a9259622ec2995407989215fc63a5405a7d24f3c805843d204d19ae2c5866aa8070e7c4034661873a068a0fec1fd0cc150062bf858515694ffe50d8a1f0e72287295bc5f3256d47568ea9328a33b15f411d837f23393f86161874d0841258e1da89629d1f03547474107820604040838fe4821b043c0868fe0a79b4f3430753fd8d0a18f29fdc1bb020e183a81ccc7f0b1631227f5d3fb1fd6042481c5369a6d22b9a888d2190ad53fee7fd842b1ff9442e885842d22214ef69de9094a7d74fa480593eb204d4fee08081031fcd14c62e085b30a610d961b2860ea52f4a5c49053f98ea614d209ac13502bd4fde1db8914a7eb3ed497053f3857e085a9f8c0190582054c7e94d91875636429ead3d515cd491e27e9246965f065c59753ef82be0c1279dcf3b045208b479e53e9a7d24514216915aa7db4fa480593eb8856404a9f4c439088a44b29f3c5d30b9e2af29b4c58515d94bc67da92f082ef4da40bb53e5842246dc81a53e384c609848305121a24208a41159026a243400411691208caf195c32c8300a7c3174c2e78dd8a7bf30bc2bc8c30a7bb31ac2bc8c7286f717c41bd53db8fbe0c123f0c7e1060d4f661d58e2d1cce0c0a9bbd37706094f5e3de891aa7ab162c579404783e2011a9e9c0b50045491e1609246868b19741a242df8c520b7a9c3c5f3270e06da941c75506013e462e985d50ba232fa5b3c5d30ba22d9a079c01701e514969418af28a3f149428f4ccb8e9a3e4240fc5d30baa173c665436f86de207a9e8c87b0bbd4f3e8a79169087240729e6d21303714f262f9938703714f162c38b8685db4f142c0858718c90b8617682e0a53b1ff415f929ca78f2eec2c58bc6a78b31c42bc8c689a07174c2e88d02a7870eac0ca93c19c5a0e2a9dec103020e40729ddc6330c521d5a9dccbab0b0e2e929dac58717814ece2f983b52763183c90981baa75b17cc4874df78ba617442e78df6a71302dc0ea537d8be60ed49c4485f90be31c42bf8c44a6670c0c3908e6b9f3a39aa991c8f30c214c862f6854ca31b0e7c99947498e924632194c1970652021a3b0d3410ec21282436c3a110f6469c11d886d01124c82444c73b111139368e688089b97393461047598cbe1d626e3cdc72646372a6e3c73b1b8d219e0168866a557017c44992aa86530ca41c54ec786ba3b1a77dc1ed1df50ca6194937ca7370b2c1c5537d826e4de639482ca991706440c98c8a8e4f0eb43935375830a08c22e4c5e5075a02f42e45275a4ea483240ac3bb1029386e1df8e1a899b488426653718c064cd29b3c3cb249d4d8686593410ec241e483b4dc78e72371a9aec04504ed4d5e1cb875ea6ab0e5440443978f0a13fc2b5424b84960e5c1b6480b8736202a6fcc629043122ae2ba859a85bb221c45582dc9b1b36346fc86cf1b3d36363658d8ca63f07b498f5351a352221a9a5c1390b954cfe2f184a4a6630214201532f803a03da960c78b25814cb63c6881ea64b178c29a53238e7e3832990c6bf02cd1c963928758a3df0e848f7531f818209da974c72b0a020b2a921c3c5074a490a757c3b71d5d140e281842086330eec9748318862b0af418a531da5ba204a18ac33506294c5e3ff82c907154be600e8019018d4bd600e80c69d47468c4bc8ea2a51b006497048158bee20528d9d1b3001604fc94652e5873628f296fd20123aa1fea96ec3a112fa2614691d1a91a45133623784cd09854b560f680c102cd4b4e07b8086a58f00ec06352c5858a0cc2960c59526690b3e4b58879073246cc167800aa57f0edc1a0c34107b94ab6462897924fd3b5e1e78ed6a53f25f42df46278e661cf4313529b82921cfc16e46778cee18f27bcc6f109850f361e68f78a51b1cbc7c651a9874246a293ac4fd09f60b2a937c141028e1f4292ac24f238e09e402192538cb20812927d1a312f23aa41bf8ea2a487093c8b3897d110e3a8a91dc65902cd48963828808a4131afc250474f8e9e1d246c352018732176c0a481a0a3e70ec41ee51678742178443d91a722cd3a8e1e08ea2a3df3d948ea8a3c964b)))) (q (q (ReplayFast.packedGroup 6 0x2a8c4c388df0e8225223aecf631f8e144454a86cb1579117e3e987dd1fbd100620485bd0ffa170c3b1853f0ad6117c56486ed1551089e211845b04ca19640be806110021ffc2da85c315aa089c44c852d08023d5c7d7875d1d9a0f8479c87b304522914471c6790c791d76337804d0ffa14643c488d1255e1d7420c8ef31c12359c3b48d628803108c22d8ad504ca089c2de84090b861d8c2b5817d00c214fc12688df11c647fc918896708021ec43fc8d311e5a0f84761440180c2099456a85bd0812108c22d85c30ec615ac1138659113214fc4b3824d11be47fc0be8f671e8e10041f085131db9259e3dc82291ad51006016941d0802259c23f8348844f196403088010ffe16d434a863d003e006c92988bb0b7a10242e187630ad6089c29f854b1de6382451a835b1bce3ce2704c22926e63ce2113c2271481379e2de84090b861d8c2b58377070608a44cc8a410fba042429f854b060639f49ac8ef295ab108c132865902fa018440087ff15aa1a5431e801b24a6379c3e98f6a9bcf00b43e98de6946b266415b8a349bcf0b343d6804d042e0c2c1a88f4b04520d1c9b2805e95ab1964030878295433eb446849678b8616d429685bd081215ac7e58f5f1f4e259c000489980c21ffc8528f750ead117e0be80611ec63eac7e38fdb005a192c12688df23fe4cec44c8fd7214a3b62191c0610ffa2a8456a8ac10d963d7c7d385130a223b548528fca84cb099409280611c620996191806105fa20043fe8e371c46108c22d899f1c8e00cc32c817d00c2394c336845f0d4a085c18587d30fba396c72b853f04c9117e3fe869510450c8e22f83231c9d117e030845f094e253e0398121870e0ddc09043238cb2102403085bd0b6a170c71b864b0646395c4a786ab0d4a116c33a852d1c8e15ac72d89678a221ec429f8e08929f253c3e98e5a929f395c71b8659081205f440087ff0b7a16d42e187630fd214b4723856b0a2214fc6f38ab50d2a18f2191ce370cb205f403087ff214a0c8c7148f751c8e1d5c3d687cd1cb614fc4b3434990021b620bec34902fa253c4a8944e92ab01842e385b5093e0bf424e49518ffa1fa4411494f929e0d240be9436929f05f41a48911922238ec2158e36922305f4a2a4861a57a38fc21c8f6e8243048413e485380c2239233bcf771eb6109c7c74349884a0d22051c061070e0ddc0ff82050cba09f2008c94f12a224bc43080110145113e7ab891128690d260308e9a83eb196433b406183ea109491581f500c208dc11a8e3b28a63dda0fac23700c207d4119cf771dd250ea0fac233046e0e0c2e183f30d0a12ac32e81ef03ea0d2407e844f10a604240818e811d5a4c0403e81a524e1246e02590ec889f113c429c8010ffa3f42227c0fd0212040c74091ab1d590d26255865d0d0a20043fe8fd1043608dc11983490956197432f891b0d0a25548f181ef0c7e00b47df8fb71dee012c02e885323fe4acc3fc847f1f46113c2b9495592aa478e7c790738e223e4a4aac8010ffa48f44aa8fd18e221c2c37c8fc692ab00b47df8fa320e64cea48dc061046e3d3c7ad84ab0cba1c447af48579f7e3d6c7e18ed10f571c6ca164573988e30ec3698bd4895720043ff83f327f90d26389871500c208dc3ff8f771f6e1c341f9865d261e3eea119c061046e08d440087ff1c9638ec1f986850c7a19743888e4e80c308d403082371c9620043fe870b21d6394a0a6c5610f5501862048237046a0184a1b891b046e0184119804d1eb600b4a0c885310a2215c7248955255e495c1a48ee91f7619b42b984171d5a12ac0a68f8e8693013403082371eb600b4a0c8851255e214c8ff8e491f461fe41268fbf0f963f0a0a6c14d1dee1d743ea8fc2829b086c79e81bf023a07440ea819d07ae0d243ef830b1f7e48540a68ed09dd320043fe90ea923708dc03088010ffe1ff43d6891b0cc619bc3368fc31f761e8c104870092371eb411b823300c23cf4026821b1236197c7df8f5b0f6600b4774491b8f5a08dc11980611e7a013410d8f5b005a246c7df87b31dd33f0ca3185391fa1246e0168237043620043ff87590eae07ac283805f10a647fca0e84011f6e11fc370406184360184322802d28ba246a750d4311217478ca30406180c23d9c32f87ff0ffa1c447af870b1ec63da498747ab8ffe1ff4341832f0f55018621c86690466086c3ff87fd28b63cb48ef893b12824abc98d88a90a72242c0308e7101fa040c750886500fa06fc07b8ee90412082c3ae9450a8b7086c21c804d28b65192a31c7ff0ffa518aa32c64328ba4c0aa31c6830f411eee7b387bb1ead5186322844506194d0e38a8f528fcf1ffc17987e70eb117fe2ff93428cef20043ff83f30ced517e3ef8756a8bb1ff43d68822a8b7250498d90eca8b3122c959545790021ff403a50ed888a43b2a2ac43928a711147a754518f563daaa27d44f1c8e3dcc2168f56a89f513c71b84371e9d513e21484431c7551363858faa8f6b1ed43e08f4aa897512c218843d1e9d512e7b7842b1ea55126a24842b086a3d5aa24cf7308823d3aa23c7071f6d51163fe86f8a8871afc40154418f6e1ed479c543f8e163f1aa1ec71123be3f2aa1dc70b1efd50e638a8f96a86f3ddc7ad842d1c9550d632286431ecd50ce26d86cb097550c6322842b260550be288864f0e8d41ee173907aa85b) (q (ReplayFast.packedGroup 6 0x81432e88711d09090603090a500be10240be832305e2197483c8fcb1d0a215c2338853016e0582052c3870b8e4f6405281192469089e030805f12aa2ef2085c05f12aa10240be80611d92093469d8227021635341208ecd08ca144411f8edc848301846aa87e71dba1ce43f68d52844f017c764824d12aa05f403085b50b8614d47ba865f0482089c768424d80c212142438ed505fa398a120c7e30ffa34ec6a98d570b26353c4ab87691dc1089e400870f0db23b52090c7111da9042e02f89551d92089c0908ecd0ffe517c02f8ec9081205f403088010ffe0ddc1c18edd0606215c102801b007e010c31e8e2908ce398c08586731db1089e03083770b6a0e0c2e1865d0cbe3e7476a8edd0a6a12146a68d550e8a34ba090cebf00be10240be806106ee0e0c2bb8f750242197c32c8f9d1dba118c42b41218aee102440087ff0b7a170c090856b1dc214fc3dc8a411a8235ac0d3d40d0c7904860908577081220043ff85bd0b86069c90c856c834f29046a0863d0cea118a090c54124323ae202fc17d00c21ffc1bb838300be15dc19081a70cd2090432f90a5080a3dd43d6875f05e6089c08d800d1c5200fc83681210f963b82090c577081216f42e187630a7e15ac0908d40844f090432f87ff00be15dc03090a51eea1d7c179838306ee05f411383211d860934836803f1b1e0486036880109ce1b64090424d8aee10242348e37009a4cac42892af11be09347b54241834e19a4190805f0aee089c204817d00c21ffc2da87fd0b8614b4a1a84170f763d9c349893b127e4abc92b84010a2a3b0c12084691c6e215c12688a9059a0bc47b585391e5a237c1a38629126910062bb85c30b6a14b42004417834e0c8402f811b082e14441208e56882f017c2bb85c30b6a14b41908227081210060be80610801069e190805f0aee089c204817d00c216d42e18f5b034e14b47df8511080334fc1208468834f089c7ad832100be15dc204817d00c242947ba8ed10a2634fc234803f034d0c8602f8577044e1024030824108d210047ad8e4b064242947ba89091da10c86190822708023d6c1208e4b00be05f40308fbf0a221fe446888d7255e48c4126858d1f86486477b4321844e100402f85770f5a10147df87bf0f623cf41908fc2880b197c44c4401848210041168e368803089c02f8577048201843ff8f3b0802197c85282f31eea1d7a200c22700be09042bb840908d205f43ff85b50b8614b4200865d045a395c2888a8d261e1c2c729440184821c441168e4e84cb14fc4588afe848300fc03081a7824a01b20b2c53f23ce164202fc16500be069c7d9868310021ff437c944c845f12cc45f41a784ca11740d3805f0c861e8c0b2817d0fe639243d687d51c3e3dac1178e5b286224f449d894123fe4abc98d824084cb017c3d18165098e05f403087fd0802517411787d51bd637bc1328dec845f3d2c11789491cb510066a38d491a8609962e985f10c1224844918979234e204440783670e06202202fc165044e3e8c7e187d502ca089c7e18fa31eb61e8c03087ff0ffa101431487a10a72158477b805f04ca392a02fc05302fa00b4200805f10a24abc20c866d0eb910160b282271f861e8c7d1806110021ffc341863d080227020d3c1a7044e3e8c20b8fbe834f1ff40d38645089d069e3d1816502fa01843f987b3127a24ec4a091ff255e4c6c3e781a71e8e38747b3822b0482099472b42418cd200b4186891b1152090495984f50bea11bc2eb8404834f05940be80610cbe42940d388bb1ed63b0c46f845d1c6e013499548df90021ffc51b86830c7922ee03090a50cbe05f43ff87df0eae141c4b09461004a00dc01982031c52398c17e88de8f6705943d987cf9f663ebc32f87cb11311ece33487a302fa22ec3d981a780c2429432f86690f4605940be87ff04563d2c7968ebf0f9e00dc3ab850712c2234495781a728c63b9429c8053083125260308264917705f47a3822b0f67517434947a38f6622ea190c7ff0ffa1a0c19087a291bf11744a748bb82ca3ecc3eb84090ffe170c3fe85bd1239215e6a38d3f0e8a34b2429c03f05e2463c0b147419e7a1d8c20485bd06fa0e0c2e18ef70aea0cc42a583111a6d100603082651e75059640087fd02ca1d0422f84008f671fb4724445f8ffa0f9c41444018f6610040b2885328ba191422f47b382ca089c3ae440182ca089c200875d9dd23eea200c4011c921fb43d687fd08ba105c0b28801286a117c3a0d0eb1ec5117e40087fd21d6394c9a78f4488b70734277440182ca3ba47d54323808a42020b2c70b02c9099601f840082cb1d8c11381650c5205f403088011eb63e8c72484170f5a1fb47df8f3d0c9e215c022944705fa1b64740847f00664acc46d885b0802392c79d804d264d0596132832302ca105e3ef8e4882cb1ffc400863d044e1c2ca2e806100360814166817d10023d6c7df871b08a63b4417884011c961c1c7db82fd0db23a0479d810902ca28da200c45d00e10c8e32e8707044e1c2c7db4265844e1c2c7d1422780c220043ff85b50cb20994026842308b6089c27383491c921a5431e801f0036494c45d840106461f747d743238ffa200437c8fab0ffe0c8c31e44018ffe200432c863d003e16d4030801b24a622ec3fe86f9009a100422f875d064719b41f6817d06461bb437384171562) (ReplayFast.packedGroup 6 0x34ea052c07500ba3d3c02a805f098e25540be806110021ffc32c80a51ef612143828f7f0ce618f4544896d01d31fa423240a580be131c4aa847080eb017403a81f500be131c4aa8713044e3dea03ac07500ba3ddc02f805d02161c3c7bd407581d201d4052410b80be131c4aa8226814b0294074c17d00c203a401f810b1eb601b408c8ead023e229c740410b8e1e017a074c05f0e1e392a02fc17900be01740858f770cf2017407488010ffa1c1c37c8f7e821707d40bc94571f76042c02f417980be1c44074410b8e0e03a602e80e91ef608cc03082fd1cea197440087ff0ffa0d240d88e3b021219e4211863d09ce3da44d389b30dda3dfa074c1f500ea02960528fb680eb20043fe80750e163f1c052c65d0955017e400895501d201747b781f50801017602f805d014a05e40d38f8f047e3e6c126817d00c20bf432e822d045638fc79a803f05ca0c8c0518f9f02163b22126c17900be3e4c0d38400847f08b41158e3f047e3cd20d3c05f12aa19641a4865910021ffc471806100362d8c0bc805f1f2609347cb86b10cda0294325805d07da05f41c383770b6a170c13e81a71e6a0f843f58b691d9214d47cd85190f122af44c48aa11571069e030838706fa08a471f81a7052a2882126c8010ce65112089c1131e9905e67748178840b19fc38041a780c2069a0bcc70d00be255411387131f8d042e1668e72814b017c4aa880102163d6c32c80a502163d6c02f8f5310021ff43828178834f044c2934179933e3d8a085c05f2685014602884ad12f5029636c8f5e80bb017c02e89551002029448b8f5e814b017c02e87131ea5017602f895507da05f403088010ffe1ff402e8037014a192c085865902f2121469d8d55147628e46ab92b30c7a234433186950ce619d46a987050d823f6c3b2892e82f3042c32c80a50c96017401b813f00be25540be806102f2069c2838f7512c2236c42d92771c7e00fc2308070834f1ffc3ab875f0f5a1f8c3e687e5059a3e2c7cf8f350a2609920bcc13f10021ffc2da85c30a6a3e6c20b851908ba1b2c6b2410b814a017409f805f12aa01842da85c30216197c29a81790e1e3e6c28c83fc82f33e3c7df84850a323532085c0a500be255403088010ffe042c7c7848514761c149668fba82171c44052c05f12aa200405280e9922e3e4a052c05d027e017c4aa840902fa018440087ff014a3dd4074865f080a042c2898d3f147e069a085c8010db23e9a074c05d027e02947ba805f12aa10240be80610216113c28c8d3f08ca118c1138290814b017402f8955014a03a438a810b089e193c28c82271f6e0a44186410b80c22372074c7ff0cbe517a052c05d027e017c4aa817d00c216d42e185350e2a03a4052810b1a7616646a9410b80c205f407480a502f2132408541799a8616646b7410b9aba166469e40e98b26256a052c0610ffa0294074810b1ad213246ac410b8ffa1da46b984c91ac103a66ab87691a9d029632f88010db21ff47db89570001017602f895500c2017446e805d00c2042c85285c30b6a0294296805f12aa05f43fe83fb00c203a40bc83230cba1c547db417980c2429422780e90a0e01140be8321040a16642c984a305fa0bcc7368e810f7a19a40368a45246605e412644a39e823edc3de86691aa648cc6b784c911a90c861908f411c9e3edc3de8ea0864305f403082fd1c460c84740444f80c23f2c17e8e8c81d3141c03090a5089e128c074830d05fa193c7e544a382fa01842308bba861b05f403080e905fa393c026802d061a043c251444f82fa01843fe83fb890a12ba02ec061021642942e185b5014a14b4283804500be25540be83831f36193c2278f8f07c2494c2388e611f2616342458e7907f638fc026802d061a236c42d805d01fa040c9fa8ea68b1b1ff4257cd3b0b32208a227c05f12aa089c839432192165192052c0610216429402f8955081205f40528f9b064238fc026802d089e39e42578f8f08ce34fc6a387392862250498d9326895f01848528f9b02fa20043ff865908e23e4c245845d082d11c632c834888bb355451d8d4d0c7a1ce434a8d52889f0184852805f1f3610240be82fd1f26100420b895108c9105e69f8d470a221ce47c587e91a8910063888f8e86430294085804500c2100417890790642028a200c05f12aa089c7c98061214a3e6c1fd8f8b0a220ff66b286cb1a990fee1138061214a01140be838706ee0fec7c78b6308c211c413e43fb9e6a3e4c7cd864f0cd250f449e91ff048221ac73c432182c2058c05b918e848300cca2c42279002245a052c0610216429402f89551002089c2428487014a196412086d9052319640be806110021ffc7e588e3146e28fc23085111f4d0906022806116c619640be88010ffe03a417e8e4f005a043c2578fc70ce618f40108999016e057a074c65910021b6474240a5890e121403090a502fa09040528d3f07f60ff410283211cda3a347408e230f7a0134a18894101d20a42190c061214a0bf47a08fb71f964f5c727420580c24dea052c485090e090403090a5008a017c2048467040a0294067815f231e047c179ce811cca014c384824d05de3a22052c061008a0294036424d9cda3a347408e5f0f7a12b446a40a5890e01848528045014a18bc10180b7148604647368e8d1d02397c26487bd00a22352102c04500c2))) (q (ReplayFast.packedGroup 6 0xfcc80590070862104c806440582f20bec21286350c5e0fcc4fb840512460bc4308843f0866112c8968413225d0bc622182f0880b21ec8d3847105f6109431a862f07e6101422e82f1225610e489c844fa6fe104e3f486a887fb109400d8d8e82f305e44fb4207a3aa177a0bcc4c7040e05e41fe82fb084a13aa190c01b00dd05e64f585e302f20c842bb89230c210ff610382fb084a13a409184c70bc20ff449186110c1e15dc2f7817915450ff643d91a71eb2002c524813f0e5e1afc83b89ea8693076c0ee836c85e70ef4a14420793ce0bec4fb858525be081c26386111246469c52486bf10f608ec04489cf1e12079c4e142079392178426382fb13ee1614308892310f63d648d3800b0a1a24843fa81910bde22fc1d0910112f2468c17985050a0618e431a86fb13fa26ec5048da90faa081a179c4c706920bcc491830d8c2227da17dc08b13ed09fe06b8af882f30fdc90683230965034e1f983f705f5022e25185e1089e0ff44f0830d0946276c1f489211246479443d91a706923d6411d800b149204fc04481790e5e1afc46888db20ee12844c484e713522a8c4b486c1011617bc528848301a61cdc537827f056a28fa069c64f08a624bc93786eb01a6104c262448392d2191415b8a7e87fb0c341fe892308bb21ec8d3823b091629221fec4a30bc2113a186c30d08ba128c4ed83a10bc2008400d801f0a26121424183fd1246123c2c68aab1f4a26b42378201012a4392241c4850906128c2468ab6890b120c289845d0946276c2f083f7090a12d40058975109623cc7ac813f241a2adc247c48f0c1d12d624184850e5e27ac259c5e3225112164ed848308ba16644f544838a260c3422e84a313b6178431a83f525be120c2738485091e183c491887b234e3d6411d800b149204fc044872f0d7e12942da85b7139e264c4b489c304fe26fa103c3f3225a18e431a84b3096a451c10390888907144c22e84a313b617840c887f513ee123c3078921124621ec8d38f590476002c2418a488a27128c2f081910fea0fd42d785eb13ee183c490892310f6469c7ac823b0016292404486bf094a144c241c50d117e120c4f0451387ea17ac25185e10b5e27dc3078923234e292435f887b0476022425289db08ba0ff4246c48d15290c364fb84a308ba276c2f0853b0a260c342d7848f0a36183a247c3f307ee17b42f785f11552123c559453b8946276c2f083f307ee16641fe846312461f4c30785eb0bda17bc2b58aa88a270fcc251912b1ea23d4c22e85e1033a06443fa83e90bd246fc2f5860f1242248c43d91a71eb208ec0058a49005e19244f0808f0d8e120c45f812d0e3a144c286883d09ee2a8c4c488eb08261f42289c5450a76450c3ea913887fb16641fe448f8b2e0bea22ec4a3074217841fa89f70b22117411d887f10f6220c478892312ee183c52485ab0bde1afc24789e11efa2ab48808aa288bb02242c884a313ee18bc1fa863b0bae193422e8a9325321d5c2898aa288bb128c4fb85910112175c2f085ef0c1e248c8d3845d149119362f08a9b155a12842f786bf0c1e47dc52445d7894612344fb4591894627dc4ed85d70b22139c325c48d13c1175e25189f70bc208ec43d8923089f113c3074591894627dc32580890b2226bc2eb89a5091b0e842f09433147a1b2c2d5848c8baf0fd499f89a70bae26a22c8c08913ee192c04a80930b21192e25185e10c7218bc35f8a490db2208c4ba84970ffa23cc30785eb0be617bc8df8197144d164625189f70bc218e431a862f0c7616444f085e3105a19145568a572332248ca108e2514be1bec06c86f1211919162f086450c22183c2c385ef154519161d08923234e44045289421054629722ebc5870e7217bc464459187ea129454d8591027e3cbc7ac8a9510f6220c49189770c22002c2bb872f225116461fb859112ea23cc30885770b0e14bc54a459187420fdc00591010e5e14d454a458d95560e842f080210036007c27388c31f49144e39c91408893112430644af876e0f72251c3fb13ed121e4f084cb13cd12164d684df14e511c611d8a490112117635f84a113c1113e2f789e6889317bc2f68aa8882f27f42c089f0880b0e8443d91a71d9e08ea200c4d309b62a4a1fec87b234e347c7ac43fb89a6279a1f0c487090a3a721a4c87b234e3d6428c800a86471cbc09f8e8686430fdc43d91a71eb2002c09f872f0a690c361fa939d093e1afc17ec0891d390bce28885131d0d0bc61f98449086e44aa172c519080d0a4601d846a84cb1934955424d800a257c82642418d6a1ae414a423f834a1e04065801d04ba057c283877e84731f4c35142338ca200e4968942e83eb012c0fa4227809a00ac59541f5805623620f3c39f0d9a174c40441b18f96196c97f41a784c200c424481e7254624da0bec487047105e632582408217087488b40a5814a35bc3488dea814b1a3c3468d42814700e44b0407583823b92030c41b0ad5017ea2087b51f6501767bd853f000100a602e806123fa0c2c34281f500ea015402f84c702fa0df41c180a5021e48ac905846b0abe15742c98ef7066200a4768804505e249f405140a58e2a017a02ec07500aa017c263895500ba05f40308f4f014a3ddc23381791ef60bf473a8487021505e602e8f4f014a3ddc02f84c700ea0154233895502fa0184242810b845a) (q (ReplayFast.packedGroup 6 0xbc411e81a886970494278424587e601ec8968239047a0912178c07b024a006c212806f00f509168ad843d07fa453a11cc07b084a006c03841a9835244e42159168835310c4213914480f7109431a862f07e601ec1f481a90d4d06f69918974835306f41f9807b07d218bc31a84250d461eb41fc90750fa60d2c11b821b01a610140d484c7047214cc18289eb139e280c4f885d90ff617b490d423985e2203411c840500f600847218245085a452c8a490d50cde1c6c015904d112206bc3bc877b0a960c2c0c590c2848b0bc4166840507e601ec33d8021003644b48b0915f21ba00b4327871b209a225c4a987470a0e057c1d5929d0316091418889d486970fcc03d83e90c5e18d421286a320ea0fe411c87ad04361014206802d085a457c11b834b21b90bc6010801b07ee0bc2206c3f300f60fa4202867b289e006c206907121a90bc61788162881b10141f9807b07d218bc31a84250d4641d48a482390f5a00ac1a5d04d05a6225c92b834b10510916202807b07e6431421690c2837b18bc1f9807b07d218d421286a3037a1fac11cc40500f60fcc887842d221106f6202807b037a10b411c862f0c6a0fcc1f484250d461034122843e881b20847b48acd228d08e603d862f0c6a0fcc1f48425047106f61f9807b07d218d42128405037a41d48af41bd880a06a4397862f0c720fcc56581bd09662adc3a28a73081a1b6c52a86cd22b9103619986351136470c15f8218837b18e431783f30db206f48ae440587e601ec1f484250c7218d4317843708861a8c35387ad07f23ff43e99075226e44d4202840d08a612cc36c81bd2261103631c863507e6034c56686f92265101638d821b088610dc1f98585046e43440158651209a0b4c77543f987e601ec1f484250c5e18d43f586a287d34fa421b844d088644ba1f0c6010b950bd6214843520190bc629685e502b906a617883e080f7109431a83f300f606a49f69075204d09162058aaa835301ec0d483f3084a18d4214844120ea40520deca990d962b2a03dc1a90c7218bc1f9807b0a7206f4214857f08a612cc54c86d915961b2c80b41bd87e6404c03d81bd081609142598aa2848b109427483e0837b0fcc03d901308162aac0d4902d0a320fe43178635084a0fcc9f690270d461a9c03d901308160f8426386390bda4a4c3f58923234e06f436c8a9d0e8a079c53582f5149906f67f7902d09e22ac43a281e714da293c05d824480f706a41f984250c6a18bc23893ed202640b4813864f0d46113c03d8ac3156a142c0de8aa90bde10344068ac30b9e262c3d683e1098e0fcc9f690271c8239141f487d325262084817892112462a04563871b1afa22fc8d383950d6620220decac90c7218d455486f9080901ee227862f0c6a109423883f327da409c35187ad07c2131c81690131c8239140d4863907ee120c23f8485205e15ac2b885eb0c02180c0b486f920562b3403d8aa30dda2b0203dc71b0cde193c285851707d201ec4c68d7d0dd22aca03dc3e90dda1b9c9498987144e23ac49091a3117e06f403d8838890b11c41f993ed204e109431786350471120e21284e8889f18bc31a842508e20fcc9f690270d4618e41fb84b30a5a16bc36c90290906113a238c1a90c7218bc1f9842908e2114c25986d9089e405a238c62f0c6a10941f981a90852110480a86a320320fdc238852d0b5e120e3e9856a88e306a428889ea88a75004561857b156d06a631a842520160fcc8038435201a41d480581a90b0a27da227ca970d962b1a0d4c9eb084a18bc31a900b07e6401c21a900d0d4e0bc431c802100360fdc25985330a5a1b6427981a9201e048c0ae8fe31d96099c4e1443f87e60fdc561856b0c0220a2069c60101a510ce2209014882726c4366899a880b1bb481543e187e60f848059013084e40721f0c3f307c210cc21f912c87c30fcc89c842d229d0c863fd8a10861b17cc1dc93cc85f70d442db85b500361f748388304848b396444d417989a6286202cc2fb02f2101402c830d046613844fb423385e20fcc10d912b088245441228243221a00141f9912b0882454421286350c5e1a8c83a87ad0fa6455c8ac82d30e3608ca186c2fb05e210bc2148435047a44ea178c2f107e6113a02cc40505f6109431a862f07e60c34209843f07c2109c21e84710642016480a4321846a109c21e84250642046407e881b04360fcc22980390ca608f4241445387e6114c86f4483a126416c03b82611642163a238c30d05f6104c21e8427087e10141f99013047a456a209c30d02f2104c4fb445d888a3322209c611124621ec8d3845d08e10c360bc82fb084a18d431783f3082644e4895830d0642120a186c17908260fcc895913905f61094317830d0112206c08a823b2012421c43d8439124644ec30887e9254e3b1489f4483a01210e402c913a861b104c0bc830d0942192c4fb430d8d7e29244ba88f30619104e1f9841309061c54897448387e6104c896845305f5104e17d843108661094209900d0642046484584ad13cd104e17d84050826114e31784250c6a0162209c4310866402c11e9144880b0bec212801b00e205e417d83f3080a104c227c44b200e10bc804444b887610a48084413884a18d431783f30826407480490110856113a209c4250c6a18bc1f9844b084e10f480984132029112e21286350c5e) (ReplayFast.packedGroup 6 0x10ec30885910a1a15d4273892302d2128443d91a7279202241b381a32202287a004c0211ed2022c3fe82fb0c7218bc1fa82331042205c36d849b039601648df8009047206ac24e405993ee15dc2f18059141e282c50b93ad143d01662f185cd13ee15dc02c8a59153a28ac2f986450c11126e04586390c5e1b6c4fb82fb0aee1b9486c849b0472000425a8a590c17016450744b58a1612d40f3897312ea252c47982af0e2e18244ca89a5135e1ebc2d5809d231912d615789b0847308e452c86cf1539126e1fa933e8893006c1fa801f093a129427380c480433da43fe84491ed227dc06982fb004216844fb80d3032a1ff412dc5e5237e18042cf4021839a3da41d3819507921ff4010838b003e18e4045828b04b500867b489f701a612d4045801b003e032424d86390c6a008431d860b1b220b2c10486fa8c173da44fb80d305f60fcc1fb859d0c02072440b8575064a485a25acf690ffa08cc289845a846720747b4408b9ed21ff431c86350116065406383c90df608cc40e91be87f30fe4514440d945610344d84233875a065431c862f0bce1b6425a40c786423da2045cf69018e27dc06985b703a6182c1d2824f1ed208cc4fb80d3018e1ff417d85770dca18e431a862f07e6022c32684670d4a19cc05d82370d671b644a346738d0e0e9413e86bf0c22504438b464d82320e94127867281170e9412789f701a61ff431a862f0d46022c32681190ce7047c382460b8c7218d437d42339ed227dc06980c7046616de0e5882c84673da406386390c6a16dc37d89f701a6139c28d850b05f615dc3058923234e24b44668232896b093c1c586350c5e008400d863b04f21e9410481eb059508ce31c862f0db2164433982330d6601641c982b3067a12d41048a788ce7093c1d2812304f916de06381ab1ed227dc06987fd05f616842cf8601237e178c274408b942a022c54744b5941a0164523449b8c6a18bc1f9801b0e01031e0638995143218e431a86fb13ee287c1278f6905f615dc06985d30bde28743048923234e23ec50883a9056e284c15a8a0d03d609e4a218f6901a61ff417d83f50e5e4ffc15a8a0d06b2226c0f58381060a207405040c78c7218d437d849b003e006c06381d7049e18e431783a50db209f224dc6630c7218d437d824f1ed20f4c3fe8321074a27dc2ea805915624664491887b096a16dc2f1838b157a19cc24d83610e11126e24d82b52382291a25ac0590baa2ac48cc8921234612d42868fb914f20824384c2b5148d1c1631a862f0036009c0938277046a1e92381c02904f11c063528e188dcf2444a1b46b9873a099c0d142fb888218e431a82fb0df119d62f885f31459128e014838706ee09e217dc2fb0ffa0c840e684ef08932074289440d958e39ec53143f994ba26a41798abc864327dc069882c85f727dc31a862f07e63da406983f908ca118c11e86a485e31b3c47e41878bce128a069c82113b2112403d80d3030e0f5430286390c6a0fcc010832105f61bec6d4878d0fa6062c04381c70232047423382f08643112406981d700f6061c30287fd0a2613bc4ed863507e6006c6f0840d08c90bee03d8187096a173431a8021003603bc0ba81c703160bc42c791991246469c33a85e309ce057c21f8de1143e286c17d83208ceb10fc3594449830e12d42e680d30aee112449191a708821ff40c386050a26071c15b89a5136219d451e46b3943e285c358c3951479034e220818701a6165c3fe86050a2610043f4801b09d2276c32681c700dd1aa607781d6830f061c410867b085f280c220842f072a0e6c533442f8a360fee1fd943313c10fee1fa80b90bce129424f86bf098e12ea0c3c821030e0eac0e941878042061c3fe86390c6a18bc010801b003e0d4424282bf0312034c2ca87df06060c049db87a5085e4a720c3c18707f60fcc1fb86010f1615d21fdc3fb0a36280c2e9860f1242468c4dd89f1164a2752342c3f5098e1274200467b9042075233ac395136119ce50f920114ed19be1ca85ed286513161d684c48cc701644d8465f8faa36a232cc4db282519361f9864d26fe10ac21cc4392011194606b908e8c9b0fcc895845d22a1192e46583dc8c8b4f4449145d78992183a25ac1970969164650e805915a1163e50c8059156112360ac848c82170884085450d8a1a282a2c6c4670b3515ee8a689228a8b0ef44e4453b8c0215b228dc5ef0be6289a28bd2130c15144e0ca85e7237d14464f384d51325143602c8a2a8a1717542e88a1689d706ec6ee80d514b5131605b91c6896b1ff479944b38bb61cfc8de44ada4024a3c28e44838906442c80144a38172127a247c0b91b2112361fb85e527f1122e2f380b9036511c61db847088a70e8c2294485857e0f3c7c044839ff610e4222910488e30e3c95692be88a70afc1a68302889f0d740f58304889b47e43084447877e4a5a220c9b7087f0164501443b957a016450d4435932e269c282899c8863248c8d387fa885f07ac104825a885313743074427a5161822206c6a100d9101600491be87fb50fc7db43f980f6276a178ca8f00b22852122ca2d01aa299211cc6cb0d9a2932119ca1303530164541407b835201ec21286350c5e08cc17890e9047108ce0d4807b084a006c214843b05e208cc038423987e608e48978447225508e621a842f227506a603d8239048a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3bfc79382d51d79076695d82d305ae3afa0d3c04d070e0df433c823d042a01cc08c8ee9052905f633c823d042d04a634b933c809b117c0148377070601340be812905fe206c0148f1b070e0ddc740827704c22f3a094c17d009a00a478d8f3d043a002401e80291e3607641c385c700de046408f8ead246a3a0403b802300620984094813103c63bdc448804f105e0fac7ad417d809a00a478d8f3d043a0b4c1688fbf1da23d6c01e817d00de046408f81251d5a3a047c7842f034e12ac32d8fb682fb00f40148f1b00de047c0928e8102fa3e3a026c0291e363cf410e83770706091c02683011f7e0b4c696922b0dcd013691580291e36392c01582471e7a08747bb86e7009a3d6c329886712563b4474082651f86148c3a04265801200a478d802b10021ffc341863d0cb609947db442fa89619da214c0291c5e098c7274267805210a41338f1e8853098c1308e84882f00a41c385c706ee16d424f8eda84cf099c734440d99ae352469581a91a79100626a919687f7002413e827900fa489a1fcc00907960afc42c8e8b03360dd4881802287ef0f247fa436b86fe0dcc17f433d801202a49e940b1801202c449c4321a7be30ca12dc0090cba4c3a117c00900f2009a0c4c019031106a6281919f0a09034e1c9833c803717dc3fb84f50b9e18244908979120a2044407854d06d608ba004c01b13b2002415b899280f7175427688cb003d00261fb800880b303bc1e8920e80130c843fe81a90036002412d81950bca46fc4fb860101a617ac20b807b00b210043088921234627644dd89e7076a141415681bb1392270c068931080f701ec4ed425b8036074a03dc3210ffa06a400d807b13ee074c069819504b50c864fb81a90036074c190848d085d0c8600d8826835306a400d832083570f4487041a993ee06ac9f3801b150a06a450981c7144a1af453d41ab83560fde0e38440835727dc00d81d30cea280c1ca83fa80b3139c02c401f872612ba00dc441039a0fdc00d81c90355006e1fb801b13ee002400f89970a22269c07a92ed133a10ec1de942513610fde4fb8429081a0fdc0698ad10ba60fe2214c1c9088110362208429039227dc2e985cd032a1eb400d8009003e144407a92ed07ee1ff48df8601082e184449091a308190fde004801b003e11040e480f525da0fda214c44103920fe600d89f70012007c28880f50a364bb41fc82a314450fe630789212346151427540578786015a1fbca0913763c1c4e443f58be2234a1f9c4e505f70efca154285816e09da122c5f10851006e21f801b136d015e1a6903480370a1400d89f700ae144c2f584c704890a1622d801a848b270ca138a0284730f9c123423391f6160490d41ab8cc6265200dc9c30882006c02c82af1325045e3f18466803727dc08b81ab022e18d431782450d4e08e4543913d050a001401c865307e6454c1228117047a4084216804d1256006c1199060850b08dc122c6390c5e1b74122401b9512292c00d801f01924bec4d04117822e18e431786dd090e0916004823902cb45ec3859172822f18e431786dd090e10941f9811708ca129c00282450f5a08e48a9913d22d61f743e9865322fa0594000424587e6119425380050c7218bc36e80090c6a006c00f86a500d6032483182611385045e00d801f022e032423085770c7218bc36e8487084a27dc004863507e61fa4352821b0472454c8bd913d20c240843368033021226944cd89b1258617bc4874117839a11842bb848713ee045c0e580d10a1608e428685f3277e0d9c25d8a028467045408bc01b003e049c0e680cc80af27dc02b85b50c7218bc36d939d0969015e2c8807b0ffa27dc31c862f07e6131c36d81170c160a141fa86390c5e1b6c2da84a501121ff402b84c70b2227dc1fb8d8909ce112402a82330392069428d852f07f2173c3078921124e468c4bc8869086a0444122858f0e0e0bea119c117070e0df40048294822f18e431786db0b6a0fd411984a5022e12f4278460b94962a3c3058a90846718e431786db00ae002411c83fc80bb0efc37980d91ed9015e02e863b0ffa0e1c1be80090c6a208c350805680bb18e431786db0c76164401483770b7a16d43fe838307e60fdc41187eb0fba1f4c3508e350ad612f411c8f1f1f4e017411944bd823a007c25e463b898e164403d87fd14962a3c54889f70c1717c4a13459192a218e431786db0b1e002438887071f75163e00483fc897b03d40e48448850b08e47bd8009070e0df414a8fc71d6212f41428a5a8a43248c8d381e689b3211440444b58c7218bc37085b50d0a08e47c9449b870e1c0a21dc43b133a035c511443b81c203644cb4413805209da202c0ef07990bee9a992cb102508ce5208a7103c2294a0d5c1ab1526136454541ab8992133c544418782c606ca0bcc5f1101d031e1dd8914811739349a9402190f61982004c9f7001200840ce84d30b1d00864fb80210012131c288817900b30fd40c34021890e00260638f690ffa022c0108009103a06ac410862f0c761d5c31c86db13ee205c17d85770dca016421d8611124621ec1198413080a1b34305440594b2148450f4233800218442c8892712961c5c3db87af07ce449a0d5c6390c5e1b6c2f48239080901660e58f6913ee0024010881f011618e431786db103a205c41082fb0aee0fcc1fb859d0b42) (q (ReplayFast.packedGroup 6 0xd8e1e2804d0d7e012412783a31c4201047458177034d01361d183830ffe0e1c4008029001a0c0417f8363009a126c13b865b09b21d5c3ef87dd0db2144424c84bc89b30e8c1c1802905fe0f141c3804d04ee440c180849b0cb620043ff815309d501361d1838300520bfc1808801070e1ffc3fe83c50a1a013414a84d9013d14361b18383074600a4180872f05fe20043fe88231e1e41243a882670a2214340e481550a221ff40368f3b1a422c6469491ad19a9144640087ff04160142286c13f0a1a14dc79d450d9a4e3a1c649450b844e0a521b1c3a3070600a418087fd06c61d4c41144eb813e069a1b1c3c507460734275838300520c0440083870ffe1d5c3ee87cb0a16126c1b182768a170e0c01482ff027e0c0440083872092142c1339359023e013481a82471285142e3978b771d0e2f8a275c38300520c043fe84d98ea2208a25ec53708d50fe615f83f90ffe00a424d8145060112d60b983390ee20ee48d744ad945e06e2255c235042d12a62f68428894f14040c0856e891b007400444878f361e54028447d8be63a3a230c5f10b9e21143fd445b849e116a22fc24f241e116e8e3825b04ed112643d91a72365110643d91a71eb246ec403443fa346141221dd40b0a0909c62ed8149095909b613682710715053631886330c5205321a2c345094110d635a867d00a110bea128367097510a62e7860c87b33d641ec823a883f13d42f6854e86ef0e0c1bb802905fe1d7a206c7210f961e9a1fec7a7253a1e82004c00927b10fae004940886fb0024716434b80124f02196c00927850c760048e6685bf00243a442d180123ef2140c0091f99098e0048d86849b00243a74227801238f2112c0091c5508560048280840b002472841c180123a520d3c0090659063e004818e80f3002403c417780124c3a0a2c009028905360048964825300249d341218012484208dc00925b1039600492d6813f00249664051801218f2011c0090045012e025812b02ee0142008c0110e8d018e32187bd0c3a477a02fc5d30be21362026c04106390036072804d0d0e117c014800d048e018c02f809f0ffa3cec0df840c81cb0134343845f005200341238063042a19fc04f87fd1e7635246a38d2b2456171c2de85b50b8634f437985031efe3c8c7298eb312fa191c08191a71a86079c113405f809a1a1c22f8029001a091c031837d0706017a006c09f00c6117c026800d0b8e16f41be85b50b86046c072881b02420b4409291f500de074400b92d282431c2ca1c40e580c6039208dc0e5029a48ac08d821b00521c2c7bf8f231fb63d14323881b0f6e4c0c744893d24921dca08dc21500e200ec472838706ee00a413b86870b8e16d424f82df0e220ff204fc09f009a48ac343834b085d039640087fd0409027e026922b1221018e0318e4880eb13d42ec890080c73ba4006807508be1f7c3ea804d24561a1c1c385c70b7a0df42da87fd0b860a5404f8f3b00c6047407788611a8e35246a18d3d19ae028e2e986bc80c70134343845f0b8616d42de85c7001a48ac3ea87df070e0df414a809f1e76018c03a87ad09e250d401488611a7a1a4c6a18b1b127a13549248f351c7e09347cd4075801a1f7c3ea845f009a48ac3438029070e171c2de837d0b6a170c1238075052a027e08c812f103647d40e88535037e22aa03ac0090ffe2004105863d0ffa475a031c6670cca3f6a02fd1b706620842028c02b0f5100e60989384801b069c026845f001a3d5c91580291e2e3ce411286470ffe3dcc02888ed26060b34094893d23fe492405180630a0e1d7c32d82631f4d00360d3804d08be48ac1f5864700a200347968f4f044a4c0c49e894124924c6c23e88e71d8638dc01e806f0ee6047c738400d80a200e479882210cd2191c08d9303001a38cc49e893b1d7e027c957807480a31ffc2de87fd0b861eb448e805e8073191c3ff85bd0ffa170c3e0822501ca0144090811b1f06070401c86470ffe47fc92480a300c607a428382cd0ebe196c1318f7a8243191c3ff85bd0b8638ec72b88ed26060b3449e91ff2492028c42180630a0e1d7c371865b0f96393c2b58e5b0da614fc6f44051844a039432387ff0b7a1ff42e180511f0604840e0c93d165a3e1c3e5891c824303947c180390ffe47fc92480a31086018c0f4850708fe0974166875f0cb615cc7bd4051844a24cc07287c10c8e1ffc33488ed26060b3449e893b23fe4abc05181c10a0e014420f8edd0ebe196c090441f813e0b4477740518c8e4c0c49e924900c609748ff884308fe24ec95784a900a2107c7328e63013f04c401e809e883f4c5474b85231d250fae01485c70b7a16d42e18f0320fe4a2433480291dfe1f04115811b001a38bc75e82d1807a363a132d1cd0b7d087e19a91f2834f0134915944882533ce41698fae809b01340d389510ffe117c13281e3005220041c383771c9204a4168865504f2170c2da852d0052087c20f83eb08523c5c7938f030886215a1f5c5c30b6a14b47a383eb10ad10a621482631f4e3d7c7e5844312dd10a668e8d1905a63d9c2218fae883f087c0148e331c5e10a43f78e56843f00a410f8e33043a38ba10fc029043e08a477f4129801204a21f5cf391e5a110c71942d1801220043ff88e284cb002440087ff06ee0e0c32b88e284c3200420f41e38fba46920ecc02903b2) (ReplayFast.packedGroup 6 0x4dc2138c73f04e11e9e43d8e548f4b0afc77c47a38dba1cbc58e94170d7e0bf494c47a1811243ca3c4c72f10121afc58e478787da0fbc2fe922303751e0687b86ed11ed1dfe1ca93ca8ef30e543fa819307e20fbc45f88c512d64f2c3df8ede8ee743ec94047658d9629223aec2b713211d3e3b883b902e60f6a240c395076a12023a4c8870a091d0630192508e430e8c967471d834a4d740b147158e9a0142384c227010d09ae6c8815907563f7413582fe8e0b06d40ce91f08e071354630405d8cee169c02e47018ce61b9e8fc8200848b177412246e387de0fc442046e1874212ea36ec5e31d0e002c09f89751e4243c235acdc71b92382c3a28e128d27010497a815e8d0b0a4c03e80f68cef0efc26a86758de62452339c5d1048919a61f380488ccf095491a4665808a494a331c4e527210b5e16b8f7083d30b5c77581e88ca7196c35b8050899f174c2c585ef099e486c47d464d8f1636a2325c4d32845191e47991988c8717cc31e451b877e174c28d463f8ba6100231ec4e5284d18ee2e9921b0ff518e687e927e8c5f0b7c317463589f2165499a93390ad918be2f281211f1918768fe91108c17325c35f84ba86570cac192838a8b8f013c03b883684bf19fc149825e88bf0b149af41f583ea088c4494419a5621062163c787058e0cc21fcc19902360dd21a3c3cb049e16d4083920f07f2117c37282090b8e0dd41c583a5068e2f2c5ba8bc917722ed45e285db876e17c498e4347868e0f341e5824f08be16d42e383750716041c90783f9041205d45e483a517722dd45da8bc50bb617ae2f785ed1ab1176e5df838d28664b7c2f084d3233212ec49186bf234e21b476f8919177a2f04288c72f20ed0d1e1e5824f08be16d42e3837507160e941048bb90bb608242f58bc90796093c22f85b50b8e0dd41c5838d020e483c1fc8209068e182c288816906621e345e345118c3a0ed46998d5b0bfa1444256461d8bc217cc22e86128c170ed464e8c990f1a17f464d83310a8a117476943478b6a041c1048b750796483c1fc845f0dca08242fb83b506163a7c9a98ea913064b7443c88c5111a28c4519823b1eb2007c57c8077025600bc1a3804f129917de1048bca8bd708245c945db8796093c22f85b50b8e0dd41c583a50f5a20b22e3c5b50176022408382091792171c3658bbc8b8f3a745ba410b821600122dac3cb0ffe1ff490784b39002475c04f445f87960dc416282c70236117a1fcc3a907f1117644391a3234e2484225d3550e26183a1bbc7ff06ed107e2bc841e84db00a41364437829212ca172c1971df900de01b82e485eb10dc17a44438886112a21ec43d08b9129e0149070891b180c25344858032123201cc04100710de61a88484840b0de410245918daa352a2c7c3a1236515ce0ca8e6e862b0e3c18a41c186a207022b0c2c319950b8601482e0840b0e1c102454f855e2ec22a6d191251649fa2a2c5d3179114fe325860c887f10fc490452387a60e2a142c3ad0509147e2f8938e84030e64100451b89ca50aa289c57f08a114469a881b88a1b233400f44eba3ee3ada26cc5d31dbd10a62c38428897b469c9b1449b8ba618321ffc5610b3d0d8e2f98361873e50ca139c39f0d9a138425d41f98de603849a2419b86ae1a843f8410d8c024b02083c3cb049e0a540ca83ad07160b14163845b014702ac05e802280f3132c91b406389c2134c5ac404d820e04347f48109206d012e0cc819b004501261d1804900960e041ba807905fd012e02683c5049e0e8c031804b2336010c05180af0695073e27284d315d5028e1ff80a30387134c26d8c4a8147093c026885900c60f148da804b06c2466c02181c303f23a2c0d382250dca0ffc05181cd1f22073c1398c81175e315c1d085f3286509ce48a838907762e6a0e7cb9116e61af45c240a3849e013442c8063078a46d402583612336010c0e181f91d16069c11283ff2412028c5d18c6318c2174c1c440a381460ad457b40a3856a2bd40518ad883870f140e581c906c5012e1e283a30092018c1398305049e388432d804d236a05dc0e78e8b034e030478a849b0eae141c05e81150e5e1afc044885904ba1b6441186310d6e4fcc10d895d20ea109443281b51b5206fc0e1905109de147c29c84bd09b200143bf90ab0096402225ec4ef097a13666f88af51eaa2b5a25ec005218e42fc84f89332181126e32d87dd0db2257424cc63127e5073e08a8273060a196c74586b5039e1b6411380c303a105de0bb829487ff018c02683c51d16046c26f8af086c74b844a14063809a216412791c1078a250c10b86311e120e8c13b865d236a07dc1be8e8b044e03b4024806303a10b9e26984ba8573508449140638e4e1b62024c24f009a0e8c1e280491cb20dd41c54049878a093c024919b0746013417380790715012602481231c29012602686bf009221641b1862900c6085a0f2c3e9280a112c073c2f5200d018e1b183c5049e01040268e8b034e475c1e283630caa257408f81a503a206d40268e8b0082057c28386d7020a01bc212821b0c7e1afc02491b505d609cc12e82cd07ae0a0c0ba80e7000a079429188972492441c8a0913b12a624f403140e7859a1c546f882b9114a228c8ff924910c6079483e90d701ce132c1ff421d843a126411582291ff1126610e90cd045a3fca10ec21d2315))) (q (ReplayFast.packedGroup 6 0x174c62d85ef2332036437886e10eba248449186bf18ca479443d84c3047611b4044933e87fb38841fe47a998e62bbc5fa87a918e91ece0e48b888f53174c3d94789873650ca02ec4d500b91e1e2ea8cce87db0fb40ea47818f12201a3b5d1671245182e15f857c89630d3425843ed98de182c577876b18e62e9c63a83ed056a2f0a1f6c5f30ba6208463884e50c7a183c5ee8923234e23ec1f68c0a8ed72bbc6398ba705e62fd2305caef0c16343c8d68e008c171ea40e88aef0f02093c1e287870c163a8c49087ba8c17093c2f887bb09ca24844918979234e182c1b3839b102233b4024835b069a1daa305ca3d0c1634023c0c7810ba61ed43dd89212346386c13f8db48f77174c2f884e50c1d1ed61f98ce68f6719dc62d47a998de17c457787a90c7a2f723d4caef0f0f344c8d68e028f03344c7838dbc8ed734443b58cf68ef34bf402b47738bfa1bc40708505244201e209bc13703151d7688091f708510c9609b832503151b8e1ad80488d731b84322c70727ed189626986ed27ed188e26994268c43013c30fc0db0a6321ec8d385308c330ef426980e1284916b68fb85d684970b3c1254531800e0e842f08f59034628f4095802f10b90c4e1e087f70326468c4bc8313117912c61d182bf0afa034a244c5e110f225ac35c8a488897248432043f18c8a19021f7c1b503a10fb61ac804884f7001c39d804f238a3a1c4ba812b028e212c0bd823b21a621ca069c88712fa16fc85d876302d2015a003c48907da1dcc24485770f66001c13d87a913ea0fb4258844b0baa27942f783ef0c1e24b446680d313ad0fbe3de89f484f727d4244827b10710fb64fd827b8f66001c2d6827b07da1d8c30c89f507de2aec2bc87ba87df2b1413dc61913ea14c422587f504f50fb6003844b13ea17540c883f107de36a41f687f50742187c45f892112d6183c389880884f727d42ea819107e20fbc3ae827a8c3f14c44fa43ed8dca112c4fa85d507da2aba30cca010c32112c1d087f513ea17540c883f107de27bc2f6827b117e1ed42bb8879124225ac09f823b0c1e02242638ecf21e6277a30cc0070b5b112c4fa85d50f1636a437283ed13c914c62f687e6800f001c4dc44b1800e26e450087f5089627d42ea819113ca17bc37189230bae280422583a113ea17540c883ef07e21fd44f285ef10ee25d440486bf09121e042d68883047602243da813f0aee002c39785310dc6248c30784c724ce18fc433448993ea112c2ea83f107de28043fa819104f627d42f789e4800f112c4fa85d5000e12243f240118f3e015a003c9f50be6112c2ea819107e20fbc00884b10fea0e842d688770dc6220c4ba89230016202449480070f0229f2258c011096227d422585d51576161c2bc8acf0f0e2b12008c01109131fd45004011889606441f783f113ea17542f9887712ea1224008872f00162802244c9f50be604fc3da8a00802315dc2994007889606441f783f113ea17542f9887712ea002c37189230c1e16b444181a309120684466888f0c4a188c003861f0c3218841da882f07ba1de400844b193ea17cc258844b0baa06441f883ef15a61fd41d087b50b5a21dc37187e5027e220c4ba89230aee068c00588090c1e0224767872f12521afc2638a9f1dda2afa3d9c4b1140d1e0625889f5106e20e23b9c84313e912c64fa844b096217540c8877313c912c6258878110d6220c22589f50baa0fc41f787f7032217c413d836707820efc1dd89b9138e274c1aa87ef13d21d7490081850f261eca3f7c44b13ea17544358883034602240d0813f0be20fc41f793a51246183c26387f7032209ec2bb887712ea280400588091d9e1cbc35f8eed13bd12c622589f50baa0fc41f787f7032217c413d857710d6220c9d28923107227ec75b89ef09f212c41b381a1027e48344f285d713bd12c622589f50baa0fc41f787f7032217c413d89fb274a248c75b89ef1072183c2bb888712fa204c3f784b113c922463a98fc48f03275c3c089f480230b5435c801090ff1d4c229486b889627d42ea819107e20fbc3fb85f10b59219e0e589a28f0b1e3c3c2805090c70d3402447b5889606441f883ef0f69218627f8e38903b36a427c8605103a15ba42dc3ad016e06ca225c44b13e9215e3018129010d112e22589b487db134c1f6475d8eba27a2429d0090206421a3c3caaf09a60fb43c386e5104a2982428c4e7282e127a225c44b14011fbe4dc85f11022439c3b189d30fde4dc2421c58113dd21062f28121274120f60ba8085044e03da41cc9e90b0e27ea41bc821140d1d762bc89ee87db466447a83ec88971d742e987f507e20fbc0c985f3117e24844b5844b0be61fd42e9819307de0fc445f8921106e264431f89e4906f07344eb482f8be6174c1da93fa8ebb26e40e481c70eba275a413c60109f204a46d49371103b15d42c988b88ff30ec429f47f387aa1e7c77a47ef830a26e23f3c5ef154d0fb61f683ef0bde12fa3f2c3f107de064c2f9827a8fc714040c0814f23711f3e07580228f031e044f247cd891607523dec4d313c91e06269878089d7174c27588fa8f770fc41f6932123f612a23c3c3bd0f0d12c62588af88f6b3d642f0929081a7034c4e947b38c2e27323d8c5430b7d1e062fd83ed07de1e023d7c8c10e8d1dce3fb83f107de17ec3b9478781c21e1a3d4c1850f3e) (q (ReplayFast.packedGroup 6 0x260a188c7c306221f2221fc43f2331239e0c1841491c74c3406748df83d601a49f748d980a2235e37e85909067205c41948cb8eaa3f022d4c5a9085120ce2c884868f5743fc2c381bc8b9b3f14191904a85bf173430181970b2e207c7c884f91f8a23a434d806105bd1dfe27c859511651d662ca82e28e331d640b3469b8b2a1e3c473468580864b8230ec923125a233443945b39bbe32e41008dc28b632cdc17d8b5e8acb06647d4452389fe24aa24bc4970b9503fe07f81d6882b238c057802285c720cc57641298be617bc587410d8ffa093c29140ff905203fc086882c81ff07544168129105203fc3c5856505c6165c3f4806309e21a14308892123ca105405e806f08722b9a20ac6010d0a15d42e085b109e2018c6d486e502ea03441d68415093e04bc21c8b5916ae14662f7807885c71e2c28c82e28acb04a407f88290aee14649b4412983aa20a41d6819507aa060446d81290aca05544844565830a06041ea8163037e1872094c829030a236c0c085650b66260409483d50c3b3b9c12788d884eb18a4316862b05964a8207fc829105a03fc086c10d0b2a180427c81950ffa17942e585c9075a15940a8812101ca028c23c827504f915961d6892f036510d62f993b0882b18040d985b103aa1a142ba40ff83aa1054414882d0f1618041d68da901fe0b8c46d88b90ad616c40d981bf072f13c446542e38d0a15c207fc829105a1e2c20a848d07aa18041d6851911b61dfc1cb82e30e4e06cc45885b3037e04a43c58da90aca061421287ad0c0218743f587dd08b210d438c88d71282251c07f906520ce41643d590408c3b11ac034861c85c720a4416878b0c0210541ea8519072e1dfc46d83ad032a237c3c5848d1b520f543fe82e30d421a6c22c84350c6e3c6436c866502cd0b8e235803d01ca058c171838b05d61fc246fc829105a105428c877f11b61e2c24688e5037e00f40264397830a236c24683ad032a15ac78885b1036606fc0948155072d1dfe0c288db0f1612346d483d50c021ff41d6819509de179c39388e5017e0e5c2b2867d11d2172c37d8493169d0e5e1cb88f70596247228cc78b091a36a430083ad126615bc2b884ff0cfa028c0d9851909de1dfc21ac46b0d3623d421a825304f91dfe05183ad0a6e00f40c380e50e1207ac93c45198ade13fc49588de882b07544168597105213c420a8185037e252403780730efe3b9a0f4d17922ee42c489d85190c9e1c6c0f442d7a14e441c88f82d72239252646d804c928f408c80490250f563fb24a0cfff01fe415246bd06f21364214a169086919704bc0264415905a165c414878b082a0754342c8b91b5110564168829082a07543c58da90d0a05d220ac6010f1615d428085b1075a06cc0ea83d51b5205d420a88d7119510563d28414927f2fe42c38bf2927b1aec998493b8306008a49cc6110c1a100426e85f319fd24de1db89211d2224b23d2c3510f4916b65a38b4b167e2d242d687fa926b2c443fd8b0a91c3238457449338b623c12497c8db03a924a64948aec92571b5c36a805091c7238c01149298b0e2bca48ece9911e9246e2e985cf16dd1d062ca8740923311e409049179d4a15b2488c4f1093d147639c851c92171f7c3f683028faf1f2c3eb83029213039413b843d80523ca221cd37f087a10e489541298252039491a48db8156236a480cc27066a304a47ec7fb18d9061e2d88501030d23de01e846891eb1a5434d80508e130f4438444d989b223b62f78c6291974cbc46548eb89260132474d3ab0b21239e27c82df1f8123960df812911c7039485148df8c063a942b748dd8ba2174c62a48db817a04a246cc77f1285235e12783ad032a1c748e38277036609b42d888d50f264de246ac57511aa15ba3bfc24f0efd23562cb922a8ce719cc2008c4a919721d40b1442189fe1082461c01d0a0242f2458c4d511851dfe1d68efa843f0e3c10f464998fe161c636448198be161c62c40138902004a26ccdf71902315c6098c6d09ba22c2009c9790b7e468c30984d926aa1dfc38d86490a1e004a461c4dd1895230619a8c249177135426e8df2916310c430748aba54a49341fb48a989a618ea453c4db16c9229613b81670caa42823a2c73b0e8a31a219bc339066e2f1a451c75f0cb64baa080d05f0202425244cc2ed18dd13363768f6c84ff0a6c5ee417b81ae17f413f86ed099900560bd930b0029225e0ba906b05a1071609c81c491270d3c0f582bf165e0dac78e8251029e008a06cc5ef01b21bc403c488fa3b20b2a439c39523524f2a394c3270e5240f2286c923125a46a428642459eca47e412247a99eca21ec3d4486b8732068a37fc62d0dfd219e35f8ea490bb23cc20048318be620c2427c803102115ee2bd84009087174c30791f7265120e643d919c906f47144428504906317bc68347ff8be6213c23e45c78ffe49a2003c0070b8d0f6600383d88c4f001c313482f800e49ba00ac00700291f4600387d08027001c0094813800e23a2408c00711d5200e00388308913468c24444918d9612423f7c6bf25a91f9e57c903302211f96397880287db0fb43decaef056e30c23ddc58518c91ed6162822687db0fb463747b38bde316a3d4c9230c7d0fb63d48c7307da2bbc3d98c5b272618fc15c8bdc8f5331cc1f687a910422fd43d98c7115de47bc62783a109ca) (ReplayFast.packedGroup 6 0xf141278b3507161b8c0e8820925d2180c410922b12a226640c0888f25d901f605e81d1017a03fc01d85950fd21fb42cb857710420f1c04084f109ca01f4039899313324f9481d819a80fb03fc410803b0b2a165c3f480bd010213942788577010a03dc997802301ca01bc03e91c105bf250416bd22b087103de0378992810b03fc410803b0b2a1fb404085770fbe03044c482a312ad020607f83c7032e00ec2cb800d017a165440f87e90fda1f7c41084f30cb217a437e808110ea4b840df808500e6125c10e816527ca497a042c8750aee262407b806f010a15640cdc4391281020607f88210dfa00ec2ca80bd0bd2165c32c84f3078e180c0cb800d0fd2021c9a38081002e100c35b8164810301bc42b8081009900ee05e803b03a1041612783a524c647b2021c029047100ee07f819b0076180c34a8043037e041411180c1044e140424688b305231e3c10b4223849e0e948f681630daa1e142b8856f0836148a082c0ff03361a5402183e701a202f401d82df078a093c41083a50d42041402a8069044e123498b878f125647b404481cf022221a4493860f080217c463141058d5a093c1238293041607b42858591262e0142021c19b0d2a03c407f824f017a0e9402192c7126209da021c695033603fc01d84ef11620f9c0df80bd05be180c371842510421eb41d2875f08d60414970829100861be434387dd0fa6495400286730d7e0b5c49389471296088c38b86ed177d11ae45886e3104247b435f846b0d0e18d426c8673124e252c38b86ed056a2efa3afc03b09de47aa37cc8ed12cd1a56301819701fe066c1e286e310420e9497683cd010e19fc0c091d912be1be20cdc69501f202f407f803b05be066c41082b5092d1a560cd896e8cef1f7434a8420892f2ecc5e58677177d0d7e13b8167070e23ac24b419b81fe0d7c01d80bd074a26444cc875f132e1e4c1e1805703360b1c4bd82351145265e4cc87408ebf0d7c4cc86a112ba091c0f787410f260f0c0cd82c712f61d7a4c8c03b0d4203fc1af80bd074a26444cb806925de08d410c87410fe218cc31486311e7e1054771813120961d7a4cbc991240a25324c8c3cd03a125363508468807703fc4c883c50dc600ec00680bd074a253412783a5166a1b5c195817a932300ec4c880bd132e26660df81d0932f084481d8230932b0f9c07f4991807625be05e81d1079a08424b6c6fd0d672ecc84c8bbe807703fc05e83a500761b8c1e2894d0d65257e1658fc8929b093c59a81d10c0606fc915895e91b3093c75a845b214607b498b80228ecf0f1412783a523da058c12086d88d67093c104835f078a1b8c00683a5166a074436b838b12c2180c194818105962d6c2b5862d0c6e1fc4920823d0846264c359403b91b223e401d416582ca1c1c38891748077236401d80ff074a1d9c3ee87d30d2e090c21080c100dd10860b3827712560dfc210476791b200ec07f80bd132204bc36bc1d107be3e22097c35f074a04bc03781ed25aa09dc36b876706d60744301922b12de13e44a648d9807603fc05e8995104225b43e9869d0d2e236427f81d1037e4c1a4b6c96d03a106660cc9238932b00ec07f80bd09e2264e0268991818202bc4c6c1d107be215a4c5d0b502cd26260f58e43238125ee0e881bf26e100ee05e803b0d2e25ec3e981d1037e261e91f85708cbb0a8c32e497b83a20f3410c403b81fe02f401d4741a40a4bbc2b8403b83a20f1c01d84f9116625ec0df92050e8125ee301808712df180c3b3922b0ad500ee01d88f912db0e941af83c7037e180c0cb895d01ee48ac128895f8ada08c44b0403b879a257c037803b03da059c10c8df925c5257e1e38603010e0f341af895d047207bc90287671299145e2f9851708f9255e5f98be717fa11845fd4941980631246238461187d19765f9858517d911ee129802308f625520bdc3c5049e250a05ec0ff017a1b8c0bd81c90e4e02fc07c84b3829e10520bdc0bd01fe1b8c41081c902f50e5e5d987ff1725058e13e865d04ed02f60ca80ff10420e9425981c90186179c39383df07ce02f412791ed04ee0114136925f02661c742ca8209008a038c8ec907a817b03fc25983e707be1c9c0e480f91282255c3c980f90e4e030c1cb8163008a00f405e84f112be1a84510495f88d2091c81d416382c6239c9624941896603fc0e48727018625024abc5c902a210524a0c0f9072e4bbc4a043978b2e0e5a4a0d215240a15c23bac5c7125512ce07f8957078a093c4a0819510420e941f3895f0b2a17942e487750b8e03d497684b3020d1dd645880e30dca1dd44b683c111ba24524b6c5f312cf3204609878918ad1dd64b38d0312b5038e1e2824f032a0e947ea827704fa06cc3ba826d01c64d243f849679a0a345c6798d0d0bde1e224b2c5f1175d257e45880ff104237dc26c838912bd03d612780f525b6005c13b827d0412497a4afcbaf0be2257a4b0c5c325d20e2a4afcbad17421e245cc495b8be22454063836719ea50cc67d495781fe2504410817b854605ea4aac023014648d24a9c5d30ba236ca4a8c5750faa15b24a7c4ff25d23a64028417b97fa2e5c5f8817b17dd03ce0c180e5065502f605e80f3009925369ab87f0929319e410c4941839203fa499c39b073232ca405d1db101524261d08908925f038421a491d89b60bea484c97d283e)))) (q (q (ReplayFast.packedGroup 6 0x3620d6c24f03920e941e2804912c2043430092ed0ece021c295818106be2d6c2f48593007103668b780d8822303fc0e48f91002e093c1d28269078a0f9c0248961021a22c42778601007606b491581bf0ada4e8c2bb93790c22006449192e100de3ad42538439022230ec04a8b80835b03fc0e48f91002e093c76083a504d20f141f38049116213bc30087fd00764bb43b38087245602240c08329103609d42bb86a3035a18421cbc6ed17e10d7e3fe83e0802f0ad400b40d998a62e348f78c7c802f005c02ac03b1045005e06c80f90c06065c9228875265e005c3fe84ef00aa13e42f1883d0b95015600b80ff01b2131c02a803b082e184449191a7178e03e40e481f796ea2f2487f8bc081b303fc1ef83e7002e036402a84ef026207dc263839683ef2cd401d80ff074a180c0e480bd010e23940fb85370a4e412c13b836b176a2dd45e492df178107de0fb84f9209601141af41f7898e105c3088feb1246155c43d835f03ee2ed45ba92011781105e9da8bc6802f015400b889d01b240ec5108466851f195491d42138b5e4d3200bc2b5002d040e84e8718802f0154272810301fe0f7c1f380d90076005c0988523072e11fc8c78425074a09741e6808711ca14dc01f8277000a0dac1478bb5220e2f1c19c8bb6802f0154081887100aa13941cb8b35020603fc1ef83e701b2015401d83a50c060724043806d0a6e124400b803f04ee105c129836b0806145c1f384e5092e1b6484e865522dd040e07f83e700aa00ec0268465026222c4081822b08d619e43c182130c561bec29dc82309b3180476b446581fe0154272804d01b200ec59a8131072e25b41ef8603010e0724272804d0ffa125c26c86b30a56119428bc5930bd24d1a26cc3e70206157c2b493bd24c20fdc3dc87bf2106460224bcd5d1aea32743d48d52892321c4457806c88db138c61e40d98076015406c80f90c06491481d91b72745036602a807309e203fc23684e507ce040c02a803b0d5611ac115804d02624f1c308892123ca10e469e8d3b01b234aa236c0ff00aa00ec23686fd09ca0f9c08186ab08d608ac359446d89ca03fc1f38055020600ec355846b04560e5c9e381750abe4ef21cbc545072d040e84281031ffd11ae80f8103212d1166495849687f70e940e483fb0b2625ec9978875092e039497091c102ba06c429943fb837e180c1fd819b103a208a1fdd20525de4e8a02ac05501fe265401d825e8107492c10c92f3010618cc8e0939a84bf03e422c83a5265e208c3018ed71cfe0dfc12f83fa88b309bc07c4261839203e20cdc79f104501560cd83cd04c2015407f83a503a2117c2f281b30242094411a827684c303fc1ef899500761164130819a88b3066c277845f0099115e02e8ba288034d242994039807214ca16fcb7904762fea13cc1ed043219e411c40558336015407f83df132a00ec130c823001f180476b879f001e090e4738242801f003c96a41878c020f7c90e405b86fe094c198879900a1015627780ff0076016c0c3805484870cc41628414830f0e942d08131009a01a422b8415003a090c411898d11ce061a121d20507be013403484151bf2007428080bd1046263430088330e4e48542ba41ad8872248c088c10110f616ca080d1a710f608ec26c40558486117c121808900b600ec59a8577132a03fc13086d7039222c4308892710d2040402a8111034b0a8c5cb80d717e104060d281ad039239242d0857707be0e94411827908ce1a6434f810103d64dda080cdf7127224944238923234e23bc34388b10c0202244a785750b961d8c23681010f861f1c16f93630e7e0ce46e842df880212446084101820231a213cc6010aa615742b983f684c303fc01d826100b509be773882284c3156c1ef921d1045090e02d803b01fe39242d08b35074a013422b806903360f340e882431046061e300879f0aea015c0c34243874a03ca0cdc03b026703fc1ef819b10450406440846b0c7631f202dc0ff00b60404098c0c10ab1040602d851701fe0f7c4ca803b009a01a420a801d017a263439381310266090c0e78100848712049dc80d70e820cc43b1879f113e192202dc45908be1d04458824301fe116422f8b3507be016c7c583a50392028c0d692171d320e2c461826f0c0245ac37e870722d9090e32e863508b2117c0448b3500aa22c407f83df00760e9402d81c9014619cc16f85010a75016e32e85170c6a116422f8b3500d203fc1ef899500760e944c681d1003a09443018463048609e402d826111be0ca619489610ad519ce04488db014606b416f92170ffa180474c88c28cbb145c22c845f0836086222cc5170c6a116411e846288b300ec28b863511620404240899508b248141e693b901ae421484b87c118a61dcc5fc46358a2e1194026920508bf0f340e880a3034a060c22f4559815e030c4c645238c02208a28bc4e50a2e1df432e81008a2f139432e93bc89b332a465b449781ca0fea235cdab0a2e33c2200cdc51b4e0bcc67542dfa772120432480d70fcd0a4628080e512c1066e300921c82f7260446a40f7a3da1a1413c4085874a093c37183c5032e2584301808513020a4446a40bd803a006499788568103196c4c5407da47e15aa01dc0bd01fe208401d85770b2a165c3f4807d0dc6020403984f109ca0b7a042c3cd02f502061d28597001a) (q (ReplayFast.packedGroup 6 0x206c21c810116b900e601c8197074a04340e492ed07ee00ec0d884008073065c1d2810d0392205c40e848d12f62d6c01c87668147021427c80ff001e0f1412783a50b2a028c4598b350b8e03d407b40a3810a165407f8821001e028c07985e3078a093c1d283e7166a07442e487270186325c071827723b241ec13640f3814602142ca80ff1042003c00b812916ce23843078921078a093c1f381d10bca172407186e5092e2bda051c603032e021427c80ff001e028c2f188e902221a6c0bd40a381fe005c0e4940f1042238457186f915d61bb4063408581fe003c3348017020604a4042892901fe003c1e2824f074a208c575860109a603cc0ca810d0146021441180ff074a003c00b8929020604a45758af309a603cc0ca810d168618043fe83c5049e258409980d125da205c90b857523fa0f8406c4103802e021407f800f12520e9457585ef09a60724079c91b0c1a248c43d82e304de459c129408581fe003c1e2824f002e208448d8af715d602140989198810b005c07f8aeb10422bdc00783c5010a0d5477c8185058e0724107838302060b8c0b084d30dda42cc277892b04d247b2042c603032e005c07f882115ee246c00783c5049e0e944b081c905c603cc088898102f625443b187d52456021411186ad01121e142c886e502f225f44c1887b11e6067c8cc8b0081e717c448d88e101e6183c06389230dda21ec5b58f59160104c649089231d46469c09841339236184449191a7026210d41b383b9100e2d3202dd1a700b502f601f80bc826324d458a40f983d6257405e800901562622079c91b0b5a2d3205ec03d06d63c5202dd25b107100962e8891c801f03fc012800f1046180445592c91dad0096012859509f2003c07f83a5166a40ec1088793046222cc2b581d10b7a17240794025801e00940e8805b0b2e40ec9ba821080b703fc1f38017001e208448d8adb00e64da403184f10b6248ac02d87e90871016e5109120804b03fc00b800f10420e940e480f900b6154c39380c3004a165c05e903b042208c447b88e6817b1f4c47a86771e321992012c91b0ab204a49b480630c22009449091a312f214144698b6c81071bbc223405b91ae154a012cb0905f62c5a007c0ff00b6003c0418025001e03fc05e83e704bd02f607f859704c2265a012c00f00b603fc012808381060d4c12f4083874a0f0c1a980f9037e3be4163837f058a083498f8458804b009447c800e804b003400780ff074a0f7c902827925de086444a8679010611ac30181bf052215d2007c05b01fe009405e83c306a6003c034819b0485003e02d8025017a03fc1a983c3001e208c1a983c30d421e4c11c81ed048502f6012805b01fe04c4034830f25de0fdc20a801d07be263405e8727104648542cb87408263009407f8187104648144a4859708d104be2dd84a4804b016c07f8025079a04bc03781d1007a1c9a097c3a506a60f0c106812f02621e4c4114131848603040f6824720ea1082097c3530786003a012c05b01fe086c00b83a5132a04cc11a823d061e4bbc03783f70262009498f803d00c613c41bf88230e4e0bfc00287ad0dae04bc3ef875903d21c2c85941339292016c07f823903da03fc1ef9205002e018c2788415017a10e4099426f95fa2c1431d8b0284a72d845a24133966e2d64586861916b9016e13780f901fe0e9409983530786016c1298069166a117c11a827706fe0e1c079833103371e4c0cd425380b603fc1d28133041a08d40f784d9002e09bc32c83fa80b703fc1d2813306a609bc106852300b6091c350853b03df094c37d405b841a0e941a983c3005207bc0f6822f01e6016c232838b00a20b1423d81d08a4704cc07f83a504de005c27986590a4648ac21c842308be2292099c01702660c3c11e82190c5218c427788e10aad15665848b390d7a2cf22abc6d902c9154e47083fb96ce04a4307892123462b6457b88b715f104ce09984ef240a25242334133802e238427783fb026514ae97384388a472d5c59b8b590ee62c321fdd205002e03fc410894916ce10e42d8426f81fe148c13780d1002e0fec49488e10c2224848f28ae915be2bac378851884df148c1e6826e8a4703fc00b882116ce238457b82fb15bd145e2518dc0892f3a8c4ad41f783ee2f1a248c92112f24722235c35912b9094e1298e5c88cb0f0c2e343e1849e4c7c12786ad04c64c5c20a43298c02205c2ba426981820f1412783a5166a04c40e887b5071503de1d292ed08be116a02ac5d1071100ee12783a501ed005e02a80ff002e180401d82691dae1bdc1e2824f074a2cd408185c703a224ac64b4269807603fc3fe8017078a093c1d283e7166a01244b0826903a2179c393835f0332246438e426981fe0e9400b803b1d82044414983f7035b085c356883282230f1412783a525da04c446c8942807703fc3008017078a093c1d28269021a00ec051ced70b8e0b1413181630206028c0e8410385260f3201dc0ff074a005c134810d0c021ff41e2824f07ce01244b0803b03a2036493582cb26f218b431b83f70db215cc8f640d9a5da15cc3b3403b81fe0e9400b8269049e0f141f3804912c2043445884ef0076072408881ad01e206fc06c85930bd20d7c20186370d6e0b2c94691ec81b30e94134824f078a01244b0810d0c0215bc3ca937900324b8475a8103094e) (ReplayFast.packedGroup 6 0x4c0428baf0be22eb42e8860f1086248c5ca81cd074a459c5b9408589922e8a009c08503aa021400985d109b617cc30789271296003c03c86df04ea12a4256884309870abc57a44ad8be6183c49091a3001e2b745e88fb917b112a6410879f09b2000437284ef0e2e0f9c10491190f6e08ac5e34085802612a40e184ad010912e65bb82ad16fd02162e885f30c1e248c8d38085055a040c5f144ad80f2004c254882d104a1bd422c81d28953070c2f984a90ba2183c49191a7095912a62f980790386073426186690ba217cc307892310f60e942548c25171e30441dc886b097210d2261c5d10386183c491887b124247941d2807909b2218c37284a9171e3184608846f098621ac25cc0d101121d9a254d1670f122dea23dcbe10bbe2e32009c47b0be617440098c390c82248c8d381031901004e0e18012894b0ccc9b38bd0802711ec254892112f2174429c9309002511ee2f985d10972003c26d860f08f6248c57b8be511de1b3c04b84a488f712e400780790be61744307892109de25e436f930904ea11ec1f391190a1e306a25cc5f30972190449191a7039a2e443b28c808973070c254892100f2248c8d383c51d46093c2f984ad839a09e624b8278895317cc2e881c30c1d004e1e084350be6183c49091a32176013c49688cd1246469c1b2891518c2004c61644a59aa2318a24bc5d10c1e210c49193d1171d11ee1f3936688d70f2c967445f8a6e41b222cc3ad016e471c36c8449875a093c05b8162888f093c142415782ae05440768022887b0f2c0ca83ad049e02dc26285c702c605da21dc4b904220a12217c3510c2d109e26d890e8843432447d40a38be2109c4074079814601e45f741bd89ca06f40f3407980f2003c0518ae905322f5a200c39f0eb901e60518bef014601e420081cb0b46169c62584d30de210ec6814401814601e409981cb174104ce1de81c302650fee0e68b82826710d40708c4a81ff137447040a3838603fc1fd80a3012e2fec06cc5d101b1028e1fd80ff014601e40998b3a87f703fc051800f17990b1e0e48bac81ff01e405180ff053203fc0078be30ba21ffc16381c917290c3e5f0858717b50b1e8f78b7681ff03fc57a8133840e210c2f98ad903922b5a07fc00f15b9028e03c81cd014603fc03c81cb19d232141d08132814701e40e680790146208407f81cb0ba20b1c4b2860e858f174449191a705f60b1a051c079039a03fc03c81cb0a720c3c5b98bad01462e8a187cd15191a1b2c44086e084a7028c5d640ff80f20c3c0da807904a6208407f4353a6522f62129c5d10be6183c49091a30a0a01e40e68253074617442f9860f1246469c630932906a62f62129c5d104a50d4e1f3805b1709094e2f982530c1d0c3e5fd81cd0ba217cc3078923234e1d945bc42f7975a4ca45ca42539242468c28281b51246469c630825311f6301a163cc910eca345a14bc8b90ad50a463aa815b208502060f5811b1d9602044c4427996ee1d945f142758d961b3c5f1426f97da162c5fc426d98921614636426b970a177c5ec426997ca4e4c63140ff8ba209a413580ff124217bc111426b92f2468c13480ff0a0a140c5d74269972e09865f886bd17f9097e3358c450b0e30fa129cc5f175614145fc40e581ca2552121c3ad112508fe45d88a68463178c42842238ba2175a0bdc4e502f508761f3821c80c71394031421991622382108c2f7087908362bc84a883eb17bc31141ed86fe09aa0d8c3c30e4100ae01581f4835b0e3c499419f801e0fb201bc64f006d066e020823e830f0e84224417b8be610ba0bcc3b50959006e2bc801a82970f4428541318ba60e5429f4079838601e2081c6cb26a903de490897901ee2fc203cc10300f204c42f989530c1e248c8d38bef0d622fea03cc07902622e5a099d4330bde3392098c2a1020504b661b87891801040e5f58079020504462f785f319f9040e6158c2d173a1744079c3bd125d036642193290da616ac85c4085985630dc4218bd280f303cc06c8079179a2fc40428bfa80f3036403c8103052e0a7c0e38adc81b301e406c8102820b0ea402d410381ea17442f785d71246469c150810196f21d945fd40ff85f6318a07bd0f717f903d61508bf081e701e41508bee81c70f5405980a7022a215a06cc1c701fd028e3fa819108de17bc2e887ab0bae248449188bf10f6469c11d8f5911f6002c04d812d02961cc443784f680f330ac2e88c2d17d601e461c83bf0ce901e65f58c2d185617bc2e885d712424794378807901a20f3477340858bde210a02acf190ea2014201dc2b7055e0a8c6bb40178c020a4c76b400f81fe003c33480a31046005c3008ed701fe003c04280a3007613e43fe81d1041217242b981048077208c01cc1850f3e207200bc0a31046005c01c80850bc613e459a81d106be2464393401781fe005c007803911c2021401d8ad915d2015457b403b8c021ff427c83a5166a074408685e501b20d7c935893d26f20fda01cc0a3010a03fc00780391046178c0cb84f9078a093c1d28ec106be11e40d6881d104e4c7c4c089428073028c41180ff001e005c47084ef010a0724a0780a3007215dc30889230b26065c1d2810d0392093c01d83f724564de400c92f900de058c2958ae68077164c76087fd0392065c1e283a5102e20740c089810abe09d43b386a30112))) (q (ReplayFast.packedGroup 6 0xfb42f693dd272a2bd2369c5770f4503de15080f717cd1ac637d867d0ad503de35880f68d9f16045fa465b8a522fa207bc65b038e0a845bc82a101ee2fe45f88ee70a1e2fec0fa8bcc81ef175407b86b7a3322fc209cd24702a604e49b546b38bbe2f72358c7ad26d91ab63d18c728d371734640469591e646645c24687855a2dda342c4e70f4519de2f687b2869f05fc92342ef879a13643f9834f05dd19d63e7818b010d19ce3a984fd02a6242c9b5466b8bc6163a332c5d30baa32b21bdc76906f50d963bb83648cbb0ab45e6465b87ae06da32cc2ad17c918ee6108c7b0eee31ba31cc5770f9118d61de92728c671664118d29908ee128482482308c5703740278530849725f44bc824a81f7497407d462380ce008a30bc11d02e9182e789875a8bef03b49cf45e5869a0afc32b87828bbb01ac2738126886f10dc42683992535175e1e7932c8b7b1bac37486268b6f221459241dd890e21820edc1db03ba22f22d9c73b073618e22d8cb7302e62df22d6c3a1073e2dda28ec39b07422dea27ac4f50a3916ae2fa936e8b471bbc04545918e7213d499b458585420a6c5e9457397f21da45fa455996ea0cfc5bd4411882230e2220c3a10881155e0d48b84864707ac8e0898906460daa2a3c0d717b1132e87f83d888272c94377841289830cd45be441b855a155a208c1a918590f7e1508b9681cf4fac1f480e685fb2dfc617814918010b6e20d84688137026c5d982b317d506de0db82078ab22faa0dbc2a1013b0a8c572409b85420a745dc401585fa314463c801517be081c5c581cd055e2bc200acc7918a20bf400a809b15e2137c60692e512d6027463d81c907be2ea47838bf7049e3a8a04ecc5101362bc463c86cb09be3034972897311e2177404e80891aa2317204ec01505fa314404d8af118f2137c60692e5104231dc15a8bc512e222b40ca83a51e9231e439d839b021a3ad415d81df05b60ce41048c20813700540e682fc802b2e2c17e8c7918a247bc57881cb1752027417e8c7918a247bc57881cb17520f9c3b2897510963d644b591e523461b2c74e809b011e02240c887f50bba27cc3b3804918ba0344606846f099617f40db84c1028222fc0dd80530a8e0ee400a409d97ee1dcc62e4097813a025c04a8b76813b2b5c04e8adc85fb0bf463c433b855a2f8a17ecc3318a210444bb88cd05422fdc17e82b304122f1217ec2a117ee1b2c1ca8c2123e6087c15b82ad067630345788bdf03d60ea4127844704ee0bf45c5455f82560f622aec195075a04322adc2b304122b6a2acc2b715bd155e15b8adc8aa746b4630453b856617da29bcbfb0a3f082428f452b84120acc5de452399023cac612451f85662f22208cc790d6230ca207c40f0822213a287c78d1b5219fc15f8197079e1ff4a0d450b873612ea25ec5f110f221ec4418979124625dc9a992250c1d0f6e1dc877107b512ae108849784aa008a224c3510c1510ae0e683ec882722344c1881484871ff43c68243259236a201dc03b164510269c48d9085e304dc0ba427b87aa065c3fe8e8b01de21640c5817484f3004c1f640f3899203ca128c15b02a60b443e78174844b0f3c3fe83a9057e06541c58251069a3c7400442238752093c20982e483d3015c0c492fd1fa505f6168833081ff17b42f78e0480f30d340824013802603fc61581e911ba05f40e1801301fe30ac03c8223170606540e38ba10be64ecc30780d1125a23341568bd7089210f49888c19044a087c602426b855a2f5a111c01302fa03fc615807918aa312c8cc81f5124624b45eb887b119a459c1d48c052402087c4398c4d183200e45d0417d8026315c00980ff185623740be41e9801e2ba41558bd682fb1894625415d8f260f2c0ca83ab06a2053415f8f19085e3f24028818305023e74823812d80460c0412a821081ff004c07f800f17ae31540fa8c4a81ff070c0e6801301fe2f5c0e58ba10be6509c62a40ff80263e445c1807903962e842f983a50386183c491916718a903668e2896b234642ec13d8af8810b12f4491403597ae2ba49c88b82802700d407f8085055a021401a80130ba203642f78223124623bc09681c915ca1b3c6bd412d8bde125a06cc085006a2bac04b80d918c1021601a800f0026174456e8bd9233217bc49191a704f2072415b8bd2806b070c00981c7039600d404285ef0446248c8d38278810b30b41568bd8806b01e400983d101de0f340e581c71f1205a40c080850ba2093c071931112863b0437286f504364704096826b0bde11bc11189211246479447791a7097e10242db87ad0f160bc40938065095605f4035815d02ce001435f86d90cb600d40f48103257210ac62342f187a203bc1e6824f128604942748597129909ae60d8315180d04b603c824f00260f4407783cd0396071c7c48169030202140718943238230b42f7812c810b1744042850b04d618945c882f117c909ae2e88c630a3e09aa285c24f241e046c4a186e523824fdc6098315184d02162e88c39182a2dfc6168085018e088c3728923241e21ec2ef8bd2898b0a240d844ad83e2091a042c5ef0be2375a009c013010a2e745d18bad0bde094e1ca9432810b004c042800f15b22e545d6809709b60362042c013010a20840e68b731746136c5d5853904a502160428013001e2e541578ad8895307345b9408580f2) (q (ReplayFast.packedGroup 6 0x2e9c2f9805b18e6136c36586e10e81016e5d383a3189e10ac304843f0eba3314356835b1c0a0fd402d897c8d5b10ac30486ad010631d23aec42b0c1210fc0cf80fd10421d743568e03154a153202dc05b1c051d762158cc48e8307345c44681807603dc0b582df174e1a042ea829b0e811ab61f685771132217c27386ac8e8310fc6c9468187da073414d8ca285bf05ac3ae82df0d0203da374c5ad03ce1d02340c013039a1a0436785d30dd215dc30c87ff0fce13e42f1880f17091f9e2f987e7074612041ad881a8fcf1f9c5c2481b998637fc02d897d26b51ffe30c85770ba6004c3ff84f90bc61f0c407c6b1088225f23ffc5f30f8631643f3c9090d611ba62e983bd0be64efc30680e1124225e4358c3f518c51a0600981cd01fa208430087e701760dd434086e901c21ffc2bb86b109011ffe5c289e30a991ba634085d30c02208400983bd277e15dc37486b189f2178c47486b08dd30ef42e993bf087e1202340c0130c020ef437484f90bc623a435885770d021ffa358c4f90c02232c24386b107ed1ffe2f981bb234624849df86110baa134c66346e990421ba23f3c01310420ef43f984f90bc61ffc40787e70ba617cc0dd93bf110e15dc2208b76901f1ffc00988210fe6178c27c85f3101e03843e1881584e6173461e45218ba617cc290480f8ba60ef42f981bb277e221c2bb84410f851ffe3ff85d5053632923ffc29b087e36523f9c3bd103e0a6c18793bf0fcf03845ec45218a421832374c81f077a10a4340c0e118c110a69df843509a6120216fc16b01ee00ec0e8842910463e6416f86810dd22bda340c1cf0ffd159e82582eb1f8910a6007801303a22cd430083c90ffa0ef42f983a3085213e47d8815908ee1a04992904b1c4248343aa80630aee121c028861107ee19f44908567065110a641084290ba6157c337c61915d510a600783bd0be619bc0dd91a3124210a414d8d98885310a463e440196262c1c5888129080106f658781bd19b51f961518ad88ebb05ac07b803b0eba1e1c25481cd09662e8c5ca8bad2332248c43681eb0f9f0a745c947ab86b20c8a3c3cba303ea2eb23aec00f05362e52395c1e719b11c4e1d085f3277e4f2430691f902dd1b3e63081a919010b7e2e985cf05be06a4708466f81c203545b5465d8ba617545c7465b8ba6173c63544b38ba61754647416b82d612cc07b46098ba61e1a0b5c0f7054205aa2d1cb73172a241c5d6416b802600ec07b8b9d0b4605ac0e945a3a7c210fc616439f8d9a0e7c2d1455f89ca1ffa2a6c5d5077a17cc9e493bf0c1a013c06d8923234e241c29844cb8a0a134c9c644b3854230c216fc5d30b9e37f2137c2a1173909863868713011505be027855f034103de5f3816f01ee00ec5fd85d3172e20841304225979a07d45f8416f8076074c01d8b970be62fac1da8bfb0cba174c1ca845d286606ec5f780d1017e12cc393416b891e0752080c6bd17e103de01d80f7172e17cc11281cd02d62fbc3208923234e04020b5cb7917f205ac137893f0d9e17345fd416b96f2175401d8b970be62fe407b83a30c1a248c0b58be9057e0d342be8bfa82d7175401d8b970be6183449191a710f627141dc93c9277e05ac0b784cb17f5089616f8279172e2fe456f8bef0bda22c432085d10a9a24844918bfd2346469c5928be917f6182408086cb0fca089216fc1d117f2196c007819f14ea1c9c36785ed05be04fc306892311fe2fec27a8bf28cb72e5c2f9860995be2f3431e8bfa85bf174c2e78db881ef00ec07b801317d62fd45fd866f17dd03de07b8beb05be2e5c5fc8bfb17e617cc1ca875c85bf29d40e940f78cba2faa01dc0f700760b7c0e58bea85bf00ec5f3872b0076182416f83a317f62b7c5fe85d30be213940e48b7912d2183c5e689211246067c4bc84490cb51826395803b10420b7e56f8bf909ca0b7c0098bef17ea1b3c2e885ed0c12248c8d381c902010b7e5fc8adf09ca07245fd8b790f5625a45f98bcd001e067c36785ed23221b8446489230d7e1cbc43d82df0f9e3d623e0c7c10b951cae01d80f717d500ee3f381cb007603dc60042cb8e560b2a3f3c03b05462b823e7c13f011241da287d27b252a36a204ec923041900ee04e80f70a1e00ea3e1c29b16ed143e0e5882d03960a6c5e9850f1dcd1f062e093248f7f17b4176881f0c1a248c47f87bf0afa31f48de8c6a8f7f2e348de8b868f4f174c27286e10c1e1afc49187a71d491ee6a198bd68f6f07cc94147b5847629240448866889b1ed45f1844d171d1ed612187a90f6613943d547b392d22f6a3d4c1bd16ed090e5f08969171900ee04e803b0486003c0e488210746067c2f683e70546503c292860d12462bd402d8ad68f33248c8d381f684870a8c12147938ffa3ec4243847909421d547da80c484870a6c56e403b905a02740eb803b04863b9a375cb511baa18f46c0437b8b020dea04ec0f70dd602740e5879286a70d4c6254793838e2dfa04ec6eb01ee02723c1c1bf248d027604e81c905462b5a3bbc1e715b91dce2bc8b868ecf2c140f38afa8dd71bac3afc1cb10511d6661190ff18391d065ed910117c11cfe2948c148e63079c5e94721839630e2375c6eb0baa0a8c57b83bf0e331bcc0e789148df32f8c7b28bd68dd7175463186e9839e0bea226c4e5089a4e5a36cc96915ed1b5e2bc8c6c8dab) (ReplayFast.packedGroup 6 0x1312178c2bf05e1131617784ef03861b7c3028e49059a016c1e8819707161cb4145816485df0bbc41643ff87fe1c1c385918287ff4624388918485df0bbc1ff83a31c92018429c82cd00b6065c26283590e26491c113815b03e20c24148836b05fe1d3441182630e5236a2389c2ef059a016c26283590392012407780610bda14e41768772898b0b3402d82ef032e392426287ab104510362a782b50e2614a41548b2687ff06fc177c1cb05dd0f8e1d1834b03623c4a177c3ff05de0d64166805b039201241d180610a720f440cb82091e26385c09b8787018a3f243db88230db64cfc2e085091b520f8c341840d060514262848fe104c51e1e030853905da0b3402d82ef06b2072402485ed0ee7207c3b9860c85df0f9c1ff82cd00b60e8c0cb82ef10464a7414592191b510bbe0308539059a016c02483a305de4fc40c5472d8cae3cda329cc9f193207d464945678e5a1282177c3e705de0ffe0ba882285df0184166805b009214e4176859d0746072417782bf0bca438c22f910322423fac56d42ef9e2604dc871427990f64e5c2be8be280870d641d180430eb1069611d86611661018641681cb04f20fb40cf882d059a016c0e4856700c21e1c2f184f90c06065c41182ef06be11dc3d58359037e2074923879b0f2a1e4c11386530611018641683a3059a016c0d280611046178c27c83d11f12065c1af847910ae056c0b6920307fe1d543a687bf84c636a20d2c82d0392067c0d24787839206960d281cf0f0d1eae1498ebb042d159e41683a303920b3402d87ab09e2018627c83d10c06065c2c985671f8a232c7e4874d00a21a0c03047ab833e131c0d287878c221dce49191a7089b113457a824315da16b4880475d88f2215a3acc0f107a2065c3ac41a592520c3c240939303491d66123828903e20d2a3a0c2b505522b722a7c54f15b51c4e1548b328e070f440cb824f0752016405d8e2108b5161612090488953093c1d4891e889330c4213c2ad17b90f6e2698c628787095485141a5a78a2e320b6c4f9216d05ae1e887e3017e089c835885680ff0a6c5f1405b807603dc02d816b00fe20841ad85ed034a03f41ed83c3057e073432e84270a0e16141de816d0d9e17b430784c70c1a0e8c21f86410952034c2248b848953315c3698b90884f197429c842709520e8c38180d3010611243b94703940a2e4436b854c895332049ee8082884f17b45d68baf16e62e944848f00882717b462b86d7084e2f921edc5ed039a19741ed85850a4612a420985770afe0e84381868528661822381cc491e56305a2c2c65d175a2ebc5b9802505f6020c5d0851b898e1b4a1edc585041a15e449084a912f23c045d741a590420d6c2f6851b0e260f0c15f81a510f2248410683db10fe0e1409f865d0c1e1c0c7ac855f15ad1c4e28d85ed0e82148c8d185d31242073c307451b95b22eb428d8bae87b31e1c5ca407f80fe208a0b6c9211246468c754887b037232d45028b91190205c40b683d88b47197440744f58b021532259c20d08a22e1a1edcaed1e0e31b20d2d1a31d5239ec57b4081834a22da03fc3db02d6016c2f680f7007601fc27a84b30cba168c04085919d6e190462940818b220ef41a682bf074617b44908923234606e42828169248e31842be8b83286616b414e808116e9168e01d805b02d60f6c07b84f50cba01fc25985910b46484c40745a381ee016c0b583db007601fc27a84b30b22141c1de850518be2e1463089e30e2516461de834d057e0e8c29c82ed103e4f240b48057266604fc3df91b70e5e226c3f944f5839a01fe1a682bf074617b43f389211246468c03f84f5077a168c73d81b9196a09744c78af515ae05c430f44f5975a15f45b9407f8fce0d3415f83a3032a13d494e8d9102b207b4881807f263207ac06485a30b21181e30686110ba61c0a2d1c9211246468c8d38e7b0eee2bd227ac34d057e0e8c2f6853905da1d744908923234623fc1b483bd1cf606e45798af512362bb40b484f500ae04fc999436997562b645d68591174a2e8445883688b0b16145d244a9877a17b430693c9124205cc4bc8f01184d0f6e3f2816b00b603dc01d83db11ba12a41de85a30a0e07343ac817327920c342c091928b4707342d144a98bda2eb45d09433074212a21edc16b00b603dc01d81cd09660ef42d185070eb22c940b991a312421f3440785a50ba6181c1ed8c7c8eb327446118c2516fa1c4e2c085d30e25168e29c82ed0eba207c9e489230b6205cc8d38759184912ce0e68bab09662eb45b98eb7124621ec8d3823b0b4602243d587ce8e071c0c57a47e58076016c07b87ff103624848d187410fc9206e46e823f8f9a3adc11f47ff80b603dc01d87ff03a1203e3e684c70bda3adc3068c7d0da62e32121cc7d04862bca3ffc5910e82468c49087e7839e1f362f691910c1e174c63e475d841a17b429c82ed0c1a174c6354741964a11f457145918bda2eac56c8bad09ca16042e9863d0c222e544918a750e4e23fc2c88ba488130eac3e6416b82d6016c07b803b0812074a265cb9d164a3052204c40904de0a8429c8321099630b2356c2ad17b51a065e98c37284e139426d85d303ce2b946158975091e23cc190860c88272e442098b7c8c1330647958c568b0b30747958c6c85bf1904626416b8b0a03da02dc0f7007605ac16f8681033e))))) (q (q (q (ReplayFast.packedGroup 6 0x4c16b867709de086407481130a4e02f402a80050e5e237436f860f27c6248c5eb8be3234e09d495a42d781d201b400e801300c20b3402d83d1032e02f401f803d00aa0dac3a8874b0cee0a544a1837704c64c640d883ab089903a600e801300c213bc90380e909de119a164d20708cd0a363a582f908bd09e62e98845256909b68178ff10a96404a120cfc90501080e0929414830303bc1e88f890302215c0fec33d0785063e03284ac82bf0dfc1b990da829b1b545c740718ea21d2c3e587be80ab149c785401d80c2065c166805b003a03bc0e381cb0e0601543d28351029a20a430283790f1a175c0bf82090dea0a2c19e8281253a428c1c682d100e2049c1a28f0a80e3207c26384e70b361fc43539053027e19dc307892310f6068425c405580aa0b3402d801d01de057c0ba80610e06071c1e8858504821b6c7e788550c5201c44a189591c850156166805b02be171400e80ef02ea071c0308055031e1f7434b869d0042014478c818a831f03bc0ba8071031e36a4131874b1e320b240c5407186ba3b1c4de803d019d0156166805b003a03bc0af81750e06071c03083d112860dcc02a837f0fd61f74034d0db21c50156166805b07a20074077815f02ea071c030870303960154789850f1c2e0bc406781fd00e2166c0348c29055a2f520fec4e708ce047c4a18623068a0dcc3f08ee280ab17140ba83d11e3220940c086f704c6125c02a81fc8383138421c415f8ebe0072062cf13019e080c1834069a7d615fc3dd401b988230f461f801b189100863e986970592014200ec061059a016c010801d10420de40eb81bf017e225a00ec06906a21e9415f819703820f440eb83a31f920a04229830121b6033c0af8fcf085e082400e92070faa1f4c8c780c508d24e0211ccbd10a522f920b5c73f1871008603082cd00b600843fe882103ae05ac13682f105ca08e2136c0bf07561ff41e880f1063a1be41be87d7051a36a211cc2cd00b60184010882103ae05ac1f685ed03e3106c340402180d20082031caf715da2b8c57385cf09c2031a021c5790afe30fa010c043001a008429c859b0bda0184166805b03ae1b8c1d1835b00de181c0d28921124602244bc80cb058207c40df82272456073c278914f218e152c03191710a9e1f2c3e9812f0eb107c61bf83d1026e0a5404391d723ba240a097c1f11e15010e0218069839220a2021c0210bda0184166805b03ae1b8c1d1835b00de181c0d28921124602244bc80cb058204bc113840d0d4201a4021412f86fe075c371853907a204dc14a808723ae47742d7812e8197032c56b857d15e9032e13c82ee80df14e42bc93dd170e1ecc5764063856a032a010c061059a016c0cf83ed02d6075c1ad8021037e018c11c806f0f961f4c02182351e1901be1ad826d008648ac11a806f007a4f6c2b8426d8fd2261a11cc1d70a9e01cc10b86790c5218c410e86db1c4e4e02031c1bf01e205ac0eb835b07460f440cb80630f1e1f2c3e98217008601a41be8fc90e29018e2cb86030ade15c424685c3044e47f435080690eb1008603082cd00b60fb40b581d706b6180c0cf83d1032e3e24031823905b6003417487cb0e5a0b3402d8061033e0fb4031823907a23e2416d816b03ae0d6c0cb8603001a0ba43e9878f0ec605a41d18f19137a00843c28205042a4da4136824106360aec2f884e50dca13c418c82d7182d0ba61ad8f1905d21fc434b869d040a05dc211922b060a15ac9ac8ea485b70b3402d8061033e0fb4031823907a23e240c0816b03ae0d6c350856907da073c166805b00c2067c03182390d420f440b581d7103e0d6c1d18f191d061fc4389806910ae4e7c37282db0be2031c5e8942718490b6e6408be50db22e4211cc3d11f1206040b581d706b60e8c39487670f960b6a031c2cd00b60f447c4818100c205ac0eb835b074615dc2cb87df0fd21ca43968021859a016c0b581d7103e0f4411c81f110ae0f0c27880630112184416b8923170200845ea42e987463c643a887dd0b0a082c02a8205042a0c6c17488b9047215ac3be8ea48ecf250c24b872906fe161488193808e5b01bc01f8f0a8e53250c24b837f21b51c567ca87848ad31f2c2b4846900d2057c11a83048e270f440cb8239041600a422fd22904290b6e2cb8e831e320f444a1837f04ae081422f88f505b50d4e1a98c60892f125c4a1470786fe1edc10246f9817e0cb22efcb75177a177c5d84699873a17540d041a5839e18440d2892284d709ac61544a78d321a7c028444d894e16b422644c598fa50cc62944a791ba070c3078923234e11341a98a3d03ea2f5a226c8dd190231843128c368487436c1488714834b069412182ef8f522e3a0d2d1a710f6503c0d287668487248c43d892112f217549c1823b1afe14a46d240cb95ee14a4571406180c207244164061905a13141778061059a016c1ac80490396032c10c84a7037e13bc40d86df0486248c2c0887b234e1134923822703e200149f18b770df22b72253c2ef059a016c26283590396086402483a300c214e4411881b0dbe090c4918581234e113417887b7041205d4789819709de14240b2818b094e3b8a284c26309f61422262c82d07ce0b3402d870701de20b41d188230092131415f87aa8e1708a42168bba8e0f20b472482cd00b6018429c882305e20b941d181cb07ce) (q (ReplayFast.packedGroup 6 0x248c8d191a700aa17cc56d806103760ee468d81e71a71018606b8d210a42357a02ac72b19a90136145832c80830afc23580290601006e0308041059a016c00d8055002601343718197049e1d4c1e8806301e201bc17081d70b920faa037c0f103ae17240044063832e093c1e882950cfe018c1ae851712b205d490f406380261b8c0eb806f1f410156166805b00c20104371801b14ea1c0c0eb4043a34e136c024404180c6018402081cb038e01542f681c300860d7446e860f124621ec2ef82b305522f4a021c01b00c21d4c064830900c601040e38013059a016c07780ab02ea082470b80cd008614cc0a9818a808703bc3a9859909d2010c09340c980c60b3402d806100361d4c02081c701de02ac00986df11ba18140e580550bda070c307892310f623bc8d385df06a6012413a88cf0112032429993a9282e054c07385d704a20a2c91a40e787a219d2064c5990fd213a48b9822b2231031643e892280c70104166805b01de02ac030806307a20d441ae894303960a2c75540bda7d6039c1f482f5086502ae3af804080d317c407f4063859a016c030801b008201a4077875307a2018c055875f02ea385c1e8875301de018c2f1802309fa054c29a40ab81de0d3c039c1fd0045018e2f1815b0522057c031853509f605da034c59502da0602020c0690026086446e83ed0bda183c49191a700e601041a9407380d2004c1f685ed039207c2034c01b059a016c03480bf00e61e0c113407380c20b3402d801b00d227e427880731f3205640e483ab0bc61d4c4148eab05e24c9437a83070b823f3c24e4073817e3e640e48753090a3e84113806f85e220a2034c1d700c2006c3a982cd00b60e8c1ad80c500d2018400d83a3059a016c1ad80c500de01cc1f688210bc61d4c05580bd06fe16e42dd814b23ae477499f8089034a15dc29640c5858219ca05ec06f015604dc38440ab80de1d4c1e88197025a0c0a039c75307a2065c3018595112204e400682270eba3ec2037c753121a056c7da859909e243ba034c3a307a2065c15f84530602436c255406382b63ed483b405580261122020c8dd0c1e248c4778035012e09d4467402180422f9200ec11f2469006e166805b0036007403080410026013613d86e310510106166805b003603bc02081ab003a013410481cb038e004c33b81970bd211343fe860502ea1bd470b818b08064d2a026c2cd00b6006c02081c7003a03bc1e881c3002619dc0cb81cb11ba183c491887b234e11342ef87fd05e20e2c1c6804928662f8c1528c3680932f5c62a890717050106166805b06e60dfc00d80ef003a0184020835d009a057c1818049038e033c0ba404d839601c44144041859a016c12a8257003a100c1c3837306fe006c077801300c2065c026805506a2010430281c702ea031431685e9038a172a020c061003601541ad801d0081015600e804d06e60dfc166805b01de01240e3806902e90136166805b00c201c4024c1cb0083004c33b81c70899008662b88431901006e00e806100aa0d7400982cd00b613bc00d8021049e01248e0877d0d42082c6f08945089e03e434940218036007400986770432018402a835d059a016c010812f0082208402180f10012075a021c20902ea08d492c83048083018402a835d0036007410c80130cee0104010812f059a016c277804301e24c540048035012e39e403181d680870b3402d83d1008200740098677052a3ba405e402180aa007403082cd00b61cbc46e860f1242248c4bc91a704120082020c01d00aa01841ae8219002619dc0208e43046a006a020c2cd00b6095c00e80610e5e0a0446e860f1242248c4bc91a7004301c400e801307da237411c8073280607240a6401b803a018402a835d059a016c1e8819701d2006c0f58989089e1a4c055804107d5006e166805b032e0f44030801d0026015410c84ef01d20d741058021009a482c978801b00de1a843f488210f7a010c89c901d229e417c216810915cd01be00d87fd059a016c030805506ba00740098021009a13bc10c875905260eac32f83ed0dbe01bc97b401b803a0b3402d819707a201840098055043213bc074835d0042082c905867700361a8400680bd9052018e00e82190026065c0e481b107da00d403780970349006e00980bd0ec60704233801a809b0b3402d819707a2018400e801300aa03a414a82091dd201340ba8e1707c63c4c19681d6809b0b3402d8013275e1b94277821906ba086c8e780bd0d4208dc2cd8063060a0014429804d277a110c0cd40bd8b1a1fc2010c2cd00b6065c1e88061003a015427780e906ba0dcc1c3825702be390c0f980bd044e00843ac40bd859a016c030805506ba065c1e8801d002603a4104825502be032402680bd15d22bbc57681c91042025c2bc81a481d30d7410587510e960144400828d0fba091a039c0130f7a17b446e860f1246469ca018af5055630da02ac01d0026018410c805506b61ef407484f300e6166c021901d0fd610749e7928722d103a600e801300c2015427792070fda1fac23140bd849e0954064804d00db106c5724055803a0864009805509e601cc2cd841d07da010c89c9115203a1c2c8a74055803a08640098061059a016c16b80f109de19dc02a806d06fa02f400492e10446153c01a809720aa08a47f240bda732481c08b4055803a) (ReplayFast.packedGroup 6 0x4fc402887970f3a0cf4013802305220852008c2bf07ce0e8c031882309b2004402986f5048624ea023c01b0056013424781d3059a016c03180470aee018442f818d09ce491c311939880c30f9c72484f91046232c030806b00dd018e12a80ed08f202a491a405589ce4a62023c02b009a123c00d82cd00b6074c1e283e700c60634923882300aa011c2848291052601ca023c5f7067a008c0ad8065008d015602a8629042d02ae2f6883080ab006c015804d091e074c166805b07460f141f38063031a208c92385090bee02ac2cf86ab00aa38d4486837c80ab006c166805b091e074c1e2872f00aa448408c811f024a161425040558bd6194c2a2860d1242248c8d191a700aa002c6b68b251a7102ae2fb84e70c460b243528f370c621b6c1094063803600ac026848f03a60f9c166805b078a0e8c2f18e4909f2208c029806300de01ac31682910f6e1c1c1c0834b08f20d7a035c05300d61a8a037c053078a0e8c0c780c90232047c02583c30696008c2b0870680d7014c1e284e71f8a164c825874d046205b40a98263040a069a031c2cd00b6006c015804d091e074c0308822809b00ac0268063057e097c1768e49059a016c41184d90f3e20b41048057074607341f384170bca0a2c871846b00ce20d2031c01b009a4ee4187825f05da392401582cd00b6018c0358823090220b41d181cd07ce014c40f80c90d3e02ac1dc806f06fe0b0c13190f901a210a2037c2ed0c020b3402d83d300364ee42bb80cd00de1e5427f86ae815707d4612406f903e134c186406380c60bb2026c2cd00b601bc104806f057e00ac026859d003620b41d181cd07ce179440f80ab1246469c0fb9121023e04941a28567060101be01582cd00b6013400d806f105a0e8c0e683e7103e02ac491887b234e02b40f980b5031e26f408f81250ace04641e1837d060102d6829813f016a1ba45c740b5903e3d640d0839d17c502b6166805b00560134411806f105a0f9c0e683a307a61674724820b015a009c07380ed023a0464144834b031e4e6435140ad859a016c9d7820b0036207c0558923234e00ac2ce8089016a02a4091811f06fa02b49cc86a30dd2079465c40e7841616742ee83c3004e1a8c0c7834b04ae0a2c36d83fe815b21ec2be866117c502ae25988310c1901be01582cd00b6208c1e9804d0b3a006c41681cd07ce01bc8fe80ab0232047c4a18217068a4eec72140ab85624484056406f89ce02aa028c2bf074607a2026ce4900560b3402d8823105a0e8c02884d900220a2c0c1804d08d50146166805b104620b402983e7005607341d186011c92006c03780510b42039c35186550cae414c16088e3247e0cf448b40e780a607341d18601031e032408c811f245a0f0c1be80230a0215ac2b688e32665014603782cd00b6208c41680530056073440f83e71c92006c03580c90d3e039c1bf82c32626098c028823721f20c6c18280d10d7e04fc07485f3277e18341b383b9124621ec8d381a1101232c2074c81f01d22eb41d087da81cf01bc166805b00563924411882d07ce01ac064869f09ce014c0e6881f074618041e980cd0c6e1e5427f81dd0dfe1cbc07880e70add03c603782cd00b600ac7248823105a0f9c03580c90d3e0f4c1d18053019a18dc0ee872f0f2a0fdc37f84ff09ce073440f84550652039e25081690112039c2f993c90c1a0d9c1dc892310f6469c0d188071961039e00d80e701d3323c64181f51911039e00d8bad172a1b3474e40cd8eae085473593b7060103261d183d3031e26f402580c905860df413185f68193014c1e9821507161e5414583f6815b207c5c985f30f321832055c6ab0b42131c092861122421e62037c2cd00b6018e411882d00c3085c029c6f70f360fda026c33d004d00ae166805b0056006c0ea8b3503a236440ac8823009a02b405f80530046491c104818c80a700ac00d81d503a236440ac83a307ce02b405f837d122501362f184f906be4c9423b87550e9a121c13183f680570b3402d8061041200ac018c30f055e24a2015c01b005606341f6859d00c2074441181d507462cd4166805b07a601340688063041620ec14993af07fa00c4029826c80c7246c03792a9270d014e08786111242468c0558b25055e2f42026c01b005606340e880bf03aa0f9c1d182cd00b641ac1be8023063a002409e87231cd500ae41186010a72018400d81d10bce07541f383a3166a0b3402d83d30ffa032402680d1130220ec1498865245e38841c581b30ac608441758911005600c611e80310252246c037860d277e2b7449183b9234e079c5a640318062073c2f986111242468c0dd836707720ffc15786bf284635fa018c0630d7e0ffa015c24704361094253831b0d7e00c40158129123601bc30693bf12460d9c1dc91a710122d32018d00120563fc48098fe71fee40b4336805300621064826402b8212415c83490450056413a031c0630bde0abc6718ce119ba1ce413c40c99046180400d81d10bce2cd4166805b009a0a4c91792850aaa0d7a026c8230c02006c0e880bf03aa0f9c1d182cd00b60f4c3fe906b009a0c741be93332509018600d81d1017e07541d183e7166a208c166805b019201844948417054e0c3a064c2bf253a3f4c12a831c8157006c1b440618e820182037c4011629018e0de8d0a80c3006c58f86111242))) (q (ReplayFast.packedGroup 6 0xa845fa41c1854206f65f781b38f122fea0d2c2a116f1068e5c18b79004a2e4203bcf91034a01dc0d084c918ae176c62a41a198c6176c6304077802619dc30793f71242248c62b8c75140a320463191e510f6469c237851903460684404800b097e01dc01781410d8e1b4439b840e834b3e445c881a527ed062e5fa8bfb09d62fe2084c921124624b44bc88cd0366042461c8b9103163202084c1ad0a062e14616810918c106ce49688cd124606b45f58b7917fa04245fd41a78c0a175c41640a397fa2fc45fc8573014506965c184c91709066e02d803b1731033626984e11bc9032e491887b232a24848d18613234e0ed41c985f30baa037c00580cb0a2a0332065c5d50195062e1d980df8732248c691892c81bb205c2b74007800e12dc06f80dd117e1f442a4871f09ed060e1a091b126c504e61ca85d30be604e432284ba816f165c05b4179802630c20bbc219002905ce0098c4e82df070c00a416d84be16220b2c8dd0029016e166805a827704ec165416185260f820afc71d02c105762ea86b882b7131c307814b924621ec8d3814a80df1e9c03740d9a1ea03620a9c15316e1056619c82bd05ba3ee20a5c7b5088102660f3814b013105361cc814c82a74e4c703414d8b9e0524062414b824625aa062c5f3018a183203ac14900e904f61e093bf0a86227a096c5f1025904e62e98260825f10c4106412d876e14fa05fcdd9017e360a089c4dd022504ae15e8339062d03ce0c38922815b174407940998be6175430680830159023634783430f8e1f243b685bd0c4e1b0c38b404f8baa17cc306892310f61a640a08661011a02644928847124e252c1dc830d067210d402783110f8e20bc401873d0e661dbc2de88110d8a1c5a094c0df02e24e1a056c921234642ec491887b0baa0e7434c8661013204ac8d181930fee0f040ed80ac8247468c4bc87b1217501ce19a8072822f1f2c1268da881932ca40648b5482271b9c307410f9f2217b465f8233197904268d484ae8147160405140f189ca03c2081d20110f6248c2c385a904e103fe2948d09043d03e67ae896a8147134c37680a281e3134c5a040ed857a03b203ac57900e903b619c843681d315fc61840e785522f22069c96b12ea468c42581b9019b468c3fa81930376076c0b740a98b0202a2065c3b507421fd42f981930c1a4df49e48923009e21ec1a481a300ee14c2064c1f516a102fe0fa8dd2816f3c643c588251d06098a056c6bd2176001c57c40a9877205cc3a785a5279101ce0b9817880df110449140518be6259200dc5d30baa334a004c009059a016c030801b00a2218c0e983cb049e065421d405180a20024166805b00c20ea4127801b017e011c00988dd038619dc30789211246468c03780b708b215748e0849880df469c46e8013015201bc0398613164a02b42d840bf80a220a205ac17309b60c32056cc190eca3092054cc7322ce2e22039cba102062eb2037c4cb16fe30dc8b3888680c3006c0ea805180120b34334805a808f1ff41e98e8b0176018c254802280232e9c2bf8b9e8013006c0048011015a01842f68013008e1a041ca82ad0f71011e2d6943304d5004600888210022002400d80610bda011c028806f11ba004c05481cd070a086405a830d00e502a60088009003601842f6804700a20b3402d83c506b6104c7958073057e3aa4490820d05bd01ce2f6860906c22f42028c5ed059a016c1e28c5500a2112a023cba1175a0d845ca4009815217cc0398009008e1a0400d8409029e02fc166805b055a0adc0658adc808f01cc00480a900220b3402d815d008e0b3402d80a90012006c03980ad0812053c05f80c90197018c01140c98ba617cc0e79427086a151c56e40ad97c60ab461b404389a63182004c01100e602a402180ad0856073405f801b01920b3402d83c506b60eac0ca82bf1f920a040208255001103262e985f3016a073ca13830d17a102d62f98173255218f45e840ad88560734166805b078a17cc02889210c0e4f742bf89f9188d01461ad91a3164a309415f88211d523202021c073039a02a400888211f3201442e985f3039e509c3078be51246469c0f3804280a331ac64085cf00a102a600d83d880e7006c0e9806f80360044410865d07b201bc5f286bd17b101be00d83d900de32040fa8c6280df1974166805b078a1af403785ad03ce25ac8d380d31ec2306a037c65d00a31af463040498b2a4992021cbdb17b2173c35e40218d7a30b2008c01b0022004c46e80610bda014c49191a70086008434082ad17c6040c5eb40218022237400d806100a6248c8d38921234601ac592806f057e0b3402d83cb0bda0d3475480490042136c62b40498022237400d806100a6248c8d38921234601ac592806f069a010c1d58195057e004c166805b253a082412a81ed00a20c7499940438036074c00888dd003601840298923008617b48d3806b124225e443d804908f649fc010858104ea468c592806f057e1b7c00982cd00b60e8c1a68209019601442f285df102e05943478125206208a4891406f98322f449948c2480d70bdc5d0406180262e9c6278bdd06c631ca029c5ed0b2101360268bb105662f4a026c2ad05522ee2023c3b507723052015c013189e1acc5c44011805601342478e4900360b3402d81d3008e004441183e704120afc1e283a300c6) (q (ReplayFast.packedGroup 6 0x178c09f808902c601fc392813b0f81082e0f981c5039219740e082050416317c9c98be08417471439d89751cee23cc8cc8bd8840b2f8c9c98c6083e720840f9820195ba081457a41c5904208040cf85ed04160714108839b09d61312108c075011e309410482b51791082e0e883a7059a01d41e487fd0402003c0cf87270186093c055819923da09dc0e7815f0d7e1854410820b00fe0164285808e84032084100821109ca02142f983d8810b174ca13860f010a2f82108cadd040b07d4575420189862f8a0c5c20118a901fe12783a523da0dd43ba407580fe072c03a800f00fe0814410803b0546062a102c07f007601d441081f3801e07141f6407f80ea01fc0e6800f03e603dc410818a83e701d403f81cd001e0fb42f6805b03e6174c10282f309ca2e641198821175508160e6866f15b107ce03a807f039a003c1f68bad15ea39ec27291a3124246444108c7c80ff197403f81f3104203dc5fc936312ea191c5f841f39e8601fc02d8075104219740f9819f040a2e6430c8c06840b08145d5861918bd08169b1873b12ea23cc8cc8ba32332014c2f9860f0c1a131c2bb84810dba2e120fbc7a3171107ce0f98b7b1732272c27a8c0e83e719740f9407f8cba2fec5d6843f18c101d603f81c900fe07dc03a8b79179a25a40e58ade80eb01fc0e5807505462b7203ac1f703ea01d44b48aea83ef01fc5f182af03962bd203fc82107b207f41de807f0ba608140fb8075039a073c0408434840b002410941f787b207f403f82110ba617cc0fb92df0026081440a8c58842710fc60342118c322f62102c4890a0907f61128bfa83f72e3c63e810318d507de0c5827f03e705c421f8bab09d62eb20e2caf509d62bca0e0c65d15ae2e3c5c6857b170906f65c784eb171906ce0308ae083434e0c9008d9a82e721ec435416fa67e4e042cc941680070464001414385b22d8203ac7c316f100be0e38075001205bc03a8009180e01d401d800916f6304428e87f50baa06444e580ef0bda014c26981f52332189425d8bcf1242248c60986bf0d821b24482887b234e05d411d8f591dbe05a4017872f02e630240a185ab083e1cd4239840e82e721ec7ac813f017641da0b7c1cb180101d60e38173021205bc2e985ed00ea03bc0ba812f09d603d40d08c5903ea46645ed80df0762307418f82b3068d06862f6816f021201d409784eb01ea03bc0ba82cd0a72068462f81170366182c60d8d35076230f406f8512836708241598bbe834305bc1cd85d30bda014c26991990976248c35f887b234e08ec7ac8edf0112068207ac0ef02ea014c03183d50736174c5c28b87171a134c0fa9199022e12ec5bb892d0d7e02ec90788cd02ce087c5be878d05a215440fd826280eb05bc2f680f500ea15e44548b8481eb05bc0d280f503470a845f940f58736174c2f6805301ea134c15081f5233212ec5e689230d7e02ec43d91a71eb23b7c0d0c13f0a2104260e3810902e705cc0e5816f025e0e6c2e98053185a30bc8cc85e3124621ec8d38f59100e04fc39787b50a6905ce0e58b7e821305bc2e985ed02e604240d18c6303421c340ae41a38ba618948cc80df076214ec61341098ba605cc1eb81090c1e0f6c1db85db25ba0fd41cb4173972218945c240a38a72028a0b7c1c70cba31848cc892d119a02d4099c21f02530a8429b8c24816b072c61b40ad9792082461240a98c4a3182047cbad015231f2046c1910fea092a02ccc2309d63092029c01300b217cc05a81c100a60fec0298c5502ca070402c85f3011a2fbc0b7860f284e248ca108bd6811b014c0b2813300b1014e00481c100b217cc0298c112866073428e4053804a070441081c1039a01642f9878918fa02a461284db0b0205940298925108e249c4a5892310f627fc0568b8f10d62d840478c6102520824417808d179102b602c85f3036602b43c48c6082e3317c2758c60804b016401285f3002602d60048173181500960048165038201642f98025078a05c46028c13016a0f041bd864117fe303c4908355249d05c602c85f3038a070401281cd0382016407e817118aa2e0c04c924317ad05c62f981710f122e3c1f88be282e30f142f9824f1d46112a012c00902e23014609802501ed05c602c85f3038a070402c85f3037a05c40e681a282e301640b280fd004a277462a86ef26b60e7c74f897d02e2187c09e41f1990213ac63f41ed983e07a61048bc2838300240e08c2b180201642f981dc8383002402c85f3038207966028253182107060e080590be60e3c0b9807303ca01642f9838f02e601cc0f48789184907a602c85f3071e05940e0820902de183c49688cd27960cfc3c48bc88383070415080f6838301642f981c083cf04e4291419b8d7a301a091cf2b024604b415684a480b3004c004819b039601620e2c1c518ad05ce00981e702e50166004801300b2066e5d08ba7173217b43c48bac80b3071c02c4179985e01de0978c3680b3074c0048013033601646008b7b180a302c1c985ed2866304202cc17900260164213805904d61a1c2f6864107e2248c496887b119a087c5e882b30412177a02cc0ef002601640ba867702d20c5403b81e483cf1e2463941e58a56306203bc7890a3e309202cc0590dca0e3c03b41c58f1232020cdc19b038a05e661581790bda07763c48c36838b004c33b81c08387) (ReplayFast.packedGroup 6 0x469c1a4813d0d921b043878877100e036c23a87370ce2204a021c00f15ed006e5fe800f8012010c0428073009e010c02c83d3001e03bc0ba8c11072a093c0778053005e301c60585ef09a606040c284bb0fde250a007c07304ba03f4021800f0cca01646088b9916f6301c0659198801f010c027800f00a60184042400f8086021402c804f07a6010c00d87fd001e067c12783ad0bda0794393819903aa054c0af407380b2010c15b8ae080c30f4c3fe85e7024202aa02cc01b00863002027c04301ee0a84021801b00b63002021c04f00c201dc05f80730ba60164029802f01de05d402192df0192466449180df10f6469c15983b101ce178c2c781ec81cf31940c28c1c819318140cb87fd18b6316408b8fb10b2a505a021c059017e01cc2e98077009e010c03087ad170a17bc8cc843101e902fe03b804f00c20164029802f00e602fc96f81a30bc6174c1508bf117ea03cc8cc40bf80ee010c0d2407380e601da02cc04300b101de021801b03ae010c00d8b7f009e18140308053005e30c43c5864d186e4b7c61785950b9a13e414b40758ba6014c8cc8c590d0a30f2039c0430cba31847c28132809f013c021c075038e01d4029807700c20b3403980430192039c09081c2808701cc02185d300ea014c2f380b900ee018416687fd017e0f4c03180ab07b2039c2f983b50c021e2c41286ad0dee1fec4b58975234623cc0dc8ca10936183c0b480d10aee131c9c58571024e1594311922c817f174c0d187fb12ea23cc15086b680e7010c03a8053017201dc1c78061059a17b405f8111024206f41ec83b500e60ab42f6807717a22f54104857f17620cfc098412187a6179c05c83ad10b6172422391c702ae497c0b093108223010c05f807702220a840fe411180ee0f7c03a80530bce216c0a885c90bda174c03b845d1942034420a40bf808604bc2f6807500a6179c03b82cd0ffa04441e786ad034602ae1d6817b10b5010e03a805300ee0e3c0308043038e03245d68c73015601cc094404380ea071c03b833b017e01d402980b900ee01841d68bad0086196c63993b3054218043c582b301a22fec9428bc907a6236205fc077017e0cea088c38f174a01cc60e40bf80ea00bc2f68077071e2eb4021865b00e64ecc1508c2501a210f45fd407580ea106c03b407580ee0adc05f8111033e17b4007807500ee1e2457482a102a62b7a088c075033e17b405f812f022201dc16682a103162fca088c789189902fe57a82b700ef01dc0e380be81931e2c30081950ffa13e47d885950ad611dc23c862f024219f41b7848a817f006c05f80c902e102fe00d807700a602e41d6811102e20e6c05f41bd89ce18ca064cc2d03ea2f4a05fcb9d185a186426984bb23a22faa03bc19500c21ff403a860500ee1e2c3268013017e3ec42ca84791e22210445c40bf80ee003c00d80c927c202fc0b887fb12ea2174616416f8c7a2f4a0a9c6050e4e15742e48151044e1c2444b813680ef006c3de85ed00ee1bac06484d502e2509c5e94077803601843de85ed02c601dc061816f09ca05c42e9839b02a6183a0b8c01b186d05be2f68b5516a2174c1cd84d32332054e25d89230d7e469c403872f02dd01de00d87bd00ea006c2f68153059a058c0b8807703170f543fe83ad0e4e05ee127819902bd01de03b80be82e3006c0b8812f054636b20b8c01b054636c20b1c1dd1855054e5aa812f16a5027643d809c8287067c20d405580aa11e4078413b97a64e545bf40f18242412a047c85b02ae10f203ac01b03a9018600d882c80b3006c0eb404f83a6006e03a801b00a6072c0e6804f074a02ec127804704fa1afc41080591732304460385f30a3a0b9a02cc0750036014c02780bb01e20dd41d283c90ffa093c1c582bb04ee077c13e86bf039a197402c8b8d171e2df419c839b0e76202a02cc01b00a6073403a804f039602ec12783a504fa1afc078805906ea0f243fe838b008e058c392813b057609dc0ef839900c218044199285011e050c0b0833682870e6432e8143027e4c940fd87451015023e6128c1b0c962e6a030c0ab18e60b9c62d40598bda01840de80590dc2023a078c3c9015b083c03f404f9042013c042c009179e30440fa8c06809f006c02981cd009e0184073804309c2134c61e8c5f170a17340818c5880c3134c0b8404f8036072c1ec85f3010a006c029807503960f642f981cd0cba183c491887b00c207ec5f189ff18fa31845c78699027e412c623858b0d1a0aa402780ac80c30184073cbdd18e607d462d40618036072c055801b00ea072c0428be3011e016410480e6803701d40a9866900c2072403a801b02a6003c1f685ed01e20e94332860f124630448b38b7a80c3018400d815300ea093c570818b18222e6460380d702f61afc3658c971809062e03a801b02a603c4570800f07da17b4332860f1242248c8d18c11074a459c6438b25194e082415a8c9482a7054c00d8201001230445e7896903922dea0a9c01b001230445e78ae10c862e62087c1531b45006e41081c50392082c0cf85ed038a01d41d281f300363e4410c823f124621ec0c58c7d073650cc8b3810e831713ac0c581bc803717b403a83a50422006c272860f124631f48b38b8c842301d41278ec1032e0e940868605059a0f243fe84eb09ca4644491887b0cba06f40fd8b6110d6)))) (q (q (ReplayFast.packedGroup 6 0x207c00d80590be21834491892d10f62334054839910d62d84900808901b60b8c02f91a913561afc00f8bdb23da0bf2054c02100b202a45c340ab832e0f2c12783a523da0e2c06080af058a008a054c021103e17c4306892310f6118406d405980aa013c02c888312ee003c47e8c80814725e4047c52916f901ce0108ad680d70e3c010801b025a08242ac404f801e013a02ec02103ad01660cf802100e6003c0d08af680ab0084065404f80b231b2015c021033e00aa012c0250043008415b805d00aa013c2f8802109ca01ac2e9863d17a2031c3768bd880d7013c01085f100ba01ac0e4808e80bb01540278009004203f40cf84e500ba30445ff85d307760d9202ec02101fa067c02785f10036003c272805d0186028c2e9839b0976183c35f892123da25e40b540a3804203f40cf800f186e148c163405d8be20594307892112f214a461287891831015602a8021009e17c402e806b03920f648d68bd90c7a3182047c553175901ae0b78c3680bb0174004801b010a01ac60040858796030c056406b80ba1c9c061802101fa067c00d83cb009e17c40648c3703aa17240a8839b09ca089c25d906b0d7e0b44792933e80bb008415b8165009e17c401080fd02ee183c49191a700ba01ac3988c3680d701740b2804f0be2008407e81770c1e248c8d3806b02ca17c407e81770c1e248c8d391ad06a5017601080fd02ee0594027800900360214600838900b9021600d824f02ca013c2f8802101fa05dc30789210796058c75181c9175a1e245d0406b839201aa036c625180d01760e48b98809f003c0278baf0e0a015615b8020809f00842f9800f1902013c31e8be4809f003c0048c1319020e6c02780210036093c64b86bf09ca508a027c5f3001e00244b3402180ba013c01085d3038e2eb2010c05d009e0154010862500d901560e38ba2809f023c0368021076e013c2f8805d0012014c00d80850b4e174c6088c73071e01540668c61099a0ab437680d117c63abc21e88c0810b0084042806c811f01b4010865b010b04e4054402180da01740e68c370ba6071c0108b9c809f01b402e80530bce00240e6801b005e013c5cc8b9d175a03fc05f8b9b055a023c5ca404f80ba01b402985e7001202e4027801b001e028c05581e7011e0e440de80d50afe02142e9833a81ab04e462340ab80ba01b40e68c370ba60082051c05d00da014c2f38009039a006c007865b0192079c1e580ab0722028c35640ab888e00a405540c9801205e460040858036021427640a380360834042c123124101b602e81cd001e30e46408659001e006c0e38baf0be6002460981cd18720e3c029824f192e1afc1ed84ba80bb003c57b805d03922b6457a85d30d7a2baa02ecae50286003c57b8ae5036603fc5718ae50ab6006a027c04f039a20b2027c1b3009e003c0e6882a809f006c027804300ba2bac0368aef0026072456c81cf23424c24068898320d623cc30880f127a901b6579876915d6073c248919080bb2bb457581c90b9e1af456c404f809e067c036404f80860324572403b8e5e14b200dc04f0076006c04281c9001e2ff42f881cb00ba067c06a40858036013c5f58bf1001e2ff431285d516f2071c0db403b81ce037c00d802f0bda013c01d800f0dfa2ff45bc8085072e073c2ea8399018e028c3078be906aa248c5fd887b234e46a44038b6122361cbc09f8d3509e1039e00d81c901bf006c017804f040d03565e6866316f10216027801b00762de402c8bf280bb2b7c027c04f010a035402e8b850baa0fca06ac0d5010a013c00d81cb077e503c38c8aea81b72e3c9008c6a81ab013c06a801b0076013c04282a1077e0b346168ae516fe1bcc28180530baa245494b897d098e15dc43d8b6110d604fc3d082fc810b006c0e4804f010a035602e829f1859021600d81c9003602140e3819f1de1021600d802f010903262388af2810b0a84572405b833e09a2027c00f009e021400787210035013e02d800f003600ec04e804f17224b7c63685e30ba60ecc0c180df18fe032463a806908a2146c30740c9803600ec1cd82cd001e13e40c38595118e22cc48083dc813b003c640408585462bda02dc04f0036009401d4059813a4802012c059001e00940098b9118ae2bdc034811280b3003c2ea85d11981013e00d800f009e0a7c0e38af6809f06740da800f23e1006e00d8b97009e006c02c83bf00b62dcc2ea8ba30de6134c48a405b839a09ba027c0770037013c00d805b0ba6040202dc04f17f5006e00d804f80b2036c06a80c900b6014c0d48c0725be31642f183a10ba611fc00786b112fa0bec02784bd234e131c073858f0109039e0ce805301fa27b42a6857703ed036e00786ce81ab03242ea800f087e318a064c0d50192155a06ac0c90197003c5c840c980b20a840e6800f0821015605c8054817f2e940978b98810b003c62f8c0726c61b3a041c00f1902304c9b18c7e8103003c0f84073801e17542e78ccc80b301cc02c808108ae2e5a040c05900ef003c5d7407395b2016602c8077235a01cc5f84077803601ce02c807308fa22344c1805d001e1ac2039c05908fa222c42480d50be6157c27285a71ef2003c631405995be010c2f983bd11a6260c44680810375013e2e9839b03521fdc1de85f30326234c37782fb010625f44bf89831d3e022c2a185410a7a) (q (ReplayFast.packedGroup 6 0x3e0038013001e17540368c008037009400980210036001c4b48bce804b004400980210036091402e8007033e03240288c048043001c608401b800e06ca009c00700422dea007c00f182500460078c13000f009401892df0baa004c02980070aee00ac2f18685002213e4220892300ea006c2f884e10c1d006e007919918c50046029801b001e01a401a80110afe138413986e102ba2f7435f808101d1004601a80fd00363104017801101aa0264614924317a900d600794068057009401892df002631640078c6d0be21754029801b09a607d431286e117b600ac6174031804a004c2ea800f1902318435e8625016a2eb2015c6bf0101009600380130182003c0108b910be20e6c2e980530aee006c01580251702138413984bb16ee1afc5c280810c4a2dfa012c39b0ba6014c01084e7004a1e02015c5d300422e1c3fd80258d2a25d2009c007002600942f8802b0062175401a8043009e0fb402a85e30b9a061c491863f08da183a02ac04f033e4b7c5ed939318b1013e2f8857700a2015402740518be215dc02880558bc617540ad87a280a314e42ea85f100360adc27283210572183a021c031000e0094015803525be17c42ea857715da1e8c2f1815a806b2bd401a819f040900d657a85d50be2008400d8663056e13945f18c370c1e0e244908bad12f2065c29480bf184900c601285f1018201cc018819f004218f45bb40318736174c2f880210c7a139415b84bb16ee183c5bf89210152028a015c0250056010c380803102ca17c4010801b02ee00d430782b7124650840b14043804a00ac01885f10f122ba2018cc550e022bd2015c5f100422e3c3c48b82804b001c007802500aa0274021805b0baa15dc00785ed0dae1b4c2f184c700de183a009c0070aee01642ea802b0be2004c028805f033e0fb401885e309f2043c2e6844127aa248c307863f09c6378a02fc5d50aee008429c82ed18fa178c0a585a280a301640158013020616042c5819f07da014402f85cd0e764f5473b8bd480bf081457a4051804207ec5768bdb0e8a39da009c01300a20fb2015c059001e192481c802b004a1a6c1f6405980420702028c5250b021c04629404f8af22f6c3318aec8057003c2c08c7e800f006c015804f000e01643fb85f100a206442ea83990c1a248403d806b07760af494b88bd0dca09240d5805e80f717c42ea860d124621ec90091a700a6003c04b808f11f646a4084807b185e30c43358c3480d7072c5cd4051800e00ac028804f00b217c404183bb00422e3c0358b7e810717c40108cb1195e0edc035c4c102610166015804f000e01541cc85d5001e309c5d78c63039617bc61c89010ff1001e027802b00b203f400383c10be6008400d8b7d0cba2e3c3069297277e0e6c49089370dca03441898b7f049243e2003c5f30326006c14185d507320534062860d028e05044908923000e05ca02cc5f30056014c010800f019617540a6860d1246320463691a700b2178c041818718e9013e01580fd00360a0c02785f100d606442ea83990c1a2484491887b10d62d8490081470282001c04981cb00bf014c00d8bad00be1afc04083d88127006c14180fd0be206442ea83991242248c43d886b24022d840a38141000e003c0478109080a30c42868c72811f2e742868bac80ef47245d1400792f2468c3fb83c115f242ec9a985bf03b6001a035c02b00d601dc0284081817647b2028c02100a101de00d806b009e17c401080770126013a03bc35526ce248432e860c80d7013c010865d00d501460e58b72809f00ac02a804f00a6178c2ea801b001e320402c8c750b9a10146318c4900a2133c30680f318fd01662ea801b001e11440178923175e21ec8d3861d10d629244838c3901121afc8f68be4809f0154015801b009e003c6368c75029a10145d7402b80b201dc04085f1011e17543068921124625e443d91a7015602b406488fb015e0fb401585e3030e025457940af801e14a411c939715c502b62f885d50c1a24844bc8af5184a4e54294819f17c502ae2f885d50c1a248c49688cd124225e4010800f015e025c8d4807b027605ac0cf4097986e309419a807a811f02042f880590182174c1cd860d124621ec8d388070e5e023c1f6802b09f2024c2ca8fc0812717c406085d30185023e03b80810182174c2f8860d124225e4010808e81030164007805d00aa175404e8081019202ac1f6801309f216542f18441124623b4306407780b2008402e80c70baa0e6403b85f10c1a248c43d91a710d62d84044813f0126032402f800b012e1afc39780ad272a41dc5eb40ada34e1dda049c5d50be21834491887b10d6022400d83cb15ea1c049ca80ac80ef016402e80c70126175404e80c901560fb400984f90b2a178c4598441256e01da064c01b033e0e943b5845081270e642ea801b012602042f8805f0c1a1afc491887b234e21ac47d808915e647b404ad39517c10206040819f001e2bdc63f91d317c9024e2ea801b079602742f8860d124621ec4358af50112024c04a80ad97c602b462a40c780ba03041cd805500be02a403980210f5102a635f8021003602a43658b828187183449191a711f600845c640c180422e3a05fc24f074a1194107892b0153128c05440af95ca087c571406b80d62dfa055c00f0bda2bdc9ca8be4815302ac0e840598042) (ReplayFast.packedGroup 6 0x74a024c59500ae0122002c821002a002405c85e702aa053c18e8479093e0474072800480af13e403e4055849e0e941e2838a80a7221465a404d9052026c013804c80a300040e9404f881601ba025c1cd0061011e15782b500b101160548043811e0cd40514013855a231446391a30bfa0ed40098ca0808301ec0518149018500fe01f80cd01aa03f40cb80c9017e005201fc0fd07dd00de07a80d8805f0e7c0164027808e0052010c1ad013a0e4c02840198d521ff40cb83e5052636a41448326800707340018083004225f40e580190ec616fc03b4021804e0e9412783c507f2171c03a80190042469c017805107364b9402980810d7e24ac40287910e76013a017c3a522ce01d2013c1cb0032000c03a876300820352001c0191032205c3cf878d0ffa082401f8021078a0f9401b8003049e4c44048832680070f9c02d800321964d040ff802701ba4d843b084e7005d000e02d83e7043a0494001810b00ba1a3c3869124806f3cdc32a9255006d010603d80cd01060994483403f8042082401f80a300b60d0c039403f8042072c06a807500321d8c3c680a3039a01ec04191a9253d00661f38018805317fc98440198032082401b820f07964bb408a807f002900661f28018804f448c110822d219e00fc8024019804e0064014803d841200de02d803385520332017c0e90b4205b4052918680530f2c12783f90236171c22d4027804e0b1401180630029009e02581cb0dca0f2c0e6802106620824149828b02d21d6c1c585c70ffa00a42da802f03b2078c0138871043a016a017c0ab1d3e025a013c14504ce0332010c3cb10c60e8c15f834d039a00cc09f802100ae0824017828b00821cbc8529083006e087408f803d004e033c7e485c70eaa027a017c021039600cc3bc8057069a0afc1d183cb0bee0fdc49d8823220601140138120804300cc09f81cb039a0d3415f83a310c60f2c19780430bee00bc0368b7700d63a1c258872f0042436c41080230222491c02f404380660d341d18863102e0a2c02087cb1045010610482bf060229a4020403380861a0c1d182bf00861f5c1a6803280870e8c1a682bf06064c6408981cb10c60f2c02b82091fa608bc0c48fc903620a0414583f7104500de02a8e87008500ce15f83cb02264c641818f9d266608bc3a68214805f0824154805a800300040e5801c80031d7c0778001006600bc07180cc805f0004047802f014603bc0ba8169062900ce156802e800300bc08181cb01de05d40bf811b105a0004019812700ce03da019c4e7002900be0e580a8805b1bbc9ad8e9f1fb218844be402b81c247a431a401d81520a840644001804a00043af87eb07aa18142fc878d034e108c00e80ef041205d4353817f009a046c147401d8c3600140f7816706e2029c059817c800b00ac03482a1019500063af800106ae026c077831f02e90006000875f0f1a1fc40d387fd00de065c00280ef038e0a2c038817506560ebc1a382b3015100163c681a711720f5404d80bd00ca007401780050d7600b2017c259005b19fc37d401d85a24b14011400581d60072000c06f09a21d7c0d388b90fd200041e6811d023210e2000c75f0fda1fa43ef806f09a21e340d387ad0b36000420580ad05420acc0f4802e8003141c3af88b9061620340378001000a13a4092847f006600dc8b29015225e1c6c327802d107e1d1a01bc6890d1600dc80d8445226d00de38d8128800b45648a891570e361a243458128800315440e388b906160004886915122ae1c44169915304b60012000c2cd00ea1d7c30287fd101a01bc0cb84e9024a120c01982d505a6000485690df008a1d6c30b40018e861a243888000806744d48b184452031000639b80330142045c24988d1260a0002019c03311a206bc3bd911305aa42ba019c5e308fe141c29a84fd067a04ac2038037006640fa095d0a905aa441208bc47f0a0e028424984952262045c82e41298f5e1dea071c17507aa1ff40cb824f236a250c8e080e3026d048e376802480570a6c156802a818f478406340f981f2241a04cc96900f5017602e81e1013104861e283a3057e09041804009801200c208bc033080d044e1c1802905fd0446036873900b9043e15780cc8213032407080d482070ab4066410181760c8a07fc009014503de20a801481eb17842d940f381e6028a030c04700c103ce19a833f011e03c6104805a800f001c31d40e9800e1ad2052c0070149039e0038dca81bf001c64540dd800e363206dc00719f103560038ba8819b001c5ef40cb800e35e2064c00717ed031e0038dce818b001c6fa40c3800e319a060c0071b6d02d60038e0c815f001c70740ad800e376a055c00719dd02a60038c328147001c606409d800e36fa04cc0071b91025e0038dcc812b001c4f94093800e31ba047c0071841020e0038c7a80f7001c5c54075800e31e2039c00718ed01be0038c4280db001c6cf406b800e337a034c0071b09017e0038d9680bb001c6ce405b800e2f1202cc0071a4901560038d7080a7001c65d4051800e32aa027c00719a1010e0038c9a806b001c6fd4031800e2bc2017c0071b7500ae0038dae804b001c62e4021800e368200dc41d229d00560038014802718ac0dc40118c020372007c0d70255002626f80078012006c00381cb001d001e00880071732001c00985d50335))) (q (ReplayFast.packedGroup 6 0x6e40dd82490aee05a4068801121f100360028823059a01ec004807507420014039801500020354018800d06b2040406689070d9a25ac4b88e9d2346211c044829b0192000c0478025077217f40dc81bb0042034428387390bba05b40158310801b016c00680090062009c019400d80b60a740644005800a01ec0008009006201d404a80d5002617840058003005e0322002c0050026001c406800c800b01ec009808f002e0014066401780ea03e4012400580ea17841d080130002035400286bf0246022a002c015001200c4002800d04ba01d404080010012025406a8013005a0322007c009009500360548075072a0094004803105660a84156808300b603242fd80170dda25f44c288cd019a093c006828503d60114757400d80f6459c00f83a90089002e0e9800180120004018400980ea009400480d5001646b4041400b821e018c4108073004a002406a85fd01fe0974005808f001a01ec01f91c5110a3a3a006c00d00c5002e004801501fe1cec1cd80d5004a3ee40ac8887027e469c39391c500f500260078063000e072407f82cd0012023c012808323c225f48d3801909f200542f1807b00ea208c005859500750076414882d101a004a00bd0f7018d003600380591046392400b8209020e011a004c00f104600243bf80071051002600788290392000403d819700462084004800d00e900260048041006202d48f789691eb2031402f8879017e25e400e40238392000403d8009008201d40748e86803b00d4057401b8e76108200cc07b0186028c96f8074801f01d44068013002a01cc000882d000e072403d800f0072023c02884f90bc6178439d91c5067245fc4b8813f108e412c297802b0c71003e03a880d0026000441681c900f6030c006c00925be028a003c00d011e01d400380cd01261b3400780d5021e00c40e6807b0b6e2922007c6cd0392000403d87d90061003603a8025001a0e8c1a682bf0012073400181cb00f6032406a857d0e910036012800700ea024c051800d002601cc39d800f019200740e681cb00f60354084800b077a014a007c007007900360518007019a01d4006800f0192000c02b400f877e0a6401881cd011a01ea006c007019a009428180c9000600c400682a700b50036012850304120322003c075074a009404980150fea001c041800d039a02ec03d81910742003c04780030192140c1df897d12f2469c52486bf04fa09241b68079059e028a007c015039a01ec041852912fa469c52486bf010203240fc81cb01a90036018800d00b2082415a805a801b00c40038083004a00340e4807b011e47844be942100b1003601891ad01a9001e12e8093004a17d400a8007003600c4004800f00320354006807b010a016200cc3c903921814043801900b9003e406801300e6023c3b88031074a0054051873b057a0ce400780d5032e072403d80ed0f8a222402e80c30aee04fc93a810c803720340098073074a009404981cd000201ec06a801b011e039c01180a3238a22d425a4023800203541dc80150176009c06481090de218d4443888b234e228452486bf04fa0924143401b800203540e6807b0006032400d80a3069a04143a4401b8006032400080d5039a20dc03d400d833a028c03a800d007d001e0498007004900367838e8f0026221c8e58072800f001c0068031021e001c00680230052006c1e38197074a06fc19292ed1d3243aa00dc1970ffa006c03a81c9006202640664029800e003402e40238062135c0b480d501ae00a4009807300ea010c06486350de2008c44385a7234e23ec028404382d2035401880d70052020c0c68283064a007412e855d007d00760878030801b05a400a8001039a139c0c680d500f601d400180fb019218d414d8887019a469c05d8a49024e1afc1014007809e001c0218169001a063406a8073002600a408480d7000600c2006c001032e003420e804909e201cc018801310421bb48aa86fd055e033400dc32500a9001e027841d00920074000801b09e2167c00987d50fd22084376915922a24554003804d01e21bf200dc001009213c400d401d809e10740b4818d00c2000c07d81092122012400e8109211d0186027841d009249b406a84f10ca200c200ec59f01aa13c40098003021200a2009c0830026208408180a88027020c032867b003a005403a80d5012a03f40308027104201ec0548025002603cc4b1406581060004018882100c70adc054405d8062016615180c880af0abc01840518012028a01ac0c10a0600d2026c69100dd0126268806e8087160c037402b8d1a01ba011c5fd005500862f080d2800b008c00282b70061001641080a9003a00141048048800b2084002804d004201d400080fd0152010c06f87f501b60f7446281db01aa0094009807a809b007441286f5104202a4081806108b10126159805a800b00240028351004601247cc800101b601d41ca833307ba231c8d3804d26aa0ab435f80cd1b160052026c5d90185012641080510011008e41080a8800b0024002801d90420072002c0051e32208441282631d8e0132002c005104202dc00e4005800a00040044005801200144128f1904c6208402b8005104a0a4c410922b0c021e2c024802304120132011c04d031e48542ba85c10a0204d401180b10ccd015e34e804c800b20840048001000a) (q (ReplayFast.packedGroup 1 0x28c8e2896b2346001c2f083a10fea005400080d5012a037c01892df006e030c04185cd09f200ac01285fd0a0a0324001808f057a0ce41dc88bd0036) (ReplayFast.packedGroup 0 0x3a003c004807500f60014039800b001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42613 : (runProg 6 (evenMask 217) (s42613,get4 s42613 0) p42613).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2504 := (m.upC 48 0 [32, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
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
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3942 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4089 := (m.poolC true [11, 38] [16] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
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
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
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
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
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
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [12] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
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
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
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
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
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
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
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
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h24 h56 h64 h67 h76 h80 h83 h88 h98 h103 h112 h120 h126 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u19 := (R u83 Z936 83)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u81 := (R u113 (R u83 (R u65 Z872 65) 83) 113)
  have good : Claims4 f s42613 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u109 (R u93 Z3151 93) 109),Z6832,(R u1 Z3 1)⟩,⟨(R Z931 u81 81),(R (R (R Z4115 u12 12) u76 76) u126 126),(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1734,(R (R Z4980 u12 12) u76 76),Z1734,Z1734⟩,⟨(R u109 Z2420 109),(R (R Z5823 u103 103) u112 112),(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨(R u65 Z227 65),Z3456,Z7092,(R u65 Z227 65)⟩,⟨(R Z1147 u88 88),Z4532,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1930,(R (R (R Z5056 u12 12) u76 76) u126 126),Z1930,Z1930⟩,⟨(R u113 Z2615 113),Z6080,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u24 Z356 24),Z3710,Z7559,(R u24 Z356 24)⟩,⟨Z1355,(R Z4760 u103 103),Z1355,Z1355⟩,⟨(R u109 Z2122 109),Z5279,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2839 u103 103),(R Z6362 u98 98),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z551,Z3884,Z7815,Z551⟩,⟨(R u93 Z1494 93),(R (R Z4911 u12 12) u76 76),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2248,(R Z5456 u103 103),Z2248,Z2248⟩,⟨Z3024,Z6590,Z3024,Z3024⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u128 Z3297 128),Z6858,(R u65 Z32 65)⟩,⟨(R u24 Z1002 24),Z4196,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R Z1815 u67 67),(R (R (R Z4997 u12 12) u76 76) u112 112),(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨(R u49 Z2500 49),Z5954,(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨Z269,Z3540,Z7206,Z269⟩,⟨(R u56 (R u24 Z1210 24) 56),Z4620,(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,⟨(R Z1973 u98 98),Z5089,(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨Z2674,(R Z6132 u98 98),Z2674,Z2674⟩⟩,⟨⟨Z392,Z3758,Z7712,Z392⟩,⟨(R u83 Z1395 83),Z4792,(R u83 Z1395 83),(R u83 Z1395 83)⟩,⟨Z2166,(R Z5319 u103 103),Z2166,Z2166⟩,⟨(R u113 Z2921 113),Z6386,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z694 u16 16),Z4012,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1510 29),(R (R Z4928 u12 12) u76 76),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R (R Z2294 u76 76) u112 112),(R Z5502 u112 112),(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,⟨Z3046,Z6630,Z3046,Z3046⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3327,Z6909,(R u65 Z66 65)⟩,⟨Z1030,Z4292,Z1030,Z1030⟩,⟨Z1832,(R (R Z5015 u12 12) u76 76),Z1832,Z1832⟩,⟨(R u49 Z2523 49),Z6001,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z292,Z3595,(R Z7354 u98 98),Z292⟩,⟨(R u93 Z1286 93),Z4672,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1999,Z5164,Z1999,Z1999⟩,⟨(R u56 Z2736 56),(R Z6194 u98 98),(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨Z465,Z3799,(R Z7745 u98 98),Z465⟩,⟨Z1426,(R Z4830 u103 103),Z1426,Z1426⟩,⟨Z2198,Z5376,Z2198,Z2198⟩,⟨Z2963,Z6516,Z2963,Z2963⟩⟩,⟨⟨(R u80 Z757 80),(R (R Z4060 u12 12) u76 76),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u29 Z1569 29),(R (R Z4945 u12 12) u76 76),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2322 109),Z5608,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3072,Z6666,Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3375,Z7011,(R Z166 u12 12)⟩,⟨(R u24 Z1107 24),(R Z4415 u126 126),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1864,(R (R (R (R Z5034 u12 12) u76 76) u103 103) u126 126),Z1864,Z1864⟩,⟨(R Z2574 u98 98),Z6034,(R Z2574 u98 98),(R Z2574 u98 98)⟩⟩,⟨⟨Z320,Z3645,Z7534,Z320⟩,⟨Z1335,(R (R Z4738 u12 12) u76 76),Z1335,Z1335⟩,⟨(R u56 Z2047 56),Z5219,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R Z2785 u126 126),Z6228,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R Z508 u76 76),Z3857,Z7780,(R Z508 u76 76)⟩,⟨(R Z1463 u76 76),(R Z4868 u103 103),(R Z1463 u76 76),(R Z1463 u76 76)⟩,⟨Z2225,(R Z5396 u103 103),Z2225,Z2225⟩,⟨(R Z2998 u126 126),(R Z6554 u98 98),(R Z2998 u126 126),(R Z2998 u126 126)⟩⟩,⟨⟨Z894,(R (R Z4088 u12 12) u76 76),Z894,Z894⟩,⟨(R u80 Z1644 80),(R (R Z4963 u12 12) u76 76),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u45 Z2339 45),(R Z5762 u103 103),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u128 Z3091 128),Z6713,(R u128 Z3091 128),(R u128 Z3091 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R Z3182 u64 64),(R Z6840 u98 98),(R u1 Z8 1)⟩,⟨(R u83 Z967 83),(R (R Z4120 u12 12) u76 76),(R u83 Z967 83),(R u83 Z967 83)⟩,⟨Z1765,(R (R Z4984 u12 12) u76 76),Z1765,Z1765⟩,⟨(R Z2456 u64 64),Z5840,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z247,Z3463,(R Z7130 u98 98),Z247⟩,⟨(R u83 Z1186 83),Z4556,(R u83 Z1186 83),(R u83 Z1186 83)⟩,⟨Z1940,(R Z5065 u103 103),Z1940,Z1940⟩,⟨(R u56 Z2634 56),Z6088,(R u56 Z2634 56),(R u56 Z2634 56)⟩⟩,⟨⟨(R u24 Z365 24),Z3725,(R Z7690 u98 98),(R u24 Z365 24)⟩,⟨Z1359,Z4770,Z1359,Z1359⟩,⟨Z2138,(R Z5289 u103 103),Z2138,Z2138⟩,⟨(R u56 Z2846 56),Z6367,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R (R Z560 u67 67) u76 76),Z3946,Z7823,(R (R Z560 u67 67) u76 76)⟩,⟨(R u93 Z1498 93),(R (R Z4915 u12 12) u76 76),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2256,(R Z5465 u103 103),Z2256,Z2256⟩,⟨Z3030,Z6602,Z3030,Z3030⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u128 (R (R (R Z3314 u112 112) u120 120) u126 126) 128),Z6864,(R u1 Z37 1)⟩,⟨(R u24 Z1006 24),Z4228,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1820,(R (R Z5002 u12 12) u76 76),Z1820,Z1820⟩,⟨(R u113 Z2506 113),Z5964,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z277,Z3550,(R Z7248 u98 98),Z277⟩,⟨(R u56 (R u24 Z1214 24) 56),(R Z4628 u103 103),(R u56 (R u24 Z1214 24) 56),(R u56 (R u24 Z1214 24) 56)⟩,⟨Z1981,Z5117,Z1981,Z1981⟩,⟨Z2678,Z6142,Z2678,Z2678⟩⟩,⟨⟨Z406,Z3762,Z7725,Z406⟩,⟨Z1402,Z4802,Z1402,Z1402⟩,⟨Z2178,Z5326,Z2178,Z2178⟩,⟨(R u113 Z2934 113),Z6394,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u80 Z710 80),Z4024,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u93 Z1531 93),(R (R (R Z4932 u12 12) u76 76) u112 112),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2302 45),Z5514,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3050,Z6638,Z3050,Z3050⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3335,(R Z6949 u98 98),(R u1 Z89 1)⟩,⟨Z1042,Z4316,Z1042,Z1042⟩,⟨Z1836,(R (R Z5020 u12 12) u76 76),Z1836,Z1836⟩,⟨(R u49 Z2527 49),Z6006,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z296,Z3616,Z7390,Z296⟩,⟨(R u93 Z1299 93),Z4692,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2032,(R Z5173 u112 112),Z2032,Z2032⟩,⟨(R u56 Z2745 56),Z6204,(R u56 Z2745 56),(R u56 Z2745 56)⟩⟩,⟨⟨Z478,Z3827,(R Z7751 u98 98),Z478⟩,⟨(R Z1438 u12 12),(R Z4841 u103 103),(R Z1438 u12 12),(R Z1438 u12 12)⟩,⟨Z2205,Z5381,Z2205,Z2205⟩,⟨Z2975,Z6526,Z2975,Z2975⟩⟩,⟨⟨(R u80 Z806 80),(R (R Z4068 u12 12) u76 76),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u93 Z1583 93),(R (R (R Z4950 u12 12) u76 76) u126 126),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 Z2326 109),(R Z5644 u112 112),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3078 u64 64),Z6678,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩,⟨⟨⟨Z183,Z3395,Z7019,Z183⟩,⟨Z1114,Z4432,Z1114,Z1114⟩,⟨(R Z1868 u98 98),(R (R Z5039 u12 12) u76 76),(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨(R u49 Z2578 49),Z6048,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z325,Z3665,Z7539,Z325⟩,⟨Z1342,(R (R Z4742 u12 12) u76 76),Z1342,Z1342⟩,⟨(R (R (R Z2077 u103 103) u112 112) u120 120),(R Z5233 u126 126),(R (R (R Z2077 u103 103) u112 112) u120 120),(R (R (R Z2077 u103 103) u112 112) u120 120)⟩,⟨(R u56 Z2790 56),(R Z6256 u98 98),(R u56 Z2790 56),(R u56 Z2790 56)⟩⟩,⟨⟨Z512,Z3868,Z7797,Z512⟩,⟨(R u29 Z1471 29),(R (R Z4878 u103 103) u112 112),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2235,(R Z5403 u112 112),Z2235,Z2235⟩,⟨Z3005,(R Z6562 u98 98),Z3005,Z3005⟩⟩,⟨⟨Z907,(R (R Z4095 u12 12) u76 76),Z907,Z907⟩,⟨Z1659,(R (R Z4967 u12 12) u76 76),Z1659,Z1659⟩,⟨(R (R Z2381 u112 112) u126 126),(R Z5777 u126 126),(R (R Z2381 u112 112) u126 126),(R (R Z2381 u112 112) u126 126)⟩,⟨(R u128 Z3095 128),Z6740,(R u128 Z3095 128),(R u128 Z3095 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z3234 u64 64),Z6848,(R u1 Z14 1)⟩,⟨(R u83 (R (R Z983 u67 67) u81 81) 83),Z4140,(R u83 (R (R Z983 u67 67) u81 81) 83),(R u83 (R (R Z983 u67 67) u81 81) 83)⟩,⟨Z1783,(R (R (R Z4989 u12 12) u76 76) u126 126),Z1783,Z1783⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z5852 u126 126),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z257,Z3488,Z7138,Z257⟩,⟨(R u83 Z1192 83),Z4588,(R u83 Z1192 83),(R u83 Z1192 83)⟩,⟨Z1948,Z5072,Z1948,Z1948⟩,⟨(R u56 Z2647 56),Z6102,(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨(R Z375 u16 16),Z3732,Z7699,(R Z375 u16 16)⟩,⟨Z1370,Z4777,Z1370,Z1370⟩,⟨Z2150,Z5300,Z2150,Z2150⟩,⟨(R u56 (R u24 Z2853 24) 56),Z6371,(R u56 (R u24 Z2853 24) 56),(R u56 (R u24 Z2853 24) 56)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z3975 u12 12) u76 76),Z7846,(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1502 29),(R (R Z4920 u12 12) u76 76),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R Z2268 u12 12),(R Z5479 u126 126),(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z3034,Z6610,Z3034,Z3034⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3318,Z6869,(R u1 Z41 1)⟩,⟨(R Z1013 u19 19),Z4261,(R Z1013 u19 19),(R Z1013 u19 19)⟩,⟨Z1824,(R (R Z5006 u12 12) u76 76),Z1824,Z1824⟩,⟨(R u113 Z2511 113),Z5986,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z284,Z3570,Z7266,Z284⟩,⟨(R u24 Z1218 24),(R (R Z4644 u103 103) u126 126),(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨Z1987,(R Z5136 u126 126),Z1987,Z1987⟩,⟨(R u49 Z2682 49),Z6152,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3767,(R Z7736 u98 98),(R u65 Z434 65)⟩,⟨Z1409,(R Z4811 u126 126),Z1409,Z1409⟩,⟨Z2185,Z5345,Z2185,Z2185⟩,⟨Z2947,Z6500,Z2947,Z2947⟩⟩,⟨⟨Z715,(R Z4044 u126 126),Z715,Z715⟩,⟨(R u29 Z1554 29),(R (R Z4937 u12 12) u76 76),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2314 109),(R Z5540 u126 126),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3055,Z6646,Z3055,Z3055⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3351,Z6953,(R u1 Z101 1)⟩,⟨(R u93 Z1076 93),Z4344,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1850,(R (R (R Z5024 u12 12) u76 76) u112 112),Z1850,Z1850⟩,⟨(R u49 Z2531 49),Z6014,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z300,Z3632,(R Z7522 u98 98),Z300⟩,⟨Z1321,(R Z4724 u126 126),Z1321,Z1321⟩,⟨(R u56 Z2036 56),(R Z5184 u112 112),(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨Z2751,Z6212,Z2751,Z2751⟩⟩,⟨⟨Z492,Z3845,Z7770,Z492⟩,⟨Z1443,(R Z4851 u103 103),Z1443,Z1443⟩,⟨Z2212,(R Z5385 u112 112),Z2212,Z2212⟩,⟨Z2987,(R Z6538 u98 98),Z2987,Z2987⟩⟩,⟨⟨(R (R u80 (R Z825 u76 76) 80) u112 112),(R (R Z4073 u12 12) u76 76),(R (R u80 (R Z825 u76 76) 80) u112 112),(R (R u80 (R Z825 u76 76) 80) u112 112)⟩,⟨(R u93 Z1593 93),(R (R Z4954 u12 12) u76 76),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u45 Z2331 45),(R Z5691 u126 126),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3082,Z6683,Z3082,Z3082⟩⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u76 76),Z3422,Z7054,(R (R Z191 u67 67) u76 76)⟩,⟨Z1139,Z4448,Z1139,Z1139⟩,⟨(R u45 Z1880 45),(R (R Z5044 u12 12) u76 76),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R Z2600 u19 19),(R Z6064 u98 98),(R Z2600 u19 19),(R Z2600 u19 19)⟩⟩,⟨⟨Z340,Z3675,Z7543,Z340⟩,⟨Z1347,(R (R (R Z4746 u12 12) u76 76) u112 112),Z1347,Z1347⟩,⟨(R (R (R Z2081 u103 103) u112 112) u120 120),Z5244,(R (R (R Z2081 u103 103) u112 112) u120 120),(R (R (R Z2081 u103 103) u112 112) u120 120)⟩,⟨(R u56 Z2797 56),Z6266,(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨Z530,Z3876,Z7801,Z530⟩,⟨(R u93 Z1485 93),(R Z4901 u126 126),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2239,(R (R Z5410 u112 112) u126 126),Z2239,Z2239⟩,⟨Z3009,Z6574,Z3009,Z3009⟩⟩,⟨⟨Z923,(R (R Z4100 u12 12) u76 76),Z923,Z923⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z4971 u12 12) u76 76) u103 103),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u45 Z2385 45),(R (R Z5791 u103 103) u112 112),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3102,Z6772,Z3102,Z3102⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u128 Z3243 128),Z6853,(R u65 Z21 65)⟩,⟨(R u83 (R (R Z988 u67 67) u81 81) 83),(R Z4160 u103 103),(R u83 (R (R Z988 u67 67) u81 81) 83),(R u83 (R (R Z988 u67 67) u81 81) 83)⟩,⟨Z1789,(R (R Z4993 u12 12) u76 76),Z1789,Z1789⟩,⟨(R u49 Z2493 49),Z5935,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z264,Z3495,Z7148,Z264⟩,⟨(R u24 Z1204 24),(R Z4604 u112 112),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z1966,(R Z5080 u103 103),Z1966,Z1966⟩,⟨Z2664,Z6114,Z2664,Z2664⟩⟩,⟨⟨(R u80 Z384 80),Z3738,Z7707,(R u80 Z384 80)⟩,⟨(R Z1386 u19 19),Z4784,(R Z1386 u19 19),(R Z1386 u19 19)⟩,⟨Z2156,Z5314,Z2156,Z2156⟩,⟨Z2893,Z6378,Z2893,Z2893⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z3988,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1506 29),(R (R Z4924 u12 12) u76 76),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2282,(R Z5492 u126 126),Z2282,Z2282⟩,⟨Z3041,Z6618,Z3041,Z3041⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3323,Z6894,(R u1 Z45 1)⟩,⟨(R u83 Z1023 83),Z4277,(R u83 Z1023 83),(R u83 Z1023 83)⟩,⟨Z1828,(R (R Z5011 u12 12) u76 76),Z1828,Z1828⟩,⟨(R u113 Z2516 113),Z5994,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z288,Z3585,Z7311,Z288⟩,⟨(R u24 Z1222 24),Z4664,(R u24 Z1222 24),(R u24 Z1222 24)⟩,⟨Z1994,(R Z5155 u126 126),Z1994,Z1994⟩,⟨(R u113 Z2714 113),Z6172,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3787,(R Z7741 u98 98),(R u65 Z447 65)⟩,⟨Z1417,(R Z4818 u103 103),Z1417,Z1417⟩,⟨Z2189,(R Z5361 u126 126),Z2189,Z2189⟩,⟨Z2958,Z6508,Z2958,Z2958⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4055 u12 12) u76 76),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1565 29),(R (R Z4941 u12 12) u76 76),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2318 109),(R Z5570 u126 126),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3062,Z6658,Z3062,Z3062⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3357,(R Z6993 u98 98),(R Z162 u12 12)⟩,⟨(R u93 Z1088 93),(R Z4364 u126 126),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1854,(R (R (R Z5029 u12 12) u76 76) u103 103),Z1854,Z1854⟩,⟨(R u113 Z2552 113),Z6022,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z310,Z3639,(R Z7529 u98 98),Z310⟩,⟨Z1328,(R (R Z4734 u12 12) u76 76),Z1328,Z1328⟩,⟨Z2041,(R Z5206 u126 126),Z2041,Z2041⟩,⟨(R (R Z2781 u120 120) u126 126),Z6220,(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨Z504,Z3852,Z7774,Z504⟩,⟨Z1450,(R Z4860 u103 103),Z1450,Z1450⟩,⟨Z2220,(R Z5391 u103 103),Z2220,Z2220⟩,⟨(R Z2994 u126 126),(R Z6546 u98 98),(R Z2994 u126 126),(R Z2994 u126 126)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4080 u12 12) u76 76),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u24 Z1611 24),(R (R (R Z4958 u12 12) u76 76) u103 103),(R u24 Z1611 24),(R u24 Z1611 24)⟩,⟨(R u45 Z2335 45),(R Z5736 u126 126),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3086,Z6694,Z3086,Z3086⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3451,Z7087,(R u1 Z200 1)⟩,⟨(R Z1143 u88 88),(R Z4508 u126 126),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u109 Z1906 109),(R (R (R (R Z5049 u12 12) u76 76) u112 112) u126 126),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 (R u83 Z2605 83) 113),Z6072,(R u113 (R u83 Z2605 83) 113),(R u113 (R u83 Z2605 83) 113)⟩⟩,⟨⟨(R (R Z351 u67 67) u103 103),Z3704,Z7552,(R (R Z351 u67 67) u103 103)⟩,⟨Z1351,Z4752,Z1351,Z1351⟩,⟨(R u109 Z2110 109),(R Z5253 u112 112),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R (R Z2834 u103 103) u120 120),Z6274,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨(R Z535 u12 12),Z3880,Z7806,(R Z535 u12 12)⟩,⟨(R u93 Z1490 93),(R (R Z4907 u12 12) u76 76),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2243,(R Z5426 u112 112),Z2243,Z2243⟩,⟨Z3020,Z6582,Z3020,Z3020⟩⟩,⟨⟨Z927,(R (R Z4109 u12 12) u76 76),Z927,Z927⟩,⟨Z1723,(R (R Z4976 u12 12) u76 76),Z1723,Z1723⟩,⟨(R u45 Z2395 45),(R (R Z5809 u112 112) u126 126),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z6800,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3179 u64 64),Z6833,(R u1 Z4 1)⟩,⟨(R Z932 u81 81),(R (R (R Z4116 u12 12) u76 76) u126 126),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1735,(R (R Z4981 u12 12) u76 76),Z1735,Z1735⟩,⟨(R u109 Z2421 109),(R (R Z5826 u103 103) u126 126),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3458,Z7093,(R u65 Z232 65)⟩,⟨Z1148,(R Z4548 u126 126),Z1148,Z1148⟩,⟨Z1934,Z5058,Z1934,Z1934⟩,⟨(R u113 (R u83 Z2616 83) 113),Z6082,(R u113 (R u83 Z2616 83) 113),(R u113 (R u83 Z2616 83) 113)⟩⟩,⟨⟨(R u24 Z359 24),Z3715,Z7564,(R u24 Z359 24)⟩,⟨Z1356,Z4761,Z1356,Z1356⟩,⟨(R u109 Z2128 109),(R Z5283 u126 126),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u56 Z2841 56),(R Z6364 u98 98),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z554,Z3885,Z7818,Z554⟩,⟨(R u93 Z1495 93),(R (R Z4912 u12 12) u76 76),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2250,Z5457,Z2250,Z2250⟩,⟨Z3026,Z6592,Z3026,Z3026⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u81 81),(R u128 (R (R (R Z3311 u112 112) u120 120) u126 126) 128),Z6860,(R (R (R u65 Z34 65) u67 67) u81 81)⟩,⟨Z1003,Z4200,Z1003,Z1003⟩,⟨(R (R Z1817 u67 67) u103 103),(R (R Z4999 u12 12) u76 76),(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨(R u49 Z2502 49),Z5956,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z270,Z3545,Z7207,Z270⟩,⟨(R u56 (R u24 Z1211 24) 56),(R Z4624 u103 103),(R u56 (R u24 Z1211 24) 56),(R u56 (R u24 Z1211 24) 56)⟩,⟨Z1974,Z5096,Z1974,Z1974⟩,⟨(R Z2675 u120 120),Z6134,(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨(R u80 Z394 80),Z3759,Z7718,(R u80 Z394 80)⟩,⟨Z1396,Z4799,Z1396,Z1396⟩,⟨Z2172,Z5320,Z2172,Z2172⟩,⟨(R u113 Z2927 113),Z6388,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z695 u16 16),Z4015,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1527 93),(R (R (R Z4929 u12 12) u76 76) u103 103),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2297 45),(R Z5506 u126 126),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3047,Z6632,Z3047,Z3047⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3328,Z6918,(R u65 Z67 65)⟩,⟨Z1031,(R Z4296 u112 112),Z1031,Z1031⟩,⟨Z1833,(R (R (R Z5016 u12 12) u76 76) u112 112),Z1833,Z1833⟩,⟨(R u49 Z2524 49),Z6002,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z293,Z3613,(R Z7355 u98 98),Z293⟩,⟨(R u93 Z1287 93),(R Z4676 u112 112),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2001,(R Z5165 u103 103),Z2001,Z2001⟩,⟨(R u56 Z2737 56),(R Z6196 u98 98),(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩,⟨⟨Z466,Z3800,(R Z7746 u98 98),Z466⟩,⟨Z1428,Z4831,Z1428,Z1428⟩,⟨Z2199,(R Z5377 u112 112),Z2199,Z2199⟩,⟨Z2964,Z6518,Z2964,Z2964⟩⟩,⟨⟨(R u80 Z759 80),(R (R Z4064 u12 12) u76 76),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u93 Z1580 93),(R (R Z4946 u12 12) u76 76),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2323 109),(R Z5615 u126 126),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3073 u64 64),Z6668,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨(R Z167 u12 12),Z3382,Z7012,(R Z167 u12 12)⟩,⟨(R u24 Z1108 24),(R Z4416 u126 126),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R Z1865 u98 98),(R (R (R Z5035 u12 12) u76 76) u103 103),(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨Z2575,Z6036,Z2575,Z2575⟩⟩,⟨⟨Z321,Z3647,Z7535,Z321⟩,⟨Z1336,(R (R Z4739 u12 12) u76 76),Z1336,Z1336⟩,⟨Z2048,(R Z5220 u126 126),Z2048,Z2048⟩,⟨(R (R Z2786 u120 120) u126 126),Z6238,(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨(R Z509 u76 76),Z3860,Z7784,(R Z509 u76 76)⟩,⟨(R Z1464 u76 76),Z4870,(R Z1464 u76 76),(R Z1464 u76 76)⟩,⟨Z2229,Z5400,Z2229,Z2229⟩,⟨Z2999,(R Z6556 u98 98),Z2999,Z2999⟩⟩,⟨⟨Z904,(R (R (R Z4089 u12 12) u76 76) u103 103),Z904,Z904⟩,⟨(R u128 Z1645 128),(R (R (R Z4964 u12 12) u76 76) u126 126),(R u128 Z1645 128),(R u128 Z1645 128)⟩,⟨(R u109 Z2360 109),(R Z5765 u103 103),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3092,(R Z6721 u98 98),Z3092,Z3092⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3183,(R Z6841 u98 98),(R u1 Z9 1)⟩,⟨(R u83 Z969 83),Z4124,(R u83 Z969 83),(R u83 Z969 83)⟩,⟨Z1770,(R (R Z4985 u12 12) u76 76),Z1770,Z1770⟩,⟨(R Z2457 u16 16),(R Z5844 u112 112),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z249,Z3464,(R Z7131 u98 98),Z249⟩,⟨(R u83 Z1187 83),(R Z4560 u103 103),(R u83 Z1187 83),(R u83 Z1187 83)⟩,⟨Z1943,(R Z5068 u112 112),Z1943,Z1943⟩,⟨(R u56 Z2640 56),Z6090,(R u56 Z2640 56),(R u56 Z2640 56)⟩⟩,⟨⟨Z366,Z3726,(R Z7691 u98 98),Z366⟩,⟨Z1360,Z4771,Z1360,Z1360⟩,⟨Z2144,(R (R Z5290 u103 103) u126 126),Z2144,Z2144⟩,⟨(R u56 (R u24 Z2847 24) 56),Z6368,(R u56 (R u24 Z2847 24) 56),(R u56 (R u24 Z2847 24) 56)⟩⟩,⟨⟨(R (R Z562 u67 67) u76 76),Z3950,Z7825,(R (R Z562 u67 67) u76 76)⟩,⟨(R u93 Z1499 93),(R (R (R Z4916 u12 12) u76 76) u112 112),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2259,(R Z5473 u103 103),Z2259,Z2259⟩,⟨Z3031,Z6604,Z3031,Z3031⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u128 (R (R Z3315 u112 112) u120 120) 128),Z6865,(R u1 Z38 1)⟩,⟨(R u24 Z1007 24),(R Z4248 u126 126),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1821,(R (R Z5003 u12 12) u76 76),Z1821,Z1821⟩,⟨(R u113 Z2507 113),Z5966,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z281,Z3564,(R Z7249 u98 98),Z281⟩,⟨(R u24 Z1215 24),(R (R Z4632 u103 103) u112 112),(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨Z1983,(R Z5122 u112 112),Z1983,Z1983⟩,⟨(R Z2679 u120 120),Z6146,(R Z2679 u120 120),(R Z2679 u120 120)⟩⟩,⟨⟨(R u1 Z408 1),Z3763,(R Z7733 u98 98),(R u1 Z408 1)⟩,⟨(R u83 Z1403 83),Z4803,(R u83 Z1403 83),(R u83 Z1403 83)⟩,⟨Z2181,Z5330,Z2181,Z2181⟩,⟨(R u113 Z2939 113),(R Z6494 u98 98),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u80 Z711 80),Z4028,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u93 Z1532 93),(R (R Z4934 u12 12) u76 76),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2303 45),Z5518,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3051,Z6640,Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3337,Z6950,(R u1 Z90 1)⟩,⟨(R u29 Z1044 29),Z4332,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1837,(R (R (R Z5021 u12 12) u76 76) u103 103),Z1837,Z1837⟩,⟨(R u49 Z2528 49),Z6008,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z297,Z3618,Z7514,Z297⟩,⟨(R Z1304 u81 81),(R (R Z4704 u112 112) u126 126),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R u56 Z2033 56),(R Z5176 u126 126),(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨(R u56 Z2748 56),Z6206,(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨(R Z483 u12 12),Z3829,(R Z7752 u98 98),(R Z483 u12 12)⟩,⟨(R Z1439 u12 12),Z4842,(R Z1439 u12 12),(R Z1439 u12 12)⟩,⟨Z2209,(R Z5382 u103 103),Z2209,Z2209⟩,⟨Z2976,Z6528,Z2976,Z2976⟩⟩,⟨⟨(R u80 Z811 80),(R (R Z4069 u12 12) u76 76),(R u80 Z811 80),(R u80 Z811 80)⟩,⟨(R u93 Z1590 93),(R (R Z4951 u12 12) u76 76),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2328 109),(R (R Z5645 u112 112) u126 126),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u128 Z3079 128),Z6680,(R u128 Z3079 128),(R u128 Z3079 128)⟩⟩⟩,⟨⟨⟨Z186,Z3413,Z7029,Z186⟩,⟨Z1127,Z4436,Z1127,Z1127⟩,⟨(R Z1870 u98 98),(R (R (R Z5040 u12 12) u76 76) u126 126),(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨(R u49 Z2586 49),Z6058,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z328,Z3668,Z7540,Z328⟩,⟨Z1343,(R (R (R Z4743 u12 12) u76 76) u103 103),Z1343,Z1343⟩,⟨(R (R Z2078 u103 103) u112 112),Z5238,(R (R Z2078 u103 103) u112 112),(R (R Z2078 u103 103) u112 112)⟩,⟨(R u56 Z2793 56),Z6258,(R u56 Z2793 56),(R u56 Z2793 56)⟩⟩,⟨⟨Z524,Z3873,Z7798,Z524⟩,⟨(R u29 Z1475 29),(R (R Z4881 u103 103) u126 126),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2236,Z5405,Z2236,Z2236⟩,⟨Z3006,(R Z6564 u98 98),Z3006,Z3006⟩⟩,⟨⟨Z920,(R (R Z4096 u12 12) u76 76),Z920,Z920⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z4968 u12 12) u76 76),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2382,(R Z5780 u112 112),Z2382,Z2382⟩,⟨(R u128 Z3096 128),Z6741,(R u128 Z3096 128),(R u128 Z3096 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z3235 u64 64),Z6849,(R u1 Z15 1)⟩,⟨(R u83 (R Z984 u81 81) 83),Z4148,(R u83 (R Z984 u81 81) 83),(R u83 (R Z984 u81 81) 83)⟩,⟨Z1784,(R (R Z4990 u12 12) u76 76),Z1784,Z1784⟩,⟨(R (R Z2461 u16 16) u64 64),(R (R Z5866 u112 112) u126 126),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩⟩,⟨⟨Z261,Z3489,Z7139,Z261⟩,⟨(R u83 Z1193 83),(R Z4592 u103 103),(R u83 Z1193 83),(R u83 Z1193 83)⟩,⟨Z1953,Z5073,Z1953,Z1953⟩,⟨Z2652,Z6104,Z2652,Z2652⟩⟩,⟨⟨Z380,Z3733,Z7703,Z380⟩,⟨Z1376,Z4781,Z1376,Z1376⟩,⟨Z2151,(R Z5301 u126 126),Z2151,Z2151⟩,⟨(R u56 (R u24 Z2856 24) 56),Z6372,(R u56 (R u24 Z2856 24) 56),(R u56 (R u24 Z2856 24) 56)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z3976 u12 12) u76 76),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1503 29),(R (R Z4921 u12 12) u76 76),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2270,(R Z5482 u103 103),Z2270,Z2270⟩,⟨Z3035,Z6612,Z3035,Z3035⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3319,Z6876,(R u1 Z42 1)⟩,⟨(R u83 Z1017 83),Z4263,(R u83 Z1017 83),(R u83 Z1017 83)⟩,⟨Z1825,(R (R (R Z5007 u12 12) u76 76) u112 112),Z1825,Z1825⟩,⟨(R u113 Z2512 113),Z5988,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z285,Z3575,Z7268,Z285⟩,⟨(R u56 (R u24 Z1219 24) 56),(R Z4648 u103 103),(R u56 (R u24 Z1219 24) 56),(R u56 (R u24 Z1219 24) 56)⟩,⟨Z1989,(R Z5146 u126 126),Z1989,Z1989⟩,⟨(R u49 Z2687 49),Z6154,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3769,(R Z7737 u98 98),(R u65 Z440 65)⟩,⟨Z1413,Z4812,Z1413,Z1413⟩,⟨(R Z2186 u98 98),(R Z5347 u112 112),(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨Z2950,Z6502,Z2950,Z2950⟩⟩,⟨⟨Z722,Z4048,Z722,Z722⟩,⟨(R u29 Z1555 29),(R (R Z4938 u12 12) u76 76),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2315 109),(R Z5557 u126 126),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3056,Z6648,Z3056,Z3056⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3352,Z6957,(R u1 Z103 1)⟩,⟨(R u93 Z1077 93),Z4348,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1851,(R (R Z5026 u12 12) u76 76),Z1851,Z1851⟩,⟨(R u49 Z2532 49),Z6016,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z307,Z3633,(R Z7523 u98 98),Z307⟩,⟨Z1322,(R Z4731 u126 126),Z1322,Z1322⟩,⟨(R u56 Z2038 56),(R Z5190 u126 126),(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨Z2754,Z6214,Z2754,Z2754⟩⟩,⟨⟨Z495,Z3847,Z7771,Z495⟩,⟨Z1444,Z4852,Z1444,Z1444⟩,⟨Z2217,Z5387,Z2217,Z2217⟩,⟨Z2988,(R Z6540 u98 98),Z2988,Z2988⟩⟩,⟨⟨(R (R u80 (R Z826 u76 76) 80) u112 112),(R (R Z4075 u12 12) u76 76),(R (R u80 (R Z826 u76 76) 80) u112 112),(R (R u80 (R Z826 u76 76) 80) u112 112)⟩,⟨(R u93 Z1594 93),(R (R Z4955 u12 12) u76 76),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u45 Z2332 45),(R Z5725 u103 103),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u128 Z3083 128),Z6684,(R u128 Z3083 128),(R u128 Z3083 128)⟩⟩⟩,⟨⟨⟨(R (R Z192 u67 67) u76 76),Z3424,Z7084,(R (R Z192 u67 67) u76 76)⟩,⟨Z1140,(R Z4452 u112 112),Z1140,Z1140⟩,⟨(R u45 Z1886 45),(R (R (R Z5045 u12 12) u76 76) u126 126),(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u113 Z2602 113),Z6066,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z347 u67 67),Z3677,Z7544,(R Z347 u67 67)⟩,⟨Z1348,(R (R Z4748 u12 12) u76 76),Z1348,Z1348⟩,⟨(R (R Z2082 u112 112) u120 120),Z5246,(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,⟨Z2807,Z6268,Z2807,Z2807⟩⟩,⟨⟨Z531,Z3877,Z7803,Z531⟩,⟨(R u93 Z1486 93),(R (R Z4904 u12 12) u76 76),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2240,(R Z5411 u112 112),Z2240,Z2240⟩,⟨Z3012,Z6576,Z3012,Z3012⟩⟩,⟨⟨Z924,(R (R (R Z4101 u12 12) u76 76) u112 112),Z924,Z924⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z4972 u12 12) u76 76),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u45 Z2386 45),(R Z5793 u103 103),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3105,Z6795,Z3105,Z3105⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u128 Z3244 128),Z6854,(R u65 Z23 65)⟩,⟨Z989,Z4164,Z989,Z989⟩,⟨Z1799,(R (R (R Z4994 u12 12) u76 76) u103 103),Z1799,Z1799⟩,⟨(R u49 Z2494 49),Z5939,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z265,Z3496,Z7149,Z265⟩,⟨(R u56 (R u24 Z1205 24) 56),Z4612,(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,⟨Z1970,(R Z5083 u112 112),Z1970,Z1970⟩,⟨Z2668,Z6116,Z2668,Z2668⟩⟩,⟨⟨Z386,Z3739,Z7708,Z386⟩,⟨(R u83 Z1388 83),Z4789,(R u83 Z1388 83),(R u83 Z1388 83)⟩,⟨Z2157,Z5315,Z2157,Z2157⟩,⟨(R u49 Z2895 49),Z6380,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z3992,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1507 29),(R (R Z4925 u12 12) u76 76),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R (R Z2290 u76 76) u112 112),Z5493,(R (R Z2290 u76 76) u112 112),(R (R Z2290 u76 76) u112 112)⟩,⟨Z3042,Z6620,Z3042,Z3042⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3324,Z6903,(R u65 Z62 65)⟩,⟨(R u83 Z1024 83),Z4280,(R u83 Z1024 83),(R u83 Z1024 83)⟩,⟨Z1829,(R (R Z5012 u12 12) u76 76),Z1829,Z1829⟩,⟨(R u113 Z2518 113),Z5996,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z289,Z3586,Z7312,Z289⟩,⟨Z1254,(R Z4667 u126 126),Z1254,Z1254⟩,⟨Z1995,(R Z5160 u112 112),Z1995,Z1995⟩,⟨(R u113 Z2719 113),Z6178,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z452 65),Z3793,(R Z7742 u98 98),(R u65 Z452 65)⟩,⟨Z1418,(R Z4824 u126 126),Z1418,Z1418⟩,⟨Z2191,Z5373,Z2191,Z2191⟩,⟨Z2959,Z6510,Z2959,Z2959⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4056 u12 12) u76 76),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1566 29),(R (R Z4942 u12 12) u76 76),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2319 109),(R Z5572 u112 112),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3066,Z6660,Z3066,Z3066⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3359,Z7003,(R Z163 u12 12)⟩,⟨(R Z1091 u81 81),(R Z4392 u103 103),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1861,(R (R (R Z5030 u12 12) u76 76) u103 103),Z1861,Z1861⟩,⟨(R u113 Z2553 113),Z6024,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z314,Z3641,Z7531,Z314⟩,⟨Z1329,(R (R Z4735 u12 12) u76 76),Z1329,Z1329⟩,⟨(R u56 Z2044 56),(R Z5214 u103 103),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R (R Z2782 u120 120) u126 126),Z6222,(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨Z505,Z3854,Z7776,Z505⟩,⟨Z1452,Z4865,Z1452,Z1452⟩,⟨Z2222,(R (R Z5392 u103 103) u112 112),Z2222,Z2222⟩,⟨(R Z2995 u126 126),(R Z6548 u98 98),(R Z2995 u126 126),(R Z2995 u126 126)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4084 u12 12) u76 76),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u24 Z1617 24),(R (R Z4959 u12 12) u76 76),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u45 Z2336 45),(R Z5738 u112 112),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3087,Z6696,Z3087,Z3087⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3452,Z7088,(R u1 Z207 1)⟩,⟨(R Z1144 u88 88),(R Z4524 u103 103),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u109 Z1917 109),(R (R (R Z5050 u12 12) u76 76) u112 112),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2612 113),Z6074,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R (R Z352 u67 67) u103 103),Z3706,Z7553,(R (R Z352 u67 67) u103 103)⟩,⟨Z1352,Z4753,Z1352,Z1352⟩,⟨(R u109 Z2115 109),(R Z5256 u126 126),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R (R Z2836 u103 103) u120 120),Z6278,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R Z536 u12 12),Z3881,Z7808,(R Z536 u12 12)⟩,⟨(R u93 Z1491 93),(R (R Z4908 u12 12) u76 76),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2244,Z5436,Z2244,Z2244⟩,⟨Z3021,Z6584,Z3021,Z3021⟩⟩,⟨⟨Z928,(R (R Z4111 u12 12) u76 76),Z928,Z928⟩,⟨Z1729,(R (R (R Z4977 u12 12) u76 76) u126 126),Z1729,Z1729⟩,⟨(R u45 Z2396 45),(R (R Z5818 u103 103) u112 112),(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z6829 u98 98),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3180 u64 64),Z6834,(R u1 Z5 1)⟩,⟨(R Z933 u81 81),(R (R Z4117 u12 12) u76 76),(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1736,(R (R Z4982 u12 12) u76 76),Z1736,Z1736⟩,⟨(R u109 Z2424 109),(R Z5827 u103 103),(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3460,Z7120,(R u65 Z233 65)⟩,⟨(R u24 Z1158 24),Z4552,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1936,Z5059,Z1936,Z1936⟩,⟨(R u113 (R u83 Z2617 83) 113),Z6084,(R u113 (R u83 Z2617 83) 113),(R u113 (R u83 Z2617 83) 113)⟩⟩,⟨⟨Z360,Z3716,(R Z7688 u98 98),Z360⟩,⟨Z1357,(R Z4766 u126 126),Z1357,Z1357⟩,⟨Z2133,Z5284,Z2133,Z2133⟩,⟨(R u56 Z2843 56),Z6365,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z557,Z3886,Z7819,Z557⟩,⟨(R u93 Z1496 93),(R (R (R Z4913 u12 12) u76 76) u103 103),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2253,(R Z5459 u112 112),Z2253,Z2253⟩,⟨Z3028,Z6594,Z3028,Z3028⟩⟩⟩,⟨⟨⟨Z35,(R u128 (R (R Z3312 u120 120) u126 126) 128),Z6861,Z35⟩,⟨Z1004,Z4212,Z1004,Z1004⟩,⟨Z1818,(R (R (R Z5000 u12 12) u76 76) u126 126),Z1818,Z1818⟩,⟨(R u49 Z2504 49),Z5958,(R u49 Z2504 49),(R u49 Z2504 49)⟩⟩,⟨⟨Z275,Z3546,Z7213,Z275⟩,⟨(R u24 Z1212 24),(R Z4625 u103 103),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R Z1975 u98 98),(R Z5100 u126 126),(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨(R Z2676 u120 120),Z6138,(R Z2676 u120 120),(R Z2676 u120 120)⟩⟩,⟨⟨(R u80 Z397 80),Z3760,Z7719,(R u80 Z397 80)⟩,⟨(R u83 Z1400 83),Z4800,(R u83 Z1400 83),(R u83 Z1400 83)⟩,⟨Z2174,(R Z5322 u112 112),Z2174,Z2174⟩,⟨(R u113 Z2928 113),Z6390,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u80 Z708 80),Z4016,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1528 93),(R (R Z4930 u12 12) u76 76),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2298 45),(R Z5508 u126 126),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3048,Z6634,Z3048,Z3048⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3331,Z6925,(R u65 Z69 65)⟩,⟨Z1035,Z4304,Z1035,Z1035⟩,⟨Z1834,(R (R Z5018 u12 12) u76 76),Z1834,Z1834⟩,⟨(R u49 Z2525 49),Z6003,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z294,Z3614,Z7363,Z294⟩,⟨(R u93 Z1292 93),(R Z4687 u126 126),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2002,(R Z5166 u103 103),Z2002,Z2002⟩,⟨(R u56 Z2738 56),Z6198,(R u56 Z2738 56),(R u56 Z2738 56)⟩⟩,⟨⟨Z469,Z3823,(R Z7748 u98 98),Z469⟩,⟨(R Z1434 u12 12),(R Z4836 u126 126),(R Z1434 u12 12),(R Z1434 u12 12)⟩,⟨Z2203,Z5379,Z2203,Z2203⟩,⟨Z2965,Z6520,Z2965,Z2965⟩⟩,⟨⟨Z776,(R (R Z4065 u12 12) u76 76),Z776,Z776⟩,⟨(R u93 Z1581 93),(R (R (R Z4947 u12 12) u76 76) u112 112),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2324 109),(R Z5623 u126 126),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3075 u64 64),Z6674,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨Z179,Z3384,Z7013,Z179⟩,⟨(R u24 Z1109 24),Z4420,(R u24 Z1109 24),(R u24 Z1109 24)⟩,⟨(R Z1866 u98 98),(R (R Z5036 u12 12) u76 76),(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R u49 Z2576 49),Z6040,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z323,Z3649,Z7536,Z323⟩,⟨Z1337,(R (R Z4740 u12 12) u76 76),Z1337,Z1337⟩,⟨(R u56 Z2050 56),(R Z5227 u103 103),(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨Z2787,Z6252,Z2787,Z2787⟩⟩,⟨⟨Z510,Z3861,Z7785,Z510⟩,⟨(R Z1465 u76 76),Z4873,(R Z1465 u76 76),(R Z1465 u76 76)⟩,⟨Z2230,(R Z5401 u126 126),Z2230,Z2230⟩,⟨Z3000,(R Z6558 u98 98),Z3000,Z3000⟩⟩,⟨⟨Z905,(R (R (R Z4091 u12 12) u76 76) u103 103),Z905,Z905⟩,⟨(R u128 (R u80 Z1648 80) 128),(R (R Z4965 u12 12) u76 76),(R u128 (R u80 Z1648 80) 128),(R u128 (R u80 Z1648 80) 128)⟩,⟨(R u109 Z2362 109),(R (R Z5766 u103 103) u126 126),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3093,Z6723,Z3093,Z3093⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3211,(R Z6842 u98 98),(R u1 Z11 1)⟩,⟨(R u83 Z971 83),Z4128,(R u83 Z971 83),(R u83 Z971 83)⟩,⟨Z1771,(R (R (R Z4986 u12 12) u76 76) u112 112),Z1771,Z1771⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z5845 u112 112) u126 126),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z255,Z3465,(R Z7133 u98 98),Z255⟩,⟨Z1190,Z4564,Z1190,Z1190⟩,⟨Z1945,Z5070,Z1945,Z1945⟩,⟨(R u56 Z2645 56),Z6092,(R u56 Z2645 56),(R u56 Z2645 56)⟩⟩,⟨⟨(R u24 Z369 24),Z3729,Z7697,(R u24 Z369 24)⟩,⟨Z1364,Z4774,Z1364,Z1364⟩,⟨Z2146,(R Z5291 u103 103),Z2146,Z2146⟩,⟨(R u56 (R u24 Z2850 24) 56),Z6369,(R u56 (R u24 Z2850 24) 56),(R u56 (R u24 Z2850 24) 56)⟩⟩,⟨⟨(R (R Z563 u67 67) u76 76),Z3970,Z7835,(R (R Z563 u67 67) u76 76)⟩,⟨Z1500,(R (R Z4918 u12 12) u76 76),Z1500,Z1500⟩,⟨(R Z2266 u12 12),(R Z5476 u112 112),(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3032,Z6606,Z3032,Z3032⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u128 (R (R (R Z3316 u112 112) u120 120) u126 126) 128),Z6866,(R u1 Z39 1)⟩,⟨(R u24 Z1008 24),Z4252,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1822,(R (R (R Z5004 u12 12) u76 76) u103 103),Z1822,Z1822⟩,⟨(R u113 Z2508 113),Z5974,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z282,Z3566,Z7259,Z282⟩,⟨(R u56 (R u24 Z1216 24) 56),(R Z4640 u103 103),(R u56 (R u24 Z1216 24) 56),(R u56 (R u24 Z1216 24) 56)⟩,⟨Z1984,(R Z5125 u126 126),Z1984,Z1984⟩,⟨(R Z2680 u120 120),Z6148,(R Z2680 u120 120),(R Z2680 u120 120)⟩⟩,⟨⟨(R u1 Z415 1),Z3764,(R Z7734 u98 98),(R u1 Z415 1)⟩,⟨(R u83 Z1404 83),Z4804,(R u83 Z1404 83),(R u83 Z1404 83)⟩,⟨(R Z2183 u98 98),Z5342,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨Z2942,(R Z6496 u98 98),Z2942,Z2942⟩⟩,⟨⟨(R u80 Z712 80),(R Z4032 u112 112),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u93 Z1534 93),(R (R (R Z4935 u12 12) u76 76) u126 126),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2312 45),Z5535,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3052,Z6642,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3339,Z6951,(R u1 Z92 1)⟩,⟨Z1065,Z4336,Z1065,Z1065⟩,⟨Z1838,(R (R Z5022 u12 12) u76 76),Z1838,Z1838⟩,⟨(R u49 Z2529 49),Z6010,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z298,Z3619,Z7516,Z298⟩,⟨Z1307,(R Z4708 u112 112),Z1307,Z1307⟩,⟨Z2034,Z5177,Z2034,Z2034⟩,⟨(R u56 Z2749 56),Z6208,(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨(R Z485 u12 12),Z3830,(R Z7761 u98 98),(R Z485 u12 12)⟩,⟨Z1440,(R Z4847 u126 126),Z1440,Z1440⟩,⟨Z2210,Z5383,Z2210,Z2210⟩,⟨Z2982,(R Z6534 u98 98),Z2982,Z2982⟩⟩,⟨⟨(R u80 Z817 80),(R (R Z4071 u12 12) u76 76),(R u80 Z817 80),(R u80 Z817 80)⟩,⟨(R u93 Z1591 93),(R (R Z4952 u12 12) u76 76),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2329,(R Z5646 u112 112),Z2329,Z2329⟩,⟨Z3080,Z6681,Z3080,Z3080⟩⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u76 76),Z3417,Z7039,(R (R Z188 u67 67) u76 76)⟩,⟨Z1128,(R Z4440 u103 103),Z1128,Z1128⟩,⟨Z1871,(R (R Z5041 u12 12) u76 76),Z1871,Z1871⟩,⟨(R u49 Z2587 49),Z6060,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z329,Z3671,Z7541,Z329⟩,⟨Z1344,(R (R Z4744 u12 12) u76 76),Z1344,Z1344⟩,⟨(R (R Z2079 u103 103) u120 120),Z5241,(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨(R u56 Z2795 56),Z6262,(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨Z525,Z3874,Z7799,Z525⟩,⟨(R u29 Z1483 29),(R Z4882 u103 103),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2237,(R Z5406 u126 126),Z2237,Z2237⟩,⟨Z3007,Z6570,Z3007,Z3007⟩⟩,⟨⟨Z921,(R (R Z4097 u12 12) u76 76),Z921,Z921⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z4969 u12 12) u76 76),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u45 Z2383 45),(R Z5786 u126 126),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u128 Z3097 128),Z6756,(R u128 Z3097 128),(R u128 Z3097 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3237,Z6850,(R u1 Z18 1)⟩,⟨(R u83 (R (R Z985 u67 67) u81 81) 83),Z4152,(R u83 (R (R Z985 u67 67) u81 81) 83),(R u83 (R (R Z985 u67 67) u81 81) 83)⟩,⟨Z1787,(R (R Z4991 u12 12) u76 76),Z1787,Z1787⟩,⟨(R u49 Z2490 49),Z5879,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z262,Z3491,Z7145,Z262⟩,⟨(R Z1198 u88 88),Z4596,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1954,Z5075,Z1954,Z1954⟩,⟨Z2662,Z6106,Z2662,Z2662⟩⟩,⟨⟨(R u80 Z381 80),Z3735,Z7705,(R u80 Z381 80)⟩,⟨(R Z1381 u19 19),(R Z4782 u126 126),(R Z1381 u19 19),(R Z1381 u19 19)⟩,⟨Z2152,(R Z5310 u126 126),Z2152,Z2152⟩,⟨(R u56 (R u24 Z2859 24) 56),Z6374,(R u56 (R u24 Z2859 24) 56),(R u56 (R u24 Z2859 24) 56)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z3980,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1504 29),(R (R Z4922 u12 12) u76 76),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2271,(R (R Z5486 u103 103) u126 126),Z2271,Z2271⟩,⟨Z3037,Z6614,Z3037,Z3037⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3320,Z6887,(R u1 Z43 1)⟩,⟨(R u83 Z1018 83),Z4272,(R u83 Z1018 83),(R u83 Z1018 83)⟩,⟨Z1826,(R (R Z5009 u12 12) u76 76),Z1826,Z1826⟩,⟨(R u113 Z2513 113),(R Z5990 u98 98),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z286,Z3579,Z7285,Z286⟩,⟨(R u56 (R u24 Z1220 24) 56),Z4652,(R u56 (R u24 Z1220 24) 56),(R u56 (R u24 Z1220 24) 56)⟩,⟨Z1990,Z5148,Z1990,Z1990⟩,⟨(R u113 Z2708 113),Z6156,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3773,(R Z7738 u98 98),(R u65 Z441 65)⟩,⟨Z1414,Z4815,Z1414,Z1414⟩,⟨(R Z2187 u98 98),Z5349,(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨Z2952,Z6504,Z2952,Z2952⟩⟩,⟨⟨Z724,(R (R Z4051 u12 12) u76 76),Z724,Z724⟩,⟨(R u29 Z1556 29),(R (R Z4939 u12 12) u76 76),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2316 109),(R Z5560 u103 103),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3060,Z6654,Z3060,Z3060⟩⟩⟩,⟨⟨⟨Z141,Z3353,Z6984,Z141⟩,⟨(R u93 Z1082 93),(R Z4352 u112 112),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1852,(R (R (R Z5027 u12 12) u76 76) u126 126),Z1852,Z1852⟩,⟨(R u113 Z2549 113),Z6018,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z308,Z3635,(R Z7524 u98 98),Z308⟩,⟨Z1323,(R Z4732 u126 126),Z1323,Z1323⟩,⟨Z2039,Z5193,Z2039,Z2039⟩,⟨Z2770,Z6216,Z2770,Z2770⟩⟩,⟨⟨Z502,Z3848,Z7772,Z502⟩,⟨Z1446,(R Z4857 u126 126),Z1446,Z1446⟩,⟨Z2218,(R Z5388 u126 126),Z2218,Z2218⟩,⟨Z2992,(R Z6542 u98 98),Z2992,Z2992⟩⟩,⟨⟨(R (R u80 (R Z828 u76 76) 80) u112 112),(R (R Z4076 u12 12) u76 76),(R (R u80 (R Z828 u76 76) 80) u112 112),(R (R u80 (R Z828 u76 76) 80) u112 112)⟩,⟨(R u93 Z1595 93),(R (R Z4956 u12 12) u76 76),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u45 Z2333 45),(R (R Z5730 u103 103) u126 126),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u128 Z3084 128),Z6690,(R u128 Z3084 128),(R u128 Z3084 128)⟩⟩⟩,⟨⟨⟨Z194,Z3427,(R Z7085 u98 98),Z194⟩,⟨Z1141,Z4460,Z1141,Z1141⟩,⟨Z1894,(R (R Z5046 u12 12) u76 76),Z1894,Z1894⟩,⟨(R u113 Z2603 113),Z6068,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R (R Z348 u67 67) u103 103),Z3680,Z7546,(R (R Z348 u67 67) u103 103)⟩,⟨Z1349,(R (R (R Z4749 u12 12) u76 76) u126 126),Z1349,Z1349⟩,⟨(R u45 Z2084 45),Z5249,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2828,Z6270,Z2828,Z2828⟩⟩,⟨⟨(R Z533 u12 12),Z3878,Z7804,(R Z533 u12 12)⟩,⟨(R u93 Z1487 93),(R (R Z4905 u12 12) u76 76),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2241,(R Z5415 u126 126),Z2241,Z2241⟩,⟨Z3015,Z6578,Z3015,Z3015⟩⟩,⟨⟨Z925,(R (R (R Z4103 u12 12) u76 76) u112 112),Z925,Z925⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z4973 u12 12) u76 76),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u45 Z2393 45),(R Z5797 u112 112),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6798,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u128 Z3245 128),Z6856,(R u65 Z28 65)⟩,⟨(R u24 Z1000 24),Z4180,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R (R Z1813 u67 67) u103 103),(R (R Z4995 u12 12) u76 76),(R (R Z1813 u67 67) u103 103),(R (R Z1813 u67 67) u103 103)⟩,⟨(R u49 Z2496 49),Z5942,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z267,Z3512,Z7165,Z267⟩,⟨(R u56 (R u24 Z1208 24) 56),(R Z4616 u126 126),(R u56 (R u24 Z1208 24) 56),(R u56 (R u24 Z1208 24) 56)⟩,⟨(R Z1971 u98 98),Z5085,(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨Z2669,Z6126,Z2669,Z2669⟩⟩,⟨⟨(R u80 Z388 80),Z3741,Z7709,(R u80 Z388 80)⟩,⟨(R u83 Z1391 83),Z4790,(R u83 Z1391 83),(R u83 Z1391 83)⟩,⟨Z2159,Z5317,Z2159,Z2159⟩,⟨(R u49 Z2901 49),Z6382,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z671,Z3996,Z671,Z671⟩,⟨(R u29 Z1508 29),(R (R Z4926 u12 12) u76 76),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R (R Z2291 u76 76) u112 112),(R Z5500 u112 112),(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,⟨Z3043,Z6622,Z3043,Z3043⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3325,(R Z6907 u98 98),(R u65 Z63 65)⟩,⟨(R u83 Z1025 83),(R Z4284 u103 103),(R u83 Z1025 83),(R u83 Z1025 83)⟩,⟨Z1830,(R (R (R Z5013 u12 12) u76 76) u103 103),Z1830,Z1830⟩,⟨(R u113 (R Z2521 u81 81) 113),Z5998,(R u113 (R Z2521 u81 81) 113),(R u113 (R Z2521 u81 81) 113)⟩⟩,⟨⟨Z290,Z3589,Z7314,Z290⟩,⟨(R u29 Z1255 29),(R Z4668 u126 126),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1996,Z5162,Z1996,Z1996⟩,⟨Z2731,Z6180,Z2731,Z2731⟩⟩,⟨⟨Z455,Z3794,(R Z7743 u98 98),Z455⟩,⟨Z1420,Z4825,Z1420,Z1420⟩,⟨Z2193,(R Z5374 u103 103),Z2193,Z2193⟩,⟨Z2961,Z6512,Z2961,Z2961⟩⟩,⟨⟨Z750,(R (R Z4057 u12 12) u76 76),Z750,Z750⟩,⟨(R u29 Z1567 29),(R (R Z4943 u12 12) u76 76),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2320 109),(R Z5575 u126 126),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3067,Z6662,Z3067,Z3067⟩⟩⟩,⟨⟨⟨Z164,Z3372,Z7004,Z164⟩,⟨Z1095,Z4396,Z1095,Z1095⟩,⟨Z1862,(R (R (R (R Z5031 u12 12) u76 76) u103 103) u112 112),Z1862,Z1862⟩,⟨(R u113 Z2555 113),Z6030,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z315,Z3642,Z7532,Z315⟩,⟨Z1330,(R (R Z4736 u12 12) u76 76),Z1330,Z1330⟩,⟨Z2045,Z5215,Z2045,Z2045⟩,⟨(R Z2783 u120 120),Z6224,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R Z506 u76 76),Z3855,Z7777,(R Z506 u76 76)⟩,⟨Z1454,(R Z4866 u126 126),Z1454,Z1454⟩,⟨Z2223,(R Z5394 u103 103),Z2223,Z2223⟩,⟨Z2996,(R Z6550 u98 98),Z2996,Z2996⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4085 u12 12) u76 76),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z4960 u12 12) u76 76),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u45 Z2337 45),(R Z5753 u103 103),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u128 Z3089 128),Z6702,(R u128 Z3089 128),(R u128 Z3089 128)⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3454,Z7089,(R u65 Z221 65)⟩,⟨(R Z1145 u88 88),Z4527,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R Z1920 u103 103),(R (R (R Z5054 u12 12) u76 76) u126 126),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2613 113),Z6076,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z353,Z3707,Z7554,Z353⟩,⟨Z1353,Z4755,Z1353,Z1353⟩,⟨(R u109 Z2116 109),(R Z5260 u103 103),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R (R Z2837 u103 103) u120 120),Z6358,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨(R Z537 u12 12),Z3882,Z7809,(R Z537 u12 12)⟩,⟨(R u93 Z1492 93),(R (R Z4909 u12 12) u76 76),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2245,(R Z5441 u126 126),Z2245,Z2245⟩,⟨Z3022,Z6586,Z3022,Z3022⟩⟩,⟨⟨Z929,(R (R Z4112 u12 12) u76 76),Z929,Z929⟩,⟨Z1730,(R (R Z4978 u12 12) u76 76),Z1730,Z1730⟩,⟨(R u45 Z2397 45),(R (R Z5821 u103 103) u126 126),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6830,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z3181 u64 64),(R Z6839 u98 98),(R u1 Z7 1)⟩,⟨(R Z934 u81 81),(R (R Z4119 u12 12) u76 76),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1737,(R (R (R Z4983 u12 12) u76 76) u103 103),Z1737,Z1737⟩,⟨Z2446,(R (R Z5835 u103 103) u126 126),Z2446,Z2446⟩⟩,⟨⟨Z244,Z3462,(R Z7129 u98 98),Z244⟩,⟨(R Z1174 u19 19),Z4553,(R Z1174 u19 19),(R Z1174 u19 19)⟩,⟨Z1937,Z5060,Z1937,Z1937⟩,⟨Z2628,Z6086,Z2628,Z2628⟩⟩,⟨⟨(R u24 Z363 24),Z3719,(R Z7689 u98 98),(R u24 Z363 24)⟩,⟨Z1358,Z4769,Z1358,Z1358⟩,⟨Z2136,(R Z5286 u103 103),Z2136,Z2136⟩,⟨(R u56 (R u24 Z2844 24) 56),Z6366,(R u56 (R u24 Z2844 24) 56),(R u56 (R u24 Z2844 24) 56)⟩⟩,⟨⟨(R (R Z559 u67 67) u76 76),(R Z3942 u103 103),Z7820,(R (R Z559 u67 67) u76 76)⟩,⟨(R u93 Z1497 93),(R (R Z4914 u12 12) u76 76),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2254,Z5464,Z2254,Z2254⟩,⟨Z3029,Z6596,Z3029,Z3029⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u128 (R (R Z3313 u112 112) u126 126) 128),Z6863,(R u1 Z36 1)⟩,⟨Z1005,(R Z4224 u103 103),Z1005,Z1005⟩,⟨Z1819,(R (R Z5001 u12 12) u76 76),Z1819,Z1819⟩,⟨(R u49 Z2505 49),Z5962,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z276,Z3547,Z7240,Z276⟩,⟨(R u24 Z1213 24),(R Z4627 u103 103),(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨(R Z1976 u98 98),Z5115,(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨(R Z2677 u120 120),Z6140,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R Z402 u88 88),Z3761,Z7724,(R Z402 u88 88)⟩,⟨(R u83 Z1401 83),Z4801,(R u83 Z1401 83),(R u83 Z1401 83)⟩,⟨Z2175,(R Z5325 u126 126),Z2175,Z2175⟩,⟨(R u113 Z2933 113),Z6392,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u80 Z709 80),(R Z4020 u103 103),(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u93 Z1529 93),(R (R Z4931 u12 12) u76 76),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2299 45),Z5512,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3049,Z6636,Z3049,Z3049⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3333,Z6948,(R Z87 u98 98)⟩,⟨(R Z1041 u88 88),(R Z4308 u126 126),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1835,(R (R (R Z5019 u12 12) u76 76) u126 126),Z1835,Z1835⟩,⟨(R u49 Z2526 49),Z6004,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z295,Z3615,Z7370,Z295⟩,⟨(R u93 Z1293 93),(R Z4688 u126 126),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2030,(R (R Z5170 u103 103) u126 126),Z2030,Z2030⟩,⟨Z2742,Z6202,Z2742,Z2742⟩⟩,⟨⟨Z476,Z3826,(R Z7750 u98 98),Z476⟩,⟨(R Z1437 u12 12),Z4840,(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨Z2204,(R Z5380 u126 126),Z2204,Z2204⟩,⟨Z2970,Z6524,Z2970,Z2970⟩⟩,⟨⟨(R u80 Z805 80),(R (R Z4067 u12 12) u76 76),(R u80 Z805 80),(R u80 Z805 80)⟩,⟨(R u93 Z1582 93),(R (R Z4949 u12 12) u76 76),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2325 109),(R Z5633 u112 112),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3077 u64 64),Z6676,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩⟩,⟨⟨⟨Z180,Z3385,Z7014,Z180⟩,⟨(R u24 Z1111 24),Z4428,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R Z1867 u98 98),(R (R (R Z5037 u12 12) u76 76) u112 112),(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨(R u49 Z2577 49),Z6046,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z324,Z3651,Z7537,Z324⟩,⟨Z1341,(R (R Z4741 u12 12) u76 76),Z1341,Z1341⟩,⟨Z2069,Z5229,Z2069,Z2069⟩,⟨(R u56 Z2789 56),(R Z6254 u98 98),(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨(R Z511 u76 76),Z3866,Z7789,(R Z511 u76 76)⟩,⟨(R u29 Z1468 29),(R Z4874 u126 126),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2232,Z5402,Z2232,Z2232⟩,⟨Z3002,(R Z6560 u98 98),Z3002,Z3002⟩⟩,⟨⟨Z906,(R (R (R Z4092 u12 12) u76 76) u103 103),Z906,Z906⟩,⟨(R u128 (R u80 Z1651 80) 128),(R (R Z4966 u12 12) u76 76),(R u128 (R u80 Z1651 80) 128),(R u128 (R u80 Z1651 80) 128)⟩,⟨(R u109 Z2364 109),Z5768,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3094,Z6724,Z3094,Z3094⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z3232 u64 64),(R Z6843 u98 98),(R u1 Z12 1)⟩,⟨(R u83 Z980 83),Z4132,(R u83 Z980 83),(R u83 Z980 83)⟩,⟨Z1782,(R (R Z4988 u12 12) u76 76),Z1782,Z1782⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z5846 u112 112),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z256,Z3467,Z7137,Z256⟩,⟨(R u83 Z1191 83),(R Z4584 u126 126),(R u83 Z1191 83),(R u83 Z1191 83)⟩,⟨Z1946,(R Z5071 u126 126),Z1946,Z1946⟩,⟨(R u56 Z2646 56),Z6094,(R u56 Z2646 56),(R u56 Z2646 56)⟩⟩,⟨⟨(R u24 Z372 24),Z3730,Z7698,(R u24 Z372 24)⟩,⟨Z1367,(R Z4776 u103 103),Z1367,Z1367⟩,⟨Z2147,(R Z5298 u112 112),Z2147,Z2147⟩,⟨(R u56 Z2852 56),Z6370,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z618,(R (R Z3973 u12 12) u76 76),Z7844,Z618⟩,⟨(R u29 Z1501 29),(R (R (R Z4919 u12 12) u76 76) u126 126),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R Z2267 u12 12),Z5478,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3033,Z6608,Z3033,Z3033⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3317,Z6867,(R u1 Z40 1)⟩,⟨Z1009,Z4256,Z1009,Z1009⟩,⟨Z1823,(R (R Z5005 u12 12) u76 76),Z1823,Z1823⟩,⟨(R u113 Z2509 113),Z5976,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z283,Z3568,Z7263,Z283⟩,⟨(R u56 (R u24 Z1217 24) 56),(R (R Z4643 u103 103) u126 126),(R u56 (R u24 Z1217 24) 56),(R u56 (R u24 Z1217 24) 56)⟩,⟨Z1986,Z5127,Z1986,Z1986⟩,⟨Z2681,Z6150,Z2681,Z2681⟩⟩,⟨⟨(R u1 Z420 1),Z3765,(R Z7735 u98 98),(R u1 Z420 1)⟩,⟨(R u83 Z1406 83),(R Z4805 u103 103),(R u83 Z1406 83),(R u83 Z1406 83)⟩,⟨(R Z2184 u98 98),Z5343,(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨Z2946,Z6498,Z2946,Z2946⟩⟩,⟨⟨Z714,Z4040,Z714,Z714⟩,⟨(R Z1552 u126 126),(R (R Z4936 u12 12) u76 76),(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u109 Z2313 109),(R Z5537 u112 112),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3054,Z6644,Z3054,Z3054⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3341,Z6952,(R u1 Z99 1)⟩,⟨(R u93 Z1070 93),(R Z4340 u103 103),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1849,(R (R Z5023 u12 12) u76 76),Z1849,Z1849⟩,⟨(R u49 Z2530 49),Z6012,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z299,Z3620,Z7517,Z299⟩,⟨Z1317,(R Z4723 u126 126),Z1317,Z1317⟩,⟨Z2035,(R Z5181 u126 126),Z2035,Z2035⟩,⟨(R u56 Z2750 56),Z6210,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z491,Z3842,Z7769,Z491⟩,⟨Z1441,Z4849,Z1441,Z1441⟩,⟨Z2211,Z5384,Z2211,Z2211⟩,⟨Z2986,(R Z6536 u98 98),Z2986,Z2986⟩⟩,⟨⟨(R u80 (R Z824 u76 76) 80),(R (R Z4072 u12 12) u76 76),(R u80 (R Z824 u76 76) 80),(R u80 (R Z824 u76 76) 80)⟩,⟨(R u93 Z1592 93),(R (R Z4953 u12 12) u76 76),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u45 Z2330 45),(R Z5658 u112 112),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3081,Z6682,Z3081,Z3081⟩⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),Z3420,Z7045,(R (R Z189 u67 67) u76 76)⟩,⟨Z1131,Z4444,Z1131,Z1131⟩,⟨(R u45 Z1873 45),(R (R (R Z5042 u12 12) u76 76) u112 112),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u49 Z2589 49),(R Z6062 u98 98),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z334,Z3672,Z7542,Z334⟩,⟨Z1345,(R (R Z4745 u12 12) u76 76),Z1345,Z1345⟩,⟨(R (R (R Z2080 u103 103) u112 112) u120 120),(R Z5242 u112 112),(R (R (R Z2080 u103 103) u112 112) u120 120),(R (R (R Z2080 u103 103) u112 112) u120 120)⟩,⟨(R u56 Z2796 56),Z6264,(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨Z529,Z3875,Z7800,Z529⟩,⟨(R u93 Z1484 93),(R Z4887 u126 126),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2238,(R Z5409 u112 112),Z2238,Z2238⟩,⟨Z3008,Z6572,Z3008,Z3008⟩⟩,⟨⟨Z922,(R (R Z4099 u12 12) u76 76),Z922,Z922⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z4970 u12 12) u76 76),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u45 Z2384 45),Z5787,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3098,Z6757,Z3098,Z3098⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u128 Z3242 128),Z6851,(R u65 Z20 65)⟩,⟨(R u83 (R (R Z986 u67 67) u81 81) 83),Z4156,(R u83 (R (R Z986 u67 67) u81 81) 83),(R u83 (R (R Z986 u67 67) u81 81) 83)⟩,⟨Z1788,(R (R Z4992 u12 12) u76 76),Z1788,Z1788⟩,⟨(R u49 Z2492 49),Z5899,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z263,Z3493,Z7146,Z263⟩,⟨(R u24 Z1203 24),Z4600,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z1964,Z5079,Z1964,Z1964⟩,⟨Z2663,Z6108,Z2663,Z2663⟩⟩,⟨⟨Z383,Z3737,Z7706,Z383⟩,⟨Z1383,Z4783,Z1383,Z1383⟩,⟨Z2153,(R Z5312 u126 126),Z2153,Z2153⟩,⟨(R (R u56 Z2861 56) u64 64),Z6376,(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z3984,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1505 29),(R (R Z4923 u12 12) u76 76),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2276,(R Z5489 u112 112),Z2276,Z2276⟩,⟨Z3038,Z6616,Z3038,Z3038⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3321,Z6893,(R u1 Z44 1)⟩,⟨(R u83 Z1019 83),Z4276,(R u83 Z1019 83),(R u83 Z1019 83)⟩,⟨Z1827,(R (R (R Z5010 u12 12) u76 76) u126 126),Z1827,Z1827⟩,⟨(R u113 Z2515 113),(R Z5992 u98 98),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z287,Z3581,(R Z7310 u98 98),Z287⟩,⟨(R u56 (R u24 Z1221 24) 56),(R Z4656 u112 112),(R u56 (R u24 Z1221 24) 56),(R u56 (R u24 Z1221 24) 56)⟩,⟨Z1993,Z5154,Z1993,Z1993⟩,⟨(R u113 Z2713 113),Z6162,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3774,(R Z7739 u98 98),(R u65 Z446 65)⟩,⟨Z1415,Z4816,Z1415,Z1415⟩,⟨(R Z2188 u98 98),Z5357,(R Z2188 u98 98),(R Z2188 u98 98)⟩,⟨Z2953,Z6506,Z2953,Z2953⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4052 u12 12) u76 76),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1557 29),(R (R Z4940 u12 12) u76 76),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2317 109),(R Z5567 u112 112),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3061,Z6656,Z3061,Z3061⟩⟩⟩,⟨⟨⟨Z147,Z3355,Z6985,Z147⟩,⟨(R u93 Z1083 93),Z4360,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1853,(R (R Z5028 u12 12) u76 76),Z1853,Z1853⟩,⟨(R u113 Z2550 113),Z6020,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z309,Z3637,(R Z7525 u98 98),Z309⟩,⟨Z1327,(R (R Z4733 u12 12) u76 76),Z1327,Z1327⟩,⟨(R u56 Z2040 56),Z5198,(R u56 Z2040 56),(R u56 Z2040 56)⟩,⟨Z2779,Z6218,Z2779,Z2779⟩⟩,⟨⟨Z503,Z3850,Z7773,Z503⟩,⟨Z1448,Z4859,Z1448,Z1448⟩,⟨Z2219,Z5389,Z2219,Z2219⟩,⟨(R Z2993 u126 126),(R Z6544 u98 98),(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨(R (R u80 (R Z829 u76 76) 80) u112 112),(R (R Z4079 u12 12) u76 76),(R (R u80 (R Z829 u76 76) 80) u112 112),(R (R u80 (R Z829 u76 76) 80) u112 112)⟩,⟨Z1606,(R (R Z4957 u12 12) u76 76),Z1606,Z1606⟩,⟨(R u45 Z2334 45),(R Z5731 u103 103),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u128 Z3085 128),Z6692,(R u128 Z3085 128),(R u128 Z3085 128)⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3430,Z7086,(R u1 Z195 1)⟩,⟨(R Z1142 u88 88),(R Z4464 u126 126),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u109 Z1905 109),(R (R (R Z5048 u12 12) u76 76) u112 112),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2604 113),Z6070,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R (R Z349 u67 67) u103 103),Z3684,Z7550,(R (R Z349 u67 67) u103 103)⟩,⟨Z1350,(R (R Z4750 u12 12) u76 76),Z1350,Z1350⟩,⟨Z2107,Z5252,Z2107,Z2107⟩,⟨Z2831,Z6272,Z2831,Z2831⟩⟩,⟨⟨(R Z534 u12 12),Z3879,Z7805,(R Z534 u12 12)⟩,⟨(R u93 Z1488 93),(R (R Z4906 u12 12) u76 76),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2242,Z5420,Z2242,Z2242⟩,⟨Z3018,Z6580,Z3018,Z3018⟩⟩,⟨⟨Z926,(R (R (R Z4104 u12 12) u76 76) u112 112),Z926,Z926⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z4974 u12 12) u76 76) u112 112),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u45 Z2394 45),(R Z5800 u126 126),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6799,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3263,Z6857,(R u65 Z30 65)⟩,⟨(R u24 Z1001 24),(R Z4184 u126 126),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R (R Z1814 u67 67) u103 103),(R (R Z4996 u12 12) u76 76),(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,⟨(R u49 Z2497 49),Z5946,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z268,Z3519,Z7180,Z268⟩,⟨(R u24 Z1209 24),Z4619,(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨(R Z1972 u98 98),(R Z5086 u126 126),(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨Z2670,(R Z6130 u98 98),Z2670,Z2670⟩⟩,⟨⟨(R u80 Z390 80),Z3756,Z7710,(R u80 Z390 80)⟩,⟨(R u83 Z1394 83),(R Z4791 u103 103),(R u83 Z1394 83),(R u83 Z1394 83)⟩,⟨Z2165,Z5318,Z2165,Z2165⟩,⟨(R u49 Z2907 49),Z6384,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R Z693 u16 16),Z4008,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1509 29),(R (R Z4927 u12 12) u76 76),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R (R Z2293 u76 76) u112 112),(R (R Z5501 u112 112) u126 126),(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨Z3044,Z6624,Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3326,Z6908,(R u65 Z64 65)⟩,⟨Z1029,Z4288,Z1029,Z1029⟩,⟨Z1831,(R (R Z5014 u12 12) u76 76),Z1831,Z1831⟩,⟨Z2522,Z6000,Z2522,Z2522⟩⟩,⟨⟨Z291,Z3591,Z7345,Z291⟩,⟨(R u93 Z1281 93),Z4671,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1998,(R Z5163 u126 126),Z1998,Z1998⟩,⟨Z2734,Z6192,Z2734,Z2734⟩⟩,⟨⟨Z459,Z3797,(R Z7744 u98 98),Z459⟩,⟨Z1424,Z4826,Z1424,Z1424⟩,⟨Z2197,Z5375,Z2197,Z2197⟩,⟨Z2962,Z6514,Z2962,Z2962⟩⟩,⟨⟨(R u80 Z755 80),(R (R Z4059 u12 12) u76 76),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u29 Z1568 29),(R (R (R Z4944 u12 12) u76 76) u103 103),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2321 109),(R Z5603 u112 112),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3068,Z6664,Z3068,Z3068⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3373,Z7009,(R Z165 u12 12)⟩,⟨(R u24 Z1098 24),Z4412,(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z1863,(R (R (R Z5033 u12 12) u76 76) u103 103),Z1863,Z1863⟩,⟨(R u113 Z2557 113),Z6032,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z318,Z3644,Z7533,Z318⟩,⟨Z1331,(R (R Z4737 u12 12) u76 76),Z1331,Z1331⟩,⟨(R u56 Z2046 56),(R Z5217 u112 112),(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R (R Z2784 u120 120) u126 126),Z6226,(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨(R Z507 u76 76),Z3856,Z7779,(R Z507 u76 76)⟩,⟨Z1457,Z4867,Z1457,Z1457⟩,⟨Z2224,(R (R Z5395 u103 103) u126 126),Z2224,Z2224⟩,⟨(R Z2997 u126 126),(R Z6552 u98 98),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z883,(R (R Z4087 u12 12) u76 76),Z883,Z883⟩,⟨(R u128 (R u80 Z1642 80) 128),(R (R (R Z4961 u12 12) u76 76) u112 112),(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,⟨(R u45 Z2338 45),(R Z5759 u126 126),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u128 Z3090 128),Z6704,(R u128 Z3090 128),(R u128 Z3090 128)⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3455,Z7091,(R u65 Z226 65)⟩,⟨Z1146,Z4528,Z1146,Z1146⟩,⟨Z1924,(R (R Z5055 u12 12) u76 76),Z1924,Z1924⟩,⟨(R u113 (R u83 Z2614 83) 113),Z6078,(R u113 (R u83 Z2614 83) 113),(R u113 (R u83 Z2614 83) 113)⟩⟩,⟨⟨Z354,Z3708,Z7555,Z354⟩,⟨Z1354,Z4758,Z1354,Z1354⟩,⟨(R u109 Z2121 109),(R Z5277 u103 103),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R (R Z2838 u103 103) u120 120),Z6360,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨Z550,Z3883,Z7810,Z550⟩,⟨(R u93 Z1493 93),(R (R Z4910 u12 12) u76 76),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2247,(R Z5452 u126 126),Z2247,Z2247⟩,⟨Z3023,Z6588,Z3023,Z3023⟩⟩,⟨⟨(R Z930 u81 81),(R (R (R Z4113 u12 12) u76 76) u126 126),(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1733,(R (R Z4979 u12 12) u76 76),Z1733,Z1733⟩,⟨(R u45 Z2398 45),(R Z5822 u103 103),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6831,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42613 ok42613)
