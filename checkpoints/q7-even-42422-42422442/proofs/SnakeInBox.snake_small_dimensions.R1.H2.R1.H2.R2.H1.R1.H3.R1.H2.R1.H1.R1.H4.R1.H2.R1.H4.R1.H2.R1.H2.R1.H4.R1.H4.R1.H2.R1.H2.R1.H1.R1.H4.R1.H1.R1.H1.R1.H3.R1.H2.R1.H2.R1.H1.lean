import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s26337 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 963859940119330832) (lf 57349) (lf 57349)) (node (lf 990895282651873420) (lf 85767007682588) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 954873085387358340) (lf 137997836943368) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 9224444023324234301610) (lf 13154058308) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 22541666230281) (lf 1008898686447255592) (lf 22541666230281) (lf 22541666230281)) (node (lf 11879653513) (lf 9372080983420424912926) (lf 11879653513) (lf 11879653513)) (node (lf 12322920488879407054918) (lf 16846274670) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 2056427) (lf 1071964470836396100) (lf 2056427) (lf 2056427))) (node (node (lf 87420906365067) (lf 1335372) (lf 87420906365067) (lf 87420906365067)) (node (lf 8781505959783715618958) (lf 9298167914032467279916) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 53332287348809) (lf 82472499068936) (lf 53332287348809) (lf 53332287348809)) (lf 3309861)) (node (node (lf 99516339658901) (lf 810727102864588816) (lf 99516339658901) (lf 99516339658901)) (node (lf 1564827) (lf 138546787221558) (lf 1564827) (lf 1564827)) (node (lf 843877) (lf 90169885884436) (lf 843877) (lf 843877)) (lf 3359067))) (node (node (node (lf 1597579) (lf 10939990040) (lf 1597579) (lf 1597579)) (node (lf 1351843) (lf 117658213859356) (lf 1351843) (lf 1351843)) (node (lf 44535120453701) (lf 137998105493516) (lf 44535120453701) (lf 44535120453701)) (node (lf 138554371768492) (lf 852056) (lf 138554371768492) (lf 138554371768492))) (node (node (lf 110512261177481) (lf 95668450803758) (lf 110512261177481) (lf 110512261177481)) (node (lf 24741897609229) (lf 117659019165736) (lf 24741897609229) (lf 24741897609229)) (node (lf 15034097808) (lf 1130512369261789222) (lf 15034097808) (lf 15034097808)) (lf 17114833121)) (node (node (lf 44531361882121) (lf 14362001475) (lf 44531361882121) (lf 44531361882121)) (node (lf 16308936883) (lf 963865983540887598) (lf 16308936883) (lf 16308936883)) (node (lf 1827037) (lf 738665111585325064) (lf 1827037) (lf 1827037)) (lf 3277107)) (node (node (lf 17044108140551) (lf 9298113855443775946768) (lf 17044108140551) (lf 17044108140551)) (node (lf 4094009373) (lf 7896161336625625464904) (lf 4094009373) (lf 4094009373)) (node (lf 1925315) (lf 96766956077076) (lf 1925315) (lf 1925315)) (lf 3178857))) (node (node (node (lf 10000343173) (lf 963877533110681628) (lf 10000343173) (lf 10000343173)) (node (lf 8412526037914533249156) (lf 95668115193886) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 57730333810761) (lf 137998642249748) (lf 57730333810761) (lf 57730333810761)) (node (lf 7852679219) (lf 8707610890496253411364) (lf 7852679219) (lf 7852679219))) (node (node (lf 7453250302387237781643) (lf 963877534721294388) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 130304007577741) (lf 7822230229749414133804) (lf 130304007577741) (lf 130304007577741)) (node (lf 64327135043605) (lf 138001863344196) (lf 64327135043605) (lf 64327135043605)) (lf 3482023)) (node (node (lf 936828446616682632) (lf 16913031292) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 846776247694688404) (lf 138550143057966) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 15101304989) (lf 7674737322161552801800) (lf 15101304989) (lf 15101304989)) (lf 3473729)) (node (node (lf 963857191877664914) (lf 7822320290746845429784) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 4228309023) (lf 16912449612) (lf 4228309023) (lf 4228309023)) (node (lf 15906676933) (lf 891809493309505558) (lf 15906676933) (lf 15906676933)) (lf 3277175))) (node (node (node (lf 2617434119) (lf 86866519416862) (lf 2617434119) (lf 2617434119)) (node (lf 1384489) (lf 963857187447865374) (lf 1384489) (lf 1384489)) (node (lf 59928551710733) (lf 13154607172) (lf 59928551710733) (lf 59928551710733)) (node (lf 13724936101521842143284) (lf 91267250585638) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 95117487743109) (lf 1597494) (lf 95117487743109) (lf 95117487743109)) (node (lf 11142328850567594852390) (lf 109962706092076) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 65426915254295) (lf 10402725976) (lf 65426915254295) (lf 65426915254295)) (lf 3424537)) (node (node (lf 15944596496403) (lf 711647909585862672) (lf 15944596496403) (lf 15944596496403)) (node (lf 499739) (lf 9298113875234985246772) (lf 499739) (lf 499739)) (node (lf 15101321431) (lf 114358605185036) (lf 15101321431) (lf 15101321431)) (lf 3490125)) (node (node (lf 84122707067016) (lf 774704901438930972) (lf 84122707067016) (lf 84122707067016)) (node (lf 581699) (lf 9372081014206750490710) (lf 581699) (lf 581699)) (node (lf 15503777959) (lf 114360350015526) (lf 15503777959) (lf 15503777959)) (lf 3473791)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9664225296) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10551960982613777399822) (lf 1144000075715231772) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1630279) (lf 137997837058056) (lf 1630279) (lf 1630279)) (node (lf 59930564993069) (lf 13154287684) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 79791760605864921497911300) (lf 1144006675268616232) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 3020251147) (lf 7379481348182792060968) (lf 3020251147) (lf 3020251147)) (node (lf 5436448841) (lf 1007734) (lf 5436448841) (lf 5436448841)) (node (lf 1711436586065690684) (lf 108858631192646) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 96217938927759) (lf 139651063988300) (lf 96217938927759) (lf 96217938927759)) (node (lf 97318524493969) (lf 810743595539005486) (lf 97318524493969) (lf 97318524493969)) (node (lf 53332287332377) (lf 91268592222216) (lf 53332287332377) (lf 53332287332377)) (lf 3260711)) (node (node (lf 117110136316053) (lf 9371756716550672252944) (lf 117110136316053) (lf 117110136316053)) (node (lf 1400987) (lf 14227767350) (lf 1400987) (lf 1400987)) (node (lf 942187) (lf 114359142055956) (lf 942187) (lf 942187)) (lf 3318163))) (node (node (node (lf 1089541) (lf 1144003925751349272) (lf 1089541) (lf 1089541)) (node (lf 1351717) (lf 138548935098396) (lf 1351717) (lf 1351717)) (node (lf 48933703852103) (lf 137998239465486) (lf 48933703852103) (lf 48933703852103)) (node (lf 8523735143) (lf 966744) (lf 8523735143) (lf 8523735143))) (node (node (lf 7379454313395251101828) (lf 11678277678) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 59927477723173) (lf 138549740404776) (lf 59927477723173) (lf 59927477723173)) (node (lf 7718215763) (lf 1130534359494672422) (lf 7718215763) (lf 7718215763)) (lf 3162371)) (node (node (lf 1225023080250834952) (lf 1144031964036055126) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 64324987412517) (lf 1144009971320061998) (lf 64324987412517) (lf 64324987412517)) (node (lf 1810587) (lf 747672310840082440) (lf 1810587) (lf 1810587)) (lf 3359031)) (node (node (lf 30238650327059) (lf 9298167898639304491024) (lf 30238650327059) (lf 30238650327059)) (node (lf 12685058205) (lf 117661166649416) (lf 12685058205) (lf 12685058205)) (node (lf 8929278100447367282850) (lf 108861718052886) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3195245))) (node (node (node (lf 11074117765) (lf 10469531676) (lf 11074117765) (lf 11074117765)) (node (lf 30239321546759) (lf 8264952079822667284510) (lf 30239321546759) (lf 30239321546759)) (node (lf 114912455614661) (lf 137998776336406) (lf 114912455614661) (lf 114912455614661)) (node (lf 16309182643) (lf 90166933520420) (lf 16309182643) (lf 16309182643))) (node (node (lf 42333143932939) (lf 12080930868) (lf 42333143932939) (lf 42333143932939)) (node (lf 6936768500368374268044) (lf 9297969755648862617644) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12544308434414017740820) (lf 138001863573572) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3211529)) (node (node (lf 936845489248239752) (lf 1144052854756982908) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 65424633159703) (lf 1008905279020384308) (lf 65424633159703) (lf 65424633159703)) (node (lf 1135030266232471708) (lf 936823495189987336) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 3178821)) (node (node (lf 1253401) (lf 116558433779736) (lf 1253401) (lf 1253401)) (node (lf 8523341855) (lf 117661971955796) (lf 8523341855) (lf 8523341855)) (node (lf 1892455) (lf 91270471270436) (lf 1892455) (lf 1892455)) (lf 3219847))) (node (node (node (lf 10134560903) (lf 1008895937332641822) (lf 10134560903) (lf 10134560903)) (node (lf 57727112224777) (lf 1144001175227039774) (lf 57727112224777) (lf 57727112224777)) (node (lf 59928551661581) (lf 16845946950) (lf 59928551661581) (lf 59928551661581)) (node (lf 69826975162455) (lf 108863463030854) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 774698310208405636) (lf 109964249628744) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 97318524477583) (lf 1008900880974053420) (lf 97318524477583) (lf 97318524477583)) (node (lf 103367511432038939215151174) (lf 16845275224) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3473693)) (node (node (lf 46731190542357) (lf 6420241635954756255760) (lf 46731190542357) (lf 46731190542357)) (node (lf 516123) (lf 9371909858729212428340) (lf 516123) (lf 516123)) (node (lf 14967038111) (lf 9396207628) (lf 14967038111) (lf 14967038111)) (lf 3539279)) (node (node (lf 1286299) (lf 94568469331996) (lf 1286299) (lf 1286299)) (node (lf 1630403) (lf 1130480481410842632) (lf 1630403) (lf 1630403)) (node (lf 1621353597059760168) (lf 11141038118) (lf 1621353597059760168) (lf 1621353597059760168)) (lf 1597475)))) (node (node (node (node (lf 1335429) (lf 711652308504789016) (lf 1335429) (lf 1335429)) (node (lf 999903581552459926) (lf 10469605404) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 118210990497927) (lf 138000521592844) (lf 118210990497927) (lf 118210990497927)) (node (lf 13429720636300764741676) (lf 13288407110) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 84122371432583) (lf 94568939356204) (lf 84122371432583) (lf 84122371432583)) (node (lf 90068884478223274941366282) (lf 900812289551695912) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6510223377) (lf 891802896575283236) (lf 6510223377) (lf 6510223377)) (node (lf 14093884496544902529118) (lf 1062963868517204048) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 711647915559436422) (lf 14227767363) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 97318457376912) (lf 954858784151748654) (lf 97318457376912) (lf 97318457376912)) (node (lf 12691760790363645214744) (lf 114358336749576) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3326251)) (node (node (lf 6641530511650192507012) (lf 1134986279256506384) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1548349) (lf 14362001462) (lf 1548349) (lf 1548349)) (node (lf 1990885) (lf 130851816718356) (lf 1990885) (lf 1990885)) (lf 3514795))) (node (node (node (lf 4630585349) (lf 810737553593761820) (lf 4630585349) (lf 4630585349)) (node (lf 88255274414891845003001860) (lf 92369580261406) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 48933166964745) (lf 137998239711246) (lf 48933166964745) (lf 48933166964745)) (node (lf 140203773452463) (lf 130857722298476) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1006739467) (lf 1144009973803499566) (lf 1006739467) (lf 1006739467)) (node (lf 11068532865973856059404) (lf 7822203208151649861676) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 16309215443) (lf 16845766744) (lf 16309215443) (lf 16309215443)) (lf 3260675)) (node (node (lf 97316511015049) (lf 15033720928) (lf 97316511015049) (lf 97316511015049)) (node (lf 11363464594523139899412) (lf 9298113871936450363438) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 1826971) (lf 891809492369981448) (lf 1826971) (lf 1826971)) (lf 3391803)) (node (node (lf 118207768879251) (lf 85772107743256) (lf 118207768879251) (lf 118207768879251)) (node (lf 16980091037) (lf 963886874261880908) (lf 16980091037) (lf 16980091037)) (node (lf 7047258181) (lf 129752439291926) (lf 7047258181) (lf 7047258181)) (lf 3539315))) (node (node (node (lf 13221798021) (lf 1144021518205829148) (lf 13221798021) (lf 13221798021)) (node (lf 88859811084653856798556166) (lf 900806791724974110) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 114362699792580) (lf 11006148635) (lf 114362699792580) (lf 114362699792580)) (node (lf 68727329300565) (lf 96768164036646) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 42333143932933) (lf 1144021519816441908) (lf 42333143932933) (lf 42333143932933)) (node (lf 8707709974640019669132) (lf 954857684640120876) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 990909030104334484) (lf 138001997692998) (lf 990909030104334484) (lf 990909030104334484)) (lf 3244301)) (node (node (lf 5570224147) (lf 7822104113566684741648) (lf 5570224147) (lf 5570224147)) (node (lf 11437512784544503480342) (lf 109963242962996) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 8523620447) (lf 1062924286098604040) (lf 8523620447) (lf 8523620447)) (lf 3293509)) (node (node (lf 48929945329673) (lf 139648178307096) (lf 48929945329673) (lf 48929945329673)) (node (lf 139650795946142) (lf 9371954912317672259668) (lf 139650795946142) (lf 139650795946142)) (node (lf 7047274535) (lf 114360215797796) (lf 7047274535) (lf 7047274535)) (lf 3441021))) (node (node (node (lf 11208351879) (lf 1134996726899245086) (lf 11208351879) (lf 11208351879)) (node (lf 11342766245) (lf 117658348077086) (lf 11342766245) (lf 11342766245)) (node (lf 12249124496039062568972) (lf 1007704) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 13798732086116386390102) (lf 1062963873080770640) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 1171471) (lf 1144024264971190339) (lf 1171471) (lf 1171471)) (node (lf 131403519221903) (lf 7896161321232462676012) (lf 131403519221903) (lf 131403519221903)) (node (lf 999917328870719638) (lf 16845275240) (lf 999917328870719638) (lf 999917328870719638)) (lf 3440927)) (node (node (lf 83418980840614172431630340) (lf 94567664025616) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 94905178124558540946620442) (lf 138550545711156) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1585320401457315920) (lf 11812323342) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3391829)) (node (node (lf 1286173) (lf 8264925057125391384604) (lf 1286173) (lf 1286173)) (node (lf 46734412161093) (lf 1130494775062216712) (lf 46734412161093) (lf 46734412161093)) (node (lf 1621353596925313064) (lf 1441880) (lf 1621353596925313064) (lf 1621353596925313064)) (lf 810737552788455440)))) (node (node (node (node (lf 1335431) (lf 810737553325326360) (lf 1335431) (lf 1335431)) (node (lf 303139) (lf 8265096193911231774748) (lf 303139) (lf 303139)) (node (lf 1035937878814244998) (lf 137998105247756) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1135037413930598572) (lf 13959495760) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 110510650499205) (lf 11544059948) (lf 110510650499205) (lf 110510650499205)) (node (lf 11745452171) (lf 11274911784) (lf 11745452171) (lf 11745452171)) (node (lf 12396644407632368042000) (lf 137999716106276) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 17114718431)) (node (node (lf 783713206178758790) (lf 1144030864524427348) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 7717953587) (lf 1135002771930923054) (lf 7717953587) (lf 7717953587)) (node (lf 778315) (lf 130851011411976) (lf 778315) (lf 778315)) (lf 3522861)) (node (node (lf 7822230220957683957892) (lf 9664299024) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1024061) (lf 16912449590) (lf 1024061) (lf 1024061)) (node (lf 1990887) (lf 7231871355800711905300) (lf 1990887) (lf 1990887)) (lf 3228003))) (node (node (node (lf 2483200005) (lf 89620667269148) (lf 2483200005) (lf 2483200005)) (node (lf 125906229502117) (lf 8264916051025648255006) (lf 125906229502117) (lf 125906229502117)) (node (lf 44535120437257) (lf 1130494775867523092) (lf 44535120437257) (lf 44535120437257)) (node (lf 139654017663150) (lf 15972876398) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 11476770955) (lf 98961147322420) (lf 11476770955) (lf 11476770955)) (node (lf 130303739125901) (lf 9371729710346070769708) (lf 130303739125901) (lf 130303739125901)) (node (lf 64327135158293) (lf 16845766774) (lf 64327135158293) (lf 64327135158293)) (lf 3326211)) (node (node (lf 114908697043081) (lf 1144037461594194016) (lf 114908697043081) (lf 114908697043081)) (node (lf 12148170901) (lf 9298122879135705120814) (lf 12148170901) (lf 12148170901)) (node (lf 2056395) (lf 7674728314962298044424) (lf 2056395) (lf 2056395)) (lf 3350935)) (node (node (lf 118208171532435) (lf 94568200896536) (lf 118208171532435) (lf 118208171532435)) (node (lf 516143) (lf 14362001484) (lf 516143) (lf 516143)) (node (lf 7315693605) (lf 8707601875600417259542) (lf 7315693605) (lf 7315693605)) (lf 3309941))) (node (node (node (lf 2617319431) (lf 810737553727979550) (lf 2617319431) (lf 2617319431)) (node (lf 1035923583082487970) (lf 10603642910) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 114362699776136) (lf 1441947) (lf 114362699776136) (lf 114362699776136)) (node (lf 13724936101522781798484) (lf 8781541983078813581350) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 86321394720907) (lf 117658683621430) (lf 86321394720907) (lf 86321394720907)) (node (lf 61026049810471) (lf 1144008871808253996) (lf 61026049810471) (lf 61026049810471)) (node (lf 1761367) (lf 114359611883600) (lf 1761367) (lf 1761367)) (lf 3522833)) (node (node (lf 12013723795) (lf 702640710331105296) (lf 12013723795) (lf 12013723795)) (node (lf 12080971928) (lf 12080218164) (lf 12080971928) (lf 12080971928)) (node (lf 6376054815) (lf 81373255860236) (lf 6376054815) (lf 6376054815)) (lf 3293511)) (node (node (lf 84122774184073) (lf 86871887822876) (lf 84122774184073) (lf 84122774184073)) (node (lf 21475344444) (lf 123159664394326) (lf 21475344444) (lf 21475344444)) (node (lf 7986798631) (lf 130852890460196) (lf 7986798631) (lf 7986798631)) (lf 3359103))) (node (node (node (lf 13356032135) (lf 774711505823563816) (lf 13356032135) (lf 13356032135)) (node (lf 11342766217) (lf 9298167906335885885470) (lf 11342766217) (lf 11342766217)) (node (lf 7449747471) (lf 15838961772) (lf 7449747471) (lf 7449747471)) (node (lf 1007731) (lf 936856480538820676) (lf 1007731) (lf 1007731))) (node (node (lf 3154255887) (lf 117653516156963) (lf 3154255887) (lf 3154255887)) (node (lf 7010555477762724118670) (lf 8265105209906579554348) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 999917328870719638) (lf 138004682145902) (lf 999917328870719638) (lf 999917328870719638)) (lf 3178789)) (node (node (lf 99516339626131) (lf 8264925050528321617936) (lf 99516339626131) (lf 99516339626131)) (node (lf 1548443) (lf 116553870311478) (lf 1548443) (lf 1548443)) (node (lf 193520556769360) (lf 96766553423886) (lf 193520556769360) (lf 193520556769360)) (lf 3490135)) (node (node (lf 103914386137229) (lf 7822230220953321111580) (lf 103914386137229) (lf 103914386137229)) (node (lf 125908377215173) (lf 936833943771676680) (lf 125908377215173) (lf 125908377215173)) (node (lf 16040960235) (lf 1441908) (lf 16040960235) (lf 16040960235)) (lf 79169938022416))))) (node (node (node (node (node (lf 286725) (lf 963849490866397200) (lf 286725) (lf 286725)) (node (lf 8117414155484147122316) (lf 954848888547098652) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1026930679425286276) (lf 1130533257969762312) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1941613) (lf 13154189380) (lf 1941613) (lf 1941613))) (node (node (lf 40133852274697) (lf 11275624488) (lf 40133852274697) (lf 40133852274697)) (node (lf 792726454291169416) (lf 6420241649148895789096) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 12322848423588385046542) (lf 2056308) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 2072701) (lf 1062957271447568452) (lf 2072701) (lf 2072701))) (node (node (lf 96216999387275) (lf 622659) (lf 96216999387275) (lf 96216999387275)) (node (lf 8781505959233624260750) (lf 138550008840236) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 53332287348761) (lf 792716006916276232) (lf 53332287348761) (lf 53332287348761)) (lf 3326245)) (node (node (lf 117108525703317) (lf 7822230214356251344912) (lf 117108525703317) (lf 117108525703317)) (node (lf 2056383) (lf 139646433067062) (lf 2056383) (lf 2056383)) (node (lf 942181) (lf 91269397528596) (lf 942181) (lf 942181)) (lf 3391835))) (node (node (node (lf 1335443) (lf 10201096216) (lf 1335443) (lf 1335443)) (node (lf 1368227) (lf 9371909845535072895004) (lf 1368227) (lf 1368227)) (node (lf 48933166964805) (lf 1130494775464869902) (lf 48933166964805) (lf 48933166964805)) (node (lf 1957999) (lf 15838576728) (lf 1957999) (lf 1957999))) (node (node (lf 110512261243017) (lf 954870335063883822) (lf 110512261243017) (lf 110512261243017)) (node (lf 59926403964965) (lf 123156577386536) (lf 59926403964965) (lf 59926403964965)) (node (lf 123159329702032) (lf 137999850078246) (lf 123159329702032) (lf 123159329702032)) (lf 2089185)) (node (node (lf 1224988445433233416) (lf 14362894422) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 1089970077883973778) (lf 1008901980485681198) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 1810643) (lf 8707601867903835865096) (lf 1810643) (lf 1810643)) (lf 3391797)) (node (node (lf 30238650343447) (lf 9371900831738748370960) (lf 30238650343447) (lf 30238650343447)) (node (lf 8389107757) (lf 8265096218100487585864) (lf 8389107757) (lf 8389107757)) (node (lf 1925283) (lf 96766956208148) (lf 1925283) (lf 1925283)) (lf 3211625))) (node (node (node (lf 11074084997) (lf 1008913529384468508) (lf 11074084997) (lf 11074084997)) (node (lf 8412526040113556504708) (lf 7379508364282998194206) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 48933703852041) (lf 137998642348052) (lf 48933703852041) (lf 48933703852041)) (node (lf 7986896979) (lf 747687705881919524) (lf 7986896979) (lf 7986896979))) (node (node (lf 1155085) (lf 1008905283517022260) (lf 1155085) (lf 1155085)) (node (lf 103915460010125) (lf 7896017206044386557996) (lf 103915460010125) (lf 103915460010125)) (node (lf 12544308436063486623812) (lf 138001863475268) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 3514795)) (node (node (lf 7674638247921714299016) (lf 17046986878) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 30239992635415) (lf 139649654702126) (lf 30239992635415) (lf 30239992635415)) (node (lf 16980353237) (lf 891787498916200456) (lf 16980353237) (lf 16980353237)) (lf 3506497)) (node (node (lf 963853893275631750) (lf 109961363914776) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 8523341879) (lf 17046683724) (lf 8523341879) (lf 8523341879)) (node (lf 15906676901) (lf 96767090294806) (lf 15906676901) (lf 15906676901)) (lf 3342711))) (node (node (node (lf 4764917767) (lf 107212987531294) (lf 4764917767) (lf 4764917767)) (node (lf 22542605918217) (lf 1008893184392658974) (lf 22542605918217) (lf 22542605918217)) (node (lf 59928820162629) (lf 16845930564) (lf 59928820162629) (lf 59928820162629)) (node (lf 69826975260759) (lf 891820490170613828) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 95118293082253) (lf 138549404860470) (lf 95118293082253) (lf 95118293082253)) (node (lf 11142328850567594852366) (lf 9298059827641410191404) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 47834326425623) (lf 16845176920) (lf 47834326425623) (lf 47834326425623)) (lf 3375389)) (node (node (lf 29138736029715) (lf 711647911062257680) (lf 29138736029715) (lf 29138736029715)) (node (lf 1007677) (lf 8265105214304626065460) (lf 1007677) (lf 1007677)) (node (lf 17114603743) (lf 9395961868) (lf 17114603743) (lf 17114603743)) (lf 3539277)) (node (node (lf 237595) (lf 774704902915325980) (lf 237595) (lf 237595)) (node (lf 614467) (lf 138553498501216) (lf 614467) (lf 614467)) (node (lf 130857387475110) (lf 11140792358) (lf 130857387475110) (lf 130857387475110)) (lf 3506559)))) (node (node (node (node (lf 1106053) (lf 13087408144) (lf 1106053) (lf 1106053)) (node (lf 105014031999119) (lf 8265042150715703230492) (lf 105014031999119) (lf 105014031999119)) (node (lf 5839069255) (lf 10403020812) (lf 5839069255) (lf 5839069255)) (node (lf 68726792429613) (lf 13154304068) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 79791760605869319544422404) (lf 783720904101576748) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 7181017131) (lf 95668786282536) (lf 7181017131) (lf 7181017131)) (node (lf 6510223437) (lf 2056310) (lf 6510223437) (lf 6510223437)) (node (lf 16980484317) (lf 1062958370959065158) (lf 16980484317) (lf 16980484317))) (node (node (lf 96217938911371) (lf 963886881576763476) (lf 96217938911371) (lf 96217938911371)) (node (lf 97318390276241) (lf 8264952088618760306734) (lf 97318390276241) (lf 97318390276241)) (node (lf 48933972287513) (lf 11812274184) (lf 48933972287513) (lf 48933972287513)) (lf 3309863)) (node (node (lf 99516339626117) (lf 79169937915920) (lf 99516339626117) (lf 99516339626117)) (node (lf 2056363) (lf 1135023662652096566) (lf 2056363) (lf 2056363)) (node (lf 106994141370981130044981282) (lf 9932832788) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3375457))) (node (node (node (lf 872488965) (lf 1144021517937393688) (lf 872488965) (lf 872488965)) (node (lf 29140078370853) (lf 139648446742556) (lf 29140078370853) (lf 29140078370853)) (node (lf 57729796874311) (lf 137998239596558) (lf 57729796874311) (lf 57729796874311)) (node (lf 69826438291503) (lf 15838576744) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 7379454317793297612932) (lf 11677491246) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 59926403915789) (lf 139649252048936) (lf 59926403915789) (lf 59926403915789)) (node (lf 102158438002440724053245970) (lf 137999850307622) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 3187075)) (node (node (lf 79724190736521) (lf 1144031961552699459) (lf 79724190736521) (lf 79724190736521)) (node (lf 64324987412501) (lf 7896161322331974303790) (lf 64324987412501) (lf 64324987412501)) (node (lf 1827027) (lf 8707610875103090622472) (lf 1827027) (lf 1827027)) (lf 3408183)) (node (node (lf 47832447049751) (lf 138548129792016) (lf 47832447049751) (lf 47832447049751)) (node (lf 16980091061) (lf 123158724870216) (lf 16980091061) (lf 16980091061)) (node (lf 1876069) (lf 114359276273686) (lf 1876069) (lf 1876069)) (lf 3244397))) (node (node (node (lf 13221601413) (lf 13087506460) (lf 13221601413) (lf 13221601413)) (node (lf 30239724199943) (lf 98966650126366) (lf 30239724199943) (lf 30239724199943)) (node (lf 110514274869385) (lf 1130533258909286422) (lf 110514274869385) (lf 110514274869385)) (node (lf 137455262646450) (lf 1062939679261524004) (lf 137455262646450) (lf 137455262646450))) (node (node (lf 24740957921293) (lf 12080144436) (lf 24740957921293) (lf 24740957921293)) (node (lf 8707709976289488486564) (lf 9371756731943835041836) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 117112149942421) (lf 138001863589956) (lf 117112149942421) (lf 117112149942421)) (lf 3293449)) (node (node (lf 1204243) (lf 1144052856904466556) (lf 1204243) (lf 1204243)) (node (lf 11437260579116744491030) (lf 12080037940) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1826911) (lf 936823496263729160) (lf 1826911) (lf 1826911)) (lf 3195205)) (node (node (lf 13745439023113) (lf 117657945423896) (lf 13745439023113) (lf 13745439023113)) (node (lf 12819226783) (lf 9298122900026426048596) (lf 12819226783) (lf 12819226783)) (node (lf 7449944167) (lf 11812503588) (lf 7449944167) (lf 7449944167)) (lf 3375485))) (node (node (node (lf 11208302727) (lf 10940039198) (lf 11208302727) (lf 11208302727)) (node (lf 1333088032240467976) (lf 116558836432926) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 12249124497688531386436) (lf 16846028880) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 69826975162423) (lf 108863463161926) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 774704907479523466) (lf 13422362691) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 131403519221927) (lf 11543347244) (lf 131403519221927) (lf 131403519221927)) (node (lf 103367511432038939215151126) (lf 16845291608) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3490077)) (node (node (lf 29138736029701) (lf 6641602564839673528336) (lf 29138736029701) (lf 29138736029701)) (node (lf 1007679) (lf 123157382692916) (lf 1007679) (lf 1007679)) (node (lf 17114587295) (lf 936845488912203788) (lf 17114587295) (lf 17114587295)) (lf 3244369)) (node (node (lf 1302683) (lf 9371720694350722990108) (lf 1302683) (lf 1302683)) (node (lf 1663171) (lf 1130484879457419272) (lf 1663171) (lf 1663171)) (node (lf 13282128667113555558440) (lf 13154779204) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 1335363)))) (node (node (node (node (lf 1597573) (lf 756694357796782104) (lf 1597573) (lf 1597573)) (node (lf 999903581552459918) (lf 1134992876326453276) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 127008023044231) (lf 1130511268005314572) (lf 127008023044231) (lf 127008023044231)) (node (lf 139104127639725) (lf 130855172161606) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 110510650499207) (lf 954857689941966892) (lf 110510650499207) (lf 110510650499207)) (node (lf 11745468587) (lf 7822320299542938452008) (lf 11745468587) (lf 11745468587)) (node (lf 53331750395977) (lf 1130512369127571492) (lf 53331750395977) (lf 53331750395977)) (node (lf 14093884496544902398014) (lf 1062963868517335120) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 783705509597364358) (lf 14228676692) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 97318323159184) (lf 963865983540707374) (lf 97318323159184) (lf 97318323159184)) (node (lf 12691792317210438467608) (lf 9127526408) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 3375405)) (node (node (lf 7822122132367603810436) (lf 1143993478645465104) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 499765) (lf 1144031961552699446) (lf 499765) (lf 499765)) (node (lf 1876163) (lf 9933062164) (lf 1876163) (lf 1876163)) (lf 3539297))) (node (node (node (lf 1409392645) (lf 89620667088924) (lf 1409392645) (lf 1409392645)) (node (lf 88255274414894044026257412) (lf 6641602572536254922782) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 57729259986953) (lf 9932333076) (lf 57729259986953) (lf 57729259986953)) (node (lf 139654017663206) (lf 15838642284) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 2885787659) (lf 107214463746100) (lf 2885787659) (lf 2885787659)) (node (lf 90673421238057828838834188) (lf 7895990184446622285868) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14430134419) (lf 16845766760) (lf 14430134419) (lf 14430134419)) (lf 3285391)) (node (node (lf 114908697059465) (lf 15033172035) (lf 114908697059465) (lf 114908697059465)) (node (lf 11363716799950764785700) (lf 9371900848231422787630) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 1728715) (lf 96766150770696) (lf 1728715) (lf 1728715)) (lf 3473723)) (node (node (lf 87421443301511) (lf 9297861658262689251352) (lf 87421443301511) (lf 87421443301511)) (node (lf 1135011022027194524) (lf 14227767372) (lf 1135011022027194524) (lf 1135011022027194524)) (node (lf 7047258149) (lf 130851950936086) (lf 7047258149) (lf 7047258149)) (lf 3178869))) (node (node (node (lf 7231862348606289805445) (lf 756694358199435294) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 88859811120682653817520134) (lf 86866519310366) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 936859236700815496) (lf 16845668388) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 68727329300533) (lf 96768164167718) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 42334217805837) (lf 109955995164726) (lf 42334217805837) (lf 42334217805837)) (node (lf 8707709976289488437388) (lf 963864884029079596) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 120960574963860) (lf 1130533262130511942) (lf 120960574963860) (lf 120960574963860)) (lf 3408145)) (node (node (lf 10134659219) (lf 83572547584016) (lf 10134659219) (lf 10134659219)) (node (lf 1482921) (lf 954862082686812212) (lf 1482921) (lf 1482921)) (node (lf 6510338079) (lf 1062924286098735112) (lf 6510338079) (lf 6510338079)) (lf 3162439)) (node (node (lf 1261021641035644936) (lf 6346391615862070296604) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 21475344444) (lf 138552693194836) (lf 21475344444) (lf 21475344444)) (node (lf 7986864231) (lf 11006574628) (lf 7986864231) (lf 7986864231)) (lf 3473789))) (node (node (node (lf 13355835527) (lf 1144003926154002462) (lf 13355835527) (lf 13355835527)) (node (lf 92919941079177) (lf 9298122870339612098590) (lf 92919941079177) (lf 92919941079177)) (node (lf 7449747531) (lf 2056280) (lf 7449747531) (lf 7449747531)) (node (lf 13798700558169410289718) (lf 130853695766616) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 25839664226315) (lf 116559171977292) (lf 25839664226315) (lf 25839664226315)) (node (lf 131403384971407) (lf 8265096202707324796972) (lf 131403384971407) (lf 131403384971407)) (node (lf 122060220809366) (lf 16845291624) (lf 122060220809366) (lf 122060220809366)) (lf 3473695)) (node (node (lf 86321931657363) (lf 783705503623921680) (lf 86321931657363) (lf 86321931657363)) (node (lf 1564861) (lf 139650057355316) (lf 1564861) (lf 1564861)) (node (lf 1585320401457315920) (lf 129751902421006) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3424597)) (node (node (lf 1279055281468424212) (lf 95667980976156) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 97926681115943860034904130) (lf 138000521560072) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1925227) (lf 1441896) (lf 1925227) (lf 1925227)) (lf 810727102260609040)))) (node (node (node (node (lf 1597575) (lf 89620398653464) (lf 1597575) (lf 1597575)) (node (lf 319523) (lf 116558702215196) (lf 319523) (lf 319523)) (node (lf 8486466154191170060422) (lf 137998105378828) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 130307833233580) (lf 129756331606096) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 110511187370117) (lf 11543273516) (lf 110511187370117) (lf 110511187370117)) (node (lf 15772016811) (lf 8265096200508301541416) (lf 15772016811) (lf 15772016811)) (node (lf 123709085524113) (lf 96768163627035) (lf 123709085524113) (lf 123709085524113)) (lf 17114718399)) (node (node (lf 1187857) (lf 1144030866671910996) (lf 1187857) (lf 1187857)) (node (lf 7717969971) (lf 1144009971319881774) (lf 7717969971) (lf 7717969971)) (node (lf 1007711) (lf 9127755784) (lf 1007711) (lf 1007711)) (lf 3359023)) (node (node (lf 7822230220957885309060) (lf 1134986279256686608) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 4094074925) (lf 17046683702) (lf 4094074925) (lf 4094074925)) (node (lf 1892547) (lf 747678907909849108) (lf 1892547) (lf 1892547)) (lf 3260771))) (node (node (node (lf 4630683653) (lf 107212853313564) (lf 4630683653) (lf 4630683653)) (node (lf 6641602578041397330052) (lf 94568603549726) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 57730333745221) (lf 1130511268542185492) (lf 57730333745221) (lf 57730333745221)) (node (lf 139654017630382) (lf 966772) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 13624254603) (lf 954862087988478004) (lf 13624254603) (lf 13624254603)) (node (lf 103915728511141) (lf 810742494550982700) (lf 103915728511141) (lf 103915728511141)) (node (lf 64327403610181) (lf 1130512371275055172) (lf 64327403610181) (lf 64327403610181)) (lf 3350935)) (node (node (lf 114910844559501) (lf 16912449571) (lf 114910844559501) (lf 114910844559501)) (node (lf 12685058213) (lf 9371909855430677545006) (lf 12685058213) (lf 12685058213)) (node (lf 9224371956932425629850) (lf 882780299661443080) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3375425)) (node (node (lf 118208171532423) (lf 95667712540696) (lf 118208171532423) (lf 118208171532423)) (node (lf 516127) (lf 1135024762163740748) (lf 516127) (lf 516127)) (node (lf 7852564549) (lf 792724803948953622) (lf 7852564549) (lf 7852564549)) (lf 3342709))) (node (node (node (lf 4764803079) (lf 810734798842003486) (lf 4764803079) (lf 4764803079)) (node (lf 8486285992611741450374) (lf 1134993975837900830) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 630859) (lf 1441915) (lf 630859) (lf 630859)) (node (lf 13724936101522781798452) (lf 91266445148198) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 95117487743115) (lf 117660831105078) (lf 95117487743115) (lf 95117487743115)) (node (lf 61026049810447) (lf 900814488574951468) (lf 61026049810447) (lf 61026049810447)) (node (lf 48934106587159) (lf 138002668650576) (lf 48934106587159) (lf 48934106587159)) (lf 3277077)) (node (node (lf 14161207443) (lf 7822122127965194256400) (lf 14161207443) (lf 14161207443)) (node (lf 516157) (lf 1135006070465986612) (lf 516157) (lf 516157)) (node (lf 1040479) (lf 91268860657676) (lf 1040479) (lf 1040479)) (lf 3391821)) (node (node (lf 10268893333) (lf 8264898035527627112476) (lf 10268893333) (lf 10268893333)) (node (lf 2621502) (lf 9371954913417183887446) (lf 2621502) (lf 2621502)) (node (lf 6912794663) (lf 11006820388) (lf 6912794663) (lf 6912794663)) (lf 3383707))) (node (node (node (lf 7305658333200028598407) (lf 92369915920424) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11879653541) (lf 9371954882630858309662) (lf 11879653541) (lf 11879653541)) (node (lf 7449698375) (lf 16846258284) (lf 7449698375) (lf 7449698375)) (node (lf 2072827) (lf 936856481612562500) (lf 2072827) (lf 2072827))) (node (node (lf 2080497675) (lf 117658683621452) (lf 2080497675) (lf 2080497675)) (node (lf 8781505959783715651750) (lf 117659287601196) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 53332287348821) (lf 138004682162286) (lf 53332287348821) (lf 53332287348821)) (lf 3195173)) (node (node (lf 117108525670547) (lf 95667175669776) (lf 117108525670547) (lf 117108525670547)) (node (lf 2056381) (lf 117653516156982) (lf 2056381) (lf 2056381)) (node (lf 15101321425) (lf 82473304375316) (lf 15101321425) (lf 15101321425)) (lf 3178841)) (node (node (lf 846763051944411276) (lf 7896017197248293535772) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 117111478853765) (lf 85221278679048) (lf 117111478853765) (lf 117111478853765)) (node (lf 15906726091) (lf 1441910) (lf 15906726091) (lf 15906726091)) (lf 107212048007184))))) (node (node (node (node (node (lf 548869) (lf 1008895936393117712) (lf 548869) (lf 548869)) (node (lf 10551816850382935736334) (lf 1008892084880850972) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 8412670170696942895236) (lf 1130534357481406472) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 68726792478797) (lf 129755526299716) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 40134926082057) (lf 11274838056) (lf 40134926082057) (lf 40134926082057)) (node (lf 1400875) (lf 8264916056523206393896) (lf 1400875) (lf 1400875)) (node (lf 12322920488879407054862) (lf 966683) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 14020088513050675347516) (lf 936857580050448454) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 87420906365063) (lf 1597516) (lf 87420906365063) (lf 87420906365063)) (node (lf 97318524526761) (lf 139649520484396) (lf 97318524526761) (lf 97318524526761)) (node (lf 48934106505241) (lf 8707538817509052563464) (lf 48934106505241) (lf 48934106505241)) (lf 3162407)) (node (node (lf 99516071190661) (lf 98965710602256) (lf 99516071190661) (lf 99516071190661)) (node (lf 1466539) (lf 963886874261880886) (lf 1466539) (lf 1466539)) (node (lf 827459) (lf 11812372500) (lf 827459) (lf 827459)) (lf 3490139))) (node (node (node (lf 1597587) (lf 13087473688) (lf 1597587) (lf 1597587)) (node (lf 1400995) (lf 123155772080156) (lf 1400995) (lf 1400995)) (node (lf 57729259987013) (lf 138000521609230) (lf 57729259987013) (lf 57729259987013)) (node (lf 8523735147) (lf 15972810840) (lf 8523735147) (lf 8523735147))) (node (node (lf 6198790635083801870468) (lf 1008901984982138926) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 59926403964941) (lf 9298167911833444024360) (lf 59926403964941) (lf 59926403964941)) (node (lf 1728595) (lf 137999850209318) (lf 1728595) (lf 1728595)) (lf 2072801)) (node (node (lf 1225023080250851340) (lf 1135024764781297750) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 1482805) (lf 11677564974) (lf 1482805) (lf 1482805)) (node (lf 1810635) (lf 738665113464373256) (lf 1810635) (lf 1810635)) (lf 3424565)) (node (node (lf 47830836387863) (lf 117657408552976) (lf 47830836387863) (lf 47830836387863)) (node (lf 8389107741) (lf 116561655005256) (lf 8389107741) (lf 8389107741)) (node (lf 1990851) (lf 11812388886) (lf 1990851) (lf 1990851)) (lf 3309929))) (node (node (node (lf 13221568645) (lf 10469269532) (lf 13221568645) (lf 13221568645)) (node (lf 1368103) (lf 810734799445983262) (lf 1368103) (lf 1368103)) (node (lf 57729796874249) (lf 16845553686) (lf 57729796874249) (lf 57729796874249)) (node (lf 7986896947) (lf 96768029818916) (lf 7986896947) (lf 7986896947))) (node (node (lf 15944059559947) (lf 1008913530995081268) (lf 15944059559947) (lf 15944059559947)) (node (lf 130304812884133) (lf 8264952087519248678956) (lf 130304812884133) (lf 130304812884133)) (node (lf 12544182333624451366932) (lf 1130533261996294212) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 3547567)) (node (node (lf 936845489248256140) (lf 17046683715) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 65424633258023) (lf 9372080992216517935150) (lf 65424633258023) (lf 65424633258023)) (node (lf 14832803997) (lf 891787499989942280) (lf 14832803997) (lf 14832803997)) (lf 3522881)) (node (node (lf 963857191877664902) (lf 10201169944) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 4228243487) (lf 1144052852273938508) (lf 4228243487) (lf 4228243487)) (node (lf 15369543845) (lf 96767090540566) (lf 15369543845) (lf 15369543845)) (lf 3449251))) (node (node (node (lf 4765048839) (lf 963859941058854942) (lf 4765048839) (lf 4765048839)) (node (lf 57727112241189) (lf 10603823134) (lf 57727112241189) (lf 57727112241189)) (node (lf 44535388872717) (lf 13288824902) (lf 44535388872717) (lf 44535388872717)) (node (lf 69826975260727) (lf 107763951403076) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 95118293049477) (lf 139648916504630) (lf 95118293049477) (lf 95118293049477)) (node (lf 97318524510375) (lf 954857684640301100) (lf 97318524510375) (lf 97318524510375)) (node (lf 65426781003799) (lf 138004547862616) (lf 65426781003799) (lf 65426781003799)) (lf 3391773)) (node (node (lf 15944596496389) (lf 86871082516496) (lf 15944596496389) (lf 15944596496389)) (node (lf 516147) (lf 117659824472116) (lf 516147) (lf 516147)) (node (lf 15101321375) (lf 129751768203276) (lf 15101321375) (lf 15101321375)) (lf 3359055)) (node (node (lf 253979) (lf 7895981168451274506268) (lf 253979) (lf 253979)) (node (lf 680003) (lf 139653010145376) (lf 680003) (lf 680003)) (node (lf 57731139051561) (lf 11140923430) (lf 57731139051561) (lf 57731139051561)) (lf 3539327)))) (node (node (node (node (lf 1138821) (lf 1144003925214478352) (lf 1138821) (lf 1138821)) (node (lf 855771350710796430) (lf 109961632350236) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 98531217821732469624815622) (lf 16845471756) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 59930162339885) (lf 114362497499206) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 79791760605869320014209030) (lf 810742501865848876) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 3154468875) (lf 7379508369780556333096) (lf 3154468875) (lf 3154468875)) (node (lf 5436448785) (lf 1130494776941264932) (lf 5436448785) (lf 5436448785)) (node (lf 1139548160517701820) (lf 1062958370959196230) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 96217938911367) (lf 1008922877850550356) (lf 96217938911367) (lf 96217938911367)) (node (lf 97318457409704) (lf 98967723868206) (lf 97318457409704) (lf 97318457409704)) (node (lf 53332287234073) (lf 107761266884616) (lf 53332287234073) (lf 53332287234073)) (lf 3375401)) (node (node (lf 117108525670533) (lf 954842291477331984) (lf 117108525670533) (lf 117108525670533)) (node (lf 2056347) (lf 1144030862041055286) (lf 2056347) (lf 2056347)) (node (lf 1892581) (lf 9932963860) (lf 1892581) (lf 1892581)) (lf 3408225))) (node (node (node (lf 1409359877) (lf 774708756574732316) (lf 1409359877) (lf 1409359877)) (node (lf 55528894308389) (lf 7379454321087469649950) (lf 55528894308389) (lf 55528894308389)) (node (lf 44535120453641) (lf 1130533258372415502) (lf 44535120453641) (lf 44535120453641)) (node (lf 8523735087) (lf 15972810856) (lf 8523735087) (lf 8523735087))) (node (node (lf 7379454317793767399558) (lf 13087653934) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 11068532865973856059428) (lf 783720896786710572) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 14430150867) (lf 138001864065092) (lf 14430150867) (lf 14430150867)) (lf 3195139)) (node (node (lf 97316511015053) (lf 1144031966183538774) (lf 97316511015053) (lf 97316511015053)) (node (lf 64325524299813) (lf 8265096203806836424750) (lf 64325524299813) (lf 64325524299813)) (node (lf 1827019) (lf 747672312719130632) (lf 1827019) (lf 1827019)) (lf 3424567)) (node (node (lf 84023517546404981246148614) (lf 139647641436176) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12684992669) (lf 138551887888456) (lf 12684992669) (lf 12684992669)) (node (lf 7315726437) (lf 10067050518) (lf 7315726437) (lf 7315726437)) (lf 3285391))) (node (node (node (lf 11074183301) (lf 1135014318951071772) (lf 11074183301) (lf 11074183301)) (node (lf 56628540203047) (lf 9297969747952281223198) (lf 56628540203047) (lf 56628540203047)) (node (lf 114912455614601) (lf 137998776565782) (lf 114912455614601) (lf 114912455614601)) (node (lf 68727329415221) (lf 90167738957860) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 42333143965709) (lf 1135006073083625524) (lf 42333143965709) (lf 42333143965709)) (node (lf 8707655931444491223180) (lf 900814488306368556) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 121510330671253) (lf 1130517868967493702) (lf 121510330671253) (lf 121510330671253)) (lf 3326217)) (node (node (lf 1543675923) (lf 5756068777307456864272) (lf 1543675923) (lf 1543675923)) (node (lf 11437512784544503578646) (lf 1135006070465806388) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6510338135) (lf 8707800026287440527368) (lf 6510338135) (lf 6510338135)) (lf 3227973)) (node (node (lf 48929945346069) (lf 123155503644696) (lf 48929945346069) (lf 48929945346069)) (node (lf 17114325167) (lf 9371909876321398472788) (lf 17114325167) (lf 17114325167)) (node (lf 7986815079) (lf 107763145932836) (lf 7986815079) (lf 7986815079)) (lf 3391869))) (node (node (node (lf 13355786375) (lf 10603749406) (lf 13355786375) (lf 13355786375)) (node (lf 1333122667058085924) (lf 9371900839435329765406) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 12248998395249496195084) (lf 720923) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 69826975031351) (lf 108863463276614) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 774704907278172292) (lf 13423370312) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 105015240155279) (lf 1135001672419475500) (lf 105015240155279) (lf 105015240155279)) (node (lf 118211661586583) (lf 138004547862632) (lf 118211661586583) (lf 118211661586583)) (lf 3359007)) (node (node (lf 46732801155093) (lf 774698304369164304) (lf 46732801155093) (lf 46732801155093)) (node (lf 417835) (lf 9298167918430513791028) (lf 417835) (lf 417835)) (node (lf 1144037465621446814) (lf 936825694213242892) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 3293523)) (node (node (lf 1269907) (lf 783712102170083356) (lf 1269907) (lf 1269907)) (node (lf 1728707) (lf 16845438984) (lf 1728707) (lf 1728707)) (node (lf 13282128667113555558440) (lf 13288996934) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 878285499884830736)))) (node (node (node (node (lf 1138823) (lf 774708756306296856) (lf 1138823) (lf 1138823)) (node (lf 8191210140077751713934) (lf 1144000075715411996) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1035945575462789314) (lf 1130512367516958732) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 139104127590573) (lf 13288521798) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 110511187370119) (lf 963864889196724268) (lf 110511187370119) (lf 110511187370119)) (node (lf 11611234443) (lf 109962437656616) (lf 11611234443) (lf 11611234443)) (node (lf 44535388905489) (lf 137999715860516) (lf 44535388905489) (lf 44535388905489)) (node (lf 14093884496544365527102) (lf 129749620686936) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 783713206245908618) (lf 1135023665269669972) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 1466419) (lf 1008901980485500974) (lf 1466419) (lf 1466419)) (node (lf 12691792317210304249880) (lf 9127657480) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 3391789)) (node (node (lf 7822230220957885309074) (lf 109960827043856) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 499757) (lf 15033172022) (lf 499757) (lf 499757)) (node (lf 1876131) (lf 9933078548) (lf 1876131) (lf 1876131)) (lf 3162467))) (node (node (node (lf 2483134469) (lf 107212853133340) (lf 2483134469) (lf 2483134469)) (node (lf 95119098552453) (lf 774706000950558750) (lf 95119098552453) (lf 95119098552453)) (node (lf 48933703852101) (lf 16845537300) (lf 48933703852101) (lf 48933703852101)) (node (lf 1144045712696983726) (lf 15838658668) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 80396297311661228071944203) (lf 900818886352986164) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 11068532865973856010252) (lf 8264925065921484406828) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 8929188018558074372242) (lf 138004548419692) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 3293443)) (node (node (lf 114910844559503) (lf 15033983072) (lf 114910844559503) (lf 114910844559503)) (node (lf 11363716799950764785684) (lf 8265105211006091182126) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 2056403) (lf 96766150901768) (lf 2056403) (lf 2056403)) (lf 3506491)) (node (node (lf 118208171548823) (lf 86871619387416) (lf 118208171548823) (lf 118208171548823)) (node (lf 1564735) (lf 1144030862041055308) (lf 1564735) (lf 1564735)) (node (lf 7852630117) (lf 10067279894) (lf 7852630117) (lf 7852630117)) (lf 3195253))) (node (node (node (lf 1105927) (lf 774708756708950046) (lf 1105927) (lf 1105927)) (node (lf 96218610196615) (lf 963857187447685150) (lf 96218610196615) (lf 96218610196615)) (node (lf 110514207752328) (lf 16845684774) (lf 110514207752328) (lf 110514207752328)) (node (lf 68727329169461) (lf 96768164266022) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 81000833945388945089052676) (lf 116559171977270) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1433647) (lf 11543167020) (lf 1433647) (lf 1433647)) (node (lf 117112082825364) (lf 138001997791302) (lf 117112082825364) (lf 117112082825364)) (lf 3457297)) (node (node (lf 12013707411) (lf 5829873768000938803216) (lf 12013707411) (lf 12013707411)) (node (lf 1482905) (lf 963869282075770932) (lf 1482905) (lf 1482905)) (node (lf 778327) (lf 74774576168968) (lf 778327) (lf 778327)) (lf 3211591)) (node (node (lf 1261056275853262868) (lf 711654506655629340) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 21475344444) (lf 139652204838996) (lf 21475344444) (lf 21475344444)) (node (lf 7449927719) (lf 11006705700) (lf 7449927719) (lf 7449927719)) (lf 3506557))) (node (node (node (lf 11208417415) (lf 1144001175226966046) (lf 11208417415) (lf 11208417415)) (node (lf 11879653543) (lf 9371909846634584522782) (lf 11879653543) (lf 11879653543)) (node (lf 7449747527) (lf 1269864) (lf 7449747527) (lf 7449747527)) (node (lf 1024123) (lf 11812126808) (lf 1024123) (lf 1024123))) (node (node (lf 25840603766799) (lf 116553870311491) (lf 25840603766799) (lf 25840603766799)) (node (lf 105015105872015) (lf 116559775957036) (lf 105015105872015) (lf 105015105872015)) (node (lf 118211594469526) (lf 1130534364192292972) (lf 118211594469526) (lf 118211594469526)) (lf 3490079)) (node (node (lf 99516071190675) (lf 783705505100316688) (lf 99516071190675) (lf 99516071190675)) (node (lf 1548467) (lf 9372080995515052818484) (lf 1548467) (lf 1548467)) (node (lf 193520556818520) (lf 130851414065166) (lf 193520556818520) (lf 193520556818520)) (lf 3359063)) (node (node (lf 1279055281468424204) (lf 9371729701549977747484) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 97926681079912863791333380) (lf 1130511267736879112) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7449976939) (lf 15839133804) (lf 7449976939) (lf 7449976939)) (lf 878300893047848976)))) (node (node (node (node (lf 1204363) (lf 89620398833688) (lf 1204363) (lf 1204363)) (node (lf 352291) (lf 9371900838335818137628) (lf 352291) (lf 352291)) (node (lf 1035945575395639430) (lf 1130533258238197772) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 138554371817644) (lf 130855843250256) (lf 138554371817644) (lf 138554371817644))) (node (node (lf 92919001391241) (lf 1135001675037114412) (lf 92919001391241) (lf 92919001391241)) (node (lf 8633859947400709554314) (lf 116559507521576) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 15034097864) (lf 138000521805862) (lf 15034097864) (lf 15034097864)) (lf 1148555359906676926)) (node (node (lf 9346855575561) (lf 1008923970718318627) (lf 9346855575561) (lf 9346855575561)) (node (lf 92487031301390908245950482) (lf 109962840309806) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 680011) (lf 9127772168) (lf 680011) (lf 680011)) (lf 3457327)) (node (node (lf 1237015) (lf 1143993478645645328) (lf 1237015) (lf 1237015)) (node (lf 4094074909) (lf 1144052852273938486) (lf 4094074909) (lf 4094074909)) (node (lf 1892515) (lf 8781397857995132813332) (lf 1892515) (lf 1892515)) (lf 3309923))) (node (node (node (lf 4630814725) (lf 954852741669879836) (lf 4630814725) (lf 4630814725)) (node (lf 8412526040113757855906) (lf 9297933719155262193694) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 48933166948361) (lf 1130512368053829652) (lf 48933166948361) (lf 48933166948361)) (node (lf 1144045712696983726) (lf 792724804888477732) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 11476787339) (lf 954870335466537012) (lf 11476787339) (lf 11476787339)) (node (lf 97318390243469) (lf 7379508371979579588652) (lf 97318390243469) (lf 97318390243469)) (node (lf 48933972254741) (lf 1130517868833275972) (lf 48933972254741) (lf 48933972254741)) (lf 3416479)) (node (node (lf 114910844559497) (lf 16912769148) (lf 114910844559497) (lf 114910844559497)) (node (lf 12685058197) (lf 123156980039726) (lf 12685058197) (lf 12685058197)) (node (lf 15101305045) (lf 882780300735184904) (lf 15101305045) (lf 15101305045)) (lf 3408193)) (node (node (lf 711652314142883974) (lf 98966247473176) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 1040447) (lf 1144031961552699468) (lf 1040447) (lf 1040447)) (node (lf 7852564517) (lf 747680007421476886) (lf 7852564517) (lf 7852564517)) (lf 3211639))) (node (node (node (lf 1543626759) (lf 89620801306654) (lf 1543626759) (lf 1543626759)) (node (lf 1035920284480454790) (lf 1144001175226859550) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 5167996939) (lf 2056368) (lf 5167996939) (lf 5167996939)) (node (lf 13724936101522781667380) (lf 1071947978161979430) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 95118293049483) (lf 1335350) (lf 95118293049483) (lf 95118293049483)) (node (lf 61026049777679) (lf 7822320301741961707564) (lf 61026049777679) (lf 61026049777679)) (node (lf 65426915254343) (lf 114359612014672) (lf 65426915254343) (lf 65426915254343)) (lf 3277079)) (node (node (lf 7748434236364146507923) (lf 85771570872336) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 499763) (lf 1144013269854945332) (lf 499763) (lf 499763)) (node (lf 778271) (lf 11812306956) (lf 778271) (lf 778271)) (lf 3440973)) (node (node (lf 10268893321) (lf 92369446043676) (lf 10268893321) (lf 10268893321)) (node (lf 2621500) (lf 138552827412566) (lf 2621500) (lf 2621500)) (node (lf 16040911047) (lf 11812519974) (lf 16040911047) (lf 16040911047)) (lf 3408255))) (node (node (node (lf 1122313) (lf 900812289283219496) (lf 1122313) (lf 1122313)) (node (lf 97318121808009) (lf 138549069316126) (lf 97318121808009) (lf 97318121808009)) (node (lf 7449698319) (lf 15972810779) (lf 7449698319) (lf 7449698319)) (node (lf 2089211) (lf 107759119564868) (lf 2089211) (lf 2089211))) (node (node (lf 2080497671) (lf 117660831105100) (lf 2080497671) (lf 2080497671)) (node (lf 8781442908838841073806) (lf 9371909854331165917228) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 48934106603593) (lf 81372987424776) (lf 48934106603593) (lf 48934106603593)) (lf 3227941)) (node (node (lf 117110136283283) (lf 9297942718657935556624) (lf 117110136283283) (lf 117110136283283)) (node (lf 1564851) (lf 123151745384502) (lf 1564851) (lf 1564851)) (node (lf 15101305041) (lf 792716007721582612) (lf 15101305041) (lf 15101305041)) (lf 3211609)) (node (node (lf 990878240020267148) (lf 98966515908636) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 125907571875973) (lf 137997836812296) (lf 125907571875973) (lf 125907571875973)) (node (lf 16040943819) (lf 108864805060676) (lf 16040943819) (lf 16040943819)) (lf 954852740864573456))))) (node (node (node (node (node (lf 548871) (lf 10939924496) (lf 548871) (lf 548871)) (node (lf 10551960982613777399830) (lf 10469425180) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1026937276495052932) (lf 137997837041672) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 68726792478765) (lf 130855037943876) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 79791760533807327459983364) (lf 1134999476013858856) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 3154485291) (lf 94569274638376) (lf 3154485291) (lf 3154485291)) (node (lf 1712209) (lf 1269878) (lf 1712209) (lf 1712209)) (node (lf 1711436586065756220) (lf 936857581124190278) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 96216999387271) (lf 139648916504652) (lf 96216999387271) (lf 96216999387271)) (node (lf 97318524526737) (lf 9372080991117006307372) (lf 97318524526737) (lf 97318524526737)) (node (lf 53332287332425) (lf 90169080578056) (lf 53332287332425) (lf 53332287332425)) (lf 3211559)) (node (node (lf 117108257235077) (lf 9297969740255699828752) (lf 117108257235077) (lf 117108257235077)) (node (lf 2056371) (lf 1008922871206674486) (lf 2056371) (lf 2056371)) (node (lf 843843) (lf 107762072190996) (lf 843843) (lf 843843)) (lf 3539291))) (node (node (node (lf 7158066364012550996100) (lf 1134996726496591896) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1466531) (lf 9371954881531346681884) (lf 1466531) (lf 1466531)) (node (lf 40136939708425) (lf 1130511268139532302) (lf 40136939708425) (lf 40136939708425)) (node (lf 69826438324271) (lf 950360) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 7379382255801213173892) (lf 11677319203) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 33538124849165) (lf 9371954888128416448552) (lf 33538124849165) (lf 33538124849165)) (node (lf 5839167571) (lf 1130533259983028262) (lf 5839167571) (lf 5839167571)) (lf 17047716064)) (node (node (lf 1225023080250851336) (lf 1135024766928781398) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 29140480991253) (lf 1135002771931103278) (lf 29140480991253) (lf 29140480991253)) (node (lf 2056413) (lf 792724803009429512) (lf 2056413) (lf 2056413)) (lf 3522869)) (node (node (lf 47832447000599) (lf 123154966773776) (lf 47832447000599) (lf 47832447000599)) (node (lf 12685058221) (lf 8265105225299742343240) (lf 12685058221) (lf 12685058221)) (node (lf 1990819) (lf 107762206408726) (lf 1990819) (lf 1990819)) (lf 3342697))) (node (node (node (lf 10000375941) (lf 10940022812) (lf 10000375941) (lf 10000375941)) (node (lf 30239724216359) (lf 7822230222052832739358) (lf 30239724216359) (lf 30239724216359)) (node (lf 57730333745161) (lf 1130511268676403222) (lf 57730333745161) (lf 57730333745161)) (node (lf 111830139851395719213236274) (lf 96768029949988) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 24740957888523) (lf 12080021539) (lf 24740957888523) (lf 24740957888523)) (node (lf 130303739076749) (lf 98967589650476) (lf 130303739076749) (lf 130303739076749)) (node (lf 12544308436063486623764) (lf 1130534361507938372) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 3178761)) (node (node (lf 936845489248256136) (lf 17047249022) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 65424633258007) (lf 98961147215924) (lf 65424633258007) (lf 65424633258007)) (node (lf 16980353181) (lf 8707754990291166740488) (lf 16980353181) (lf 16980353181)) (lf 3547567)) (node (node (lf 963857191810515078) (lf 1143997876692156440) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 8523341871) (lf 8265105231896812109908) (lf 8523341871) (lf 8523341871)) (node (lf 129757741613220) (lf 1062931983217033238) (lf 129757741613220) (lf 129757741613220)) (lf 3187075))) (node (node (node (lf 9597689991) (lf 963857187447791646) (lf 9597689991) (lf 9597689991)) (node (lf 57727112241161) (lf 1134993975838081054) (lf 57727112241161) (lf 57727112241161)) (node (lf 59928820162573) (lf 13288562758) (lf 59928820162573) (lf 59928820162573)) (node (lf 65428660084791) (lf 107763951534148) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 702640716170477700) (lf 139651063988278) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 105015240155303) (lf 963864884029259820) (lf 105015240155303) (lf 105015240155303)) (node (lf 65426780905495) (lf 138004682096728) (lf 65426780905495) (lf 65426780905495)) (lf 3440925)) (node (node (lf 29139004497941) (lf 7379454313390888255504) (lf 29139004497941) (lf 29139004497941)) (node (lf 516139) (lf 9298122882434240004148) (lf 516139) (lf 516139)) (node (lf 17114587351) (lf 130851279847436) (lf 17114587351) (lf 17114587351)) (lf 3457359)) (node (node (lf 221195) (lf 8264916049926136627228) (lf 221195) (lf 221195)) (node (lf 1614019) (lf 139654889193596) (lf 1614019) (lf 1614019)) (node (lf 1621353597059760200) (lf 130853024677926) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 98966985793588)))) (node (node (node (node (lf 1204357) (lf 734172511369134104) (lf 1204357) (lf 1204357)) (node (lf 999886538786652302) (lf 1008892084881031196) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 127008023060679) (lf 1130494775330652172) (lf 127008023060679) (lf 127008023060679)) (node (lf 68726792233005) (lf 13288276038) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 79791760605869320014209028) (lf 94568939175980) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 7181033515) (lf 98967321215016) (lf 7181033515) (lf 7181033515)) (node (lf 6510223433) (lf 1130511269615927332) (lf 6510223433) (lf 6510223433)) (node (lf 2089087) (lf 114356189331536) (lf 2089087) (lf 2089087))) (node (node (lf 6420178585566483398790) (lf 14228414548) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 97318457409680) (lf 95662612332590) (lf 97318457409680) (lf 97318457409680)) (node (lf 12691792317210438565960) (lf 108860778528776) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 3457321)) (node (node (lf 117110136348821) (lf 9664118800) (lf 117110136348821) (lf 117110136348821)) (node (lf 9224227824150015983770) (lf 1008923970718318646) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1925349) (lf 129752305074196) (lf 1925349) (lf 1925349)) (lf 3490145))) (node (node (node (lf 2483101701) (lf 878297595318222876) (lf 2483101701) (lf 2483101701)) (node (lf 88255274378863047984037892) (lf 756691603917439006) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 57730333745223) (lf 137998239694862) (lf 57730333745223) (lf 57730333745223)) (node (lf 140203773485231) (lf 966760) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 7379454317793767399556) (lf 1135002774548742190) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 11068532857727317475340) (lf 783720898263105580) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14295916691) (lf 138001998282822) (lf 14295916691) (lf 14295916691)) (lf 3219847)) (node (node (lf 114908697059469) (lf 15033172003) (lf 114908697059469) (lf 114908697059469)) (node (lf 64324987297813) (lf 116559910174766) (lf 64324987297813) (lf 64324987297813)) (node (lf 2056415) (lf 882802293115224072) (lf 2056415) (lf 2056415)) (lf 3359035)) (node (node (lf 87421443301523) (lf 9372080975723843518480) (lf 87421443301523) (lf 87421443301523)) (node (lf 16980091053) (lf 139651399532616) (lf 16980091053) (lf 16980091053)) (node (lf 7852597349) (lf 10067181590) (lf 7852597349) (lf 7852597349)) (lf 3482023))) (node (node (node (lf 13221666949) (lf 1144003926019784732) (lf 13221666949) (lf 13221666949)) (node (lf 88858040197222780681601030) (lf 9371756724247253647390) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 114912455598217) (lf 137998776582166) (lf 114912455598217) (lf 114912455598217)) (node (lf 64329148440629) (lf 882802295128490022) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 42334217707533) (lf 1144013269854871604) (lf 42334217707533) (lf 42334217707533)) (node (lf 8707709976289488486540) (lf 94563100704812) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 120960574963908) (lf 138001997561926) (lf 120960574963908) (lf 120960574963908)) (lf 3490059)) (node (node (lf 3422724115) (lf 6641512492847125954576) (lf 3422724115) (lf 3422724115)) (node (lf 11437512780695877238806) (lf 1144013269854765108) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 794719) (lf 74773770731528) (lf 794719) (lf 794719)) (lf 3260741)) (node (node (lf 48929945346057) (lf 138548666662936) (lf 48929945346057) (lf 48929945346057)) (node (lf 17114325151) (lf 123159530176596) (lf 17114325151) (lf 17114325151)) (node (lf 7047274567) (lf 108862657576996) (lf 7047274567) (lf 7047274567)) (lf 3416479))) (node (node (node (lf 10134610055) (lf 13087522846) (lf 10134610055) (lf 10134610055)) (node (lf 97318121824421) (lf 8265105202209998159902) (lf 97318121824421) (lf 97318121824421)) (node (lf 12249124497688531386380) (lf 1269848) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 65427854778423) (lf 114361021169744) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 774704907479523460) (lf 1144024267454660680) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 131404458762415) (lf 1144008871808434220) (lf 131404458762415) (lf 131404458762415)) (node (lf 122060220809414) (lf 138004682096744) (lf 122060220809414) (lf 122060220809414)) (lf 3408159)) (node (node (lf 46732801187861) (lf 7822194185559232315408) (lf 46732801187861) (lf 46732801187861)) (node (lf 352283) (lf 9371954894725486215220) (lf 352283) (lf 352283)) (node (lf 1843297) (lf 90169483231246) (lf 1843297) (lf 1843297)) (lf 3342675)) (node (node (lf 1269899) (lf 7895990175650529263644) (lf 1269899) (lf 1269899)) (node (lf 1613893) (lf 1130493675550572552) (lf 1613893) (lf 1613893)) (node (lf 1621353597059530792) (lf 13960085584) (lf 1621353597059530792) (lf 1621353597059530792)) (lf 734172510832263184)))) (node (node (node (node (lf 1204359) (lf 878297595049787416) (lf 1204359) (lf 1204359)) (node (lf 1335331) (lf 7896161312436369653788) (lf 1335331) (lf 1335331)) (node (lf 963880284776317062) (lf 85221547114508) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 138554371817700) (lf 13959364688) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 84122371432581) (lf 1008900885470511148) (lf 84122371432581) (lf 84122371432581)) (node (lf 15772000427) (lf 9298059825442386935848) (lf 15772000427) (lf 15772000427)) (node (lf 53331750395921) (lf 137999716089892) (lf 53331750395921) (lf 53331750395921)) (node (lf 115457101795695841518534718) (lf 1071986461069115480) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 783713206245908614) (lf 1135023667417153620) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 3691421747) (lf 11677384750) (lf 3691421747) (lf 3691421747)) (node (lf 778323) (lf 129751499767816) (lf 778323) (lf 778323)) (lf 3457325)) (node (node (lf 7822230218758660702340) (lf 954842291477512208) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 499741) (lf 1144037459110920246) (lf 499741) (lf 499741)) (node (lf 1925351) (lf 792724803814735892) (lf 1925351) (lf 1925351)) (lf 3195235))) (node (node (node (lf 4630618117) (lf 900827138327379996) (lf 4630618117) (lf 4630618117)) (node (lf 99517413499013) (lf 774706002426953758) (lf 99517413499013) (lf 99517413499013)) (node (lf 57729796874309) (lf 1130493676355878932) (lf 57729796874309) (lf 57729796874309)) (node (lf 131407344877742) (lf 15972860014) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 9597722763) (lf 98966985867316) (lf 9597722763) (lf 9597722763)) (node (lf 97318390292645) (lf 95669054717996) (lf 97318390292645) (lf 97318390292645)) (node (lf 1744981) (lf 16845766772) (lf 1744981) (lf 1744981)) (lf 3318163)) (node (node (lf 97316510998665) (lf 1135030262339436640) (lf 97316510998665) (lf 97316510998665)) (node (lf 12148170917) (lf 117659421818926) (lf 12148170917) (lf 12148170917)) (node (lf 1728667) (lf 7305793433487435923464) (lf 1728667) (lf 1728667)) (lf 3522875)) (node (node (lf 118207768879239) (lf 7379454317788934766616) (lf 118207768879239) (lf 118207768879239)) (node (lf 516151) (lf 1008923970718318668) (lf 516151) (lf 516151)) (node (lf 7315693637) (lf 10067296278) (lf 7315693637) (lf 7315693637)) (lf 3277173))) (node (node (node (lf 1006706695) (lf 783715955963707422) (lf 1006706695) (lf 1006706695)) (node (lf 783718705347707014) (lf 1008893184392478750) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 114362699792520) (lf 1441819) (lf 114362699792520) (lf 114362699792520)) (node (lf 64328208916533) (lf 96768164282406) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 81000834017446539126980612) (lf 116561319460918) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 25841409253391) (lf 1135001672419295276) (lf 25841409253391) (lf 25841409253391)) (node (lf 120960574849172) (lf 138001997807686) (lf 120960574849172) (lf 120960574849172)) (lf 3490065)) (node (node (lf 14161191059) (lf 6641530507245635469328) (lf 14161191059) (lf 14161191059)) (node (lf 1384601) (lf 1008905279020564532) (lf 1384601) (lf 1384601)) (node (lf 8523604055) (lf 78074720927756) (lf 8523604055) (lf 8523604055)) (lf 3260743)) (node (node (lf 1261056275853246472) (lf 711654508132024348) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 21475344444) (lf 9372081013107238862932) (lf 21475344444) (lf 21475344444)) (node (lf 7986798663) (lf 129753378816036) (lf 7986798663) (lf 7986798663)) (lf 3539325))) (node (node (node (lf 13355901063) (lf 1144021518340046878) (lf 13355901063) (lf 13355901063)) (node (lf 97318121824393) (lf 123155906297886) (lf 97318121824393) (lf 97318121824393)) (node (lf 5436399631) (lf 2056296) (lf 5436399631) (lf 5436399631)) (node (lf 1040507) (lf 891820484265033796) (lf 1040507) (lf 1040507))) (node (node (lf 2080514063) (lf 116561319460940) (lf 2080514063) (lf 2080514063)) (node (lf 131403384938639) (lf 9371900847131911159852) (lf 131403384938639) (lf 131403384938639)) (node (lf 122060220711062) (lf 138004547928172) (lf 122060220711062) (lf 122060220711062)) (lf 3522847)) (node (node (lf 117108257235091) (lf 7822203192758487072784) (lf 117108257235091) (lf 117108257235091)) (node (lf 1548459) (lf 13422362678) (lf 1548459) (lf 1548459)) (node (lf 193520556818512) (lf 9530425358) (lf 193520556818512) (lf 193520556818512)) (lf 3424599)) (node (node (lf 10478020865789331144716) (lf 810733698457960476) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 97926681115941660810297348) (lf 1130512367248523272) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315742763) (lf 15973351534) (lf 7315742763) (lf 7315742763)) (lf 89619861782544)))) (node (node (node (node (lf 1335435) (lf 954852741401444376) (lf 1335435) (lf 1335435)) (node (lf 417827) (lf 8265105201110486532124) (lf 417827) (lf 417827)) (node (lf 1646665) (lf 137998105477132) (lf 1646665) (lf 1646665)) (node (lf 1135037413930598572) (lf 13959610448) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 110511187435657) (lf 1144008874291871788) (lf 110511187435657) (lf 110511187435657)) (node (lf 1417261) (lf 8265105207707556298792) (lf 1417261) (lf 1417261)) (node (lf 14027391120) (lf 1130511269750145062) (lf 14027391120) (lf 14027391120)) (lf 2089213)) (node (node (lf 44531361898505) (lf 14362632278) (lf 44531361898505) (lf 44531361898505)) (node (lf 12148170899) (lf 954858784151928878) (lf 12148170899) (lf 12148170899)) (node (lf 12765696389844098957338) (lf 792723703497785352) (lf 12765696389844098957338) (lf 12765696389844098957338)) (lf 3522863)) (node (node (lf 17044108140563) (lf 116557896908816) (lf 17044108140563) (lf 17044108140563)) (node (lf 8389107765) (lf 13422395464) (lf 8389107765) (lf 8389107765)) (node (lf 1990891) (lf 747678909788897300) (lf 1990891) (lf 1990891)) (lf 3342691))) (node (node (node (lf 9463472261) (lf 954870333855924252) (lf 9463472261) (lf 9463472261)) (node (lf 8412490009117514285188) (lf 8264925058224903012382) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 57729259970569) (lf 137998642118676) (lf 57729259970569) (lf 57729259970569)) (node (lf 7986913395) (lf 747687704002871332) (lf 7986913395) (lf 7986913395))) (node (node (lf 13624270987) (lf 963869287243235380) (lf 13624270987) (lf 13624270987)) (node (lf 130304007577765) (lf 810742496027377708) (lf 130304007577765) (lf 130304007577765)) (node (lf 64327403610133) (lf 107762542116932) (lf 64327403610133) (lf 64327403610133)) (lf 3449251)) (node (node (lf 792713258540826760) (lf 16912449603) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 12148056213) (lf 9371954891426951331886) (lf 12148056213) (lf 12148056213)) (node (lf 16980386013) (lf 8707745983091911983112) (lf 16980386013) (lf 16980386013)) (lf 3440961)) (node (node (lf 7895918115861830975622) (lf 10200989720) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4228309039) (lf 15033172044) (lf 4228309039) (lf 4228309039)) (node (lf 6778560549) (lf 8707610882799672016918) (lf 6778560549) (lf 6778560549)) (lf 3252619))) (node (node (node (lf 2617368583) (lf 86865915330590) (lf 2617368583) (lf 2617368583)) (node (lf 1035923583015338118) (lf 109961766567966) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 128656485138570) (lf 13153894427) (lf 128656485138570) (lf 128656485138570)) (node (lf 13724904574675183108148) (lf 1062940778773151782) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 86321394720901) (lf 548918) (lf 86321394720901) (lf 86321394720901)) (node (lf 11142112669538808283150) (lf 7896107278036934131756) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 48934106488855) (lf 138002668781648) (lf 48934106488855) (lf 48934106488855)) (lf 3408153)) (node (node (lf 1220629) (lf 6346391609265000529936) (lf 1220629) (lf 1220629)) (node (lf 499755) (lf 116560312827956) (lf 499755) (lf 499755)) (node (lf 8523603999) (lf 107761535320076) (lf 8523603999) (lf 8523603999)) (lf 3457357)) (node (node (lf 10268876937) (lf 6641602571436743295004) (lf 10268876937) (lf 10268876937)) (node (lf 565315) (lf 139652339056726) (lf 565315) (lf 565315)) (node (lf 16040911015) (lf 107763280150566) (lf 16040911015) (lf 16040911015)) (lf 3441023))) (node (node (node (lf 13745036271621) (lf 954855490918711336) (lf 13745036271621) (lf 13745036271621)) (node (lf 11342749833) (lf 139648580960286) (lf 11342749833) (lf 11342749833)) (node (lf 7449665551) (lf 15972917358) (lf 7449665551) (lf 7449665551)) (node (lf 2056435) (lf 1062957271447437380) (lf 2056435) (lf 2056435))) (node (node (lf 3154370575) (lf 622627) (lf 3154370575) (lf 3154370575)) (node (lf 8781505959783715651726) (lf 123156845821996) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 48934106603545) (lf 792714907404632072) (lf 48934106603545) (lf 48934106603545)) (lf 3260709)) (node (node (lf 86321931657349) (lf 9371729694952907980816) (lf 86321931657349) (lf 86321931657349)) (node (lf 1564843) (lf 622646) (lf 1564843) (lf 1564843)) (node (lf 123709958095056) (lf 8707538824106122330132) (lf 123709958095056) (lf 123709958095056)) (lf 3277145)) (node (node (lf 990895282651873428) (lf 9371756723147742019612) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1026937276696404162) (lf 85221278810120) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 16040943787) (lf 114362363281476) (lf 16040943787) (lf 16040943787)) (lf 954842291477438480))))))
set_option maxRecDepth 524288 in
private def p26337 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xfda7f0c21b04a53f7e08e80889fbb00b40e8808a9fb7137c2064fd9817614ea7ebc07308393f562d78f8a8f4f17ec29d46cd8d9a1e9c2f54fd18f4e1b320d6c14d039a06b23e4c1df1fa110661f4806d08311ea63e487a89fa716ec260865e9fa30104055472f8fb61cbc1b84efb8b3e18da26bc2231df5135626a852309ad10161f384049f9f15140fe4fcd8b1e18da7e5c3e70096100a3a5c74b097a1f243be85149f9317d43084fbd85aa044a385c3e106923eac7de870b0eb13f1e02d8fba8f2f1f243cb858a9f8b088c12e46b78d6e1d42047c0b7025a044a046c08d0002023a7e1c3df00620fda791c1db1e453f0637286ee9f7f00c47af4fbd8436176c1294fbb87c2175c26e840c9f730f3c2b5819a9f6f139c31f86728e171e243854fb58eb23ec67d885e69f670b040744fb18f121e927afc3df0b7612ec1fb44f787d2112c7af44f589ea14ac27b4f0f80f23c3a7d7c4ad09e53eb625e83f69f470d247d14fab8bae139c2064fa99f16016c7d3c7a501161b2e3c486ca9f4b00fc0958f7c9f47086c3844fa1801e002c0de4f9f801606fa384c5d100c2094a20ac3e908291b7638487ad0db93e7603984189f3714f47ccc5610afd3bee03c8efa9f2f06d42b484f28f7b060c2a284d28ce3162c33887970f921ef20e2c39907260e5456441c1838a005c0e04f958442012411d4f938776154c7a34f9182a60642310c53d0afd1876310858f0c393e3e33a80cf1e82183c15887178fa61ebc38b4f8d83fa054c76047198e8e1c627c5c5cf0bd93e2614382e29f0f17141214f85899614ea109c37906e61594109425f8796097a7c1c153037d3aee17186771d75283e0678a0e8f4f1ce43d3422f843200d4155822e9f03054c0cb4f7f816e044a7bec0b701d13b3e0f58ecf0a753dd60bd8f749ef715a40e14f7987ce14f420347378fca0dc43a387369eef0d343ef872d8f8a1cb27bac54507b53c7e1f385c51e3e05ec203420183d208027b9c5650afd3dc605b80e68f6b1f243da4f6f816e04427b6c225052a009a177c2ef0d3618d27b5c6ff0f6f1eb43db4f69809e064a7b3c2230bbe16a27b2c6390f413d8e00b801d0221130e2618f618fa21dce3e287729ebf01142024f5d86e21cec3ed872e8f9b0ee41ea46bd8f9a1af43c685749eb70e5c1eb43f587be0fd27acc7c70ea53d5e6e58df304ca37727aac1691b0d3d4e10c822e8d0b19d43424f5187be16c421b83f49e9f1b4437e4f4d8b6210ec2f64f4b82a6064a7a4c19b079e0f2c08b40ef88b611b2075c0eb001a03ba7a3cf3b0ae93d160f283c10346081a7a1c1e5078a03fc1044f2787723c9a7a0c3a30c1e1a2279fc3990a9a3cf62bb8f3b87b208463c787910e85066e0f58210832b19ec2a1868c815f0654007819a815b02bc00580ac9e7301a405646af809e1002356c0090d5e1ab279bc5fd08bd3cd605d80e89e6715dc34a8f318fb21e2a370c7c50dc13c7600380011e393cbe1e6869c9e5b16cc1174f2b844609d412e4f29809e065a793c39907b11dfe3e387a08d671acc3bf85109e4b0a7c1874f2382a6070a34ec67d0d393c862248f189e3f0f9c1108051004d1ee62e084068d6f1adc3dc47038b8a014420146fb8f121d4235dc7c90df50b9e35d8702818307bc06042e585ce0b941c74f1d8a223bd41fb4f1b819a033c4f447798f5a1dfa376c7790dd9105e1f484169e330fa420c4f178bba3c562f082fa9e1f0fa47874f059e0a1bb2789c62305fd3af624186c10de51d9e75e87669e2319f412f85df0d393c3e2f084189e1b088c12f415982b206f2785c15303793a962a08ea49e130a4c18282fe9e0f0eb40ff4f058fb61e2a781c18d02f6009a780c177030e009a0ffc54503fd10761f4841c9dff0fa42f0841c8f57088c2f0825e8da31efc36847658fb61d9236dc7ad0db51c9e3df87aa8d8b1b143934efd8f921d2a77dc5e104b91dd63ed87749df31b943c646c18d821d9a38ac7cf0e293bde759878c8ef31f6c3e547778f221de235fc6bf0eed3bae0f48eea9deb1d2c3e4877c9de71c943e286e69dd7151c7754ef18bda3bbe3a587c90f453bb60f581ef02213bae1d882009dd31c943e287d09dcf0a4c17d4ee58b32167c3194ee38b1a163c3194ee19d421f5276fc0c30c063b6276ec38506053b6e1128227071d3b6614982ce8d0f19d43434705876e1c1276bc6c10daa049276ac73d0dcb1f3c3724ed39d8a0f5236bc743024a1b0e36186d69da304341094ecf82b60842766c73d0e471f3c3914ecb87d60fb429d4ec9894e13aa763c293074e0e3a0f9c1e303e53b16759873c9d870ea40c083da9d8308040fe83a9032d1c1618b834c8c771be431cc7c70e09045e31c85970c75045608a8015022d3afe1ea87458d8a1d1238fc6c50e3d1e5633b855b0d291aae35587950b153aee75d86949d7b1ebc3f04ebb8fc21c763d7871c8e371f6c38d4eb982a6009a75bc1eb04253ad625684d29d671f3c3e64eb18e763abe3ed86ec8deb1f8c3c886f48fb31f6c3ec4ead874e0b2a755c58b0f421f1c3ca4ea987b23a9e3ec87db0e753a961d682009d470e5c0f183d901961d0c0fa8ea18d861baa74fc1e3019607d4369c1250dca1f3c36943dd8a9e15da0ffc1e9030607fa1edc1e903fd0d6e1ee835b07b53a760f1839703e53a6e0f285530776081a74cc3b707b5) (q (ReplayFast.packedGroup 6 0xdc63ea87610ae10b8618b824706e21c7417047378cee19b418b8736a0d30f2c834508987921a4c843c6f5041142163b38480a107156c22d9078a10318b434a507f8522162a83ec16703e541ee7748334a0f31a543b38484a0ef0d041c282caa0eb12b42675073831e0f6a838c62d13e541be3078a288e431c843f147378e6e1a5a836c66d0d2541ae18b872ea0cf419c236506982121f3a3b4c10905fd1c7e38f87688dbf1b7c0e950678ebe1ba23bbc7770fc51ce639c87d4a0cb117c29d506381c6080236fc6e50dbd4186267905f809e3a7a82ec59f0c2d416e026823aa0b31504100505780ee105a3a7c4bd0a2a1de401d874f203141560ec8f829d7301bc75c50538bb609420aac1550645414636587a51f190bde03882f68d9316cc01786c90d8e1aec31c8787046240041cd8287209f174402c90011fc20c5c1df82e30e3a0dc2826c0731f613d062608f408f6301c43d8504b8ba217b2824c72f0e260ac277dc5991df540e62e29038a08f01d47e2504589162732821c04b080141062e28051080d3cde05d8f36853b17fc14e503f8062022a7efc02b00ae3f7a81ec153067e065a81dc27109ad40e602884048d9b00ac2e581210d9a022281bc2e9011d40d616e9000a06709d41895031867e0902816c5d504a13cae8168f2b0b1a0904817c33705ca095a816c2bb067608ea815c5e104b540a615b838e9f7b019c09580b71f79409e29084f2a04b163478c5023874e3b62810c1b102b9407e03481dd01554076268901b8a5615fa80cc4bd07ed405e2e28240a02b0dfc1675013808a113c05450118b8a08fa807c2bd047d40360e6900b9fb6137c359c6b30ead402603481dd0149401e021823aa00b1aec1184fa5807a16cc2f587a30d763d4c14f8fa4a00716cc2f650018ba2099c1284fff8d621cac1a64ffd803a070a7dec5db00ca18e47de825085ef0bdc2ef8f0c9ddf054c7778f828f630bdc3d84ffb8f463bf42468f509fb7018c7ed4ff98aea1c443c6429b853616a27fbc5970c2d3fd62318f509b9f0c941ac4d6f9b9e35ba289cfbb09ba144a7f9c37704013f562d685e69b9f373c6b7806d1ba211e420e85dd1bb11d2e3a587469f5b177420e4061869213840304fab879e3ea62b58eb69f1f3bf43d18f4c82fb05f40ae4f8d8b5e17b2760c0371d813d062dd83f68a271d5c3bc85129e5b0c7c0ae476b8a5a15fa2f8c27700d61efa2f7c76b0e9916062f885810bdd3c7e2b2820e9e231e842f34dcf9b9e3742778c06d082d32466488c930a753b4676885b100761e8c77e83f69da316c42f54ec188ca3d426e7c4771b9d3a7e2e084028fb7036401347cf8aca3ada3e3c541075208023e2c465006e16c47788f508f8315040fe47bf85d61ec62ef825a8bd316b42f446db8db6002220dc5e108351ebe2198fa88f5b07a47c6479f83d23b023cec3a11d3d1e6e1d18f8e8f33014478f479184463c4236ec0670db91e3e2178fd48e170194385478987c23eaa3c3c2191e591e1633a8f4081df122c077420583ca0812104c1e5041108ce10c82328463086411841f583c607d20fbc1e303ed0fce1ef83f2840f0794103424f8436093a206c3e10819094610d82508f070f2c76846978cee1a5a349c6770d251a4633b86908d1319d434446958cee1a523a3c43b1f591bde3a386f68db31d1c36c47218f221c8205ac79101691d863c8878e8e731e443b042918e720a4235cc7390d711b3e3c486ce8d6b1e2435a47598f121d623afc7af0ebd1c3e3d7870e8dab1ebc36a47258f8a1c92388c7cf0e211ac63e786b08eb71f3c3ad47318fb61cc2394c7db0e510c763d6831c8f031eb43e0476b8f7e1daa354c7c70d51191e3d886468b171e7c2c5476f8f3a162a3b6c79b0b151cce3cc858a8a3f1e1c28f47318f02147a390c7850a3d1c463c1851e89571dbc25546cf8eda12aa1b8c73306e11ac63988370863b1c8418e42918e220a4205ac6cf0169002635880088d531aa400446b58d6a002235cc6b900113f3e0f48fce9f8f15047b94f9d88623f1a7c3c3e91f39097e111825e8b7308847c3422f8b7208ba79bc3eb1e6d3d0e2ae8f428d5f0f9c35747b987ce1ee2752c1e91d4905760f6815c8c9719fc325429d844a0a7212dc22304b50966111825888bf0fac22f41fb83d207ea0fec1e903f9080e0f482028487088412142418442090211ec221047908fe110823e84af088c12b440187ce1002203c3e7080d1806340860088370fa420d4323844e0c8a25ac3ed096908ee110823a841f07ac107421583d60852106c1eb04191a3633d868c9fe30e94343440387ce100a1ffc3e707fd1eae03c87aa8e070f9c3814fef895a13ba79cc27702623ce27f6c1af004d3bbe08080268e1310ec77742538ba2086c7b2825285a701ac111827705d2096a166c2cd06ee0b4a36ec281026202920d6c06d08390186030821b035a1b743844fad80763eb27f5c06d1f63177478c477f8bf2185a3a9c5cf0ea61dfc7c547358b823f2a375c6eb06e21e4439a425d8446177c12e475387c21d4c20684d903851d467d887509fd316bc2f34fe78ace3cba777c03b1e9a3bbc7d64f338aa23cca7b2cf650bd91dc63e787709f5b0f7c2d88fac9fcb09d426b4fdd80b217b47e88fdc9fc73b541e94fdb87c23f6a77fc0791dfd3e160ab853a899b13347c243f787be) (ReplayFast.packedGroup 6 0x3b3c0e151a38642192a35bc6b71e81468649a89310b51467e18f80269d7f2dac75f8be48d871b0c3a14dd19c3237441328de0a33b012c22c519987b64664100429b9db60a6c1c75195877246528cdc07308a9466602380e8a32f08041ed80471ef946561db8b14a32704846ae519186420e3a8c7c0f5041145c68b88340a31b0e3c76d82970b51462e8888f44a053066c75b806f02250cde1d383372051462602584068c7718ec118518789fe36b20d6c459035a1142852c06b04ad3afe75f8603073242941ad51859d661a228bac0f70aba082275fcebf22e94606311869d8ad60f3c34e517586a60c4c57f8bbf0942183c2468e709d7f0d4c1aa839906b61cf43a086e50daa460418889cd06b61d0438786d50e763abc5518b95167a02041db82471d7e09ac53b82290ad60f3c16680c322ea048a8c1c6310b5146061aa89cd06a62a8c040867d079a2efc14983a722921234512812903d2030c763917f866e0b428b1c54522c542e6067848d217145b6307916ca2fb033c092517b876e3b4a8bcc15f09a945de1dd8208a2eb03c475b4ebf81ea068c102479b87321e143cd87d706ce3afa807c049201d1e261d48788a2e706ac2ac8206a2e30e14168516f859a0b441498310a2db033c158514187520f6a858d15321611b3622286cc9e5709c47954f338cee3cca1a8c42506a1445e22391409ddb174488b43819dda0e02879c1e921e545ae1cc90a68f8b10dc3e2474b88761d2a89bc5cb1fa944162d79104a1f316f489b50eb895a4382844c48b217141f62ad90eaa06b157c8445019873a41f27d9c05920691b3e01d90188cf3012c7d9464787ca1b3a255c3e50955079e33c8646816b079c05a431d843e0c72148c21d05210e861d090f8a2bf157c8af506d878641b289fc3a503e940de0389036a18f01b489f505380ca414a7dfc43d1f7d3d0601d8f40a183076c863505580d24152839c3a32181418e1d690628f131514839406380c61e223c1c1eb0f0510362e1840ca0230144808441b80f2106a2dcc0510b7145a61e48eaf0abe081c0ce84f2a2cf1c0c39a82c8a2cb080487880e8a2c70f6c10080b71e0545863eb87451e4d457e1e48692a2bb05a48adc3a503e541b62ab906ca2b30e541e951578f4644128aac5510ae942861d690a0a2a7038c8664c1983463a6a60bc54d0ae905c660c8c170a7500ce058803302e145462ac81a5040d453e2ba914d9e621a4a8a5c45b0a3d452606681f4a28f0edc1e95145808609f4865440d80920b1c1214351806216c43d785cf0b623e2c01887a30f423bf47ac83f709fe10321a7c35106ca0d3a8a1c02f0b661eba800c059200145062d887511f7d44fe2269120a27b00f42df83f6a27701a40a981d903853bb60398eeca27317743195137865e08c289ac00b1e313d967b28250a26701bc08c494f807a16fc7a9494d929a253c0b48956929b05bc0b6894ca26316c41fa512f88923a7a895c35503813f4e024912a8d6f1adc7e9512d83b20292895c5c3058e08fa894c4510151449e03481bc8a6314c4294857ea24b14a429b912389a64102865c2bf21953bb609a8eeca24304e401f80a8a23f0bc408a511d84c6022288dc55f041144660058118a22f16b413385eaa22b0e9434451139e86444675883d6a05701e4815510f8e7a0f4a36dc4450b6609a436641718db605c2886c5c1008a113c2015103a20631827a7cf4f01ad3c5626c840c87030e241c081ef03d6046478a8f86a217013c7c8440d80b61032884c5f91ecd441e2cb861aa20b17342f65051a0a20222881cc65084a31d2880c4251f1543fe234843f07e943f61dd83d6a1f7112c14146b389ba1acc7dd50f981a607d287bc5c1099d43d61db834b0e5b0f5c396873ea1e7151405f80b70a760dec10050f19dd6011c72541bb837206ec0134eab8aa219dc0f187108c1b0a6417f46098c1a182475550eb850e03e487550ef8ad206d410750ed8ad206d40cd50eb878e18b475d50e5a1b23be42ba50db8922153c86c8ef90aed0d7e299852d09e50ad67828574855f0ad41af82aea1b30e8406581f49d573aac2f54e4b8a8e4362720c39521c9348e6918e4b04ce3902180c54721b50bf6180837f05f943a60c18fcea19b0ea486650e786e21e12872c2870561438e2538730a1c3060c26850df8e8a147a86ec5411d85436e0c090d987620f6a86bcea70d253ba677490c0a1ab0a1c3cd50d38caa0cd2868c4b302b91f461158330898f131c3e850cf8792157c34a50cd830207ea865c5c3047d1c7e171871f090943261439048a18f01d47854f1381e23c4a862c07504ad0c9e19381f69dd33ba419950c38b861a32860c60f0d0942fe3a28762a17b0ec40ff50bb8caa41ea85cc45b08dd131e3b984c6a16f1ad43b750b5877a1a4a859c761091615c23bbc39f0caa1a1a275c77709d542c61d680e303f605cc0bf90630a4a024404e80271eda424c09880c0a15f116c39850ad81c2036c01350ab8b821012854ced30d0d429e1ea90a59d8a1a2239cc73908d5428e0c484d2a143150475283db008e03740b98026a0f70e7c83d8686a13f1cb4378509d8a820f6a84ac3ad2129426e3ec8694a13312bc0ae509784c6394a84ac54120c5424e07181fb059e0b240bf90918b860902847c4ad09e142360718eeaa117038c0fd505d88b6121238ec59120b9))) (q (q (ReplayFast.packedGroup 6 0x1b40a34e7385ba39ca854c39921513c162a983bb0aee3c1410452cfa2220822966c52302b936866e18d33039636827fec0151ff94b2e2a29062a593005c0058198a5870f140f292c2a58f0e8476a9158a58b0ef41dd8a7aa51f0e943728eb3227e1a24061928ea5873abc394872f040a0b5c1a55209895a45a2875c54521d508d611a9208a583039495fc17f03f51c161db8704941f003450752bd83ba066a95dc00d0016044295cc043014949de2ad80f924ed4ade2a184cea0f707ec32a815f20f54ad6754906ca5670e64958c777255f3b143e652ad83563dda34bc3c30d2d4aae3918330a31f0f1c8c752a98ad23eba953caa304562bfa920d241040d279e18b89e6866b0e4c19a52a5809a0b22951c2c1061d4a861cc8688a53f0a1c1cd86b0a4ef18b493b529d822e178a94dce4b21e2065a156ceb30d0a1c54358832905591dfe771877ea4a32f8c9288afea3db47b48ba5299875e0e3a930d26103e54a5e62d872ea52b0b242fc92938b86185a4f3c39d13ce497a087c01f0032043a948c01d002e044a947c603059941ae1df906aa51b011c0c846498c9212cc191528b8792475a900c3c92401427e1de909ea513113405350f5862e43d2943c59d0b4618ca942c01d001e039a789ceaf0fb23c4a941c65502da41ea34bc5570d2d47a61cb91e8a50307cc0af8eb49d7f0c5c75f527fa4be3b843bb527d9daa497a93dc3a51d5149e67f19018a4ef116c2468484a4eb49d45f249e782de279a93ac62d167949ce01f80e6a4e3069c7bb5263a4c61cea937d06d17b149b61db83bd172d1b5e36b835aa4d715645ed41d583aa1b9a934c2f1061d499e1db915885e70e3c05ec2f301793dde1e1866d1eee41b2932c3c922e9498e757911a8e0b1cb438250d382de434a930c32f1fe1497e1ce816f03e549760b790baa48f1cf48a34edf874a1b947598ede9e270f247895173808206427bdc3c122e53b7e89f8edf0d113bce2568f969d9b014480b47258dce1c941984ebf87a63b3419949e79de60cd2330c00f002e029232dc01f0022039a15cc3ed07ce133a14ecebf053a3bac18082b902360d4c32d429d93ce0ae408d829d0cc1279e08d82b901d51eee75b8f7b041919866ae83530625197608f8d0a8cb7151c1d58683064a1a347e983131b9637e42de8df31be237ec31f865b0f661eec7ac82e713ce342c01792468b0719842c1865ca30718bc8c1525b8016064a92cc015001603a292bc55f0792081a92ac3ab0329446e1e4911aa4a73c2c1ed520187ae3ac490052518c1e2efa927c62301e20bf284fcea90d29421e84f834a8e2f433c1e4855f210d0ace38b82b2a49b019c7b746198b86186234bc66d0d2d492e12e807505f10d1e1e1855f22be0d1c10351918cfe464212ec2ff04ba0be2924cd151a1209946834ae9879e46e2507c00b0225279e0569215083e01540368fbb1bd90a7650789e7019a2ba205ec0bd0539283e0658a0e8de31bc40eac6e103a9491e1348230831f15140c752458c3a37d2921c3c701f218b42ad848d08b61c7a8bec48d22f9063e0c78eb4a4831bc437081d285bf091c16f523f8082064a91ec3bd07b1092e126824b216d48ee03781bca47315a410a516d9d8a3fc21d1c3a320e61c5c8b65237877e0f1c5cb52339d421f8a915c5350a4e13428f5c48d1c8d425e25984f09c8f03e409242c785260c1416542b99d7e0ae48f583a724650ae675f8683074e0c948f585470f123bac3468df90c2a0a7c15c82c72456372c6f585bd007a08cc37f87b70cc212ec6f84d1f9a3e391c84b8d34a46b03c40924d1f9a3e099c1348e3ca0f3156c83c52338a8e3bac160868ca4630e5c917c16903e548b62508dee9a3f347c1328d26a457101c820804b059148a62ef8634a44f14b406e80c0a44b12c48d1522381f235da910c1a71b6d487e0cd806f1d6d48760529215008207ea90dc7cb24331f6483652179bba35c416e8df6a42b00fc0525213807e029a8e9c559079241b40d591d28dbf0e9436f81f2a42301a40e1520f80d63f12906c41f0bd93afe5f18ebf0d1e1a9a0ebc50b03ad482e1e58ec6a41303941644ec989fe3b22903c399240b0ef4901c3d90e761f6484052018abe3d128ffc4670d1147f6332866b1e231aac78851fb8f56095c03a84f4a3f3057c1a042df85be0db41a54ebf864a046c75f51f79ed6197a3c8c56b079e1e428fac3990d0d47ce39d835aa3e30e5c51251eba3d628928f7c55b0d253cbe3188f2e8563180c15846f381ee1bca8f6cfc1229147ae1cb8b95177e0edc8f4cfe32291479e1bf82d0a3cb0e5c8a450818ab642028f1c04b09a1478675791d4a3bf135c27a51dd836e476e20884f4a3b30f648ebc73b1d5e45d28eac3bb22e9474e37a8206a3a3089c8cf51cf877a3b4a789d0cf1e26446a8e6cee1227d472e3019022a3931a0414b838ea31f157c8c74fed83663fb28e3c06701513b5e7f181f28de73b5c3795099835e42628d9d1b307a5471625687bca3870f1410451c183da0c7c76351bf874a46fc0f951a9821a46a28dfcee11fe146f64f8824713b546ee31f86b6a3733adc05b9028a36f05e40c58026a36b15747a251b39d6208128d8ceb1041142e630790b89f53070c0cd47918f2201c47d451af9e4e46b639d91ab9d5e3d0a7e6c58d1f9946a60858026a34f05d401351a58336) (ReplayFast.packedGroup 6 0x18c2e785350a4e133c9a1806b19d63c7425d84bf1876483c2c68ce89e3b137c29784090a6a13bc021814b2686402c8128ba099d714bc20480630a6a149c267932d09de01ac021814b26860e2c1c18ceb189e311c26e84bb17423c74812c1c91f86029278ec4dd1e3a1aca7e1c67b0cfa126c3534ceb80d64024099813d04ba4292031c06319d52a5e3a88f40951b2a5c549865515193c46021833f03be19840cb4e49801e002c0e14c498296179a001c5b10c7e179c3d18efd0f6a3f0c1fb83f30cb2000c60147e988f61cc2031cce30fd2018c67345d78d0219f4175922880c71a0433e81170c660b542ef80630f42175c0a585e70b6216b466f406382963d6403186392686328c8008bfd00863124658813d201133a602690308fd3338c31184090fd2178c2eb814b0a5e14d466084ef0b62179c3d187a11dfa3d640318c4900ea3c8c61f8f4119d1336e09e80ac999b099c65547e98bae10241f0814b268614bc29a8ce3198213bc2d887e90b86339467485f50c7e179c3d187a10f2e3d6410d80631946411c62447e98b62052c340867f0cf619f411085a90fd2185c67247e98bea1fa44a389230cc63c4227bc62d175d08ee1c5837b1999052e11d814b18d22fb42188c728477052c9a1823b1d9a13dc9998cd0999b04e409e82ce89ef052c9a1823b1d9a13dc620c42518ed13de9998cc28477052c27b841f047513de0a5841f26860e2c1bd8355015a04e409e8c6918ee10946319011221a0b3a11dc703047613dc667842119b513de21a8423199908ee65d8cbd085233020a5c41f2686052c6208e3f18ee08ec09e8703266908ee20f814b18824d0c021806d015638fc1f4838b0a72088427b90c702660304013823b02ea3bc211dd34307160dec11d82410b860b3a27bcc77266a107c0a58c412686010c03680ab0a4e14d42e28ecd214613da0a5ce4902964d146614e498296107c22387031981337e6628619195931060a5934517e9052e0a5843f083e10ec21b8bfd268638fc66d813d1961052e20f9339180201b481293432672300420f806d008638fc1f4822125fa0904652814b19be10d4671414b84360c9405581c907be0e2c29c8133027230ac60d80c100be009c724814b188200cc25e8ce2a69b178403c84591e314d2e0188ff4a5fb1a0433f83e925f94d26267934789762e92001c60500061e5a81ec04d2079103620681489f8716c421f8fc2a68b107c38153318d0219f4998534384f631729a0c049057a43fe0968f7c9f1b17447c6402b805616b487f533f88d20fd230cc6810cf6186299ec681267719f489c4619857e186281fc43f207d4ce621e8ce2a66f338c2198bfca66b4cd4660843719b54cd621d844119794cce9998425085e3302999cccf087632ea998c5dd0c794cbe2da84bb08c60fca996c5b10b5e3322995c9ab0c1e2662880c5b122014ca625d85bb0cbd4c9e26e85d70ce54c9619f8f949ecb17447b25323a49209a41338dc8a5870eec1c9831707a64b0c39d4211a2aa08448a3532182d20754917531f8776154c79e51c981ee12447824ec7874e3b1c8e48636a63b046c24f45898cbe1624308511d805e44727b5cf6b0461435e1de855721ae45c2953d2a716d549f693e83d2a63714f426753198a661494267531795ea183c5d953158ac2423a8a6c55122994c4e035825aa4b7005c92d53118a7a41d22b9cef90ae54c3e0d183c105694c3629e8eb4a2ff0e9c1c2917e8f4f43dc30b86810f4d3f068ad8fc1040d49c680c8fc122a1498e18b9270a287498c1ad50f9879615ac7d5819b035e46a2263c7770caa131a733c39d03e5398e733843f0866398a870c54521c142661349142870341341c0417782ee4262840c3c72101413e01c90f88ea7099c82746c984ce1b22032c0650ea50b861df82e08e6f0f0c39b5093875a424a777c06f1ddd05f61fd817d004d4c2e1cb9020a137154484d857496370ef41dc83b7163539ce9718e851a7734ec21b8d4e9af335e47398e50a30b0e648c25309802a002c0765307a5b23a6a810cfe303e905d60ba9020a60b15442a9854d14e93b867708784a6070eec8a8530187763d6a8e1c0f523854bfe3c68576a5fb17842d44e6b89c22ec2733ce67084e39aa97dd14f08014be68e786889a6b154479e4d31872e3cf2697cd351a5e109469852f78a661494269514da29a15da84dd09b0f154bd6108835aa5e7007400780e8a5e311a46b052ef82ae064a972c22125c94bb62a3868ca5d70ef4799417d895e05f2974c43f1cf14b9e1cb81f4a5c74b8c73e84271d114b9611282caa5c710cc21f8e76a2e30e6491e5021896640828b2c5471dd602dc8b24a3d872a28f28a7c05122e10eae1d5868c9c8b15448a74d339c8a39441318d32a5c30edc7a349d3819a274a0bec31f02f94b7e2ca85a30c3d408618f9020a5bb404426751b180b21b6a8c6c3a723193a167428e8f0866352283bc3a720ed469e71085cf1c1d46262e083fe9cb717048c44e498082469c0554e3f80da010c054465d9ae219746f742b58aa60ad410349d7819e032c4eb4d29877646c2690ce491a4209941348d289a4334841338e3e9c9339246a782631cb545c61d3804b009e45c296dc38506ee0d028c9cdef2326342a96cceaf23e54b5e0da84f0a5ab1c0c26a52d39d5e3d128cfc3a903d23b6c8cf838ea5a3)) (q (ReplayFast.packedGroup 6 0x1f43ab934d00c632b4047803b029600040318cb326963bf43d18eed1939018e01d87570002023c0a5822100c6330c65280310b6e118c10d83f50e9233c42888cef0a1e175411d451187d21a0433f867d0bba3b8c2d4450f985611e4677423b998616dc1ef823b19de17d4355863f19e508ee178933080c700ec000808f02964d0c340867d0b5a018c64f82671dda1df43d082d50c7208ec2338c13201e4d042c68c271f66144211dc00100fa023c243814b268611645484063811e00ec000814b08c64d2c77e87a31dda143a01dc001011e052c01d8063198a33b40188465183a33dc11d8ca70ba2099c02c8cb5268230b408f90508477018c3ab823b19ea4d0c03c87bf196908ee0318cc519da00042e58cf7222e339201dc00100fa023c24384590eae00040a59343152200ec30c8ced04ce3c3c653403b8eae00041108cb3196a099c2e192fd193900060008c69007608ec367806318051b3e36780630d024cec67a46cf99be052c2e5808f0b62179c3d18efd1d8201b402183e9268608843678fd30c323042367c37b0a4e30745468479185908ee367803b8ef631dc631903b011e118c0a585270a6a00ec549823b19552a4e2e88cb719621ec63d8932e8077023c23185ad0076143e65585270a6a08ee267823b194500ee2e8808f029600ec3a88f508077052c01d80370ea2052c9a183f3096e143c25d8c1f188604dc788450f8a1e30fa3bdc08f02964d0c6008bf5180e1dec7ea87a31dfa4cbc5fe477b980217443bd4a8d825602dc7b880a5004e05cc1ed47b19dfa1e8c7ea423b89762eca047cc770002023c11d8cbb267a331a11dc08f18d61ec411d45d780d244b211dc23b0bae4cf460245d7889a3fac640423b8bae16b4000814b17ee08ec77e87a30bce173466b47b18002052c03e87b119aa149c29a8ccf08aa4d223d8c08f26864cf467c84d71952174488b8ce68efb099c02c8f64811f31ac3ab87b10b96175c2d6814b26862a343d187a11dfa18e462e877d011e2fd460383511e822fa45498bea811f3bf42eb85ad02964d0c0478fb3193e32ac1a88f41181e30e4549c2bd2649023e2eb86231dfa2e842d6814b26862a5c047821b04ce2a4c800408f993e308c1a88073011e303a5d0c5ad02960e2c1c182d50606400464f83512682303a54bc5ad19562a5c16a9000952f3324617835100e6023c60f4a9385aa172c2fa8efd0b5a2a4c31f88850f2d2a4e6658c3106a201cc0478c20951b175c2d68c488f63175c2d6800102964d0c29385350f6232ec6578ccf226e1e8c77e87b506a2305415e8f9525ba335419284bb0b060fcc3078af48f634d0c0158c5c8efb4d0c26b477b89ae2fc23abc00118d108ee0008cbb0296149c29a8cd51e8230f4267823a8baf00042eb806319a5175e2eb86cf99da186465945d78d0219f489c934318ba18646628cf50b9600ac60180310bae33140a58ce519ee18f67c78f5e8baf18649a1802b1806099c26b8ca68057113409e8e3e80071d441a840018006000463540038bae4d0c31e846308ca000c6768fd31835000e36780030bae18f4232802a8007175c31e846308ca186460e9341000518f6000863c805700ac23b8c2480574d0c3d88c11193a0124015800108124d0c1338bf300ce04ac89446cf8bae11d4000806319ea118c31ec409029611445cf45d79986000465e802b268614bc1c1847508ee331c61387b1193e099c5fa8cad00861b7409892bd223d144631e8cc68057052c9a1802b1529143e9a1837b0a4e0cfc0ef8f11015e04dc1004351806e4cfa031c6810cf64a4a015c00108121142001c4771859000663b85cf0002018c204814b2686149c33d8535099e4cb40018cc90bda1e847ac8fdb188e00ac25f8c3b0a1e115419f8a8c805714d429384cf02964d0c54984550086402409e8c5c800731dc000806306a214d429384cf0b9e052c00184bb097a301c621850f1e9a31343d08f591fb5000e29a8527099e00049a18a9c8003000c66180011802018c6788fbf0e923d647ce8cf280070004031814b00062fd41338c9f195a175c30c8cc7198a44dc3d08f591f3a332a001c0630002173c2d8814b2686000c2e1861919d200ac6038a9717d500ae88b8cb68007018c00085cf07c2052c0158cb70976445c0018c088057018c2e78001005633dc88b8c028057018c29a8527099e00042048455005614446668c068a23052c9a3402b80c614d429384cf081211540a585d700564d1c603402b8296144467c91370f463bf4015847f183e40dc61745118b9e445a000c00118ed143e034804326860dec29381d925723d2c09c82008003018c29a8527099e010c0a593430b9e4cb40008cc90a1e3f6c6269009027a32da287c14b0eaa3bf43678c4304774d0c674833f1e22170c11d905a800333ac03185350a4e133c3ab8001097612fc6238c3b03ba40f2000cceb0eae14bc20480630a6a13bc29384cf0086052c9a18c4f09ba2e840008c471f864022000c4dd0296143c3be877b1dfa3d647af80011f75143e29784090a6a13bc0a5850f0a21313e6279009027a32e2288c04302964d0c5d090250a21143e33d867d00d2313c26e850f0ef315bc35347578a5e1024031853509de173c29384cf0296137c7ed87570ef21e0481884bb1742143c78e856f01261282818cccb193e18fc1a4932699d7) (ReplayFast.packedGroup 6 0x15e24a5c7d9210122ce4598c2d0036251c8aa89138f261d1465248b390c630fa456c1090796228e149830705fd20ae1c983d6902f3abc4598e9a8ed318b484d45a187961da22b6c74521f913e62b48020804b311c012881710c6006c43b856d17421e2c75783e909ea067427c456d803621dc2b7856d121a20aa012c5a10a42152c40b8863004a20ae60985770f1a1b94412884b2462244a2c9c5b10ea1009601290630b264a6a40bc01b0ef1168601081eb0036168433d890d1d96150c2a78ba10f161e343ec86e5102e20ac918891b2102228a2d0c01b0b421e2c3c987d90e8a22b48408f27129516862a78ba08b2716842c98c22994b0e5c91e4c8181e2485a630c6170599313e00d8946952f37a471c82dd1aed242e07182c891af154454b48519236242c83688d6905f15442a6892c90572144840882e902f20ac8408816989b0f1c31680f920f130e61c58c389893129c0b684c6988f004c49a48e98916123c4744c43a2224c0a010c1090041310623284631ac930fe0b88940987737fc9788e1a9873000416548778aa2154c43b459b8b42166c41d86328573151415c483b8026006c49a43ed82123eaa00dc83b07da0f3c2b58c2b004a006c7d44c31a606236e75890fc89f33a6c43743ed9856009400d869f037a236c1f483ed0ace13e246dc54f10de20946178eb111b530be47088d11281236e1dd8f4522a2236a616c8250a12244a229c48708a6202a2b9c57324bd30ae1f5869f1281309e1db8f3e8903102c2404c25891615da611c61b07552fce1f483ed17e50bce19182f2984315b44864c1b8baa362a608c3b10405303e1e790ec884f109c68a4c0b873e3b4c3bb4bf38ad24b5a486c67b03d2151c76548e79daa07ca468c399228d23162a7848b21cd22ce0ce84f49017124440548358f1a3acc3bb43eb87d60e648a388e087d70d5400983e707da1cf475983eb106a23148708777121920d61f587430ec21cf47598355106a0fb43de88430a9a242c3bb88c0908730542ba4835873205c441d884311ce0fb41f3883521c2235c39e83551d661ddc459484390760e640b883e707da210c5f9885121c2246c8a3873d1d661ddc1aa88d090870e640b8801307ce0fb442190e1121a451c39e8eb30eee0d544624bf38aa20e648a387430ec22e866098576952f125c2bb48e7a28e0f5c1de88e69527154485a49099e6215c2009c6a5002625023d4c7a91cd124162b084f091fb0f2c87648f78a420f6a3fdd2e308621fea476c5670a75218e1f383ed256d20ee2b388fc906f108c68647fb887a37f23fac54f0e610fae0b8884a80430f2c75b401380260fac010453188ea38e21f5c3e907ce1142009c01300431fd44764013920a1a0c0b887f5002616842c986170042126c2438c1b0b360fa4234880b109615045d089470c660fac6348c8108fe049436a874122e1008663d83ea802716842c9801307ce00840f48c61106e14c424d80e71076185c605846918f11fd61f483e70fea218c88187fa90c70fa46208c688ff70fac1f4850e87d70fac1f6857b0afa14ea3facc1b07d20f9c3fa417182e20fa41f387fb1bfa380c2178e008ff705c43fd8423084a38823fdc17107d2384421d8e0e8feb37f42148e008fdb10d42118d408b4b3b841d04549843a087c358417191ee1694476817107d20f9c24d845082e32fcc2a48a9702e21fb454989128fdb15f470b4171802607c401080e70a922a5c6088c0f15261bbc0b887ed0ff631cc6378ecb17421594484926510c51fb693f8549019a11a43fa91150faa3a848ae83550fd930465f9891282e30fac1f681710af635b25f9cbf311ee169247ec3e907da13ba229c09f08a523de47b854911fa1e343728eb3227e11a488a48fd952e0f7247bca9711ee15dc2a588fc91ef15241f3878d181e304447b48fd87d20fb42bb854d09de23f22a4ca9718360f9c2a48c110f1a0f742d24699819a419a2a4c913096e1a6454b8c1b03e21a0c1f385491842153c2bb878d0dca3acc8ad8ff1097e330465f8eca8d332a5c0f186750a9630842bb878b0f1a1b94759915b1fe2308c25c84bf0e6216842cd83e907ce39dc23d8e810d3218ca611c3e70a962a5c61085770f1a30444894c21952e169460dcc1b07ce15ec2be8c6318c23b2a60dc3e71bfd2a5e54b88ec8dcf1b9c3b984c4952f304c60d85a503e200940098bf303260f9c4828913104a2a5c7aa4c1b890e0f9c1f48453013e07c434185a10b26004c010861701ce241454b8c1a8b4b16842cd85930b4a468260dc3e71836307e2338e0498370f9c6af4c15924613ec4894c1389162412608c6e522f2456a54bc46508c62a5a607c6e51d66456c2608ff097e70f9c1f6931a974319f42b18eca952f473488a4a93897612f48df4a8d807e46723d4ce7509ce370a3a8cec1086e1d423bdc58d220d16263d187a90f6a16223abc5bd007a3dac99446cf80d61f2202bc057023e111404445b79cc634ba1a8c5b706a1143e2878e211c2e10ac70746198c3236a42708e148c33137c26e8db68bab17546c384bb1b25175625f84bd1c11144623b8d768a1f143c70c842f1c19143e22084291c210fde01e83f680034d0c00085c519d2149c29a912287eb30245fe84dd17ed08ee1d28ed32229052e2258ef0811f15fc353406388961c0a01dd2332101000604784870002)))) (q (q (ReplayFast.packedGroup 6 0x32ae1e58109041932a697a848e994f1d141ad4ca382a60f6a650c395193f122c98f4c8d8c1e45aa61fc3bb23b130b624b931e9853236c8ba4c238796304a237c6a517321a8c5cd846f131e0ef48b8873b0e823abc3ec86d522ea420452c8b171f8e0f2c24387cf16fe03c461f8124981345a439d4205833a081246dc39911b511be646846f137e425456a868f0d4a2e646118b91181229648348fc7162e045c24d862d16ee2dfc30e85050c1e3a5a611c5410d4a2e6484a8ad50ac22dfc3c287d30ebe30a46118b8888df425456a8541185a2e240ff90e903060ec40618b7f17321e14307845b0fa61d7c2378471090e0fbc80e4c2d985a32363518b9a985b32346164c978aca2434082820e991b43745a5909515aa15043bb87d30ebe3234614856514b132362a0909515aa43745a587770fa61d7c64b8b910f9632345bf4c978ac230a2646c55d03ca19dc25390ae8a27144c3c24c6d8a261dda62aceb7243e2302629c48b16fd313e25981b909e5311e2818c16987f030c06680cf140e3a9456a43e785260be476c83e70591239e1cb88e7194930e63729280985f134c88584ce985b1a945cc4c2b8c5a3cca4a5c94b0e7530a62bf848709362dfc5bb845b0c1e11ae1f8846a9847308c8e289be9847072425681e911ba3ad42678c23173619f42b3853b09e613bc03b88771e1602fc7d54c23895a07a41cc868311ba1a3c1de86a707ae1584327873b09e645a403b8a5910ee3f1c879844917e6001c7ec4c21877a30561c99278982715943e7801303351bc61dd86f1040d30263528b99180f0e646184c058ac6045a04dc09b012a009a601c5cf0b6210942f34bf7816e011c0094bf39d6e2fa61b98200974314fc2b283b107b6416487887cf033602dc009494f807217ac76887a302da40124a3c073082d047e70f8d77023e3472019d15b006644fa327c5611fdd16ee0458fd122090bae2dd83df129e08c4327860884b3177c17582589283396c34649358bf602ee05d845e8027004c75c492d802643e20bec01302f9249e009918c9247004c8e8491b8026467a48bc013236d24360098fec91d3004c8c148e1802646a214dc013053523060099162917b004c85041bb802606ea459c0131e0121de0098f0290df004c8564863802642c2428c0131ddd21360098f6c9097004c7b345a9802616a2013c013004d210e16090fe90833c642cb845e8d9301643648060907f04cc8e3426f84de135a015c27d0055176e2ed8ffb20051d3e02284008e0f17342e58cfa8b7f000426e8c988a27252c3e5441b8e8a451a117cb71158e183c5ac4007800e31da047c05b0862144a030c0592239001e62e808f0eba1dd420d82650e9e08bc00385bf03ba077c6458c73188a018461a422f84ca17442238433005e333c99e8ce7045e3ecc6148135093d08be33d87070c721aec3d08f530bd20a7c30e8ce4800f09942e886810cf6301c6048bfd0c7e10bc21d8bf717ea4cf460280070d761e8c2f48c030b82185a003c2650ba2086433d904f17d6013c8978c03045e17d42f48be90f461e8409d87970c72240c0028007127e20243c390d504a11d3e13285d10bda1e8c3d087a50d7618e4365874f19162fb47d185bf03ba31123a7c26500b200bc800911d0f0e0b5408d8f24883719ec33e808f0d4e15bc3ae8775083631546398275152a09a45f6806b0d9e16fc09e8c350392404c3a78c62883720fc651841b266e3f94667483f885e10ec223883f08363f945fb441b84ea01ac2df813d03ba404c20d9332907f328464f8bf100da011441dc13d105f0a0405448259eba0f52405c00104ce09a464647e9a53e1cf23edc02f1ea51dd600085b30b5e325a047c52f0a4e19ec33e808e883714bc29a84f308351dce000838b06f60b2439a8c388ebb000462946f5966e18b45ef44f789ee2c721fbc03d1dfa1aec1fb8655046116fe1408cda8b37055c767837307b5123e24883dc88f73c9c758918e88a701448089023202d0abe11582ae87d3004c06f87da87cf004c2e1910882e3003c7cf4025891e2e7a009c0251856004a00dd0810dea3d0a009c02508f605c43c58013126a006c43b83e907ce114c2bb447b82e21e2c0098935003621dc474857682e3004c49a847b07d2251c75781711d36067427a801b10ee16fc4318913108511ee1f48013126a251c3ec8a931d5e05c474d819d09ea16fc431859b08f62104349c4e71c1d16fe00986a68b370fa400989351d5e05c474d819d09ea006c61043eb843216fc01e90b685731394398417190de006e15c801b004a05c41f5886310990ae615c801a82e305c44a08863003511ee41f84fb1081006e41d801b1096004c49a802517e620bc42187930e8a32944a3401b804a0fa4009893517e6006c1f58927122e13ec23d8e0e80370094009893517e60fa400d8c151c1d006e0128013126a006c5f98301105e166c49688c1077a0e4c79d88428b370094009893500362fcc180847b123622f41de839307ae1cec3ec885088f7009400d8bf3105e166c27d84a71c4a31c4636847b1ff11a463b9875c89d3155c33b84a70ae21e2c3ec87750d261a4427483690fd1009662388b31096009415c8c2c8af31cec87e4025989e00948aa87930e8a30ba012c551116600942bc878b1d5e1f64425890d104a23848368f45124615a443745799016) (q (ReplayFast.packedGroup 6 0x38b2406c3071002211c1e78943072e0ed490188a89003168c2ca908d0c2d1fde111822119cd1fc6329864d0b1507561dd83f6838707540e188470d46039c4108943077a1fc4603833d261a243a37fc0cb019a22420e1c6a303851b7e84088a88387070c0eac35501cd070e0738353004600640e188470dfe0e9c0ea88e3124a2524413866d2441075607387f70fe220a4494856511ca22240d388010dbe0754040808509fe2034477881512312006113822123f11fde1138221199a1fc449488e5105221cc0d3855923f23f0237fc0230032070c42383970dfe1fdc4008ccd103220a4621887290330f5c39d87d920da206c618885c8fef20641de839707ae1cec3ec906d111e3a8c3fb481991ca227c40683b71d4520062b280e7108e41a40cd8b1b06e61fc444f92c7120d1fc6113822123f2239a37fc84711b222541db92c711f51bae1d382d08c8309945f8458390020f621fbc553197504461ab83531bf20fdc01180110322361408884b7198231641108dcb18b6315c62e888d04c216f4197904f10621bfc3db85830cbe1a0c96f8641076637d465e8edb054644fc1da86ea8f6b372c6fc8dfb1be236142de863f097e0cbc8fb904e8cb332f41558d6487ef0d4c13082230022006401182210fe219646ee8df91b9616f46fd82831be6029c20f91050f461e841fb86391bd63e8c87d8da500ca37b232cc7f1103212dc1308223002200641108df91b9616f46fd82831be618fc0538659083e1ed48ab47f190321514073888d11761fc444e8827119a24dc47188bf062e451c39d8eaf183221c430f88af050e315c94b47f19032151445d87f085570aac6ae48bf876e0ee445f861f11411fc644c87f122d60edc65788be9177168c2ca83b11127186c346481981ce008c94d888d122a224c40c88c311aa22ea48ac937104e245446ac5091be1224e44986551bf1224e33a822111aa224c1db9267062e45ac39d8c571b960a8c397436598160d949414c61876e302a610c317250530468b683d6903f07ac40f4c07872e3f8c91849e7a236493c86748f38aa60f5c985873b0e86030c7578761041215dc0788487028522fe1dd83b710b922de0af930c8c3f088c11283cb0c3d22361c98395111921960d1855d197521662a88694907b14242ba481f8cfa0f3c76d48018e861d8424741119002044440f48019992200445d481d8a8e304240ac49b0c41203e008802303be06423f8c93d0c1e240230fc10905f117662d1859d0b2a169c8d04111903205bc40740e78bb21a942d185950022008c1108ce50fe2150446480e7032e0f6c1d6861f022220f440e860f102a05b4449481d903a05b4479483d9bae0cbc71941119b1e364c32a88b70c1e224a073cce50d460e6407385d91042250c0888c3121fa247c39d8561241120060b3883c8fe31a8c2ec8821108e250c61088c8822323241c986a3100e21ac4a19069240a22a2073c0e70bb2046c00c80230222070c2b28019003e3c7c0cd83cb0225044635187f10aca04423f8c59500223de429e85410fe10446351811120ea17640088023003e065c675879f07b60eb407441118afe165400888bf0c9e101a073c6a30bb21a942ca80111042039c7bc88011f3222fc603840681cf1a942ec86a31042044408d88010bb20044011801f01ce03a42a083ad07b641d40cb480190ca21623f8c0230bb200440c887f082231a8c943811b0032007c0888223044a20046308ea520b20c3c1b983028fe31fc44f38cce98c31764011801103221a8c26a8cea90031a942d1859504423184111811b0032007c08886a3250e0bf44004ced9e6a14ea675c0230bb200440c885950fe2333c20389e6999f333c45d49e79992306a3f8c5d913ce207a2ecc5d90d4a24f4464835b0e7a3acc3bb88470fe23c1c48745d98d46250c2ec8397077a0f6439e86e523ca2402673d323249237941318dd499cb1a9449e4cdf8b4616541d6861725c9200644c894320fa22a22ecc6a50bb224f23fecd9b1b3e12ec6cc45d98bb2201c43590690d4622a490389428fdf0d5c44147eb87321ff41ea45d98bb217de1cc90fc8bb30e643f788c90e7a1b943fe913f22b63acc39d83bb03ca0e6433a8223042e088411d92611fe23724329864d06561a8c3978ddb0bee02cc15285d9250e376416c87eb20fd1ff639e8eb3108e42543f8c8990f0a24023f7c73d1d661cec75787f10fee3dec4008cdf0fde1ddc8e287fc99bf1b9492f87fd0a7a4a0266bd28f248d334e40380f51151333e41e8c211231301e2b08019004606f484748bf8b3a00647904865872622fc43289292402236245fc393186221aa42cc859119a301c45f4ccd87760ef44394ccb877a302a4f3c6a51032209c407865513ce206a664c16902da20c2378c559034a1bc20ebc08303ad20e641680cf1071139e30c8e0f1c52139c6d64cc78ace3eba662c1e90cf60ec476d4cc1911a20540b3882c997f34a41ad4cbd9bea0aae1558dca916f22dc32a88f2906f4cac4b847fb8ade41144e247ed8ff639cc3f688371a6d07560ea915a997744441034c97802a002c64b4cb98cea1c4228ec46d0a3a131265bc3b9258d32d61dd9111238532ce1e587ce99630eec1cb8ea888df4bd42378b9518a7153c6298576995f0ef41dc8b9b07da2c5a2b6c56d0f251bce8ba84910de532b60d285030569) (ReplayFast.packedGroup 6 0x994356cf0f1bd117a643e86ad09ae1e8c8258de88b1301146fd8e2f083e10bc2208e151c3e01b441d423f8f4617a2031ce291bf638bc031842f088238540158e1e80c738a411f80631c2908fe6fd91451c6a171413e900f1ad21b240228241064a08fc14f8e2f0b5a36542e78e3b097e16247f446c988ce1b2236dc4471c511b2670f844f0e0519e623f8e38855311dc70f4121824235a41548d1d10f2019c6fd812d009609942e885b30bd61e847de887b1c290aa60908d691bf604b405b86791c6a09942d980f1190a322401784451dda1df43d187a105aa1aec31c878704620aa4151875308ea38540398f7e824303c46428c890dba347402c844502421b6c36446dd9bf6019c098804510fe385423a8e3905e2220436e8dfb01460c42440c045105e37ea43fc0451bf604c4033887b889620ba43cc4411c51217621d8e2885a738a4130841f1c160b4c70a8451027a1d546f485f11c7211fc6bb82e921491d562e7826104ca376c0219145201238d471d8db709763f6c8058755039a3bf46ca8351067e35a415e900685a7107c2268e1f05a637a42e882651bb6451471a87b11c750b4e2f885e11c720b4c42bc4791aed215609888538502173c88087090f4236547ac85d71fb636da427c3b125d9212e107820d0a422fa241ccee3109520ce1cb873b0e7a3abc3728e9b039a07ca34dc3930d3520b68a990928417082c66f402589160092414c1eb241517a62e585e89043150c75a45d78082175a40dc569189d20666628ba08d9f09e4367481383b640f21c0c0730701203e2378a06900311347f547f78002324a3f3c001191d1d5e0008c368e6f00045f747058002325237ec00119311be61d292808497086c12546a1a43e469234dc3b71d7d18d61ce92608c3f155c39b45bba3124bea1fbc3930e090d161c990f4866f0e9486942ef80020cda176c0011e550b5e39d882a854f46e487442a1895e1342113d1ab0f15082e62c8225044e082c10bc67b253103568c2873c81670f341c74035872e335a00fc3ad1215006611080351bb2088c6f3801f06e616540088019004602cc1e78e3901aa23741a48db3037a07740ed81ff1a323894131840706ae175443f40d5806a007c0598e39079e0ed435188191c5a38dc71280d506a60d54443881310a621ec440814f8732043e0d183f681ab08846ec82231bce004401188c9065e364440781911a32072402c802f088e16ea059c6a70386039c19282211bb216540088789103238e471b8e250c7e1d5c2038e06806b1a6c943401f8b46167410582ef10320cd410587f7003e346409b8d67027a387405981311aea02c41108dd9006a18d402f880123e631fc63e810f076a0dcc10b822705ae38dc15082a707b21cbc39e86f906521b9437e87010da203540f9815f029e0d043f386b4854300d41a240b38b46165430f401f866a082c3fb83730b461654008801f1036030c7758335041618d41108dd90fee02cc13182d7054247ca059c2211bb200bc105863504c6200419a87f7021e168c2ca8d75026a04b470e8d6705da02cc30fc4670d410bb619a820b1aea04b477591f30fee0a8663f8c7d076a0bb430f872e81670a8405983459e9e3d4a176c20b0c6a47cc38d83b506da0d146ba82e305da22a240dcd670c364bb40764345844237641a288018b7a38da16bc2a105ae21e4184888a868b08846ec802f04c61be41a28e2c8df308c41948e36868b174402f86f90c723f841a28e388d43186c71846358b46167411182ef1bcd187e1ca839710590d0e24d8f7285b30c5c956420b876a0dcc19a85a30b3a1a841e7861f0c6a20040f1839707ae1cf44548df718b6088c6ee83b505b2485c358820b1b4a0d0c46e4801908e0cd42d185950a8e423444946a1866a1bfc350881b12022004423908d0222220a400c3b506e6088c1128221072e4c2c96383d701861cec1648eaf0fb2200240dc5a30b3a18cc1118019003e046490b88a88d43088c00c801f079a1a6c08c8d7119021a82402c0c326151a861118ddd079a1a8442b88a11bf622941a49306900321544f3889e8dff08841118f568de71a948d046d3a4be48c446483551041196e1dd85d9a2223dea19ac10f100d07d618b8334821f17640878eeb0186331435281f5072a196c0878cc5079e206a32dc10f1dd6030c66283b50d4a046c24886f310aa201491641f5876a0f6439d8eaf03ea0ed441341f58e821b5439d87d907960f3c36f885c821f211c112867b021e196c1e5822703d60e3c1d783910bb21b4c0fa86e50f1a123a369c83309220edc2a78f3c8cb721ac42383bb072e47b4480410f82361b4c087865b1072222442346d3908e176435288010dfe207c7d583af01e21e7436946ff908e17644148801072e20c442745d98d4a1762369c6ff112e20b444884970da64792444cd57019a2402427c90723d2213a439c3971dad21c62a98869a5ea15da42ec9391162124472348339066032c447483999a621aa418c3bd1a691bfe37f883890530ef41dc88b0904f45d4435481b9286154424888dd0aee1e4c3a28e98900b1fdc4028807239221aa406c0f7197d20161da8869100a0a74461839323b1200624b89008fef0dcc11282210616200416881370fee220a400c80d060e0ed44008847072e0f6439d8eaf11523d0c4354819844608846f38dd904ca))) (q (q (ReplayFast.packedGroup 6 0xfcc71d84bb1c5100c671785d10b9601846f4402b800600ac717802d0062382a01cd1451bb600e471c85f11bd238bc2e8802d1c1600f40018e3b0c7a38a201cc02d1c1645146ed80031c5e172c01c8e1f0f8a35a47d288568073000c0158e2f005a382c2268e291c2a21541374031827a113471488531c29000e0018e35006200e468e4031806237a41308e2f190e322c1348dfb00b6376a01cc02b1c5e00b41698dfa806338bc13382651a3a047c6ed40039bf600ac0168e2f000637a41338030800700ac0168e2f0006376c134803185a63472001c261005a382c71785b1190e00c43df8e390b960bb402480031ad100c6130807100f235dc01c8e14805700b47058e2f0b62321c645802b1a3a015c130826704d237ec6f48ddb008600c470f805b1c6a179c3d18efd06a235a402482bd02764964176405b8b860afc865823d00160cec817403180b638547178dfb008600b470580310b621d446018d690f46019477e8ff51c69016e7178dfb04ce017a02bc12900b638540168e0b005634740188e2f0f461e9477e86cb011235a40908e1f1fea015c71a8d77209a38e42e58dfb005a382c71785b100c64d04421903f1bb6011c4a78d94824302246b48dfb0276127a044ce2f005a382c0158d1d00621e8c77e87a50d96016c70a8ec11fbe387c6bb8f870bc237a402c931d0111016e0168e0b005634740188e2f00b644043d286cb0112046c7fd8120825300b47058e2f0b623e2c2f68e151c5e174435640659c5e09841348fd31bb5018e02c805f9fca37a2021c2591c5d00ae714802b1bd238bc3678d951bf617c471c80431c2a173c0168e0b0e8e1d247ac8fdb08fe36dc6bb81dd1e71010e356802b9c5e00b470585d100be376c6fd91451c7638d40218e150056387c3d88e28808700b4705805f1bb638bc0318dfb228a38d40328d6906a21d247ac82610086407c6db85d11fb638a2032c05f1bb638bc0318dfb04c200b47058065026e38543aa8e2880c7017c6ed80631c6a047e8a28dfa80c7017c6ed8e2f0ba200b470585b10bd61e8c77e83511ad2018c70a827f00cb38fc09b8dfa80c700b47058e2f0ba216c42f587a31dfa0d446b487a10c72017c6ed90531f7a35dc6fd80f904fa04dc4b3405f9c5e099402f87a3023d017e0328e1500da37ec0168e0b007a38bc1328efd0d761e1c14f82530f4218e40948e350ef6017c70f8ec11ad200fc09b882e80bf09144008f871aee017c03141299c5e09940168e0b0b6200f435d82310f0e3bf489e91311bf6174410d807d07be3fd4304846905d6387c254831903ce04f436c81291329094e08f8e2e83b3167c30d40659bf60a040324121893e387a032cdfb00ca387c09e849e80cb37ec0168e0b007a38bc13285db12ce04c428840639bd238e454b902c80c317c471c402d9c5e094c0318e1500ca376c01687590f4a16cc20f85cf0bcd00b609080611a3a094c2278e1f1c52107c0318e150b9e00b47ed84771b6e35dc2eb81311bf504860328ddb00c23474129844f1c3e018c70a84771aee04846f482771bf5019671d8253083e018c70a85cf1c5201946db8fdb0eb21e947f4406580c23474129844f1c3e018c70a806900ca37a41398fc50bbe14c2032c0611a3a094c016815303b238ec2d78069083e018c70a806504c21622031c0611a3a112c1298e2e80c338bc0168253083e01846f480631c2a173c71d8e2904ea376c13490990f1e073c3d08db71eb201d478a8f2284eb018413a8de880c3018436587a504ce094c20f811f9f1a38ea030c05904ce094c20f807d005a0aa46ed85b3005e018404581c9023e11247148e15039e36dc0a98e3b0f1e1e84032863900de488c800411f9c3e048408f42a9855200b2031c07900c509d601685c504e233a2137c47f1aed018e129841f0892387c0318e390b9637ec1378ddb04d200bc80187a50d96015c6bb82e904ea40aa031c0631bf5094e01682531bb60aa62c4827b1bf5094e1298de9055209d46fd4253880a0aa42f48e3b0b5e321464485d11bf60a0468e802f00b238a482582530f461e843d286bb0c721b2c3c3823104a2022c194832d077e0a1c0e78ffe880b0aa46fd82810db63472154c6c91bd20aa468e86dd0bd200b40278e290cf236dc26b90c1208e01d42c68f23080a15a426584ee8dbb072484c84d71c291b261548d1d005e17a471d85af00b21b240e48e29088e3e9c82546c98552347401785e91c7616bc714844720961e8c35d8dcf046119e622381cf136d0aa601687c903be019c0368d771c2a37ec66d82a88bd300b413085891bb609a41328d1d0d9e37a22c4c5c519d109662e785891c2900e612c8678805b37ec7178d951c5200e468e8447005a38542c485e91bb609bc71d8de90b5e099c7ee45e99c5e37ec0168e150b1238a401c8d1d088e36542d982690bd23f746f445e99bf600b47f28e148b1317442e58de91c7201e4031c2750f7d00b671785cf1b2a38a401c8d1d03a2111c0168dfb190e018c6ed80511c7616bc25f87af201a099c6db8de900ea0bb2031c1d1213100e671480631bb600e470a8e2f0b9e16242d98dfb05023ed471785cf008a37ec7ed8db7203e402422781310a22387a01ccdfb050238a40318ddb1b2a38bc6fd80450b12112c03680a9026e35a40988d77016216cc01c8219203e36dc0a6805d0bd2) (ReplayFast.packedGroup 6 0x1d4e39881e510d91d463e587771195019603290ef02fe05cc34847498c5a427a373c3611046143428486e712211d1e28489108dcf154433a83e507c61b9c0f283c90e621c443c587dd0dde11e42bb46e78dce0f0c42f86ff11a51b9e25685450aa21b9c3a1876109a606343a38c2510c11d1e256856925521bcc87981ba8dcf1e2437386ff105622d237fc5451d6a15a4256817b031a1bcc87981bb0032104425446f38ad212b42a281e9041e3adc5f981bb07063f62373c82b10b511e623c869480c303c414380608dbf0eb48454065836a43b4877806506fa0dcc08283db259a0962367c5690d22083c3678bf28dbb1a4410746db89221fca36cc04f2156213a369ce5b109d1b3e06c81ba86c31254499854f06c11b2695787848d5b12cc0dc81791e5905de0bb86910446083234cc691109511c61ef83e308e11a46082810100310d8e1e5821b04190d861f283e30aea1a443c5836306c21cc2348c3e507c63d1c1b4836b1ff119e60f38fce8cb70ec42a389411dd5182624a89328be3091c1a745ed8d3e2512262cfb91dd6392c0088faa88db11b434884c488f311e488d45a390da20241e485a28bd33eac826869c8bb71b9445b915a8b9f15847d745b18a3e169e270915e8a23001c29d449592061a8c24a44fd882a105c2c6800b0805130e2019310892b1a9424a894510da24fc33b855f0b9d12562b284950a22188424f848707c20f8c83488ab128a4204316855b2109125628888eb092a244213bc3ad1d4a03741ed80e504ed1256352849509fa24fc2d383df07ca1ddc32a84c289fb17a424a85110b62208c27e86a5128a202449f9069212a22ac44d861d022e183c3168e9689fb046c1ef83e10106344c700859b1c1d12562f489110a2213f42ed8809092a21242f5c49f1f8d13f6288894511d6142c41183bd09fa41a41f188ab124243bc07884890c5a41e22f4c9450cee0f8c1f2886d03ca157c398873b0d4a45c449f45a786aa232a2d1c0f70b45125624a85a68b63212441185b11221176e28888ea8b9f07941f283e30b5f437c2fb459b808a01b405345118d46144424d83e507c616bc2b280211f8e251445588490cee156c84081e30e4114461f18511090e16bc2cd89030b4e212435189450b9e24fc40c83cb189a22aa2e7c5a7109215941f18c4d0f3622ac44d83cb1966173c0cd45d1834e0fda2e7c541075a3a9400883da8b970a0422c45b187be0f940b486e72461144640485110b620ef48f489028b631a8c4a245118a2221247e3886c8b5f144443645a9916e239a238c7850c1e1f4c3af84708b4f0f7c1f1869923c9168e1f083e30aba3af4104459d8c06213a2cdc49b1011144635285108a3f07941f283e30a3e1bdc1034595877630a22c0c3bb197514c62a0857e8a2324fc2ae83990cea079420284c78e7a43f2254c569211d11fe10d821488d30ef433b8287072a2092202c3e307ca1c421f9c5090eee131c3ea85170ec220f21f4c39922f647d2038c2591fe60302031c06300e10dc60b9825886cf15442a98a6c854b0d9c152902086a307a42cd853a86770f1c2488c2a866b0ec48b2432d85f604c41814329826e0a6406042ed875a0802175c31721750ba61be8edc85a70f341838ee68553042417e427f865e46ea13dc5c504f633a2008c01117ed09f60088c968137004404d42778022308a13ac011182509be0088c5484b300441f440138022004a129c011125905f6008817c844b004448b422380222432110c01111d1086e00888e0842f004446041bb802206ea105c0111165079e00888768387004443741298022218a090c011117904460088850804f00442d44019804e004600880190dfd01960fd81fd06e614840cd4057839a074468140119106015c0084061878e3aea02bc01904160442011c5411f31004644183530fde00640088023044206443da40439a46010c72f82631aa5010e13482651a5500662d1859d0b2a169c02186f30a9e0064423839700ae22a41dc81c280af00642a7804300ae168c2ce8223044a0c24183888302420184181863300ca0eec7d5886a80cb01944804061908e0e5c1da83cd07960f644a1873b0e7a1d0c75787d90dca1d8403090b48033153c0218057198a0ec400c886b025222a418383cd1132250c1ca909f228611e4438412980ae010c66283b1003221ac1da85471e863abc39d915920c6226200cc81f079600644a1862d1151010e0948043126104a635181288087010c49e83990a9e070e0e18f3c825324f41cc8943025224c441881c389162402094c943077a070c0f8893d0fd6015a090c057044608840988ce6823f3d147588e9881cf0d5c18640898726196a038cc411abd019642392c71131018e61d8c41183d018635285a30b3a16542d3886b2342211c4a18e9b0da63a748aa84e1121e057c410891e80bf068c8d9405b86e21dda02bc335127a0e6419a880700ae24c40e1805b20b2030c48088dd076e0f4c39d87411d5e1f6436a86a31286209c36f848d246a32ca02dc1c30752039a02bc8070b06010e1db88dc807b0f2c10b403989ae13ba018c237124500b60a6805d0d51000e717802d1c162174001402b91ee066a001c02b1a3a00b470580030f463bf47148fbf1c75000e00185811c5d00ae6fd8003005a382c71785b1007238d40158e1f08c600c42f587a31dfa)) (q (ReplayFast.packedGroup 6 0x2eca325c4b10c951ede00e84b320c908d61d682348f6b0e4c8a34781836e1e0228fc0dd0a3d0bb61d6852309660bb41ed80e5032d1ec6036928884370dfc90f884c837315a41e58eb7033606e410d47af848e0d2a3cbd1dd00311e060d880188ec7122c4ce46db8a9e122c02d44a9878e12a20c6c3ad0a8a0bb40c683da8db30374060852505d916be3be90ef036a13d440d8f9700e6148c00c80b705d9162e173858a8b230e3c0ecc155109e16440ec45a3802e002c0cb43d380be1a941e945838796206228fc0e500310f4e5ec89a507a62f7c5dc88d70f261d1474c8b9088371854309802687a71a7c02f43638f260e4c20d42919962457a062c3cb05260eb43be802b06c6086c11192271d6d00ae0d781730055017e5ee80c500be1a8c4d286db134a1b6451082770ec503d61b991b880bf017c4d280f51441017e14880c500be26941e9851f15f50f4e4d285af0e821b5436c854105da030c0908f730366121c91a8f1e85231a8c062c9a50b0603142ca8a6e818b160c2d1805f134a0f4c5ed83bd123a0e6416a8675053a45c45b1873b0e7a156c3ec86e51d661a543bb86290c4a2f1c3c08a1f03c63a8c89f915b1fe2031419586b505221cba3c0cf0715f21e6c5db43d387a60edc5c743d3934a0f4c50f91e9176d0f4e1cc8253171e1df41db8af9176e0f4c85f90b88b07160c1db8b908b07160c4d245a397b2168c4d24587877a161a2d1c5830772168a3bec3ad2581160e1cc85828edf0c1476646ed8aee3bdc3c242bb8dda3d0a15bc2b705760e3a3b6c6370d39017e5ee805f13951cce1dd839925160f62339c6730ca61cca02fc05f134a1d8e5dc8afb21722e443b1874524cd1b661cc87530db20f623acc55b213d1b6636c873a8dcf0ef41db8b928bdb16d432f87b70bd91b6675787530db1017e02f86e68eab057400c4753877a0eec53a47478ce61cce3c085ec8dcf0e642868a7110ca2e42286c3bb0a191b668ba8a7080bf123c02f82770d461b644d246db97be0ef48f48bb884ef150413b46d997722f7c51086d3819a0ef498546118c221c9c34346b9a1022f7a016d17f1d8d0016002802c8d6b00143f84033800a00ca1f5c00507d5092e002824a8d5700148fe4009800a0022354c0050d711a3600286a88d0f00143994671800a1dba304c0050f2d162e002858a8bdb00143b645e7800a1aaa2ecc0050d6916e6002867080bf2694247805f17722cdc86a8afa80bf269402f80f587322ee459b91e507723f8a02fc9a50b720e645388b37078a03d402f880e8b7328842b289a50a820eb410091b9079e2ee459b858517bd018e0318c3a8b63410c35787c0891f123c5ec45af9e4e45c459d45a3876e2c4a2c3c3b91675123e4d28bdd091e1e4c3a288d11721161693b87672101147e59b907d17bd14361db8a5489930f2c659819b035e086a254c62d0916420a251c3bd072a480a24ac48b0c5a4baa23cc3a108e33be46124347879219dc0f28eaf0fb20d1c39743e59d5e1f6423c43e387924c2a16fc7290e360edc16f43e184b24afa002c3e10d3e24fc00288d111bd0016264873b000a18240f183e507c619d43fa4405833a331a1f0c945120618242a8800507ca0f8c755878d18490f7e39e8ca486c30e5c2ec42d78c2a1a3210bc4ad0ad613ca10ac3b923d107e61d680e3040506360fc818d0de6004410b8073095106062b481bb0429035606a882a800b1254499884906c2060416b836103021df4002818107c224fc2028471023612541ef8491094637fa202c0050a1a0f8449f84050922046c2d144059c9606d477590f121de05cc05b91db00310f86002893f03020d8416b850d03020d841f0851f0aa219dc4048eeb1c960f7c1b8865b0822317c202802525fd147e2a383df0ea642347618e4b1dd60dc432d806d00f20d5c82d8d0d1bbe3734131888487c306041ef83e10cb637f2286c945000a132634f893e88e31b64369881c830300140c085ed127d06060028361127e060485e88228303140c490818f0aa219dc48188cb03023092119c1ff06e643b2002c3610b62001411982d78e8e208a119c2331046143428182d7124215ac37f84ad0bd213ba16bc8f10dfe24aa119c7890cea0f941f1823310ea233c0f2855307761cc416b4233846619d41f283e308e207942a985ae897f1cec2fb44719022140c43342338cea331c0ce854f10da0eec28f418187ca0f8c3c587930e621d141b4882a800b0014481847112210016002815f0302232c1ef83e50caa1ddc7b084c8800b0d8448183990a0e001465387d6800b12dc00285870b0a1e143438777097e17548208d8104661aec3d185e71b1916c633a836107be154436d892109f61d542d887af11ea1d643c48f0703061b9c45c83bd18be30cc2dc90a9065e31423d7c9210eaa1df4238cf0721d2030c238889a8efb248427d89108eb323d443087f902ef07fc874837506e6037c06c81768eab140c41145b187ca0f8c0f28721079216c23a9c80309f61ffa373c5510cea0f941f187310f16123a36dc6e7238a1b9c48886db036a43b4877806506e60f2c27a8073022602dc10087518a463e5a36dc75106aa154433a87530f161f2c2bb87770db51d463ac87508ea70f941f187528ea31d542a8867507ca0f8c39887508eb306040ba90cd04b206dc04881e08eab0da40f28c0b10b5) (ReplayFast.packedGroup 6 0x427c8b587d902c217d43058a930c5211cc33286710c8e3aaa419c01f142229941cb8553077620cc7a348a39146188c84f48b78f1622ce7578f4516fd22c618388a303860ebc77283e69123033c6b0401f803e214a431c4a50e6116763c6875b0b3a422200fc01f0ad2008414b461b8cf615a40f584ad0a8614ec61784cf075617042fd861a86c71b9444842398a9e05161b18c24803f007c0a289b4803f214c0a2801f0ff608e434f85530aee1e3475988948473007c34f8297060e051400f87fb0aa615dc3c68fe70c5e170c4589225044208e443148b1852e1fec7f3862f0b86154c2bb878b1d5e3a6c0ce8cc710c9007e429814513a20514459801f137209ce1ca87fe803f0514459878b0fb2433c3118eaf223603c492b819d0f261d1414b856f05260c1c451837d06e622c432588b701c6007c76c82730836127420784f4916f32944d848b191661e2c757911b01e20a5c3ec90cf0c46228c1b983070f1a3acc45880e31db2180c45ad2a1139d22ce2a987fb0aed0bd61ca8c2c84e73abc3ec8f1313ce0bd40a1827310e122c63c987450bee244c4d948ab9476183c53e4145828a214a447c8371c3521c63ec8eaf24ae279c0ce91de903b2554069895e828b22344588145052e1e4c3a2881d1fce1a7c245862f0b86153c43845c3875a038c1838ed90b86185a40ec7930e8a1e34759846f228e20741ca8a3a903b212c4158a4b075a038c1838ed9003e180c9508a7d067e20722e1c3ad0526038c2e1401f8526007a438c87111a228f48a34871946a1bb452d4631998e21443db81bc820f040c0838018828b0514455888f1119051644688b1052e0c1c149856f0f161e343b286e511660f347f386230c6221c407882f9028a030c97389d8828b051409f849d0142483a459c8b1109627643c987451eb522c62a98c250aa61e2c3c98eaf0e8a3d14980880e915f3c4c1b98ede90670e5c41990fc9157154c612878b0f1a3abc3728f4511250fe61fc84d4895303c425448a98c1e2f9a452c9ab0f0a25c2450cf8103f5227e06789d2913b153c238489b8f1a3acc44b48998c5a29fa44bca7d0f0a28ea44ac9b90f0a273a449c80f07422b52448ca0907422b62447c78d0dca28ec1d089d8911b153c612485b872a0e64576484d909a216a1b0c3c106c10f8600783e0911719d48a54871891621c2435c3ad10d5207e248881e911313ec60b488589fe3122425c3bb1095166e225859a90ab0e9461c47bf872e3042274c4fb09d118f621d863c8ed30ee41db8b0e8bfb0ee41dd8a4086a30edc6574297852e00942fe888106a22c948d78bc086a30d444408a648bfb22041a88a65164a006c34f8bc287e70e647a3435191020d4414b849113310d461a88881052e17f4442854f0ff61efc35686ff07e61da41c98f47213e14243168b1e8f7f153c4448bc30e922c922fec7fb0a9e2c945e083b90bfa284435686ff0f7d17f659283b910361a7433e856903d621545d984ad198e21445bf84ef11a2103c2fe930b0e7a18dc29280c30dca17fc74e815f09aa0fec34880c1003122261cc839714251d8e248876286a322041a888888ed32d4c5848b5d0a121da2444c54f0d3e2f0c5928a110c5a221e1cb909e910b0ee41de8b2891070e5c7a3488189160a5e2a78868852b0a5414b845e90fb3d6c51547f1872e451a379c31720f50d462b4867b06a11b3e1ca87cc825f15a425686cf21e6041409786788d930e6436446cf8a8a15a437980df17e51ab62b486ad0d9e037c06c86910376083a367c5690d5a21f434c81bb0d221fc21a8c5471dd643c442986cf06a224d4427487f9212420243ec3a9031607ea3f8ceb706fe1fc45f945fd8ad2103c276853b0d3a17f431b424384860134024881c8f9300fc3e4486f838a3d1a324c64910dd0f1e1e183c690f718b44b94879808a101a43bc40f0bc50f1e1e3897290eb1c0c8b382ca90e3153c82e468b8d16184c832486f8cfa23b2435cf750a3d134625684d110d6029a436c29501811346022804109a121ae034806d211d0fce1f98bb490cf170c30b43f396ba2f141f989c683030074007929103010cee19d8b2e90cb27244e789bd24fe26c2431c9b1251e273a430c58d1fed14de29b864890bf411c8ef485d9836389c2608e008feb11543fa8e5b0595170e16785c305910bb625682ec8c9314d4324838e90b7006428f80c08db30a5436c45738a0e15ca42bc447087634e242ac83d1df24572429cca90a9e207c4344851895a13bc03b8fae908f48942569255108e106c20784ee90970ef41db8a5c90931e4c3a287b5101d211e2568543075e20848308194908713cc27781b71f6120ee0b788e6906340e4166403d852600f2417c3fb08a9209e0228e9e884f209c4178425084d20be708843f1a1d209e6fe8e0308663432412c045009e078216bc3af05ad208e4a6895b12a2059c4c1481f89162662059c67d052602ca40cc58d080d2046245899a80df01bc7854809875a0f6a401c1b70362200a403c0bf08bd200e28f8eea90030c8c2cc8fc481df030c07747ff877a3cea3fcc523204d1fd676684548fe70a4c18282c881cb0374072447f879611fa258c4b109e50fce0b683f281cb03940dd47f18a4a030211ac293060a08d23f7cf0f209a3b9a3f5c84f0c2a184c32580268f93010440e47c58836213a3dfcb591816))))) (q (q (q (ReplayFast.packedGroup 6 0x156c31680608bb32bfc1ca80870d3e2f949008b948b8713fc990451b9d5e46d2240c51b25a5090e1d885472186090a18ec6970ece120210fd1ad043d0c0622d889485bf18b430f42dd84160782083c3070526041c4164087810e2efa157c30705261c620a6c0e30d221a640d9884c820f0eb43be80e303f6234c0b98106816705fc0fe408781661a3c35380b3019a23640a682af029a4234512868f1162021c53b42afa11a28941cb9205167908b633b84a70e421a5a0a6c3bd045a0534512426d877a4ad2116caff072a392c180815f16d64a9c5ca831706621c8c887414da58e2bfa043c397077a4b1c57f8307172a474c8a38bd910e21cea004c39724f900161cb855f077a19dc1ec87e90e761cf43a092e71d3a3abc3ec870f0192034492b8209219e457c0a6805d000a18ac31382db05ba176400486c70d620d1c3228671063a08b4136826b0bca021a059c0cd11aa0abc5f282df07da29dc2ae80b30de50b7e5ca8b3d17c60e642e18a771f563ee41ab80f1033a2a8c16f88be8b872e545f185c3144a233459e471999560f2c08481af0366043c0e188d28de7233c51245c3a5960eb48a980e3179e1bcc5b540b3875a454c2e180b301c6167c0aa81fa855f2f9446a9251019a2bfc5f1839511ba0fb453b81e5172a236455188af0aba28941aa8b6b254e0c5c7748655179e43a406187bd055e129438c888a91bb2354928861d11b20c346fa48d986ae033246bc091003122c665583cb021206bc0d988b091ab1a7c5f248d3813a0c2409f420581e208140f048cf972a2f8c467835516d5233e1cb927f0b020d845e7819d198e2f62466c39711933d0c75788bf8e761f3245aceaf0e764c02457caff0b4a2f8a10fd0fd07ae0ee451f421d843a087c39744b9816e04620fbc4b903ed1e0e22d88950f95079e256853d0aca1e0c659810b0372079c8f186789143486c3c248958aaa438a240c55508b6122424048638abe079433b886322d1220629e84d290df070c16648658bee1cec457873c8fd30ef47f1473386ee0a648cc472d875245040bc825904011b4e1dc83170fd21b3a234c31708d1181e75490b48be30c1c76c45a9a5561cf2066c9cd0d4a0332286d04105a1140e73d8e8f087a352a247cf191f0e4b42239c5dd1e1e0bf21f1c3850681033606689cc8067053401940cd8d460332137c3ad04dd02ce0f483ad016503364e880cd138a273c4e683e312a61e6c4dc8473136a09dc2c289ba88e71ccc4e743e3939e0e641de90951da62252167c19d0b9d03364e289d1019a254c36989b0819b03344e789cd136226fc1de82cf139649ec83642cf939e26c483489bb03c619dc2ad845b21021f743728eb30bb61c4474e91f509722722066c9c5136a0b3c4e88953136203341f142cf936a0b3c4da89d1137e474c4e542cf859e273c4e889b1073216941f1801b239e26e406189bb116a0c1c8e542cf93a227344d885a910c9093639685f0829f09344408bc10ade007c0a7848f0c0e21bc237414f83aa0b3c440801f0c0e053c1f9c67d079e15ac0888fb9243e3eac7fe8e49123602f434e414f829e153428184730a1a0fcc9878a668a1b32b4529414f97762dec530850d029d181e45f8881188e1e4c3a2860710de1fc4509486f988e1e4c3a288d08c0f22045bf41d5859e1a7c00f81d507a6140c2a688810c0e2d1c5ad839925c1181e1e98b7f0f6a1d0c3b08c4683ab0754126c69f059d0756167801f03aa15ac46488a11f7200840ce82cf0d1e220400f824d0a9a140c3b4886e849b23e45dd8b7b16aa2b9c59083bf22d60fa41a2860b0c0e193412685b907ed075600f888103aa140c46784731199233e5a3930f14892336281854d07263d1a0eacbbb16f629845aa839f03460752465d2f324b206fa464c01f11022ee4623878d0dca284480c8b58859f22045e18881003e2ee45bf850307860b3a461c7e30ec2207c2b848c1a1022c9245fc881003e2ee2275d06d034e13aa45ec5f50bd922ee14c801882230eb407181109067153c41948b98faa1d844464485a302121245bd31717a504467dc8fab1c9204440fd47af877e1eba450c0e3075a3ee49658e491141089e2a982271849228e3da846e907b0e541c98aca89d313a455948338e861d8461246478f161e343ec8eb320da25b43c2899089d719b42754631a10225ea284c78b0fb241b423744e98f0a2ce2167c66d1c890a96245866d09d1043e084924b1955007e087801f13890a5e1de82210732473c1a382a52229088639d9158831f0ef41db8b82821f214c110801f052e13e4167810f0d3e3f9c42d862f0a9e11cc28485670cfa07a42a28630821f0b3c14b84f9003e063c5778395021d063e14b801f04420b3c27c85510c8e0e5430d8a37031e22dc41e8ae48c8f007c110829709f211bc9008a648a133d1c2848bb2821f191c534810f1705191e1de83bb14d10b3e14b84f9052e088400f908d0526038c1d68307059e180c239916b1781186e1ca8393157d11ce1db83bb14a50fe61dd918a85e30bc46f7422190a6007c50882971066007c239839717860d4430d8fe7244a301c1108bb30a9e21cc79e815f07f2009230dcb5906a23052239c39710660a5c1e581092472007c2a888a308e6186c489883d176511ce2a88397122615dc41e83bd09b223fc5e08aeb16fe234439d873d11ce) (q (ReplayFast.packedGroup 6 0x53c2c989b1029e007c1dc89cb138a15340c24593829e273a2a1c8530ef2150c1aa85928a87150c1aa908d0b3e053c4d8459f872e053c00f89bf04da272a2a1c3550b26150c0a7801f1362213c7758603018626e472089cb101e48643894543872e150a2ccca11101e28841528a1a8b27053c4e84185872e4c2c8b584671e7905d60ba818502ea06d404b81e08a8718b42a8909e8983283c7be448981f21b5a20dc0bf0a7612d42cc859f0ed90eae5b9849516b10c9e4d1906d13190c862b786830d4d0ace33a839b01a60acc3c287cb0faa1cbc75083268567183c06982b30f090afe1dd8008855b1894314860884cf025c0ef875484c30e7c33a82ac843f0c5c1238f7b0356421a106c3ab1a4a39341338e4280c32dac0308053041a087c183830924a22a145528aa707364be210fc061041a2a8c185805324a22f8c1cf86890fae1d1430f420d84c2087a0e3c385057d021e007800b038d01861908061010e11fc1f38fb908360c24106447f826a3eaa106c0530d3a49441e781eb0cfa3bec10684570bba01dc31b841d0bfe206c191838f072246548538be28837021c2b58021061901860298061043d0f9e0988faa87570eac13282691a590eae73082631aa90e161c288570a050e1621a8441088634f21aece231a2e07446c74087810e0c86185821e85af362c6bd81cf19f90b066a58e85085e350215fcd3b1a910af60278402841b0afc5d54087810e0724106830906b106fe03b81be841b014c10682bc857f0afc2448bbe857f353474984471d210af65b68ac516ae1b24585427f801a4462135c0990126006210fc08703920d62106c393167a087c53b40618616187202bc1531ed1014e03083af0cf61a5c33881eb00a60a4c18385a102120f2c8c883e705f2470407081c30bbe01d420d847f0a420eaa029c0870d62018434b8671211a1a7c029854304d60afc1068b9509a612bc13f82bd0582095c85280751b42015c6be81cf19fd0b060e48d971ca207340e88dbb2422349a13fc9db154e09fc54f42bf80c21a5c338805304d649542a1808703920ebc33d82bf041a0d041be84d325ee14ac350420d80c21a5c338805304d61a7c846815f041a3a6439d873d0fb21b949378e9d144d0af63158247237a2cd413fc39704d909ae2b48846841b28144738b9680a71a7c04381c90d62018434b8671211a0ebc36392370e32014c106826b2082101c16b86150a420b2c1bf86f284d7018434b86b1010e423434f86c7246e1c6435f824700a60c94135833f04fe1eac12b90a500ea16dc27a84551b422e9c27f8ba284ff39547278d97098239447298e5717a210ec33286b684d701841d786970d6219c4043908d0d3e1b1c91b87190d7e091c029820d04d60d041c282c9018609fc3d590a50b6e11549858a0a84ff38f472a8e4f1b2e39447298e57087609fa135c1c91e96064c00b82571caa393c6dd81a71ca2206c25d8bc6841b002c070823704ae0b241c283410082347a029c08700c219c484686b103921a5c34f86c7246e0ebc02983ab0a420834160904104d61eac8528455093a1fb45058ba302d21a62135c061075e021c0e486970ce2423402983ab0a42083416082bd0d621b1c35f869f246e1c64820833f22fe08a429182470dba0674190807d04d61c3438787290e821ebc1ae861e8643378c19081d11a110c863fe869914310b061608f4b06820df418f872122fd0b060cd837f05a204b4107420d8d2e014c1d585210a46021c0308671211a1ac40e4869f0d8e48dc38c81eb075e19ec00580e1046e453c12b82d1070a0dfc1a0819b02be010472485c7234634842778927081e1a6450c850b1415014e04380610ce2423435886970d3e1b1c91b87190d7e0ebc30a82c1057e164c1a0831506fa0c8420d8053080e08343d590a508aa12743f68baa841b021c0308671211a1ac434b86c70d3e48dc38c82bf075e164c1a083150d7e0b041be83210836014c18f8691041a172403b929c8b93018416082bf0d2e164c0438671211a1ac40e4869f0d8e48dc38c83af06820c5435f837d0642106c029831f0d221eea029c1c90016095c2e48e490ad21d9c2dd805302623ada3b3c11710ed1726123819b022e15a43ef8e990e761ca43d781a7039a1bd46ce459380c20afc1608615010e42340e486b10d2e1b1c35f869f246e1c641238767080e4bbc0c991a3002e106c12b85c919ce04f42c947df9cba36f40d386f48b27377c6f28dd10b26356a3b3c061057e021c84686b10d8e1a7c91b87190016010412b8ce68dbb057436e46f3859a41dc07086f28e43487c0e1471993b6301c54d46f39e96066a363c9f1165a465460346bfa32a1afa338c6710d3e29dc0438b9517ca47c490046bf940a301c5c346b186a61a5a34ccc0711ce2f4234bc0870ce21a7c93686968a1b46242864295852a14ea34bcb6b182a28920bad0ef02ea1a42338d08d00c10b7e1cd828705bd03b698480ec88e711cc78c40ed81da082c8f1460d82061832322c487028118ae59f8b97048e2a9a030c061177d189e1db839524f1187e1ea87cd077a2cfa073c0e718b517962af926a8bb3146c39d406195fe0184512869f17ca0ef49634061972a176453b84c517ca021c0308bd90cda498c0d3855720da2dac3ef87890d7e3b245e740619dd603648788aff09f215a40dd8b3d041e) (ReplayFast.packedGroup 6 0x16c3c98aed0e8a1b3a067c54d017a01947d580b3003e03c426284850ed2302c59340b380ca0fb42b78fab0942207c178869c80cb019406780b306762f52032c0cf016601944d1897721021f943a286cf12dd033e12c8491016602f403288fd07a618ec15280cf0562063c1cf83dd0f161e343ec8eb320da1a245bc860f15a10ac603280b3017a18ec1528bd284b3019405980bd0c760a9447e83d312de265c4d087850f961f64193418f93062b045a9879b16c1033e4d18bd715ee1e6c5da40b380ca02cc0c782b1019e0f4c05e90ef21da0dcc3a89196819f033c24884fb003e15442b8805b0f161f648368b1904b22b5a158c2b1017a019419a90ef07a63bac0c7849109f615bc42792a3094239ba158c0bd00ca0cd487783d3031e02cc27d855111860f1c836887b10b1063e0598065017a23f41e984fb0aa2207c2848570819f13ec067818f10221ddc3e587d920da122c4c5418f89f6033c2a8857100b6191c4cd40cf8c7625ac4c088c5130d02ce03280bd0c7620f405983d321de43b447e80f1066a0ed400f818f07b21cf43a08eb30daa1d8c0928777160e033c5e2418f856226ba059c065017a02cc27d854d031d0ac6959897e831f2c6c0c740b389f6153431d80b3054b0f2c0f5867b1c9643c477583b101d20a642c8418f8c7620f47a340b3816618ec41e818e816702cc02d849118c2264a0c7d2e1173902ce31d883d25c22d3a032c0bd00e2007c03283930166063c57b8af104da2b420c7c07100ca0a945958bb1031e1b245e542a580e2007c597818f054a2e345bc851317150a961c9826d17ae1b245da40b3817a01940598afb00e2007c2a784fb054a0ac41b1908110fe1f742458eb30eee2bb21b1cb070db62bba158c54f1dd6030c575848b0b3a15c2152cab9155e0a9455640b3817a01c400f806501660ac40c792b30d9e252c5f042b180e2019459b40b380e2007c2a784fb0166063c158825986c6122c462825886c72e0c6368b80856313ec1c9826d25661b3c5e290b30e85096643f8b9c831f01c400f8eeb01860a1c1c986cf0e7a1c54158884e816701c42378b43054a2c92038c02119560424290852d036606bc12c80710166006205ec0bd06c6267c50d8af51d460edc5c440bd86d2063c7d5863b079e1a7c34e83b31f2e02f429b436987ee0d8c1e9854d09f622243c686e506d2497c872836b8c762b1a1b4c36307a622243c987450f1a129c23887b513c21ed41b183d30a9a45641b4836b0e22116c500447186c60f4c44487930e8a18ec4ef9159076e27da1fbc363134a22243c987450f1a1b9431d83f724be26121fbc9570f6a25620c7c587031e0fdc86d8af487ef063c1b1899e873718ec4c490db15950d8e1b1839b181e2f24238839b06c60fb400f8fb9181e0eac0ce8b2f077215340f18b8915ea1b4c44183f709ba319a238ca1b07370d8c1cd83ed003e497c372873d181e1e34444847087370d8c6078a2106c60fb41cd4363831e0d8c2c386e721da0ed40da90ef003e1684379d0ed06fa06d487788e702be43442cc81e08b43078c5998af7171a1b4c43985a118b51b9e00f81e30dce2f345c28af108d22caa373cbd50d8e2b442518b108d8f41b475387b48b0f063c50d4363831e18ec47e8329195604240ce83630a9e161c5d88af10dce4b1a2c3c587077a1b1c2bb8487100a0502363c78b0f1a1f64372906d25ce2b440698b788b0f2bdc5c68bb5076e4b1a1b1c9f9143a280c36e8a16831f063c1b1801f24be1b9439e839d0b0e43b41da83d68b33025c3484587803e497c372878d11121cf41ce858707ad11c63da8b130d9e2b4a1b1c6c7031f166447e854f0c76063c1b186df08e2497a36fc63b08f22b0a1b1c8890dbe1e341de83b706c5063e0c786df177a20ec5aa46df872e1b5e27d8f468b3323f42cc439b8a9e13ec7d580f10736121627d848b08b615c43c5876509090e6e00f89e307361b5c3a146dd862e3dda36bc7610c5615c20aac9e302aa27921cdc39b0f9a27b22ccc59914550bce77d82f28d8f007c58d8a2b0d8e1f943a2882a8d8f42044f946bfa0de284235bc7cb0faa3abc75086b680671b9401946b7840e00ce757867503ca082410e80328d43296c540906d14e515d635085748d631e34759889714c91a8653584fb14e10f962a987ff0aee0eec1f24697913e275c51b4329995606cc0d780210a5a04241e58097013a088c19486968c770d540a74263833a1602127c05904c618ec127414f829e153c3fd88688d333c5c7eb442d885a3a2234bc8bb04b901ae03580a4875701dc1d54671935a28ac86d8b048c6f025c46b462b8916284230fc8372489167e2cf8b0c8c2b141c8aa461183561602304c47d0e6100ce02e803303e50f962a983e489532b1c5ac878516e1055625490ee805715ac1e7867d03d61df41d6802b15d2086c0fd838f0d3a3bec0aa45ff892226121d5cfad0d3907562da8610803f007c5868853003e07541d585ff1f562d643048ac7029a27f2304c45b0916153c07883b9050e460438f45ff803e0ee45ac854f0bbf122c69843ab803e0eaa2e4c9df158642f427d8ac0829b1b7c831877d02e614940a645b786ae2a3a2d0c15f026207820eac01f03aa26f200fc01f0b3f0d540a789ba8b271f642a1cb4320da2c5a1f9c54f184a2ee200fc8530a861a7c1aa801f07e6))) (q (q (ReplayFast.packedGroup 6 0xdac2a982a715be124c2bb87930e8a1ed456942a780b602e40d4863b038a0eec2a986111e8e1404566421195ae0ac45c442098c7606a40e280b90aa6016c5738611159d06a605980b900b618ec85e8e4b1dd6057c1b880c303521a7c8ee820904220e4c64f42118c762b041938abc8413186c5728acf15de2b6c2838210835306a424580b300b602e41dd820907264c7a139c56d0aed08260f8863b0b922b0c15a81ab157506a605990bd0c7602e41dd855300b6186c57286d715cd02f60c190eb054e3f3c1fd80d90f0102e6104805b80b609cc0d4863b01660bd44c288331145016e13981a900b602f405c88330f6a296c3cd8960817302cc13981a90c760ec42a3867b03d246647258eeb017207641c783b510664562139c1a9194209ca153c183095a07fc7e781e106ea0364048826684e706a4139888d00b6226a139c1a9194202cc7258eeb06e209cc85e81a900b618ec153432789260fc428383270f1a15c428c851708d90c9e3ad87710a390a9e725815f0cb60e5434f8357109647741eb873d0e861c8c3b083270676124c15383670aed0cee5288a2d062e1f42193ca4f148e185452142a7892615bc1f88507093a39e20d4c0b304e647140d480b303e20a9c5d98bc105e719541f4880e84871ddc28386bc835318ec059827304860bcc0d491c9133106a62a98395217a392c775865b06e21a7c1ab858121fa1cec39e8723035211bc725815f072a0c5c198822b153106a63ec8055072a2d745a38a93102e0d1c1a4866b0cca06a42088f0f05120a2c6e483eb1bbd0bce02d863b148a02cc725815f072a0d5c5178a5304560c5c2d4914684e709cc34f832707760bcc1ca83270aa602cc19ac61108dd0c9e139805b0d3e1ac4075432186e2392a153c63b16b109ce153827285e72ee46468bdc85e3474c5bf42a7816642f43bc427384e602cc15392f507e50a9e153839517aa13ec7c9427380b64c1453f82730ae90ac641a8888854f474c2374253949e302c536420980b628ea0a2c3bb116a0822073c0e70aed033e37186f88167094c05982a7019e2bac4199300819f0bc406783970776154c2c092c7033a331c5dc40cf828a0ac41dd80cf258e2f0a178c361056109661cb825885632dfc44e8892854f18ec4fe8a111092223212cc58109c20a42129c05b1476276453283a10dca063e3c680ea82ab3abc3ec85a724ad033e1cb87b507ca1cea059c0cf016605140aa8aeb15ea227492f4155819e02cc1dd8155258e2eca0aac0b3028a497c372873d0f1a1ed462941458c76039c4468b58816702cc086c553109218ac2bb40ef8dca131a073c3970ad9033e02d863b1496039c06740eb911a2992073ca6b24be1b9439e87b514b1033e02d89d8817b016c31d8a4a80cb06640f68f8480b702f41e7856b00ca016c07382a700ca207c077806501d6039c05e856f094218741878e711ad620dc7d580f1019e3c6c3ce8aea81cf02f402d80e70306094c874804b09a9039e032881f0ade128407380ef021a016c085820b017a0514129804509a9051605e80650d3a49a430e80eb2326223a077c69f0179039e7d580bd80b602f40328ef307a502f602d856f017a42f435340cf942227a43cd8a28817b039c03280bd019d039e032881f0ade12844ae80e7101e1b1c05940e781d627ac4488a14819f263c86d8ad4817b02f43638670817b18ec1cd83c30cda17fc8a640b38c7627f2038c3ed02ee01c2032c06507da016c0bb863b00e33ee40d783cf1f5619f40f5869f07660bcc34e40658642019456a8065101e01c458b8cb716fd01c602d80211956042429585210a5a06cc26984cf02be082c1f78e9d05321ba4060875f01de2dfa032c06500e202cc05e86f315f502f602d817713ca13e40aa80ce816701940388551016602f40f183c30aa21bcc234930b258e244c0618b210aee04241948644817b0194038805b017a128c06740bd82ee02f2067c1771de627ba05ec4f9144102ce02d81770c76007c27c89fb0dbe2d52038c06500b601c47798afc80e3016c03280cf017a18ec03280b300e1033e0bb8ef3144501c600f84f916d1019603282d5003e1b1c03282d5003e1534038814515dd01c602d806500e202f616a801f03c60b5407386d280e305dc515406580ca41b43f287450f6a41b43f187610fba1b942a6863b003e01c405e8c25157d02f64fe83a116b101962a68065173602ce02d80b316522d1455c90bd13ea2c6c96340b3816608e457740b380e228ac059873d0f6902ce37283a11785019631d801f16ba2b2c038847913fd016e05e8065181e02cc262805b07a6153440f8bd3019e1bb457a40cf984e2de2059c0cf017a0194262805b01662f4c3648af4819f016c5d940b3817a01941e7856b243e3ee40d78fab0d220f841c88071098a016c5588b1f16622c4430783b7214d016e05980bd00ca3eac0788c0f098a033c1e98259003e016c27d854d092212140c7405b89f6153400f8491090a016c5934259817a019460780cf07a602cc7d580f1098a13ec2a6801f04b21214959899a84b325f44b488c512e9033e05e8065098a303c059801f019e09641e7856b243e3ee40d78fab0d220f841c892b117b909665898b2116722acc17584e908b6122c30786db097a1ce2067c0cf0a9a02f40328fab0166007c07884c5090a4acc5e0418f8ae2) (ReplayFast.packedGroup 6 0x156404dc611172900ae0d790dd00562c340d790dd00560b0c05c809b130a41f456340b9858602e40d790dd00560cd423d858514890cd60d790dd00562612161c1af0d4643740158b7281730b0c0d786a321ba00ac05c86a501362dd483e8ac8817306bc35190dd0056136435280b914990b0e0d790dd00561a944c3429d803e2f8a0d7c01f005603d414e82dc81eb007c5b540e7803e0a72015c2c3005606bc07386a301ea060c59986c71621039e0d7802b01ce1a8c3bb85930f9506be01582c309b206bc19a80f503062f543638b88866b4acc073432786e6465a07ac5410aca1f0407a83da8057007c1938b1500561b1c59f402b803e0c9c192897901ce0b0c7d5802b156a0cd459684c121d10cd600f86750caa2c8c1d1907306de1e0a193c0e70d060b0c353801f07723eac078846f25661ed439d871b0d3a188c7c48bcf1e0e2bfa073c0e7064e1a943518b190d8e2d12193c01f167a039e19382c3064a0cd435286a301362f9c363907d15ad026e7e38565075a04847528f070efa037424f801701ce026c10d807306ae0c443fa41af9f7206bc1e78fab0cfa15042b281e9237240a4874841a866b0c9c19a801f056e1b1c2c28b7c8677007c55143358586007c2628be28117107c045432785ba1a9435189910d8e26ba161c2c305e61a8c53f82f58d8e2962179c01f14ed0b0e161839f0ab20cd216ec01f134d0b0e1618b4105860e4c17982dd0aae32d453e42dd87260b0c16e86a317cd0bce16189aa85bb007c4d48a790ab232d2161c2c30d4a0b1600f8b3c85871a9400f82c514ee007c2ab839305850b1600f82c50d3e29ea162c01f07261564161ccb5134d0aee00f8bce856f007c5f242b586e6066a158c6c7131d03ee3ec8eaf0cee0f2488d9257219e457c10e80fa855b374c1ab816e84b31b1c407423f8d8e11ba114c2ad047d087e3368b7e84130eb428f8ed8803f007c429418f82da286a065cf1b1422032c575416f873a0c941148ecd22f205ba0c2cf9520b607f20b7c7251ccd053e1e2821e81cf088c10740b39de2105c032c073027d016e4a5810c803f007c0a740259132290200fc025003e016c03280b30d3e23341dd855316820614592402580b6039c183801f077602cc0c780e7003e15bc353805b05260c1c2a980b30ade0ebc24e80251e0a15dc078878d0dca4b9c06185f10592050c04e809706aa4242073c0e7003e0eec05983970aa60f6439d873d0fb21b9496781b324be03fc2cf40e7803e039c3bc83bb016620840af887280cb0c1c03240e7803e0eec05983970aa63e4c1ec87430ec205bc1f9406580ca039a0c7c09f0411039e2a980e7016505be12c80eb86c22e6a032c025013e0eec10480b2803f016c0328307056e03ac04f818f003e3ee4607847f0756115a00fc05b003e02cc1cb8307163621cc1ec816f0e761f640d9cb2f21022f520c7c3510a9e027c059805b1a6221cc243815f03c206cc0d7845903860fec348814081d7016c00f80b3060e15bc24e802501d60ad41dc854f1a6103ae02d8307039212dc7798e1705761e441f385e91bc23444706805908621acc00140658166016c03282af0562063c075878d1dbe0e9c535927f1495063e0c7805b0dca3b7c9478e9d05860b140af84d506ae114a158c05b055e29f402d869f01660e5c15780eb0f261d1442583d680cb019415882b78a9e02cc52083b90bbe2992158cfab1f720404111809705610ad658e854f0ae62cba158c0b300b6007c1ce854f06a23cec15a406580b60194192801f0561019603282b19482226453f82b125d50196032809f0166016c00f839d16363cec15b4065816607c402d800700ca15bc24e8025057501967cb90ef00ca12cc2cc42bb822e387427b86f50a02385a032cf9721da43bc2b48ef3054e148c29984b306e60dfc082806503864a9215bc54f056b02cc2bb8487100a0522070c1470292040408280e104460b72158c48b14c90a9e0da81e0844f088c899403380661cf207ec45b090503ee23e80fd01f61cc435484e50c8612aa0a6c13f059a027404b8240821b0e4c3e640b3821a016c783908d020e454c0a682a70562089c5a080b3165d0ac65928bc117660aec3bb42a78b3e089c5ac414d821a016c783908d22a605345258a7d05e629aa086c2a7056204344ec42b18562016c15789f3054e1de47dc819d101e0d14123835713b90ac650882b10d3e28aa158c05b055e12544f942a786aa27f2127c02f049d0a6e821850c84e70eec96342638aae13aa088c14d0221090e00082b68473154c2f2403d83d600f2108c67b0d1508261cb88f283db07b43db401f855e007a0d4c323053502f6372925f17a502e65a68b6723a62dd2059c8b90eed016e05e8243016602e42a9805b04121e4c3a287b5035108262bb849712e106a602d8ad4817b016c57540b38166016c0d482090422090c13180bd04e608e45684273960619541f4846e84c7090c1088209035202cc05c805b238a098c5718add0caa0fa456642638c7607142a9849304e5090e31d805b158d084610481a90166016c31d8abf15da084405e8ae50caa0fa456742118c76016c55f80b90aa602cc8e28adb04862b92104c63b0352071405980b90aa6016c104826304222bea131c09f0306098c0f042118c7606a40e280b90aa6016c1b586110421082602d80b90412)) (q (ReplayFast.packedGroup 6 0x22f4867416f803e12b45b585610442292c4c2853d018a27f4352816e844326141138233044227f2113c3d3005627f41108984842b08545ac422196960edc8f48b58838f071c5258ef30065071e00f8b6b0a7a27f401985610d4a12b40b7c6a316e22dcc067d169019d055600f8b6b0d462dcc3528b710a82071c831816f158e47145a5815516c9071e00f8b6b01a626120b7c01f16d61a945af81518a821a8c5b9906302a215845b2839b0fb241b45a54151803e2dac2bf8b59095208bc243849b08b61f4c5a8875f08d5043e2ed8b5e8213019c8cd40fb816e04ac93940e185264a5476c40d38a823b0c06240d186e64052044c541228100ce00f800500a62f8c00f8005006628945ec8a7700e3007c1b08b948067007c01980051f720eac5128bd9003e2dac00f8b951f720fb47d58101044e025c0308317177e02245e78071105e127407040898aaa078c25383370d8a222a019c01f000a014c5f1801f006600145128b6b24fe2f3a019c01f000a00cc5df405b803e2892019c01f000a0224019839700c20d5c06880d317ca007c02d8b3c81a70f2c084802106520abc087813f0a56148414c80ec81a3007c5b78b6304da2d22019c01f00a62f8c00f92c5006629bc524833514f500ce25b81c9047200cc00f845b047219d41cb81e3096e4c042c0930b0f7e1cec39e80d10e621b94759815122b618d407d832b055a136c5ed4089803e2894002c6a30d4a001201ac30116bd0016002823f006a078c1ca8bdf17ce2dcc33a808914fe41a458d8b9b16862f0c18b828701a6183c824408996e602245cd4035800a08fc01a8bdd02de29c48348b370d922ee20b7c297172100d601a816f20d20bd4525416f83c605bc5b88b4105be2e620b7c16f038e2c944508b16838f0ef40f18395050e0acc12e416f969605564508b58806b155c1de867703c6088475787d924ae446c8af90cf09ca1822002c23f000a1a9457d8bdd17be2d940aa8b3706ae071c1838b91062e05bc01a415596ca055435c422da0ae105c77892c903c103ae1cb8a4b16e21adc88a40058d4a08fc00280eb17862f9c5b9845b0aaa41a408b8b9b062e19d45a1856504fa0e5c0f1925d17aa14f43108343090e2ebc20b840b06ae2aac12b810d048e1cec72c876520d60b6c24140eb81d60e5c12e822d04da2e6212ec26d16fd08b62ab867720d215940f1805b162e150c18b86dd0fba1f8422d925d033a1c443608b2f1e3e138c31080f1090e120a0aac7e50e8a0432075c55720d215940f18b5916962c34316845b063a08b45a8881516bd001611f800501d629fa002c23f000a097417a836117320d8456a8293060e2192002c25d000a29945e08b2524fe05545d9400583c6072408d82a514fa24ec5a0800506ae2aa2152c2a514820ef493d9080854b155c1de8677072e078c93d915f194a08ec98585810e76118415c4155872e45843f485f71fe218d48ad873b06560554156425d86c6292a12cc8c703c6072408d80050b6d08fe5108a2b04b227f2104c6190d26000a019c3bb072e4c042c080330e75071e510883b179106de10485410d46026c0628985038e04840db884b1816267a0e3c1c7018a26aa104c01f018a269a0e3c0c5035f1a9416e4121805606bc1e940c580560f4c0628541013604840d7d0ef064e43b2090c09b018a1a9409081ae836f00ac8e283d2835f28ec53e879b14c904860e28c3e818b048404d802b07a606dc60791c5018a0eec0d741b78d4e048634f801f013600ac1e98121054a15a40da8f49061e49d46fb4121813604820d7c01f035d048600f92c514ee475c09041af835e4754757873b22b22b14580877715e5048600f915915fd04562ae880c818b007c1618a788173071c1c280b90a0610e473e40b9888a4ba204dc02b07a61df408a802b07a602e406286a71006392c77584f502e6147c0db809a818b00ac1e980b9018a0a4c3be83ad0d3e159c1e68fe70a6e210c27991dd0f02082436c41158a823e640908015002e1e5c24f40b980560f4c2d7811500560f4c3be83ad0db21e0427a835f0ff20f6c05c91dd00da00ac1e98357093e0c447cc865d05b9082614983ad00560f4c7f38f631ede18bc88f8867041106de0db807309e902e60bf81731099026e209807901360ba43f5409b9dca1f12015c355017209741b5809b0a8200ac39986a306de0e7411f835706260d9a1cec22f0c3a2dcc711815507371f2c254436f817226121b5c09b005609dc05c8a4b06d31a8c5b98363a3a62d2a12ec6a5013508fe5268a330f36291205cc09b0a8200ac1ab80b90e660c4c11f818303fe43a426a837324b2012c7be825c847f026c2a0802b01721ccc1ab831306ce1a94351823f06c50d9e01584d90aca0f2c659819b069217ac95e869903b6115402587c086c72f9c425846f0112094a05cc09b0d4a15040158277075a3c1c1ed815f06c607c405c846f05b20bac5354363813615041d683db02be3c1c35286a317ce11bc1758bd48693159426440b9901e0b6453e409b803e2dac04d82dd003e00ac05c80c5068e1e6c5df40b9803e29dc00f839f01710d1e00f8afe8587007c51c879b14c506be8f087ca81370b0c34786a7058600ac0d782a5003e026c19ac6c714ad026e00f83930aae026a0d7c01f005603140d78a768587007c5f1869f056d06be00f83930173) (ReplayFast.packedGroup 6 0x1cf207ec355043e42540fc8307006600d415c83930bfa03f45359113165d03f61858307025207e410f909500660ae41028409037200d42fe80fd1f3214fc16d8c0b057e29f207ec5fd006a0e4c24383d50e761cf43b286e524be27644f9855d01fe03f2102c033006a08142fe8427207247ec35282db05ea29f415f8bd285eb00d46058ce715390b6e51489f32566286a102cba514be0afc50641f387323b5a0a0c3bb25ce07cc061815f040a05020fcc1f90312060c16d803285e31a4478f42db83f2076c0c485cf00c107e616d81f8852b0e2414a42db8a7a087a0fcc4d306aa12b40fc8032825304f410f812905b50b76292876a85b70d540ee803304731fe47cc421f86aa01820f3c2f3058646bc16241b983ce00d416e8a1105ea2f0c0dc8789176506e616d80cd03722ee427f82dd04c628420f3c1e7164a06e45dc823907261a8c5e185570e91079e17a8bc305ba284411c81e714ca160c5e081b9043d079e17a8bc303720bc45dc41b983720bd45e141b983720b745088239077a0c74532878903ce00d4592894b10550c760dc84ad047215843528bc1181217da0dccbb304720b74508854105b6033418e8bc107321a8c1b28bc3006a2dfc90088d114ca1cec3ec9141031606e4460431d8d4a08e216ec23905ba0c74372873d0fe22dfa18ec31d05b6033411c915b2462057c9868bb2863b08e435186a517862f0410fcbb9043e435a0b7c23905ea2f0c0b78a6520d22c9418e8a11212a128c575431d85ea2f0c11c816f14ca41a459282b18c5a156c443416f85ea2f0c2ad82db019a05bc5d982b1063a2842158c2f5178608e416d80cd0ab64254352885b07f22dfa0b7c2f5178608e41938bb9095a15841de86a522d22f0439d816f10560ac4508432785b6033411c930311b60b7218ed23111661b8a180c5db0e790bd6351823885bf0d5401a42db84720b7411c86a306aa00d41cf8bc3077a0f5c39d873d1d661ddc5d982db142247145dc82df16fd0b6e5e18355006a0ef41cf83d70e7a3acc3bb8bb316fe0d5416d803485bf1f6411c86a320da2f0a16ec6a517810b6e1db82390d4a1a8c5e08bc324f61ed4836873d0bb62ee2167d0dd0199063e0c780348587014c14e42b18f1200d20dbc3bd0c0d06be0db81af135506de33a81b712ca0b74161873d1d660b6c01a8777133e0b3c4ae82b1134a079c0c6898f12f60c3c4b88c570da50ac616e82db006a1a8c15889ac859f0b74161873d1d660b6c01a8777133e14f4372873b0fb21be44d282cf131d0b6e161873d1d661a0c16d88a513310b6e4c782c30e761f640db896505ba0b6c4ae86a304ee18c44d642db85861cf4372873b0fb20b741aa89532462267c29e86f9134a0b3e83682da85870e648a3898e836f0b740db86a5135506de0db82c312b906de167895305be0c940db42eb895a12cc0cb42df806a0d544a982cf85ba263c16782db8d4626b2167c2dd0d4a26ac1cc920085870eec1d282c307b21cec7578035059e26947bd898e859f0e941ec873d0dca0b742ed899f24620d544a942c38d060b7493f899f131e1ed41b0873d0bb6017a15cd0ef1f2e04d42918f7284fb05dc7798355000905fe13e85650a820dc40bf869117e50abe8c48830855b159440a427995aa2bec1a386a50d462c0c0418b0484cf0d540194263894e098c237421583461ed496184810e7507de0af82ea823b345c6b2811d1ae5071e58288a9178505564558a6482a31afc4f4412f834a069c52c410f80660d6207ac04f080d01c6179805b00e2095a075c1dd04cd01ae13c806a819f158c7bc857e806b03d401a86a516e100d65a580f5006a2d943518b73010741b475388d0806b03d43518035137a03d40678a4b0aca03ac4fe85411f32043c5af86ff031a079c0978b5109a20c3c4c280831a15043e07a80cf149603ac4fe80351696150434184b7021e234439e8eb302a2044e1d682771d4a0f6c07280dd0b46044c78f41518d0612a2087c15101e903ae5b98b4b078600d44de80f50fe2301c087873c806b03d40678a4b02aa261406989fd006a2d9447e8215161900d607a8155130a034c4fe81e301d619d45ac91e5006a1b8a0aac15501d62d7a0aac1c702aa27f20e3c39901ea033c5258b4b20d22c341df867503c607c40198c0f21de2dcc078855b0c5a2d64840845b0fba41e43728eb30e2247fc0fb8ff0819f071c07a80cf06d22d9200fc01f24e9018600f806080a7007c02940cd803e0332047c01f011d0a9600f92a68533007c9284297803e1d2a148c01f125d097600f849884b3007c28a4257803e2f6211fc01f139908e600f8bbe8467007c5ca4221803e2eaa0e3c01f16d6071c4c286a50b2a2dc20e3c01f16d6150483181c716e61a941108b650ac22d6425487cb044f116c4314221803e2dac2a09063158e0e540aa8c311379071e00f86a316d505be1e4855f0bb61bbc1678206819f007c5b5856113fa1a943518b7116e605bc5af853d095a033a0b7c9fd077605bc60389bc82df27f41cb83bb118e05bc4c2829119623a8c86785d31696473c3328ff1222a19442fa86870e4e47b47e4416f93fa0e5c1ab8b5904b216945868ac7060e21c42bc40eb81d605540e340eb803e12dc0e48b6b118e0884525816f07a6156401589fd07760e5c35286a316e203ac5b982910d6e32c433486631fe2)))) (q (q (q (ReplayFast.packedGroup 6 0x19f41198061047e0edc02980b105e607ac34e83cf180e08ec98582bb0c06030c256885109de3ec4207802d053102c6030823301ce06bc11f85d90161024607381af0d5a02c4048873a81630b0c4688232812308cc030823f0a360bca038c03501ce06bc1618399012201c426c80e7035e0b0c1cc823300c208fc4688c310e7a0bcc759811103721e141a34071806a0d4c19d823300c208fc0d3803501ce06bc161839900b6170c048867d09b20edc14888d104761efc98580710e761cf42da87290dca456c0b281610162199c337865f0f66179c30281b8816300d407381af05860e6411983b705220d3c126834d04920b1418a831b1052197c1a387b3018e1a32048c23304da0ada041d1d505e501860308191035d01861198355006a0c5c03082c30162016c0f180910106038c15481ab05e60f3416983c105f60d1c14282b30371038e161823306aa00d418b80b100b6497415d80331de6079a058c2df0122020c161867500a608cc1928317073e018405882bb02ee4b2c0ff90e905e60d1c1b983770532030c1db81e505f6432416240b181c608cc1618655064a0d5c152869a812308cc1aa8035062e0b0c1cc809103560fb4179855d0162016c019927f0b02101415d40b186aa00d41198107068e02c476287b4835708cc15b81b304ae06ac7bb40918122045a0a7c0e300b502463478233058a0efc3118083058619d4148835506ae00d4030833b07320c5c123810d1caa326c72b8e511ca61cec326865305c21734394828f069613842dc408386ae024404191fb04ad020e048833b01061e4417982c504660d540a780348123020c04885671e5e0d5c42f40918466020c1f682f30782091412b81ab06aa00d40488317020e0d2c1a3872b1d6602c20d5c233033a06ac65582f281070adc0e182570466020c16141c383660d5c8fd41b3856e0b0c1cc88fd05e608cc1e183d70e760d541ab806110e10646073811b04660edc062805b01d747a40dc40e3858608cc07192cb075a07ec0fb82ba81630b0c3c2816e81230eec12b803500b600cc938823e80c71dbc1684037812203aa018c03100c600dc0588d42831f08ac955416783722a1c3078aa882b3119476085ef04b904c62619311009e4c32094c03502ce063a06bc3a701ad04161d38029046e035e1f182c8817b027c24d81488163018c2158d4e80c700c401b84410852351201bc445088610b2018c2c11d0a111c2188e86805300a402986a7006e07ac014806106160c1c7d583cf02020414018833b1f720f9c8628ce6806f00a418381e680531a8c183803703962c6c014830706b61cf4372873b0fb21a9484a80630dea02c45158e9d180e057c26a81b281630c1c316854280c7018c98881b3180e41c2031cbe71456176c6038bd480af018c0dc405188c606e201bc6a3039601442b08565006e0c1c08b80bd038207ca01bc057060e045c14f813d006e387202bc307022e00a47034037823600da028c05100520c1c08b8e07039602f4185829f0236015c70e80b1006f04dc098803681630c1c08b830b017a072c014805100ae381c70e8d19087218847128e3708b24d1a02bc1171c0e04f468c849b218a0d6471281d1087a364419f8ce7152900de6b38d75006e119405880d70da21d347608e2c80a30c1c08b81cb00a204f40f94051860e045c0148e07039638746d9812d0c4207cc712813709e6359c71b800308ca12ec73540298396425405e830b060e00a4028812d0252057c02781910afe18847bc80572082100492d858d1f9a107c12d86a3038613cc001841d02b237620e1c12d004a13cc20e86f50c321bc20c8c02903960c1c2b18561180a06440e181f3004a1bd41dd92d922a107ce7128d19039e36ca0e1c0bd0381064609880510ac204a413d8d6f029600a482a807d060e30142b1854b02be072c18590a50006143c0ac80250dea0eec104924082b336cc7098e2d1bce0994385412d8a46406a094c30b025202f41ac4129825204dc02882dd026221b401483070d460f44096912505dd04b61d3804525b60d04168831f0b8209ac201412980a200a40e580bd06160c1c07e8359074e1a8c8958f990ac20f44291852905de13bc1a0807702b1014624d8703027604f40e59095017a014407e804f0d5e417c26584030a7a163c2bd8007052a0b441bc83a70a76064400e845e80a3126c09d8029212a02f47d084010a7a3a7c381857b000e014498681c080a3132c7c882950dd500a605e81eb0aca00a409d813509361f3c10782130e060dfc094829b1d3e14f40068e49095a08443d340298aca425405e80510c4200a402780570f723c7c096819a80531a9418386a3022e1594310805103960c2c14f81f3074e16ec1a0837d063e066c3e7921f0d22070c86281310052453c1fe86170be6339c001820503f207446c88d591b02360c6c491b11b1907e67108de31c2e358c6e981f91c49081668a8d071a3616cc3c385cd043218fc2c541f980b216cc36641f3817a0c2c1ac412d825a04a2028c5c500a23de47b941cb817a0332094c37323cd03d682083410b8203d207fc3bb03e500c6018824281fb0b5c07e81cb03a236b207ecd13039a340205ec21f01fa425405e83430a463e5c13340bd81fa087c84a81f902520c2c183835509361a9401a839308ae11648158ecd0bfa0b6c1ea82f5017a) (ReplayFast.packedGroup 6 0x85610a81d703f237f210ace0f03863802109ce2109c236ba108c09f022a06ba104c56109ea13cc226812c840b011444084008047007c011803783be15041ed83750f8204e406c812d006d008e00f81df0f8200fc07081dd005649641e980a909ea1134011420383be077400f815d0aca066c1e58a0f1e3d05762b2819b06fa3c7c04b81330d2204b40ae41ff883e0962046c41f0119001621e800483f710fc00241f9887600120fbc437000907d6221800483db141400241e7886600120ecc4310009075e217800483a710ac00241cb885200120e1c425000906ce21180048357108400241a9888e00120d1c44500090656220800483270e2c14a4159886e05620bfd043055d05ce0b9817e832315043e080410f3d063677880b8830310d4002410d84fe04340c9417b861a00a418841779eae059a0b7c50b000905b63d484df09ba37120b1cdc10f521384736415b9ef23e620abc01f00f3178403c85610839053e0ab815b0231048e92d80e2823307840714113926a117c05f813e8223003c00b80aa804b00940d286f4821b007400b8118817302e422c800480a71a94029410b8a7e007a07cc40b0009018e2ad8062810b0214002403188ae00c400240f3884e0012075c3f100090396942928c81a712b43d3400580b62ebc00281af01a62b84075879b173d034e01d8bad01a6007c0798a0d01c203341cc80f9000a042c39d87410fb21b545bb920120da0f4c52f801f01c2033413b8ea50186039478f80f10246020454891eb1511042e4688b7681e703cc069c0d3020f0d4c01a40f381a62d445bb8399228e1cf400f800516ee1cec3ec906d07a6176c07c8eb3222a180c372913f01863abc1d38ba522de457490391d5046e270c58e834914bd034e083801f01f200140698a0d01d649fc01d8b770d8e1ed4079873c820f041c52f83bd10561cec757926501f1041e01d8bad000a041c1e986c716ed041e1928005077a007c083810b141a1504089410b982a49fc4e04107877a06345068c15138503e600281ae80430c4413b8312800b007c352800514be007c0b7845b01f215845d68863097d001607c801f000a05bc22d84870d1e41a427b81070042270a083c3bd21de03c483c40f9803e2ea40838a5f02160334352827d175a03e45d2410b820e297c00f80218d4a007c8348b1d02de1a3c5d686c921022b8401087dd212a1b948ad8a0c820f041c5d44005800a03ae5d6803b8d4a007a002c03b01d6007c096810b0a7a428c3de8004821700ec0758ba9174a03e452f8107a3a62dda07cc4a70aae007c347906916ee13dc08b816f20da116c63e8cb90fb903ae00f80231f3603aa01dc9c3073200ec52f920116ed00ee1de801f0aca18845d28ccb006a00ec5d486ad180e283201dc01f20d22c741cc84ff04c6283401d922e80c70ef41cc8c1500c503ce5d48ba50bb62eb2010c5650042057c1cc8ae11636425401483d7141a1cf40b4928f25aa2e92075ca0d174a49fc16f40e78d2e20744b140e381fa0332062c11b01a6039c06240e1a12a026e86e809a81ab3e6400f40c7877a323205ac12d003d02c62bf801e812300e4041c561003d01c6834801e80c71efc603909f036e08ec31f85f50cd617b2030c55f023d016e351801e807b157c2c0402d894a452a00fc02d00c208fc119801f058a00f40d7805b00c60adc93184f904ad018e00f82c5007a06bc1f6805b805a0e4c1198061047e0bcc0d1855d0b0100f60168233076e20ac39d8eaf0106018411f8233005a00f41a3862700b6018c1d88547076e20ac39f86e10e7a1c8c08d801f058a0e4c18b832505221a7c15b926304ae156c84f81b70c4a01c415d816d03ea075c198865704421aac152884f103602441018da30942396c2e54091832e3ca43e484a108b101c61d885470cf60f2c0f58195104212b43bd90f703b205ec32581a880c700f41a3829d0f3606e201ec01f058a0f2c030823f005a08cc1db803d04ae498c15b856b0d3e0a7460a8c2100b609bc15d403d803e0b1414983cb03d608cc1db802d064a018411f8569007a01c414e8c1518421a7402d82bb042e0eb42a284ad01ca038432493190f4e018a038c69f007b00b4119801f058a0e4c19282b70d4e156c84f862300e2016c2a3884f05260f2c1d78537007a19ec2b481eb0c2608440f6801502160ba4784880080e30edc075401f805a0e4c16a809105e601c415b801f0eb10246016823300c2085411f407180e208cc1db8061047e00b404881af182a053a048c07101620f3c0f5867d05aa00b408d80f90302043439d871b0d3a0b5411983b7005a0c94030823f0c463bec1718323050a0e3c1d6809081630a7c016839304660edc030823f062e0a4412b81a7016206bc08685d1068a1cf439f87430cce19bc12387230dc21a7c14e8c15110a016c15d83ad0a8a06e406a83e90b6a181435a82e7018e057c0b1816b0406092c061828d08ba03cc05a40c786621f6c0e940b184660edc0168061047e0444048cc1500b501c61a381b900e20adc14386c90586490c0d74071837208cc0168061047e0d1c10a82f3076e1b2460a829d098a016a016c03501ce06bc161839904660edc0298061047e01c412b802d056e480446882f30e761cf435687d91d66016c88a855b21021a541628623115a0a62016c0e7035e0b0c048805b0ace)) (q (ReplayFast.packedGroup 6 0x2160428d0a813b0a4c3f782f8812f41b41e9404382da058a010c021003e03842b28541024205cc3e083db01be036411182b48043007c1ac80cd01121a8c0bc818b0042002402186ad0d220bc4014921100ea051c24d81ed012e0cfc699409780e2045c03a80091af201860388a8a80430d643528fc700420184066809d011b023404b409d81120cfc19c818b02f21e241d490590aca147c10d8ead01ea127c22a810900ee3c7a04bc3130c3d0236189861d1a1637d4040816680cf15041c1837b04ea0f6a030c06100d2175c90a87c080c3159478f819b00ce0dcc90e40558012052201cc57d0a2100a62a0906315f61a8c5ef86a517ba031c0dc400980b6030401c808d00121d4c04b8a21258e06e2004c08d007200a457d805b00aa1e2401a808d018200e43a98061001229c2030c08d00722f7a004c1e506b61cf4391873b0fb23abc01480550f1200ec0e28039001219dc2af8061036e495c867821d033e06842e9809d013e17d430580ff0e5e0c643a340ff86da0a24151833302d60cc204fceb304c21a14145863f0ce50276046803917b9025e046803900522bea02ac05b007202345e4808d018200e43a980550012301c5104055818200e4046801f14e2015424d85310a96002408f8b9080ab007c01c808d0d462f24004816f00aa0c2408b86f51c49015601c808d179200240b780551a26021455040958b1a081400a8f18811b00ec02d801f0ac200240608029011a07c4298813b0f8e071404a8a7d17ce48044074095812a29fc0e383bb22d502560dc81c5077a0f548b5873b044e0552046c0290406030402d801f0ac2023404a853d095a1a9404b90fd0e761cf48b4885517cd025e53f8a7d060245c204ac08d0052002406081b9007602542d28a3b15ea05a407f408d8052080c060805b003e15844ec8a2b03ca43f433b855f0e761d148b484a5229606e2043ccd90346338202ac0090392007c09b81110321010e2a0872c8073010c00f8055026e1f1c0438043005200ec30e80090072069426c80c1225636c202ac00900aa13fc021803b00720304014808d010e1e2445b408d8076187419281a50ab2136463c912b1a0a312c0e88d7f06a60cfc19e833902f636e46e382e505aa16f46df811f049d015602180090072069426c8054810f00ec01c84d9001200a40a8930304f21bbc37283a1037101e623381b880ab03048958dac8087002401c802900760714618403980721a0c060802902aa010c1de916a8087030402d8a7e8073030401d8a7c80470274011403781e63a7c0fc4009803e03340048039093604ec09a8357003e1f0482c837707220dcc77590e90d5e00dc0bd86a300521874060810701e611bc0aa81c71e1e0edc181862307aa3a9c8674039819a007c0048037059e1504060802902363e64096857f0ac60d5c0c280870d4a05ec30e80b900621ef416a8401080e01e42d5858d083a015403b81e102be00e4237815502ce08bc0e383b705b207141ea831715f6063c39e40399c6a010c71585cd241a1e843d286390d9609440468d2a8013007c066820900121a8c01c4095812a2c0a01cc01f09363e6429f812d013e030401482110612187404b803908b24044021884b22d62aa2108c35702f5002600f86a50412033400f814106ae016c1aa80088283158498684ad03b613ca004c023005218740608141020e0544117884b001222da0a0c0230052187480886af08020ffc0f0800b0b1a411c78c81f919ce059a04bc0c1005205540a8820306b61cec39e8eaf0dca050404e809683f307e410881d703ce3542108cd4703523a2a01cc5610071082613380cc83f3354c74a81d91d19021e04388250171041e0838d511a7e07e46a94107820e39fc0d48e82820f07ec0028e94818301c40bd80c106ae0332060c07102f60304104847f1636305408342098372030400f85650c4208241a892c684130304038802915ea016c58d8c06818300a410489e90182007c2a08f9904f10826038820913e606e400f86a50d9228a2104c01f01823f1a102c58f08bd080e1cb839513d107de68981d71a1d070e68a82031a250536821874f029104f62be814d027906ae0e181f71c0606ac70841f783ee074c6fe41c39c1a37fc0e18e1883ab3fc488a90d903a905ae35a816b0d51080e0fc8d0c805700ac1e941ff86ae008a0efc27f0805028e0518022819f033c00f41dd89763efc77a81fe8367126c00f413d9c0604f4710415d9de2251c0a340c1803e15042b2813b026a2fca04aca7d04e628a2011c01f03ba077c04a80231e3e057410191c680470254060804508020d54011801f03ba077c9868ef109ce043c1e940c183be135406081df14d603ee2ea885c812b027c0ee801f04120f4c04a80230d4a139c226844b03663c7c07d841d10c2015a0d9c01f0d46077c0ee801f01820d54104809f07a60d6c39d87d910961a942738a590d42112c83684d504a5030610881b303be007c060812d04090306108849f042206cc022883f012e008c00f81df02721d3c38188810a6612bc31b80c125b600ca0d9c09704223bc40c0c2151c2238840d98e02829b05340fb81f91c2d053670081951bfd04f60c08e18812f077400f84f509ae01b43528355042208e47d884192242163424f8861012e04f4099814d04820bf490b8f570cb22a0a07cc0f91c1d) (ReplayFast.packedGroup 6 0x36c070c00910dd00ce014835709ae008c004805d00661abc0838091008e0b3406dc03b001205da019c05d030606240a08032812308b40cc8083029e13ca025c0c7029a02e2014c357007600a4011813700620024048817f013601ac06d8c59006e07e40c3804b0f4e0414256803281b700240bf809b0ee61c0c30182cd1f96012c06d820501c2017426584cd03260de443a40e18012180c16680db03b61e0483b8032812300a413380230c3a07e409b80e102aa00a40a881e302ce1c0c004839703723d5c87e83bb0aba02443a292c7094a222c58140e1a1de03840da88248053008c09b80dd004203bc09490e9238a42f439a802903f20554117846f00b60b640e3403986423baa00fc039003d00a6014801e827b04f400f41418282007a0b9d30d003d05ae0c8801e82d3220400f41318262007a0b2c239003d0586298801e82bf0bc400f415b82b6007a09dc2ad003d02f605e801e8113022400f41298b62007a08fc277003d045e327801e822732cc00f40ffa622007a077d0dd003d039e82c801e81cb1f3c00f40dda12a007a065c7c1003d03267e3801e818f3e6c00f40a39ee6007a04dc53d003d023e2b1801e8117159400f406b8af6007a033c541003d017601181e080b3016470681951c2101660e581d71c31014e02c839700a60e5c1dd800921fa1cec2ae930b01860324059816102ca0e5c1dd81e51d5e45dc1038f4500ba07347078c71043a469c0018e270d521f0c7db4059803e0e5c986815f00a703bc74e4043803e126c0048137006e417c39a800f01fa48ec09f402f80a62182012c5fb0225000600f852f0a4e14e41c685350072126c000802f07b60804023919724b24bcc012830f18b9009600f83830f9e14e41c685350a5e00e424d8681071619fc33e802520660c4c1ab830306a64cf403d8058804b0be441c82fe8003149c01783db04020374000806b044a007c297838d0a7214d401c83530936032c22685d701fe05b2000c01f0a4e00bc1ed8201008e03740338539071a14d429780390936026c000817b18b9000629780cd008e0d4c0008281004a3e04785885103810096297867d022e14d427981f3004a3112000c67b06a6011c000838b071a14bc2938535059621843d38f810b4613cc20e804280b306f40b6402f818e007c297838d0a7214d401c80a30392126c1aa83570252076c0728035005e13bc1e980e707ea022c84c80590e09022e00085390a5e149c29a8c91187a0cbc66a4059a132023c37e402f803e072424d86810cfa112489c84d7005e2ff46008bf5052e2faa017c1c9023e1dd4383920d0f461e9435d86cb005e1d5c3f387090e0900be017878701160a7c02c83131939047e6718cc303ba33c2072c01f0a5e0e3429c85350072126c00080e50892135c690820d023e07744058cc281cb14bc29a84ef07a6039c1fa826901ca1fda094c01f0a5e0e3429c85350072028c0e484f3003e14bc1c685390a6a00e424d83d309ce11246398bed18c6077464140e799c6334426e8cf281cb16fc38240c7803e14bc1c685390a6a149c01c80e5089e031c24d8001070e0d4c3308341099e48fa072c0c70197007c192852f071a14e429a803918e62fb43ae8c83019609a463b40cb8eba16f401782310e021aec37d87a31f7e318c2248c770f1e31a2063c01f0a720e3429a852f0a4e033401c849b00020e2c33d8169018e039c61a80e5015e1e9c16880cb1819039e63981d117d9031e00f8539071a14d429780cd0072126c226844f018e48ac09440c7803e0334297852700020e2c1c683830cf614d407280af22e601043d3801d02a6031c168827507a604ec0738155183905a600f8539071a14d429785270072126c0b48c3509a6208a0b4c00107160e3429785270cf614d407280af0f4e0b4441b8c7a825304a461a413b834a3112090c51f026901ae00f9095013601ac1ac407b803e1584785816880d701ac09a801f0ac201ec12a909501360eb413b85410a3e12cc92984f280d7007c03d90950136095411a83ad00d609c43f982c710d6396c77f81368213427400f407b803e0eb42a083db003e150403d909501360d64182813b04ee3e640b580cc80f7007c84a809b06b20c1409d83ad04ee150409082830002080406e810920821e64265844900f601bc98a816c80f7007c84a809b04ee15040f4807b05fa070479b81848213007c09d909501360d641828283075a15041008001019a09dc0f4817302120bf479b816b030b158429d410982123dba0b9c01f212a026c06682ed02d70f4c0e080031be2037c2708d0082d30bac279413b82760c1400f909501360d6209dc01f02d209dc84a83ad0a82080492682fd02d6007c84a8169027605b627383d282d701b47d64169803e04ec84a809b0a8215840b1804105d613c43d88f9882c7007c1d6909c8277007c84a809b075a09dc2a08ca3224d010e1e981c1008504de22a80f2826b3a9400f412d8b9a084a090c01f212a127a08fc7370c823002088c5dd00cb3c64004806d00c90406034813e81ff01b403484f4807b0e6401e40f58012103414140e18ad2040434881bb212d027e0048045013d0036006800b007e19e206fcdf1039e369206cc5c110f1031e259890481831abc20182050999021e04380c119ba06a45fc40c183ea06545ff4087810e2fea04fc04b0291))) (q (q (ReplayFast.packedGroup 6 0x1406380d500b2010c0858009037201247ab8fd3007d01265458a31235e2aa201ec013000a0354085803d00b61dfa01ec00b0026014400880a1005e001406a810b0c3a02649078019010605840638f4b01b2067414980cd00b20cb416983b5009203ec5e9803d14d501460028164804701440118009000a01f40a48147016e004c0058019006202e40398e5b02fa03d41ac405180fa004c00480050292002c01880b9151a3bfc2e0815a804701f40098011800a02d4004814702920044005845902d2396a009c0091be2002c00c80050046051c0a48d0b016e2a3406680df03a2004c6c24023801237d40028def00160284049805f1bda008c0288dea80bf00246fa80051bde11dc6b8812b00f2357202cc05900be042c02d8019019a002c0308071163604ec02482b1240e28a2030c07113e62d045a188a700c62c5a02fc0050145016600280c880ab00140048dee80a705a4203403f800a00246f78deb08ca3572007c00f007e05aa003c00b07a6001c0664039819a02040d7403383fe02b2011c0a908960114055801980120014011800b017a051c01c80b900622a34039801900a600cc1ab8355021e06c40b240538016002400280230072051c0188073016a082c0b44037806e027a000c37b0001013e05c8087006101265ea8c07145500ce002806701aa00ca021c00901b21ee472d827f028500ce40c8fd6805304bc02f401f834e06944ea884b180e29aa00bc80901d2032a00ac005093d002e00580151de2001402c800b002a3bc470780051c42074c70b4015801600543a78005018d002e00a800500aa005c0058030802f026c8214015800a06ac09e800b800a0024058808302b9001600b80050366002c022840300b63b8a005c005001600540d981f9012a002409f80170122033438182cd0076007c0428166803f0bdc14140178166002c002401583660092005c09503660442003c1ed01f1001601980050052024406681b30e060254004800b008a013c0658015000e005c32c82ab0085005e51d82030aba0fe456a4007808a001c0078091019a06cc38180e10c06010a00ac0950066002c02780cb001206cc0028029012203343818045010a001c0dc8071002a01844ee83b9196e305454380d7006900567868282801702540048033000a00a40038c5903661c0c20184011d3e163c1668659001628ec0458071156e00544038691095e007a00ac0bf242d002e00481b300661c0c04a8e9f059a196420080050052001c04880cd0016039c33c8373072218344648ab6801706e40d9805313d1001e04880cd03661c0c04a80090016100474f82cd000e12b426580cb002a196457d8a3b040630c200ac00b002e00240af86910201001e0d9800b0802026c00a84d3000e01ac0608c7518de075c6324033800a02cc014c09503660192002c00503663c3c2c68029006602cc1ff82bd0806045c0228048816706cc0c0403383660014787858d00660ffc0c0403383663c3c0148117006604dc15e80b3080500ce04d808b036604cc107913b2422003c20182a0800b002406880050266485a002c0d105aa163404a81b3001204fc00281eb03be02ea002c597012a002409f880701a20b54019858d0366001409b83ff057a100c06980b39c920462002c095001216340d980050165034e04184ad003d00160d9800507fe0af40b940338b1a02540d980090052008c0598413027e00cc0ba827f08060012068c0d1012a00240d980290166104c1aa803281a300bc04a81b30012034409980bb0e060a0c1668ce70cb22a1a068c00905fa163404a81b30bc6034406d80b30b1a034a06dc00905fa16340dc81b307fe2cbc0758e6481a706cc09840d1819a06cc0b781ed165e04c459b40bf84be039204ac095027202ee0d98004812b06cc0048095027200dc09c81b30012025404fcd151c42076470840959f96163c05d858d0e6a1c0c8218f1909fa020c256801f03d20de41c482cb261102460d98028809305c408c4025804a012401d88610832012441381aa804b009424f4049804a127c01880b9017e4622002c1c3000a06a40fd8e00800b38840028e02806f07dc0d481e71c1d009601d86030122009404a80490052392401b40498012316404a803b012201248c480f2812b027c04a4025812a009404fd10d007602440c0402580760254048806b0012316438e8025003e053c04f84b500ba132c09b405d80ba038a04fc03b09ea02460048c590c3a03744308419082a3c64024800b00ee048c0f083550121025601d800910c2123c0d5809f1d3d021e06884fd000e12b4041809b010e14ec04a82bd02d103461ff874f0802163489a8030817f031c27e818c81530114036844b015102760dc848d035d012604180488097045451840498136034a01cc0bd016e051a019c0290046012c7878009009200cc78c80dd00724714141802f0252041c68f8166809700240254033809200a4041802300123c642cb802f006606c40da84ed01b6038404d809d017e04fc07680bb03de007a05fc381226602fc00f409d801211cc08183811082007a024c029004600247878f190b1a00bc1ab8241047a0124026813f01a20a9c04e40db836a06c401480770046002406d8f0f1e3216340178357048208f4024813f01a2027604e827e81b700247878f190506163401783ff020e) (ReplayFast.packedGroup 5 0xec1de81b90b0a007c1cc8021228e11ba010c009000a00ec0dc83bd0b0a007c01080c50e761cf43ec8eb325420d4c237803520da0d941e986ff103622dc1d6800a803f00245a0811f02262c0c07891590d8645f200ec05b004a00ec0dc800917ce1e6c5828135023e030c2448b428033006400f800900320e5c0dc91e50dca1cf48a3805b173500660118005003a00ec00c8a29240e45c439d89f3101e1f6447e8096803300ec5148005001200741de8025240e0e6442289f3022603c491e873b0e7a1d043ec8eb30daa47bc3ca8125024e00e44ee81b925423c6c8fa83050c7e00646f94025800a027200ec01d004a276401d800924ca236c5144025803a008e01186e507bd008e0048397229206e200fc05b1455007601d805b00122f9c2ca8a7e80370014465400f80ce1eb2006c00d001d00060008c6a803316b4114400b8212039c0238196800f00140058083000e00ac04589d9000a002c04183d30116023c2a58a7f072e296433681b6801700140d7800b07764754757873b000a023c0418007005621f2005c005035e00ec002808307a6474c1e4867703ca001c07b91750e2e40d437786250c52198c3728eb300160e642a4880f23ca0752005c005010600ac2a581451451001e041808b0382006c00c80070a4214ac0058449099d006600d80cd0106022c00c801f003a05c40208022803f00140458019004a006c0ab80cd01060f4c047912b06a6008c19f8ce7153a007c8c3402580d6022c041801b011205e40df800a803b0014036835301490066041808b004a00642d18f8300d6002a00cc01b019a020c290880903fa006400e402580360334041808b015e0704011c083003b03f4778844d0015006e002808307a6139c041808b0381006600280830116232a00bc01d002d004e311871680230014014400b800a059404e83d3000636ac2708e16800f002c01b8005001607fc0088045014e01a427a800680230604005c00500220d5c00a800b0b3601b40029213004a015a008c0050066002e002849f009d00260d7800580320044011800b000a002408d8def1a16024c009814b1dfe3eb46f58df305fa05640958d5c8027002400580231a160264002801308a21704067801b0bf200bc319401b801200c46fb40198016006c05080188063015400484751bd9006e0028009028e00f403980308033006402c805b14622aac00d8a8a807b01640028009028e12e40a440198032008c0048d0a8033002c04c8005016a00440098009005e4c4c0d68f570b8216240294011800a020c0b080c70026016400c8009007a00fc0a38011021a017201fc00b014200f4009802f2626)) (q (ReplayFast.packedGroup 3 0x84c6808dad1b6a369c096807f010218f2006c0050032000427a816c800300740008009000a01a4062800d00ce449c785801680030024002819d018a033400e805b00760004007861d0382007c1ae806f1e16496408e401f800e071c0aa86770ab6079492b81b909de1bdc016401b800a0232007c0090002031400e816302a60484004807502a604dc0e081171e52204c1a98ce70095000603b800102c6054c09040018012001c03b806701620054224801d018a0094000801f001e3e0c00d80ca801f00240038005018a07a403380ff09da33b4007401f801203147d0401d8012031406680070012019c0588015003a) (ReplayFast.packedGroup 2 0x320034003800500120314066800100ce02c400a844d01fa112400e805b0076000c00784b10822103c07f84f306be12cc090861d00360d4c03d800b2576013402383770b8e047401381c702aa180407b8012801f001400483d30022))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26337 : (runProg 6 (evenMask 217) (s26337,get4 s26337 0) p26337).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [20, 12] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z3959 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [42, 47] [16] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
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
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 54] [12] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 54] [60] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 23] [12] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  intro h16 h24 h32 h39 h46 h56 h80 h91 h92 h102 h103 h108 h120 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u28 := (R u92 Z1413 92)
  have u29 := Z1466
  have u93 := Z1467
  have u96 := (R u32 Z1606 32)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u123 := (R u128 (R u124 (R u92 Z3085 92) 124) 128)
  have u122 := (R u128 (R u124 (R u92 Z3091 92) 124) 128)
  have u116 := (R u128 (R u124 (R u92 Z3096 92) 124) 128)
  have u64 := (R u128 Z3264 128)
  have good : Claims4 f s26337 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4026,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z721 u80 80),(R (R Z5129 u91 91) u102 102),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R Z1760 u102 102),(R Z6008 u116 116),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2731,(R (R (R Z7446 u16 16) u80 80) u108 108),Z2731,Z2731⟩⟩,⟨⟨Z158,Z4294,Z158,Z158⟩,⟨(R u92 Z1032 92),Z5312,(R u92 Z1032 92),(R u92 Z1032 92)⟩,⟨(R u39 Z1998 39),(R (R Z6336 u16 16) u80 80),(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7750 u108 108),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z328,(R (R (R Z4606 u56 56) u102 102) u120 120),Z328,Z328⟩,⟨Z1199,Z5501,Z1199,Z1199⟩,⟨Z2247,(R (R Z6764 u16 16) u80 80),Z2247,Z2247⟩,Z3495⟩,⟨⟨Z497,(R Z4829 u102 102),Z497,Z497⟩,⟨(R u93 Z1491 93),(R (R Z5678 u91 91) u102 102),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2490 49),(R (R Z7188 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4106 u56 56) u120 120),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z5179 u56 56) u120 120),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1819,(R Z6096 u123 123),Z1819,Z1819⟩,⟨(R (R Z2786 u102 102) u120 120),(R (R (R (R Z7468 u16 16) u80 80) u108 108) u116 116),(R (R Z2786 u102 102) u120 120),(R (R Z2786 u102 102) u120 120)⟩⟩,⟨⟨Z186,(R Z4374 u91 91),Z186,Z186⟩,⟨Z1101,(R (R Z5404 u56 56) u120 120),Z1101,Z1101⟩,⟨(R (R (R Z2080 u102 102) u103 103) u120 120),Z6416,(R (R (R Z2080 u102 102) u103 103) u120 120),(R (R (R Z2080 u102 102) u103 103) u120 120)⟩,(R u128 Z3293 128)⟩,⟨⟨Z366,(R (R Z4679 u56 56) u120 120),Z366,Z366⟩,⟨(R u93 Z1287 93),(R Z5553 u102 102),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2313 109),(R Z6799 u108 108),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3559⟩,⟨⟨Z517,Z4887,Z517,Z517⟩,⟨(R u29 Z1508 29),Z5768,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2516 113),(R (R Z7231 u24 24) u108 108),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4168,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z933,(R (R Z5231 u56 56) u120 120),Z933,Z933⟩,⟨Z1835,(R Z6212 u116 116),Z1835,Z1835⟩,⟨(R u49 Z2902 49),Z7496,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z244,Z4448,Z244,Z244⟩,⟨Z1137,Z5436,Z1137,Z1137⟩,⟨Z2156,(R Z6544 u108 108),Z2156,Z2156⟩,Z3335⟩,⟨⟨(R Z401 u80 80),(R (R Z4716 u56 56) u120 120),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R Z1358 u122 122),(R (R Z5582 u56 56) u120 120),(R Z1358 u122 122),(R Z1358 u122 122)⟩,⟨(R u109 Z2359 109),Z6848,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3617⟩,⟨⟨(R Z561 u91 91),Z5014,(R Z561 u91 91),(R Z561 u91 91)⟩,⟨(R u29 Z1565 29),(R (R (R Z5812 u56 56) u102 102) u120 120),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2554 113),(R Z7334 u24 24),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3855⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4219 u102 102),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z989,(R Z5279 u102 102),Z989,Z989⟩,⟨Z1934,(R (R Z6310 u16 16) u80 80),Z1934,Z1934⟩,⟨(R Z2972 u60 60),(R (R Z7620 u116 116) u122 122),(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨Z285,(R (R (R Z4500 u56 56) u91 91) u120 120),Z285,Z285⟩,⟨(R Z1170 u24 24),(R (R Z5469 u56 56) u120 120),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z2199,(R (R Z6630 u108 108) u116 116),Z2199,Z2199⟩,Z3434⟩,⟨⟨Z460,(R Z4772 u91 91),Z460,Z460⟩,⟨(R u29 Z1471 29),Z5636,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2409 109),(R (R Z6938 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3677⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R Z5090 u91 91),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5862,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2617 113),(R (R Z7415 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4035 u56 56) u120 120),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z748 u16 16),(R Z5137 u91 91),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1765,(R Z6024 u123 123),Z1765,Z1765⟩,⟨Z2744,(R (R (R Z7450 u16 16) u80 80) u122 122),Z2744,Z2744⟩⟩,⟨⟨Z164,Z4310,Z164,Z164⟩,⟨(R u29 Z1050 29),Z5330,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u39 Z2031 39),(R (R (R Z6343 u16 16) u80 80) u123 123),(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R (R Z3182 u46 46) u64 64),(R (R Z7776 u108 108) u116 116),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨Z334,(R Z4620 u102 102),Z334,Z334⟩,⟨Z1233,(R Z5512 u102 102),Z1233,Z1233⟩,⟨Z2255,(R (R Z6780 u16 16) u80 80),Z2255,Z2255⟩,Z3503⟩,⟨⟨Z501,Z4837,Z501,Z501⟩,⟨(R u93 Z1496 93),(R (R (R Z5689 u56 56) u91 91) u120 120),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2499 49),(R (R Z7194 u16 16) u80 80),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3756⟩⟩,⟨⟨⟨Z35,Z4118,Z35,Z35⟩,⟨Z883,(R (R Z5188 u56 56) u120 120),Z883,Z883⟩,⟨Z1823,(R Z6144 u108 108),Z1823,Z1823⟩,⟨(R u39 Z2804 39),(R (R (R (R Z7472 u16 16) u80 80) u108 108) u123 123),(R u39 Z2804 39),(R u39 Z2804 39)⟩⟩,⟨⟨Z190,(R (R Z4406 u56 56) u120 120),Z190,Z190⟩,⟨Z1113,(R (R Z5413 u56 56) u120 120),Z1113,Z1113⟩,⟨(R u45 Z2089 45),Z6436,(R u45 Z2089 45),(R u45 Z2089 45)⟩,Z3317⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4690,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1316,(R Z5558 u102 102),Z1316,Z1316⟩,⟨(R u109 Z2317 109),(R Z6811 u108 108),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3572⟩,⟨⟨Z524,Z4896,Z524,Z524⟩,⟨(R u93 Z1532 93),(R (R Z5775 u56 56) u120 120),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2521 113),(R (R Z7298 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3811⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4175 u56 56) u120 120),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z944,Z5242,Z944,Z944⟩,⟨Z1845,(R Z6268 u108 108),Z1845,Z1845⟩,⟨(R u113 Z2939 113),(R (R Z7546 u108 108) u116 116),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z256,(R (R Z4454 u56 56) u120 120),Z256,Z256⟩,⟨Z1142,Z5441,Z1142,Z1142⟩,⟨(R Z2161 u46 46),(R Z6560 u122 122),(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3352⟩,⟨⟨(R Z405 u80 80),Z4730,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1380,(R Z5593 u91 91),Z1380,Z1380⟩,⟨(R Z2381 u102 102),(R Z6856 u108 108),(R Z2381 u102 102),(R Z2381 u102 102)⟩,Z3632⟩,⟨⟨Z565,(R (R Z5038 u56 56) u120 120),Z565,Z565⟩,⟨(R u29 Z1569 29),(R (R Z5839 u56 56) u120 120),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨Z2575,(R (R Z7398 u16 16) u80 80),Z2575,Z2575⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4234,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1005,(R Z5284 u102 102),Z1005,Z1005⟩,⟨Z1943,(R (R Z6316 u16 16) u80 80),Z1943,Z1943⟩,⟨Z3016,(R (R Z7653 u24 24) u108 108),Z3016,Z3016⟩⟩,⟨⟨(R Z296 u102 102),(R Z4556 u102 102),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1180,(R Z5476 u102 102),Z1180,Z1180⟩,⟨Z2210,(R (R Z6644 u108 108) u122 122),Z2210,Z2210⟩,Z3455⟩,⟨⟨Z472,Z4799,Z472,Z472⟩,⟨(R u29 Z1475 29),Z5642,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2421 109),(R (R (R Z6944 u16 16) u80 80) u123 123),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3688⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z5098 u56 56) u120 120),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5956,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2650 u56 56) u60 60),(R (R (R Z7421 u16 16) u80 80) u123 123),(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩,(R (R Z3958 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4055,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z773 u80 80),(R (R (R Z5161 u56 56) u102 102) u120 120),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1800,(R Z6056 u24 24),Z1800,Z1800⟩,⟨(R Z2757 u56 56),(R (R (R Z7455 u16 16) u80 80) u116 116),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z172,(R Z4334 u102 102),Z172,Z172⟩,⟨Z1065,(R Z5373 u102 102),Z1065,Z1065⟩,⟨(R u39 Z2039 39),Z6366,(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨(R Z3232 u64 64),(R Z7798 u108 108),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z348 u103 103),(R (R Z4659 u56 56) u120 120),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨(R (R Z1252 u96 96) u120 120),(R Z5525 u91 91),(R (R Z1252 u96 96) u120 120),(R (R Z1252 u96 96) u120 120)⟩,⟨(R Z2266 u60 60),(R (R Z6785 u16 16) u80 80),(R Z2266 u60 60),(R Z2266 u60 60)⟩,Z3525⟩,⟨⟨Z506,(R Z4847 u91 91),Z506,Z506⟩,⟨Z1500,(R (R (R Z5694 u56 56) u91 91) u120 120),Z1500,Z1500⟩,⟨(R u113 Z2508 113),(R (R Z7198 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4138,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z907,(R (R Z5204 u56 56) u120 120),Z907,Z907⟩,⟨Z1827,(R Z6164 u123 123),Z1827,Z1827⟩,⟨Z2831,(R (R Z7479 u16 16) u80 80),Z2831,Z2831⟩⟩,⟨⟨(R u1 Z195 1),Z4418,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1119 u24 24),Z5424,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u109 Z2121 109),(R (R Z6468 u24 24) u108 108),(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3323⟩,⟨⟨Z385,(R (R Z4694 u56 56) u120 120),Z385,Z385⟩,⟨(R Z1328 u28 28),Z5570,(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R u109 Z2321 109),(R Z6820 u24 24),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3591⟩,⟨⟨Z542,(R (R Z4917 u56 56) u120 120),Z542,Z542⟩,⟨(R u93 Z1536 93),(R Z5796 u102 102),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2525 49),(R (R Z7302 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3841⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4188,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z959,(R Z5248 u91 91),Z959,Z959⟩,⟨(R (R Z1865 u108 108) u116 116),(R (R Z6293 u16 16) u80 80),(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨Z2963,(R (R Z7571 u24 24) u108 108),Z2963,Z2963⟩⟩,⟨⟨Z265,Z4468,Z265,Z265⟩,⟨Z1146,(R Z5447 u91 91),Z1146,Z1146⟩,⟨(R Z2184 u108 108),(R Z6580 u116 116),(R Z2184 u108 108),(R Z2184 u108 108)⟩,Z3375⟩,⟨⟨(R u1 Z421 1),Z4744,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R Z1385 u28 28),(R (R Z5613 u56 56) u120 120),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u45 Z2385 45),(R Z6864 u108 108),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3639⟩,⟨⟨Z580,(R (R Z5053 u56 56) u120 120),Z580,Z580⟩,⟨(R (R Z1604 u91 91) u96 96),Z5846,(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨(R u49 Z2579 49),(R (R Z7403 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4246,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u92 Z1017 92),(R (R Z5299 u56 56) u120 120),(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨(R Z1949 u46 46),(R (R (R Z6323 u16 16) u80 80) u108 108),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R Z3020 u60 60),(R Z7662 u24 24),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z300,Z4587,Z300,Z300⟩,⟨Z1184,Z5488,Z1184,Z1184⟩,⟨(R Z2237 u108 108),(R (R Z6664 u116 116) u122 122),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3463⟩,⟨⟨Z483,(R (R Z4809 u56 56) u120 120),Z483,Z483⟩,⟨(R u29 Z1483 29),(R (R Z5648 u56 56) u120 120),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R (R Z2456 u46 46) u64 64),(R (R (R Z7070 u16 16) u24 24) u80 80),(R (R Z2456 u46 46) u64 64),(R (R Z2456 u46 46) u64 64)⟩,Z3708⟩,⟨⟨Z671,Z5110,Z671,Z671⟩,⟨Z1723,Z5980,Z1723,Z1723⟩,⟨(R (R Z2654 u56 56) u60 60),(R (R (R (R Z7427 u16 16) u24 24) u80 80) u108 108),(R (R Z2654 u56 56) u60 60),(R (R Z2654 u56 56) u60 60)⟩,Z3998⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4070,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z5173,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1814 u103 103),(R Z6076 u108 108),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R Z2782 u120 120),(R (R (R Z7462 u16 16) u80 80) u116 116),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z180,(R (R Z4354 u56 56) u120 120),Z180,Z180⟩,⟨(R u93 Z1082 93),(R (R (R Z5386 u56 56) u102 102) u120 120),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z2056 u56 56),(R Z6396 u123 123),(R Z2056 u56 56),(R Z2056 u56 56)⟩,(R u128 Z3245 128)⟩,⟨⟨(R Z352 u103 103),Z4670,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u29 Z1261 29),(R Z5530 u91 91),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u45 Z2303 45),(R (R Z6789 u16 16) u80 80),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3534⟩,⟨⟨Z510,(R (R (R Z4872 u56 56) u102 102) u120 120),Z510,Z510⟩,⟨(R u32 (R u29 Z1504 29) 32),(R (R (R Z5703 u56 56) u91 91) u120 120),(R u32 (R u29 Z1504 29) 32),(R u32 (R u29 Z1504 29) 32)⟩,⟨(R u113 Z2512 113),Z7217,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3769⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4154 u102 102),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z927,Z5217,Z927,Z927⟩,⟨Z1831,Z6184,Z1831,Z1831⟩,⟨(R (R Z2837 u103 103) u120 120),(R (R (R Z7484 u16 16) u80 80) u123 123),(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4435 u102 102),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1131,Z5430,Z1131,Z1131⟩,⟨Z2146,(R (R Z6488 u24 24) u123 123),Z2146,Z2146⟩,Z3327⟩,⟨⟨Z392,Z4706,Z392,Z392⟩,⟨(R u92 Z1336 92),Z5575,(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨(R u109 Z2325 109),Z6840,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3613⟩,⟨⟨Z551,(R (R Z4962 u56 56) u120 120),Z551,Z551⟩,⟨(R u32 (R u29 Z1555 29) 32),(R (R (R Z5803 u56 56) u102 102) u120 120),(R u32 (R u29 Z1555 29) 32),(R u32 (R u29 Z1555 29) 32)⟩,⟨(R u49 Z2529 49),Z7315,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3848⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4202,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z984 u91 91),(R (R (R Z5254 u56 56) u91 91) u120 120),(R Z984 u91 91),(R Z984 u91 91)⟩,⟨(R (R Z1870 u108 108) u116 116),(R (R (R Z6302 u16 16) u24 24) u80 80),(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨(R Z2967 u60 60),Z7601,(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨Z275,(R Z4490 u91 91),Z275,Z275⟩,⟨Z1161,(R Z5453 u91 91),Z1161,Z1161⟩,⟨Z2189,(R Z6602 u108 108),Z2189,Z2189⟩,Z3399⟩,⟨⟨(R u65 Z446 65),(R Z4756 u91 91),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R u92 (R Z1460 u91 91) 92) u96 96),(R (R (R Z5621 u56 56) u102 102) u120 120),(R (R u92 (R Z1460 u91 91) 92) u96 96),(R (R u92 (R Z1460 u91 91) 92) u96 96)⟩,⟨(R u45 Z2395 45),(R (R Z6902 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3649⟩,⟨⟨Z593,(R (R Z5069 u56 56) u120 120),Z593,Z593⟩,⟨(R (R u32 (R (R Z1630 u16 16) u24 24) 32) u64 64),(R (R Z5853 u56 56) u120 120),(R (R u32 (R (R Z1630 u16 16) u24 24) 32) u64 64),(R (R u32 (R (R Z1630 u16 16) u24 24) 32) u64 64)⟩,⟨(R u49 Z2590 49),(R (R Z7407 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4254,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u92 Z1023 92),Z5305,(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨(R u39 Z1987 39),(R (R Z6330 u16 16) u80 80),(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R Z7741 u108 108),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R u39 Z310 39),(R Z4597 u102 102),(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1195,Z5494,Z1195,Z1195⟩,⟨(R Z2241 u123 123),(R Z6692 u122 122),(R Z2241 u123 123),(R Z2241 u123 123)⟩,Z3488⟩,⟨⟨Z491,Z4821,Z491,Z491⟩,⟨(R u93 Z1487 93),(R (R Z5673 u91 91) u102 102),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R (R Z2461 u16 16) u46 46) u64 64),(R (R Z7111 u24 24) u108 108),(R (R (R Z2461 u16 16) u46 46) u64 64),(R (R (R Z2461 u16 16) u46 46) u64 64)⟩,Z3722⟩,⟨⟨Z714,Z5120,Z714,Z714⟩,⟨Z1752,Z5998,Z1752,Z1752⟩,⟨(R u113 Z2708 113),(R (R (R (R Z7431 u16 16) u24 24) u80 80) u122 122),(R u113 Z2708 113),(R u113 Z2708 113)⟩,(R Z4015 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4027,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z722,(R Z5131 u91 91),Z722,Z722⟩,⟨(R Z1761 u102 102),Z6012,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2734,(R (R (R Z7447 u16 16) u80 80) u116 116),Z2734,Z2734⟩⟩,⟨⟨Z159,(R (R Z4298 u56 56) u120 120),Z159,Z159⟩,⟨(R Z1038 u116 116),Z5313,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R u39 Z1999 39),(R (R (R Z6340 u16 16) u80 80) u122 122),(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨Z3158,(R Z7754 u116 116),Z3158,Z3158⟩⟩,⟨⟨Z329,(R (R (R Z4607 u56 56) u102 102) u120 120),Z329,Z329⟩,⟨Z1200,(R (R Z5504 u56 56) u120 120),Z1200,Z1200⟩,⟨Z2249,(R Z6767 u24 24),Z2249,Z2249⟩,Z3496⟩,⟨⟨Z498,Z4831,Z498,Z498⟩,⟨(R u93 Z1492 93),(R (R Z5679 u91 91) u102 102),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2492 49),(R (R Z7189 u16 16) u80 80),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4107 u56 56) u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z5182,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1820,Z6120,Z1820,Z1820⟩,⟨Z2787,(R (R (R Z7469 u16 16) u80 80) u108 108),Z2787,Z2787⟩⟩,⟨⟨Z187,Z4396,Z187,Z187⟩,⟨Z1102,(R (R Z5408 u56 56) u120 120),Z1102,Z1102⟩,⟨(R (R Z2081 u103 103) u120 120),(R Z6424 u108 108),(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,(R u128 (R u124 Z3296 124) 128)⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R (R Z4680 u56 56) u120 120),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R Z1304 u91 91),(R Z5554 u102 102),(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R u109 Z2314 109),Z6801,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3564⟩,⟨⟨Z518,Z4888,Z518,Z518⟩,⟨(R u29 Z1509 29),Z5769,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2517 113),(R (R Z7232 u24 24) u116 116),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4172,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z934,Z5237,Z934,Z934⟩,⟨Z1836,(R Z6224 u122 122),Z1836,Z1836⟩,⟨(R u49 Z2907 49),(R Z7498 u122 122),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z247,Z4450,Z247,Z247⟩,⟨Z1138,Z5437,Z1138,Z1138⟩,⟨(R Z2157 u46 46),(R Z6548 u116 116),(R Z2157 u46 46),(R Z2157 u46 46)⟩,Z3337⟩,⟨⟨Z402,(R (R Z4718 u56 56) u120 120),Z402,Z402⟩,⟨Z1374,(R (R Z5583 u56 56) u120 120),Z1374,Z1374⟩,⟨(R u109 Z2361 109),(R Z6849 u108 108),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3618⟩,⟨⟨(R Z562 u91 91),(R (R Z5017 u56 56) u120 120),(R Z562 u91 91),(R Z562 u91 91)⟩,⟨(R u29 Z1566 29),(R (R (R Z5813 u56 56) u102 102) u120 120),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2555 113),(R (R Z7336 u24 24) u108 108),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3857⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4220 u102 102),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z992,(R Z5280 u102 102),Z992,Z992⟩,⟨Z1936,(R (R Z6312 u16 16) u80 80),Z1936,Z1936⟩,⟨Z3011,(R Z7643 u24 24),Z3011,Z3011⟩⟩,⟨⟨Z287,(R Z4506 u91 91),Z287,Z287⟩,⟨(R Z1172 u24 24),Z5471,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z2204,(R (R Z6632 u108 108) u116 116),Z2204,Z2204⟩,Z3451⟩,⟨⟨Z462,(R Z4775 u102 102),Z462,Z462⟩,⟨(R u29 Z1472 29),Z5638,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2411 109),(R (R (R Z6939 u16 16) u80 80) u108 108),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3679⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z5093 u102 102),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5864 u56 56) u120 120),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2626 u116 116) u123 123),(R (R (R Z7416 u16 16) u80 80) u108 108),(R (R Z2626 u116 116) u123 123),(R (R Z2626 u116 116) u123 123)⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4036 u56 56) u120 120),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z767,Z5152,Z767,Z767⟩,⟨(R u39 Z1770 39),(R (R Z6042 u16 16) u80 80),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨Z2752,(R (R (R Z7451 u16 16) u80 80) u123 123),Z2752,Z2752⟩⟩,⟨⟨Z165,Z4314,Z165,Z165⟩,⟨(R u29 Z1051 29),(R (R Z5336 u56 56) u120 120),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R u39 Z2032 39),(R (R (R Z6344 u16 16) u80 80) u123 123),(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u128 Z3198 128),(R Z7777 u108 108),(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩,⟨⟨Z340,Z4652,Z340,Z340⟩,⟨Z1239,Z5516,Z1239,Z1239⟩,⟨Z2257,(R (R (R Z6781 u16 16) u24 24) u80 80),Z2257,Z2257⟩,Z3505⟩,⟨⟨Z502,(R (R Z4840 u91 91) u102 102),Z502,Z502⟩,⟨(R u93 Z1497 93),(R Z5691 u91 91),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2505 49),(R (R (R Z7195 u16 16) u80 80) u108 108),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4120,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z894,(R (R Z5189 u56 56) u120 120),Z894,Z894⟩,⟨Z1824,(R Z6148 u116 116),Z1824,Z1824⟩,⟨Z2805,(R (R (R Z7474 u16 16) u80 80) u116 116),Z2805,Z2805⟩⟩,⟨⟨Z191,(R (R Z4407 u56 56) u120 120),Z191,Z191⟩,⟨Z1114,(R (R Z5414 u56 56) u120 120),Z1114,Z1114⟩,⟨Z2107,(R Z6440 u122 122),Z2107,Z2107⟩,Z3318⟩,⟨⟨Z380,Z4691,Z380,Z380⟩,⟨Z1317,Z5566,Z1317,Z1317⟩,⟨(R u109 Z2318 109),Z6813,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3574⟩,⟨⟨Z531,(R (R Z4899 u56 56) u120 120),Z531,Z531⟩,⟨(R u93 Z1533 93),(R (R Z5779 u56 56) u120 120),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2522,(R (R Z7299 u16 16) u80 80),Z2522,Z2522⟩,Z3813⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4176 u56 56) u120 120),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z953,(R (R Z5243 u56 56) u120 120),Z953,Z953⟩,⟨Z1848,Z6276,Z1848,Z1848⟩,⟨(R (R Z2942 u122 122) u123 123),(R Z7552 u116 116),(R (R Z2942 u122 122) u123 123),(R (R Z2942 u122 122) u123 123)⟩⟩,⟨⟨Z261,(R (R Z4455 u56 56) u120 120),Z261,Z261⟩,⟨Z1143,Z5442,Z1143,Z1143⟩,⟨Z2171,(R Z6564 u123 123),Z2171,Z2171⟩,Z3357⟩,⟨⟨Z406,Z4732,Z406,Z406⟩,⟨(R Z1381 u28 28),(R (R (R Z5594 u56 56) u91 91) u120 120),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2382,(R Z6857 u116 116),Z2382,Z2382⟩,Z3633⟩,⟨⟨Z567,(R (R Z5043 u56 56) u120 120),Z567,Z567⟩,⟨(R u93 Z1593 93),Z5841,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2576 49),(R (R (R Z7399 u16 16) u24 24) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4238 u56 56) u120 120),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z1010 u24 24) u28 28),(R (R Z5294 u56 56) u120 120),(R (R Z1010 u24 24) u28 28),(R (R Z1010 u24 24) u28 28)⟩,⟨(R Z1945 u46 46),(R (R Z6320 u16 16) u80 80),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z3017,(R (R Z7654 u24 24) u116 116),Z3017,Z3017⟩⟩,⟨⟨(R Z297 u102 102),(R (R Z4575 u56 56) u120 120),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1181,(R (R (R Z5477 u56 56) u102 102) u120 120),Z1181,Z1181⟩,⟨Z2212,(R (R Z6648 u108 108) u123 123),Z2212,Z2212⟩,Z3456⟩,⟨⟨Z473,Z4800,Z473,Z473⟩,⟨(R u29 Z1476 29),(R (R Z5643 u56 56) u120 120),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2424 109),(R Z6974 u24 24),(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3691⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5101,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5964,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2651 u56 56),(R (R (R Z7424 u16 16) u24 24) u80 80),(R Z2651 u56 56),(R Z2651 u56 56)⟩,(R (R Z3959 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4058,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z774 u80 80),(R Z5163 u102 102),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1811,Z6064,Z1811,Z1811⟩,⟨Z2769,(R (R Z7457 u16 16) u80 80),Z2769,Z2769⟩⟩,⟨⟨Z174,Z4342,Z174,Z174⟩,⟨(R u93 Z1070 93),Z5375,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2041,Z6368,Z2041,Z2041⟩,⟨(R Z3234 u64 64),(R Z7803 u116 116),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z349 u103 103),(R (R Z4660 u56 56) u120 120),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R (R Z1253 u96 96) u120 120),(R Z5526 u91 91),(R (R Z1253 u96 96) u120 120),(R (R Z1253 u96 96) u120 120)⟩,⟨(R Z2267 u60 60),(R (R (R Z6786 u16 16) u80 80) u108 108),(R Z2267 u60 60),(R Z2267 u60 60)⟩,Z3527⟩,⟨⟨Z507,(R Z4848 u91 91),Z507,Z507⟩,⟨(R u32 (R u29 Z1501 29) 32),(R Z5697 u91 91),(R u32 (R u29 Z1501 29) 32),(R u32 (R u29 Z1501 29) 32)⟩,⟨(R u113 Z2509 113),(R (R (R Z7199 u16 16) u80 80) u122 122),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3764⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4142 u91 91),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z908,Z5209,Z908,Z908⟩,⟨Z1828,(R (R Z6173 u16 16) u80 80),Z1828,Z1828⟩,⟨(R (R Z2834 u103 103) u120 120),(R (R (R Z7480 u16 16) u80 80) u122 122),(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4424 u91 91),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1120,Z5425,Z1120,Z1120⟩,⟨(R u109 Z2122 109),(R (R Z6472 u24 24) u116 116),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3324⟩,⟨⟨Z386,(R (R Z4695 u56 56) u120 120),Z386,Z386⟩,⟨(R Z1329 u28 28),Z5571,(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨(R u109 Z2322 109),(R (R Z6822 u24 24) u108 108),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3594⟩,⟨⟨Z543,Z4919,Z543,Z543⟩,⟨(R Z1552 u96 96),(R (R (R Z5798 u56 56) u102 102) u120 120),(R Z1552 u96 96),(R Z1552 u96 96)⟩,⟨(R u49 Z2526 49),(R (R Z7303 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3842⟩⟩,⟨⟨⟨Z87,Z4190,Z87,Z87⟩,⟨Z960,(R (R Z5249 u91 91) u102 102),Z960,Z960⟩,⟨(R Z1866 u108 108),(R (R Z6296 u16 16) u80 80),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2964,(R (R Z7572 u24 24) u116 116),Z2964,Z2964⟩⟩,⟨⟨Z267,(R Z4475 u91 91),Z267,Z267⟩,⟨Z1147,(R Z5448 u91 91),Z1147,Z1147⟩,⟨(R (R Z2185 u108 108) u122 122),Z6584,(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,Z3393⟩,⟨⟨(R u65 Z434 65),(R (R Z4747 u56 56) u120 120),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u124 (R u92 Z1454 92) 124),(R Z5618 u102 102),(R u124 (R u92 Z1454 92) 124),(R u124 (R u92 Z1454 92) 124)⟩,⟨(R u45 Z2386 45),(R Z6869 u116 116),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3642⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z5058,(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨(R u32 (R (R (R Z1627 u16 16) u24 24) u28 28) 32),(R (R Z5848 u56 56) u120 120),(R u32 (R (R (R Z1627 u16 16) u24 24) u28 28) 32),(R u32 (R (R (R Z1627 u16 16) u24 24) u28 28) 32)⟩,⟨(R u49 Z2586 49),(R (R (R Z7404 u16 16) u80 80) u108 108),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3877⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4250,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1018,Z5301,Z1018,Z1018⟩,⟨(R u39 Z1980 39),(R (R (R Z6324 u16 16) u80 80) u108 108),(R u39 Z1980 39),(R u39 Z1980 39)⟩,⟨(R Z3023 u60 60),(R (R Z7669 u24 24) u108 108),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z303,(R Z4594 u102 102),Z303,Z303⟩,⟨Z1190,Z5489,Z1190,Z1190⟩,⟨(R (R Z2238 u108 108) u123 123),(R (R Z6668 u116 116) u123 123),(R (R Z2238 u108 108) u123 123),(R (R Z2238 u108 108) u123 123)⟩,Z3464⟩,⟨⟨Z486,(R Z4814 u91 91),Z486,Z486⟩,⟨(R u93 Z1484 93),(R (R Z5649 u56 56) u120 120),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R Z2457 u16 16) u46 46),(R (R Z7077 u16 16) u80 80),(R (R Z2457 u16 16) u46 46),(R (R Z2457 u16 16) u46 46)⟩,Z3710⟩,⟨⟨(R (R Z694 u16 16) u46 46),(R (R Z5111 u56 56) u120 120),(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨Z1733,(R Z5984 u24 24),Z1733,Z1733⟩,⟨Z2681,(R (R (R (R Z7428 u16 16) u24 24) u80 80) u116 116),Z2681,Z2681⟩,Z3999⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4074 u91 91),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z5174 u56 56) u120 120),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1815,(R Z6080 u116 116),Z1815,Z1815⟩,⟨(R (R Z2783 u102 102) u120 120),(R (R Z7463 u16 16) u80 80),(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩⟩,⟨⟨Z182,(R (R Z4355 u56 56) u120 120),Z182,Z182⟩,⟨(R u93 Z1083 93),Z5398,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2074,(R Z6401 u24 24),Z2074,Z2074⟩,(R u128 Z3246 128)⟩,⟨⟨Z353,Z4672,Z353,Z353⟩,⟨(R u29 Z1267 29),(R Z5531 u91 91),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u45 Z2304 45),(R (R (R Z6790 u16 16) u80 80) u122 122),(R u45 Z2304 45),(R u45 Z2304 45)⟩,Z3536⟩,⟨⟨Z511,(R Z4874 u102 102),Z511,Z511⟩,⟨(R u29 Z1505 29),(R (R (R Z5704 u56 56) u91 91) u120 120),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2513 113),(R Z7220 u108 108),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3771⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4156 u102 102),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z930,(R (R Z5218 u56 56) u120 120),Z930,Z930⟩,⟨Z1832,Z6196,Z1832,Z1832⟩,⟨(R (R Z2838 u103 103) u120 120),(R (R (R (R Z7486 u16 16) u80 80) u122 122) u123 123),(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨(R u65 Z227 65),Z4442,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1132,(R Z5431 u91 91),Z1132,Z1132⟩,⟨Z2150,Z6536,Z2150,Z2150⟩,Z3328⟩,⟨⟨Z395,(R (R Z4713 u56 56) u120 120),Z395,Z395⟩,⟨(R u92 Z1344 92),Z5576,(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨(R u109 Z2328 109),(R Z6841 u108 108),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3614⟩,⟨⟨Z556,(R (R Z4975 u56 56) u120 120),Z556,Z556⟩,⟨(R u32 (R u29 Z1556 29) 32),(R Z5805 u102 102),(R u32 (R u29 Z1556 29) 32),(R u32 (R u29 Z1556 29) 32)⟩,⟨(R u49 Z2530 49),(R Z7320 u24 24),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3849⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4203,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z985,(R Z5256 u91 91),Z985,Z985⟩,⟨(R u45 (R u39 Z1873 39) 45),(R (R (R Z6303 u16 16) u24 24) u80 80),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R Z2968 u60 60),(R (R Z7612 u108 108) u116 116),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨Z276,(R Z4492 u91 91),Z276,Z276⟩,⟨Z1164,(R Z5464 u102 102),Z1164,Z1164⟩,⟨Z2193,(R Z6604 u108 108),Z2193,Z2193⟩,Z3417⟩,⟨⟨(R u65 Z447 65),Z4761,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1468 29),(R Z5623 u102 102),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 (R u39 Z2396 39) 45),(R (R Z6933 u16 16) u80 80),(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,Z3672⟩,⟨⟨(R u92 Z594 92),Z5083,(R u92 Z594 92),(R u92 Z594 92)⟩,⟨(R (R u32 (R (R (R Z1631 u16 16) u24 24) u28 28) 32) u64 64),Z5856,(R (R u32 (R (R (R Z1631 u16 16) u24 24) u28 28) 32) u64 64),(R (R u32 (R (R (R Z1631 u16 16) u24 24) u28 28) 32) u64 64)⟩,⟨(R u49 Z2591 49),(R (R (R Z7409 u16 16) u80 80) u123 123),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3881⟩⟩,⟨⟨⟨Z139,(R Z4266 u91 91),Z139,Z139⟩,⟨(R u92 Z1026 92),Z5306,(R u92 Z1026 92),(R u92 Z1026 92)⟩,⟨(R u39 Z1989 39),(R (R Z6332 u16 16) u80 80),(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7742 u116 116),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u39 Z315 39),(R Z4598 u102 102),(R u39 Z315 39),(R u39 Z315 39)⟩,⟨Z1196,(R (R Z5495 u56 56) u120 120),Z1196,Z1196⟩,⟨Z2243,(R Z6696 u123 123),Z2243,Z2243⟩,Z3489⟩,⟨⟨Z492,(R (R Z4822 u56 56) u120 120),Z492,Z492⟩,⟨(R u93 Z1488 93),(R (R Z5674 u91 91) u102 102),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u128 Z2469 128),(R (R Z7173 u16 16) u80 80),(R u128 Z2469 128),(R u128 Z2469 128)⟩,Z3725⟩,⟨⟨(R Z718 u80 80),Z5121,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1753,(R Z6002 u108 108),Z1753,Z1753⟩,⟨(R u113 Z2713 113),(R (R (R (R Z7432 u16 16) u24 24) u80 80) u123 123),(R u113 Z2713 113),(R u113 Z2713 113)⟩,(R Z4016 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4030,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z745 u16 16),(R Z5133 u91 91),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1762,Z6016,Z1762,Z1762⟩,⟨Z2742,(R (R Z7448 u16 16) u80 80),Z2742,Z2742⟩⟩,⟨⟨Z161,(R (R Z4299 u56 56) u120 120),Z161,Z161⟩,⟨Z1042,Z5322,Z1042,Z1042⟩,⟨(R u39 Z2001 39),(R (R (R Z6341 u16 16) u80 80) u123 123),(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R Z3180 u64 64),(R Z7769 u108 108),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z331,(R (R (R Z4608 u56 56) u102 102) u120 120),Z331,Z331⟩,⟨Z1228,(R (R Z5505 u56 56) u120 120),Z1228,Z1228⟩,⟨Z2251,Z6774,Z2251,Z2251⟩,Z3498⟩,⟨⟨Z499,(R (R Z4834 u56 56) u120 120),Z499,Z499⟩,⟨(R u93 Z1493 93),(R Z5687 u91 91),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2493 49),(R (R (R Z7190 u16 16) u24 24) u80 80),(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4108 u56 56) u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z5183 u56 56) u120 120),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1821,(R Z6124 u24 24),Z1821,Z1821⟩,⟨(R u39 Z2801 39),(R (R (R Z7470 u16 16) u80 80) u108 108),(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨Z188,Z4402,Z188,Z188⟩,⟨Z1105,Z5410,Z1105,Z1105⟩,⟨Z2083,(R Z6428 u116 116),Z2083,Z2083⟩,(R u128 (R u124 Z3302 124) 128)⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4686,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1307,(R (R (R Z5555 u56 56) u102 102) u120 120),Z1307,Z1307⟩,⟨(R u109 Z2315 109),(R Z6803 u122 122),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3566⟩,⟨⟨Z519,(R (R Z4890 u56 56) u120 120),Z519,Z519⟩,⟨(R u29 Z1510 29),(R (R Z5770 u56 56) u120 120),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2518 113),(R (R (R Z7295 u16 16) u24 24) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4173 u56 56) u120 120),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z936,(R Z5238 u102 102),Z936,Z936⟩,⟨Z1837,(R (R Z6236 u16 16) u80 80),Z1837,Z1837⟩,⟨(R u49 Z2908 49),(R (R Z7505 u24 24) u108 108),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z249,Z4452,Z249,Z249⟩,⟨Z1139,Z5438,Z1139,Z1139⟩,⟨(R Z2158 u46 46),Z6552,(R Z2158 u46 46),(R Z2158 u46 46)⟩,Z3339⟩,⟨⟨(R Z403 u80 80),(R (R Z4719 u56 56) u120 120),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1375,Z5586,Z1375,Z1375⟩,⟨(R u109 Z2362 109),(R Z6850 u116 116),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3619⟩,⟨⟨(R Z563 u91 91),(R (R (R Z5025 u56 56) u102 102) u120 120),(R Z563 u91 91),(R Z563 u91 91)⟩,⟨(R u29 Z1567 29),(R Z5816 u102 102),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2558 113),(R (R Z7341 u24 24) u123 123),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4230,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z993,(R (R (R Z5281 u56 56) u102 102) u120 120),Z993,Z993⟩,⟨Z1937,(R (R Z6314 u16 16) u80 80),Z1937,Z1937⟩,⟨Z3012,(R (R Z7645 u24 24) u108 108),Z3012,Z3012⟩⟩,⟨⟨Z290,(R Z4510 u91 91),Z290,Z290⟩,⟨Z1175,(R Z5474 u102 102),Z1175,Z1175⟩,⟨Z2205,(R Z6636 u108 108),Z2205,Z2205⟩,Z3452⟩,⟨⟨Z470,(R (R Z4780 u56 56) u120 120),Z470,Z470⟩,⟨(R u29 Z1473 29),(R (R Z5639 u56 56) u120 120),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2412 109),(R (R Z6941 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3680⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5096,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5865 u56 56) u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2644,(R (R (R Z7417 u16 16) u80 80) u116 116),Z2644,Z2644⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4046,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z771 u80 80),(R (R Z5153 u56 56) u120 120),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1789,(R (R Z6044 u16 16) u80 80),Z1789,Z1789⟩,⟨Z2753,(R (R Z7453 u16 16) u80 80),Z2753,Z2753⟩⟩,⟨⟨Z166,Z4318,Z166,Z166⟩,⟨(R u29 Z1056 29),Z5342,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u39 Z2034 39),Z6352,(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨(R Z3209 u122 122),(R Z7782 u116 116),(R Z3209 u122 122),(R Z3209 u122 122)⟩⟩,⟨⟨Z343,Z4656,Z343,Z343⟩,⟨(R (R Z1249 u96 96) u120 120),(R (R Z5517 u56 56) u120 120),(R (R Z1249 u96 96) u120 120),(R (R Z1249 u96 96) u120 120)⟩,⟨Z2260,(R (R Z6783 u16 16) u80 80),Z2260,Z2260⟩,Z3508⟩,⟨⟨Z503,(R Z4842 u91 91),Z503,Z503⟩,⟨(R u93 Z1498 93),(R Z5692 u91 91),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2506 113),(R (R (R Z7196 u16 16) u80 80) u116 116),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4130,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z898,Z5198,Z898,Z898⟩,⟨Z1825,Z6152,Z1825,Z1825⟩,⟨(R u39 Z2807 39),(R (R (R Z7475 u16 16) u80 80) u116 116),(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨Z192,(R (R Z4408 u56 56) u120 120),Z192,Z192⟩,⟨(R Z1117 u24 24),(R Z5419 u91 91),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u109 Z2110 109),(R Z6456 u24 24),(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z3319⟩,⟨⟨Z382,Z4692,Z382,Z382⟩,⟨Z1325,Z5567,Z1325,Z1325⟩,⟨(R u109 Z2319 109),(R Z6815 u122 122),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3575⟩,⟨⟨Z536,(R (R Z4900 u56 56) u120 120),Z536,Z536⟩,⟨(R u93 Z1534 93),(R (R Z5784 u56 56) u120 120),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2523 49),(R (R (R Z7300 u16 16) u80 80) u108 108),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4184,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z954,Z5245,Z954,Z954⟩,⟨Z1851,(R Z6284 u122 122),Z1851,Z1851⟩,⟨Z2953,(R (R Z7554 u116 116) u122 122),Z2953,Z2953⟩⟩,⟨⟨Z262,Z4462,Z262,Z262⟩,⟨Z1144,(R Z5444 u91 91),Z1144,Z1144⟩,⟨Z2180,Z6572,Z2180,Z2180⟩,Z3359⟩,⟨⟨(R u1 Z408 1),Z4733,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1383 u28 28),(R Z5596 u91 91),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u45 Z2383 45),Z6858,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3635⟩,⟨⟨Z569,(R (R Z5047 u56 56) u120 120),Z569,Z569⟩,⟨(R u93 Z1594 93),Z5842,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2577 49),(R (R Z7401 u16 16) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4239 u56 56) u120 120),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z1011 u24 24) u28 28),Z5297,(R (R Z1011 u24 24) u28 28),(R (R Z1011 u24 24) u28 28)⟩,⟨(R Z1946 u46 46),(R (R (R Z6321 u16 16) u80 80) u108 108),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z3018,(R (R Z7658 u24 24) u123 123),Z3018,Z3018⟩⟩,⟨⟨(R Z298 u102 102),(R (R Z4576 u56 56) u120 120),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1182,(R Z5479 u102 102),Z1182,Z1182⟩,⟨Z2230,(R Z6656 u116 116),Z2230,Z2230⟩,Z3460⟩,⟨⟨Z475,(R Z4801 u91 91),Z475,Z475⟩,⟨(R u29 Z1477 29),Z5645,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R Z2433 u103 103),(R Z7009 u108 108),(R Z2433 u103 103),(R Z2433 u103 103)⟩,Z3704⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5106 u102 102),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5972 u16 16) u80 80),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2652 u60 60),(R (R (R Z7425 u16 16) u24 24) u80 80),(R Z2652 u60 60),(R Z2652 u60 60)⟩,Z3976⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4062,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z776,(R Z5164 u102 102),Z776,Z776⟩,⟨(R Z1812 u103 103),Z6068,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2778,(R (R (R Z7459 u16 16) u80 80) u123 123),Z2778,Z2778⟩⟩,⟨⟨Z176,Z4346,Z176,Z176⟩,⟨(R u93 Z1076 93),(R (R Z5378 u56 56) u120 120),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2043,(R Z6376 u108 108),Z2043,Z2043⟩,⟨(R Z3235 u64 64),(R (R Z7818 u108 108) u116 116),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R Z350 u103 103),Z4666,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1254,(R Z5527 u91 91),Z1254,Z1254⟩,⟨(R Z2268 u60 60),(R (R (R Z6787 u16 16) u80 80) u116 116),(R Z2268 u60 60),(R Z2268 u60 60)⟩,Z3528⟩,⟨⟨Z508,(R (R Z4864 u56 56) u120 120),Z508,Z508⟩,⟨(R u32 (R u29 Z1502 29) 32),(R (R (R Z5698 u56 56) u91 91) u120 120),(R u32 (R u29 Z1502 29) 32),(R u32 (R u29 Z1502 29) 32)⟩,⟨(R u113 Z2510 113),(R (R (R Z7200 u16 16) u80 80) u123 123),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3765⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4144 u91 91),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z921,(R Z5210 u91 91),Z921,Z921⟩,⟨Z1829,(R (R Z6176 u16 16) u80 80),Z1829,Z1829⟩,⟨(R Z2835 u120 120),(R (R (R Z7481 u16 16) u80 80) u123 123),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z218,Z4431,Z218,Z218⟩,⟨(R Z1121 u24 24),Z5426,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z2133,(R Z6476 u24 24),Z2133,Z2133⟩,Z3325⟩,⟨⟨Z389,(R (R Z4696 u56 56) u120 120),Z389,Z389⟩,⟨(R Z1330 u28 28),Z5572,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u109 Z2323 109),(R (R Z6823 u24 24) u116 116),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3595⟩,⟨⟨Z545,(R (R Z4933 u56 56) u120 120),Z545,Z545⟩,⟨Z1553,(R Z5801 u102 102),Z1553,Z1553⟩,⟨(R u49 Z2527 49),(R (R (R Z7304 u16 16) u80 80) u122 122),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3843⟩⟩,⟨⟨⟨Z88,Z4194,Z88,Z88⟩,⟨Z968,(R Z5252 u91 91),Z968,Z968⟩,⟨(R (R Z1868 u108 108) u116 116),(R (R Z6300 u16 16) u80 80),(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨Z2965,(R (R Z7575 u24 24) u122 122),Z2965,Z2965⟩⟩,⟨⟨Z269,(R Z4486 u91 91),Z269,Z269⟩,⟨Z1148,(R (R (R Z5450 u56 56) u91 91) u120 120),Z1148,Z1148⟩,⟨(R (R Z2186 u108 108) u122 122),(R Z6592 u122 122),(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,Z3395⟩,⟨⟨(R u65 Z440 65),Z4751,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u124 (R u92 Z1455 92) 124),(R Z5619 u102 102),(R u124 (R u92 Z1455 92) 124),(R u124 (R u92 Z1455 92) 124)⟩,⟨(R u45 (R u39 Z2393 39) 45),(R (R Z6871 u116 116) u122 122),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,Z3644⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R Z5061 u91 91),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨(R (R u32 (R (R Z1628 u24 24) u28 28) 32) u64 64),(R (R Z5849 u56 56) u120 120),(R (R u32 (R (R Z1628 u24 24) u28 28) 32) u64 64),(R (R u32 (R (R Z1628 u24 24) u28 28) 32) u64 64)⟩,⟨(R u49 Z2588 49),(R (R (R Z7405 u16 16) u80 80) u116 116),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4251,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u92 Z1020 92),Z5302,(R u92 Z1020 92),(R u92 Z1020 92)⟩,⟨(R u39 Z1983 39),(R (R (R Z6326 u16 16) u80 80) u116 116),(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R (R Z7671 u24 24) u108 108) u123 123),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z308,(R Z4595 u102 102),Z308,Z308⟩,⟨Z1191,(R (R Z5490 u56 56) u120 120),Z1191,Z1191⟩,⟨(R (R Z2239 u108 108) u123 123),Z6676,(R (R Z2239 u108 108) u123 123),(R (R Z2239 u108 108) u123 123)⟩,Z3465⟩,⟨⟨Z488,(R Z4817 u102 102),Z488,Z488⟩,⟨(R u93 Z1485 93),Z5652,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R Z7078 u16 16) u80 80),(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R (R Z2458 u16 16) u46 46) u64 64)⟩,Z3716⟩,⟨⟨(R (R Z695 u16 16) u46 46),Z5114,(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,⟨Z1735,Z5992,Z1735,Z1735⟩,⟨(R u49 Z2682 49),(R (R (R Z7429 u16 16) u24 24) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z4000⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4086 u102 102),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z5177,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1817 u103 103),Z6084,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R (R Z2784 u102 102) u120 120),(R (R Z7464 u16 16) u80 80),(R (R Z2784 u102 102) u120 120),(R (R Z2784 u102 102) u120 120)⟩⟩,⟨⟨Z184,Z4362,Z184,Z184⟩,⟨Z1091,(R (R Z5399 u56 56) u120 120),Z1091,Z1091⟩,⟨(R (R (R Z2077 u102 102) u103 103) u120 120),(R Z6404 u24 24),(R (R (R Z2077 u102 102) u103 103) u120 120),(R (R (R Z2077 u102 102) u103 103) u120 120)⟩,(R Z3263 u123 123)⟩,⟨⟨Z354,Z4673,Z354,Z354⟩,⟨Z1278,(R (R Z5547 u56 56) u120 120),Z1278,Z1278⟩,⟨(R u45 Z2306 45),(R (R (R Z6791 u16 16) u80 80) u123 123),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3540⟩,⟨⟨Z512,(R Z4875 u102 102),Z512,Z512⟩,⟨(R u29 Z1506 29),(R Z5707 u91 91),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2514 113),Z7223,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3773⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4162,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z931,Z5220,Z931,Z931⟩,⟨Z1833,Z6200,Z1833,Z1833⟩,⟨(R Z2839 u103 103),(R Z7489 u24 24),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u65 Z232 65),Z4444,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1133,Z5433,Z1133,Z1133⟩,⟨Z2151,Z6540,Z2151,Z2151⟩,Z3331⟩,⟨⟨Z398,(R (R Z4714 u56 56) u120 120),Z398,Z398⟩,⟨(R u92 Z1345 92),(R (R Z5577 u56 56) u120 120),(R u92 Z1345 92),(R u92 Z1345 92)⟩,⟨(R u109 Z2356 109),(R Z6842 u116 116),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3615⟩,⟨⟨(R Z559 u91 91),(R (R Z4987 u56 56) u120 120),(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R u32 (R u29 Z1557 29) 32),(R Z5806 u102 102),(R u32 (R u29 Z1557 29) 32),(R u32 (R u29 Z1557 29) 32)⟩,⟨(R u49 Z2531 49),(R Z7325 u108 108),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3852⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4206 u91 91),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z986 u91 91),(R Z5257 u91 91),(R Z986 u91 91),(R Z986 u91 91)⟩,⟨(R u45 Z1880 45),(R (R (R Z6304 u16 16) u24 24) u80 80),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R Z2969 u60 60),(R Z7614 u108 108),(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨Z281,(R (R (R Z4498 u56 56) u91 91) u120 120),Z281,Z281⟩,⟨Z1167,Z5466,Z1167,Z1167⟩,⟨Z2197,(R Z6606 u116 116),Z2197,Z2197⟩,Z3427⟩,⟨⟨Z455,(R (R Z4764 u56 56) u120 120),Z455,Z455⟩,⟨(R u29 Z1469 29),(R Z5624 u102 102),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 (R u39 Z2397 39) 45),(R (R (R Z6934 u16 16) u24 24) u80 80),(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,Z3674⟩,⟨⟨(R u92 Z599 92),(R (R Z5084 u56 56) u120 120),(R u92 Z599 92),(R u92 Z599 92)⟩,⟨(R (R u32 (R (R (R Z1632 u16 16) u24 24) u28 28) 32) u64 64),(R (R Z5858 u56 56) u120 120),(R (R u32 (R (R (R Z1632 u16 16) u24 24) u28 28) 32) u64 64),(R (R u32 (R (R (R Z1632 u16 16) u24 24) u28 28) 32) u64 64)⟩,⟨(R u113 Z2613 113),(R (R (R Z7411 u16 16) u24 24) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3882⟩⟩,⟨⟨⟨Z141,Z4275,Z141,Z141⟩,⟨Z1027,(R (R Z5308 u56 56) u120 120),Z1027,Z1027⟩,⟨(R u39 Z1993 39),(R (R Z6333 u16 16) u80 80),(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7748 u108 108) u116 116),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u39 Z318 39),(R Z4600 u102 102),(R u39 Z318 39),(R u39 Z318 39)⟩,⟨Z1197,Z5498,Z1197,Z1197⟩,⟨Z2244,(R (R Z6749 u16 16) u80 80),Z2244,Z2244⟩,Z3491⟩,⟨⟨Z495,Z4824,Z495,Z495⟩,⟨(R u93 Z1489 93),(R (R Z5675 u91 91) u102 102),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u128 Z2475 128),(R Z7176 u24 24),(R u128 Z2475 128),(R u128 Z2475 128)⟩,Z3726⟩,⟨⟨(R Z719 u80 80),(R (R Z5123 u56 56) u120 120),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1754,(R Z6004 u108 108),Z1754,Z1754⟩,⟨(R u113 Z2719 113),(R (R Z7444 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z4022⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4034 u56 56) u120 120),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z747 u16 16),(R (R (R Z5134 u56 56) u91 91) u120 120),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1763 u102 102),(R Z6020 u122 122),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2743,(R (R Z7449 u16 16) u80 80),Z2743,Z2743⟩⟩,⟨⟨Z163,Z4306,Z163,Z163⟩,⟨(R u29 Z1044 29),(R (R Z5323 u56 56) u120 120),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z2030,(R (R (R Z6342 u16 16) u80 80) u123 123),Z2030,Z2030⟩,⟨(R (R Z3181 u46 46) u64 64),(R Z7770 u116 116),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨Z332,(R Z4618 u102 102),Z332,Z332⟩,⟨Z1230,Z5508,Z1230,Z1230⟩,⟨Z2253,(R (R Z6779 u16 16) u80 80),Z2253,Z2253⟩,Z3500⟩,⟨⟨Z500,Z4836,Z500,Z500⟩,⟨(R u93 Z1495 93),(R Z5688 u91 91),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2497 49),(R (R Z7192 u16 16) u80 80),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4114,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z5186,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1822,Z6132,Z1822,Z1822⟩,⟨Z2802,(R (R (R (R Z7471 u16 16) u80 80) u108 108) u122 122),Z2802,Z2802⟩⟩,⟨⟨Z189,(R (R Z4405 u56 56) u120 120),Z189,Z189⟩,⟨Z1112,Z5411,Z1112,Z1112⟩,⟨(R u45 Z2084 45),Z6432,(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u128 (R (R Z3314 u96 96) u120 120) 128)⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4688,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1315,(R Z5557 u102 102),Z1315,Z1315⟩,⟨(R u109 Z2316 109),(R Z6806 u24 24),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3570⟩,⟨⟨Z522,(R (R Z4894 u56 56) u120 120),Z522,Z522⟩,⟨(R u93 Z1531 93),Z5774,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2519 113),(R (R Z7297 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4174 u56 56) u120 120),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z941,Z5240,Z941,Z941⟩,⟨Z1838,Z6256,Z1838,Z1838⟩,⟨Z2916,(R (R Z7506 u24 24) u116 116),Z2916,Z2916⟩⟩,⟨⟨Z255,(R (R Z4453 u56 56) u120 120),Z255,Z255⟩,⟨Z1140,(R (R Z5439 u56 56) u120 120),Z1140,Z1140⟩,⟨(R Z2159 u46 46),Z6556,(R Z2159 u46 46),(R Z2159 u46 46)⟩,Z3351⟩,⟨⟨(R Z404 u80 80),(R (R Z4720 u56 56) u120 120),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1376,(R (R Z5589 u91 91) u102 102),Z1376,Z1376⟩,⟨(R u109 Z2365 109),Z6851,(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3620⟩,⟨⟨(R Z564 u91 91),(R Z5028 u102 102),(R Z564 u91 91),(R Z564 u91 91)⟩,⟨(R u29 Z1568 29),Z5838,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R (R Z2574 u116 116) u122 122),(R Z7389 u122 122),(R (R Z2574 u116 116) u122 122),(R (R Z2574 u116 116) u122 122)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4231,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z999,(R Z5283 u102 102),Z999,Z999⟩,⟨Z1940,(R (R Z6315 u16 16) u80 80),Z1940,Z1940⟩,⟨Z3015,(R (R Z7646 u24 24) u116 116),Z3015,Z3015⟩⟩,⟨⟨(R Z295 u102 102),(R Z4512 u91 91),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1179,(R Z5475 u102 102),Z1179,Z1179⟩,⟨Z2209,(R Z6640 u108 108),Z2209,Z2209⟩,Z3454⟩,⟨⟨Z471,Z4789,Z471,Z471⟩,⟨(R u29 Z1474 29),Z5641,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2420 109),(R (R Z6942 u16 16) u80 80),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3684⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z5097,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5871 u56 56) u120 120),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2649 u56 56) u60 60),(R (R Z7419 u16 16) u80 80),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩,Z3923⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4050,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z772 u80 80),(R Z5160 u102 102),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1799,Z6052,Z1799,Z1799⟩,⟨Z2754,(R (R (R Z7454 u16 16) u80 80) u108 108),Z2754,Z2754⟩⟩,⟨⟨Z167,(R Z4322 u91 91),Z167,Z167⟩,⟨(R u29 Z1057 29),(R (R Z5348 u56 56) u120 120),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u39 Z2035 39),Z6364,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨Z3211,(R (R Z7797 u108 108) u116 116),Z3211,Z3211⟩⟩,⟨⟨Z347,(R (R Z4658 u56 56) u120 120),Z347,Z347⟩,⟨(R (R Z1251 u96 96) u120 120),(R (R Z5523 u91 91) u102 102),(R (R Z1251 u96 96) u120 120),(R (R Z1251 u96 96) u120 120)⟩,⟨(R Z2263 u60 60),(R (R Z6784 u16 16) u80 80),(R Z2263 u60 60),(R Z2263 u60 60)⟩,Z3512⟩,⟨⟨Z504,(R (R (R Z4845 u56 56) u91 91) u120 120),Z504,Z504⟩,⟨(R u93 Z1499 93),(R Z5693 u91 91),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2507 113),(R (R Z7197 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4136,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z906,(R Z5199 u102 102),Z906,Z906⟩,⟨Z1826,(R Z6160 u122 122),Z1826,Z1826⟩,⟨Z2828,(R (R (R (R Z7477 u16 16) u80 80) u116 116) u123 123),Z2828,Z2828⟩⟩,⟨⟨Z193,Z4414,Z193,Z193⟩,⟨(R Z1118 u24 24),(R Z5422 u102 102),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u109 Z2116 109),(R Z6460 u24 24),(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z3320⟩,⟨⟨Z383,(R (R Z4693 u56 56) u120 120),Z383,Z383⟩,⟨Z1327,(R (R Z5568 u56 56) u120 120),Z1327,Z1327⟩,⟨(R u109 Z2320 109),(R Z6819 u24 24),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3589⟩,⟨⟨Z539,Z4903,Z539,Z539⟩,⟨(R u93 Z1535 93),(R (R Z5785 u56 56) u120 120),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2524 49),(R (R (R Z7301 u16 16) u80 80) u116 116),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4186,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z957,Z5246,Z957,Z957⟩,⟨Z1857,(R Z6288 u123 123),Z1857,Z1857⟩,⟨Z2956,(R Z7568 u24 24),Z2956,Z2956⟩⟩,⟨⟨Z263,Z4467,Z263,Z263⟩,⟨Z1145,(R (R Z5445 u91 91) u102 102),Z1145,Z1145⟩,⟨(R (R Z2183 u108 108) u122 122),(R Z6576 u108 108),(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,Z3368⟩,⟨⟨(R u1 Z414 1),Z4738,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1384 u28 28),(R Z5597 u91 91),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u45 (R u39 Z2384 39) 45),(R (R Z6863 u108 108) u116 116),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,Z3637⟩,⟨⟨Z574,(R (R Z5052 u56 56) u120 120),Z574,Z574⟩,⟨(R u93 Z1595 93),(R (R Z5843 u56 56) u120 120),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2578 49),(R (R Z7402 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4240 u56 56) u120 120),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1016,Z5298,Z1016,Z1016⟩,⟨(R Z1948 u46 46),(R (R (R Z6322 u16 16) u80 80) u108 108),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z3019,(R (R Z7660 u24 24) u108 108),Z3019,Z3019⟩⟩,⟨⟨(R Z299 u102 102),Z4586,(R Z299 u102 102),(R Z299 u102 102)⟩,⟨Z1183,(R Z5480 u102 102),Z1183,Z1183⟩,⟨(R (R Z2236 u108 108) u123 123),(R Z6660 u116 116),(R (R Z2236 u108 108) u123 123),(R (R Z2236 u108 108) u123 123)⟩,Z3462⟩,⟨⟨Z478,Z4806,Z478,Z478⟩,⟨(R u29 Z1480 29),Z5646,(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨Z2435,(R (R Z7068 u16 16) u80 80),Z2435,Z2435⟩,Z3706⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5109,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1712,Z5976,Z1712,Z1712⟩,⟨(R (R Z2653 u56 56) u60 60),(R (R (R Z7426 u16 16) u24 24) u80 80),(R (R Z2653 u56 56) u60 60),(R (R Z2653 u56 56) u60 60)⟩,Z3978⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4068,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z830,Z5172,Z830,Z830⟩,⟨(R Z1813 u103 103),(R Z6074 u108 108),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R (R Z2781 u102 102) u120 120),(R (R (R Z7461 u16 16) u80 80) u108 108),(R (R Z2781 u102 102) u120 120),(R (R Z2781 u102 102) u120 120)⟩⟩,⟨⟨Z178,Z4350,Z178,Z178⟩,⟨(R u93 Z1077 93),Z5380,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2045,(R Z6392 u122 122),Z2045,Z2045⟩,⟨Z3237,(R Z7823 u108 108),Z3237,Z3237⟩⟩,⟨⟨(R Z351 u103 103),Z4668,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨(R u29 Z1255 29),(R (R (R Z5528 u56 56) u91 91) u120 120),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u45 Z2302 45),(R (R Z6788 u16 16) u80 80),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3531⟩,⟨⟨Z509,(R Z4869 u102 102),Z509,Z509⟩,⟨(R u32 (R u29 Z1503 29) 32),(R Z5701 u91 91),(R u32 (R u29 Z1503 29) 32),(R u32 (R u29 Z1503 29) 32)⟩,⟨(R u113 Z2511 113),(R Z7215 u24 24),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3767⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4152,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z926,(R Z5213 u102 102),Z926,Z926⟩,⟨Z1830,Z6180,Z1830,Z1830⟩,⟨(R (R Z2836 u103 103) u120 120),(R (R (R Z7483 u16 16) u80 80) u122 122),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4434 u102 102),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1122,(R (R Z5427 u56 56) u120 120),Z1122,Z1122⟩,⟨Z2136,(R (R Z6484 u24 24) u122 122),Z2136,Z2136⟩,Z3326⟩,⟨⟨Z391,Z4702,Z391,Z391⟩,⟨(R u92 Z1335 92),(R (R Z5573 u56 56) u120 120),(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨(R u109 Z2324 109),Z6839,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3596⟩,⟨⟨Z547,Z4942,Z547,Z547⟩,⟨(R u32 (R u29 Z1554 29) 32),(R Z5802 u102 102),(R u32 (R u29 Z1554 29) 32),(R u32 (R u29 Z1554 29) 32)⟩,⟨(R u49 Z2528 49),(R (R (R Z7305 u16 16) u80 80) u123 123),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3847⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4198,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z983 u91 91),(R Z5253 u91 91),(R Z983 u91 91),(R Z983 u91 91)⟩,⟨(R (R Z1869 u108 108) u116 116),(R (R (R Z6301 u16 16) u24 24) u80 80),(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨Z2966,(R (R Z7576 u24 24) u123 123),Z2966,Z2966⟩⟩,⟨⟨Z270,(R Z4488 u91 91),Z270,Z270⟩,⟨Z1160,(R Z5452 u91 91),Z1160,Z1160⟩,⟨(R (R Z2188 u108 108) u122 122),(R Z6596 u123 123),(R (R Z2188 u108 108) u122 122),(R (R Z2188 u108 108) u122 122)⟩,Z3397⟩,⟨⟨(R u65 Z441 65),Z4755,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u124 (R u92 Z1459 92) 124),(R Z5620 u102 102),(R u124 (R u92 Z1459 92) 124),(R u124 (R u92 Z1459 92) 124)⟩,⟨(R u45 Z2394 45),(R (R Z6886 u16 16) u80 80),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3647⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R Z5064 u102 102),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),Z5852,(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64)⟩,⟨(R u49 Z2589 49),(R (R Z7406 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4252,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1021,(R (R Z5303 u56 56) u120 120),Z1021,Z1021⟩,⟨(R u39 Z1984 39),(R (R (R Z6328 u16 16) u80 80) u116 116),(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7734 u108 108),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u39 Z309 39),(R Z4596 u102 102),(R u39 Z309 39),(R u39 Z309 39)⟩,⟨Z1193,Z5493,Z1193,Z1193⟩,⟨(R (R Z2240 u108 108) u123 123),(R Z6680 u122 122),(R (R Z2240 u108 108) u123 123),(R (R Z2240 u108 108) u123 123)⟩,Z3467⟩,⟨⟨Z489,Z4819,Z489,Z489⟩,⟨(R u93 Z1486 93),(R (R (R Z5668 u56 56) u91 91) u120 120),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z7080 u16 16) u80 80) u123 123),(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,Z3719⟩,⟨⟨(R Z696 u46 46),(R Z5115 u91 91),(R Z696 u46 46),(R Z696 u46 46)⟩,⟨Z1736,Z5996,Z1736,Z1736⟩,⟨(R u49 Z2688 49),(R (R (R Z7430 u16 16) u24 24) u80 80),(R u49 Z2688 49),(R u49 Z2688 49)⟩,(R Z4002 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4094,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z5178,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1818,(R Z6092 u122 122),Z1818,Z1818⟩,⟨(R Z2785 u102 102),(R (R (R Z7466 u16 16) u80 80) u123 123),(R Z2785 u102 102),(R Z2785 u102 102)⟩⟩,⟨⟨Z185,Z4366,Z185,Z185⟩,⟨Z1095,Z5403,Z1095,Z1095⟩,⟨(R (R (R Z2079 u102 102) u103 103) u120 120),Z6412,(R (R (R Z2079 u102 102) u103 103) u120 120),(R (R (R Z2079 u102 102) u103 103) u120 120)⟩,(R u128 (R u124 Z3291 124) 128)⟩,⟨⟨Z360,(R (R Z4678 u56 56) u120 120),Z360,Z360⟩,⟨(R u93 Z1286 93),(R Z5552 u102 102),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R (R u45 Z2312 45) u46 46),(R Z6794 u24 24),(R (R u45 Z2312 45) u46 46),(R (R u45 Z2312 45) u46 46)⟩,Z3543⟩,⟨⟨Z513,(R (R Z4885 u56 56) u120 120),Z513,Z513⟩,⟨(R u29 Z1507 29),(R (R (R Z5757 u56 56) u102 102) u120 120),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2515 113),(R Z7224 u122 122),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3774⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4164,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z932,Z5230,Z932,Z932⟩,⟨Z1834,(R Z6208 u108 108),Z1834,Z1834⟩,⟨(R u49 Z2895 49),(R Z7494 u108 108),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u65 Z233 65),Z4446,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1134,(R Z5434 u102 102),Z1134,Z1134⟩,⟨Z2152,(R Z6542 u108 108),Z2152,Z2152⟩,Z3333⟩,⟨⟨(R Z400 u80 80),(R (R Z4715 u56 56) u120 120),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u92 Z1347 92),Z5580,(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨(R u109 Z2358 109),Z6843,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3616⟩,⟨⟨Z560,(R (R (R Z4998 u56 56) u91 91) u120 120),Z560,Z560⟩,⟨(R u29 Z1564 29),(R (R (R Z5807 u56 56) u102 102) u120 120),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2532 49),Z7327,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4207 u91 91),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z988 u91 91),(R (R Z5273 u56 56) u120 120),(R Z988 u91 91),(R Z988 u91 91)⟩,⟨(R (R Z1920 u102 102) u103 103),(R (R Z6309 u16 16) u80 80),(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,⟨(R Z2970 u60 60),(R Z7618 u116 116),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z284,(R (R (R Z4499 u56 56) u91 91) u120 120),Z284,Z284⟩,⟨(R Z1169 u24 24),Z5467,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z2198,(R Z6608 u116 116),Z2198,Z2198⟩,Z3433⟩,⟨⟨Z459,Z4769,Z459,Z459⟩,⟨(R u29 Z1470 29),(R (R Z5634 u56 56) u120 120),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2398 45),(R (R Z6936 u16 16) u80 80),(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3675⟩,⟨⟨(R u92 Z605 92),Z5089,(R u92 Z605 92),(R u92 Z605 92)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5859 u56 56) u120 120),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2614 113),(R (R Z7413 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3883⟩⟩,⟨⟨⟨Z152,Z4286,Z152,Z152⟩,⟨(R u92 Z1029 92),(R (R Z5309 u56 56) u120 120),(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨(R u39 Z1996 39),(R (R Z6335 u16 16) u80 80),(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7749 u108 108),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u39 Z320 39),(R (R (R Z4605 u56 56) u102 102) u120 120),(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1198,(R (R Z5499 u56 56) u120 120),Z1198,Z1198⟩,⟨Z2246,(R Z6752 u24 24),Z2246,Z2246⟩,Z3493⟩,⟨⟨Z496,Z4825,Z496,Z496⟩,⟨(R u93 Z1490 93),(R (R (R (R Z5676 u56 56) u91 91) u102 102) u120 120),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R Z2483 u80 80) u108 108),Z7183,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,Z3729⟩,⟨⟨(R Z720 u80 80),Z5126,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R Z1759 u102 102),(R Z6006 u116 116),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u113 Z2720 113),(R (R Z7445 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z4023⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26337 ok26337)
