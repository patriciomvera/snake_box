import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
private def s30806 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3449251) (lf 57349) (lf 57349)) (node (lf 85837127663780156267462668) (lf 7526974227183351070744) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 11806208975238779568176) (lf 864790090139303988) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 6912794663) (lf 6789140486433576091660) (lf 6912794663) (lf 6912794663))) (node (node (lf 13356032135) (lf 85767544659996) (lf 13356032135) (lf 13356032135)) (node (lf 57727112241161) (lf 8855446045267516456984) (lf 57727112241161) (lf 57727112241161)) (node (lf 15638012101) (lf 891797947497889800) (lf 15638012101) (lf 15638012101)) (node (lf 16040911023) (lf 127554489745446) (lf 16040911023) (lf 16040911023))) (node (node (lf 112711552835717) (lf 1080962877555081268) (lf 112711552835717) (lf 112711552835717)) (node (lf 96218744414351) (lf 7379508364282998194206) (lf 96218744414351) (lf 96218744414351)) (node (lf 7986667591) (lf 15838961772) (lf 7986667591) (lf 7986667591)) (node (lf 17248952513) (lf 1107976775717486630) (lf 17248952513) (lf 17248952513))) (node (node (lf 46732801187861) (lf 86871082516496) (lf 46732801187861) (lf 46732801187861)) (node (lf 35737953542185) (lf 7527082324569524437036) (lf 35737953542185) (lf 35737953542185)) (node (lf 794719) (lf 7305550239107557474312) (lf 794719) (lf 794719)) (lf 3309873))) (node (node (node (lf 1204363) (lf 878296495001272336) (lf 1204363) (lf 1204363)) (node (lf 319523) (lf 8264898033328603856920) (lf 319523) (lf 319523)) (node (lf 1614019) (lf 117661166649416) (lf 1614019) (lf 1614019)) (node (lf 108807456308923179341512744) (lf 127552879132686) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 110511187370119) (lf 11274616867) (lf 110511187370119) (lf 110511187370119)) (node (lf 128104447402121) (lf 7895990175650529263644) (lf 128104447402121) (lf 128104447402121)) (node (lf 12249124504285601153036) (lf 891797947766325260) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 17248952559) (lf 127555697705016) (lf 17248952559) (lf 17248952559))) (node (node (lf 87420906365067) (lf 900825483422752832) (lf 87420906365067) (lf 87420906365067)) (node (lf 62126769446959) (lf 918821191039942686) (lf 62126769446959) (lf 62126769446959)) (node (lf 5839167561) (lf 828753601303609382) (lf 5839167561) (lf 5839167561)) (node (lf 3227913) (lf 1071964470836232240) (lf 3227913) (lf 3227913))) (node (node (lf 17044108140563) (lf 7084324422609508073488) (lf 17044108140563) (lf 17044108140563)) (node (lf 105565532782744) (lf 8855337969871575646252) (lf 105565532782744) (lf 105565532782744)) (node (lf 843877) (lf 134149546344456) (lf 843877) (lf 843877)) (lf 3293509))) (node (node (node (lf 4630814725) (lf 878294296514854936) (lf 4630814725) (lf 4630814725)) (node (lf 125905692598437) (lf 783709903683698712) (lf 125905692598437) (lf 125905692598437)) (node (lf 1630279) (lf 7896125303430559924288) (lf 1630279) (lf 1630279)) (node (lf 15906726059) (lf 127553281785876) (lf 15906726059) (lf 15906726059))) (node (node (lf 7379454317793767399558) (lf 810742501865848876) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 11745452171) (lf 8265006121918684200988) (lf 11745452171) (lf 11745452171)) (node (lf 1958111) (lf 1044920335231418382) (lf 1958111) (lf 1958111)) (node (lf 7852433461) (lf 129757942218856) (lf 7852433461) (lf 7852433461))) (node (node (lf 6420178585566483398790) (lf 1008918473160097859) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 12148170899) (lf 8855211866882985787432) (lf 12148170899) (lf 12148170899)) (node (lf 598041) (lf 891813891691561016) (lf 598041) (lf 598041)) (node (lf 3277079) (lf 1153029269094957112) (lf 3277079) (lf 3277079))) (node (node (lf 963857191810515078) (lf 7084360451406527102992) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1466523) (lf 109962840309806) (lf 1466523) (lf 1466523)) (node (lf 1990851) (lf 828737101985349640) (lf 1990851) (lf 1990851)) (lf 3490139))) (node (node (node (lf 4764803079) (lf 878294296783290396) (lf 4764803079) (lf 4764803079)) (node (lf 127004935774343) (lf 864774696976515096) (lf 127004935774343) (lf 127004935774343)) (node (lf 57729259987013) (lf 8855401037858544992332) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906676941) (lf 1107967979624464406) (lf 15906676941) (lf 15906676941))) (node (node (lf 42333143932933) (lf 864786796906020910) (lf 42333143932933) (lf 42333143932933)) (node (lf 130303739125901) (lf 7379454321087469649950) (lf 130303739125901) (lf 130303739125901)) (node (lf 1974417) (lf 10403102742) (lf 1974417) (lf 1974417)) (node (lf 7852597305) (lf 1153012775078117412) (lf 7852597305) (lf 7852597305))) (node (node (lf 10134659219) (lf 83572547584016) (lf 10134659219) (lf 10134659219)) (node (lf 99517816152213) (lf 8855337967672552390696) (lf 99517816152213) (lf 99517816152213)) (node (lf 999920077649821850) (lf 1062977065811017832) (lf 999920077649821850) (lf 999920077649821850)) (lf 3326245)) (node (node (lf 84122707067016) (lf 7527172381168909221904) (lf 84122707067016) (lf 84122707067016)) (node (lf 12684992669) (lf 7896125293534955274286) (lf 12684992669) (lf 12684992669)) (node (lf 15638241445) (lf 1153049057083326472) (lf 15638241445) (lf 15638241445)) (lf 3178861)))) (node (node (node (node (lf 548871) (lf 3359103) (lf 548871) (lf 548871)) (node (lf 990895282651873420) (lf 6198817661073102192664) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1441187618913452080) (lf 918833285667848244) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 15638257831) (lf 1044912086343614476) (lf 15638257831) (lf 15638257831))) (node (node (lf 40133852274697) (lf 783715955963707422) (lf 40133852274697) (lf 40133852274697)) (node (lf 31338833158153) (lf 8264852999531353325596) (lf 31338833158153) (lf 31338833158153)) (node (lf 1044945627757707400) (lf 1098963530357309448) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 62129856913457) (lf 17181229094) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 7527046280383705464964) (lf 13422362691) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1071952929991475342) (lf 109961766567966) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 135804116164807) (lf 747687708499165220) (lf 135804116164807) (lf 135804116164807)) (node (lf 3187075) (lf 1153049059096592422) (lf 3187075) (lf 3187075))) (node (node (lf 99516339626131) (lf 6346436645261274316816) (lf 99516339626131) (lf 99516339626131)) (node (lf 3825639449) (lf 105564659515436) (lf 3825639449) (lf 3825639449)) (node (lf 778271) (lf 6124994647185017716744) (lf 778271) (lf 778271)) (lf 3391803))) (node (node (node (lf 1597587) (lf 10939924496) (lf 1597587) (lf 1597587)) (node (lf 1368227) (lf 94568200896536) (lf 1368227) (lf 1368227)) (node (lf 1613893) (lf 117661435084876) (lf 1613893) (lf 1613893)) (node (lf 132506789388457) (lf 1153012773601722382) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 110510650499205) (lf 900827139132686376) (lf 110510650499205) (lf 110510650499205)) (node (lf 128105521160329) (lf 7379508363183486566428) (lf 128105521160329) (lf 128105521160329)) (node (lf 15906480325) (lf 1098963530625744908) (lf 15906480325) (lf 15906480325)) (node (lf 17248952553) (lf 17181376568) (lf 17248952553) (lf 17248952553))) (node (node (lf 96216999387271) (lf 105558753960000) (lf 96216999387271) (lf 96216999387271)) (node (lf 62125695672361) (lf 1008893184392724510) (lf 62125695672361) (lf 62125695672361)) (node (lf 712777) (lf 1062940781927301158) (lf 712777) (lf 712777)) (node (lf 3178765) (lf 1062958370958917680) (lf 3178765) (lf 3178765))) (node (node (lf 10256777027746147745798) (lf 7895981161854204739600) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 516147) (lf 8855355984270085161004) (lf 516147) (lf 516147)) (node (lf 1892581) (lf 738665108900970504) (lf 1892581) (lf 1892581)) (lf 3227975))) (node (node (node (lf 13221568645) (lf 810737553325326360) (lf 13221568645) (lf 13221568645)) (node (lf 125906229502117) (lf 98966247473176) (lf 125906229502117) (lf 125906229502117)) (node (lf 98531217821732469624815622) (lf 1080969471202066496) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 62129722466349) (lf 828743699055116308) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 9597722763) (lf 900827139401121836) (lf 9597722763) (lf 9597722763)) (node (lf 1417261) (lf 918820091528314908) (lf 1417261) (lf 1417261)) (node (lf 14966907023) (lf 1107970730014720014) (lf 14966907023) (lf 14966907023)) (node (lf 2023543) (lf 17181769832) (lf 2023543) (lf 2023543))) (node (node (lf 26939175854089) (lf 123156241842260) (lf 26939175854089) (lf 26939175854089)) (node (lf 1482805) (lf 783718699776720936) (lf 1482805) (lf 1482805)) (node (lf 778315) (lf 1044942876092203076) (lf 778315) (lf 778315)) (node (lf 3440925) (lf 1153052358839484472) (lf 3440925) (lf 3440925))) (node (node (lf 1677910037) (lf 8855247882485865283600) (lf 1677910037) (lf 1677910037)) (node (lf 4362575917) (lf 123156980039726) (lf 4362575917) (lf 4362575917)) (node (lf 7315726437) (lf 1062924286098276360) (lf 7315726437) (lf 7315726437)) (lf 3408225))) (node (node (node (lf 2617434119) (lf 878297595318222876) (lf 2617434119) (lf 2617434119)) (node (lf 1035920284480454790) (lf 7896107267041817853976) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 57729259986953) (lf 1080987063388209236) (lf 57729259986953) (lf 57729259986953)) (node (lf 8855504637150434525356) (lf 11006246948) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 86321394720907) (lf 918841538044854318) (lf 86321394720907) (lf 86321394720907)) (node (lf 1062952877763674276) (lf 6641602572536254922782) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 15101141137) (lf 882790749182656534) (lf 15101141137) (lf 15101141137)) (node (lf 17248985309) (lf 1107975676205858852) (lf 17248985309) (lf 17248985309))) (node (node (lf 14161207443) (lf 684626313834856464) (lf 14161207443) (lf 14161207443)) (node (lf 101716973625493) (lf 1080956277062533160) (lf 101716973625493) (lf 101716973625493)) (node (lf 6510321693) (lf 140753058881640) (lf 6510321693) (lf 6510321693)) (lf 3309863)) (node (node (lf 101165338624136) (lf 8855337954478412857360) (lf 101165338624136) (lf 101165338624136)) (node (lf 4362592303) (lf 1008901980485746734) (lf 4362592303) (lf 4362592303)) (node (lf 16443547845) (lf 90169349013516) (lf 16443547845) (lf 16443547845)) (lf 3162479)))) (node (node (node (node (lf 1138821) (lf 3506559) (lf 1138821) (lf 1138821)) (node (lf 10551960982613777399822) (lf 7379409281792660979736) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1153027620231151800) (lf 109964048269376) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16577781959) (lf 8707691942095406694412) (lf 16577781959) (lf 16577781959))) (node (node (lf 79791760605864921497911300) (lf 89620801552414) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 57728186064937) (lf 94568469331996) (lf 57728186064937) (lf 57728186064937)) (node (lf 13758980235) (lf 698139315498287116) (lf 13758980235) (lf 13758980235)) (node (lf 1657386792662171696) (lf 15570108464) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 1171471) (lf 1597524) (lf 1171471) (lf 1171471)) (node (lf 26941189365801) (lf 123155906297886) (lf 26941189365801) (lf 26941189365801)) (node (lf 135804116066455) (lf 891802896575283236) (lf 135804116066455) (lf 135804116066455)) (node (lf 3260675) (lf 891813885987192880) (lf 3260675) (lf 3260675))) (node (node (lf 99516339626117) (lf 7379454313390888255504) (lf 99516339626117) (lf 99516339626117)) (node (lf 3825541145) (lf 117659287601196) (lf 3825541145) (lf 3825541145)) (node (lf 1827031) (lf 91268592222216) (lf 1827031) (lf 1827031)) (lf 3408193))) (node (node (node (lf 1409359877) (lf 900799095143686160) (lf 1409359877) (lf 1409359877)) (node (lf 29140078370853) (lf 7895981166252251250712) (lf 29140078370853) (lf 29140078370853)) (node (lf 97926681115941660810297348) (lf 15033172052) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1080992019110461608) (lf 140747018207246) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 92919001391241) (lf 107213658685480) (lf 92919001391241) (lf 92919001391241)) (node (lf 8560118005452542083208) (lf 8264952078723155656732) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 130305886822541) (lf 698140415144149006) (lf 130305886822541) (lf 130305886822541)) (node (lf 16443662547) (lf 130855037943876) (lf 16443662547) (lf 16443662547))) (node (node (lf 11745239183) (lf 918844288233209928) (lf 11745239183) (lf 11745239183)) (node (lf 35737416572945) (lf 6420241649148895789096) (lf 35737416572945) (lf 35737416572945)) (node (lf 794709) (lf 101165472088112) (lf 794709) (lf 794709)) (node (lf 3162383) (lf 1071984262045827120) (lf 3162383) (lf 3162383))) (node (node (lf 118208171548823) (lf 7084333429808762830864) (lf 118208171548823) (lf 118208171548823)) (node (lf 1564861) (lf 8855401020266358947884) (lf 1564861) (lf 1564861)) (node (lf 1876131) (lf 9002749773083725561864) (lf 1876131) (lf 1876131)) (lf 3490121))) (node (node (node (lf 11074183301) (lf 900827138058944536) (lf 11074183301) (lf 11074183301)) (node (lf 8412526037914533249156) (lf 105563317338136) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 13490512007) (lf 963880277192114248) (lf 13490512007) (lf 13490512007)) (node (lf 16175177963) (lf 107762206408726) (lf 16175177963) (lf 16175177963))) (node (node (lf 7453250302387237781643) (lf 94563637493795) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 59926403915789) (lf 1008892084881096732) (lf 59926403915789) (lf 59926403915789)) (node (lf 1843405) (lf 747682760227078164) (lf 1843405) (lf 1843405)) (node (lf 16577872086) (lf 17181818990) (lf 16577872086) (lf 16577872086))) (node (node (lf 1225005488064806920) (lf 1080987066810892384) (lf 1225005488064806920) (lf 1225005488064806920)) (node (lf 64325255864341) (lf 8855247895680004816936) (lf 64325255864341) (lf 64325255864341)) (node (lf 1810635) (lf 1107993270875504708) (lf 1810635) (lf 1810635)) (node (lf 3408159) (lf 1153055660595642472) (lf 3408159) (lf 3408159))) (node (node (lf 1677893641) (lf 9664364560) (lf 1677893641) (lf 1677893641)) (node (lf 4094009373) (lf 7896071250339426730030) (lf 4094009373) (lf 4094009373)) (node (lf 7315693637) (lf 140746615554056) (lf 7315693637) (lf 7315693637)) (lf 3539297))) (node (node (node (lf 10134560903) (lf 864780749122306076) (lf 10134560903) (lf 10134560903)) (node (lf 31338833174565) (lf 7896125281440327368728) (lf 31338833174565) (lf 31338833174565)) (node (lf 7047028745) (lf 698139315229851656) (lf 7047028745) (lf 7047028745)) (node (lf 7584210991) (lf 127554355527716) (lf 7584210991) (lf 7584210991))) (node (node (lf 112711552835723) (lf 1080959579020197934) (lf 112711552835723) (lf 112711552835723)) (node (lf 1062952877763625100) (lf 774706002963824670) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 16309215443) (lf 1098963531296833558) (lf 16309215443) (lf 16309215443)) (node (lf 140753864851644) (lf 1153022670682914852) (lf 140753864851644) (lf 140753864851644))) (node (node (lf 15944596496403) (lf 6641530507245635469328) (lf 15944596496403) (lf 15944596496403)) (node (lf 134702322458773) (lf 7084333445201925619756) (lf 134702322458773) (lf 134702322458773)) (node (lf 15101305037) (lf 1108016360619688046) (lf 15101305037) (lf 15101305037)) (lf 3440941)) (node (node (lf 1302683) (lf 1008885487811330064) (lf 1302683) (lf 1302683)) (node (lf 516143) (lf 8855446057362144362542) (lf 516143) (lf 516143)) (node (lf 7449944167) (lf 107761535320076) (lf 7449944167) (lf 7449944167)) (lf 3342703)))) (node (node (node (node (lf 1138823) (lf 711647910458277904) (lf 1138823) (lf 1138823)) (node (lf 999903581552459926) (lf 8855148807692109463576) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 565315) (lf 123158187999296) (lf 565315) (lf 565315)) (node (lf 1908841) (lf 91268994875406) (lf 1908841) (lf 1908841))) (node (node (lf 84122371432583) (lf 1080953531370700830) (lf 84122371432583) (lf 84122371432583)) (node (lf 92919941079177) (lf 7895981168451274506268) (lf 92919941079177) (lf 92919941079177)) (node (lf 59928551661581) (lf 747682759690207244) (lf 59928551661581) (lf 59928551661581)) (node (lf 141303419363565) (lf 16509747248) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 25840603750407) (lf 15033172035) (lf 25840603750407) (lf 25840603750407)) (node (lf 35737416622121) (lf 8265006123018195828766) (lf 35737416622121) (lf 35737416622121)) (node (lf 1108003719927611542) (lf 1098968479434702884) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3514795) (lf 1098979471933243440) (lf 3514795) (lf 3514795))) (node (node (lf 810731505810817156) (lf 8855193839290336739344) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 106115288604825) (lf 7896071249239915102252) (lf 106115288604825) (lf 106115288604825)) (node (lf 193520556818524) (lf 108860778528776) (lf 193520556818524) (lf 193520556818524)) (lf 3547567))) (node (node (node (lf 2483134469) (lf 79170474893328) (lf 2483134469) (lf 2483134469)) (node (lf 88255274414891845003001860) (lf 95667712540696) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 918844288368394372) (lf 131956428636256) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1080992018976014504) (lf 90169885884436) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 6198790635083801870468) (lf 1080971124227833896) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 3154485291) (lf 117658213859356) (lf 3154485291) (lf 3154485291)) (node (lf 1663119) (lf 85221681004558) (lf 1663119) (lf 1663119)) (node (lf 16309182643) (lf 127556637229126) (lf 16309182643) (lf 16309182643))) (node (node (lf 96217938911367) (lf 1080973869248479299) (lf 96217938911367) (lf 96217938911367)) (node (lf 91880723694654925561987088) (lf 7527046293573482151976) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 696345) (lf 129752774836272) (lf 696345) (lf 696345)) (node (lf 3408145) (lf 1108019656671526960) (lf 3408145) (lf 3408145))) (node (node (lf 711652314142883974) (lf 7895990169053459496976) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 1564851) (lf 7379508373079091216430) (lf 1564851) (lf 1564851)) (node (lf 1892515) (lf 7305658325498614562824) (lf 1892515) (lf 1892515)) (lf 3490125))) (node (node (node (lf 1105927) (lf 1008895936929988632) (lf 1105927) (lf 1105927)) (node (lf 88859811084653856798556166) (lf 123155503644696) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14430036103) (lf 963882476215369804) (lf 14430036103) (lf 14430036103)) (node (lf 132507057823917) (lf 135249997512726) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 24740957921293) (lf 1080958479508570156) (lf 24740957921293) (lf 24740957921293)) (node (lf 90673421238057828838834188) (lf 8855446047466539712540) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1974473) (lf 891797948303196180) (lf 1974473) (lf 1974473)) (node (lf 7986913337) (lf 747687701318516772) (lf 7986913337) (lf 7986913337))) (node (node (lf 9731956873) (lf 6198790635077291409424) (lf 9731956873) (lf 9731956873)) (node (lf 93091568025198314593337364) (lf 8265006128515753967656) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1826971) (lf 1071965573368102982) (lf 1826971) (lf 1826971)) (lf 3178789)) (node (node (lf 101715094462613) (lf 7379562399781945344016) (lf 101715094462613) (lf 101715094462613)) (node (lf 1581245) (lf 900815588623450158) (lf 1581245) (lf 1581245)) (node (lf 6778560549) (lf 8707754990291166740488) (lf 6778560549) (lf 6778560549)) (lf 3178857))) (node (node (node (lf 11208351879) (lf 918823944650850332) (lf 11208351879) (lf 11208351879)) (node (lf 26940786663433) (lf 1008889885857841176) (lf 26940786663433) (lf 26940786663433)) (node (lf 110514274869385) (lf 747682759421771784) (lf 110514274869385) (lf 110514274869385)) (node (lf 132507192090799) (lf 17181212708) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 112710479126669) (lf 900827139937992756) (lf 112710479126669) (lf 112710479126669)) (node (lf 61026184060943) (lf 783713202218582046) (lf 61026184060943) (lf 61026184060943)) (node (lf 5704818709) (lf 12349300792) (lf 5704818709) (lf 5704818709)) (node (lf 210014640652350) (lf 882796790993518630) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 46731190542357) (lf 702640712344371216) (lf 46731190542357) (lf 46731190542357)) (node (lf 9002839869819446395028) (lf 8264925065921484406828) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14832738461) (lf 630578717843881992) (lf 14832738461) (lf 14832738461)) (lf 3457327)) (node (node (lf 10478020865789331144716) (lf 6641530511643681980440) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 12819226783) (lf 117659824472116) (lf 12819226783) (lf 12819226783)) (node (lf 7449927751) (lf 134149814779916) (lf 7449927751) (lf 7449927751)) (lf 3482023))))) (node (node (node (node (node (lf 90117) (lf 3187075) (lf 90117) (lf 90117)) (node (lf 846763051944411276) (lf 702645110390882328) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1441187619047702584) (lf 8265006135112823734324) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16040927463) (lf 747674507178983436) (lf 16040927463) (lf 16040927463))) (node (node (lf 7305658333200028598407) (lf 1008895937198424092) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 31339370061861) (lf 7379409283991684235292) (lf 31339370061861) (lf 31339370061861)) (node (lf 13490495625) (lf 1044920334828765192) (lf 13490495625) (lf 13490495625)) (node (lf 1080995317913796782) (lf 130853024677926) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 112711552966797) (lf 12886237248) (lf 112711552966797) (lf 112711552966797)) (node (lf 131403384938639) (lf 810734799982854174) (lf 131403384938639) (lf 131403384938639)) (node (lf 5839052823) (lf 15973179502) (lf 5839052823) (lf 5839052823)) (node (lf 17248821441) (lf 140748628820006) (lf 17248821441) (lf 17248821441))) (node (node (lf 83418980840614172431630340) (lf 7084261372214724771856) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 35737953542169) (lf 810742496564248620) (lf 35737953542169) (lf 35737953542169)) (node (lf 6510338079) (lf 81372987424776) (lf 6510338079) (lf 6510338079)) (lf 3391797))) (node (node (node (lf 1335435) (lf 783715955024183312) (lf 1335435) (lf 1335435)) (node (lf 352291) (lf 8855193843688383250456) (lf 352291) (lf 352291)) (node (lf 1630403) (lf 123158724870216) (lf 1630403) (lf 1630403)) (node (lf 132506789404873) (lf 130851414065166) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 110512261111943) (lf 11275624488) (lf 110512261111943) (lf 110512261111943)) (node (lf 101716168319113) (lf 8264925057125391384604) (lf 101716168319113) (lf 101716168319113)) (node (lf 12249124504285601103884) (lf 1044920335097200652) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 141303419347177) (lf 130854232637496) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 96216999387275) (lf 900827140743299136) (lf 96216999387275) (lf 96216999387275)) (node (lf 62125695688721) (lf 7896125284738862252062) (lf 62125695688721) (lf 62125695688721)) (node (lf 712789) (lf 882796796832153638) (lf 712789) (lf 712789)) (node (lf 3260681) (lf 1098986069003108400) (lf 3260681) (lf 3260681))) (node (node (lf 47830836387863) (lf 7379472327789397770256) (lf 47830836387863) (lf 47830836387863)) (node (lf 864792845361676440) (lf 918828887621337132) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 876645) (lf 135249057988616) (lf 876645) (lf 876645)) (lf 3342661))) (node (node (node (lf 9463472261) (lf 774708756306296856) (lf 9463472261) (lf 9463472261)) (node (lf 99517145063557) (lf 7895990173451506008088) (lf 99517145063557) (lf 99517145063557)) (node (lf 12027736550504451858498) (lf 8265060184905422045248) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1071986469458493610) (lf 134150351650836) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 7379454317793767399556) (lf 810742495423397932) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 15772016811) (lf 7527172387765978988572) (lf 15772016811) (lf 15772016811)) (node (lf 1958031) (lf 1062934733740933134) (lf 1958031) (lf 1958031)) (node (lf 16443662517) (lf 130857453863016) (lf 16443662517) (lf 16443662517))) (node (node (lf 1187857) (lf 1008918479804039244) (lf 1187857) (lf 1187857)) (node (lf 16308936883) (lf 95668786282536) (lf 16308936883) (lf 16308936883)) (node (lf 12691792315561036808216) (lf 1044936279022436408) (lf 12691792315561036808216) (lf 12691792315561036808216)) (node (lf 3424537) (lf 1153030368606601272) (lf 3424537) (lf 3424537))) (node (node (lf 1253401) (lf 7527082309176361648144) (lf 1253401) (lf 1253401)) (node (lf 1400987) (lf 112161863598126) (lf 1400987) (lf 1400987)) (node (lf 1990819) (lf 882780298319101960) (lf 1990819) (lf 1990819)) (lf 3539291))) (node (node (node (lf 1543626759) (lf 774708756574732316) (lf 1543626759) (lf 1543626759)) (node (lf 783718705347707014) (lf 8265006119719660945432) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 40136939708425) (lf 8855446073854818779212) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906676909) (lf 140747555078166) (lf 15906676909) (lf 15906676909))) (node (node (lf 42334217805837) (lf 900815587818102830) (lf 42334217805837) (lf 42334217805837)) (node (lf 130303739076749) (lf 756691604454309918) (lf 130303739076749) (lf 130303739076749)) (node (lf 16174915785) (lf 738675561106538518) (lf 16174915785) (lf 16174915785)) (node (lf 958521) (lf 828752495148138532) (lf 958521) (lf 958521))) (node (node (lf 12013707411) (lf 7084234350616960499728) (lf 12013707411) (lf 12013707411)) (node (lf 134702322573477) (lf 918826688598081576) (lf 134702322573477) (lf 134702322573477)) (node (lf 1810525) (lf 1071984265065775208) (lf 1810525) (lf 1810525)) (lf 3162407)) (node (node (lf 101165338640532) (lf 900799095949033488) (lf 101165338640532) (lf 101165338640532)) (node (lf 1548461) (lf 8265060175009817395246) (lf 1548461) (lf 1548461)) (node (lf 16443613413) (lf 78074720927756) (lf 16443613413) (lf 16443613413)) (lf 3195245)))) (node (node (node (node (lf 548875) (lf 3383707) (lf 548875) (lf 548875)) (node (lf 8117414155484147122316) (lf 6346391613663047041048) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 141300197744825) (lf 8265060178308352278580) (lf 141300197744825) (lf 141300197744825)) (node (lf 16577847527) (lf 1098955282677366796) (lf 16577847527) (lf 16577847527))) (node (node (lf 40134926016521) (lf 10940039198) (lf 40134926016521) (lf 40134926016521)) (node (lf 57728185999397) (lf 92369446043676) (lf 57728185999397) (lf 57728185999397)) (node (lf 1663051) (lf 1107970729612066824) (lf 1663051) (lf 1663051)) (node (lf 62129722695729) (lf 12348489776) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 7527046286980976582794) (lf 13691543628) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1071961176664260750) (lf 112160789856286) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 118211661586583) (lf 90170355744804) (lf 118211661586583) (lf 118211661586583)) (node (lf 3195139) (lf 8781713119864653971494) (lf 3195139) (lf 3195139))) (node (node (lf 86321931657349) (lf 6420223621556246741008) (lf 86321931657349) (lf 86321931657349)) (node (lf 35737953443865) (lf 109962706092076) (lf 35737953443865) (lf 35737953443865)) (node (lf 15101321431) (lf 7305586267904576503816) (lf 15101321431) (lf 15101321431)) (lf 3522875))) (node (node (node (lf 7158066364012550996100) (lf 9664225296) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1400995) (lf 7084324427007554584600) (lf 1400995) (lf 1400995)) (node (lf 46734412161093) (lf 123158993305676) (lf 46734412161093) (lf 46734412161093)) (node (lf 128108474212521) (lf 828740400520232974) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 92919001325701) (lf 918826693899681832) (lf 92919001325701) (lf 92919001325701)) (node (lf 828755251310133384) (lf 7527082315773431414812) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 13758931085) (lf 1107970729880502284) (lf 13758931085) (lf 13758931085)) (node (lf 1153054011731837160) (lf 108864805060676) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 9731956871) (lf 1008911880586788928) (lf 9731956871) (lf 9731956871)) (node (lf 35737416605713) (lf 1080950779504394270) (lf 35737416605713) (lf 35737416605713)) (node (lf 5839069209) (lf 1071947981182058534) (lf 5839069209) (lf 5839069209)) (node (lf 3195149) (lf 1098987168514752560) (lf 3195149) (lf 3195149))) (node (node (lf 87421443301523) (lf 8264916043329066860560) (lf 87421443301523) (lf 87421443301523)) (node (lf 516139) (lf 963864884029325356) (lf 516139) (lf 516139)) (node (lf 1925349) (lf 6789140484234552836104) (lf 1925349) (lf 1925349)) (lf 3260743))) (node (node (node (lf 10000375941) (lf 10939990040) (lf 10000375941) (lf 10000375941)) (node (lf 6641602578041397330052) (lf 7084360455804573614104) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12027736550504384708614) (lf 8855401031261475225664) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 13429734148749317144652) (lf 140747420860436) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 11476770955) (lf 918828887084204067) (lf 11476770955) (lf 11476770955)) (node (lf 26941055082509) (lf 7896125283639350624284) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040648847) (lf 698140415546802196) (lf 16040648847) (lf 16040648847)) (node (lf 974963) (lf 135255768875116) (lf 974963) (lf 974963))) (node (node (lf 26939175837705) (lf 123151745450051) (lf 26939175837705) (lf 26939175837705)) (node (lf 29140480991253) (lf 8264925063722461151272) (lf 29140480991253) (lf 29140480991253)) (node (lf 12765570287955020955674) (lf 1062957274601717828) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3473693) (lf 1153049061109858372) (lf 3473693) (lf 3473693))) (node (node (lf 31337759301641) (lf 105562780467216) (lf 31337759301641) (lf 31337759301641)) (node (lf 4362575901) (lf 7379562416274619760686) (lf 4362575901) (lf 4362575901)) (node (lf 7852597349) (lf 1071931485487235080) (lf 7852597349) (lf 7852597349)) (lf 3473761))) (node (node (node (lf 4764917767) (lf 810737553593761820) (lf 4764917767) (lf 4764917767)) (node (lf 1035923583015338118) (lf 8265042148516679974936) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7047028805) (lf 8855446079352376918102) (lf 7047028805) (lf 7047028805)) (node (lf 1957999) (lf 101166076067876) (lf 1957999) (lf 1957999))) (node (node (lf 95117487743115) (lf 1008901980485435427) (lf 95117487743115) (lf 95117487743115)) (node (lf 1062944631225090188) (lf 7084324430306089467934) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16174882961) (lf 891797948437413910) (lf 16174882961) (lf 16174882961)) (node (lf 17248919773) (lf 140748494602276) (lf 17248919773) (lf 17248919773))) (node (node (lf 14161436819) (lf 8855121781696298680336) (lf 14161436819) (lf 14161436819)) (node (lf 134702591025317) (lf 8855446054063609479208) (lf 134702591025317) (lf 134702591025317)) (node (lf 6241820749) (lf 1071986464089030764) (lf 6241820749) (lf 6241820749)) (lf 3326247)) (node (node (lf 237595) (lf 918813494458548240) (lf 237595) (lf 237595)) (node (lf 4362592287) (lf 1080959575597416494) (lf 4362592287) (lf 4362592287)) (node (lf 16443547813) (lf 91268860657676) (lf 16443547813) (lf 16443547813)) (lf 3244399)))) (node (node (node (node (lf 1204357) (lf 3539327) (lf 1204357) (lf 1204357)) (node (lf 105014031999119) (lf 7526983234382605828120) (lf 105014031999119) (lf 105014031999119)) (node (lf 140750441922748) (lf 112163071557696) (lf 140750441922748) (lf 140750441922748)) (node (lf 16577781927) (lf 9002893890470824935436) (lf 16577781927) (lf 16577781927))) (node (node (lf 79791760605869319544422404) (lf 86867056287774) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 57727649128457) (lf 7379472334386467536924) (lf 57727649128457) (lf 57727649128457)) (node (lf 1925323) (lf 698140415009931276) (lf 1925323) (lf 1925323)) (node (lf 1657386792662138928) (lf 15838576688) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 17043571204107) (lf 14362632278) (lf 17043571204107) (lf 17043571204107)) (node (lf 35737416622125) (lf 131951999451166) (lf 35737416622125) (lf 35737416622125)) (node (lf 1108007568553951430) (lf 1044925283906158628) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3293443) (lf 1044936275599491120) (lf 3293443) (lf 3293443))) (node (node (lf 6641530511650192507012) (lf 756683907872915472) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 106115288703145) (lf 123156845821996) (lf 106115288703145) (lf 106115288703145)) (node (lf 14967038111) (lf 9127198728) (lf 14967038111) (lf 14967038111)) (lf 3473729))) (node (node (node (lf 2483101701) (lf 900827137522073616) (lf 2483101701) (lf 2483101701)) (node (lf 55528894341157) (lf 8264916047727113371672) (lf 55528894341157) (lf 55528894341157)) (node (lf 97926681115943859833552900) (lf 16107044948) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 8855486620552901755048) (lf 1153022669206519822) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 110511187435657) (lf 1008898686447255592) (lf 110511187435657) (lf 110511187435657)) (node (lf 1044936279962468488) (lf 105563585773596) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 8707854107422429315212) (lf 10403037198) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16443662515) (lf 134153572876356) (lf 16443662515) (lf 16443662515))) (node (node (lf 96217938911371) (lf 109962102210632) (lf 96217938911371) (lf 96217938911371)) (node (lf 62126769446953) (lf 6641602578033813061672) (lf 62126769446953) (lf 62126769446953)) (node (lf 6510256153) (lf 107762541953072) (lf 6510256153) (lf 6510256153)) (node (lf 3211535) (lf 140753058463792) (lf 3211535) (lf 3211535))) (node (node (lf 118207768879239) (lf 7379481334988652527632) (lf 118207768879239) (lf 118207768879239)) (node (lf 1548467) (lf 8855446056262632734764) (lf 1548467) (lf 1548467)) (node (lf 1925351) (lf 1153011673687425032) (lf 1925351) (lf 1925351)) (lf 3375437))) (node (node (node (lf 13221666949) (lf 918823944382414872) (lf 13221666949) (lf 13221666949)) (node (lf 8412526040113556504708) (lf 109961363914776) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 127008023060679) (lf 1008916274136907848) (lf 127008023060679) (lf 127008023060679)) (node (lf 132507057873069) (lf 108861718052886) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1155085) (lf 94568939421740) (lf 1155085) (lf 1155085)) (node (lf 90671650296583557193433100) (lf 1080949679992766492) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1974477) (lf 85222083657748) (lf 1974477) (lf 1974477)) (node (lf 16577773782) (lf 135256305746036) (lf 16577773782) (lf 16577773782))) (node (node (lf 1225005488064790536) (lf 1080987068958376032) (lf 1225005488064790536) (lf 1225005488064790536)) (node (lf 64324987297813) (lf 117659019165736) (lf 64324987297813) (lf 64324987297813)) (node (lf 1810587) (lf 140750642962500) (lf 1810587) (lf 1810587)) (node (lf 3473695) (lf 1153056760107286632) (lf 3473695) (lf 3473695))) (node (node (lf 3825410057) (lf 117657408552976) (lf 3825410057) (lf 3825410057)) (node (lf 12953559221) (lf 8265006131814288850990) (lf 12953559221) (lf 12953559221)) (node (lf 7315693605) (lf 8560117987306438590472) (lf 7315693605) (lf 7315693605)) (lf 3162467))) (node (node (node (lf 11208302727) (lf 900809546141335580) (lf 11208302727) (lf 11208302727)) (node (lf 22542605918217) (lf 8265060162915189489688) (lf 22542605918217) (lf 22542605918217)) (node (lf 12101532526851584983048) (lf 698140414741495816) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 7449927727) (lf 129753378816036) (lf 7449927727) (lf 7449927727))) (node (node (lf 86321394720901) (lf 1080971124630487086) (lf 86321394720901) (lf 86321394720901)) (node (lf 1433647) (lf 8264916051025648255006) (lf 1433647) (lf 1433647)) (node (lf 14430134419) (lf 11007123492) (lf 14430134419) (lf 14430134419)) (node (lf 140753864720572) (lf 1153030367264423972) (lf 140753864720572) (lf 140753864720572))) (node (node (lf 29139004465171) (lf 85771570872336) (lf 29139004465171) (lf 29139004465171)) (node (lf 6936804533563976614036) (lf 7379481350381815316524) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1843421) (lf 140753461534830) (lf 1843421) (lf 1843421)) (lf 3457325)) (node (node (lf 1269907) (lf 1080943082922999824) (lf 1269907) (lf 1269907)) (node (lf 516127) (lf 105565196386356) (lf 516127) (lf 516127)) (node (lf 7986815079) (lf 108861046964236) (lf 7986815079) (lf 7986815079)) (lf 3375473)))) (node (node (node (node (lf 1204359) (lf 756694357259911184) (lf 1204359) (lf 1204359)) (node (lf 999903581552459918) (lf 92369177608216) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 581699) (lf 131954281152576) (lf 581699) (lf 581699)) (node (lf 7584161865) (lf 9529851918) (lf 7584161865) (lf 7584161865))) (node (node (lf 92918464454791) (lf 774711505823563816) (lf 92918464454791) (lf 92918464454791)) (node (lf 128104447402149) (lf 8264916049926136627228) (lf 128104447402149) (lf 128104447402149)) (node (lf 12249124504285601153092) (lf 85221546786828) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 16175194349) (lf 2097200) (lf 16175194349) (lf 16175194349))) (node (node (lf 81604190059559036492267526) (lf 15033983072) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 26941189333009) (lf 7527172388865490616350) (lf 26941189333009) (lf 26941189333009)) (node (lf 1108007568553853078) (lf 1107975678689460260) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3547567) (lf 140749836845104) (lf 3547567) (lf 3547567))) (node (node (lf 810733704834072708) (lf 6420241635954756255760) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 105565532881064) (lf 8265006130714777223212) (lf 105565532881064) (lf 105565532881064)) (node (lf 17248821471) (lf 127552476479496) (lf 17248821471) (lf 17248821471)) (lf 3178821))) (node (node (node (lf 4630618117) (lf 1080953530431176720) (lf 4630618117) (lf 4630618117)) (node (lf 88255274414894044026257412) (lf 7084333434206809341976) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8412634141899923931268) (lf 900825484228100160) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1925227) (lf 9932505108) (lf 1925227) (lf 1925227))) (node (node (lf 7379382255801213173892) (lf 783720904101576748) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11745468587) (lf 123155772080156) (lf 11745468587) (lf 11745468587)) (node (lf 1827015) (lf 828747553117241358) (lf 1827015) (lf 1827015)) (node (lf 1108019665060905138) (lf 129755660517446) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 10671480967) (lf 1080973874818842696) (lf 10671480967) (lf 10671480967)) (node (lf 91882494649641645491191848) (lf 774711500521963560) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 794697) (lf 130852286480432) (lf 794697) (lf 794697)) (node (lf 3457297) (lf 140753998102576) (lf 3457297) (lf 3457297))) (node (node (lf 963857191877664914) (lf 8264925050528321617936) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 1564843) (lf 810743596075876398) (lf 1564843) (lf 1564843)) (node (lf 1990891) (lf 8560036922513145774088) (lf 1990891) (lf 1990891)) (lf 3211609))) (node (node (node (lf 1006706695) (lf 1080953530968047640) (lf 1006706695) (lf 1006706695)) (node (lf 10847144904496058220550) (lf 131951596797976) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 8486466154191170060422) (lf 1008918473160163404) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16175177933) (lf 17181098006) (lf 16175177933) (lf 16175177933))) (node (node (lf 42333143965709) (lf 1080971124496269356) (lf 42333143965709) (lf 42333143965709)) (node (lf 90673421238059478307602444) (lf 6346436652957855711262) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1646737) (lf 1044920335634071572) (lf 1646737) (lf 1646737)) (node (lf 974953) (lf 6789149506826970382372) (lf 974953) (lf 974953))) (node (node (lf 9731940489) (lf 6346364587667236257808) (lf 9731940489) (lf 9731940489)) (node (lf 101716973740197) (lf 900812290088566824) (lf 101716973740197) (lf 101716973740197)) (node (lf 1728715) (lf 1098987171132375110) (lf 1728715) (lf 1728715)) (lf 3195173)) (node (node (lf 101715094462601) (lf 864770298930003984) (lf 101715094462601) (lf 101715094462601)) (node (lf 12685058221) (lf 8265042160611307880494) (lf 12685058221) (lf 12685058221)) (node (lf 15906709733) (lf 8781541966586139164680) (lf 15906709733) (lf 15906709733)) (lf 3211625))) (node (node (node (lf 13355835527) (lf 918820090991370268) (lf 13355835527) (lf 13355835527)) (node (lf 57727649128487) (lf 1080947480969510936) (lf 57727649128487) (lf 57727649128487)) (node (lf 15638012103) (lf 85221278351368) (lf 15638012103) (lf 15638012103)) (node (lf 16175194343) (lf 11140464678) (lf 16175194343) (lf 16175194343))) (node (node (lf 112711552868493) (lf 918833290969448500) (lf 112711552868493) (lf 112711552868493)) (node (lf 61026049777679) (lf 7895990176750040891422) (lf 61026049777679) (lf 61026049777679)) (node (lf 7852433429) (lf 13154607172) (lf 7852433429) (lf 7852433429)) (node (lf 210014640521278) (lf 891803990382477350) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 46732801155093) (lf 8264843985735028801552) (lf 46732801155093) (lf 46732801155093)) (node (lf 9002857884217955877012) (lf 8855220876281263800364) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1810589) (lf 9002641686692668473352) (lf 1810589) (lf 1810589)) (lf 3178801)) (node (node (lf 10478164980977407000588) (lf 85772107743256) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 105565935485086) (lf 123157382692916) (lf 105565935485086) (lf 105565935485086)) (node (lf 7449927719) (lf 135249326424076) (lf 7449927719) (lf 7449927719)) (lf 3506545))))) (node (node (node (node (node (lf 548869) (lf 3219847) (lf 548869) (lf 548869)) (node (lf 990878240020267148) (lf 8264843990133075312664) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1441187619047702576) (lf 900818887158333492) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 16577798375) (lf 828739301008605196) (lf 16577798375) (lf 16577798375))) (node (node (lf 1122313) (lf 1080953531236483100) (lf 1122313) (lf 1122313)) (node (lf 26940786647049) (lf 7526983236581629083676) (lf 26940786647049) (lf 26940786647049)) (node (lf 128106595131529) (lf 1062934733338279944) (lf 128106595131529) (lf 128106595131529)) (node (lf 1974385) (lf 134151559610406) (lf 1974385) (lf 1974385))) (node (node (lf 6346382602072256233604) (lf 13422362659) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 855780147877691534) (lf 8264952079822667284510) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 7986667543) (lf 16510050422) (lf 7986667543) (lf 7986667543)) (node (lf 141303352131776) (lf 8560118003799113007142) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 86321931657363) (lf 7379409277394614468624) (lf 86321931657363) (lf 86321931657363)) (node (lf 4362543157) (lf 8264952087519248678956) (lf 4362543157) (lf 4362543157)) (node (lf 778327) (lf 1153002877594271752) (lf 778327) (lf 778327)) (lf 3424565))) (node (node (node (lf 1597579) (lf 783705504496336912) (lf 1597579) (lf 1597579)) (node (lf 417827) (lf 6420241640352802766872) (lf 417827) (lf 417827)) (node (lf 1663171) (lf 131954818023496) (lf 1663171) (lf 1663171)) (node (lf 132506789404841) (lf 135249460641806) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 84122371432581) (lf 878307491728326696) (lf 84122371432581) (lf 84122371432581)) (node (lf 128105521160357) (lf 8855220867485170778140) (lf 128105521160357) (lf 128105521160357)) (node (lf 13758980237) (lf 1062934733606715404) (lf 13758980237) (lf 13758980237)) (node (lf 16175177961) (lf 134152767569976) (lf 16175177961) (lf 16175177961))) (node (node (lf 9731956875) (lf 918839888039215168) (lf 9731956875) (lf 9731956875)) (node (lf 35737416605737) (lf 8855355976573503766558) (lf 35737416605737) (lf 35737416605737)) (node (lf 794711) (lf 891803996086911014) (lf 794711) (lf 794711)) (node (lf 3293449) (lf 1107993268392067120) (lf 3293449) (lf 3293449))) (node (node (lf 47830836371475) (lf 7527046280379342618640) (lf 47830836371475) (lf 47830836371475)) (node (lf 516157) (lf 7896125292435443646508) (lf 516157) (lf 516157)) (node (lf 843811) (lf 17180983304) (lf 843811) (lf 843811)) (lf 3162439))) (node (node (node (lf 10000343173) (lf 783709901133471768) (lf 10000343173) (lf 10000343173)) (node (lf 125906229469349) (lf 8264925054926368129048) (lf 125906229469349) (lf 125906229469349)) (node (lf 12027664485213765386246) (lf 963875879145603136) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1941613) (lf 135249863294996) (lf 1941613) (lf 1941613))) (node (node (lf 1138699) (lf 11544059948) (lf 1138699) (lf 1138699)) (node (lf 15771984011) (lf 900805693018800156) (lf 15771984011) (lf 15771984011)) (node (lf 13624729743) (lf 1071941932995690510) (lf 13624729743) (lf 13624729743)) (node (lf 16443547829) (lf 134155988795496) (lf 16443547829) (lf 16443547829))) (node (node (lf 9346855575561) (lf 1080976071694614604) (lf 9346855575561) (lf 9346855575561)) (node (lf 16308920467) (lf 7084333443002902364200) (lf 16308920467) (lf 16308920467)) (node (lf 778333) (lf 1071957876786708536) (lf 778333) (lf 778333)) (node (lf 3375389) (lf 9003074058645175894072) (lf 3375389) (lf 3375389))) (node (node (lf 13745439023113) (lf 810727103401459728) (lf 13745439023113) (lf 13745439023113)) (node (lf 855787295240175770) (lf 11677630510) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 8929278100447367282850) (lf 891787497708060680) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3318163))) (node (node (node (lf 2617368583) (lf 878296495806578716) (lf 2617368583) (lf 2617368583)) (node (lf 1035923583082487970) (lf 8855301930079440338968) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 7047028807) (lf 1008923970718318676) (lf 7047028807) (lf 7047028807)) (node (lf 130307497500845) (lf 1153030366324899862) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 80999653353768227677749252) (lf 900827139535339566) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 130304812884109) (lf 8264898036627138740254) (lf 130304812884109) (lf 130304812884109)) (node (lf 13758963857) (lf 747682760361295894) (lf 13758963857) (lf 13758963857)) (node (lf 860217) (lf 1044925280483147812) (lf 860217) (lf 860217))) (node (node (lf 14161191059) (lf 7379382255796850196496) (lf 14161191059) (lf 14161191059)) (node (lf 134702322573461) (lf 8265060171711282511912) (lf 134702322573461) (lf 134702322573461)) (node (lf 6510321749) (lf 1099005862830047336) (lf 6510321749) (lf 6510321749)) (lf 3211559)) (node (node (lf 828746454143238280) (lf 7896107262643771342864) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1548445) (lf 8855355985369596788782) (lf 1548445) (lf 1548445)) (node (lf 15906676933) (lf 81373255860236) (lf 15906676933) (lf 15906676933)) (lf 3244397)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408255) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1302559) (lf 86871619387416) (lf 1302559) (lf 1302559)) (node (lf 106115624304824) (lf 1008905279020630068) (lf 106115624304824) (lf 106115624304824)) (node (lf 16040911047) (lf 140746883989516) (lf 16040911047) (lf 16040911047))) (node (node (lf 79790579942186610048679940) (lf 10603749406) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 57727112224777) (lf 7379454319987958022172) (lf 57727112224777) (lf 57727112224777)) (node (lf 1679563) (lf 140747891343368) (lf 1679563) (lf 1679563)) (node (lf 1657386792662171752) (lf 13153894448) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 7527046286980775231620) (lf 13690830915) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1071961176664227982) (lf 10603888670) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 135804116164759) (lf 828752501791981604) (lf 135804116164759) (lf 135804116164759)) (node (lf 3219847) (lf 1153052357631524902) (lf 3219847) (lf 3219847))) (node (node (lf 99516339658901) (lf 92368640737296) (lf 99516339658901) (lf 99516339658901)) (node (lf 4362543145) (lf 112161729380396) (lf 4362543145) (lf 4362543145)) (node (lf 1843423) (lf 1153003977105915912) (lf 1843423) (lf 1843423)) (lf 3350935))) (node (node (node (lf 1089541) (lf 864780748316999696) (lf 1089541) (lf 1089541)) (node (lf 1466531) (lf 7527046284777389129752) (lf 1466531) (lf 1466531)) (node (lf 42336097181701) (lf 131955086458956) (lf 42336097181701) (lf 42336097181701)) (node (lf 132506789159081) (lf 882783596853985294) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 110511187370117) (lf 918841537642201128) (lf 110511187370117) (lf 110511187370117)) (node (lf 1044936279962468516) (lf 810733700471226396) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 14832738445) (lf 140747891376140) (lf 14832738445) (lf 14832738445)) (node (lf 1990771) (lf 127556503011396) (lf 1990771) (lf 1990771))) (node (node (lf 96217938927759) (lf 1008913531800387648) (lf 96217938927759) (lf 96217938927759)) (node (lf 62126769446957) (lf 8265105202209998159902) (lf 62126769446957) (lf 62126769446957)) (node (lf 712729) (lf 1098969578946330662) (lf 712729) (lf 712729)) (node (lf 3244301) (lf 1107994367903711280) (lf 3244301) (lf 3244301))) (node (node (lf 118207768879251) (lf 8855211853688846254096) (lf 118207768879251) (lf 118207768879251)) (node (lf 417835) (lf 1008900880974118956) (lf 417835) (lf 417835)) (node (lf 1990885) (lf 7305649318299359805448) (lf 1990885) (lf 1990885)) (lf 3293511))) (node (node (node (lf 11074117765) (lf 10201096216) (lf 11074117765) (lf 11074117765)) (node (lf 8412526040113757855906) (lf 7379508360984463310872) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 14430052551) (lf 8855446067257749012544) (lf 14430052551) (lf 14430052551)) (node (lf 13429734148749317144620) (lf 1153030366190682132) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 13624254603) (lf 918828892922937388) (lf 13624254603) (lf 13624254603)) (node (lf 59926672416805) (lf 8265060165114212745244) (lf 59926672416805) (lf 59926672416805)) (node (lf 1071978770662473870) (lf 10403086356) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 974935) (lf 17181802604) (lf 974935) (lf 974935))) (node (node (lf 1224988445433233416) (lf 123158389325908) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 31339638464533) (lf 8855220874082240544808) (lf 31339638464533) (lf 31339638464533)) (node (lf 1827037) (lf 1071964473856475204) (lf 1827037) (lf 1827037)) (node (lf 3490077) (lf 1153049061244076102) (lf 3490077) (lf 3490077))) (node (node (lf 1677910025) (lf 109960827043856) (lf 1677910025) (lf 1677910025)) (node (lf 4094074925) (lf 7527136368864564609070) (lf 4094074925) (lf 4094074925)) (node (lf 7047258181) (lf 1098953083654111240) (lf 7047258181) (lf 7047258181)) (lf 3490145))) (node (node (node (lf 4765048839) (lf 10940022812) (lf 4765048839) (lf 4765048839)) (node (lf 1384489) (lf 8855337958876459368472) (lf 1384489) (lf 1384489)) (node (lf 4899512329) (lf 698134917183275016) (lf 4899512329) (lf 4899512329)) (node (lf 7584211051) (lf 107763145932836) (lf 7584211051) (lf 7584211051))) (node (node (lf 95118293049483) (lf 1008901984982138926) (lf 95118293049483) (lf 95118293049483)) (node (lf 1062952877763674252) (lf 7379472335485979164702) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 16175079569) (lf 1044920335768289302) (lf 16175079569) (lf 16175079569)) (node (lf 17248919741) (lf 8560118002699601379364) (lf 17248919741) (lf 17248919741))) (node (node (lf 7748434236364146507923) (lf 5829873768000938803216) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134702591025301) (lf 6641611587432091074604) (lf 134702591025301) (lf 134702591025301)) (node (lf 6241820701) (lf 1099008061853302892) (lf 6241820701) (lf 6241820701)) (lf 3375405)) (node (node (lf 253979) (lf 8265060158517142978576) (lf 253979) (lf 253979)) (node (lf 532543) (lf 8265105211006091182126) (lf 532543) (lf 532543)) (node (lf 15369543845) (lf 9395634188) (lf 15369543845) (lf 15369543845)) (lf 3285391)))) (node (node (node (node (lf 1335429) (lf 878285499884830736) (lf 1335429) (lf 1335429)) (node (lf 855771350710796430) (lf 711652309645639704) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 140750441922744) (lf 12885590080) (lf 140750441922744) (lf 140750441922744)) (node (lf 15503777959) (lf 1153052355886694412) (lf 15503777959) (lf 15503777959))) (node (node (lf 79791760605869320014209030) (lf 963859941058854942) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 57728185999369) (lf 7527046286976412385308) (lf 57728185999369) (lf 57728185999369)) (node (lf 1663115) (lf 10403020812) (lf 1663115) (lf 1663115)) (node (lf 1657386792527921200) (lf 15972810800) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 17043571204103) (lf 15033172003) (lf 17043571204103) (lf 17043571204103)) (node (lf 26941189365777) (lf 864777995511398430) (lf 26941189365777) (lf 26941189365777)) (node (lf 999917328870719638) (lf 1062939682415673380) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3350935) (lf 1062950674377408560) (lf 3350935) (lf 3350935))) (node (node (lf 702645114753925252) (lf 7895963147455695224848) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 106115288703129) (lf 131952938975276) (lf 106115288703129) (lf 106115288703129)) (node (lf 1826975) (lf 101164197019656) (lf 1826975) (lf 1826975)) (lf 3506497))) (node (node (node (lf 4630585349) (lf 918813493921341456) (lf 4630585349) (lf 4630585349)) (node (lf 88253503491431971867082756) (lf 8855211858086892765208) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 125907840311429) (lf 123159664394326) (lf 125907840311429) (lf 125907840311429)) (node (lf 1049465172316979368) (lf 1153052356020912142) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 110512261177481) (lf 1008913530189774888) (lf 110512261177481) (lf 110512261177481)) (node (lf 1044936279962452104) (lf 109961632350236) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 1663175) (lf 738675560569667598) (lf 1663175) (lf 1663175)) (node (lf 16577880275) (lf 135253084520516) (lf 16577880275) (lf 16577880275))) (node (node (lf 10671480971) (lf 109956800512067) (lf 10671480971) (lf 10671480971)) (node (lf 62125695639569) (lf 7084324435803647606824) (lf 62125695639569) (lf 62125695639569)) (node (lf 696393) (lf 108862053597232) (lf 696393) (lf 696393)) (node (lf 3244303) (lf 1071986461069115440) (lf 3244303) (lf 3244303))) (node (node (lf 118208171532435) (lf 7527055287578597376016) (lf 118208171532435) (lf 118208171532435)) (node (lf 1548459) (lf 98967723868206) (lf 1548459) (lf 1548459)) (node (lf 1990887) (lf 747672308155727880) (lf 1990887) (lf 1990887)) (lf 3391821))) (node (node (node (lf 13221798021) (lf 89620398899224) (lf 13221798021) (lf 13221798021)) (node (lf 1368103) (lf 112160387203096) (lf 1368103) (lf 1368103)) (node (lf 118210990497927) (lf 1080973869248577608) (lf 118210990497927) (lf 118210990497927)) (node (lf 15906726061) (lf 127553416003606) (lf 15906726061) (lf 15906726061))) (node (node (lf 24740957888523) (lf 1008900880973791267) (lf 24740957888523) (lf 24740957888523)) (node (lf 90673421184014633310388236) (lf 8265105201110486532124) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1679505) (lf 828747553519894548) (lf 1679505) (lf 1679505)) (node (lf 7986913385) (lf 17181868148) (lf 7986913385) (lf 7986913385))) (node (node (lf 79724190736521) (lf 5756068777307456864272) (lf 79724190736521) (lf 79724190736521)) (node (lf 93089501971846011145191444) (lf 123156577386536) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1827027) (lf 1044943975603830854) (lf 1827027) (lf 1827027)) (node (lf 3490079) (lf 1153056760912593012) (lf 3490079) (lf 3490079))) (node (node (lf 10330428896601853558792) (lf 123154966773776) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12953559213) (lf 8855301942174068244526) (lf 12953559213) (lf 12953559213)) (node (lf 7852564549) (lf 1153022668803866632) (lf 7852564549) (lf 7852564549)) (lf 3309923))) (node (node (node (lf 13355786375) (lf 900805692213452828) (lf 13355786375) (lf 13355786375)) (node (lf 57727112241189) (lf 8855355973274968883224) (lf 57727112241189) (lf 57727112241189)) (node (lf 13490512069) (lf 10402988040) (lf 13490512069) (lf 13490512069)) (node (lf 13503521126143666995246) (lf 134151425392676) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 95117487743109) (lf 12080930868) (lf 95117487743109) (lf 95117487743109)) (node (lf 26941189316623) (lf 95668115193886) (lf 26941189316623) (lf 26941189316623)) (node (lf 1089988771729391762) (lf 11141341222) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 140753327849660) (lf 1153049058962374692) (lf 140753327849660) (lf 140753327849660))) (node (node (lf 46731190509587) (lf 7379400270195359711248) (lf 46731190509587) (lf 46731190509587)) (node (lf 9002857885867424759972) (lf 7527055302971760164908) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 15101304989) (lf 140753998405750) (lf 15101304989) (lf 15101304989)) (lf 3522861)) (node (node (lf 1269899) (lf 6346382606463792283672) (lf 1269899) (lf 1269899)) (node (lf 12953575599) (lf 109963242962996) (lf 12953575599) (lf 12953575599)) (node (lf 7047274567) (lf 127552744914956) (lf 7047274567) (lf 7047274567)) (lf 3408241)))) (node (node (node (node (lf 1335431) (lf 878294295977984016) (lf 1335431) (lf 1335431)) (node (lf 8191210140077751713934) (lf 7379454317788934766616) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 614467) (lf 112163608428616) (lf 614467) (lf 614467)) (node (lf 7584161833) (lf 101164599672846) (lf 7584161833) (lf 7584161833))) (node (node (lf 110510650499207) (lf 878296496611885096) (lf 110510650499207) (lf 110510650499207)) (node (lf 101716168335497) (lf 7379481341585722294300) (lf 101716168335497) (lf 101716168335497)) (node (lf 12249052438445024641036) (lf 828747552983023628) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 141303419363561) (lf 107764488110136) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 9961448974183116652550) (lf 16107462768) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 62125695688745) (lf 7896107270340352737310) (lf 62125695688745) (lf 62125695688745)) (node (lf 9076798001593970114710) (lf 140748495478820) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3178761) (lf 891820483057057840) (lf 3178761) (lf 3178761))) (node (node (lf 810733705035423876) (lf 6641602564839673528336) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 105565532881048) (lf 8855301941074556616748) (lf 105565532881048) (lf 105565532881048)) (node (lf 17248821469) (lf 129751499767816) (lf 17248821469) (lf 17248821469)) (lf 3195205))) (node (node (node (lf 2483200005) (lf 734172511369134104) (lf 2483200005) (lf 2483200005)) (node (lf 99517413531813) (lf 7379481339386699038744) (lf 99517413531813) (lf 99517413531813)) (node (lf 1026930679425286276) (lf 8265042170506912530496) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7449976939) (lf 101165002326036) (lf 7449976939) (lf 7449976939))) (node (node (lf 7379454313395251101828) (lf 783720897659125804) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 11611234443) (lf 864776895999770652) (lf 11611234443) (lf 11611234443)) (node (lf 1958087) (lf 882790748645785614) (lf 1958087) (lf 1958087)) (node (lf 7852679221) (lf 135253218738246) (lf 7852679221) (lf 7852679221))) (node (node (lf 11745222791) (lf 112155823800387) (lf 11745222791) (lf 11745222791)) (node (lf 91882494582086001678942224) (lf 7895981175048344272936) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 6510157849) (lf 17181138992) (lf 6510157849) (lf 6510157849)) (node (lf 3490065) (lf 8560172056890246201400) (lf 3490065) (lf 3490065))) (node (node (lf 963853893275631750) (lf 8855220860888101011472) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1564827) (lf 8264952088618760306734) (lf 1564827) (lf 1564827)) (node (lf 1925315) (lf 9002758780282980319240) (lf 1925315) (lf 1925315)) (lf 3359067))) (node (node (node (lf 1543577607) (lf 734173611149213724) (lf 1543577607) (lf 1543577607)) (node (lf 96218610196615) (lf 7379562404179991855128) (lf 96218610196615) (lf 96218610196615)) (node (lf 1646665) (lf 1080976068271833164) (lf 1646665) (lf 1646665)) (node (lf 16175177901) (lf 7305658333195195957270) (lf 16175177901) (lf 16175177901))) (node (node (lf 42334217707533) (lf 11678277678) (lf 42334217707533) (lf 42334217707533)) (node (lf 95119232770189) (lf 6420223629252828135454) (lf 95119232770189) (lf 95119232770189)) (node (lf 1974497) (lf 1062934734143586324) (lf 1974497) (lf 1974497)) (node (lf 974905) (lf 8560036937906308562980) (lf 974905) (lf 974905))) (node (node (lf 79724123619464) (lf 6420151563962208682000) (lf 79724123619464) (lf 79724123619464)) (node (lf 101716973740181) (lf 7896107275837910876200) (lf 101716973740181) (lf 101716973740181)) (node (lf 1728667) (lf 1107994370387132486) (lf 1728667) (lf 1728667)) (lf 3227941)) (node (node (lf 101715094446217) (lf 8265006115321614434320) (lf 101715094446217) (lf 101715094446217)) (node (lf 12685058205) (lf 8855337970971087274030) (lf 12685058205) (lf 12685058205)) (node (lf 16443580645) (lf 9076689871766028861448) (lf 16443580645) (lf 16443580645)) (lf 3309929))) (node (node (node (lf 11208417415) (lf 918841536836894748) (lf 11208417415) (lf 11208417415)) (node (lf 31338833174537) (lf 8265105198911463276568) (lf 31338833174537) (lf 31338833174537)) (node (lf 13490512009) (lf 828747552714588168) (lf 13490512009) (lf 13490512009)) (node (lf 16175194287) (lf 101166210285606) (lf 16175194287) (lf 16175194287))) (node (node (lf 95118293049477) (lf 98966985932852) (lf 95118293049477) (lf 95118293049477)) (node (lf 91277957943850287122169894) (lf 8264925058224903012382) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 64327135043605) (lf 13288824902) (lf 64327135043605) (lf 64327135043605)) (node (lf 210014103650366) (lf 1044926379994775590) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 29139004465157) (lf 6198817656675055681552) (lf 29139004465157) (lf 29139004465157)) (node (lf 9002857885867424645268) (lf 98967589650476) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1826911) (lf 78074452492296) (lf 1826911) (lf 1826911)) (lf 3211569)) (node (node (lf 10478164998020038606868) (lf 7084252369413516525592) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1581121) (lf 131953475846196) (lf 1581121) (lf 1581121)) (node (lf 7986798663) (lf 17181016076) (lf 7986798663) (lf 7986798663)) (lf 3539313))))) (node (node (node (node (node (lf 90119) (lf 3416479) (lf 90119) (lf 90119)) (node (lf 990895282651873428) (lf 8855139800492854706200) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1441187619047669808) (lf 8265042163909842763828) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 15638257863) (lf 882782497342357516) (lf 15638257863) (lf 15638257863))) (node (node (lf 22541666230281) (lf 774708756708950046) (lf 22541666230281) (lf 22541666230281)) (node (lf 57727649128485) (lf 711654508668895260) (lf 57727649128485) (lf 57727649128485)) (node (lf 15638012041) (lf 1071941932593037320) (lf 15638012041) (lf 15638012041)) (node (lf 62129856946225) (lf 135251071254566) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 7526974222789667537028) (lf 13423108168) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1071961176664260774) (lf 105563719991326) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 65426780905495) (lf 2097307) (lf 65426780905495) (lf 65426780905495)) (node (lf 3162371) (lf 1153022670817132582) (lf 3162371) (lf 3162371))) (node (node (lf 99516071190675) (lf 711647911599128592) (lf 99516071190675) (lf 99516071190675)) (node (lf 3825639465) (lf 8855247897879028072492) (lf 3825639465) (lf 3825639465)) (node (lf 6376054815) (lf 82472499068936) (lf 6376054815) (lf 6376054815)) (lf 3359035))) (node (node (node (lf 1335443) (lf 878297594512916496) (lf 1335443) (lf 1335443)) (node (lf 1351843) (lf 6641602569237720039448) (lf 1351843) (lf 1351843)) (node (lf 1728707) (lf 13690896460) (lf 1728707) (lf 1728707)) (node (lf 128108608430249) (lf 17181032462) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 92918464454789) (lf 900812295390167080) (lf 92918464454789) (lf 92918464454789)) (node (lf 128104447385737) (lf 98966515908636) (lf 128104447385737) (lf 128104447385737)) (node (lf 14832738501) (lf 1071941932861472780) (lf 14832738501) (lf 14832738501)) (node (lf 17248952557) (lf 135252279214136) (lf 17248952557) (lf 17248952557))) (node (node (lf 87420906365063) (lf 105564055699520) (lf 87420906365063) (lf 87420906365063)) (node (lf 26941055115281) (lf 963857187447930910) (lf 26941055115281) (lf 26941055115281)) (node (lf 6510272537) (lf 1044926383417786406) (lf 6510272537) (lf 6510272537)) (node (lf 3326217) (lf 140750642249776) (lf 3326217) (lf 3326217))) (node (node (lf 84023517438318590189256710) (lf 774698306382430224) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 499755) (lf 8265060173910305767468) (lf 499755) (lf 499755)) (node (lf 106994141370981130044981282) (lf 6125057697579801018376) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3211591))) (node (node (node (lf 11074084997) (lf 783715955561054232) (lf 11074084997) (lf 11074084997)) (node (lf 99517413499013) (lf 8855220865286147522584) (lf 99517413499013) (lf 99517413499013)) (node (lf 12027736542807803314182) (lf 1008911876090396736) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 62129722662957) (lf 17181081620) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 1006739467) (lf 864785697394393132) (lf 1006739467) (lf 1006739467)) (node (lf 8633859947400709554314) (lf 8265042150715703230492) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 16040681615) (lf 1098963530759962638) (lf 16040681615) (lf 16040681615)) (node (lf 134706416615604) (lf 135255500439656) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 26939175854093) (lf 117653516222531) (lf 26939175854093) (lf 26939175854093)) (node (lf 1089970077883973778) (lf 7379481348182792060968) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 761931) (lf 891820488761327684) (lf 761931) (lf 761931)) (node (lf 3391773) (lf 1153051259327840312) (lf 3391773) (lf 3391773))) (node (node (lf 31337759301653) (lf 8264952072126085890064) (lf 31337759301653) (lf 31337759301653)) (node (lf 4362575925) (lf 117659421818926) (lf 4362575925) (lf 4362575925)) (node (lf 1876069) (lf 1044909887320358920) (lf 1876069) (lf 1876069)) (lf 3375457))) (node (node (node (lf 4764852231) (lf 783715955829489692) (lf 4764852231) (lf 4764852231)) (node (lf 8486285992611741450374) (lf 900803493995544600) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 4899528713) (lf 1080981565829988436) (lf 4899528713) (lf 4899528713)) (node (lf 15906480301) (lf 91270471270436) (lf 15906480301) (lf 15906480301))) (node (node (lf 81000834017446539126980612) (lf 918829992434565166) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 846771849111306380) (lf 8855193846986918133790) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 16174915729) (lf 85222217875478) (lf 16174915729) (lf 16174915729)) (node (lf 17248985325) (lf 1098968476816900132) (lf 17248985325) (lf 17248985325))) (node (node (lf 12013723795) (lf 7526956208386795044880) (lf 12013723795) (lf 12013723795)) (node (lf 103916265447589) (lf 1008898681950863400) (lf 103916265447589) (lf 103916265447589)) (node (lf 6510321741) (lf 1108013062084804712) (lf 6510321741) (lf 6510321741)) (lf 3227943)) (node (node (lf 101165338640520) (lf 8265042144118633463824) (lf 101165338640520) (lf 101165338640520)) (node (lf 1564735) (lf 963865983540953134) (lf 1564735) (lf 1564735)) (node (lf 15906676901) (lf 666609713886167052) (lf 15906676901) (lf 15906676901)) (lf 3309933)))) (node (node (node (node (lf 1106053) (lf 3473791) (lf 1106053) (lf 1106053)) (node (lf 10551960982613777399830) (lf 7084261376612771282968) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1153027620231151800) (lf 8855446060660679245876) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16040911015) (lf 7305739392490930634764) (lf 16040911015) (lf 16040911015))) (node (node (lf 79791760533807327459983364) (lf 900827138461597726) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 31339370061833) (lf 8264898035527627112476) (lf 31339370061833) (lf 31339370061833)) (node (lf 15772262603) (lf 698136016963354636) (lf 15772262603) (lf 15772262603)) (node (lf 13577312605488510992432) (lf 13288128560) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 7527046286980976582788) (lf 1335380) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 8781505959233624260750) (lf 117658348077086) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 135804653068487) (lf 882795697320525860) (lf 135804653068487) (lf 135804653068487)) (node (lf 3227907) (lf 882806686598234160) (lf 3227907) (lf 3227907))) (node (node (lf 99516071190661) (lf 7084306408210998558736) (lf 99516071190661) (lf 99516071190661)) (node (lf 4362543129) (lf 11543412780) (lf 4362543129) (lf 4362543129)) (node (lf 15101321375) (lf 90169080578056) (lf 15101321375) (lf 15101321375)) (lf 3375425))) (node (node (node (lf 872488965) (lf 900809545336029200) (lf 872488965) (lf 872488965)) (node (lf 1351717) (lf 774702704428941336) (lf 1351717) (lf 1351717)) (node (lf 97926681079912863791333380) (lf 14362001492) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1080992019110461640) (lf 1098956382188994574) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 110512261111941) (lf 92369916166184) (lf 110512261111941) (lf 110512261111941)) (node (lf 1044928033423917192) (lf 7896017197248293535772) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 15906480269) (lf 698139315632504846) (lf 15906480269) (lf 15906480269)) (node (lf 16577896691) (lf 129755526299716) (lf 16577896691) (lf 16577896691))) (node (node (lf 10671497359) (lf 1080969474624847936) (lf 10671497359) (lf 10671497359)) (node (lf 62125695672337) (lf 8855401012569777553438) (lf 62125695672337) (lf 62125695672337)) (node (lf 6510256201) (lf 140748629696550) (lf 6510256201) (lf 6510256201)) (node (lf 3293453) (lf 140750776483888) (lf 3293453) (lf 3293453))) (node (node (lf 87421443301511) (lf 95667175669776) (lf 87421443301511) (lf 87421443301511)) (node (lf 11584834534455200006170) (lf 1080958476085788716) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1876163) (lf 8560027915313891016712) (lf 1876163) (lf 1876163)) (lf 3342663))) (node (node (node (lf 13221601413) (lf 864780748853870616) (lf 13221601413) (lf 13221601413)) (node (lf 8412490009117514285188) (lf 7896017195049270280216) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 15503794375) (lf 918844280784126024) (lf 15503794375) (lf 15503794375)) (node (lf 110016382146554406048989228) (lf 101165136543766) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 11476787339) (lf 918841537910636588) (lf 11476787339) (lf 11476787339)) (node (lf 59926672416781) (lf 963856087936303132) (lf 59926672416781) (lf 59926672416781)) (node (lf 1679561) (lf 738675560972320788) (lf 1679561) (lf 1679561)) (node (lf 16577872102) (lf 135255903092846) (lf 16577872102) (lf 16577872102))) (node (node (lf 1225005488064806924) (lf 131948912214083) (lf 1225005488064806924) (lf 1225005488064806924)) (node (lf 64325255864357) (lf 8264952085320225423400) (lf 64325255864357) (lf 64325255864357)) (node (lf 1810643) (lf 1098986071620747332) (lf 1810643) (lf 1810643)) (node (lf 3359007) (lf 1153056757825585222) (lf 3359007) (lf 3359007))) (node (node (lf 31337759285257) (lf 112159850332176) (lf 31337759285257) (lf 31337759285257)) (node (lf 4094074909) (lf 864786791604420654) (lf 4094074909) (lf 4094074909)) (node (lf 7047258149) (lf 1107960283043069960) (lf 7047258149) (lf 7047258149)) (lf 3514795))) (node (node (node (lf 9597689991) (lf 10469531676) (lf 9597689991) (lf 9597689991)) (node (lf 26940786663461) (lf 918817892505059352) (lf 26940786663461) (lf 26940786663461)) (node (lf 57729259970569) (lf 698136016694919176) (lf 57729259970569) (lf 57729259970569)) (node (lf 7584211047) (lf 108862657576996) (lf 7584211047) (lf 7584211047))) (node (node (lf 112710479093899) (lf 1008913530592428078) (lf 112710479093899) (lf 112710479093899)) (node (lf 8707709974640019669132) (lf 7527046288075924013086) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1080987069563076752) (lf 1071941933532561430) (lf 1080987069563076752) (lf 1080987069563076752)) (node (lf 140753864851676) (lf 8707691955289546227748) (lf 140753864851676) (lf 140753864851676))) (node (node (lf 1220629) (lf 6420169578360718196752) (lf 1220629) (lf 1220629)) (node (lf 103915996881045) (lf 95669054717996) (lf 103915996881045) (lf 103915996881045)) (node (lf 6241755165) (lf 1099009161364930670) (lf 6241755165) (lf 6241755165)) (lf 3391789)) (node (node (lf 1286299) (lf 8855355968876922372112) (lf 1286299) (lf 1286299)) (node (lf 4228243487) (lf 8855401021365870575662) (lf 4228243487) (lf 4228243487)) (node (lf 1892455) (lf 101164465455116) (lf 1892455) (lf 1892455)) (lf 3309935)))) (node (node (node (node (lf 1597573) (lf 878287698908119056) (lf 1597573) (lf 1597573)) (node (lf 999886538786652302) (lf 8264852997332330070040) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 140750441906360) (lf 117660629778496) (lf 140750441906360) (lf 140750441906360)) (node (lf 9076870068535266164902) (lf 81373390077966) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 79791760605869320014209028) (lf 1008895937332641822) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 101716168335525) (lf 774704903452196892) (lf 101716168335525) (lf 101716168335525)) (node (lf 1679437) (lf 738675560435449868) (lf 1679437) (lf 1679437)) (node (lf 132507192107241) (lf 16375513136) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 25840603766799) (lf 15033720928) (lf 25840603766799) (lf 25840603766799)) (node (lf 62125695688749) (lf 7896071241543333707806) (lf 62125695688749) (lf 62125695688749)) (node (lf 1108007568553951382) (lf 1071946881670430756) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3482023) (lf 1071957873766367280) (lf 3482023) (lf 3482023))) (node (node (lf 810733705035423890) (lf 8264898028930557345808) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 101716973658265) (lf 864785692092792876) (lf 101716973658265) (lf 101716973658265)) (node (lf 1843297) (lf 107761266884616) (lf 1843297) (lf 1843297)) (lf 3522881))) (node (node (node (lf 1409392645) (lf 918841536031588368) (lf 1409392645) (lf 1409392645)) (node (lf 88255274378863047984037892) (lf 6641611576436974796824) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1026932878649893058) (lf 131955757547606) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1080992019110232232) (lf 82473304375316) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 110512261243017) (lf 1080956280485314600) (lf 110512261243017) (lf 110512261243017)) (node (lf 1400875) (lf 10469670940) (lf 1400875) (lf 1400875)) (node (lf 1958091) (lf 747682759824424974) (lf 1958091) (lf 1958091)) (node (lf 16577880243) (lf 17181474884) (lf 16577880243) (lf 16577880243))) (node (node (lf 11745222795) (lf 963880277192015939) (lf 11745222795) (lf 11745222795)) (node (lf 62126769446929) (lf 7379472340983537303592) (lf 62126769446929) (lf 62126769446929)) (node (lf 5704851481) (lf 127553751547952) (lf 5704851481) (lf 5704851481)) (node (lf 3375377) (lf 140753461166128) (lf 3375377) (lf 3375377))) (node (node (lf 118208171532423) (lf 783705505637187600) (lf 118208171532423) (lf 118208171532423)) (node (lf 1548443) (lf 7084360467899201519662) (lf 1548443) (lf 1548443)) (node (lf 1892547) (lf 6789149491433807593480) (lf 1892547) (lf 1892547)) (lf 3457357))) (node (node (node (lf 7231862348606289805445) (lf 83568521404440) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 10847144907794660253730) (lf 10201235480) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 15503909063) (lf 8855446071655795523656) (lf 15503909063) (lf 15503909063)) (node (lf 130307900154029) (lf 130851950936086) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 42333143932939) (lf 1008900885470511148) (lf 42333143932939) (lf 42333143932939)) (node (lf 90673421238059478307651596) (lf 8855401011470265925660) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1843401) (lf 882790749048438804) (lf 1843401) (lf 1843401)) (node (lf 974965) (lf 17181884534) (lf 974965) (lf 974965))) (node (node (lf 9731956877) (lf 5829855753602429288464) (lf 9731956877) (lf 9731956877)) (node (lf 93091568025198314593337380) (lf 7379562412976084877352) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1827019) (lf 1062958374113345606) (lf 1827019) (lf 1827019)) (lf 3522847)) (node (node (lf 84122774184073) (lf 131951059927056) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953559197) (lf 7527172397661583638574) (lf 12953559197) (lf 12953559197)) (node (lf 7852564517) (lf 1153029265873731592) (lf 7852564517) (lf 7852564517)) (lf 3342691))) (node (node (node (lf 10134610055) (lf 900827138327379996) (lf 10134610055) (lf 10134610055)) (node (lf 31339370061863) (lf 963853888913047576) (lf 31339370061863) (lf 31339370061863)) (node (lf 128106595147973) (lf 738675560167014408) (lf 128106595147973) (lf 128106595147973)) (node (lf 16175194347) (lf 135250937036836) (lf 16175194347) (lf 16175194347))) (node (node (lf 95118293082253) (lf 900818886352863267) (lf 95118293082253) (lf 95118293082253)) (node (lf 61026184060967) (lf 7084333437505344225310) (lf 61026184060967) (lf 61026184060967)) (node (lf 7852433477) (lf 1269808) (lf 7852433477) (lf 7852433477)) (node (lf 134156258083004) (lf 828753594659766310) (lf 134156258083004) (lf 134156258083004))) (node (node (lf 29139004497941) (lf 7526974222785304559632) (lf 29139004497941) (lf 29139004497941)) (node (lf 9002857885867424759956) (lf 783720898799976492) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1810637) (lf 76974940848136) (lf 1810637) (lf 1810637)) (lf 3408175)) (node (node (lf 1286173) (lf 6420169582758764707864) (lf 1286173) (lf 1286173)) (node (lf 12953575583) (lf 12080283700) (lf 12953575583) (lf 12953575583)) (node (lf 7047274535) (lf 129751768203276) (lf 7047274535) (lf 7047274535)) (lf 3457393)))) (node (node (node (node (lf 1597575) (lf 774708755769425936) (lf 1597575) (lf 1597575)) (node (lf 303139) (lf 756688305919426584) (lf 303139) (lf 303139)) (node (lf 680003) (lf 13422461000) (lf 680003) (lf 680003)) (node (lf 7047028777) (lf 107761669537806) (lf 7047028777) (lf 7047028777))) (node (node (lf 92919001325703) (lf 783718705078321192) (lf 92919001325703) (lf 92919001325703)) (node (lf 128105521160359) (lf 783712102706954268) (lf 128105521160359) (lf 128105521160359)) (node (lf 12249124496039062568972) (lf 882790748511567884) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16175194345) (lf 108863999754296) (lf 16175194345) (lf 16175194345))) (node (node (lf 9961448981879765196806) (lf 900825489529700416) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 35737416622097) (lf 8265042151815214858270) (lf 35737416622097) (lf 35737416622097)) (node (lf 6510272597) (lf 91269867372582) (lf 6510272597) (lf 6510272597)) (node (lf 3211529) (lf 1062957271447273520) (lf 3211529) (lf 3211529))) (node (node (lf 1237015) (lf 94567664025616) (lf 1237015) (lf 1237015)) (node (lf 101716906541208) (lf 7527172396562072010796) (lf 101716906541208) (lf 101716906541208)) (node (lf 140752589668572) (lf 130851011411976) (lf 140752589668572) (lf 140752589668572)) (lf 3227973))) (node (node (node (lf 4630683653) (lf 734173610880778264) (lf 4630683653) (lf 4630683653)) (node (lf 95119098552453) (lf 7527055291976643887128) (lf 95119098552453) (lf 95119098552453)) (node (lf 1026932878448541828) (lf 918839882737614912) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16040960235) (lf 107762072190996) (lf 16040960235) (lf 16040960235))) (node (node (lf 7379454317793297612932) (lf 878297596391964716) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 15772000427) (lf 7896071240443822080028) (lf 15772000427) (lf 15772000427)) (node (lf 1630351) (lf 891797947900542990) (lf 1630351) (lf 1630351)) (node (lf 7852564533) (lf 17181491270) (lf 7852564533) (lf 7852564533))) (node (node (lf 11745353871) (lf 1008918477656555596) (lf 11745353871) (lf 11745353871)) (node (lf 1466419) (lf 8264916056523206393896) (lf 1466419) (lf 1466419)) (node (lf 794649) (lf 882806692436803640) (lf 794649) (lf 794649)) (node (lf 3178773) (lf 8781532985775163473976) (lf 3178773) (lf 3178773))) (node (node (lf 963857191877664902) (lf 98965710602256) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 1466539) (lf 105564793733166) (lf 1466539) (lf 1466539)) (node (lf 1925283) (lf 1153012773199069192) (lf 1925283) (lf 1925283)) (lf 3391835))) (node (node (node (lf 2617319431) (lf 756694358065217564) (lf 2617319431) (lf 2617319431)) (node (lf 127005338443943) (lf 7527136356769936703512) (lf 127005338443943) (lf 127005338443943)) (node (lf 4899528773) (lf 8265105227498765598796) (lf 4899528773) (lf 4899528773)) (node (lf 132507057627309) (lf 1153012774138593302) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 24740957888517) (lf 11677491246) (lf 24740957888517) (lf 24740957888517)) (node (lf 130303739125925) (lf 92369580261406) (lf 130303739125925) (lf 130303739125925)) (node (lf 1843345) (lf 1071941933398343700) (lf 1843345) (lf 1843345)) (node (lf 958569) (lf 9002758795676143108132) (lf 958569) (lf 958569))) (node (node (lf 1543675923) (lf 6641512492847125954576) (lf 1543675923) (lf 1543675923)) (node (lf 134702591025331) (lf 8265042157312772997160) (lf 134702591025331) (lf 134702591025331)) (node (lf 1663131) (lf 140750777180230) (lf 1663131) (lf 1663131)) (lf 3309861)) (node (node (lf 828746454143238280) (lf 8855301925681393827856) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1548469) (lf 918829987132964910) (lf 1548469) (lf 1548469)) (node (lf 15638241477) (lf 1153030365385375752) (lf 15638241477) (lf 15638241477)) (lf 3342697))) (node (node (node (lf 13355901063) (lf 89620667334684) (lf 13355901063) (lf 13355901063)) (node (lf 57728185999399) (lf 8855401009271242670104) (lf 57728185999399) (lf 57728185999399)) (node (lf 128106595147913) (lf 882790748243132424) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040943791) (lf 107763280150566) (lf 16040943791) (lf 16040943791))) (node (node (lf 112710479093893) (lf 1008905283517022260) (lf 112710479093893) (lf 112710479093893)) (node (lf 91277957943850287122169870) (lf 8855220868584682405918) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1761367) (lf 15570526312) (lf 1761367) (lf 1761367)) (node (lf 17248952545) (lf 1098969576328527910) (lf 17248952545) (lf 17248952545))) (node (node (lf 46731190509573) (lf 6641539514444890226704) (lf 46731190509573) (lf 46731190509573)) (node (lf 1515577) (lf 7084360466799689891884) (lf 1515577) (lf 1515577)) (node (lf 6510338135) (lf 639585917098639368) (lf 6510338135) (lf 6510338135)) (lf 3244337)) (node (node (lf 10478164998020038606860) (lf 7379400274593406222360) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 11806208975238779568176) (lf 7527136372163099492404) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7986798631) (lf 738667307924226060) (lf 7986798631) (lf 7986798631)) (lf 3252619))))))
set_option maxRecDepth 524288 in
private def p30806 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e74402806d012d1d8e3bd8762a1870ed418250c18c120a84853c485214d42d6210804f2169425684a8092a17f18f432750bd86da065a85dc6b70d9d42e62db85b9005542de20d90832132423684687aca16b12c421d50a38bbe428a859c5090ac142c62fc8674a15f17e422350ad80c2111a855c22904d142a63038477214f177c31a50a586da1b1a04bc7a72085025631f8668800302540008096a14711dc31750a1883200d4218509f85860f12819d0330f39427601a9028a13708842ff825aa1330884300825aa00f1824803503d8442072c81e8094a12f0bd412c50958e4e424e3c687af2085424620d85fd0a021122847cfcf0f4d42363e287688c17182c7d7908b8b761a0a844c2f704b140a620c85d509ee10c228dc42308f240a228cc5190aaa146a843c6af0bd21712842c4f908613e2e2108f8aa10717f42838448a093012c01080cb20920f12840c0930e4b1f14392507f8c2201d422d507d8086055482a507b8bba18d283cc7670e6b1ffc39a50778026003c0dc437d8fda1d021bcc37d07660de283ac1ed0b020fcc37d8f77041d41ce2c8844d0a253f360408fcc837f12042ef862e837706fc00d81baa0e3089c026824a8ee71fe43b947758f321dd2837c63f0d0541b6064810484370edc1d8858f043541ae09a802aa0d3170c01550678b5241962d58682a0c714c4501506181ba2b323efc78d0fbd1c2638487d8846f087c01c82d1046d417e0b08198a0bb1b7c705505b8192050282cc5910ac1415e1c98374a0ab032408446d38d5e1b1a368c6d10b6a1b4a7cdc1f11f361582135c2290c2609aa829c3f51fb541461da83bb08251e2e40983af0f321e2a827c2e905e20af40834fd787f23f5a104c1ef041141360648106a09707d40f78106a0930d740c9504784560af4015502f80c240ba822c3f508191e9638e87098e121e9422350438c02111e20d8446886f108421b5041876e0f0c173503f8452183c2e2503d84b640ee7c3871ca0730a74307807304cd40de03780cea06b02443adc75b2067201438f477f8ffe1dfa818c62104b23e1c3ec477b90061dea817c41b088e0244816c7a510061c72815c2bb060940a6024843ca04f1ae42b046b58b8a1ad42b050258c0618c2811c38f182140861f48400885f106421744438836110a80fc7591ce3200c3d24e67a03e399c740826f1ce1399e143827b1ccd407e7348e9104ea39ea80ec21f046d406e03880baa033180c31750178452183c2e2801f04d1341668286db19fd4056396875ca0271ac42b040cf8576033c0a0410f82c20652085c10b0022043a2a3c599080a128e3e687cf0f2908660f88218893f127c2a384a2882f15dc37a419d8de61bd435785e30b89065e0cb80130339105611380470bd60dac15182508187105c1d884148183030c00780c0a023014c21c470d89e612fc28a470b801a1c34385500f819a1294084500d8b321bf4805cf750f8d1d0e4008742a013177c21b500784520a7c13450058b9e08da801c14b00c2016c7ec4301819e0c040a050018db638827fec4211ff93ffe210822700aa00aa7fec43f099e10f27fdc2bb05cd1fa640187e89ff312d47fbc4bb0a1615827faccc50ac13fce7f787da9fe317b402a843a8f431f143d04fef900a1d6a7f6c4f914cd1d86028837103311c5638a876081a307d40684feb847e00aa7efc4bf097a0c2a38dc7570b321c6c3e8474f9fbe1d3a7f4c66b06153f9e114826a9fcb059c0dc4fe382c206e27b3c5751ecd3f8609f830a9fbf202c3e34fdd897e34d27edc2bb06153f6670d84bf1d1d3f5e2ca81f1027e086a7e4c1ef1f913f56114861504d51e7e3cf872d8ffe1cb27e9c3d908253f1e0f78fc68fcb1ffc3f24fd18cb6199c5d94fcf900a1e727e6c61504d13f2e39e87c88edf201c3b74fbf83de3efa7e4c5791f8f0f5c1044fc58f421f143af4fc38aee12ca7e0c3d51f211eee3ce88050f753da62bc8f689f7f15ec7df4f318c3a3cc27dfc3e504113ef630e82311dc93eee30e80871b8d3ee640486909f6f0aec1834fb58c0a18ba332c2bb0cca09041744fb38b521b3a31cc6df0dc63a8231bc6370b5218e27d8cea50dca3b127d7c60b0d9d2026404880b0fe51fde0438d928e2f1c5c3fb4fad87aa10327d5c39908193ea61ca8f709f4f03fc1044fa5845608b41e24f9185760bb24f4cf9113d20cac5d04fa387c6199c37b4fa18c3a1a4a3a3c7910e7b201c3a347198e321cf27cfc39d1d153e7611e83db05cd3e6e0b482188f07201c3c14f99884a109c2b0482f906620bc0154f9786b63e4a7cac33708093e4e15d83db07893e46196833713453e3e1ee818d040d3e36104820507ba06627c5c5e908793e263ac8f8790061d8a7b5cf6b080d3e1608b8e1a9f07204c20087978e361e5a3e9c7090fa6169a3bcc7f90ef13e060b0802a9eff07c410d4f7d83da0cdc1f5840504223dee3c78f7990161d3a7bbc8110eab1f3c3aa4f75901620227b9c3931ee30f4c2064f6f87b60ba27b6c4051ed72024405878e9ed307bc0818f6787c208227b2c3e9079607ac189840501b21e540ff874d8e321d327b1c1eb01b207fc7b0c14f1ebf1d1c4038738881316ec2d583e50af6081c37b818d0d8d081e0f78206880f10241d284069ebb07ac2b483cb03f93d6e0f6858307d6083a7acc0b703d13d5e32183c30ac1) (ReplayFast.packedGroup 6 0x1322844c5fb2111469e15285e1234b0da412851a38bf61f528cfc34f233d46862ee862ea32b17ec01781452329467e2eb8238a33b1204319448f891e190a8cdc4f922c146660b08218a32f17ec12c519585f6024481d8258a32718541335191805e05148c6c05b2319463e22e8634a31b42bc816808ea31701cc05f518980ca460a8c3c039059640728c2c03f069a08e28c1c0c7028e42328c0c5eb04a145fe1ed8f90a2fb178423f86070c6945ee0d6816ca2f309ec17a8b46a2ef01c40ed80bea2eb0a9c8b9c07322bd45c62f0824ea2df0fd47b9516d9fde1f6c310451b8bbe146a8b5c0410bb2459c1a687158f461c5411c516989f20b2c8b0516789f210c28b2d0310eb1458e143846b22c1448e3019122a2c3176480e8fc50861457e30490aaa2bb17b4128498593ca25940d18984a2b70f5420683bb05d9456602484830179455e0248438a20b057c06380372209455603881db0171441620d91050c81454e023824aa2a33fbc11c514f8b2a08628a6c18d07ba15e4103514b895610e2884c041221208e28a4c5f7050209628a3c5970e09421e300806d05ee421a8a1c30321d7183c7f3504986064122320c06b21d50b86170864122851e7603390af05f21e7231dc63b0ce945167e7842ea287032c163514187ee104a89fc53f0a4a29fa3cfc5d1018e00ec16780e70f3e10ba89ec6030bb61a5c318513b8bb618c289cc5730ddd44de2f2843ea26b0fd420850319ce2410a3e7c63f0f9d17562ea84308b4720143b385a3206144ce50e8b5d03462b82898c5cd100944be17a82588e1f1c3c08e512d8092177c21d508d85ea4232895c6050c6944a61eb8206a24f03340835125868205b2891c69d0c5d420e8418eed1db609ec771470f8e6a1c3a890d08f0891447e2c78216a23b01d47d8511b809244662ef90c68923124406851179a22158288ac595042d444e83c85cd007e1f6c7e7843094d3149429f8a68a223019417a85f704b141e62e68620823f019417a825920f2047a885c06721a9421e8439042a1f7179421d50e982c206f286ec0e900554356821860105ea421a85bc58f1efd425e2ba8204a11b047483c8258a10f1ebc3b58258a107420c77282771db9420e13f82911db141263078266a07b16547bf50318fd619d2802c61508b53ec6303845a9f4f3e6487d4f8d83ea4122309c6130d9d3d8e13e903c901707bc7c6480787a23d8a402c5f72061200e2e490dc9003150484646398c723ec23fcc05b21d11f5e34390d48fab017c84b47cf8842421a3e6c06d216d1f1620d90828f87087c80241fd83d607f2108c1ed04211f062bc8fa68477087c11d4235843e08d211cc21f047107fe0f581fe840307ac10041f983d607e20fdc1eb03f510ce20c8432841f07b410744498836112212cc22104b1095e11082568897106c225479988d6442a3abc7990ead1e263e787888f731f3c3e647b18f9e1ee23c6c7cf0f611c9e3c687268e271f1438947ad8f8a1eb2397c7c50e5d1ede3fc87b68e771fe439d478590021e12388c8070e210ebe40383ae8f6b201c3da47bd90161ef2395c8050e551c1e40187068b4f1f5c2d347bf8faa169a2a5c7c30a951ef63de854a8f131f042a547118f7e152a1d7c789075d0036388800c8e1f1c3c00647078e0e0032389c713001942be03390aea13301b484c507f884641fa81cc229207108de2e98236a08701b48215011884240427d6c3f51f5940262109008860301e41804f6783de3d9a0b6c1f302d90b1e11582c684cf08a4133426584520992101c1ef040508160f78204841707bc1054253844e094a128c22704a10936113824c849f089c12742638452098a21cc421087110fe210843e88b7108c22d4347845a0d1a27ac42709e9092e113824a842f07c410b421d83e2087210ac1f1042910ee210843aa1af184486b500780fa401a7eac0811fa93fc62108ff09f4715dc7d142f1835600aa175c2eb076a0bc2887c5e90a3542162359084a21b031c08e510b807e4212818c27b206142d62f290b4a2130d240cc510780e60a74134476b8f1a1daa86ec29121b940c611082f70d1240c2806c5812019441638587a6a207156c28e51018b22145a87fc2290c260992134c22904d1421620c85cd210943f63a383fea1d7106c87550fba02615840b484f4a1f305942b050f784420bec12c4431883210c212dc22104b543d60a28090a1e701f413550f18bea111a877c03103a2024a876c137005543ae2818448a113088484450e98bee425a873c5cd0be21a2431050e582960242871c6af0bd24292134c61304d1438617083c48fbf1c9c3ef8620a1bf1f7c39350dd8d16188286dd033012543660af81c903511fb60ee87eca16740ec046450f8a1e42ca264c4c90ac1435e211807f0a22116a3f1c8050fc51ffe394811d0e63200c39847eb8ffe1faa86ac2cf0ba2126485f47f18ec60cf23f6c045017d1e1e33a876b0f1a1fc221ec421009e10f23a0c80b0f0e0eba391c7410fda1c8a851c6072145425e1108279212d434e0818194a1a3176c31f86970cd1433e393878d0f5e111620d8444a12701b484990989f9b08a47e650cd83ae02fa849d0930ed5432e2ee90c98d3a4092863c42108794236300806d083614b484c908d08914316223879d823a1cd43d4477b8c0a18c233cc6310b8a0b0c33c830a812f)) (q (ReplayFast.packedGroup 6 0x32146b0814b08de4b9e2fa902ea5cb10846a5803b0b5e183c0f782cb119e219406d92e31ac21a7c96e826d050a18cc2438c84a5bb10846a585d9059600ec2118d57113a0a84642846325b94b8e41084231aae10846a58461050e1f0c464889d0ebe02d43928c8525bf018404852db8aa6157c21084b308464b6416685d3119e4b6c64f8ca100824b7c651868b0bea118414392e1a2da1f0a96fc5530abe108425982cd119e4b6c64f8041084632842e985af0c1e0edc34f8cad0dee474c86491a1193a09b4150845d203a31b43af806103a6420296dc5d30b5e108c210860f076e154c01c84991a8e4b6c6a4869f1aa61bdc86491a104da0a8422e8c7f25bb01848fd52db859a108434588db0d42354a96cc5af084610840f792d9059e233c432849901b6343c6a38821049e0a6414d8c7f1a9211a434588c909d6236a96cc1f303de327c6508c970ba2093c136829705320a6c64e8c6d194600d423780610d1617d431087dd0e4a024c0e181cf032a3242967c3b707860bb46528c9b03e607d465392d504524b3c015826d050e16bc1278c96a5ab329c65285c9076e0f0c1768c9b03e60ef40fa8c99060e0bdc45f82cd192e089c7ff802b193e108c650806d08c2201245fc1f303ea22fc45d802aa59f17c42e4868503e607d4114802b0842108c64f8ca108c218843ec8e7125aa4b3c96bc2cd192d4b5611481f303ea4b54136829318da011c01585af049d4b560fa81f31ffe327c2f8822925a600ac21185af1942093c2308299215a31b2969c1f503e63ffc64f802d008e01446368c9108de444c31084fd0fba32a439285eb25a6073c64e829725994b4e049920100c2323c968c4bf19414b3e2118ca108c2136446452cd86d60932965c0e303fd4b264db852f13654b1e115822906094b162b4921ea5873efc0259298a58306d40db802aa57f16040f585690e214af636186c50b894aee193808702a54ae62da85a90d8d4ade2c981b1042d4ad62c981b104314ace2b492a8a56315a495492af9f9616621d3c5e92356431c07f820a85b7156c2ab851685ab0b6c1d382d4a55b3dd47bc83f32512084433581110999440e2c8910309994aae364819f20e94aa61e880d903fd4a9e24684b2812b1a6c04a52a587ca1bca933c57b24cd4a662bd9298a53f0f24189929ea54715ec7c752a184ba0aaa186c59108b21332184c30d07760c22942c3dd25094a7e15c82d697eb0e145fa529d8366079a94dc5751f1d4a661f28206a52f0f947df84af082d4a062b99280a52b0614949c4f302d94a461fa8faaa51f0f6437a441187a60e54208528d80f2098a945c67125130fcc2c486fca50f12540685285831a080a941c3f51f51479e2f191e70cd14a0638186f4a11716d48454fbd86523ef293fc25d073d49f62988a669fc701f47f1527b862e48ca93cc6b723f13fa60888fe8a4ef01f413152758bce0932939c3ad06ad49c638080c2a4df0934936c5eb0bce1bda935c0f91f9149a615c831705ad499e1f286f4a4cb1dbc3c182d7075a0d62092c4950249194e32c86530b89498e1f692518b0a4942930c3ed0df53ee609883048a933ee43488549244e1fd292fc61d0d2948ae1f1922a81d703d4075525d8c1218ba92dc6710df903ae075802a824b049406852598bca431a92bc5751ece081c02580ed030a00aa915c573245549563078264a4170f84905525384e63bf2915c6ff2455494636686faa41715d4905524f8a622b12926c2ed24970b9c924c5e704a1491e30e83350d2949161cc809f03cd490e11e923f24831b9c174523f847a0dd291ec7170d2548ee1ea9216a47303dc7df52378b16167a91ac079005548ce3388fb8a463027c15a522f88b206cc28c522d8b1a167a915c65d0de948a607d82ec9f733ee437e52278f6a1282912c3d9242d488e1f986fb1eee0842910d0130d8d487e0bb81fca43b0efc174521b87760ba290cc5490941485e1fa8412a41f483c24e521583020802909c39901854846096830aa41f1edc3a5520d8bd60932905c0f704114826028824aa40f178412652058aea082272ec0dd022e0c546c5c2111b13053c3a9c73b0ea501ae72e8d8b00da01ac6c44d8b9cba36e40348d8a9cbb017402f80611cb940b602f84670c02024c8168448a40717648c3511d88fe4472900c05b029202328ffc1cf230a1d6c0004f8180ee3e028fec60104b147ee8c3814b206947e60b18346a3ef01e48a151f58066052c81a91c6a3e7164c10c51f18126400c0005145a28a1c7a8f7c6030bc247b634f8632a3d700d40e990db205147a601890ef206642122eac4fd0ba9412603c9048a3cf16ec36351e58bee016c38e91e39f0e096a8f0c03108da459a8efc04d049d47761a68234a3b71a7c0df51d9850a175c1a9808d23af1d6c11c51a780a2469a884c5d9221147562c98f7ea3a7177414f9024a3a3117431751cf8d660d1a8e6c07d2155472e02885eb06e209428e4c149205d471e2e79186a38b17b402a843ea3870d1c2d68250a38317d42348033237f173c8d951bd805e40ba8ddc5bb0b561b1a8dcc5cf0be21a248b69186a1eb00bc02d90f4a36f05841b48198a36b0a5c7e651b38fbe02428d8c5ed00aa431a8a5c04f229546be23a843ca35b177c240843ca357014c7c551a9806a40ba804c4972011457e23b90c689930a6c8af44c5898a) (ReplayFast.packedGroup 6 0x87c00a8017076e0f0402985df19220dcc2e2834d0d5a230c5b686730fa532162f8862108d23f546504b41876e0f0c17681f503e22cc45a082f9191e23a627081409007200c64a486983ea07c46b648038aa6157c41b804909660edc1e182ed0f0e340c3438cdd03ea07c44018869046e1d743f2877f0fae236c6b68cbc91b70be40a3833c90d301240fa81f11a1e12645ba8b3905f2029c0a08cb49007012434388031a1e1264434480384da0124143826f11b612646a488031a45236e343886996ea21a45d4488789322ce2432c0ab19be05e451647878f0e340a401c60904cd1e1e2a9855f03ea07cc7ff84b3106e011c1db83c305da18f4343880310ca327c63685d10f0e326413385ef0c12328c14992d28f0f09e43c348658d0e0b3c432849916ea2ea459c8869863613844d24865859e1a1c63f814b10ca348c13386150c12351c6a4846905262cdc5a084eb1311219617b82791661200e3438051008e07d40f98fff005a09b41218865059e21a463f8cd70296200c69182f70bf6017c19e876304b1200e13681f503e63ffc14b829b1a7e35240e785f110fa200c86f91f090fb11a47ea8d4690d30b3c0f784990ba21f5c5ba8a9517021f9c17b87a1085e10cc0c08cd118e20a6c2378cda90cb09b4343863d008e07d40f98fff193e31b42e8878719320a6c65185f125a51e1e17b85fb00be1e1c12c4837876e0f0c176855f03e60ef42a981f5110e2194113822f1ffe4bbc41b802b0966108c43e8869059e4b646538c9f1942326496a83070d0e0bdc65188f3054e18b4636846311c921a621185530abe12cc1e181ef077a32946b58d4b1aae236c1838d2905ee23a4071886891b717e401d826d05320a6c6428d610296118c03080910d12437c83c487d9a020edc1e182ed0aa6157c0fa81f310ca3ffc2598227005620dc1178887077a4b64183919d21a9219644383b707860bb40f983bd03ea21f469c8cdd25d6330c1858307045200ac4328d15194e1a1c46d92cf19461aa46564d158842126467d486599ba07bc4328ca51a2a036c070882125c635840ac92dd050a3212661ccdd03e607d40f888bf21aa46746b58d1505ee0be401c8d29198608a40a0802b028616dc97182671ac209b496e519d917e4bac24c919d0abe07cc2ac81f5126208a401592d7884613328cec1f303ea07c40a084e109b64b5c01585b111b210ec8ce52d78842236c8cec6871a99435645f81f303ea07c46528ca70d0e0bdc17c8c99191e08a40a0802b09c2236a66eccdd25ae329269cc87d110e0edc1e182ed0abe07cc1de855303ea12cc210802b04520c1c4678931117e337497b8ca499bb0b2c1678d14926324c417c82f51a5524c62af85590aa6157465b82f71fe9233e0fa81f1119d21f644383b707860bb42af81f3077a154c0fa81f11a72326c69d8d0b10fa0b442598421005608a41838d1f117e0bec65c88cf89aa0502443c3b707860bb42af81f30aa607d466e8d39193620dc68582d110fa12cc210802b0452347c467826d097a08dc69a87590c0201b47c3825903e2221c26184d51972045c40f48cf8452347c2dc85b1113609d469b869f233921f668582d103e607d497584991a66108401582290b62347c21d8483090231ec1578273113520de64d8d39076e0f0c176855f03e607bc2a981f5044e3ffc977802b096634cc13684230932174401d8d35119e21f406c883721aa24c421780b50f4631ec39392dea1ab11842318d37054e31ea66ec3b707860bb42af81f3077a154c0fa92db19ba130c18292f125ea089c7ff92ef005612cc21192f91932323c64f8ca100ca4354230846319460a9c63652f9859e4be445f52f5877a0edc1e182ed25b6130c1828cdd0abe07cc2a981f525ee0b3c97a88bf0056108425992f9a5d6126469182f519794bde64c8c8f192e0bd416688bea5eb0ef41db83c305da4b6c261830519ba0b3c45f92f525ee1354269881f0646236297bc1ef059e218c2d892eb0932036c40f84db09c210ec46c868b1a914bd616788bf0b7216c434f88d90646207c979c4db0c5d4bc696d81f303ea09b497882cf117e0c7497792e525e600ac34f88d8a5e71a7c46d52ef83e607d497752f184da3264137827b192e45c465152ef849e089c2d7802aa5db0fac20152eb83e607d446688cf00554ba6974826f050a31e2974cd0904f231da972d2e5050e09ec68452e59a2609bc6934cdd876e0f0c17692db03e607d46948cdd0056089c68a826f25ca352c25e8d570c0232941138d150596226c0f78863007216c497488cd0876036c22e881f205e02d464252e9994a089c68a82cb09aa130c40f814719854b9669482271a2a09bc65292030eb23e1c97284bd1aad4b96300806d25c933761db83c305da4b6c6948ca50842108c6a58d57007618040368cdd1a2a0b2c2ec826f203a1d647c392e5a25e130c6614cdd9a52108c6ab86010842352c01d85af049e094c1368cdd1ac20a9c642814b08c640ba66ec26d1a52108c6ab806d0c0210846a5846119ba4b943d68446a5cb01b430081f503e21da4888825919860bcc6b6c159028133762108d4b0846355c230861904da34a4036803b190a0acc0a5836906d6024466e8d6d0e3e3f3c2ea52db8abe07cc2a981f5045200ac21084230b5e12cc96d8ca51a96355c01d92e51a2a093c13682990536))) (q (q (ReplayFast.packedGroup 6 0x1ab60a584630d5919ce34585c9052611a42fa87df21e9141e01684bd02960b3c6aa868b0526141c3b2877d067a0bcc2618cbf222243ac69245078b92157c0f985590aa615740fa8fcf1fde08dc88b8fff1a8e1264237842e86731d7c39291f0800f0ce41a688370ce60a142e991870eba1cb4301814b059e00b42ee850701ce001c8fd845d0d3e18ba283c02d0a0e120480446798c06476a283c4990bba174c301869f0c5e0a1422e847b23f601846a34339869a052c1678837005a0edc1e182ed0abe07cc2a981f50672141c13686791ffe01442f08243054a12cc3398781093234fc6918cd7039e017c046871d1f0e426c3698d508f0309b430183b70aa62e0437a869d234211743c08cd119ae335402f85d107124514046478183de2a540c08ba28cf300b41db85531a12017c37b826d0296177433c86030d3e06fc3178d0f08ba17442179033012119e6301849923b6343a283c339069a141c33985dd21923472339c3b70c9f154c37b4507869a0edc1e182ed0abe07cc2a981f51ffe178425985070c9e4b3437b464f859e348469f8279110d141e167828f0ce50ce6167834d106e0edc1e182ed0abe07cc2a981f50a0e0a3c32783391ffe178425986739672432424c8d528673180c13382f3051e0dfc0a582cf076e0f044618d1d0e42432c3bf837506720e14599464f8a0e0d34301814b059e20dc016829b098632d4063869f0c9e1c7c39580e7093206fc687464f851e00b433945078a0e0a6c14f8d0c8a0f0d34301814b106e005400b83b707860bb41de904904ce193c2f085070b7619e2356c4990f3d193e68682691a361a7c8e986d71a31141e8248603002e07cc0fa8fff0bc240fc2838cbb1a7e12648c7879e8a0f0f042ae826916810d3641b8015002e0edc1e182ed0abe15641de8553078215747ab834d060e1e04136864f050a0a4c14787d30a0e345c6b186ad1a891f4e1e0855d192e328c64e86ad8bc218241348ca48a0f154c2af88370ab215747ab83c3077a0d34183878104da193c1428293051e26a4259830b005a005400b83b705da052c28386ad093223a2356c2cf02622692283c5071a9217443eb849908c61f9c3d0842e8a0f17e420d82cf0c7a18242838d0d1a7e17842e887d7093217143f088cb0d5a1f4a283c6090782157480382690a0e1784652c5c516834b3435d45078ab211042ae851d1a1e338c68d84990a0e2e924d4c015002e0f042ae80551682344a327c78104da0f0c1de834d060e154c2ac855f0aba3d5c41b8015002e0f0432789a908521fbc1438c83168318242ef82690b8a1aec240907a9353193c636834d1a061a1c31e82f318fe1f5c3f087e921622d02327c3c3077a0d341858131106e011c66e85530abe012425983b707860bb41de834d060e1e0468181ef0ab2157432787ef193e0a1c1418d491a7e441c8038d5119d2145c2828a99174a036c4d4464f87860ef41a68837008e33742a9855f008a1a1c31e8781060e0bcc1db82ed0ab215743278c970fae1f843f486750bf23f7c88b464f8d0e09b41db83c1050e193c24c8ca31922121c304907b10cb32a41bd84fd06a62e0a327c5d10c7a193c3f087e90cea17bc8554781869a20dc016878110ca1fbc16685d3203a1d643f48ca5190e01246a64ca585e60f0c1de863d0d0e19d42fc8b4100923f7c6a34b4187860ef47ef8c8090cb0edc1e182ed05e60ef4185855f0aa610a42598865168218f43438b6d18da1f5c3f08fdf0fd242c46404b6d808e33ca5a0cc87008e345a432c5d1005a07bc166901d0eb21d743af87e90fca1e845a08ca7190e12640228a95167221942194b418c7a1a1c33a87d70bf24b42401cfef0ef91fbe3f78055009231da3f7cc7f008e343a3c0c3c3077a0d3418582f3106e00b43c08cdd1006174c80e87590eba1fa43bf87ef067a1a1c65384bf1ab2018423391fa8fdf0f0c1de82f30296329c7ef863d0d0e19d42fc8ca08f030f0c1de834d06160bcc41b83b705da157c0f9855303ea3ffc25987810296329c6618fdf0c7a1a1c65085f900c219d422387ad8f5a1fba3c0c05103ea07cc7ff82f3005a07c45a08b6d0d0e329466182cf067a1df43c087e30e4a1f5c0468cd70386071468ad07719d1330e64f846325a1329634381f503e63ffc048871f0e423f3c3bf833d059e327c6488c858ba247825b6cca71a9a0b3c24c8b8c968307d40f98fff00c24b445a084bf1ab12d0634382cf067a1df43f187d711d312fc6a34803805a157c2ac85530aba337464b8d1702961a1c19e877d0f021f8c39287d71a1e014c6678787100602323c3c1f303e2070c0e281b919c50d363c3834d19e5230e0a5802d0abe15642a9855d03a648040468cb51007018425f9116869b200c3c3834d04da4ba4142828704ce1824641434d900631d41a687871a06337434382370eba1dfc46d8803029633741db83c305da07d40f888c311d232ca461c9ad02ba136c25f8cfd08ce2e821a6c803076e0f0c17688370f0e340c3438cdd0aa615642af855d1eae00b464b8c6d0ba60a1480e87591f0e2d041a68c9900be42221a6c63d0d0e325c2e9802d050a40747f787db0ebe1c943ac821f002a005c1db83c1190a328c304829f193a0d3464f841911861f4c35685c50bba18a46548375069e2e1a461c5f9194212fc647867383a648021a6cc9d192e) (ReplayFast.packedGroup 6 0x15645a6855f099923ce00386a50bb619a42d9862e904f1a942ed84a90cd216cc0df4257969a31b4003825719ed0d4680a80e684af31fc64386a50bb60f0c1de825710fa31e418382f706a20a9496691a7191231c427e8b7717d60ca45a443518bb61a9443e8c7905ee31f464686e719120d4430286d919150d4663e822718fe322459e882700a2090c63884fd06a22eea413c6a50bb607cc0fa802b117e16f4479832f0cd2209c272862e967b0edc1e0920725de01441bb487d8c1221f212bcc870d4a176c696825717ca31dc69682cb167a34f46464b3d8ab2157414f8269239a322c63985170a0a2cf269ecc7d0dce1b8c644425798ee321c63c92e905ee17ec90187591f0e095a696cc770bde18243038c7925d2320417b806d240633c67c48258969b001c34d8b4d1a5a33c269cc46708da351a697c033005e325a696c5db012a180c267862e9a530a149014cf190ca33fa5a6c865169a33fa5f2c26d0c612ce61e183bd16712d3630180070c7e1a6c1db83c305ce179c1de863105362ce626188e9860a1a0a43ec29b0c61219600383c303e60edc0fa886510fa2ce47ff82e711d12ce625e8b4d08de11a459c4b4d9902118463f487d90ca117467b800710fa2d34237846917ca1fbc64f4be597ca33c43f78d4c99e312fc14987ef0d12343c65e82cb238e200c46d4be58fde351a5a6c87d10ca117467b800718da321c63b868905960a1c8e3875d0efe236c63784bf1902118463f87ef8bca1fba43ec86519ee0f0c0f983bd03ea3ffc43e8c6d190e31fc3448461190212fc637830b028e0be45a6826d04f6464c63c4b4d83ea07cc1138423005607bc6788b4d137a2a9411f8b7b01c613545f24cf183ea07cc1138423005607bc27084d3131625bc4da823f01c6266a43ec1f503e63ffc67b83c3077a0a4c2378469193e35346a3814b0be212fc1858cbd018e016c846887d1a4533a60e1805d037233aa66ecc9f11d317944744cd59a8e330c6874cc982963252661c061238132960a4814b191d320e03688049753031c0a3879c9197019c86248c3850e471a432c00710ca230c36f88ca967312f46a349a9838607444d48cd691d312a404a48c399ee0a4c00381f303ea1b7c36d88e91ffe2ce44618ca91a3247d48dc805f00b635bc6969143198d2ce61498cab1a3647d48dc806100b635c46ae84cb1991230e0fa81f31ffe108414986e7195a34748fa91b900be230a474cd4f0dce354a432ccf7000e1b7c465829310c9232e64486e7191921960038cf70db61b7c3728035119623a43cd8fcf1f0e39c43ed90e710ca41e46418b39175201845a0852d01252ea65d48d5a9907017c12c83230121219667b80070dca232c4748fcf0fb6439c36f85f510c92ea66ae8d250d5e184a432c00716722192465c0350db61b7c2e6871f0e4a3f3c3ee843121ce148c5d485f50bee219421188ca97531c943ee90e719061c74738907916821a145d48864990735cc3738d6e9753183431f84230e4a1f74873871d1f0e1c7c7e788cb00be09641798682968301842244b39897a12fc65390f5198923a6149803508521e648148cf91752052c8f88091038623a402f81ef1a5a42f466848e99752052c048806123e207340e181f303ea08a459c82971682336402b88e8968307bc0f88b40975307bc6488ca906da065c0e181d9012601746494b3983de07c40a591f10122070c0e6806116722d067f1819706da33c259ccfcd19b126a60f981ef00a20652474c4230055232e84e8865119612f46b748cb91861b9c6ba48c38bc61abc3738d731a5e221e31f903e90cb357c3738d5a906f07cc0f781948fdf12a421b47e180c2017c69a8fcd1a3d1f7e1368295051a34c48d28d0a8fa707cc0fa85c120d11e7e254843a8efb117486346ad80c20a2435646d384fa1ab60e980928ce707cc0fa90b886730ce4318434d8d4a18da19cc6a31a7905c619c8236800f33dc0038d00815301740e2808c800f20dc1db83c305da157c2a9834d000e05c4339804909661b4c05480af0efa1fbc243847d1a921ab46a3477d859e12644d28b3906360cd45ba867d17511b4e2a98049008a157c2598171059e1b4c24c8ba309f21df425e8cd88da7012467d46ad8ba61a2c14385f508ca1b4a339c3b707860bb441b834d000e05c401686ad097a32043cf84990fde31fc2e9805318e219cc7f787db0cf2320c34582870bea1194310479f800e0d3441b83b707860bb40b886ad097a3204167802d0efa1fbc63f805318e219cc3ae872d0f02130c6374781818e051c073477d8abe154c214845f09662e7a356c837069a001c1db83c305da05c42af85530efa10a424c84b30d591df622e87ef18fe174c24084751906320434582870bea1b4e8b682368d5b20dc1a68007076e0f0c1768171059e130c637814702ba2692339c5d3045e0b3c11b823b04da4ba414383530c1e320c83d8c888a0f33f42308cfe82e300b46368049008e011464f8cdd192e05c465185070c06121c34f91a08a0f324464b8c9f076e0f0443241718ba21a2c14387c31fde1f6c25e8ca108c217d43104007992a0d3441b802d0296001c28381710ce6130c660467380c21a2c2e4829308d217d48d9417180c2106c0a582cf005a031c33986ad1a9201540298d1319b6087c14282370eb21d743af87070e5a1c9407281710119)) (q (ReplayFast.packedGroup 6 0x206c67b81f3077a07d428382270bce011c14c82a704a600ac21185bd1ee62294491832b119116f6211879f03e607d42de88a5105d16f61e183bd02b2139c65983051ee6229467a82f517b9141e00382570f3e33ec67b8257000e1e7c40d826d014e32542de849707860ef401d8cf30596480c3ae872d0f02141a2dec4970b5733cc67d80410bb233249014507996621a426184bf060e0a8428340a7800e0edc1e182570b7a011c17380a7012a1e7c40d826d19ee0ef464a8d030b560c2c18384bf0542229440e45ab808e33cc16588691966051c17c89a2814f001c12b879f103616f4023826d19ee176c053869b0b56207667f8c9519e646e468145ab800e029c34d83b704ae16f402385db07860b9c3cf881b04da33dc1de88a5097e3f7c64a8cf31a0632cc165814705f23222053c0070bc6176c2d585a9076e0f0c12b85bd008e0b9c3cf881b014e33dc2a984ef0de61c0c64a80a7008a011c13683c3077a20747ef886110822ce2430c045008e09b41e183bd060e210614e8cff19e633f46668cfb19f211848b5481d90d2209c0a38cb28b7b07cc0fa85bd0b5e16c401545bd800e095c3cf881b078607cc1db81f5103a00ac2de88410d4a0a9c63b484183ea07cc40e802b0b7a001c42086690d4e341a420cc9503ea07cc40e802b0846001c12b879f103609b467b855f07860edc2ac83bd05920b9c14c82a310c221046a38d230bea01b4686879f1a46130c8c18cbc90c3108c6938d550c0201b443084c323063302430c4230abe0f0c2ac83bd1a19210621183c3077a21041838869126223942308d25197e356488886890ec6236a420c42307860ef434d84c3060a21042308d25197e17dc8c4485f80ca4232420c3b7077a24ec4728321081a248a40ec00704ae33dc1e183b703de0ef411382290b7e0b9c33480950d4e0c1c4348931117e219c47380e319591e7e2f2804909061e7a40dcd2904ae33dc1e183b7077a2074113822905ce4b9444d881b0596210443484c3060d21061148c99077a4b1c64782f5113d206e0f7885f044e325c07180d91156135440d481d84ae2074022802d1a7a33dc5b68c9519f63334461875f0f42421240ecd3d19ee07d40f9802b103a09ec33990ab19e920762d784231a52095c4308251113a207442088a9114b141c67d484189d202cc45a88410a6622c244ec25719ee0ef40a180bd0172136445c8337114921860f78861084634f467b83c3076e0b9c44e8c7d190e11844548c9501c6036445684e5103934f667f8d2984ae001c2af83c30ab20ef42ed86a5090e18cc30186090c0e34361838869099933267e2842e998f011c9774c9f99460b2c6894c7d98fa327a652c6a30c61322e679828319f131fe63f8c949913268c45f4c878abe15642a9855d19420b2c88b4c8199ee33d417b8d0293c3342417a8cb49347266c0538b3092eb27844ba80e3134531fe1658cf298fb0b2c6874c7987860ef40fa81f10282132c18348a59f52229244ec1f303ea226c44e802a98ef0b9c3344c738bb61a5c80c4c71853e44f2637c589244531b68958516969b024481d9088967b017c8599088919f05744c54865851e350a12bc86519fe2d3467b8007078607cc1db83bd03ea176c352825705ce089c4678c6d190e31c459e8c810c6208fc14d802b18f20c1c17b91d1175223946398c6e98e3321c0fa81f31ffe0f0c1de86090c0e18143398c79060e014417b8c711916320463f85590aba144c27c850117cd233e4678b4d0abe156463b8607099931de46783c3169a0edc12b82e7000e1a942ed8b3d11e52f9664c8d2b1a4a2ea465b4b3d844e07cc0fa842308f600ac11f8632919f0edc1e1825705ce001c35285db119e117431b823f0ce618ba4dec02f006a327a467c4bf03ea07cc1db83c304ae0b9c7ff80070d4a176c5a68cf719f633f464a803500c2052c46787af0e4e024413c828f19ea33e44d6c60918ed233e68184bf19fa17e48564257969a001c12b84cf0d4a176c1e183bd119e497418349a9876e0ef420648cf969a001c12b84cf0d4a176c46788f30c0e18ba479c55f0ab21332413c82710fa268418b89de90fb0c4c19089ac904f266c41389bc84af001c35285db169a157c1e18559077a19a42d982570c6218bc14f847b060e31cc2664827865a26c212bcbe5000e209c12b8cf710fa09b459e8c7c90fb001c3528be503ea07cc2ed86690b7a16fc015802d0b66209c12b8b4d19ee0f0c1de88f310fa0c1c4d4862e97bb2dcc5ee832d179526a622e847b18e632946448cc90e3e1c747e78e71198e42744d44cc79ab635bc8578cc69993024469480611a813226000871f1f9e322464f909d19513226644909d1a9a351c8c88cbc9913356c6b79191198d23ce00386a5076e2f940fa81f30bb619a42de85bf005600b4413825719ee07bc1e0805706ea23cc0cb81c308ba322464b8d0f1a3247c4819909c9913332423d8c891a521c7c7f7919f1a9e480c6544be583ea07cc00386a50bb619a42de85bf005600b42d9882704ae2d3467b83c3077a1b9c479845d08f62f94639830710fa31dc63e8c891a7a33246868d289a7b325c68b8d11029634b62fc902e9a53074c0004d0d995a1c7c7f78d291aa5322663e8c9d1a8234fc68680610bb247ea63ec285051e343263bc29f0c6131ce0fa81f109b605025f2c8f308f6) (ReplayFast.packedGroup 6 0x34dc6898ca3198233b410f91fb0596031c38585a115b60694224411b8836029c0038059044234bc048871d0e6239c482085f508921f7c65a8c9719c6031c08d81a511421c1a3efc0a7000e016411080910e3a39c42fa844908361cc438f821f0fbe32e464d8ce7018e1c2c0d2811a8fbf08842fa8d0123ea46a466e47cf9aaa34d464387c31a211f163ef80a7044234bc41092e7000e0214157826100fa029c02c82211a5e340441080910e3a39c438f8fef003a34dc6898ca3198233b490191fb17521f146a485d71ac6359c3e78d648fbf16f43ef88f2900332d48578d168fc3207469a8d371a7617c481747df8b7a34bc05382210fbe207469a92e71a6d1f7e0428d010d36029c11088cf2082029c042815d13120c5c4cc45bd810a001c04087df055e0ef403d83c3060a016400782211a0212f43fc85bd1a4e342468f8c990fc2348a3fcc47524b116f600380590b7a34ec6b18d17194e35343f0c46f23e916f66979041000e016405387e10ed21c9404885bd05f62cc43fc8c7d08de327a3fccd3708de34ca3f0c5fb2112096417d8cb88fbf001c03d808100b2088468084bd0fc21f7c69d8d331a3e32e469b8c9b08de46523efc2210fbe1fe46628cc1196e44c465e47f98b4a1c743928f870fba1fc43fc91a31ac51fc66938d2b21ce348a3f0c47506711f7e680845d067211c42368d488b7b33042378cbc8b4b43d464a433989523fc2110cd0104da08845ee880111f2236c003808104da08845ee88f911b6001c400807917ba157c2ac84cd0c7e088413683c10aba20043078339239a16f414982851aaa33046768d13083601840a485e711b6001c651801f001e00bc063903f04a2093c1b4836b0592336c35d81c502be43fc179811d0e661cd4395870b0f521c843c085a5113e023c24b8d4908ba3fc22dec22104da20746738d351a6e1f8414685f51a16111c2f388db0f5e001c0538c9b0e4e003c017808f0fbe0714669433986720a541498d308673219469b4221844209b42ed833911b61fc43bd4221844209b419c88db227a001c03f855f0ab201dc266425797ca347a110c22104da0ce446d8c75000e095c6738c9304f2339489e808100f233bc6758cb108ce2ea212bc2570c12156419c826d0bb6236c003800f04a2088463a85bd06d6469c2ae86070a3a45c463d83951f46471446482791a6a20dc6694c7b83c20e822decc7b0b7a347a63dc27904fa34c212bc26d0bb6095a46dc04d11b50ce6110826d18da182419c8c7719190ce61108c6d04da0ce43048d1d18ef176c65243398c12176c1368285067131b69748d1f1a1609cc63d4bdd844231d247cccf3051a33fa472c5e5086d236e2f382e3049d088646d8cf500e608841368cf7000e23e464548db844233e413b8cf6844309b4472822104d2236c6824b6d895e412a46dc5db069b182412b42218442076c13685590aba0d3440185db08fe31b488e434d9006239446d89a304da121c1a649a382aa001a1a6c34d0179236e13688da91cb09b4037807300ea236e40185590abe236a110c26d0abe156411089a300de01cc03a807119ca339c13d88e4934708840f981f10372338247cc2e3198d239667688dba27a1332110c2211173003c1a6c043000d0886110815b000e0274039826d069a200a41bc8b919f508863cf819f04da15642ae80c101721174243847d00b201bc0398515106e232446d85e7049e0b8c1108d4919b622e46aa4221844217dc13d8cb9193634d48828cd291b715742ac819f0a2a236c47288b91aaa09d468848e59a1e09d46a448db99b609d466748c98aba15640cf85151a4a348c66888b98a0613e40e48a76916b40cc87748b1933a038c4e148ad9f124072455c04f0956412a454c3c3076e07bc0fa810702160134174489f88c6111a44ec1ef03ea041426a810c9137012c082486982b6010c05e486183e607d41148081005521462ec8041206a4072417c5890421206e2e482810c411fc640d87f1105d21067bd8402905f0f0c1de800700f20c1c0378c750d4a200441084d919022d1a410c47119fd207669b84691a69206e3f886a50d4e136440d8007103a31d42388d68903b1e7c03a88a490370f0c1de830b19ee32cc64a8d0319fe45e45d48cf519fa205e0409192902b1dcc3c9480399ee33fc13d8cf49003200468f82931a4d200613c82811a6d1fc634c8d068fa7230c339c803067916f61478d208b570bdc3f890888a0f0734281902c84af1a9431840a7800e33dc64a8147029632cc0378c74800f001c67b82570f3e206c053845d090e11f428385ab0532325467d8cff19fa33d40a385cd190632cc2618d028b57095c05380070f3e206c05b80af08ba09b467b8837192a33ec6798ccd007645a2283c00704ae1e7c40d80a7016a02bc67b83c303e60edc0fa85070056089c1738c7f103d141e12b80a708fa001c3cf881b016e02d422e826d19ee0f0c1db81ef102a205c64a8cfd0a0e0b9c2d580e31041141e1368299100233d2053c00704ae1e7c40d83c3076e0ef4053850705ce090411f823d0cae089c15382a30ce61f4c2e284230b7a103445281f303ea20bc47c892319f202c41c188508b7b001c12b879f10360edc1e1850705ce08fc3398241044e1f4c05386570b8a108c15182a70cbe33dc1de840d114a24ec19b89228a0f029c00382570f3e)))) (q (q (q (ReplayFast.packedGroup 6 0xc0c08d85db095e025407a85bd059231c4026804b009e00b411087df0e3e3fbc2d28cd71a1e477469f45a59a02000412c8609001e001c3e683030236005c2ed84af012a03d42de82c90cd60134025804f005a08842d281490e161c222d2c2210b4a214468845a584423404048902f0e3e16842fe8fcf1fde407468785a5199d096612c811b1a02000411087d5001e001c0278d231a4a118c0168d2b0f9e17e48e48cb684b3046c0078007009e00041108d0104aa017c69c87d50f9e24c43ef871d1f0e422412c86011ab11f7e0078007009600b4048809303a21c223eac6a50c7e180c59c47cf87860ef4183800703ea07c40ab81408f9b18fc3e2c6970d05046e0008607023634023cec1d11fd91e1e2ec91fe8e0f17648c245a38b46257c0bc89708b4706040bd89548853181c08dc5db0d4a02a623d862e800320840004059844e01340154001800233fa00fc5e5009e172a000c01f010a340408d8423000200b401a80330062218438385a28003046c25e801f02360004211822100b22184027804b009a34cc6a686890152052425f8cbc80b3007c08d800100b2088468087071a461e1c02f8d33197a052421480908e0f17948d744299a6624c43ce40599a0212bc110800f00b2020403d904b02861fe40488d2323ca32f2000c11b003e088468081ef03ea10a40008707001e016403d84af097a2db4086814305920b8c04888511a1627843ce4707823612f400085cd0852046c211801f04421c1c68f805f0f8a012c8f48cd28f8b3404257822103e607bc0fa8b6d005604340a182270592214468547078f0e24c4383805b0f3a1e960a480908f3b1c743928f870fba45243f84707996e1c1c02f88048f0f055c63c40018236108c00f88610096000467b81490f0e12fc6574787897a08840a487070be21a2427c91128e17466c65a470999a6052465740018442046c2118861003e012c02685cd000212f41e183bd0e120c2c7ea47098882044438390e71fb91c1e2af85590aa6157425f8ff48003003c0f887db0fba3f3c7f7872508620244000805d03861c1c83b8cca8e0f1c1c3c340a983e2343c66b85cf1a9a17c431087dd0e4a000405481c31a2916962ea85a48e0f05ec11c45a59a2e346c68c863f0d5e178c81f45a39a1e335c2f388db05c6094c1b482b28237007c680811b0b4600b401a80330b4a17ce2588cfa8b4b07bc0fa810d05c644dc68745a39a02168c2d2814316d916962d185a5044234040f781f5095e2db40ab810d197e0b24171805b1a2202443ad87c28b9712c421f45a39a0218fc2e584af0b45172e026800f04420b2407a85cb1fde1f0c67945cb8b7a1e9c8788cfc8b7b07d40f8806100be016c6928cbf060605022d1c04d0096013c11081ef03e2042c0a185a30e3e0244000806100ba070c83b8cea8b4708846808fef0b46335c66a8d0f0d0a173c11c866906a6178c6a745a39fde3f3c1108d010b9a10c42d28cd91a22175411c8d5b069205ec2f180010d8e19a439286af0d0a1f746ae85f320f1046e00f8d010236050c2d18d3500c22db401685f5044234040f7804d1a1612bc08582c90b95168e0a182211a0207bc2d180610bea16f42578b6d021600b402682c91a2e172e3e1901f088d16f62fa82211a0207bc34485bd095e412c085802d009e01341648d0f0b9e4b822dec5f500c2088438490e68b47088468081ef1ab212bc5b688ab021600b40268d470592344487381a59fe61f0a08dc01f044207cc0f881a50452168c08d85a51ab217c434485bd21ce1f7439280910002016467445bd844234040f981f51a8e1084027802b0b7a01648df45a584424b9a08dc229044234040f981ef03ea00b400180350066172c34485bd0f3a169403c802b08423354171811a8b7b157c0f785590aa615740fa91170b7a351a2e5c1ef03ea35342de8d168b4b07bc0fa8cbd0b7a32d22d1c01f044234040f781f50fc200b42e541a5803e088468081ef03ea06942fb85a31a6a169481785cb806a00cc6998d0b0b7b12c4171810c8b47168c0d245a5805a40ba2d1cd030bee017c11082f70d12168c84441a5803e088468081ef03ea347c6928d2b0d12330c68482e3009a046e257810c803f088400380a700b216f400f807900ee069441085a5023632646928ce5005e17d4048871d1ce2190208dc221000e007c03c81a50b7a20842d2807700b2029c2fb8707137a00bc0188c9b1942324c08d8ca71922320c7b185cb193a438c65447078bee001c02c80a70442024438e8f8722921c1c17b902f1a691c1e11085f7014e40bc6ac45a5800e01640538d371946349c6b1802f16990696261801e8237328c6498c99195611a43e6401f8b7a001c02c80a70442340408d81a51aaa34d465f8ca1018e169487a871d1f0e1cc48888d25023a0bcc17c8d591a02179c003801f0c7e40fc34d908a8b4b117423783391a8d06960038059014e08840d284690bea46f42fa84690442323c3d285a4834b001c02c80a7044234dc6518cc1005e119c048871d1f0e0694676807d1a4e18043ea41a59a0234dc6608ca3000e119c5d48d63014e16f4042819f0106183c0d282f30d3641ba0d2c46700b2088401780910e3a1cc4886411b8b7a001c02c80a704420f0c1de81f1208234bc41080910e3e1c747f78e710f9e106c3e282f3060a0c2c03e825d0236) (ReplayFast.packedGroup 6 0x83a685c73d065634263c884049a0f3f341844d05a5123fa44174d018362218267eccc91d3532ae15f83c48e33162465541518e320542178c1af05e133e603780bc99df33847544ced9512045c5514ceb827641aa674c3ef0421339e09e90ec99cb07cc1a08f92998704e46614ce38ee61d2a670c38d16a9337e55d865f18553376123904c99b733547544cd9a0b6003c82a4cd7831206440154cd5871e2962669c747080933467bd8404999f0e341c78a2099970e3c5224cc9863e0cdc5f84cc78096434a662c3bf076a0dd2661c133005533060c3802a92a7109496b41a394b230d40d18b108d770d0c35d495192a2254c2e244938926190a65fd23d0f2532f6198832b167d1c6638c8794996b0c1c65a830a99770fac5884cb9863e0cac5bc4cb787d22f22134c07904d132d603c90aa99630824103804b20a932be3a38406995b0d0c1e24cab822e0842654cad10cbe316a64dc3db1935329e5b2865f151d3296198831f1695328e2bc84af041132866c98e7b193f01cc1314c9d85760f6c0008f9705cd326e1748c9986b60f1264bc3db063e0cdc64a8bf1047a320264ac331066e2daa649c38f1d51123e15f848e99231e5c2014c8f82223dfa081c3e102063e42646c3db047a1f7c1bd4c8b8f2e208233dc3bf05dd19de33b867b0b8932260c683dd0415321e11e82b499030aec1744c7f81ba4aea63ec44d0a3131ee1f78e5c98f30fc493d4c75850a47ea639c03d23b1169623085a48f3b11b43ce4b3d84f22cf240dc5f710351b4e02f86d28d5b119c3564171807205c2638c28723e92f960209162874f17a41d34bdd87e2496a43ec31f10f9227e030889e96db0f3c90f4b4d87b648fa5a0c03d23b92ce6020916095b700fc8b34a698a7629a24f2c065225d27861e888e891431624450452b80ea14aa4dec46d2139175601f85d4937309ec88849a38d0e17e417c863d0ce91f060f787c090c3165443045a186ca168212bc5e904ad26661ec9280932b15ec9524985890a44b2040c081200924c61f98f791eea24c24bec3f7256924c62c488a1041e1b240cf851691f3097c7db48f3a4e60b4a474c56f2595233e2b790fd259523262b784030e8e4b2a45ccff1216a0b9a455c20925860422450c3f30df522761e4832b07fd0e9e21b8579074d21962b692a88cbf15bc32f486187f204fc10e46118c22142422d485187c2495a41bc3410fa920861c784068ea708443a981508b0f161c0d1820e903b12347d186671f860bac2f480551ff920063808fd28ff316543f8c12f1efd1f8680586fa8947128c2cc47df877e0ecc11e82e88fab0c1c18580c924691f3e03c826a8f9b15e410447158cce105a384c71b0421197e06d81fe8be714c461d45cb8ace16622dec5e3110d169601a85cd0bea1694049871f0e3a3f3c73884310a462d022d2c5f5006a173429c852d224210c22d0c163239d157e02f91488a5711f443442599fde442212bc053087d02a602085d90861028e2ef915e80b307cc0fa80588137173423588048003000404d8c74813b0e64155409b8146026c03789a28137340404d80a900ea1e7c04e40a9917202a204eccfb08be33f204dc0a31172088468080a9078615641de855d03e201d404e807300e2026c04c83050a2a2d1c899852a814722e468080a30153096400340a3815222e41108d010ab2157403a80730146028403780710a2a095c1de83c3060a07c44c5895912fa26540d1852b8b4a339a054cd010ab215742af8007014e01d40388515015214ac69a8ce70b42140c4f2452b8442157c00380a7077a01cc1e1806f060a14ac05480750ab2157403885151a0207c42d085a51322027c4c245a599ca0bd465845a18f3e2292295c0750ab2157403885151366262c4dc809f0a562572054c55f000e340463980750151157e68088b916d90c0e2ec80410baa0d4c38a425982b62db208dc0410bb24072054c55f0ab201bc26640958cbe041a000cd01012a02a408d800104b234e212bc14316da029a054cd010002176c35282570c0e02a212bccfd012a00040f981ef04ae00bc01883031a5e32448d38c9d03360dc43718ca886073404000809504ae00cc01a85db0606172c68743039a02025412b803503de07d417185f30219099e14d88da84af025412b8d0116da0184110814301221c7c7f78d01205e168444e82c905c6407467942579a020004003830304ae18fc34b860304ce01e459c42678c0618fc34b83c3077a23a489e829b2082133c868425780c2088405380910e3a39c47c38cf71a0200042ed826704ae182481785a10bf2329c8fd8801053618c43518d72860734040008c7300c2088405380910e3a3e1c67b85db0d4a099c92e82578882095c49891fc84cf018405380910e3a3e1c00380791a06422467a42598902496204accf7001e001c026804b009e00b4000822107860ef408d82590c12025418185a50616099c14f85bd00c21f3438481cf0f9e024c2fe871d1ce220023e7cd4d197a05248c64709801e001c025802d19be1c2469647cd9a8a32ec385c5f9239117f638381cf21021d7a2decd4719b2344465f8d410bb205248ff45a583de003c003804f0096046c680830302ae12bc08582c9009a00b41108ccd19e6466c67d4303801e001c0278d38812b046c0078007009e34e4680800104b2182400780070f9a)) (q (ReplayFast.packedGroup 6 0x3e8c6678397028634641ed9084889f033c33d8ac1125624b46678397047a050c84d865d0caa199c95e844f1fbb097c156862709dd113e067867b0cce310c06d865d189a24ac4968655257a1914623856d199e2f4c1918fdd02de095c81f874b0e761edc0a9849f010a10ac61e8627089d3f76067867b199e0e5c11e83db06e60ee47ee509b819e19ec6678397047a0f6c846c2e907763f722a4c32307e219c42a4444f889e1222842c7050de1410638286f49fff15b47ff4d1b8796346c8205079a0b6003c8264c95992a2d6419a8c4c9ad73ff40218d6a9dcb298c7728ac0a0d315ec94c836d0ded333e0678ccf1a960e82772c36d1c7605e46234ed99f9a13326e3c1af222936a66d48ee524a6371a6d4cda905020a3476c5041879632a40fe865f02f229ca80bc56d07963ffe0bc81fc9f773dec38c4f318d0242ac1824ccf9a9635c46678e8b06622d526b8c0cf1831352e0678ca58cf630621b1c3bf06c60ba2650c3db05d60dc41054391999e2d641c88a6285bf05146e04221994a2d6418d8bd2819f0f6c0678393081a0e4c1ed83b90776490c06140cf96aa410406783f50576099432a86630c8a48ec38082211f260b7c1a18ca1204a405c7334ca1a082033c1fa82bb04ca19141108c9d24761c041ca8143060e414c83480791ffa3ffc0438a5884cb0f6c64d82e90aa60dac37b40cf96aa41041ca9079019e495413240cfa0f240d48208d7119ee352c1ca83db0fee421406786e705be01146a8906a84cb40d412a8265193e328430480871e623eea842d04120f240d46a583950fee033c123804305d51fde6c987f7010e2912067d041028645548a780ce9ae3352c6b84fbba06a29147dd8bf0a1030f6c2bd899524ce0db41af90e104150d6e6e88f0304e63baa16fc3db06b60b7a6d4cda904ea36d283cc8011a9741041dd840b1a96197481a8e9a9a970f6c6a586f0a0833eb48205069857618248348cb4a0d70f6c1238d72a0d30f6c812913d04920ba2798ca810ce23cc2820c3db1ada4102825c3db0d8a198c3785041a4e23d5a81fc0db03f540d618d833517e1155e2ab903381da0342814cceb2229194e329849389261712686c3f30b1234349444fff9b26366c7c9828706b6363a7f1c6cd1869358e1f98d6285bf0b7c1e240cf819e0e4c1ca8d1597923f8c819806f1c36045c58840cf87b60e4c1ca81431ffe40a417382eb019e2f247f190051c3644f47338d14a053050c82d8ffd20522f227ffc3db072a0e4c2098143048e02e47ff90338fee2d52814c7f71fc6345470d47f786361fdc52c4095812a0b9a80cc21900ee3dfa80ac3db032203f410150099cf639a47468e8f208617643d38fef0475401673d8e1b05f63a527ffcb4b148a021c6c88d9304f60cd46cd86a917e13ff602180b89feb15342a884cc9fe712342664fed86460c6c5b54fe9819e416c1764fe386362d527f0c2951d213f761ed840d18313f4e02180ba9aaf355c6df4fc580de3ddc05c4f9780de02f47bbc01102813d5e7ab8bc89ec741dc03880b89eaf30e46ba8b109cbb397413f827d1b35397674082951b210d861b083c496cb133c5b24d7587de35926b9c04305cd35c61ed84129adf01dc0674d6385760c147db81110cd6358c4174d6d87ee10326b5c019020d35a615a82ad00e609aa6b3c07321d5359633887191ac73ddc9444d61871e3a2a6afc58517b933be15d83f919dd357607e82e69ab743fc7ea826300fa14626acc08701122d7a6abcdb304ea37826aac3a11d51354e043808b14d535461df837a8cf74a8c33d4d4f85760f7c32e86f71a970dac174467b8cf6352c6a6c32b1725352e55d867b11de0fb42028d2d8f221cf46914cef8cfa3f82653c6c9114123be1e583c9153519ee1ef83ed0cf60cc4477837f072e329464a8a8f057619741e582e908060dac3c88fa30e7a329a477c67b066e30e433d83df028623bc38a8d1919dd23be19883ed028623bc68c8a8f16ca0f2c6a5865e91df197418f83df1f46353411e8d431a7a0ba41b98d2d020203c411582bf030e23bc95e802b0c4a48c26a6c65d06620fb46528a8f16ce45fc1e5856d01a607fc6a5c73d0f2233842014d1d99d63dfa33dc3df0cf60dfc6a587050e2a34726a5c67b09a60dfc68ec4070f221cf468e467b8cf6351e3828e9a8cf719ec32e816f07da351c69e80d315760f2c66981f89a9343f40fc4d4799c205bc20387910e7a351c55d8c310ada07f26a3c3cb157535163828ea89a3b2aec1e58cde8cf70f7c33d823d06e6350c38283ed07be1c5455d83cb1a39350e32e87de8cf719ec67084070f221cf455d83cb1a8307fc2b68c308cf7338433d87051e3519ee67084070f221cf4069865d0cf62aec1e58cdf0aee12ca69fc1b103c519ee1ed867b06e534f611e82ea8967123425984cf236134ee20283c9172534e637b92bd1a6f0b0c2494d358fc6193240ac815253d34c666988649a5f0e345474d2d857634ae1ef92429a53334c32f4d2781b237b2692c61d1d2131a65d9886518d1348e5c98865186134864328be89a3f036c7b04d1d99a6337a68dc56d195134661ef823d0cba413c3ef818f06e5105e32d84169a2f0f2c32f4cf180d233c268acb4b022e2b92689c06f00ee0782648c2c10789204e64888129a2306cc22a85189a1f10ac24f483787720efc41b4d0d9eee) (ReplayFast.packedGroup 6 0xc3e33d83f507be033c0a18b65061e07bc2bd929906da0d7437b83c50582328c455430f819e19ec0e0802516ca0e4c0a1810b092e3f746348a211b2507061fa8800804b32940e08395004a4a8c0678b9315762c4469180d90db1070633d83f508220f7c9488395004a050c36286e90dce07047dd800f031e4a9c8ac81e8838319ec1fa84110dce033c3808025254640f45c98df7187219246154025994a4a8c1ef867b019e050c1ca9291004a07d41e08efc804b0e5401281c1031e010c0f440258286033c33d83df25460fd41ca929119220d0c7d2810b0aee009418786f70cc23322187c0cf0286009433d86c5199107060a192a3019e0f7c0858577125a050c067867b07be4a8c1fa8395252232441a083bf06ca041400c906d019a042c18784cf0b2202f40e081e09923324477e42df9c0a0b7c715501b899a11342774efd91363bf2804c019001e04227fec5610a163e9a012c025002e04127ddc48d099e431c7e14f938b120fcc107482f87e620ba127c24f008e0dca535ca6b1db3150429c8c5294d729e429a8a6a9ab33e4c6c9814315763f746934d53a0ee406a66accd518312d9633d8a7387a64112187ced9061d28865108d59010e2d92510ca2114e6133c6a94f318cd604441844813864e2d6237ec8130df93b9616092869cbb08ac11483068d1f1c5c34743779e2a3b8c1688e04849f0dcc1bb824e9b7734dc2e24d1584be0c223bac7750ff9332633f86810b89327e309830898d331a459f832f16d531a619383351765285e798830a925b12bc37b47f78aa21254455467b8cf61fdc0678dbb125a1c1450b8fbf1bda134c81e4a178cf61fdc652892d0e0a0f7c0678dbb0286285c06983df06fe042c6d38ee5196e331a50bc57b253228161b686a70ded24b6067867b1b763a6a3fbc0cf0cf636ec1a48143072a0e4c496840b0e021fdc0608c9f140a11747df8ded1eae453c0389155002600b40238049037a113480484cf142d1fde3fb8b54940b19ec2058393072a050c7fe8e5d1a2924b633d8393072a0f7c0678dbb09c624b46348cc91f76349c5024cc9925a31a4664503d942e2a6c06d8ba69993050c2098d931bda0fdc66481171f8a386a634c1430216105c20983f718d1138e2718994940b28140438a8e9fbb3ff4021801902093eee5198087167d3e4e52c808716a939768a780711ff936ee1af83931971319629c8c64902b20547b84a1781b2418233dc67b2546285c0678cb9183233547454d6189e6158250bce5d142d34762ca8f991a39285e5e4867b1b763efc0678cb9194a3e4c58c8d61142d3e4e1f880d31972045c6c487189ee30f242024dbb9b761c047ab4943927e250c0154e5d9cba19ea77ec37723be0dca72ec3dd1ad90dde1b985eb06ed37e6364851c9b77033c0618cb91d3536de3a88718997332e46db8bd2992f3eec6a14c8d855a0ad40398fe68cf7033c64b8a9b15460c546468ac10cf635845024da78aee369a6dbc31f062a2e6a6d3c65b0ded1d5640887550b0d1b666fc8def0e8a1b646b8cf751141352e67182d69a870fb42024d3180ee06e264bcc8d019e350c6528d3118320fa406c8cd5192d350e0678d3117362eb433d83cb19720fa451984050e8e3ffa698cbd316f22fa41e58cb907da34c26a0d1e30eb1346e1fb8f7e9a33186c34a4ced87ee3dc2646c3d31ada323266dc1112079323668c8bc907a6033c6768c6987e22c4466d8c8d0e8a35d46344ced8e02105c1f883151a362a246768acd0e3203746c44d1b87e2346c3a28c8d1621346e1e88865195134660678b928e9b1d344084cdb9aea2b62667c3f71f510a2e1458efc999736dc6d3828b1b75332657980d9151132367bc8718889f39746ca8e7d05023a821afc35f062a0c6c59f435f96960c9c5bc40cf86be113c4ca80cf07b615ec37b8b4d8cba1c12496ca450a722fa2227c35f09c60f6c667823d089e320437386670caa197436286c3019e24b433d8cda925b050c496892b1fba1712227c44f019e35c46648d46889f0d7c2718d4b089e3354745831f1791113e1af844f09c70db494c444f8cba42321afcabb1996138c66783db057608f41738d710cba0d7c7d1844f1a361cf43c88b4d06fe30e419b8406969b08f45a6837906823232665cd7109c6197466483cb06be3e8c2278cca991b012c0ca44e38286333c1af8fa3047a0f6c6468d191a790d7e06784e30cba1b9c1af8ac115b233f619b8e9a86bf33f4271864500021b9c33380cf089e427466a8ea906be3e4c1f3909a99fb138c373865d019e350467e8ac09a83138c333865d089e033c84e8cc92109138e1ed8ccf047a320485684e3196e0dfc69e80d3198f2aec64bc3cb08061e4439e8d4089c70f6c667823d1902325c38a8143019e113c382823d07b6350c69e837305d20404663822b057e00a400d92bd0c4a0ad427180baa15b033c227909d94c614e4623508d87b6333c11e908c992f35c464b8cb706fe113c55d909b8796346c81fc7470805325e6b88143019e113c667903f192e4214502838f1a89421622783cb1997346c39e8791080e10141f48ccaa07f08f41ed8d431a7a0dcc68cc04b209d113e667823d019e19ec1cb892d12562b042278fa3169a0de4621834302de15bc06d903f188e1d2c3db8d190c8a198c32a849f0b8a10ac61e80b70c4e0ad268cc0cf089e))) (q (q (ReplayFast.packedGroup 6 0x35b43348bc90376068c31f86711cad34a63f88399162229641f99035026234a43aa8c350b121d147bc8f75041e4a24450819f0cd61b248818ed9889a3b6281ac58917922f74406873d09aa40d23f8c59507ee1fc281ec02913a940d655d8a59185615bc5b6501b8e8a2db27f6d0712412080a2fec0350bf93f76049875b20393f461c983469eef01bc7bb80ba9a633e6c69846618cc22d526aec23f1ab93eee07e818b04053eae6f68d93028a386a7cdc0210036050235acf990d693e3615682ab016e18ba701ce031af20a04704416782ce325635b834698d304f4184430f879e0c3a5acc23116b10c3e2b6921480530c3c0148c951d350c3e63480291d3648ec1874f57a27a40942ee86f09dfb01f47f2420b8416472c173471987e21c62682c1771a0935b62f18d6c9b8f08c473c4c69805231a474d4dbba41a49d43784db7846239a26b6c5910d8e16ec809848d0cd133f617d8f02805309b40148cfd18710d661e3835883ab04446b240298052075460c4d3b99d6371c01541d583aa296429c8c3083ab0e6493840299a7630640ea9267132a0f940128d6d0caa3d5c2f181ef07ea0aec7d28029078a1acc2e2825f19923eda6b6c99524ce0f942bd8f5707ea103c1cc8025028635b42f181ef16221b1c52c8755091a30d42c890129adb178c0f786690c7e0b0c84f830b0b42473c105801320a91d561f9875524a135962c8901a9ac74a6496181989a77075469d8c189ab3422c3634d3b87ae45023e0c59503de3e942bc87c1091a3e6c68e471587c61c52651c23f194500a60148d2d87c60f1266fc24105d5336e2f486c69953008c00e8140994704041734c5f8d7213cc1a341d583aa2d5259cc3e30cce0f047d148618cba0f0437841d5804a07543bb8c1917f60fb41e38d2d08051dde5fd838518311bf61f686fc8e8711f405d45c198be036c56a4345868a0f12014c5c100520d1a1a5c0210026041a17fc021020d07563bb82ff03aa2aec1ea83f5004a2fec15d83cf06962c4436c874519bd1b667bc8f750db10d2e15d86650cce3e44640810101e22c446b1825d04be246c113805900560f141a28cc91b75075655d802517f6009417f877706960f3c66f802505fe1ddc1ea81f107ea0aec1e2834b067e0f5494887490f0a1d0c3a587b719460f3c1648c2b14b2036c0bb835506b208bc3608c810c8a127c4308b39033e07521a5c3d503e20fd415d83c50cca0d2c7d14c0f8646053a3bbc77715751afe1e386be8eef2f243bb82ff004a0fc466d87191ef21e3c6548c0f1a76300c18f83cb080934ee38c8f790f1e1d4439e83cf0cbe134c35f8c42981f1c643a8873d07c6009438287151aca34ec6268c0f078e197a654c3f10e321d4439e83e3004a3d5c380871519522fea69dcd7518c5336e3bb8b1099530f3c4968ca88eef1ddc0128c1917f6336c5e483c7063e1014696c7910e7a34a655d892d1861348e18f8d21879634a2682c17b15a1325e113822905591dde3bb8b54981b1b3476b4777804a2fec55d82ff17920f545b28b050e02303452c8177004a1dda606c32318712d9e021810696cb0fdc7d54b0587ee29e61ea8412913b2d943c746bf87da329217fcb9315760bfc60c832b0d7d226e0bc8c0c8d7f30641f68d2d1a750bfe55d8b5505fe1afc0128bfb0e02226c1978c38913703641fa83d9028637b444e8399113629e471d489d87ea0f6420646bfa44a0bfa35ec6c116cd0d2e35986c683ab02240ea42ff85fe0d2c54d8af316f20fbc0128b85079e1c643a88f790e7a1e3c32f8ba70aee35d45d98fd10d7a32e4380928e8d7b1afc38086bc8d7f4a3c35ec40517350d2e1a58aa31a420bfc1a58afd0d7a2f4c1f58cb915460f44202434b8d7a32e417f834b15122b040128ab1079a0fbc64b434b85fe1af465c83d1004a0fc435f834b192e300a1a5c3f105720d2c6db46bf87e200945828d0516311af60a183d90d7a1c0420b810b207a2f2418a8dec8d7b0bfc7ab45a78d7a1afc2d342ff97262aec17f8d2317a600945de838507da348444e4d239a4600945fd4d2385fe32e41f88d231a0b0ae41a5879107a23412691c2ff183134863c8873d1a4134161c283fe869703641a54ce39eea2f72663c59507623dfa53cc177030229e2474d26919c623a217fc2ff1725323e35792b90d9d0bfe17f857d87ee200217fc2ff15750d7e30d909285ff0fdc01280d90afa2d3c5a5835f16d60ae41f882fe8afb0f64012857d177a2fc41978d6d073229140bb8777832e38ea2beccdb01b2009418a8cc717f50bfe1a5880d0eee19c45ee82ff0afa323a66dc3f11791331e1fb82b906961ddc61c867119b60bfa1a5c3d103d61cf43b783af03f20d2c1694ca5870a100a44dcf8d1135328e1c48a5899230fac2024a218bce28825b2cf79105d28860238250940b1784175492d879e15b40c081fc8db30fcc682467b80aa4572330cbfb070230621e0c2ed05d20d960269180861f3fb481a8b4a819f01340258372804b19ec7eb830f004a3efc06783650e0a37f45c980d915750d96269830f004a3efc067903d078237b2012c30f004a0d9466a86610e0a138c7544661804a0c3c66a8365019e0f0494c857b07be3a2c50284e28783353460c436581a600941878cd506ca32ec663436598320c3e012867b019e07041878fbf16ca0e4c6348d591725) (ReplayFast.packedGroup 6 0xf6c86984cd0aa236bc1b582e907763dfa869c37f00ae197426c83010b2a134c1ed86a921ea3f5c85c8f7f07760ba411e89e321a617ca87ac65d0af64a8c6d78d4f06d63f54876c2af0741438e2388b4680af1a9c02b4daf87be1bda50aca1510211f863f085989b53160493042df87720ec41ba4243831a07a202bc2df00ae1aa435084d906023f5c15a824305663b742ca89531faa133424a8ced1b524452676c3df0aa2125437b82f106e2079216fc05719da1aa426c84d300ae0c048718fd7021642e44c485f31b5e0b7c1c68b1d963a43ae2c083ed0792151a871d2a31fae438650e898b1ab6113a02bc6a10602165468d90c506021654269810b12a63f5c02b83971efe44541dd928709b21aa46d482af21e63f54266855b0a2629a26d4c22704864b045344057a18a3f5c18084d309b21aa41ef810b0b2a254c4c48da90452205c2668551092a1bdc362836d06d610dc02b83a104c60bc400d90289b5342e474b836b1b522c7454685f307a2437e2c083ed0a8d4326010801302113f661138fd8932326443ce4cdd87b60ba466e82eca15b15ec37b5065a0ca15ec21390ac86031a8418050bd87da403284fc107048e48740674b578a762d5a66bc28d1cd12d5e29f8964943f364c74882811cf523261e888c89323264429e852f143e25a418d8a4086031c0418047e399ae081a180c4d316ae197418092a30fc642f41ed81370576427c8bf50bd87b63fa4008807706d2413a84fc2e9009a041a223c3cb03fd0c065ab865d0592136408887e3088e0c0485c90c8860319741ed857b253241a437b837105d20aec18082ab13c51f8e5ab865d0fc604fc26c82c90222111c3548c8713c53f6611582e88fc72d5c1ed865d20d242e41bf813f09b20b240888447134217cc4f1831f1a7a2a7406983cb03fe193639e87910b930fb420144478d0a364c74a8fd91d2601842fc8467088e18f435487a71d221f8c2e4864ca0c3159c2b28c3ea007159c2b28bde9d2f3a5c36f8e9096af134c5ab4b9f8c8a00025abc4d916ae400c1ef8b9f25461c0408886850d4e1aa4325d0b90be6192c8429060973f04ec09f81f1072e3b7435482b3056a3f9c12185b7213d26ce27989b28e471c8c0d34ac387920fb4189840495272a4c06d92b30a762e7a549cac301ba2a4a82ed05d1c112a4e29d8a92958714ec5614a9d8a762a72801c4d316ae136434286a70d521c0408892a3217217cc842864b131204fc830464b821637b47498d931d2a3a447ec863d0b9211c42f88061088e25d43d387e30c9a03743254b378ace15944f54a8d8a762a324c9cb370a620c944c94daf966e14c496489eb1b5e25e25abd0bd09b2044426986a921be438413682b5048641543808fbf217226842f990850f9a04fc5ab8ded1fb2364c7488e8d20061692870c6a9217a13643808fe1943a26842f983311d163f846c950df9fe210dc80885e906f143562bd8cb0a19716042cc50bda1960e4c1bf84d90222134c85e90b90be6268484287cd027e2d5c869c4070b02128a865c70107411e7671d8d930f3a3a32864c5f3210a1f32862c3df20d142f61ef8fbf25864a6482a836d1b4d427e84d909f03bd42e62b485670aca2b22593c5250a622c9a1b1c3db06c542ce1e88325119d42c61ef90ada57a1bda84fc13505e2084c7d2509d8ad215944bc506583de15ec2b04edd844e3b725abc32b063e4192411cb5710460c4c40f4b5786560c7c45d49b3868245ea008c011001e05024c8c99113660cc418d8bca9367276418c89b2932326445a3831f16ad24ce29d853112653bb629d924e9983012c6604edd84520aaa583c73d13c12b7e583838d15bd35de0a481471aed278e2f989e3259214c418c89929b5f0fa46b6498b8a7e262a665c075008e02f23a7c74f041d262e292898a9933011c67c436786ce32621b4c1e106d2079a13fcdaf04fe3b7413a828d199509fe6d7829504fe332a76ecdab05023b6a6d7cdaf1dba09c41448cca9dbb3c141398dd29b5f3bb476e827d1b5d426e0c7818719d5287629f853b14393116292853118893a0e22d85b509e935462f085dd209e0bac174804b1aa12d260d88514931f09c473449899312263a5a2d0051d222d1430f8bca966b401471d8e8d09f22be2598c2f905ea3a0a50ac7b90b31278e18f83310a622d224d0c5310a76278a4c7ca151342263c59a4a1596e22d1419389b093132cc44c447cd8a7e14c450a40f981f21f32846c531143d42162c183eb0e114186830832b20e314c44c3506d8a7e40d2832cb730a7a2892830caed0a6a2bc22f9c53b0be5263e1888315131d2cee29a8b96966f14c44d34b1d966e14d459d457f8b0615fc58e8535164d40f62988b20a06b14c45304a318a4a28c24cdc55b09990e2e1c5898c931714c453b49899312266c192898a96630cac18f8331166105460a884069f070c7c1958a249eaf149429d8b5c93130c4c18c898893430c6c18889a09caf04bc95b4d6d93c21d1c7b84ce387da3e0c928476d8eda49a2474c0e30c9223a2347c68f101d06ee5fd8c390376395c6b683d524762f2430e8ce29adb395c61c81bb07b236ec6b68b929caf06ec5aa4d6d84620ca47754ce38ce20c7479b8f571e651db6671876c9a534094301906483772fec0618399207a1fc461c8d2903de49ac1eb92170af6265493392390bc6)) (q (ReplayFast.packedGroup 6 0x3aee7438ecf05f63892598cb31200939be0b781fc8517355c139828d1e110a0e841828b05060a1c1378f0485173c4c138828a9be737cc73782d11d7509361f8824c9db7076c28c4dab9db63b8c13c8daa9e273bdc13a8f12a20f3bac77a827b1dc1441690d8a789bff0c9c1188dfea1ff0fac41b50fd87d210127d0c31d1f4123a61e888e89f2b0f5c2064f7b87d60f2c7ca424984923dec97650f58ad20f2c5a250f38f6e1f2a872c3251ee12c1e58387c8a1c7196c9334b4981f248e45a450d38af60f94933841721a543861f1865d0de1193632681fca1b708c41928ee2a1a71974455502b8ce23a527ccc7011dcf19749474edf8cba32026d8c39301852d263349266929b3a7c6ca84691d4124ee13c8e989247118c6cd488f8e0a00a243bcee71dbe09e46d84833872a030a2acc593169110963a381fc8847067c36485188843108445284d712460fb426e893b09be20cc19b8423084a25340f8855903de223c43b83cb080a1d3c3c7494d8ae63e62452c703214116be1fb91d4884f0fd48154421a1a6108c21085af114a109a2d7c45d0b5e434a213c4270a7614d44a650d38846108475f845f1d6d33a62e98ce8a19f0b3408d4d37859a34da866c54d040d42862b9922ca13f0dc41754427884a109c2cd85b78b3a15822d7c5b70b5e1aa431743af844608941d74f998b1a3e6283ac0db241d10ce27e8432966b174c59a45b38b5216cc334506580e61fb282ec1450119394e02e8e52a017173c3104e538066072c14480929c870f5c90b4e3f80923e2a01dc5d1007514062808e530a0a3af2280c5030a02396227bd00b1c7e13dc721500b89f613e475945ab8ba616aa7fece910dca3a2a62bcc5716d6186c5af4c578c3a187c62b4431808210c24cdc573133516ae1668283203910be02f82790b5500ee01d842e9fc3018401881cf0125025e04b85d49fbb180c8f64fab8d4a18ca772d0cf0125397602891b68b571a1c2d54de3a046294a5facbf5182135de86d90a0885f12642174d398d9a2f1a69bc60104de27947c4811a93370f644cd4ced80e60a7405e4ce9859a407266bc073008e0a6405e4ca587ae080a643c6030c1e0aba5b1c67120192d161f585830a8d08ee01e85d704752cd616682851fb90d961b58364963b01c402290cc8e5b27943c0872d0ecd1d8e03682f721120cee3b1833a952709c47814a69805e09e48724a3180be09e404847ad8f5a268a225ce7108952876020823a942b334c7ae49e3942a49824d9c5830b32402c45049ad94f62a042978a6c8fc316043f0499b8e061bca4c9c3d90e06104a44ec89d080d20de1968f7086870d0c664883693230f64380841692a70e14671478b878e3292126c2b90f162f72125c24b049a003c2d490aa92671e5c20345a580c21692356c0330d5923ce2ee89ac919f0f3c9624803826e3b9233fc67f1a6d0ede1e180010c8a0edc17647d59cba1f523fbc3cd11e51d3e2c492ac8c2f0f34932458787a2233a227c3cb089d0d160f983448aff14fc51844bb87a207fa00bc4e1002d03ee07d881c889f40fc0ff4301830e26ca124c3eb0b0d015e08b8ce8802f1c04350801709760f6c02b830109a613643538fd90c2e07a40f3818f031a413c85c824906e2067c2bf8daf0b22153c7fa895308ae14442274617897613643548017190e3f8216ec3fb0789005e350830105ba13643fb80570fc6134c00b839516ae29a432585910a2a133483b9126802f1fdc02b84bb07b60b7418086a71fb2134c3f18ff50d5213646d78d4f06da0dac362904f05d20bac21e8017001e0afc8588803072e078413189e3033e185c3a78b349007262c4c885910a26145487982ae85bb1a84354830109b20b741ca83971f9a0c244f18e911b26287c80290e285bb136435484bb060224cc1c9840b1f9a2d5c50e864b1cce200c16e836692671aa425d83db0cba0e8411e82af19023f523fbc4bb07b6197483446438b22145225dc643097607a40c684d302161364180864b13411f8e2aa899a8e9f1b2483a457f964e15fc1f9874f0b311e762c192ae8dd31f242cc4493845a124a325cfab1aee35f40a58de28c871a8402b87cd0b06134c26c8b570c8642e408585990f8e1f247bc873d105e2a4c6bb8dec8c871364353830113161644269893307ba1fdc266845707ba41942bd864289270efc1a1849289771a8402b83010d0a12ec26984d90d4e1aa43808ff507be36bc1b6836b0d8a10dc834810b217217cc32586e9072e2d5c6bb879c8dd31ba46bb89928dd3364c7488cd7163912ee353805706021a1426c84d30d521c0425a84bb08460f7c3f1836b0dd22d1415782290c2a34e47ea4b458d8a10dc1b683df20d2042c5a281e100fe001c7fe4b4587be108c5348457126634e44c84a8d8ace15945b147e39b5e158c2bd810b0fc60e5c5ab864b1aee364c0a2905c8fc73f341848989168a287c58e46538a9a36ba321c8ab058a190a02bc6a100ad113e35d82438b8a0afc32940578602165468d84d906021654269895300ae0f6c32e90d3089e133424a86a9190e33bc87082430fc6427c17547e3844e091c676444f8602015c35484d309b2434c64387e321723f5c7ea844f0612278c2f98a8d194316041f683cb0a8d1f8e02b865d07b63f642ca830112a615ec6d78ca101da445403f87e2a1a7015c32e83010b2a) (q (ReplayFast.packedGroup 6 0x3622433c8670ce222125cfc1db0a2d2a4e1e5856f03f90b7e37382de8d1f1a3c944498f871a338a497c38f109523f61c288f491f7036406d88cc91b32e7c7ec40bf845208ac05f8fb9028122569288894919f1e3c7bc8f7510fd22ce116822702de0f7c1bd48af9ce637dc456d1b9237a37a2448c2cb17c9128e1e584a290ab0f2c456483f90aa08a41fd886d0796100c3c787911ef23dd439e887f107e405c448487f905e3cc4944486b91ae0c4c47644a38b0615a4251840290ab0fac445483b845208ac1fc8eee89cb21e442988cf11f50e1e06c81f8862f0c5c8e98854862f21ac43f88fc84e315ec10241418282474440f832d10750506416892f065e231a05fc0bf1176238419688f0817f02fc463832111b102fe1898317125d027604e80bf118a09c44518141121e14e442543118452089c7758a931e3509c61fa88dd06220ec41168227070e09c41ba840b1d350e1e2e185b90d9e089c7748eeb08161b7477142718b8616e436783f511ba0c4413683f7045200740138227070e09d413884e506b63c6c79d8f33072a1b3483d81b9122611fc28c44e58816263a1c3c5c30b721b3c1148f031e02102c36e8ef6813b02fc1fb809d111505061cc85b90b6208a411388ae813b02741c380bf07ea007401183f7028213942d885c3118a20a418a81170d8e38ba1c3c387017d22be9388f8c813b02fc1fa809d11b90e1e1fa88dc813b027442584df0a7e245a04ec09d11ea0e1c457409d81620272457c227118a228c11883111dd50e1e05f840b239223144518701070e0c448e745538cd633f417c82f71c51139647a86c1121d02fe00a822b003a08b401183d91cf60f142a98001000e477c322810d13321bdc4c88eff220e22bc20684e507260e5405f48af8452089c63682af115e14c445951078b7216c431891a1072602d476e4eff845608b41ec83c50aa6000432286f70b62170c3634cf399e60b3467b4dbd8b7216c43184db39b6609e4770487790ee36f477f82731b993bbe09683049c2308a411391069b833bbc78a82cb1c2136ae6d58dc104e63bda04ec229044e02728efc015003a008c0f78105000d4776115822d07aa3f645cf83c4a3b7199c8ecc3e31fb147561fb83d91f4936f6142826f1b79474e4248181107902561ea80150456089c01180951fb121fe0bb887ea3a30cac19b88d8a39f16e42d88229044e0a0c7718ef70c6609cc0598dc0a39302c476e486b82f205ec43551c7802a008c91584170211470643180dd10f146fe2b488fea37b0b346f64823904637b273dc1ef045608b41f283c49047208c17a88e091832304421817710c5263e4c78e7a9f0b0c547c24145828a369244ec117113939ce8dc8e7305963a4a8dcc2d1059e39a273dc229044e39ac73e826f1d15263e1148227131e39ea7a2c6dd0dae3d128dbc30b110e0c128d9cfcd1e0946be01289e6a3530064007810693270fdc4c948419082083a8d2c56f01b6113a8d1cea70db63a828cec3e9062635b2668c3eb063e334402b519b87f242da8cac2f925110d0e33182e306860dca8c9c66b201944560979114a323159c1e48b44a31f461c8b8d171187146362b38b4488430fe4210518789ae30cc29a8c2492a70f1c4a951858a7e30e28c1c575245945ee27981b50a2d45e62c180569a170f2c06c8d0b097545c62988c328207199c08147c187ee1f028b6c44d0c85232e15d83051f22232c1734137857603b409b92868c9b0f2c326503f87fa351a210c58f216e108410c4fff87960e3c456d03f1ffd096e019827300be22b412d516b815a0284015516984f242228b3c2cf01cd458e064804b084145867bf915d87620822657c32b195e4aa282ec5730b1e0f941039205258642dc10c80c9084110c62ec84f908611e9602d87a4a07726e481d92008c1b18fc30685c4805f016c017905c9f57176c7d551598d5218da82ac15720a9453e027801f087e3e062f486f6884310847c0434388420d0a121c421048542c621090b089271084249509b8842426a660c421198134ee2108d3a85e310841785029884240a2664c421199119de210867699cf10846734ceb884233aa661c42119851f5621087d4910f108444345bd884216f2428c42110a1452621092c0a28b108495e40eb884203aa823c421208d0676210819c8b8b10842e2402b884200aa89bc5f700be0a2412d805f0b9e0a2401987650ed23fbc39282390712024a391c05d038a057c3919136a287056467c48b5916a47828a0d1411b32117c6cb514188da119c755513780660174049425982c2075c0228258a26717d4805444b88961d62898c15b1fa51f4e0a387d2a25f011403881d7017544b621092c325811e761e585690f3a07fa895c17903f5449e19b85469fd7108417682e901923faa86ec457220540be1df83b506e51f4e14382cb0fa53a0611882d499b7108407990dc943f007c66d86f6919710842f3888680b3108402c80068007232c001902e92372a6c3248ad89223287c4888d9b04f23a02488c29304f63642210c421123614c448851218e9e1f1a88bc38d0662101a889c32b1ee1444619b8694a21b1c1438a44239ef23dd47ad842324c144261fc92108b930f2c2e445fd851217f2598c1111661420e1d281fe9f6f0c8c1f892329e6f16045ee4f1387e22d8a67ece3119fa3cda782c3f51f6d) (ReplayFast.packedGroup 6 0x217a214c06518ea3af41378ce3240502460488eb5006631d475e84290abd32864028cb28123017c63a8ebd04de328476385f7012242244dc8ecf09963892048c0330eca3e1c7f78091118633a422e8dfb216a3b2a67acc7519e712fc75e455f897e3892214c2f518ea3af41378cf319d23b2c2af84291d8d157e02f826f0bee11bc2af8f87012110a663a84291d7933ce02f8ce38eb23e1c8448cb2994331d475e84bf1c4a09bc8d68dfb194232ce25e8ece994317ec8c44c7598ea32842338da2994331d4650845f1d69328663a845d22363282654c4c31d9d31d62208c7499433b1c6548ca122ca230a654c4651d8d32867638dfb19421174230914b1d693286300806d04de32846d19031012300cc2e7871d0eb21f64048901d065e1882650c5cf0c0209bc81887590f361f64310868b1d963b5c3cf8eb5008202a411c86c118f71b9c7694c7598ea3af25aec5190a022d7263ac26f21252d8e25f830882af41540ab92c302152d263728ea6967b0f948564a8d842e08542a6915c86d70dac8c04a69806a35da50ec46d23d525460af81c703512516023918a902b0c4c40a494399e60002495c56d225510ce01f8432923b017c534490f8b0631ea47dc05f22d123c62c9917a91bb39ec82e48d9853a419232bc1d91cb90d4e2ec8a1c84770d4c11d448f8cae123a467c1f11a39082e1f0820a902b0fa440a42438cee090a466c1ef210100e601c8c748f0f0a243c348c78aca2a3429d84cf16b522ee1f59112916f0c5444248a787c6199c914422b912e0f8c46c822a912f0f8c44b422b845608b405a8d2c8aa7154c71a82f51e190b9646291d9118a22dc1728645000208ac116865d114d22de462822b044e0b9c1f188c4914f02d41e24899802a00740138023089e20fc2b489429113233c97644e98b7216c427684e890cf4654417435180720d4480e45bf8af61bdc2d885c3117513a6274862e823f2cc444440b5816a16fc30b84df0e0902d644c8617012a3a6c05a82291d1216e42e1820d025e1b3c7138ed70bfe047a41fc56f089d02d630b85bf1132229c05a837f116e0ec4433883f120522de44c8617012a070c2dc85b10452089c7448e791d36229c05882af1b4a18bc02f8033011a117459e871d1da240c425e8ebe914f16e42d888b70c623b2430d84db114d22fe1148e1104eb22fc78182751e6522fe13782871e1122ee83486c69133089c114826d1b7a399a2dfc5b90b6208a411385bf117609b4318889908160a0a45dc8990b7e185c20588a3016b16e42d88c971dba02d43174899a3ba02722dfc91d244a16fc2dc86831da219c446e48678c2e16fc2d88b4890c719c4768482986423dac9454617812a20a20a0c70524cd025604a89030282185c48b4141828239ec1f3822910c60c7c19b886723a223c47b483f9128a22642b390851e624032433c32b02820f9444b88c490c7218c0a083e50af6050c01188671156225e32e8fd890cf05047b488c50792437c2b2890e90c73a6c04a86170e091c6e2c1871b22f1208e2b48ca08283050c04a882302823a6c30b80950e0a208e04a861702860054113802310462174082886709a623ec6f688630656240a431c863119a231c43cc56f1a2e21c62c092ae90cf050c00a8023020a24ac44188d70656349a42ec3e31dbd208e0a18015004633f404a885d10ce134c47d81430452208c6f5486790ba025430b84d310ce21e443888dc90f321e449f4871862a225c44188710ace43aa44bc3150ade201a433c8fb1176218c46688c7063e3d8468b485d8456089c1f1865d05dd02560a1802310ba219c04a809c90cf1c044c883d90af63b9c455485d90ba39ec1fa88dd1dc6217473d814307ea32a42df85b90d0608a445f85bf0b720fd434188990ce2338a42ec85d013a0fd48ee485d9dc6185c2df85b90b62170c42e88ed112e35d44a8485d9dc6219c1f388dd196622645b1885c99673b8c46e85bf0b721a0c0a18ca9045222fe08b88899c32388c17b8e1a90cf3b8c0a18ca907b216fc2dc8229002a00747d286831a0632cc43388890b064ac48ee88be996733d465982fb1a052f962c08fb6920f0f2c50a48fd8ad2113a473c323110921e6466892510f2239c47ac5691ec922561f68d2090e70f3c32f46178286008c2b9887307ca185c91586ff082e22aa30bceef10e639ec30b88f5230e0fe4013801d0372170c2dc86cf125e0f9c19b84070f1e3dd4425889518fa15044834895912a1d5448948f590e62f9446e461790e64a6c47a890f1dde21cc94d85c307ca38bc2b986f70c8a4a647df80d3143e39ec1f386c1078e4a6c47e85c30b721b3c0b78229044e3a947598ed31cea3a1420181dd0bb2461c2ff87911b420cdc30b825a9ddf428438189029dd30db41ce4e2f8b62170c94d86c691f723ec8e04d1f87be1b1a636c38d2165242e68f8d1690930e3c1c28848828300540118ee918da0502439ce2f09ba16e42e186cf10e613444854873892e16e42d8801509ae18bc21d887310da036c77748739bf63ad476380db08d621ca777c6db1be93ba611582271dd205041f182e69dd308ac11383d905ce0272771c1f123a938be0a18e29802a008c67ec10518db476c0834be585e6050c2df85b907ca4814636868317ca461c671c3231d2931b637f91c697cb19c48c34b638ad22d8a442d179022e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15427f8487223a2c74280405580aa469c73b805d1b46121c46c405d80063ad402090071cb2017404887a30e4e11b40e6810f012511d60018eb50d4a3a647658285219d024604886a91dad024600180911d6903960018eb50d4a024647989bd1da501560488e2500aa45cc6d180a39d4e0ce40518fcd1d79028e3048fab1d963a640018eb508c600d43d2871f0e3a3fbc73890cf215e39dc8f78ece812301548b98da31d4e18240018eb500f241242648e991d9e0ce473b84bf1f563af4765846300c217e4867901f0891015602a847b1d7901568b98da300c2117475380031d6a11143d387af1f9e1c9c4de86ad1da6472c73b400380aa368c0518ec70006430474340039d32039400180a31d8e01546d1848508ea2c742808519012239dc8d38ea704ee2d4a23ac0a31d8e01546d18351854e10a2051c0551b46120c05140e580aa368c28d847901463b1a02ac0551d8e039473b848123610ce61478e9881cb000c02a8ec70bbe014c072915f1d790396087846700c2110401980e51cb214040e68ee481cb1b84743800300aa3b1c8038ea701ca3b4c24091aa821f0a1474c40e58bae00cc356834f0512475a02ac00300aa095c19c40558146117400184ab095237ec76580551cee0a340b881c3039a043c72c405581ca015474340e58146117400185f7050203941a8871f0e3a3fbc738847708ea12ac2548ebd1bf63b2c32082371cb2195c73b4477a38a10a21a8c35108531b8473b410f82c2014c25584a71016043a1a8c0a308ba3a6448e8dfb09564712072ce99014611747538619010a000c23b8dfb0852028c22e83511d7a018463880e488533a1c15991371cee472c21444b19cb2458c71244779d4e000c2558257085110f68b18dfa86a311d4051c00323560ce2046c6e11d0d000e74c808d1d8e000c0518e7706a2105419c435196923b1a19cc6df1da5000e0018e2519e6368c0468ec708d20ce4743805f0526391421e8ecb0d160d4440d443d811a3b1c1b5c6df06790d463ee872521dd0cf663d8ed68673023476380a301cb39dc02ac0550dbe1b947698ea7052e0daa051c0031c4a02347638e45007a028c19c8ecb01ca1f6c7f788c3003e37ea072cda31d8e0a1c25f8ebd01ca1a2465443399b463b1c143803d0d1633a47f787db19e60396234913281473b1c14385cf01461d747f787e50fb61e7c765868b059a039419e8ebc81cb3b2c02484cb08f23b3c85f84970871028e14388c30f8633a46fd82c91d9612c483e40038146000c2418da28007028c22e80031cee0234763805b18e20ce43b38dfa8147000c73b80911d0e023476382871c8a00f405182f305f23b3c0728ecb0d1633a47f787db06a20ce46d14351811a3b1c81c8ea7067a3af48878428867b17d4232900a8673023476380031cee0a1c722803d19d21d7c39284710f4903960018e7701223a1c0468ec71c8a00f405182f91d9e183c17982870b9e179485a8dfb028e031c1658351092e10ec0078fe68147028c6d1805b0292039476590b51bf61f4c638868908d23b3c25e8ebc81cb0a1c3458ce9059a19ca051c04901ca028c6fd40e5850e173c0a380c70fa60b2c1a8868b092e43ec76540a3809202447438287216a3b2c3458ce9059a1d743bf833d028610f467685e90c75000e72285ed000600dc0188dfb1b46120c21e4003811a3b1c0018da301460a640398fcd21563af430780671d9e039422e90f117521ea46fd87eb11b6268c76540e59fe2135466b40a38006368c2f6808d1d8e3a1c4dc87650e56120c3cf8ff1087a3b2c24b8dfb028e031c8b340038bda01540468ec71c8a052414980a3039e07147538e5900063a1c4dc87690e4a1df45184003852e46d403e826321563af417985ef08d2000a051c29320763a1c0518ebd1f9a0a5c5a440a3a362117414992010e3a39c402d90f0811b39142838e251d32023475e80a31d0e024423b8e768147146c6d181490062016c0518477009e39dc6fd82850596031c072811d05e6205c14f8ea703a62d043ad920081cb031c01887330e6a1cac7f7872101ca08d40bb802e811b3a642838e251c8a46b42408dfb006e0ce47438729130a3fc46d1808d1ced1ca619c8e87235a37ec06381470902177c24b84a91d96459c394872f0fd21d7c4d18ecf1fba09b414d82371ced0ce68d68dfb018e051c24085df0c02024473b83391fe23b2c24b82cf22ce1cb4394826d0fd23f744d18ece8a0f391442f807700de01ec03c8e591b463af47438e99006209e4283485f90be39dc23b8ebd18e63a6223bc477236131ce42f8e7718e6368c2648e8704f239140e8803100be119c84a4c73890a46c242fce450dc23a1c74c91ad097e12046fd8ebd011a368c150804922850236165803d050a052c0e8806108ce31cc04681711da61c7c7658fef0d4a2d044798ea68ecf007c76546e181223a6231dcea708531b84769409b83ae3912048c0911b4631d475e809b1d6a146c76385cf097a1e7c7678ecb0d120b3431e8cf51c4a26e469a87648137026c67a8e248137010463a8ebd04de0bd403284291bf6217c25e8ecf0bf642243b287671fde1fac674811b1d960b2419784af0c76026c763463b8bb61a9431d866890bf01040488da3085237ec021806518ea3af413784bd02b63b3c2fd90890eca3fbc674811b1d960b242578109018a) (ReplayFast.packedGroup 6 0x228c481886d045623140b083cb039e041420287910e7a031c25d410582c2073c11581710209073e11386a71ce5041600a8227004604146f4417182c208ac00a802305960b340b88df7020b04148e4883b06fe23f443541718cb61a8c44c837f192d05861158015044e008c74d8e7905ca0b2c1668dfd1d9a196c0864157844e08a405884e9055d051618982e4823708ac1f6809d1205043e115809c81f30cb417240e587ba03e2063c5690ada2522051c88311ae161c49f409b89ca24fa04bc229044e36f413a8e7881230a2c6ab8ee105023bd2047c6cd000502360cf8df881030fe469640738482320202fce27028a37f202ac25d18d100e62bb86f6806b018c063870e800700e476380031d6a11ac01a8e98807743246b1403580063ad402f8da3006a015401c8ec700761f643ee8e710e4a1e9471284c3097e3b3c75e85f1113d01a686682188077015401c8ec700063ad48738ecf0072000c02f803b097a122202fc03b00723b1c02f85f508fa3af202fce9900723b1c02f868b06d63b2a02fc05500063ad401c8ec70b9a18840018eb500723b1c2e687db1f9e1f647388055007611f475e86df15b619047698e451cb2075c12c81610ec239da02ac0391d8e3a6414982870522368c73b8ea7082a3b4c01c86df1d8d00ee0348ebd0102000c75a80391d8e173403980551b46023c769805f1f9e0244765803b1bf6025c31087dd0e4a00d4046409780723b1c1368295051a3a9c1b28e7681230cf4047c0551b46000c75a805f1f9e26f2046c4bf1d321e94712408180723b1c2f88cb280e700e476380691d7a12f476786891d3101a674c80391d8e000c75a80551b460a4c2d2405f9d321f6c38f80031d6a01546d1803500723b1c14990e70f4a3b3c71284cb0b4a3af202ac0391d8e0154743805f053a2d2202fce9900be01cc01c8ec700d22d748bb8b4880e700e476380731cee0a1c74c407384da01a402a8e8700723b1c00180471d320a44753841522ee236428084f70a323142034c06900aa3a1c14e8ea700721b94763406980aa3f34743405f80723b1c0018eb5008601140238dfb1c8a39dc27c889080ab00e4763805504f63a6202ace9900aa3af402f910b1c49017e01c8ec700063ad42e68e9900aa3af46418ca880ab3a6402f80551c49017e0018eb500723b1c2e680651941015603a86e11cee3a6402380391d8e000c75a85cd09963b3c40290e700d21f6c72c8fcf02b22b6c04d80ba807f16ec334403980723a1c21480730c063b3c02a8da300be45f475e8047007e121c8a186371c4a3a6435290af0f5a3b2a039c0551b46017c8be8ebd007e00e474380031d6a01cc8d3841501023912039c0731d4d020604b8ed280e701546d1805f22fa3af42f0803f00723a1c3188ed70d3a3b3c74c8277210d00fe02f80551b46000c75a845d08be3af4303803f1cee178466584e10c65017e02a8da300720d44743405580063ad423680391d0e24ec02a8ea700063ad401c8e87011a39140478e77054a01cc02f88b50ba20202047c05f0bb209cc45a408d80aa3a9c01c8e87234e10a2040d13d1d9501ce01c8e8712763b3c02a8ea700723a1c02f803f1cee469c72290ef0e3a3e1c039405d8d3e409202ac0391d0e000c75a803500ba01543b487250da50176001846d1d69015601c8e8700be09f4040805d1d7a12f402a408180ba3af401c8e8709963b3c039c8fb1d31017601c8e8704fa426202ace871d9e3aec8cb403f811a00e60018eb5007e0a846d1846d00aa39140018eb5007e0a6c73b85d90542368c14f8ea71d3209b4114805d1d7a018401c8dfb01021c7c7f780728103000c75a80350f4a394c258407380063ad401f829b1cee176474c82a11b46017475e8061007237ec01a829f1d4e09b42d5811b1d960b2425790d102ae3b3c3858e2480bb000c75a803f0542368c01a829f1d4e3a6414d8e7704da017438f8fef0b56467c19e8eca80bb000c75a803f0542368c01a8e9904da1e942af405580063ad401f82a11b4600d414f8ea71d320a6c73b826d039e023c3af87252402389467984631fc100fe74c80911cee0204039805d1b46000c75a80551c8a00fc0a482851c4a12fc75e846300c22cd42fe83031d963a9c76986a511e50246040805d1b463a640a48e2500f21322047c2890e0d0206039805d1b46000c75a80551c8a00fc74c80811c4a016c04887a30e4e11b404740919d320204039805d1b460154722860900063ad40488ecb1f56039422e8ea703d21e1c14789591cee099c0ae409180ba368c02a8e450006321475a408180e601746d180031d6a0154722803f00f212fc75e846300c2023c38f8fcf0baa3b4c0408ecb166a132473b40818bba0d32039c05d1b46015472281cf038a3a9c8038e5880bb0154722860922ea39dc02e8dfb00e638942438fab1d963a6416880031d6a126401f87810e5e1d7c83d823b1da501ce02e8dfb00063ad48ba8e770bb2182402a8e4520923a6476784871f563b2c24c87d70fce1e8483d84331da50176039848710d1015602a860900063ad402e8da3006a020422e847b1d7a1404030900700fa3a9c264833903a639dc50e80931da61c7c2ee8fef08ea18c2040c05d1b46000c75a805509fe020475e84630c123eac76582290a02401c03e8ea70992028c19c81d31cee38940b8843c80bb)) (q (ReplayFast.packedGroup 6 0x2424002852106050016181800509ae14d449b4303800a251c26b852912690b4625c8560800b064c00284d7124214d449441938b16039e2b987030b3d001600284d11219006604e911e80130f847b380ed040e03f40c94005801214d426b800509ba24e2004c00509ba253a002c009092e001400c856b09ae1064961843909be20e419b8e8c8033106420e841f001216240f687bd0f6612740698281101a4a24168878f07d610141e58fbf10dd0026004886f1f7e034c44688dd07f215cc2c7849709ae0c0c07383210032137c96192991f7e0f940f884190836402486488ab01f243a424a85610a16453c78e4019a5864a647df83e503e2106420d818505ca453c07c8019092a06c42b08e831e39039e20c88e301ce22f2181c88d11ba0fe446f8fbf01da482c961929909ae19c419082e50832106c484882b109a186c044869308e61e343fd42e5830a0422073c649065a127c68c87b10ff50026172800909be2062004c3cb05ca135c26f883107da186c7eb8825064219c465f8404800b00142c484d7001221d429a888080170cdc69040098ade0f2c1f581ed083e10743c487bd10221e543d9840505a24a22002c3eb03da002c0048005083e107443d83cb060616243c487bd0e2220443ca87450ea22f747bd90ff03fe08443ff80e6860715b449e42f18aea0f847b38007040d0b9620c841d1a2e15bc83a42d188321074343849a85970e3c2e4429b83da107c20e854b0eae083a14ac01f1d6d0a4e80080028523090431482b4851f028c10e428d8666101a145cf791eea219a144c32121e90a1e11d8fcb10e50a0620e841f0e2109f6075805484f71a4c404928884ef3a7475084611d3d09d62b986f684e706140ab40a980da117c848908f015109be02484852231099e3528fb484b3334c0ff424387ae1f0211dc567219508b632e801724cd08ae1f290d4845346bc603422787c20822102c205044e27fc0c08a66844f05dc0bd8ac4840b2aa45268179180907e60ad804300de413404a913083a70a644a24007800e458a0e7c007068506f6003916a833b001c3064193800e10820b8c007225905860038fea82af001c66d4155800e090a0a2c0072161046e00386b4821f001c84d410d800e3302084c0071a75041600382f081f3001c81440eb800e3322063c0070ced02fe00388ce8173001c67340b5800e33aa051c0071985027600391488137001c8a24097800e03aa04ac00710a100ae003819c804f001c2e240158056001e00a800704da009c3548dbc804f001c11482271ccd007610182050762153410c4015802a001c1368096802b005444b809d016a025441685b90b62001c13688bf0c6a02cc4278539124d005605a8897012a001c1368015003a009c05c80a30622077404d40278b7216c4003826d117e18d405a8897013a005401380b3017e0c4404d83a306da26540ca40bf800e0c9417240b5800e08a4113835b000e08a405a826f050a36fa05ac0070452089c6d940a3813a001c4168325103d026e72580070452089c1ad8311117e3c0c775826d0b7216c400e80270c6a429c22e847f1e4e3cbc218806d0c021e6c73886410892398c27f81db0379008e1e390de800f028c45180070452005400e8227045639ec1f28fbf016a0fe404d802324ce16fc37f82ad055618b434e80bb02aa043c06389028047228c00380b5014639ec1fc8fbf045608a400a82270046196c08484ed017e056c15740bf8456008c7df8015016a196c084809b2532043c11482270d461a5c4ca8ee90556055474d8553018e2382051c007014602d605a8e7a8147228c003809b0452009c1138d6301460aac15790c50d46138a051c0270136358c94c8fbf07ca39ec115810f0452005400e822d044e028c15683750c5a46ac05d84e702aa03e493386970612041464980be820b08a44938925123e23842158b311c3d03e61148227055a1a7418483fa818f02fc063853f11d9031e1148145200902fe114884710860c4c80240a39f7e39ec115810f04524314271865b0d320fec83e830881370f942bd822b0b6208a42e1822700464a8c3638b3d132a369c35188ab01620aba003c10f020a001c04d88830a7e20f204dc90302360414003892f079602fc20287910e7a3a6c67b822b002a009c11380a3032638ec4608d6d0136031c739844f021a46fa063c65b0dda02d47d240a3817e0f2c20287910e7a3a6c67b822b07be3e9405a80c70cb61b9c05188b31429031e1158015004e089c0ca80c71c76111c42581791ce6234a05fc22705ca250c05f83df1f4a02d449788c901f2196c73980c7089d03e6429853f127d02fe4248015004e064c17280f90796089c20188c90f221cf404d80bf11fe24042b4865b1ce612ea05fc2e501f2089c08682cb1ce638e432d80be821b0f2c20187910e7a113c0fc856902ee216205fc17710b5001e00a8027004608ac003810d02ae02d405f8cf71f4a0f7c0c983171c75055e2b985b10b861bfc32d84171a3e1bba003c161003a001c1158015004e089c05a8fa5017e0f7c74d8ded03261bb473988c11c750416451810502ae185a0b0c6ff02c1041648181050236228c2dc85b10452089c0b882ad23923e341138095045638a440f88ad02c2073c3518df682e30dfc436888b0946245a082c10502e2245c292891282e302d495a41058236) (ReplayFast.packedGroup 6 0x126c582425980ae126c38a806913a6096491d85a50b0216643e385710891132659385830b3215c43e34259893601a491d806907ee274c2cb849b0e2a015c2d284e504b2132420885338aae432a264c9d300ae165c24d87150b4a13942cb85a50992166c53f853318cd166e8658f130f92290c5f3873d125515fe2c092b08ae33de48bc8bc68aaf1f2439e887317f10de6817924106f113262e085a509ca036c12ccc611e262f8210ac23d1f3a0bac3738cc480af01a44e9857b04b2015c7c7849b251e26542f186c70d5e08540e089911f32137461a8003161e2e4469c890f1851085603489d304b2015c24d88a5132a15ec9478f8f042a4a5c8f342158af63f1c069923b0429126e034870307df30d42988c2e845b22ac06583c5007f16848fc8b3d0b5a00fa10ac6d10992000c10a855680af15ec03480571f3209644c8822b0382274c3688003161e2e447c28d3880af01a42bd822d251e191402b8fc701a609641ec89d30ae200a490b86d100062c3c69c83ef09a2126a2b8c5711d3508b603487030459155e3688003161e221469c44e389c60e7a02bc0691ed209644e985572476229402b449b8da2000c10a8b0f1a7230a408b8d8b0a8a126a02bc0570051155e3818c3500ae0fd415d85568ae344fc197857e8abf19ac3f145578aae1f1c36c8b0e80af16042af80571ef21f1c2ab455f9646159c22444c998d62fb46ba8b2c84b315ec03483f722524b0c05f422d9316319453e40bf8b2a466405f41cf870605dc6a4406980d2135c6108535185d06361fc88dc80d301a461a415589920c22081d0f3093d01a608184d300d1028e1e5825880d3305c03489d3039e166c2b840698206305c4c580690cba0f8c4e9855f031a0c7c051887917c101a64e985a7039e19f41f1865d1f2203b459e885d0bd6013415d80690b0216643e38f791eea2c3c36c8f5b10fe0ee40cf822d2302015412f801502aa0614358816c845b217411684d919ad169e0e784330b0216643e38f791eea36a458787191a71166e1958b908abf33bc7c880d315721e7458745578476121629f8a708207040c2cd434d81fa0052081c9d30206155c6258ad70b720f8c2b483cb0b0212142cc87c90e7a345c2238c6101a60d322abc10313a6305c19b85570b56160487592b10b75155e8868337031b169486f83cb1571040e2748705252e274c2af8103031a155c0e78571a1d62e420c6c5570b022e640c685a7188108ce323823305a906362b386490b961f2c38b8fd70d2a2c5c36d89b2820730dc2af8103031a073e2b2856718b106364e985710abe305c3829267066e16041f285990b861f440c6879704e2101c07e837f039d170e4e983ed0b02449c1e38bf88abf274c2af8d4688674a640c584331f7d16fe2988baa8b77159456741a9835200361be800c8b732ec456b85b187da15a468545ab90462a622d3c705252d0b5e06e864905ad16962b485671595166e44789d28b0f198c32a80268ae3274c4c5888e8aaf161c2b842159a720c8c61b40a3957e0c7c550406987f20aec1f0851b00d2085405181050aae3dfa034c1ab030a01a22c3c32b065e312a2b8cb99066e2ec22afc55f17a20cdc5f7455f863e0c8c62545598b06172a2a9c5710b3615822a5c04903d114863688d390005146e1f08fba8a0f03bc7e442b187320ac2276c2bb0d421a9c65a82e90b520942253c4a3094d13a62988c6689cb2b5c56a8f13154112c60c580fd194900262ba8008806b191440a4005800a00d2254c0050b4d0036002800c894f00143df44a3800a1c4a02bc057178d02260448152893b3624417449b822e053c39b87391ef21ed490c8056890b2fbc18f90de89031254819447f865643aa23ec2bb0db111de3ce90f5028e421223ac53317cd11ce1938db688c7045c1f7808706361d4a224cafb1e262cba21ec3f9233608640d580a2800f4a640038fbe886703b4172441f8af63e6220ec3ed06423db45ee424387ee1654121822b1efd106e19083e90a8d10662cc87d10f2e1afa20bcfed1cd10e8e381923a86db2c1c2e542818502009a181c6dd0005079605881e4853717a421b4005860616040028569083e107495f86e8850313c435d421d87d2348a002c005060501ee2c9809d043900160028531110100161b683a300f60014140841908364a647df818501de11542558eaa8503106420d801f25323efc755818508b203ba03dc29b003e106420d92991f7e4b0c0c28281256e032400a807b1d550a062c0841703da0a043e490ca85370f942bd841908363efc951844d0536105c2ac84f1143e3aaa14dc58103da0fcc14d8281033e20346538518886318141d3c4290c610dae2558256803f0f941b583a7003e09c207fc1b31f7e03be07780ff002910a62ee85db1679108622c864286db14fc1b644178a62224a1d1c5250a62251a1bac0c903c2344c021801486db14c442b436b80a646ac92c8b3c86b7164c19e435188b2440a00fc01f16790d363338f908687164c2d783f71f7e4a640038218867b15ec097821722c24b0c074809c831313cc0da818922490c5e94c8fbf01d24b0c1724005800a0c5c4a5856b12810ce60908a8c862f15942b3893c8243049c0908014842b0fe4051821486234a647df92c301de0b92181c0051231095e1f2857b229e09c40298257087e179459e400589ae))) (q (q (ReplayFast.packedGroup 6 0x110c3d387a91fde1cd40168067018a08f446d838b10060c040de855706d103161648e7905ce0d4c14a402d9d360d24164802d048e41ac73c8da5050a08d2033c3db05d20bb466e8247020e389c0628067023916ee1be82cb00c20f6c113914710ba0b9412385bb0aee03c46a786210cb626822ddc3db05ca217411e8247209a041c0668591002e19f429584cc8b57069c05c437d86fa0b2c23bc4cf13410df61be84d9059626821bec37d228e0b2c35682270b2e16ac03590710a6226dc14489f287170e84754838b12c10df631082cb86fa01841ed82cb0b76175c2b4847710ba0b9411e80d307da2b7c22745bb8b2e0b2c2eb856908ee0f2c38283ed0dd21c542dd46e980162c4a32dc301099116ee3748b2486fb0b2c2eb856908ee0f2c1be85f915e90df61be82cb0bae15a423b83cb0cb6350c2cb87050ad211dc3ca87b90e2a16ea165c2cb19de0b2c2eb83cb0dda0fb420284d3063e15a45e188710cbd1bb6165837d8bae1e4439e8d1709a614c461342cb86fa0b2a374c33721bd1b4e30385188597175c2cb87050da61f243e8873d0f2e345c165859700d613ba165c2cb14a91b4e2eb856921951ac62988a6e8baf175c269837c8baf1ac426c82270da614c42eb46e18a622a1c8bc8a9e8da71ac426c8597044e3f5c3698d4680d706c403546d3866e0c7c55246bb95a62f7454f45d7a172175c54346b58aee0512358c2271dd917e618f90fc8833160420c45e98ad211da230c4611d7d139617482ed0bd6129491044818b02278a222c3e30a9e13c437984810de90a462f0862e81030aec040406180c2134c03084d91342018426c82908847013482642918be60a4411384e507c6018432e8591004619f442e8f91009a413408383090042125466b819b099a11140f04291a0da018432e83e3044e13943e690b90bd2153c37b84f10d8e432c3e385830046421433e885d1f2204448d4804d08460c2405d845721560e7414844e580c21a6403084d90be601846778227004742e429d85810b321f2439e8023063e2f5c54e88731771008e86f802307962aa2222c50b0d69110e22290430886019c74485f91c4e47dc76844b389e2161a1e1c3c30966118449144b39d7211bc6cc43c39d563ab42348d9685df040424683e30cce3e8c2bb8fc3096610d417786c70786404a030c06106fb451c38a420da3620baa0d3c1f31ac1024e024805303c101868a386ad089a1ac411384ff012645b42798ebf00c20e6c0d3406ba2da13c42ae854f089a146422e820d0c263ebc36787e30c0a154409a80ad00d5024e22684ff035a3afc030839b1d521b743718ed7191e3b52030c45d038609b405b8da500c211143d78727012643bc016819b1c8d069e0f381e3015a066a035c06b005a070c2c884ff09ca471402980910d761b4c22287ab0f5e0df439381a70126057c6c246d39c9a3bcc3918dde8d77399472f902d1b191ad685c86b50a5e16042cc87c70f921cf44988b21162a345c54346b58b0216643e3893115062c041438b1a8d63165c1ce838f1a89106e1e5841a8d5b165c2774277929a012413b4491892203c400a45a38b4625e44b4817713891a6626c89a08d2f165c345cf6909dd19de2c1870889cb145427784f309c919ce0d981ad0c6918ee18f8337148d0e3e1c7863a8cb70cdc18f8afe8caf16e42c185990f8e3de48bc8531179d195622a84888c8305246ca438f871e0e14524463b94a20e245f94635869a3efa319c3470b6a42aa316c53113a116a62d48605087e1222310c5310a7e25a2248c4910029185e8238d2c8aa302d427984c50c850a3e1fc828e8923411c24840d18aa203422fec2bb0bf91836262851c81fb03f411f82ea8bfb0f846ae45f78fc6190a2f7c397047a027c950427d85760b9c120827c8bdb13c483945e58fa21e5c3c545578366155a2ebc5910b2e432c85e90850f8e19ac08889310ab635922eac5f3089a175a1a6c0ed0699120633186c685cb19747c8422785ca3da411385e50bda17bc80a84810ba917b67b485ed0bdf15942b38c268bdb17442f4c591126217522f2c22720d90d462c886432556144a113d2a30a360f8417285831ed217a42f285630aca159c1138207181203b40c283c7070a1afc00a86fd0f1e06cc3358f791eea20bc45081110d920d422f2c2e50a361792240c5910b0624c4211854f09e6116424045e98a363da483085e5a5323efc0c280ed002a06cc22c85d78b22190c2ad874f0bab1f1c86545d187c2153c2798227040e03f40cc45cd80ea1d0a172c5cd05ca1f322e6c2e50892164c0f785970af6358c27981b5042e131428e8c8f0b8b26545a68b3c8b8703e41dc92928b8315942b38b2085cb0b942e092a30a622c0a2e0cf690b721afc3ca87b90b7714c411d8b208b7314c458a45ab8a6225e22d3c1b32489168693f80b9084d166e9418fad07ea146c15d81ef25323efc696818503b249e407680150ae3116428c4557835a0052299c1ad030a078a272c1bd0911132600a81bd2539120600a80ed044d11260c4901501f202d40db809d208e1202172c51b02134ad41dc92b7036204d408482e52525096624d806907b2096432e90e109ca11247c8913506ca2172224c9d309361c5422480570b4a1322272c06904b2126c32e80570e2a16941ec89d314f20eec174823d157214cc614444980d2) (ReplayFast.packedGroup 6 0x4a0c15d8591091a0bbc2bb8b39034e0974248404b805a001c05380110b2e016409e83d52522164494182bb07ea089c696859b00961bac2b084c71e0a09a431981ad0c1901661ea9291014e4a0c15d83f5044e414c2138a170c1e473400784ed22da13ba025c2bb07aa108a008c02d000e3eb47eb804b07ea199c15d805907aa004202cc6671f8204041ea82bb05d219fc1fa81f300b21f5405c8681084e1ad493f4011878a326c008404b805a001c05380c5015e11347eb8fad07ea0aec1ea8d2d009613c42798c5f1fa2326c1b3866305ce46dc075811b1e0a09a428c404b8b22021c09e8fe50a3a1adc7d7804b1e09029e00080a7029b191445440c5800e00b40e086ac815f0f541fa82bb03de0f147eb8fad25320d7400840878b22414c21386811dfa42ec28e404b9fca184c28e40118b22055411386b702ce1b3c22b8514800f021c057804b09b2133c0a6802d12fa0a541ea800725460312003cd5b00221134003916d0a32153c2788c8f0d9e1bdc0ea92491ccd053605784cf09b2021c016897d059619cc062d0b90a620312043c0af09b2012c186928d010d001e0038d6f08c1021e05784cf009600b41ea8087081a0fdc14a84630905021e05784cf0b2200b420584ab010e086423183bc810f02bc255804b073e00b4205830d0222133c0038d310b76091c85c8e67090e16042cc87cb0e76021c069835305d61dec37380030dae21da043c14d029e021c19a831b148d12ae02583a4852b231c14a43bd8a7e0ef2186c0af005a16bc22682cb033e0c32062c0c51789118e2a285670aca400c2e0846314dd120e29f8a3908a714c47898a7a877b14c43e6871b14810e9629f908c86a7176c50241d588a6181428c40c9877e05b482340af805a012c0ea80af0b2e164425c870109de20742bb8101034e02d40644295852a1c6c5a14291808e0e5476d8251040b16b47d941d5805a1c0402581d50b22165c277848d040a1334305881d10d201c428c420589de14ac40e41d5809600b42d7864b0e02032606985910b2e18dc277848d020203c425684ab034e005422c83c30192356c48840c996c22d1c4738ae0815f3e5c4be80c080df182c28c404b815e012c938802c809701bc2c8802d07aa02bc20683f7077a0eec1dc8d2b009603248ad86eb0dce12e42b084f10b0e189c31c40c99f360044064905b0992358c26791a8809701bc165806f005a02bc1ea840d07760ee4695844d07ee067c02580b70619012e267864b03aa19cc0d68f590096066a0ead077023601de82f929880df00b4057807703aa49c401683d5081a0fdc2cb820500de0e947f441d5805a02bc93880770b2200b41ea80af081a0ef41dd83b90b2e34ac14881d506a6027c356848d0aee069c24843538b2202ec03a851909de182c7f941d5847e35ca03bc02d015e49c401683d5015e10341fb859706a600447cd807703aa0e9633384ee86a700b405783d5081a0eec1dc85971a560fdc1de829100e2354c05581ad09221ab2148c5910c9613bc25684af09ca3e8a102c291040a14621a8c4f10d9d08163e782b30c0a0812186c7cd06a2157c68642cb889a14648b6860b0fc50a467ea8290857f11540414291840a181c159420585660a4415541fb8292387a0ead04702c106e61578c871fcd02be0168701015d046e83b91a9037102be016840b07260e641ea820503f602bc25f8d310a2e004428c854f0aaa156c2ae8227099e1f3c15f90370b52046c3158241055d02be0fd8205099600b4205839307320f5426784b92172164c0f881970b0216643e387c91eea1cf405786e70dd6198c2b081d50c4e3a5c298858118661aec19182ca815f16ec057823f089a164c10c81b5203207c40b082eb057e034c02784890c4e18ac0ea802720e61abc36484f70df6420c35d41fb805a16bc10283990726132c0cb83d5099e42e40fd80af09060a8c82786e70f9a13dc38d8a9f05972f7c1438bba83f7192c3e680d30b061c6c2cc87c70f923de439e86e103fe07ec1d283cf041e072451b4205805a0e641c984cb032e102c2cb84ef059612fc18685bb1eee0d4c10291410fde46c425582ea86a70d4c71d45bb8b2208640da80b4861b164417742cb8b2e1644277848d005a0e4c1cc8d1b05963e8c17791bb257202ec341830c8597192c29f83530f9a034c44282ca899700b420f802d07260e6426586968a2f34c48b644cba5864a642e8905f22d90d4e29f835288473f0421182e885ff411c1e28227192a145a0dcc2ff0371118683c80112499110e15d83d524963f021c5c345004d0df62ae822686d3132c8d943538b2e0b2c19189ac84d73f541358518859729042978a3c852b2b747898ae683333e6c0088198850b0bb42f382e682ab16440aa83c4844f317c1e241d589e2317c655802682ab317c289851708b23f92062c5810b321f1c7bc91791e262caa035c38f073a3872033c4611d9100b603380c50e2a01ac1138fd7005a42e486587c71ef216e47c9819f0ba901ae016806b136200b44ef8227213a3c4a035c0c50e2a01aa083c531189101ae06286ad044e42e4016859720da01ac32b40c5a28e019e01684d90be5018633581d4805b16ec38a802d044e01841be85bb0cfa197415d83db22fe0ba466e86ab23520552016c06106fa16ec15d82f305960f6c1a4822709fe1ab422e844d1d7e)) (q (ReplayFast.packedGroup 6 0x6d6003825883230fac42040d787c6197437b40d1800e2692016c3df01361bca011c53f01ae06e401183eb0b0603442cb8a3f0ace10642cc9085217a120451b87c70fa2044433586c91ef21e5c107819f036e00b42708190805b165c01680f70b8a19740da41b7948e1c1441b899524ce289436181b681af13fc06881b9004614fc1f58583147e21144fb85670b3242143e387c90fa23de439e8797041e3d7422385c902be018c4a8803701ae0032011c0d100462bd20dcc0d100462f3457b83f30ace28ec2c085990f8e3de4107819f07e6159c3f086c9201a19ac33b81112206113429e8bca836f43742c340d18a7e03420dad09f04e1034606881b7004606e422985830b321f443cb8ac30e3606d4270895a8373284c2b385811e26166450c87d10f2e2b0c0da8a0a836f008c52f8a0f0ace3c4c38d8a6509c2258a0cec0e102e3057c00240238046053629f8a38804705c4011819c81a3159c2b28a6e8047001c01180d10ace0532068c58107d20344189899e82e3164c19e819d0a7e27ec27085690b0205c20cecbbf0a7e067452f8a2b0ace16042cc87c90e7a27844fe835b0046258a0cecc13033a06d6270802c833b159c7898c1a832325745128f8321d5062651289e113ed05c652d841b13f502ee04e82188113025c7ce406b8b26062403580f301d2048404e821680d7164c0c4808906720274090806a81130f740c882028047001c05d8b8900460c545df4023800e008c05d8b8902e2037411d87cb0e76294404484d9182105c660980bb800e0fb405d81671ee21e543dc90eb0476159429f8a6e82cf14fc5144023800e059c0a5802282cf001c021802380463a6a0a6c53f12cd052e0a58bd5065e2dc20a5c323062a2e72068c5470b320f243e88c8b12b502ee195831f16dd01ae7bf83bb01a24582021c33710fa0cac5bd40238046165c26c87048077094c028804d04e1008e0039147004600ec00b8d531eee0f7c021810b0d421a9c2fb8fd508b2047c05d8047115e2dba021c57b2586082480480ba8077008c003838f073a3a2c01d8f7719b236546f7814b16ad00ee1ce838f000e3a2c035803b021637bc0a38b568077001c1f2857b00760822011d1470b22001c011814d002e0f7c021813b0176011c022821907720dcc088819c829b451c354814c82ab1644910414d829a04ec1ce838f0046001c25f85190f9e05520a6c0230087164410b4023a28e001c0da8043022202d40118017018244bc02383df029a06746b4800302ce05c45ab419d810a0dfc5ab85f302a205c62f9853f1f05059e36d8e90829b1a7435182a90c4a18a42498372804706d402180b5026a451c1c7839d097e1aa40b889a104ee008c6084043836e451c2c88007029a005c06080bb225e011c02183df1efe0ee41bd83730dce1b14361829d115e031c08f8b73144a14dc5bb414d836e451c2c88007071e0e7435086a902ce13347fa8495013a05340858e8b1c3a37bc13b8ea317523a7a0b3c0071faa055608d89891d1505361f288aa827b419c0ce411b855a0acc02380ba818b0fd415d84210c860da450b40af87ea0aec1ea82e923860f12003c0070c59029e000814d076d02462b38f1280f33fc445c82e8809f10a43174007805a001c91d80070e2a00b400380c300f2484c0278ed11d360f5420983f707ce356c74482f701220444801867715e902467138147029237f46d2852b03b617da03cc0071d3600b41ea841307ee0f9c02780791da2356c74482f7012204447e28da504f2231c33b8adc8123389c0a381491bfa36942958f630bed01e6016800707aa104c1fb82c907fa030c74d804f1da202447138f9b072609b41dd80790d5a11742268d631d7e41e484382e7052e3a2203cc26d1da23a6c34284d91eee36940a58dfd097e416c75f80790ec63a22048c26d05f205246d282a9053a3b2474486890be20cec4f2408786a21462037c8c30be20bdc678405f83aa18c202ec55722d9016631f86030f89013e2618007005a030c027802d00b20e6434f8d28809f0164003802d00ba013c02f84bd0d36030c1ea82912209017e02e802d000e356c3358a791222021a027c059000e00b48458faf009e12f476d80c2809f419c2cb84bd09de122421f804f0c95017602c8007242600b202cc007005a0f5402c80c3014e0e7c02f913d1aa2017202fc059014e02446b580c109b212f4003802d0186017c023915500dd017e003802d07aa017a048c64b014e001c01683d50186024417183650de1024605380071ab602441d240a7815e1a7c016800700b2029c8d480af09b212f489881b90482031c2d7811b0a321abc87040af897a00b40038db10b22422c7d784450a25029e01680070186192c1ea82a300bf4144173405980b2107c0164059800e016430186830c7e499a02cd08b20ce00b4003866b00b2017c93382e3110e0f54271840f0506021e1f388c72019017e8459067000e00b41ea89950af6082c1dd840f119a1b1a02cd08b20ce00b40038059132a499c1718887055a0e4c363405980be422c8338d67132a016411e86c680b309c44ca90a50559012e08a8113094500460d3834c800f00b400380110096016494183f507aa021c782848f05762ce415d86651946097c1c580b8810f00b400380110096016494182bb07aa15dc59c8ca30b22131c2d54059884e) (ReplayFast.packedGroup 6 0x19340ce819086bb0d541ae8239976608e456c435d91de10742c48af311d22a221aacb7904722a8a1a9c2b506a60aaa044c2bb01110d4e30492f2830f061c0c7801486a315ec7c78343a4ce479c4ca433b85761ddc6708ce5011317bc044433986660c845a54325857a049218dc4db0c6d0c365c988e917910a2e61c8267172508961dd83b9072e34aa111c223044a1d0211cc23917a6099c5f8423991d2467462641b98632263a0c4c61b0d1902ee2c980ba82c73eb415d83f51a5a3efc961929902c60d742d0834c828b0fb43a2873d05163422004ca5909ba002209ec75f0471022e06e864903721db203cc32f248e1dd4740400994b2002403c83a3011604f453a8a07148e266432284df12d605143a88719132628620a2c0db0f6a29ec26b849f085629b209ec0790746266c4cc8703028a422c09e80590b7a3b2475f8e890c3a0d7a0a2c07907461c0c4318a3881171c0c8c1407993321914381814514ea28d40458a470572460c50383d104820c5403c41459332266c2f186690c7e1c0c045814510c628fa0a2c08b0e0626644cd85e30cd218fc8c1864509be042c1868e150ce228940c4895d0e960cbc38b814481171c0c91240098012296c0458a50837315142a4408b94aa28a404584df037203744b041b9865a0f241f684050f261c5c3248815028b346426b8a3c8117022c51584df14be258c19780dd0c92051426b8a5c828b34643fa87b50676127a045c14514aa137c04584df031a0fb40dc8a0b0c9220dc3c987171a32135c50841b994520fb432488370f1e1e4c7bc8f750e2e3e4c92888a11a32067c03486c918fa294a0a2c145145a280419684df0216349c4b3414589be042c04584df061a37b208dc56f088d022e196833712b50026004918e80f3137c4b5400994aa00248508a510236482c18d8a39011601e433883ed0c361a4c3f98f750dba1be2045c671080e1e4c38b86930c3601e626b8a528013137c03c808b12d6288c532833107da29d488b838d1a421e3c1d08a071ef23dd40049251143229fc7c988a1033e1b2463e8a7b04ae18dc536842b0c3e3cf2045ca5500f2137c1928a51074200240dc814514120ce430e84d70c6e2844060808b1ba5051600483a103720cdc1f68339080e1e3c7bc8f751f264944450819f00d21b2412b8a1b14ae187463e8637028a294a19cc38d143506e61f6895712b20e340dc861d0f1e3de47ba8f9324a222840cf80690d9231f431b896504ae25a40a2c42b1e7901e652d8a5109be0ce4850800905760f8c26b8079028a255c50883371d1a0a1422f804f06a23a3a0a2cf6701a605144b08337093a0d0c088804f224634521a1ce910db61b947b588a086732954192d0a10237135c08d42a78a2a14642788faf193d09f61b183c083a70f8c33185dd0ded046e08d827d09be0c6c192861b1d22074c301902a850b3a442358e8c84fb137c19c41d387c618bc8d0866304e9046e26f811b068505161f1835482370f8c15d8079028a046c8d48fd306a2450208dc3e305760b9c2da807906a2450406081d304fa0a9c151811a828b029c1f182bb00f215cc14291a91fa6450422d858d097a12d425f8561061213c47e685870dee19fc0a280730d8d0a161f182bb00f23e4417382850dce18bc1b084bd097e0d4c683436187860d4c060434394ba27fc4b2834311290d56331807286a708f41ce863886a31a0430a8b628687297419b8964867b13e471d433b8856298219cca3d12ca297410e89fe864b28ec1f68a3b12ba002c4fb431b863628ec31d895c86370c841918962861b0c3406e80db13e90c364aa80e312b50bbe06d8c0f1ebe21ca0bdc2b70db105c67c98171105d05e61f6800a82ef05dc555817b159105de0bb8179181102fe1fb80be85cb0b0400a40438086209a171c5810f2a1ee42e542d78d9a1202165c3ad06a902fe2bd92c3017e4a62159c08f00ad01de9618076811f1b4404742ad87920f2c54a42718a7e09c214ac3291b6d09c601186b084cf1924196826682530f241e3899c8047008c7eb812884cf0f246b683ab048104a629f81291419094e2d98c768253160c29f85670252094c14880070b3209c4003859707e640341f2857b1f7e08ac335826711550a4626d820e84a714fc129428d834e358a129c5590f8e008c3e4873d07ea1b6415d82c1051a4b0c2bd8f791f26067c046845904a60052146ca2913c227ea13cc17d02e6001213bc32b232104a629f812909c2001c2c185670b321f443cb8a2914a222ec4b042718fa21e5c3e4873d04e227844aa88bb13f909c64ad89f50bd228aa134c3ed106d0186348848b00c1099e0668d6484cb037454841298382008a091c1230252005212fc32516a1096687f8a9084a713cc2c881a7096a190a123c6490652497a121cce504ca19143318001193a32b404b8129236d031e0d38014805b16440aa90130ac200b406384570fc509064f080e31a95008e011853f0d610826226808c8047083c26c844d0ace16042cc87c7011a1f3426d800700460d0c29f8208811b3dd47bc85910e9e3e4c450855b0119089e2c1836c841f14fc29d927c841308242988a40841314c45018a7b11d228ba0fcc32f05ad052e0fc907c8087052c0a18042827b422c09e420386de0d820d6c7f1048503fe0d680fe83ab176c13341b9871a0a320dbc3e305c9)))) (q (q (q (ReplayFast.packedGroup 6 0x7c400082bb221204b41fc8081195a232c1828ce501ea025c307825d00fa161c147827d0ca5000601087f100d648e400081c319aa306465b80588043031c03583e3004200f415d8a7307ea090a01ec0c7004200f46d884e1015d00f60358021018e00040e1803d0e0202ba01ed23907c608f41c9821506f203d401e8341032900f61c98d2b07763dca010c0010386335403580c7007a038415d80f70002070c6aa82bb00423e7207bc0f70af626547ce820a807b00040e1803d07220e840708ea880b32aec42a8c30807b000403580c7247200f469e802181a6070c66a8020807b00040e1806b018e038491c904b19aa08f4136834905923a6c7548e79024e3ba4723803d046a1d643af8f870f42072472d9077087e3adc3cc8ec905520a7c02c8da51d1223ec76841278386335411e83e30de6158c093837b077e3e740698020824f05bc60c864d1575008660c8cbb00410386270870481931b5400140c7818e1fc45fd800100d6031c91c8abb01920fd415d8c2b162215bc36c901a819313845fd806b018e48e400087f115762f2461c8c2b162215bc945874d16d9031e60c8bfb00020e0c11781c3073a070c0cb817b1c7a226c5584021957620fc615400189c201ac07d8021001200040618395037500060108009000201ac7d4822507ee4a0c057cc3916222f240708b54800301ac06380f507c6008400480c905760fd494881311fb6285c00d84b7098200040b6864f015d000615d86450cc61bac8db8001204e34b2064cc3900d6008406387f101a648e45e48b112516203439e8bfb15760c3c61840c780d60f8c0108009024e008400480c700d6456c1cc82eb07c60bb426d8c570c6e03240958c390ce22f22064c3e3014a026420a81db0fda1bdc2a780c8825705742618ec2818f01ac32286630dd630e40048021179201ac26d87f1035e031c62b8b110ce24a2c347880f063a1c5c0c48b5e818f16441928399016205741a9812b097208fc063416d85764a441e04127a52204c40c8410da56e0c040904105820a153c2a68219042e0ee40938121021a05b2117d23900d506a6561856d07a21e3c3c88f790e7a20bc7c9844703fa018c06f80d50351077e3808832833b077c058824e82f7065c6828e3c80d713840358c38813716cc89d406b833a026c03587f1173501ae03587f1013501ae04d8fd7033a026c0bd823900d606ba0bdc09b045e05ec4be81ae82f705ec117c09b0fe20e740ce8a6318060e246a2409b972608bc04d8241250605ea120c09b045e4a8c1204239861a2b02117c09b045e0ce41ec929117f62d54194861d052a481c748422f813605ec1ec822f047215dc9378bfb052a2d5211cc3d904720d441298b54856f0b1c1708408845f026c0bd8399045e090626a8238845f02c401d92991f7e0aac139807d03cd05ee0e1802189aa008204dcb9316220ce419d824109aa00241a183f507b230ac55d864907a2278407187550e8a1d2c0bd8c350db202343b98329056e0efc161845705b22d5404d822f20ad0d0e1fa8e431f2a45bc86285b318ee2d541948d2486770fcc26a858918562f24324927a8483135452c824118562aec4f087550e8a30d476c808c84833efc06992c3253215ec52c83f3185619243aa8c351ac6417c618856b0b1216440d3848b06761bec36482da847308e4615417b87a219244f0824102f61d12129c329082e08c460586490c3a3a4c1298e908677489c4064339833a3062186cbd311d21354621419d861a067426a8c62861b0c340ce84d5174d0c6e32384a6861b0cb481f424987be41020d4c175035108e61868aba833b30e45c983fd092e00840e18cd50792192419683ed08021e4c38b823904ce067211cc3fd065a19241e48497004208e41fe81c319aa09241ad852d186909261f684010f261c5c19d423998722e4c1fe84970042070c66a83eb079220dc124878f186a0824535403b87ca15ec936803a835f1b447f18002824b049409780f5014a0572010c0211855064615d8f9105ce28840ae40e1a516203c38b86711f41008660c8009004230e40c880e119c23f5c179923902861c1455d808915ca1874199831b1e6504963fc9115077606ac0d78105012e0492070cce10672064491c83ed01c22d5411c8abb079610043c78f751792357c1af423986720fb457e8a890ce20f2c20087930e2e3e82070d239028603820c8c19116d62ecc1a18ad907da31b20c8c23903220d0c4778ce11fae0d541f684010f261c5c57986490677346426d8b1e832308e417981430686064469788ef06aa0bcc1f6814308021e4c38b808912360cea044c1ed01110d56199832d167d0d0e951828b8e0a0d0a010c00906aa0a2c0108fd7162100861f192390e0a2aec48a8020851730e438283511d360cb41458a9a814715bc05143558e0a3a6c61c8321179108e6382835d06a20d544778239083a16141afce5718690d76382835106b902261e583ed0b921e441d780888323099c59f88d503210cee5478333033b346426d8ac681c3162407083cb083a23ac5a58191871a0222070cd2f10522a8a044c589079615bc1f685c9089e0644326878f01c2057c7bc8005042100862b7802107960fb41bf844f1112034c14b8ffa804304c41798143033a0cec3bb83b9047a17bc04483730042061a0cec589079615bc1f6844f1c66) (ReplayFast.packedGroup 6 0xf2c2c18143025a2e8c46885cb0f8e1f2484282891ef21cf40908f5a825b160c496873d0f92172c5c6411b8162135485c80af01f20fac08d853118ba0e14464411b865a43d207cc3cb0b06001c08d8b810b961f1c3e487d1168a3de439e879701f23d6c0fe813125d9046e2c1811b0b3102be05790b9024904860fe827903fd04761e5856907d6160c87f832d0f1e1e444838f790e7a05d40bf8f5b042207fc00284cf11ed046e1e5856907d6001c3e387c90fa23de439e87971eb607f49768f71033e05bc1bf81e501f303e45c38333166503e6196825e815f1f443cb80ae8163005c09640af84b2463a052c19b03e643e2043d2b10ad2270c4e080e3255e046a00ec01303160dd400e4017802e0294057822b256e3efc1f2857b1156033494c8185258607c400385970b2a06b407c8fa7010e0a2c3538994815f0c4400b40a5862e005a01ec95318b1005e298811d016225f47eb8017014a1604143803d25622e5a01ec58107da16c401e8ba309a602ba058c0a50b0202c2052c53113a204847eb80a50fe2135460a8b8f178a46746134121956e02967eb801702f624b41e787450e7a3dd43c881390a3e060c95a83e703624adc201837f0b02498436488f103ce02940904183978e2b0c5c8417b9cae147c55c41398fe2147c72b8c1681bf1c1437986f50bc60552003c34901be001a092c5830b31037e03592a302663f5c096811d0a6204e406f85e90c5a139c61383eb13c2049446440df81be04762988ab681bf04e4179834900d6070c2988c3300c717a42b483eb0b060cb441b89070f1e1e447bc873d1eb6084425d806302be037c06a8183023a1cc439f4139827201ac9418ab2827314c42c1806b06da4a0c2f984cf187d02c6292853101624ac45d541338a622e3a096c531161903ee09981390259025e2c8848d0b55023e27f808e81230b9450b40878af63e9c59e4023810e1452003c5250046001c0ef817a804704ac0038023012e03ec0da8fa90776229c61b8091185103ee0c381b501f6121204bc12b0046025c0488c36830f14fc0488a7e812f005c095800700462c9c0bd809718c22e941ca83d325462b2c2d28186812f16fc274839507a6025c2b481878e36274c1e885690b0607b43388f37049a3434406833f033e1cf4737819c812f025c058417b8046262a04bd26b00ad01662988b2b1f422b8a011c00700b2025c24b81df0045025e09580590122463a02cc00700b2077c04b84d509b603420a6c5310a76315204bc059012e04ac951814d21721c6c78989ee829b025c02c812b254605342b48565213a35d4569414d8e3611da04bc0070256005c04b903d132205345928f13254615a4542414da29a039478985311655025e00b87cc800f001c04b84e100d1001e0a6812b012e001c2b3871b09c21a62003c14d031e04ac0bd8097030e138400340d18a6214ec62740078b0609c40e18007055a33444bb89eb01a220d40d4418f82f604ac0a6809720c21c6c27081898a62276a0aec531187d053600b812b012e05ec0ae818709c2001c0a64187a54609c20bdc4d3012d05b6578852f15d9059e2988af0829b41c4298814c81cb15a42b28a86812f025c07281670a6214ec26d8c5482cf04ac26a90b91e25057600b85b881cb0394951898a81cb4a8c0728270829b2bc447a8a86812f165c0348007012d04c60cf816f06fe0792096c18703d104ae2988bc4824b1d1436e8d7081c3164414640978086351a00bc097002e03840928bb712fa1482092cccf177d03860a6809781c21fc404b41058d720d1a070c09701c225f41ec83f7020a104a086c0db01b22e0204bc097002e2fca070c0f7012e0384086853f12bd04362c0853f144e4ac44fc40e1812e005c29f81ad1495025e00b809701c21fc472b8c4481c3025c00b80e107ee10444be81058a4a126a070c9cb01ee03842c092b11711038666792a31565031e0478068812f005c0638097002e14fc07080bf20c503862cb853f13fa258c2bd80e109a62994124864517c903861388080812f025c00b80c78a7e1fc481a40979316001c0b3857f0c41005e04b80171769025e00b8097018e038472b83170a4a2aba070c105002e0382082c4e1012d031e00b80c704e214fc2928a4e81c30f2c2c0841d17f9031e26a8096802f025c00b84d5018e395c29040c784e2031c2938474818f290428f8a42802f025c14880e1002e395c05840178796005c1488581083a395c36880f30005005e14884d5018e038472b8017024a2a42058c5250a622b3a00bc3c906262ae436681b9020a2a2c0588016818f031c36880030d9a30a48ce8125172104163688f3a81e71b3461b40e19f1e4a1407980e90209031e086818f021a06c405281e0812f025c06385311775031e04b89af012e03dc06392a30299031e0638531153d031e2d8858107da00f45bd84d310f22dd204bc0c7012e26fa063c097018e0ff403592c302120202063c0f7018e15a47b285311705031e2988aac812f03840638007012d031e1fe86990086031a070c0e101ef14940da40e180d6038495190b901ee049e29890b908fe2a5a07bcf65043a03d62988ba281c3134c18f80c787fa165c6a340af975e16c4569409787fa0206292806880d7262c02cc271099e083a01ec5690796449a010ce37039a360a000c06b01f601ac1f180c70042)) (q (ReplayFast.packedGroup 6 0x6c2588f69011e015c102843f083e4a647df8431030a03b41a681bd0ca903f600d808f00ae0e642d385330c69035614186bd169d02e60028b54812b023c02b801b1f7e4a640c2834d1a22107c345407f800a315c31b8ec4803701fc04a851b003603f405c80fd00fe023c02b80950366035207ec08f00ae01fc04a81b307c215d41038f6703de10cc917842109e202bc64782e104e901fe08c8005020e023c02b82bb07c204dc44785c50cba217433e83c101fa17ac02a86c70d6601fa083c117023210cc002888f09b2041c5948535163d045e0028c4717a6046494c81851f7e0d34047805708662c6408b800518de1b2429a8d111879046600289d4820f00143bb8105063e2272082c0051791040e0028c1881ff163c21e40d181a24a6207bc005035d037e1c2823101bd03d606e864905a90096002802481df00144f840e9800a311a072c005111d03467df83e50af607bc11640b3800a3f8a058c131132d02be8fc82dc801b1c040ef800c80fb133c031406b891a4162002c06b00fa03dc002409b865a267a04cc09913e60cac5d74099866e0cb44d3408b8dae000a043c591054d003653c92130776003200ed2b7021206c400e4083878e0e0419883fe80ff155c94a801480fb136c29d8531183d0176279805c80f30cdc4854063841e29aa02cc12b177900f60b58104802f07c42a8400d87c62182003cf451d950016099800700fe00140318531007a005c3808991038208ac5868e27022e04aa003c05900fe003403180051f7e034c003803b07ae14c445b807917d64a442398b6880f30014031807f1f7e003406988b70af60f5c01e8597065e0fcc24e85250222015c03c929100fa22ac8019193007d01f694c81851f7e03bc07f924480f3018c01e800500fe001c01d8fbf25320614006805907ae034c2928057065e127408883f30af6165c03c88ab052a033446391931ac901e67df80ef052a231c8658591091a11648904059801a018c298803d000e016411d8c09099e02c202cc52500ae1f1c10480b0801b018c0029299030a3efc003803b00fe14c400b8b03079a003457c82b916560cbc2c083f117ba19c4045880f16421de438b80ef05fa1a4c02c809f04aa1864158400d96562c0c7df80d307ae0bcc948800d00f2191459e92b900f901fe01e862c80fb0e9c7de4063802e00f4298806300fa160c9588ab680fb005c01e853100c625e42c1836d08ee27aa031c98701ca2a1c43892b280b71644011403f892a359201ec005007a001c1ec8701242636ec27585310162371c031403d800a001c02d803d01660f5c93581ef25324b0c7df825706a20614074815700fa0e640ec840b007e0f1415b812308a212240418609074d01f694c81851f7e055c12b803b0166079c03e807f09120aac1d3809b25722cf201ec14d000a016c935800700764a649618fbf007a06140ab8637013202bc0ec858101a2192463c85310a4a021c07a853b17b103d609180d58b22116415340b18a763012057c0e907ae41140f392770aae09fc7ab405b8a6202c402d80af0b060db42678c26815f14ec60f40638a762d6a02dc4db1dd900f67df929904e602641cc82ab056a0984027400d95f24a445714005807a2e24002803d001a005c0e1800720c217cc2dc845d0b06057429889db180216643e487cb0ede1cec38b805b09b2041a02dc0dd0c920cbc123806302a6053c119805b14d10016002803d001a311406a85f280c7040c2e5403d81ea02bc2c1856700c600f408c40f5807a003407a40af807a005c0b3403d8236160c0578567007a001c0318277137d046e01e80af002e001c08d82e30d7d046e2b3847f12fd03e616582d281bf0d5c1d490e4807b001401e800725323efc13980b107d604943c58459011a1e3a06ad2991f7e09cc04c92c301d2155c0c282571a2213ac264845509124154218829f057d02be05783eb007a003400380d50f161e3c046844d01a103562988c08815f003400b8b0a807b02bc0a180690656005c1e4800d000e03548c6851f007a302206ac5c108fd02be0578069001a2cdc16b40af8a4a003400280070b2e0a2c27580878a6214ec6284081891a0552006c4d5000a001c26983e5091a15e40f7859701be0202002c00d0ad2001400b8007010e2bac5bf85830b321f2439e892d172d021e0068005015e021c2c192b10311021e00280d4801b2acc002c017000e049c00285e9001a16c4577828715d1003609380050bd2005c2d884cf02d900160938569015e046c003800502422672002c0af000a046c2c181270ad2001c006806381f21662006c583010d0016269811b024e02bc4cf81c3000e018c002832d13ad00161f58583079615a40f58907080a00340be81730f1e1e447bc82230e7a3d6c1088005088d018e2c183cb13921074031852f0239046e057811a824f04b409380af12e504b62678eec8237005c83840d5802e16e2057c0af002e13542988b15157a2e5c1138c3e815f02c406a80ae8233001c5be40d5823604e4096400d879615a41f5858303da2b0c18981450f1e241c0ff8f791eea088c0be817301aa3d6c10886fb0a0a046400690d8827315a409041318702436a096c007024b14c45fb411b89a642e408d812181f2049208dc007154d03e61f585e4815f02c426a90b9015e03e408d8121175e14bc26d8ba08243) (ReplayFast.packedGroup 6 0x134c8c2410f81260652030c9e10e961c5c3db856f092e050c1978649100e018425040cf81b60992049c093019e043c088813f010a06a48b882ef0209043e04980850b26346c07240938126033e02e819c8127024c2be81028127002424b8005010a01741fe83831fae07040498127063e3e7a049c38323490216000811880bb00040f44059847a0ba43ef80cf208d008e08383ed234a041c1e5812900ba0c7c3a39020803f048c08d817f0322077c0a783c7030215b40e8401da54600aa004c1b1003a002400f80ab00b2014495b8d01027609ac2c984bf0a32008c30282ae803f007c95b81b10125016600e8009256a0ee495b81b103c24a4c02c401d89ae007a004c175003e007495b84d10012395c68081b112fa164c26e870d016a043c1ba8084821f043c022820c810b18dc4be92b702224ad41dd83b10362070c27f81e11a7e021464c837f05ce262414281511c12379c703818f89f206b20a8c15112e901e66128c1d156a01e44e64175803e25f426b80ef982214d460a40938ae6005a02cc0ab0169007e4be81030126340400f80ef00b2007c68086bf0f221cf4496818901de007e4be8e570126007c0d440ef87d20f2c049897d1cae041c20187910e7a063c0ba892d01dd063e1f483cb08061e4439e80e5043a134c02ec05d0ada063a049ce5703d100260d88093001101761e58d1703fa05ec0c0818e80134adc09a80b500ba0024478412d839a06cc0dd83190259074621285f8811320a404441c98ae6074a010c02103a207246c3420d8736079a105d25908723e2c01c41cf8796073a0ffcab5202e307a07cc8e50419017e3a587490ee61e1407c402d87ae15ec38086f50ca21bcc2f1805f132207bc0478fbf005a015a0aec323062a05720f9c001020f041c0f4c025023107961228280835b11ac3cc87bb0359002610290c6800b001400441df800a08a20d1c005034500a60028028839b001411041c1800a32da0dec005146506ee00289ba837300145bc41b5800a29120d9c00513b906be00289ec835b00142a141a9800a2aea0cec00517f506560028c2a83230014629418f800a316a0c5c005186106260028be8830f00145884183800a310a0bfc005187905f60028b8482f700146054175800a271a0b9c005180505be0028a5882db0014540416b800a2e4a0b3c005174d05760028bb282af00145d64155800a2b020a7c005158d05360028acc828b00145584139800a2b42099c00512f504c60028a8e825b00144cb4129800a2f8a093c005154504960028bd2824700144f3411b800a2f6a08bc3d1070d04260498438816308147da408b811602c2066c65919bd03268d48868815f15d47c7802a8137370416682cf1c0102660028d951c9e079c0e68008800300140004087800a137c000405f800a1374000403b9e321b7479c402b811e015c9618109003e134400f9299007607740eb802b07ca3efc2ba808f00ae07bc2c5801b2586403c2b084f1045622ac06580af010e143c027c303234500ee047805703de007c2c5857500363efc961900f0ac213c426e83e5007610a43638275095e16cc26b804e8077017c066801f1f7e15d41f2801b011e015c04d8275095e162c26e85b30c8a00ec1bf81ef2586403c2b084f10d9e03244f48535013103268c780c912661ff2064c695019202c202fc05f019a007c7df857507ca006c0478057013609d4257858b09ba16cc32281ef2586403c2b084f101a61b3c8c7811718220cbc59d4117982234643fa87b5016230543608d0f17fd017e066801f09ba0f9404d82750036191401d837f022e04a41f6805f08021e4c38b89cd1a32463a08bc9d90a6a276a058c0b11d89026e00f9299007607647df8575011e015c0f7858b00364b0c807856109e24ae408b86cf004612fc04d812a822f03344e6853513a1033626b801e8137000c14986db0292366a02fc09b13ad00ee00f83e51f7e15d4047805703de162c00d92c3201e15842788a1f03ce0494286850b07862fd48d1402b811e015c94c81d7024610a401586a3022e2cf2015c42900be046a00fc01f0036023c02b81ef0af63efc214802b0076265495c91bb019a013a01dc01f00762cf435187048077007c01592b90d52013a015c01f08520f942bd808f00ae00ec4ca92b9237600aa01dc08f00ae007c21487050d46188c2048b3d004e13c43579072803f00ec00f801b0206048408c80ed05090336871802da1a608ac066802c805700ac2f686c68077023c02b92991f7e049c01d412b9d2202c636d80028077006c01d808f00ae049405b80c5016203f473541259f7e4b0c94c8185099203342bd81ef03ce3fdc092412783ba1134092c36b091102c6058811d1d1502c600289c7016226aa091c429132a0f942bd808f00ae07bc95c91bb00560b6c0aa4121800a308a08ec0051979046e0278fb50da5045e36384f10d5e440202fc0b700bd041e002877681fb00145cd8b59180503b60028d4c812b02540028cb881ab00145cd881313b903160028660812b00144ee89ab062626ea03fc005187a279c18f8bda8037006c258808f00ae0f8403f82bb07ea4a441be844301da155c062407f8036023c02b8193000a041c07e8095003612c4047805707c207bc20f92991f7e10c46478d5b040a49e459e899500fe094417083c508160352083c0fd012a))) (q (q (ReplayFast.packedGroup 6 0x5940b4800f83c2003a033c33d1d19018603e857303d1017e154915880ab002c0338eb6809b1b344e9404b8856002a015cfc700550036342800c806b1344002403380663d4436d8f5480671b7c36b8f52805b25c40678aaa804304344584011819e2b2406c8ba2801f0084002400b8242137c0058c11114a0482005c9cd02420ff40198b8b2456309419b83ed0016101c3c78f7524a2308401a8c1d1a422ad4016801103de16342b9844901360a342e884c5098e003a01ac4d10241002e09083ed139a00cc5c5922b184a0ff46f1802d156a002c2688c1c806727341958e9b139a04841fe86ff184a09a43c8873d0066378c0168ab510ca307a019c03300230044584403382420fb437f8c2504d21e3c7ba925118421e4439e800914a607fc4e6832b02420ff40c68bc11f7e3a2c069839d006a4312016c0af0241004609084d1183a1624482812107da0ff426e84df184a273419b800b156a02bc529801117163dc41e4864901ba1e3c3c887931efa3de47ba876f0f061ed439d87171f26228407a81f9093e31fc0a991110342173c1d68041038a072c36a804b06b204f2008c12109be27341f684dd184a30740058ab50ae600b409084df139a0ff40578a5309ba309419b858d0eaa2084610878f011a12d422c8010805b048401684df139a0fb46128c1d00162ad41f29204805b13740904025804a000400b402580024a8c00d4017802e06a40c38119001a1a146ba80e5020a0fd401683ef004a00cc0ca40258d0a00940ce83cf01b6197c030874508fa05aa019c4cf024214d40c5402d8a46062a011c3331d21007e0e18e1d1c3e38840ee818f1c2d0036040816f010a45c400f8023005a0034042814322e2007c0118025005a006c32e83e3018a00cc09681b710ba0aec06991a9069601341e0904d0122035c1f385630206113c19881308067007c01980b880a300240344033803e45c40428023004a03140a1802d0036197402882eb006619ec1cd8f151e1e12640ca4051818a19741f191a90696014442e82e904c60af45b3839b1b550146062867b009a46040cd839b1c923c3c78c84fd031500ce1cd8e04805b00940a180b9005a00ac0498033021601440b58dff22a6481c1258e02805b05ac016814301720c9c041403382f6017c0be4023803e45c44c88085004a03141cd802301720cc474540239322040a00fd17109a602140a19171016a0e5c1cc802b00f6007c33e8055010606dc1a580d4803f45c404280b500f60e640a183970056020c05a8399010a050c1cb802b22e2197401180cd05d608fc15182a50c96136425f843b0786007a011c085028645c405383e30592027405a839907f601ec1cb802b01ee16448d4834b20b601fc6c984d900463a440198ff11d1a11bc09040339d22364c1368e69055e00cc7ea8e8e80ff0e5c06f407b8732050c1cb802b013201fc8d4834b01aa01ea06fc1db01560bfa06ac65d07c619f442e82bb052e0584184407b8732050c1cb802b06fe043c03d8103063e469409340238732050c1cb802b053e1a7c081811f004501fe32e8399028606dc17582a3054a192c26c84bf00fe03e41e140998732026205ac08522e249c405a40518286014205ac143020e009401580b501aa3a2c081831f0045035674581430cfa21740db823f209a0c2470e82990c81008e01281430046049a05ac143021601446f7409d810a050c04e8009018d02761ec8b648137164c03b8216802f005c07b409981da040a049c11d01a9020e0858ded00a3033c0288166810345c40c5853709b2048203ec573000101e604d837680bf01e40a1802b00be05cc03e814480bf020c0a1802b00f2017c03e80808107050c015807900be01f409883cd01061dc43b787850f22037a041c143005601e402f807d026208c419583cd01ba0b4c1d580830f221e0c3fb80818d8204e203ec56f195d017e1648143005601e406e80fd01aa05542b7805f030203a202fc3cd00be080203cc143020d014602881af01c604ca028c0dd01b20532019c5f508d2402c01981a4803317ec87b400f801e005c03e84d7042604bc08883f70762002426880050c8613742a78207003214e403c8c3a80331504002400f802e01f426b82130032003c1fb83f909a2011402980510a3209ac26e808101620f0a040c01709ba146400480050162408c87680988033020400b8593099a125400c40818b2602d400b85730972069a03ec0810012005c26887f91fae0ed41d981f113260f7c1f28d2d09ba010c03e4081802e47cc85b809d002e137426884df026a024c08884d70012020400240bb886e23947c0409d9326005a049c57505e222aa040c54100f2304203ec10b032e00141c7839d1c9238142d180cf02ed01ee1f683f10249005e00b80bf010a039426c800900c5005e0d48093032a02ec03e83f700ba07c42bb8fa30cce02042f582eb020203c404e801700f502ee04980851fae02ec08784d301c9043e0c1831f025102ee0048fd700fa024c02e810f01a602ec08d817a8177002408080f1017602740cb85c2823700140c181c1039d043e049819500fa01740f8848d07c615dc7d18667099e3f0c1058435010101f6042800900fa0364087407d801201f4087c1bd0a72055a03ec0850286043c197807d021637b203ec00900f9043e004810f000a134c0b6410f821e) (ReplayFast.packedGroup 6 0x1fa400382a100163752003cf0700723d2425e84c300ed00062ee85db0002006410280068003176c2ee86290096000426f84d100fe10a413a81c90e06042c01d802100ce018c02186e31c15019e268803b09be008408585df0bba18ac3718e13001635ea031c2a100c500ee31485dd0bc2137c1da83b10bbe18ac01d806700863f7c03940679cd20d3c6e6800b1e4500ee31485dd0bc20064150820500c6010c734834f0075018e1da83b100ce0c1a000c5db0bba18a431580008097176c2ee86290c56012c000c70507b20002025c04b09a2137c00c85e10bbe176c2ee86290c5610a413a88a50392042c03583b50762134426f82a100f22e340318f0f0d0e010c79f80678986031a031c4990152381418280428097023c314862b003217842ef85dd04da01ac150917109a230b474e804b0932026c05480631cfa387404682f51d3e12f41848bea80c7171c73480671e323bdc71584bd00c63c5a054c4bf02960234707408f8dc618a431585dd0bbe3acc8b884d1185a012c61940779e863c1c7788d371c6501ce047800b01263aaa035cd9500163a72033cf0f011a3c42017c21b04e900662ed82a9005e01cc00c806702923672033c01900e6019c017829f0bb612f403582f905ea3c2a035c067097e0a7c25e830900d618ac03b8087009626da03bc07709a2137c4da407782321354094401980d618ac005806700e601ac017829f055217841368d8f1b22433c3ac8f87003212f46cf407380ce12fc1548d7d0c56002c035c067097e00bc2ef806b03f601ac033802f053e17842ef85db1d5e39b473f82cd085e12f4758406b8552177c6cb406780d6177c0338eaa80d7177c03382a91b2e18ac04940678c56002c017829f055217842ed85ad04da01ac6d68db91bb2019c867406b8c560232033c7591f0e1fa401c8ddb098636044f285ff1f5e377201cc6870c7a0bdc2fd86748003000401c84ee805f1784315802e805b02a46cd4027820a009c59e802d07ea017459e8c8f22e215ec0f78119253203446b1807702ca05ac197806b0166068c730402d87ea01741598f952532323c06881d9030a15c42834027801a050402e801b004e06d429c8188804f499c59e83e503de19fc15d805d07ea00b403386b300e603ac47c8026806b00d40b740c9812602346e140c78762430a062cde1018a375a054c0c51b2d02566f080911bbd023e6cc808d1b2d022600186d70dba3a92036c32f02d5019e1f186e7078101861cb801080af080c0cd404180ae050c004806900ae13fc0204057932600947eb8143012a0fdc400917102ba0cbc0dc4053803e014c2a540418286031a017ce69005e010413682a9053e0184033809300163cb402b8efb1e3a17fc8d68f2f0dce3ca46f985d304b5019e05a8db51b8a373c05486d71b8637446e691ad1af2019c3738dc880cf18040368d41046d018604c8e6903aa01846da8dc51b9201b4300808d1b8646b46bc844b046d0186302809300163c740df86a91e5d010604e86370082004406084e700090106020809322b23cba02bcf2b0dae3cb2017c02f0c6e42a402b8041001645647934057802213840604041a2b23742017c6071cd209b4154829f005e36d402b8dc30082176425f8d7f00c218bc2ed85dd1b92373403184bd1b95018e10f85fb003218f43b2876b09524542030c2a90d52374202bd0a3235a12fc33c86a51af235fc6e58dc9046e3e2400c402f853e09b40058057005e018477c402f84da0a7c02b800b0c0e0274734821f00c212fc3548e2d0c5e176c0318e07097a00ba031c6070d52468479186d71e4a18bc2ed8f1f0b5a12fc699829f016a027404c8067000a018c53b84a50a12154a033ce2d04da0e5c7d78f21061217ec00c82fb0c7a1dac2548bba80c31aa48514057801602747348f271e06428c8d684bf0cf21a947068e31005f00bc38f871d1fde3e1c11b80191e69011e2ba808f246e015a011c0652221004e32480650d29004600888a50199004606684dd019a076c06a8011223e033c0098cf880230354023801103ba0184720806100ce2c54595802315c5019e27d84f91d8a38fc7564047890e18da008c0d50022033426891568023004406b80d50c6d004600880d5019a076c26f801f20fe000c03480810a0a0314728401f81b63ae40468eac802302240a181c303ba13fc06b80d50c6e0334268915701be162c023837f0ae6032407180db08ae332c25a84bf0ac2007c27880e5002237940c78df08023051c033801081cb161c17540e3828603247208ead1bea13e404680111d72115c66584b505d612cc2b0408983ba033406a84d122ae035c31b804706fe137c4eb80651c823ab427c897913b602244f540df999a33ec0c78cfe81bb3adc0628ec881b702440628eaa81af137406640d589ae0332040c5051ca90186040806515cd011e06680af03ba056c84b401383ba076c066858f0432447c004804700260ec41dc81f107360dec361806109ea0b42067c159223d0336000801703ba4a62005c46d00150316235800a816b14d4005409d8a82002a04dc42d00150266294800a8127119c005409188ca002a046c45f0015020e238800a8103187c00540658c36002a015cc890055017e243805e8033019400c407f80c236ba03ec1ef02c500a60148118805b0aec1ea83f507890086010802c80f7)) (q (ReplayFast.packedGroup 6 0x1a024c08700d1011e6908006808b4694003403f9ef6001a01ecd17000d00de32f80068067044c003402f822a001a016c0d9000d00a619580068043054c003401f8076306a00ec03b1729006e197800680330cdc0034017807630b2001c19f004100060438069000212e425a8cc70086007c01e8016800301740f88561000213d40d5800300f5000602e803b007e00040f885ad0b6a404c21b801b005e12fc00f400b80e60064005400780ba01b404380071395003e012809c800f021c4e88047010e001c1fe8051010e148c4e84007809a021c01d805d13ae009c4e78267133e0f8c014800f000e00fc01280011f21003e01d808713ae003c19089ae801f021c00783cb03d60ff40168027139e028c202878f0f221cf4549801d010e00ec7ba8f7913ae088c01b401d810e2602007c03b010e0ff400e89d712da25bc1908671004a019413d40078076021c01380d313ae273c024800f07da0134051883f06660c841bf8087130226bc4c680070089003e026803b010e0fac01383fd003a042c024834b2352034c4eb89cf0ade028c41f844706660dfc3a28f791eea263401986451f26498c0cf8069004a003a024c087004e034c4e7804b07d60134024883e809b021c1fe801d12e5012e04380d307fa007401389cf07da013441f804b12d901360438049870a26fa023c0270a72001201bd28b006d011607d806a808700a405d403980f2304a006c087001a011a019c3db00b100b61f9808707da260a007c685001e01fc03280011d81008600181e6803300ec23d802c802b021c4e88c151866309c0bc8ab6801f00cc0218087002a003c72d81c30182008400c829d038603041368055097a01d48988ec91d123a6c73c8ed100de37f2010c1c30086021c00a800f004201142e680548043008472d4033801e000c01a40219d52071c723401980320a8c0604015801e012400a400f808600cc00780950106024c7a6400f801e0082019c043004200e40194043808600ec0438e5b0a0601fc03c8068808700ec043809100fe01e403480b10099004600c80111ff900660ed80028023021c03c803d00d2009c0088441090e006201ec4870131000e012803d0882004483f808700ea3ec403c80690006020401d806501e500f601d803d0162021c03c85190a0201a201ec0270212007a00cc0191d1d00e6013829a801f009c86b9011001d00b6303801a8043018c062400180760084000809d00090006472801f00022394005400191ca1b9c220800120fe022a010c01b0c0e1fbc010805f00e5008637385db1f6a0222005c021001600b2010c0830059002e0058eac8023000400880b70156005601384388003000400880b7013e021c0278015007200f4308851103c6009c01d84b500c20a740108c8f00ce3a5c02180a700a500f60338087002a00e404f80ab00ae018414e8b9f007a1574279803b001200841fd8617008604aa02bc0b70156078c2ab81f50a16019c25a805280730e6406189a903c600ac7fc401580ee0024055806700b6156c2a78087003a029401f850909e61574043801d0156027c00a81d703ba02dc25e802708ae12fc02b802105820c2c14c82df0071015e64683fb06e20794162805680b7027c0558067096a016c00a8029034d016e05b8067096a07d4029c07d01b9013e0008011016e007a000c03b002202dc000862f0c0e02c415480030dba3a7a008c011011a01c403a80a100b6007a008c011011e01140f180ad00a6144402780918c0e00ec00d4053815a014c01d863680a700440568052811f021c01280bc811b023c043808d00223a7a047c26f010e02343728eb8811b012403a84790179016e28c860500b500e666b826b0072200a042c3cb192100de01b817080ff006c05886d28073042c0658f6e801b00e4006407d8b6e0032017c02f0019001e003800c808f011c0064079914a003203bc193001901b6073800c80d7466c00640678b16003202ec58d001900fe2cf800c8057167400640298ae60032013c4d10019009626b800c804312f45b1401b8c6e00043174017802e032478e40178192002c6e2400d810a00340a180290e0a005c0a1802500421c0c02e801b00f9008601081430af60f5c65892c3004a025c03540258e061c048b88143017e00ac3738025004d00ae38180bf028600841eb857b0dee00ac0a180210af60f5c7df84af196100ae94c805d00360662010c1430e061c0405f8021004e45c41798b3d0ce20c8c74a805d20ce3562012cd75030d0086381805d0e0215ec0a180210566009401584af07ae16cc45580d1007e0fd4837402180ce1c0c1648021017e01b429c8b0c80db1c0c380917100ce0b24010866300ee19140a18d7500da09b43aa861d09363a4434a863704121fca03bc7030e0245c419a832300db1c0c1eb810507ea04dc8298427057603ac1a280b90bfa097400a40678e061c048b8806d0e0601740a1816f00d6019c03b870300ba1c04745840b01a101de1c4819c80d71c0c07b4067891a1c0c02e857b01c1018e041800b1e95012e004804a809b39942828f4e80971b4402680028077137400640398e0602ba010c0050cce06f200cc093012202346c98e91130a3a32003c0ab01fd000600080190186000400381f30bb6177489c40078c56000400c85e10bbe176c7a08f471e363bc413690cf0eb2) (q (ReplayFast.packedGroup 3 0xe001800d000b003c01a40038006009405a8ab68007000c012802700f20014003801900520072003cb890036007a002c00500722e241e880370e961c5c009801e800b0fcc0f683cb000a02140118f791eea088c3c88793002e2e344178f932512228439e873b0e2e00b40258033005e057c336866f0d96008400380310635000e01380790006009407740058e8a1e3c01e803f002d000e002800b06fe004401e80030e89004600b803f0f1e000e7bc80031f25002e00283e307d6011400b8019004a010c008800a800b0fac1fe81f7000a3ffc00a402387da011a00ac03b0029001e011800680830104003404b822e) (ReplayFast.packedGroup 1 0x800300120012000c003000e01e40028027001600ac0128000801701e43688c0d0091001e00280410007009400180b51619)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30806 : (runProg 6 (evenMask 217) (s30806,get4 s30806 0) p30806).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1413 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4473 := (m.poolC true [26, 35] [16] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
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
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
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
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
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
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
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
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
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
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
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
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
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
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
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
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h16 h27 h44 h60 h63 h64 h80 h88 h91 h103 h104 h106 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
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
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s30806 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3861,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z696,Z4912,Z696,Z696⟩,⟨(R Z1628 u64 64),(R Z5601 u106 106),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u49 Z2591 49),Z6948,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z130 65),(R Z4163 u106 106),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z999,Z5047,Z999,Z999⟩,⟨(R u104 Z1856 104),Z5994,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u103 Z2832 103),(R (R Z7417 u16 16) u80 80),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z292,Z4454,Z292,Z292⟩,⟨Z1186,Z5237,Z1186,Z1186⟩,⟨(R u44 Z2197 44),(R (R Z6330 u16 16) u80 80),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u126 Z3305 126),(R Z7576 u88 88),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z478,(R (R Z4772 u27 27) u91 91),Z478,Z478⟩,⟨Z1424,Z5434,Z1424,Z1424⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6739,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3992,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4947,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5666 u27 27) u91 91),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2651,(R (R Z7076 u16 16) u80 80),Z2651,Z2651⟩⟩,⟨⟨Z176,(R (R Z4265 u27 27) u91 91),Z176,Z176⟩,⟨Z1025,Z5109,Z1025,Z1025⟩,⟨(R Z1948 u40 40),Z6066,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u104 Z2874 104),(R (R Z7438 u16 16) u80 80),(R u104 Z2874 104),(R u104 Z2874 104)⟩⟩,⟨⟨Z328,Z4515,Z328,Z328⟩,⟨Z1210,(R Z5278 u106 106),Z1210,Z1210⟩,⟨(R u44 Z2244 44),Z6406,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z3353,(R Z7648 u88 88),Z3353,Z3353⟩⟩,⟨⟨Z513,Z4802,Z513,Z513⟩,⟨(R (R Z1464 u91 91) u124 124),Z5469,(R (R Z1464 u91 91) u124 124),(R (R Z1464 u91 91) u124 124)⟩,⟨(R u49 Z2490 49),(R (R Z6790 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4060,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z922,(R Z4972 u106 106),Z922,Z922⟩,⟨Z1765,Z5719,Z1765,Z1765⟩,⟨(R u113 Z2714 113),(R (R Z7196 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z192,Z4318,Z192,Z192⟩,⟨(R u93 Z1082 93),Z5143,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u104 (R u103 Z2011 103) 104),Z6146,(R u104 (R u103 Z2011 103) 104),(R u104 (R u103 Z2011 103) 104)⟩,⟨(R u60 Z2962 60),(R (R Z7474 u16 16) u80 80),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z347,Z4603,Z347,Z347⟩,⟨(R u93 Z1286 93),Z5323,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u60 (R u44 Z2262 44) 60),Z6498,(R u60 (R u44 Z2262 44) 60),(R u60 (R u44 Z2262 44) 60)⟩,⟨Z3427,(R Z7696 u64 64),Z3427,Z3427⟩⟩,⟨⟨(R Z564 u91 91),Z4827,(R Z564 u91 91),(R Z564 u91 91)⟩,⟨(R u93 Z1494 93),(R (R Z5522 u27 27) u91 91),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2518 113),(R Z6818 u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4128,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z972,(R Z5005 u106 106),Z972,Z972⟩,⟨Z1821,Z5803,Z1821,Z1821⟩,⟨(R u126 Z2777 126),(R Z7341 u88 88),(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨Z265,Z4378,Z265,Z265⟩,⟨Z1131,Z5198,Z1131,Z1131⟩,⟨(R u104 (R u103 Z2066 103) 104),(R (R Z6234 u16 16) u80 80),(R u104 (R u103 Z2066 103) 104),(R u104 (R u103 Z2066 103) 104)⟩,⟨(R u60 Z3067 60),(R Z7500 u64 64),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4739 u27 27) u91 91),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1341,Z5378,Z1341,Z1341⟩,⟨(R (R u109 Z2328 109) u125 125),Z6654,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,Z3496⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4859,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u93 Z1534 93),Z5553,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2552 113),(R Z6873 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3880,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z721 u80 80),Z4921,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R (R Z1632 u16 16) u64 64),(R Z5618 u106 106),(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u113 Z2605 113),(R Z6976 u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z159,Z4198,Z159,Z159⟩,⟨Z1003,Z5068,Z1003,Z1003⟩,⟨(R Z1868 u108 108),Z6018,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2847,(R (R (R Z7422 u16 16) u64 64) u80 80),Z2847,Z2847⟩⟩,⟨⟨Z296,(R (R Z4475 u27 27) u91 91),Z296,Z296⟩,⟨(R Z1197 u88 88),(R (R Z5248 u27 27) u91 91),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2229,Z6350,Z2229,Z2229⟩,⟨Z3318,(R Z7622 u64 64),Z3318,Z3318⟩⟩,⟨⟨Z491,Z4784,Z491,Z491⟩,⟨(R u60 Z1429 60),(R (R Z5443 u27 27) u91 91),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z6766,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4002 u27 27) u91 91),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4954 u27 27) u91 91),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1712,(R (R Z5674 u27 27) u91 91),Z1712,Z1712⟩,⟨Z2667,(R Z7106 u64 64),Z2667,Z2667⟩⟩,⟨⟨Z180,Z4276,Z180,Z180⟩,⟨Z1035,Z5117,Z1035,Z1035⟩,⟨(R u104 Z1962 104),Z6090,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u104 Z2883 104),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u104 Z2883 104),(R u104 Z2883 104)⟩⟩,⟨⟨Z332,(R Z4527 u106 106),Z332,Z332⟩,⟨Z1214,(R Z5293 u106 106),Z1214,Z1214⟩,⟨(R u60 (R u44 Z2250 44) 60),Z6430,(R u60 (R u44 Z2250 44) 60),(R u60 (R u44 Z2250 44) 60)⟩,⟨Z3372,(R Z7655 u88 88),Z3372,Z3372⟩⟩,⟨⟨(R Z536 u27 27),Z4807,(R Z536 u27 27),(R Z536 u27 27)⟩,⟨(R u29 Z1473 29),Z5477,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u113 Z2506 113),(R Z6794 u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4070,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z927,(R (R Z4979 u27 27) u91 91),Z927,Z927⟩,⟨Z1789,(R Z5734 u106 106),Z1789,Z1789⟩,⟨Z2750,(R Z7227 u88 88),Z2750,Z2750⟩⟩,⟨⟨(R u65 Z221 65),Z4332,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1095,(R Z5158 u106 106),Z1095,Z1095⟩,⟨(R u103 Z2021 103),Z6162,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2999,(R (R (R Z7478 u16 16) u64 64) u80 80),Z2999,Z2999⟩⟩,⟨⟨Z359,(R Z4654 u106 106),Z359,Z359⟩,⟨Z1307,(R Z5333 u106 106),Z1307,Z1307⟩,⟨(R u45 Z2303 45),Z6546,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3454,(R Z7729 u64 64),Z3454,Z3454⟩⟩,⟨⟨(R u44 Z569 44),Z4834,(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R u29 Z1502 29),(R (R Z5527 u27 27) u91 91),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2523 49),(R Z6824 u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4136,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z986 u91 91),Z5015,(R Z986 u91 91),(R Z986 u91 91)⟩,⟨Z1828,(R Z5843 u106 106),Z1828,Z1828⟩,⟨Z2783,(R (R (R Z7399 u16 16) u80 80) u88 88),Z2783,Z2783⟩⟩,⟨⟨Z275,Z4388,Z275,Z275⟩,⟨(R Z1143 u88 88),Z5209,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u104 Z2074 104),Z6254,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u126 Z3196 126),(R Z7510 u88 88),(R u126 Z3196 126),(R u126 Z3196 126)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4744 u106 106),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1347,(R Z5399 u106 106),Z1347,Z1347⟩,⟨(R u45 Z2333 45),(R Z6670 u64 64),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3505⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z4864,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u29 Z1555 29),(R Z5567 u106 106),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2556 113),(R (R Z6932 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3818⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3885,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z748 u16 16),Z4927,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1655 u80 80),(R (R Z5653 u27 27) u91 91),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2615 113),Z6987,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z164,(R Z4226 u106 106),Z164,Z164⟩,⟨Z1007,(R (R Z5090 u27 27) u91 91),Z1007,Z1007⟩,⟨(R u109 Z1906 109),Z6034,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R (R Z2864 u40 40) u64 64),(R (R (R Z7428 u16 16) u80 80) u88 88),(R (R Z2864 u40 40) u64 64),(R (R Z2864 u40 40) u64 64)⟩⟩,⟨⟨Z300,(R (R (R Z4488 u27 27) u91 91) u106 106),Z300,Z300⟩,⟨Z1202,(R (R Z5253 u27 27) u91 91),Z1202,Z1202⟩,⟨Z2235,Z6366,Z2235,Z2235⟩,⟨Z3323,(R Z7634 u88 88),Z3323,Z3323⟩⟩,⟨⟨Z502,Z4789,Z502,Z502⟩,⟨(R u60 Z1433 60),(R (R Z5448 u27 27) u91 91),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z6780 u16 16) u80 80),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4011,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z894,Z4960,Z894,Z894⟩,⟨Z1736,(R (R (R Z5688 u27 27) u91 91) u106 106),Z1736,Z1736⟩,⟨(R Z2676 u124 124),(R (R Z7117 u64 64) u88 88),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨Z184,(R Z4288 u106 106),Z184,Z184⟩,⟨Z1039,Z5122,Z1039,Z1039⟩,⟨Z1969,Z6106,Z1969,Z1969⟩,⟨(R u113 Z2927 113),(R (R Z7449 u16 16) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u103 Z336 103),Z4556,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1218,Z5313,Z1218,Z1218⟩,⟨(R u60 (R u44 Z2254 44) 60),(R Z6450 u88 88),(R u60 (R u44 Z2254 44) 60),(R u60 (R u44 Z2254 44) 60)⟩,⟨Z3382,(R Z7674 u88 88),Z3382,Z3382⟩⟩,⟨⟨Z545,Z4815,Z545,Z545⟩,⟨(R u93 Z1484 93),Z5495,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2510 113),Z6803,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3658⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4084,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z933,(R (R Z4991 u27 27) u91 91),Z933,Z933⟩,⟨(R u103 Z1798 103),(R Z5768 u106 106),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u126 Z2762 126),(R (R Z7297 u16 16) u80 80),(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨Z244,(R Z4341 u106 106),Z244,Z244⟩,⟨Z1114,(R Z5173 u106 106),Z1114,Z1114⟩,⟨(R u104 (R u103 Z2058 103) 104),Z6182,(R u104 (R u103 Z2058 103) 104),(R u104 (R u103 Z2058 103) 104)⟩,⟨(R (R (R Z3048 u91 91) u124 124) u127 127),(R (R (R Z7485 u16 16) u64 64) u80 80),(R (R (R Z3048 u91 91) u124 124) u127 127),(R (R (R Z3048 u91 91) u124 124) u127 127)⟩⟩,⟨⟨(R (R Z378 u16 16) u40 40),Z4694,(R (R Z378 u16 16) u40 40),(R (R Z378 u16 16) u40 40)⟩,⟨Z1323,Z5348,Z1323,Z1323⟩,⟨(R u109 Z2315 109),Z6562,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3462,(R Z7841 u64 64),Z3462,Z3462⟩⟩,⟨⟨(R u44 Z580 44),(R (R (R Z4842 u27 27) u91 91) u106 106),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u29 Z1508 29),Z5536,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2528 49),(R (R Z6828 u64 64) u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4146,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z991,Z5023,Z991,Z991⟩,⟨(R u44 Z1838 44),Z5962,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u63 Z2796 63),(R (R Z7405 u16 16) u80 80),(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨Z283,Z4406,Z283,Z283⟩,⟨(R Z1147 u88 88),(R Z5215 u106 106),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u109 Z2121 109),Z6282,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u126 (R Z3206 u125 125) 126),(R Z7521 u64 64),(R u126 (R Z3206 u125 125) 126),(R u126 (R Z3206 u125 125) 126)⟩⟩,⟨⟨Z460,Z4755,Z460,Z460⟩,⟨Z1353,Z5420,Z1353,Z1353⟩,⟨(R u109 Z2357 109),Z6694,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3530⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4884 u106 106),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5577,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u49 Z2576 49),(R (R Z6936 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3983,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z773 u80 80),Z4933,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5658 u27 27) u91 91),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2628,(R (R Z7069 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨Z172,Z4238,Z172,Z172⟩,⟨Z1018,Z5096,Z1018,Z1018⟩,⟨Z1943,Z6050,Z1943,Z1943⟩,⟨Z2868,(R (R (R Z7432 u16 16) u80 80) u88 88),Z2868,Z2868⟩⟩,⟨⟨Z317,(R (R Z4495 u27 27) u91 91),Z317,Z317⟩,⟨Z1206,Z5263,Z1206,Z1206⟩,⟨(R Z2239 u108 108),Z6390,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3337,(R Z7640 u88 88),Z3337,Z3337⟩⟩,⟨⟨(R Z509 u106 106),Z4795,(R Z509 u106 106),(R Z509 u106 106)⟩,⟨Z1456,Z5458,Z1456,Z1456⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R Z6784 u16 16) u80 80),(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4023 u106 106),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z907,(R (R Z4967 u27 27) u91 91),Z907,Z907⟩,⟨(R Z1760 u106 106),(R (R Z5698 u27 27) u91 91),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R Z2680 u124 124),(R (R Z7188 u16 16) u80 80),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨Z188,Z4300,Z188,Z188⟩,⟨(R u29 Z1044 29),(R (R Z5132 u27 27) u91 91),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u104 (R u103 Z2007 103) 104),(R Z6122 u88 88),(R u104 (R u103 Z2007 103) 104),(R u104 (R u103 Z2007 103) 104)⟩,⟨(R u113 Z2939 113),(R (R Z7455 u16 16) u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z343,Z4575,Z343,Z343⟩,⟨Z1222,Z5318,Z1222,Z1222⟩,⟨(R u60 (R u44 Z2258 44) 60),(R Z6474 u88 88),(R u60 (R u44 Z2258 44) 60),(R u60 (R u44 Z2258 44) 60)⟩,⟨Z3393,(R Z7685 u88 88),Z3393,Z3393⟩⟩,⟨⟨(R Z559 u91 91),Z4820,(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R u93 Z1489 93),Z5511,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2514 113),Z6809,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3677⟩⟩,⟨⟨⟨Z88,Z4102,Z88,Z88⟩,⟨Z959,(R (R Z4997 u27 27) u91 91),Z959,Z959⟩,⟨(R u103 Z1809 103),(R Z5796 u106 106),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2773,(R (R Z7305 u16 16) u80 80),Z2773,Z2773⟩⟩,⟨⟨Z261,Z4354,Z261,Z261⟩,⟨Z1120,Z5183,Z1120,Z1120⟩,⟨(R u104 (R u103 Z2062 103) 104),Z6198,(R u104 (R u103 Z2062 103) 104),(R u104 (R u103 Z2062 103) 104)⟩,⟨(R u60 Z3056 60),(R Z7489 u88 88),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u104 Z386 104),Z4735,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1330,Z5368,Z1330,Z1330⟩,⟨(R u109 Z2321 109),Z6586,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3488⟩,⟨⟨Z594,Z4849,Z594,Z594⟩,⟨(R u126 (R u93 Z1530 93) 126),(R Z5544 u106 106),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u49 Z2532 49),Z6851,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4154,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z995,(R Z5037 u106 106),Z995,Z995⟩,⟨Z1848,Z5978,Z1848,Z1848⟩,⟨Z2817,(R (R (R Z7410 u16 16) u64 64) u80 80),Z2817,Z2817⟩⟩,⟨⟨Z288,Z4432,Z288,Z288⟩,⟨Z1158,(R Z5228 u106 106),Z1158,Z1158⟩,⟨(R u44 Z2151 44),(R (R Z6306 u16 16) u80 80),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7568 u88 88),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z472,(R Z4761 u106 106),Z472,Z472⟩,⟨Z1357,Z5426,Z1357,Z1357⟩,⟨(R u109 Z2364 109),(R Z6719 u88 88),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3540⟩,⟨⟨(R Z692 u16 16),Z4908,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1593 93),(R (R Z5592 u27 27) u91 91),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2587 49),(R (R Z6943 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3866,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z718 u80 80),(R Z4914 u106 106),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5603,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2602 113),(R Z6959 u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z139,Z4170,Z139,Z139⟩,⟨Z1000,Z5063,Z1000,Z1000⟩,⟨(R u104 Z1857 104),Z6006,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R Z2835 u127 127),(R (R Z7419 u16 16) u80 80),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z293,(R (R Z4470 u27 27) u91 91),Z293,Z293⟩,⟨Z1193,(R Z5240 u106 106),Z1193,Z1193⟩,⟨(R u44 Z2198 44),(R (R Z6334 u16 16) u80 80),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u126 Z3306 126),(R (R Z7577 u64 64) u88 88),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z483,Z4773,Z483,Z483⟩,⟨Z1425,(R Z5436 u106 106),Z1425,Z1425⟩,⟨(R u45 Z2386 45),(R (R Z6749 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3994,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4948,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5667 u27 27) u91 91),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2660,(R (R Z7078 u16 16) u80 80),Z2660,Z2660⟩⟩,⟨⟨Z177,(R (R Z4266 u27 27) u91 91),Z177,Z177⟩,⟨Z1029,Z5110,Z1029,Z1029⟩,⟨(R Z1950 u40 40),Z6078,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z2877,(R (R Z7440 u16 16) u80 80),Z2877,Z2877⟩⟩,⟨⟨Z329,Z4516,Z329,Z329⟩,⟨Z1211,Z5279,Z1211,Z1211⟩,⟨(R u60 (R u44 Z2245 44) 60),Z6410,(R u60 (R u44 Z2245 44) 60),(R u60 (R u44 Z2245 44) 60)⟩,⟨Z3355,(R Z7649 u88 88),Z3355,Z3355⟩⟩,⟨⟨Z519,Z4803,Z519,Z519⟩,⟨(R Z1465 u124 124),(R Z5474 u106 106),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u49 Z2491 49),(R (R Z6791 u16 16) u80 80),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4062,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z923,Z4973,Z923,Z923⟩,⟨(R Z1786 u39 39),Z5720,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R Z2731 u125 125),(R (R Z7199 u16 16) u80 80),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z193,Z4319,Z193,Z193⟩,⟨(R u93 Z1083 93),Z5148,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u104 (R u103 Z2013 103) 104),Z6150,(R u104 (R u103 Z2013 103) 104),(R u104 (R u103 Z2013 103) 104)⟩,⟨(R u126 Z2979 126),(R (R Z7475 u16 16) u80 80),(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩,⟨⟨Z353,Z4604,Z353,Z353⟩,⟨(R u93 Z1287 93),(R (R Z5328 u27 27) u91 91),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u44 Z2264 44),Z6510,(R u44 Z2264 44),(R u44 Z2264 44)⟩,⟨Z3434,(R Z7704 u64 64),Z3434,Z3434⟩⟩,⟨⟨Z565,Z4829,Z565,Z565⟩,⟨(R u93 Z1496 93),(R (R Z5523 u27 27) u91 91),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2519 113),(R Z6819 u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3741⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4130,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z983 u91 91),Z5007,(R Z983 u91 91),(R Z983 u91 91)⟩,⟨Z1822,Z5807,Z1822,Z1822⟩,⟨(R u126 Z2778 126),(R (R Z7342 u64 64) u88 88),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨Z267,Z4383,Z267,Z267⟩,⟨Z1140,(R Z5201 u106 106),Z1140,Z1140⟩,⟨(R u104 Z2068 104),Z6238,(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨(R u60 (R u44 Z3068 44) 60),(R Z7501 u88 88),(R u60 (R u44 Z3068 44) 60),(R u60 (R u44 Z3068 44) 60)⟩⟩,⟨⟨(R u65 Z440 65),Z4740,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1342,(R Z5383 u106 106),Z1342,Z1342⟩,⟨Z2329,Z6658,Z2329,Z2329⟩,Z3498⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R Z4861 u106 106),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u126 (R u93 Z1535 93) 126),Z5554,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u113 Z2553 113),(R (R Z6886 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3811⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3881,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z722,Z4922,Z722,Z722⟩,⟨Z1639,Z5620,Z1639,Z1639⟩,⟨(R u113 Z2612 113),(R Z6979 u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z160,(R (R Z4206 u27 27) u91 91),Z160,Z160⟩,⟨Z1004,(R (R Z5076 u27 27) u91 91),Z1004,Z1004⟩,⟨Z1871,Z6022,Z1871,Z1871⟩,⟨Z2853,(R (R (R Z7423 u16 16) u80 80) u88 88),Z2853,Z2853⟩⟩,⟨⟨Z297,(R (R Z4478 u27 27) u91 91),Z297,Z297⟩,⟨(R Z1198 u88 88),(R (R Z5249 u27 27) u91 91),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2230,(R Z6354 u88 88),Z2230,Z2230⟩,⟨Z3319,Z7623,Z3319,Z3319⟩⟩,⟨⟨Z496,Z4785,Z496,Z496⟩,⟨Z1430,(R (R Z5444 u27 27) u91 91),Z1430,Z1430⟩,⟨(R u109 Z2409 109),Z6770,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4003 u27 27) u91 91),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4955,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1723,(R (R Z5675 u27 27) u91 91),Z1723,Z1723⟩,⟨Z2670,(R Z7107 u88 88),Z2670,Z2670⟩⟩,⟨⟨Z181,Z4278,Z181,Z181⟩,⟨(R Z1036 u88 88),Z5118,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u104 Z1963 104),Z6094,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R Z2888 u88 88),(R (R Z7444 u16 16) u80 80),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R u103 Z333 103),Z4534,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1215,(R Z5294 u106 106),Z1215,Z1215⟩,⟨(R u44 Z2251 44),Z6434,(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨Z3373,(R Z7657 u88 88),Z3373,Z3373⟩⟩,⟨⟨Z539,Z4808,Z539,Z539⟩,⟨(R u29 Z1474 29),(R Z5488 u106 106),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u113 Z2507 113),Z6795,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4074 u27 27) u91 91),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z930,Z4980,Z930,Z930⟩,⟨(R Z1791 u39 39),Z5739,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R Z2755 u62 62),(R (R Z7237 u64 64) u88 88),(R Z2755 u62 62),(R Z2755 u62 62)⟩⟩,⟨⟨(R u65 Z226 65),Z4333,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1107,Z5159,Z1107,Z1107⟩,⟨(R u103 Z2022 103),Z6170,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u63 (R u60 Z3000 60) 63),(R (R Z7481 u16 16) u80 80),(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨Z365,(R Z4655 u106 106),Z365,Z365⟩,⟨Z1315,Z5335,Z1315,Z1315⟩,⟨(R (R u45 Z2312 45) u61 61),Z6550,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3455,(R Z7758 u64 64),Z3455,Z3455⟩⟩,⟨⟨Z573,(R (R Z4838 u27 27) u91 91),Z573,Z573⟩,⟨(R u29 Z1503 29),Z5532,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2524 49),(R Z6825 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3761⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4138,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z988 u91 91),Z5016,(R Z988 u91 91),(R Z988 u91 91)⟩,⟨(R u44 Z1832 44),Z5853,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2787,(R (R Z7400 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨Z276,Z4401,Z276,Z276⟩,⟨(R Z1144 u88 88),Z5211,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u104 Z2075 104),Z6258,(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R u126 Z3198 126),(R (R Z7511 u64 64) u88 88),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u65 Z452 65),Z4747,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1348,Z5408,Z1348,Z1348⟩,⟨(R u45 Z2334 45),Z6674,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3506⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4869 u106 106),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1556 29),(R Z5568 u106 106),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2557 113),(R (R Z6933 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3821⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3886,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z767,Z4928,Z767,Z767⟩,⟨(R (R Z1656 u80 80) u88 88),(R (R Z5654 u27 27) u91 91),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2616 113),Z6998,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z165,(R Z4227 u106 106),Z165,Z165⟩,⟨Z1008,Z5092,Z1008,Z1008⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6038,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R (R Z2865 u40 40) u64 64),(R (R (R Z7429 u16 16) u80 80) u88 88),(R (R Z2865 u40 40) u64 64),(R (R Z2865 u40 40) u64 64)⟩⟩,⟨⟨Z302,(R (R Z4490 u27 27) u91 91),Z302,Z302⟩,⟨Z1203,(R (R Z5254 u27 27) u91 91),Z1203,Z1203⟩,⟨(R Z2236 u108 108),Z6378,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3325,(R Z7637 u88 88),Z3325,Z3325⟩⟩,⟨⟨Z506,(R Z4792 u106 106),Z506,Z506⟩,⟨Z1450,(R (R Z5449 u27 27) u91 91),Z1450,Z1450⟩,⟨(R u109 Z2421 109),(R (R (R Z6781 u16 16) u80 80) u88 88),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3617⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4012,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z901,Z4961,Z901,Z901⟩,⟨Z1737,(R (R (R Z5689 u27 27) u91 91) u106 106),Z1737,Z1737⟩,⟨Z2677,(R Z7127 u64 64),Z2677,Z2677⟩⟩,⟨⟨Z185,Z4294,Z185,Z185⟩,⟨(R Z1040 u88 88),(R (R Z5127 u27 27) u91 91),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1975,(R (R Z6110 u16 16) u80 80),Z1975,Z1975⟩,⟨(R u113 Z2928 113),(R (R Z7450 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z340,(R Z4562 u106 106),Z340,Z340⟩,⟨Z1219,Z5314,Z1219,Z1219⟩,⟨(R u44 Z2255 44),(R Z6454 u88 88),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3384,(R (R Z7677 u64 64) u88 88),Z3384,Z3384⟩⟩,⟨⟨Z547,Z4816,Z547,Z547⟩,⟨(R u93 Z1485 93),Z5499,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2511 113),(R Z6805 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4086,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z934,(R (R Z4992 u27 27) u91 91),Z934,Z934⟩,⟨Z1799,(R Z5769 u106 106),Z1799,Z1799⟩,⟨Z2764,(R (R Z7298 u16 16) u80 80),Z2764,Z2764⟩⟩,⟨⟨Z247,(R Z4342 u106 106),Z247,Z247⟩,⟨Z1116,(R Z5174 u106 106),Z1116,Z1116⟩,⟨(R u104 (R u103 Z2059 103) 104),(R Z6186 u88 88),(R u104 (R u103 Z2059 103) 104),(R u104 (R u103 Z2059 103) 104)⟩,⟨(R (R (R Z3050 u91 91) u124 124) u127 127),(R (R Z7486 u16 16) u80 80),(R (R (R Z3050 u91 91) u124 124) u127 127),(R (R (R Z3050 u91 91) u124 124) u127 127)⟩⟩,⟨⟨(R (R Z379 u16 16) u40 40),Z4696,(R (R Z379 u16 16) u40 40),(R (R Z379 u16 16) u40 40)⟩,⟨Z1327,(R (R Z5357 u27 27) u91 91),Z1327,Z1327⟩,⟨(R u109 Z2317 109),(R Z6566 u64 64),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3464,(R Z7842 u64 64),Z3464,Z3464⟩⟩,⟨⟨(R u44 Z585 44),(R (R Z4843 u27 27) u91 91),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u93 Z1527 93),Z5537,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2529 49),Z6833,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4150,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z992,Z5024,Z992,Z992⟩,⟨(R Z1841 u40 40),Z5966,(R Z1841 u40 40),(R Z1841 u40 40)⟩,⟨(R u63 Z2805 63),(R (R Z7406 u16 16) u80 80),(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨Z284,Z4408,Z284,Z284⟩,⟨Z1148,Z5217,Z1148,Z1148⟩,⟨(R u109 Z2122 109),(R (R Z6294 u16 16) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u126 (R Z3207 u125 125) 126),(R Z7538 u64 64),(R u126 (R Z3207 u125 125) 126),(R u126 (R Z3207 u125 125) 126)⟩⟩,⟨⟨Z465,(R (R Z4756 u27 27) u91 91),Z465,Z465⟩,⟨Z1354,Z5421,Z1354,Z1354⟩,⟨(R u126 (R u109 Z2358 109) 126),(R Z6698 u64 64),(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,Z3531⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4885 u106 106),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u63 (R u29 Z1569 29) 63),(R (R Z5587 u27 27) u91 91),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u49 Z2577 49),(R (R Z6937 u16 16) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3986,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z774 u80 80),(R (R Z4940 u27 27) u91 91),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5659 u27 27) u91 91),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u60 Z2645 60),(R (R (R Z7070 u16 16) u80 80) u88 88),(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨Z173,Z4254,Z173,Z173⟩,⟨Z1019,Z5097,Z1019,Z1019⟩,⟨(R Z1945 u40 40),(R Z6054 u88 88),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u104 Z2869 104),(R (R (R (R Z7433 u16 16) u64 64) u80 80) u88 88),(R u104 Z2869 104),(R u104 Z2869 104)⟩⟩,⟨⟨Z321,(R (R Z4496 u27 27) u91 91),Z321,Z321⟩,⟨Z1207,Z5268,Z1207,Z1207⟩,⟨(R Z2240 u108 108),Z6394,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3339,(R (R Z7642 u64 64) u88 88),Z3339,Z3339⟩⟩,⟨⟨(R Z510 u106 106),Z4799,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R (R Z1461 u91 91) u124 124),Z5459,(R (R Z1461 u91 91) u124 124),(R (R Z1461 u91 91) u124 124)⟩,⟨(R u104 Z2469 104),(R (R Z6787 u16 16) u80 80),(R u104 Z2469 104),(R u104 Z2469 104)⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4034,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z908,Z4968,Z908,Z908⟩,⟨Z1761,(R Z5710 u106 106),Z1761,Z1761⟩,⟨Z2681,(R (R (R Z7190 u16 16) u80 80) u88 88),Z2681,Z2681⟩⟩,⟨⟨Z189,Z4314,Z189,Z189⟩,⟨(R u93 Z1070 93),(R (R Z5133 u27 27) u91 91),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u104 (R u103 Z2008 103) 104),Z6126,(R u104 (R u103 Z2008 103) 104),(R u104 (R u103 Z2008 103) 104)⟩,⟨(R Z2942 u125 125),(R (R Z7456 u16 16) u80 80),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨(R u103 Z344 103),Z4576,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1223,(R Z5320 u106 106),Z1223,Z1223⟩,⟨(R u60 (R u44 Z2259 44) 60),(R Z6478 u88 88),(R u60 (R u44 Z2259 44) 60),(R u60 (R u44 Z2259 44) 60)⟩,⟨Z3395,(R (R Z7687 u64 64) u88 88),Z3395,Z3395⟩⟩,⟨⟨(R Z561 u91 91),Z4821,(R Z561 u91 91),(R Z561 u91 91)⟩,⟨(R u93 Z1490 93),(R Z5514 u106 106),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2515 113),Z6812,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3726⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4106,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z960 u27 27),(R (R Z4998 u27 27) u91 91),(R Z960 u27 27),(R Z960 u27 27)⟩,⟨Z1815,(R Z5797 u106 106),Z1815,Z1815⟩,⟨(R u126 Z2774 126),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u126 Z2774 126),(R u126 Z2774 126)⟩⟩,⟨⟨Z262,Z4356,Z262,Z262⟩,⟨Z1121,Z5193,Z1121,Z1121⟩,⟨(R u104 (R u103 Z2063 103) 104),Z6210,(R u104 (R u103 Z2063 103) 104),(R u104 (R u103 Z2063 103) 104)⟩,⟨(R u60 (R u44 Z3060 44) 60),Z7490,(R u60 (R u44 Z3060 44) 60),(R u60 (R u44 Z3060 44) 60)⟩⟩,⟨⟨(R u104 Z392 104),Z4736,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1335,(R Z5375 u106 106),Z1335,Z1335⟩,⟨(R u109 Z2322 109),Z6590,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3489⟩,⟨⟨Z599,(R Z4852 u106 106),Z599,Z599⟩,⟨(R u93 Z1531 93),Z5546,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2549 113),Z6852,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4155,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z996,(R Z5038 u106 106),Z996,Z996⟩,⟨(R u104 Z1850 104),(R Z5982 u88 88),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u103 Z2819 103),(R (R (R Z7411 u16 16) u80 80) u88 88),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z289,Z4434,Z289,Z289⟩,⟨Z1167,Z5229,Z1167,Z1167⟩,⟨(R u44 Z2152 44),(R (R Z6310 u16 16) u80 80),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z7569 u88 88),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z475,Z4763,Z475,Z475⟩,⟨Z1358,Z5427,Z1358,Z1358⟩,⟨(R u126 (R u109 Z2365 109) 126),Z6728,(R u126 (R u109 Z2365 109) 126),(R u126 (R u109 Z2365 109) 126)⟩,Z3545⟩,⟨⟨(R Z693 u16 16),(R (R Z4909 u27 27) u91 91),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R (R Z1604 u91 91) u127 127),(R (R Z5593 u27 27) u91 91),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨(R u49 Z2588 49),(R (R Z6944 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3868,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z719 u80 80),Z4916,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R (R Z1630 u16 16) u64 64),(R Z5610 u106 106),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u113 Z2603 113),(R Z6971 u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z141,Z4174,Z141,Z141⟩,⟨Z1001,Z5064,Z1001,Z1001⟩,⟨Z1860,Z6010,Z1860,Z1860⟩,⟨Z2840,(R (R Z7420 u16 16) u80 80),Z2840,Z2840⟩⟩,⟨⟨Z294,(R (R Z4473 u27 27) u91 91),Z294,Z294⟩,⟨(R Z1195 u88 88),Z5242,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u44 Z2199 44),(R (R Z6342 u16 16) u80 80),(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R (R Z3315 u124 124) u127 127),Z7582,(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩,⟨⟨Z486,Z4774,Z486,Z486⟩,⟨(R u60 Z1426 60),Z5438,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u63 (R u45 Z2394 45) 63),(R Z6763 u64 64),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3995,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4952,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5668 u27 27) u91 91),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2661,(R (R Z7080 u16 16) u80 80),Z2661,Z2661⟩⟩,⟨⟨Z178,Z4272,Z178,Z178⟩,⟨Z1030,Z5111,Z1030,Z1030⟩,⟨(R u104 Z1954 104),Z6082,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u104 Z2878 104),(R (R Z7441 u16 16) u80 80),(R u104 Z2878 104),(R u104 Z2878 104)⟩⟩,⟨⟨(R u103 Z330 103),Z4518,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1212,Z5281,Z1212,Z1212⟩,⟨(R u60 (R u44 Z2248 44) 60),Z6414,(R u60 (R u44 Z2248 44) 60),(R u60 (R u44 Z2248 44) 60)⟩,⟨Z3357,(R Z7650 u88 88),Z3357,Z3357⟩⟩,⟨⟨Z525,Z4804,Z525,Z525⟩,⟨(R u29 Z1468 29),Z5475,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u49 Z2498 49),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u49 Z2498 49),(R u49 Z2498 49)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4065,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z924,Z4974,Z924,Z924⟩,⟨(R Z1787 u39 39),(R Z5732 u106 106),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2734,(R (R Z7200 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨Z194,(R (R Z4322 u27 27) u91 91),Z194,Z194⟩,⟨(R u93 Z1088 93),(R Z5150 u106 106),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u103 Z2016 103),Z6154,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u126 Z2990 126),(R (R Z7476 u16 16) u80 80),(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩,⟨⟨Z354,Z4606,Z354,Z354⟩,⟨(R u93 Z1299 93),Z5329,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u45 Z2297 45),Z6518,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3451,Z7724,Z3451,Z3451⟩⟩,⟨⟨Z567,(R Z4831 u106 106),Z567,Z567⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R (R Z5525 u27 27) u91 91) u106 106),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u113 Z2521 113),(R Z6820 u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4132,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z984 u91 91),Z5008,(R Z984 u91 91),(R Z984 u91 91)⟩,⟨(R u44 Z1826 44),(R Z5838 u106 106),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2779,(R Z7369 u64 64),Z2779,Z2779⟩⟩,⟨⟨Z268,Z4384,Z268,Z268⟩,⟨Z1141,Z5203,Z1141,Z1141⟩,⟨(R u104 Z2069 104),Z6242,(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨(R u60 (R u44 Z3072 44) 60),(R Z7506 u88 88),(R u60 (R u44 Z3072 44) 60),(R u60 (R u44 Z3072 44) 60)⟩⟩,⟨⟨(R u65 Z441 65),Z4741,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1343,Z5385,Z1343,Z1343⟩,⟨(R u45 Z2330 45),Z6662,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3500⟩,⟨⟨(R Z615 u108 108),Z4862,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u126 (R u93 Z1536 93) 126),Z5555,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R u113 Z2554 113),(R (R Z6902 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3882,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z724,(R (R Z4925 u27 27) u91 91),Z724,Z724⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z5633 u106 106),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2613 113),(R (R Z6981 u64 64) u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z162,(R (R Z4207 u27 27) u91 91),Z162,Z162⟩,⟨Z1005,Z5078,Z1005,Z1005⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z6026 u64 64),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R (R Z2861 u40 40) u64 64),(R (R (R Z7424 u16 16) u80 80) u88 88),(R (R Z2861 u40 40) u64 64),(R (R Z2861 u40 40) u64 64)⟩⟩,⟨⟨Z298,(R (R Z4479 u27 27) u91 91),Z298,Z298⟩,⟨(R Z1199 u88 88),(R (R (R Z5251 u27 27) u91 91) u106 106),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2231,Z6358,Z2231,Z2231⟩,⟨Z3320,(R Z7629 u64 64),Z3320,Z3320⟩⟩,⟨⟨Z497,(R (R Z4787 u27 27) u91 91),Z497,Z497⟩,⟨(R u60 Z1431 60),(R (R Z5445 u27 27) u91 91),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z6778 u64 64),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3613⟩⟩,⟨⟨⟨Z35,Z4006,Z35,Z35⟩,⟨(R u113 (R u65 Z876 65) 113),Z4957,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1725,(R (R Z5676 u27 27) u91 91),Z1725,Z1725⟩,⟨Z2673,(R Z7108 u88 88),Z2673,Z2673⟩⟩,⟨⟨Z182,Z4280,Z182,Z182⟩,⟨(R Z1037 u88 88),(R Z5120 u106 106),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u104 Z1965 104),(R Z6098 u64 64),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨Z2893,(R (R Z7447 u16 16) u80 80),Z2893,Z2893⟩⟩,⟨⟨Z334,Z4536,Z334,Z334⟩,⟨Z1216,Z5298,Z1216,Z1216⟩,⟨(R u60 (R u44 Z2252 44) 60),Z6438,(R u60 (R u44 Z2252 44) 60),(R u60 (R u44 Z2252 44) 60)⟩,⟨Z3375,(R Z7658 u88 88),Z3375,Z3375⟩⟩,⟨⟨Z542,Z4809,Z542,Z542⟩,⟨(R u29 Z1477 29),(R Z5489 u106 106),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2508 113),Z6797,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4075 u27 27) u91 91),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z931,Z4981,Z931,Z931⟩,⟨(R u103 Z1796 103),Z5743,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R Z2756 u62 62),(R Z7264 u64 64),(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨(R u65 Z227 65),Z4334,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1108,Z5160,Z1108,Z1108⟩,⟨(R u103 Z2029 103),(R (R Z6174 u16 16) u80 80),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u63 (R u60 Z3005 60) 63),(R (R (R Z7482 u16 16) u64 64) u80 80),(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨(R (R Z375 u16 16) u40 40),(R Z4656 u106 106),(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨Z1321,Z5336,Z1321,Z1321⟩,⟨(R u109 Z2313 109),Z6554,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3456,(R Z7786 u64 64),Z3456,Z3456⟩⟩,⟨⟨(R u44 Z574 44),(R (R Z4839 u27 27) u91 91),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u29 Z1505 29),Z5533,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2525 49),(R Z6826 u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4142 u27 27) u91 91),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z989,Z5017,Z989,Z989⟩,⟨(R u44 Z1833 44),Z5954,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u63 Z2789 63),(R (R Z7401 u16 16) u80 80),(R u63 Z2789 63),(R u63 Z2789 63)⟩⟩,⟨⟨Z281,Z4402,Z281,Z281⟩,⟨(R Z1145 u88 88),Z5212,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u104 Z2076 104),Z6270,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u126 Z3199 126),Z7516,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z455,Z4751,Z455,Z455⟩,⟨Z1349,Z5418,Z1349,Z1349⟩,⟨(R u45 Z2336 45),Z6678,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3527⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4871,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5572,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u113 Z2558 113),(R (R (R Z6934 u16 16) u80 80) u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3976,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z771 u80 80),(R Z4930 u106 106),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R (R Z1657 u80 80) u88 88),(R (R (R Z5656 u27 27) u91 91) u106 106),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2617 113),(R Z7033 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z166,Z4230,Z166,Z166⟩,⟨Z1009,Z5093,Z1009,Z1009⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z6042 u16 16) u80 80),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R (R Z2866 u40 40) u64 64),(R (R (R Z7430 u16 16) u80 80) u88 88),(R (R Z2866 u40 40) u64 64),(R (R Z2866 u40 40) u64 64)⟩⟩,⟨⟨Z305,(R (R Z4493 u27 27) u91 91),Z305,Z305⟩,⟨Z1204,(R Z5261 u106 106),Z1204,Z1204⟩,⟨(R Z2237 u108 108),Z6382,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3328,(R Z7638 u88 88),Z3328,Z3328⟩⟩,⟨⟨(R Z507 u106 106),Z4793,(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1451,(R (R Z5450 u27 27) u91 91),Z1451,Z1451⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R Z6782 u16 16) u80 80),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3618⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4013,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z904,Z4962,Z904,Z904⟩,⟨Z1757,(R (R Z5693 u27 27) u91 91),Z1757,Z1757⟩,⟨(R Z2678 u124 124),(R Z7169 u64 64),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z186,Z4296,Z186,Z186⟩,⟨(R Z1041 u88 88),(R (R Z5128 u27 27) u91 91),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u104 (R u103 Z2004 103) 104),Z6114,(R u104 (R u103 Z2004 103) 104),(R u104 (R u103 Z2004 103) 104)⟩,⟨(R u113 Z2933 113),(R (R Z7451 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u103 Z341 103),(R Z4563 u106 106),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1220,Z5316,Z1220,Z1220⟩,⟨(R u60 (R u44 Z2256 44) 60),(R Z6458 u88 88),(R u60 (R u44 Z2256 44) 60),(R u60 (R u44 Z2256 44) 60)⟩,⟨Z3385,(R Z7678 u88 88),Z3385,Z3385⟩⟩,⟨⟨Z551,Z4817,Z551,Z551⟩,⟨(R u93 Z1486 93),(R (R Z5509 u27 27) u91 91),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2512 113),(R Z6806 u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4094 u106 106),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z936,(R (R Z4993 u27 27) u91 91),Z936,Z936⟩,⟨Z1800,(R Z5770 u106 106),Z1800,Z1800⟩,⟨(R u126 Z2769 126),(R (R Z7301 u16 16) u80 80),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨Z255,Z4349,Z255,Z255⟩,⟨Z1118,Z5178,Z1118,Z1118⟩,⟨(R u104 (R u103 Z2060 103) 104),Z6190,(R u104 (R u103 Z2060 103) 104),(R u104 (R u103 Z2060 103) 104)⟩,⟨(R u60 Z3054 60),(R (R (R Z7487 u16 16) u64 64) u80 80),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z380,Z4733,Z380,Z380⟩,⟨Z1328,(R (R Z5358 u27 27) u91 91),Z1328,Z1328⟩,⟨(R u109 Z2318 109),Z6578,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3465,(R Z7852 u64 64),Z3465,Z3465⟩⟩,⟨⟨(R Z586 u16 16),(R (R Z4844 u27 27) u91 91),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u93 Z1528 93),Z5538,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2530 49),(R Z6838 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3773⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4151,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z993,Z5025,Z993,Z993⟩,⟨(R u104 Z1845 104),(R (R Z5970 u16 16) u80 80),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R Z2810 u39 39),(R (R Z7408 u16 16) u80 80),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z285,(R (R Z4422 u27 27) u91 91),Z285,Z285⟩,⟨Z1154,(R (R Z5223 u27 27) u91 91),Z1154,Z1154⟩,⟨(R Z2133 u106 106),(R (R Z6298 u16 16) u80 80),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u126 (R Z3208 u125 125) 126),(R Z7556 u64 64),(R u126 (R Z3208 u125 125) 126),(R u126 (R Z3208 u125 125) 126)⟩⟩,⟨⟨Z466,Z4758,Z466,Z466⟩,⟨Z1355,Z5422,Z1355,Z1355⟩,⟨(R u109 Z2359 109),(R Z6710 u64 64),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3534⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4906,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1581 93),(R (R Z5588 u27 27) u91 91),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2578 49),(R (R Z6940 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3988,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z776,Z4942,Z776,Z776⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5663 u27 27) u91 91),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u60 Z2646 60),(R (R Z7071 u16 16) u80 80),(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨Z174,Z4256,Z174,Z174⟩,⟨Z1023,Z5105,Z1023,Z1023⟩,⟨(R Z1946 u40 40),Z6058,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2871,(R (R Z7434 u16 16) u80 80),Z2871,Z2871⟩⟩,⟨⟨(R Z323 u39 39),(R (R Z4498 u27 27) u91 91),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1208,Z5271,Z1208,Z1208⟩,⟨Z2241,(R Z6398 u64 64),Z2241,Z2241⟩,⟨Z3351,(R Z7643 u88 88),Z3351,Z3351⟩⟩,⟨⟨(R Z511 u106 106),Z4800,(R Z511 u106 106),(R Z511 u106 106)⟩,⟨(R (R Z1462 u91 91) u124 124),Z5460,(R (R Z1462 u91 91) u124 124),(R (R Z1462 u91 91) u124 124)⟩,⟨(R u104 Z2475 104),(R (R Z6788 u16 16) u80 80),(R u104 Z2475 104),(R u104 Z2475 104)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4050,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z920,Z4969,Z920,Z920⟩,⟨(R Z1762 u106 106),Z5712,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2682 49),(R (R Z7191 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z190,Z4315,Z190,Z190⟩,⟨(R u93 Z1076 93),(R Z5141 u106 106),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u104 (R u103 Z2009 103) 104),Z6130,(R u104 (R u103 Z2009 103) 104),(R u104 (R u103 Z2009 103) 104)⟩,⟨(R u60 Z2950 60),(R (R Z7459 u16 16) u80 80),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨(R u103 Z345 103),(R Z4595 u106 106),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1224,Z5321,Z1224,Z1224⟩,⟨(R u44 Z2260 44),(R (R Z6490 u64 64) u88 88),(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨Z3397,Z7691,Z3397,Z3397⟩⟩,⟨⟨(R Z562 u91 91),Z4822,(R Z562 u91 91),(R Z562 u91 91)⟩,⟨(R u93 Z1491 93),Z5516,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2516 113),Z6815,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4122,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z968,Z5002,Z968,Z968⟩,⟨Z1818,(R Z5798 u106 106),Z1818,Z1818⟩,⟨(R u126 Z2775 126),Z7323,(R u126 Z2775 126),(R u126 Z2775 126)⟩⟩,⟨⟨Z263,(R (R Z4374 u27 27) u91 91),Z263,Z263⟩,⟨Z1127,Z5194,Z1127,Z1127⟩,⟨(R u104 (R u103 Z2064 103) 104),Z6214,(R u104 (R u103 Z2064 103) 104),(R u104 (R u103 Z2064 103) 104)⟩,⟨(R u60 (R u44 Z3062 44) 60),Z7495,(R u60 (R u44 Z3062 44) 60),(R u60 (R u44 Z3062 44) 60)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4737,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1336,Z5376,Z1336,Z1336⟩,⟨(R u109 Z2324 109),Z6594,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3491⟩,⟨⟨Z605,Z4854,Z605,Z605⟩,⟨(R u93 Z1532 93),Z5547,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2550 113),Z6854,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4156,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z997,Z5042,Z997,Z997⟩,⟨(R u104 Z1851 104),Z5986,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u103 Z2823 103),(R (R Z7412 u16 16) u80 80),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z290,(R Z4442 u106 106),Z290,Z290⟩,⟨Z1170,Z5230,Z1170,Z1170⟩,⟨Z2156,(R (R Z6314 u16 16) u80 80),Z2156,Z2156⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z7572 u88 88),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z476,Z4768,Z476,Z476⟩,⟨Z1359,(R (R Z5431 u27 27) u91 91),Z1359,Z1359⟩,⟨Z2382,(R (R Z6733 u16 16) u80 80),Z2382,Z2382⟩,Z3546⟩,⟨⟨(R Z694 u16 16),Z4910,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1606,(R (R Z5594 u27 27) u91 91),Z1606,Z1606⟩,⟨(R u49 Z2589 49),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3875,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z720 u80 80),Z4917,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R (R Z1631 u16 16) u64 64),Z5612,(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u113 Z2604 113),(R Z6972 u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z158,Z4194,Z158,Z158⟩,⟨Z1002,(R Z5066 u106 106),Z1002,Z1002⟩,⟨(R u104 Z1863 104),Z6014,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨Z2844,(R (R Z7421 u16 16) u80 80),Z2844,Z2844⟩⟩,⟨⟨Z295,(R (R Z4474 u27 27) u91 91),Z295,Z295⟩,⟨(R Z1196 u88 88),(R (R Z5247 u27 27) u91 91),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2209,(R (R (R Z6346 u16 16) u64 64) u80 80),Z2209,Z2209⟩,⟨Z3317,(R Z7587 u64 64),Z3317,Z3317⟩⟩,⟨⟨Z488,(R Z4777 u106 106),Z488,Z488⟩,⟨(R u60 Z1428 60),Z5439,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u45 Z2395 45),(R (R Z6764 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3996,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4953,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z5673 u27 27) u91 91) u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2664,(R (R (R Z7081 u16 16) u64 64) u80 80),Z2664,Z2664⟩⟩,⟨⟨Z179,Z4274,Z179,Z179⟩,⟨Z1031,(R (R Z5115 u27 27) u91 91),Z1031,Z1031⟩,⟨(R u104 Z1961 104),Z6086,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u104 Z2880 104),(R (R Z7442 u16 16) u80 80),(R u104 Z2880 104),(R u104 Z2880 104)⟩⟩,⟨⟨Z331,(R Z4526 u106 106),Z331,Z331⟩,⟨Z1213,(R Z5292 u106 106),Z1213,Z1213⟩,⟨(R u44 Z2249 44),Z6426,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3359,(R (R Z7651 u64 64) u88 88),Z3359,Z3359⟩⟩,⟨⟨Z534,(R Z4806 u106 106),Z534,Z534⟩,⟨(R u29 Z1470 29),Z5476,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u49 Z2505 49),Z6793,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4066,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z926,Z4975,Z926,Z926⟩,⟨(R Z1788 u39 39),(R Z5733 u106 106),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2747,(R (R (R Z7201 u16 16) u64 64) u80 80),Z2747,Z2747⟩⟩,⟨⟨(R u1 Z195 1),Z4326,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1091,Z5152,Z1091,Z1091⟩,⟨(R u103 Z2019 103),Z6158,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R (R Z2996 u106 106) u124 124),(R (R Z7477 u16 16) u80 80),(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨Z356,(R Z4651 u106 106),Z356,Z356⟩,⟨(R Z1304 u91 91),Z5330,(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R u45 Z2299 45),Z6534,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3452,(R Z7726 u64 64),Z3452,Z3452⟩⟩,⟨⟨Z568,Z4833,Z568,Z568⟩,⟨(R u29 Z1501 29),(R (R Z5526 u27 27) u91 91),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2522,(R Z6823 u88 88),Z2522,Z2522⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4134,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z985,(R Z5014 u106 106),Z985,Z985⟩,⟨(R u44 Z1827 44),(R Z5839 u106 106),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u126 Z2780 126),(R (R Z7398 u16 16) u80 80),(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩,⟨⟨Z270,Z4386,Z270,Z270⟩,⟨(R Z1142 u88 88),Z5204,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u104 Z2072 104),(R Z6246 u88 88),(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R u126 Z3195 126),(R Z7509 u88 88),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u65 Z446 65),Z4742,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1344,(R Z5398 u106 106),Z1344,Z1344⟩,⟨(R u45 Z2331 45),Z6666,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3501⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4863,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨Z1553,(R Z5566 u106 106),Z1553,Z1553⟩,⟨(R u113 Z2555 113),(R Z6905 u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3884,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z747 u16 16),Z4926,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1654 u88 88),Z5643,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2614 113),Z6983,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z163,Z4216,Z163,Z163⟩,⟨Z1006,Z5083,Z1006,Z1006⟩,⟨(R u109 Z1905 109),Z6030,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2862 u64 64),(R (R (R Z7425 u16 16) u80 80) u88 88),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨Z299,(R (R (R Z4486 u27 27) u91 91) u106 106),Z299,Z299⟩,⟨Z1200,(R (R Z5252 u27 27) u91 91),Z1200,Z1200⟩,⟨Z2232,Z6362,Z2232,Z2232⟩,⟨Z3321,(R Z7633 u88 88),Z3321,Z3321⟩⟩,⟨⟨Z499,Z4788,Z499,Z499⟩,⟨(R u60 Z1432 60),(R (R (R Z5447 u27 27) u91 91) u106 106),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u109 Z2412 109),(R (R Z6779 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4010,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z883,(R Z4959 u106 106),Z883,Z883⟩,⟨Z1735,(R (R (R Z5687 u27 27) u91 91) u106 106),Z1735,Z1735⟩,⟨(R Z2675 u124 124),(R Z7115 u88 88),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z183,(R Z4286 u106 106),Z183,Z183⟩,⟨(R Z1038 u88 88),Z5121,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u104 Z1966 104),Z6102,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u113 Z2921 113),(R (R Z7448 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u103 Z335 103),Z4538,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1217,Z5299,Z1217,Z1217⟩,⟨(R u44 Z2253 44),(R Z6446 u64 64),(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3378,(R (R Z7659 u64 64) u88 88),Z3378,Z3378⟩⟩,⟨⟨Z543,(R (R Z4814 u27 27) u91 91),Z543,Z543⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z5490 u106 106),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u113 Z2509 113),Z6800,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4078,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z932,Z4985,Z932,Z932⟩,⟨(R u103 Z1797 103),(R Z5754 u106 106),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2757,(R (R Z7296 u16 16) u80 80),Z2757,Z2757⟩⟩,⟨⟨(R u65 Z232 65),Z4336,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1111,(R Z5172 u106 106),Z1111,Z1111⟩,⟨(R u104 (R u103 Z2057 103) 104),Z6178,(R u104 (R u103 Z2057 103) 104),(R u104 (R u103 Z2057 103) 104)⟩,⟨(R (R (R Z3047 u91 91) u124 124) u127 127),(R (R Z7484 u16 16) u80 80),(R (R (R Z3047 u91 91) u124 124) u127 127),(R (R (R Z3047 u91 91) u124 124) u127 127)⟩⟩,⟨⟨(R (R Z377 u16 16) u40 40),(R Z4659 u106 106),(R (R Z377 u16 16) u40 40),(R (R Z377 u16 16) u40 40)⟩,⟨Z1322,Z5347,Z1322,Z1322⟩,⟨(R u109 Z2314 109),Z6558,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3460,(R Z7796 u64 64),Z3460,Z3460⟩⟩,⟨⟨Z579,(R (R Z4840 u27 27) u91 91),Z579,Z579⟩,⟨(R u29 Z1506 29),(R Z5535 u106 106),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2526 49),(R Z6827 u88 88),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4143 u27 27) u91 91),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z990,(R Z5022 u106 106),Z990,Z990⟩,⟨Z1834,Z5958,Z1834,Z1834⟩,⟨(R u63 Z2792 63),(R (R Z7402 u16 16) u80 80),(R u63 Z2792 63),(R u63 Z2792 63)⟩⟩,⟨⟨Z282,Z4404,Z282,Z282⟩,⟨Z1146,Z5213,Z1146,Z1146⟩,⟨(R u104 Z2082 104),Z6278,(R u104 Z2082 104),(R u104 Z2082 104)⟩,⟨(R u126 (R Z3205 u125 125) 126),Z7517,(R u126 (R Z3205 u125 125) 126),(R u126 (R Z3205 u125 125) 126)⟩⟩,⟨⟨Z459,Z4754,Z459,Z459⟩,⟨Z1350,(R (R Z5419 u27 27) u91 91),Z1350,Z1350⟩,⟨(R u45 Z2338 45),Z6690,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3528⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4872,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1567 29),Z5573,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2575,(R (R Z6935 u16 16) u80 80),Z2575,Z2575⟩,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3980,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z772 u80 80),Z4932,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R (R Z1658 u80 80) u88 88),(R (R Z5657 u27 27) u91 91),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨Z2626,(R (R Z7038 u16 16) u80 80),Z2626,Z2626⟩⟩,⟨⟨Z167,Z4234,Z167,Z167⟩,⟨Z1017,(R Z5095 u106 106),Z1017,Z1017⟩,⟨Z1924,Z6046,Z1924,Z1924⟩,⟨Z2867,(R (R (R Z7431 u16 16) u80 80) u88 88),Z2867,Z2867⟩⟩,⟨⟨Z308,(R (R Z4494 u27 27) u91 91),Z308,Z308⟩,⟨Z1205,Z5262,Z1205,Z1205⟩,⟨(R Z2238 u108 108),Z6386,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3335,(R Z7639 u88 88),Z3335,Z3335⟩⟩,⟨⟨(R Z508 u106 106),Z4794,(R Z508 u106 106),(R Z508 u106 106)⟩,⟨Z1453,(R Z5457 u106 106),Z1453,Z1453⟩,⟨Z2435,(R (R Z6783 u16 16) u80 80),Z2435,Z2435⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4016,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z906,Z4966,Z906,Z906⟩,⟨(R Z1759 u106 106),(R (R Z5694 u27 27) u91 91),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R Z2679 u124 124),(R (R Z7173 u16 16) u80 80),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨Z187,Z4298,Z187,Z187⟩,⟨Z1042,(R (R (R Z5131 u27 27) u91 91) u106 106),Z1042,Z1042⟩,⟨(R u104 (R u103 Z2006 103) 104),Z6118,(R u104 (R u103 Z2006 103) 104),(R u104 (R u103 Z2006 103) 104)⟩,⟨(R u113 Z2934 113),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u103 Z342 103),Z4567,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1221,Z5317,Z1221,Z1221⟩,⟨(R u44 Z2257 44),(R Z6470 u88 88),(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨Z3392,(R (R Z7684 u64 64) u88 88),Z3392,Z3392⟩⟩,⟨⟨Z556,(R Z4819 u106 106),Z556,Z556⟩,⟨(R u93 Z1487 93),Z5510,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2513 113),Z6807,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3675⟩⟩,⟨⟨⟨Z87,(R Z4095 u106 106),Z87,Z87⟩,⟨(R Z958 u27 27),(R (R (R Z4995 u27 27) u91 91) u106 106),(R Z958 u27 27),(R Z958 u27 27)⟩,⟨(R u103 Z1808 103),Z5779,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2770,(R (R Z7303 u16 16) u80 80),Z2770,Z2770⟩⟩,⟨⟨Z256,Z4350,Z256,Z256⟩,⟨Z1119,Z5179,Z1119,Z1119⟩,⟨(R u104 (R u103 Z2061 103) 104),Z6194,(R u104 (R u103 Z2061 103) 104),(R u104 (R u103 Z2061 103) 104)⟩,⟨(R u60 (R u44 Z3055 44) 60),(R (R (R Z7488 u16 16) u64 64) u80 80),(R u60 (R u44 Z3055 44) 60),(R u60 (R u44 Z3055 44) 60)⟩⟩,⟨⟨(R u104 Z383 104),Z4734,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1329,Z5363,Z1329,Z1329⟩,⟨(R u109 Z2319 109),Z6582,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3467⟩,⟨⟨Z593,(R (R Z4845 u27 27) u91 91),Z593,Z593⟩,⟨(R u93 Z1529 93),Z5542,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2531 49),(R Z6847 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3774⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4152,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z994,(R Z5036 u106 106),Z994,Z994⟩,⟨Z1847,Z5974,Z1847,Z1847⟩,⟨(R u103 Z2816 103),(R (R Z7409 u16 16) u80 80),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z287,Z4429,Z287,Z287⟩,⟨Z1155,Z5224,Z1155,Z1155⟩,⟨(R u44 Z2150 44),(R (R (R Z6302 u16 16) u80 80) u88 88),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u126 (R Z3209 u125 125) 126),(R Z7567 u88 88),(R u126 (R Z3209 u125 125) 126),(R u126 (R Z3209 u125 125) 126)⟩⟩,⟨⟨Z471,Z4759,Z471,Z471⟩,⟨Z1356,(R Z5424 u106 106),Z1356,Z1356⟩,⟨(R u126 (R u109 Z2363 109) 126),(R (R Z6716 u16 16) u80 80),(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩,Z3538⟩,⟨⟨Z671,Z4907,Z671,Z671⟩,⟨(R u93 Z1582 93),(R (R (R Z5591 u27 27) u91 91) u106 106),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2579 49),(R (R Z6941 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3990,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4945 u106 106),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5665 u27 27) u91 91) u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u60 Z2648 60),(R (R Z7072 u16 16) u80 80),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z175,Z4258,Z175,Z175⟩,⟨Z1024,(R Z5108 u106 106),Z1024,Z1024⟩,⟨(R Z1947 u40 40),Z6062,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u104 Z2872 104),(R (R Z7435 u16 16) u80 80),(R u104 Z2872 104),(R u104 Z2872 104)⟩⟩,⟨⟨(R Z325 u39 39),Z4514,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨Z1209,Z5272,Z1209,Z1209⟩,⟨(R u44 Z2243 44),(R Z6402 u88 88),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3352,(R Z7647 u88 88),Z3352,Z3352⟩⟩,⟨⟨Z512,(R (R Z4801 u27 27) u91 91),Z512,Z512⟩,⟨(R (R Z1463 u91 91) u124 124),Z5464,(R (R Z1463 u91 91) u124 124),(R (R Z1463 u91 91) u124 124)⟩,⟨(R (R Z2484 u80 80) u108 108),(R (R Z6789 u16 16) u80 80),(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4054,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z921,Z4970,Z921,Z921⟩,⟨(R Z1763 u106 106),(R Z5718 u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2708 113),(R (R Z7192 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z191,Z4316,Z191,Z191⟩,⟨(R u93 Z1077 93),Z5142,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u104 (R u103 Z2010 103) 104),Z6134,(R u104 (R u103 Z2010 103) 104),(R u104 (R u103 Z2010 103) 104)⟩,⟨(R u60 Z2961 60),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨(R u103 Z346 103),Z4602,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1254,Z5322,Z1254,Z1254⟩,⟨(R u60 (R u44 Z2261 44) 60),Z6494,(R u60 (R u44 Z2261 44) 60),(R u60 (R u44 Z2261 44) 60)⟩,⟨Z3412,Z7693,Z3412,Z3412⟩⟩,⟨⟨(R Z563 u91 91),(R (R Z4826 u27 27) u91 91),(R Z563 u91 91),(R Z563 u91 91)⟩,⟨(R u93 Z1493 93),(R (R Z5521 u27 27) u91 91),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2517 113),(R Z6817 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4126,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z969,Z5003,Z969,Z969⟩,⟨(R u44 Z1820 44),Z5802,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2776,(R Z7331 u64 64),Z2776,Z2776⟩⟩,⟨⟨Z264,(R (R Z4375 u27 27) u91 91),Z264,Z264⟩,⟨Z1128,(R (R Z5196 u27 27) u91 91),Z1128,Z1128⟩,⟨(R u104 (R u103 Z2065 103) 104),Z6218,(R u104 (R u103 Z2065 103) 104),(R u104 (R u103 Z2065 103) 104)⟩,⟨(R u60 (R u44 Z3066 44) 60),Z7498,(R u60 (R u44 Z3066 44) 60),(R u60 (R u44 Z3066 44) 60)⟩⟩,⟨⟨(R u1 Z408 1),Z4738,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1337,Z5377,Z1337,Z1337⟩,⟨(R u109 Z2326 109),(R Z6598 u64 64),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3495⟩,⟨⟨(R Z612 u80 80),Z4855,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u126 (R u93 Z1533 93) 126),(R Z5552 u106 106),(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u113 Z2551 113),(R Z6855 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4162 u106 106),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z998,Z5043,Z998,Z998⟩,⟨Z1854,Z5990,Z1854,Z1854⟩,⟨(R u103 Z2829 103),(R (R Z7413 u16 16) u80 80),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z291,Z4450,Z291,Z291⟩,⟨Z1172,Z5231,Z1172,Z1172⟩,⟨Z2189,(R (R Z6326 u16 16) u80 80),Z2189,Z2189⟩,⟨(R u126 Z3304 126),(R Z7575 u88 88),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z477,Z4771,Z477,Z477⟩,⟨Z1413,Z5432,Z1413,Z1413⟩,⟨(R u45 Z2383 45),(R Z6736 u88 88),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3547⟩,⟨⟨(R Z695 u16 16),Z4911,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R Z1627 u16 16),Z5599,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u49 Z2590 49),(R Z6947 u88 88),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3854⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30806 ok30806)
