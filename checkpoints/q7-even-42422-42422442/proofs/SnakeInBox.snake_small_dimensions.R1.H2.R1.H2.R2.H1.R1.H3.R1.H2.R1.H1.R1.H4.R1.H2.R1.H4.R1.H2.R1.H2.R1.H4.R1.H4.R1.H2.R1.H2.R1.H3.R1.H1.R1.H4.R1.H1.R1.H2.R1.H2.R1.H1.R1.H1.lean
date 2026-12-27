import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s27682 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1134996726899245086) (lf 12349259798) (lf 57349)) (node (lf 846771849111306380) (lf 1008906378532012072) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 100344827939109294114947084) (lf 136352327729216) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 136905641320629) (lf 107764488822852) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 4899282953) (lf 900825483422752832) (lf 7674728331454972461094) (lf 4899282953)) (node (lf 134702591025317) (lf 7896071249239915102252) (lf 134702591025317) (lf 134702591025317)) (node (lf 8120967255) (lf 15033172046) (lf 8120967255) (lf 8120967255)) (node (lf 2089211) (lf 8559928836122088685576) (lf 2089211) (lf 2089211))) (node (node (lf 172037) (lf 17046986878) (lf 127556637229126) (lf 172037)) (node (lf 4362575925) (lf 8265060175009817395246) (lf 4362575925) (lf 4362575925)) (node (lf 106994141370981130044981282) (lf 1130511267736879112) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3211559) (lf 666609713886167052) (lf 3211559) (lf 3211559))) (node (node (lf 1400995) (lf 8264961087021922041886) (lf 1400995) (lf 1400995)) (node (lf 918844288368394372) (lf 9298122882434240004148) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 132506789388489) (lf 675621316220600340) (lf 132506789388489) (lf 132506789388489)) (node (lf 3539297) (lf 134149948997646) (lf 3539297) (lf 3539297)))) (node (node (node (lf 1335435) (lf 123151745089571) (lf 7231871364596804927524) (lf 1335435)) (node (lf 91276186993368266130636814) (lf 639016) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 61028197523471) (lf 9372081002112122585152) (lf 61028197523471) (lf 61028197523471)) (node (lf 69827109511223) (lf 107762542280772) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 11610988683) (lf 963880284506996808) (lf 1507376) (lf 11610988683)) (node (lf 11437512784544503480342) (lf 1008900880974069804) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1810587) (lf 139654083887182) (lf 1810587) (lf 1810587)) (node (lf 140204310388927) (lf 7231862342004387381256) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 100615985488019) (lf 1135043458626453624) (lf 100615985488019) (lf 100615985488019)) (node (lf 1564735) (lf 139649654702126) (lf 1564735) (lf 1564735)) (node (lf 7315726437) (lf 1130481581190922252) (lf 7315726437) (lf 7315726437)) (node (lf 3277107) (lf 747674507178983436) (lf 3277107) (lf 3277107))) (node (node (lf 56628003282983) (lf 9371846796239801221150) (lf 56628003282983) (lf 56628003282983)) (node (lf 1035945575395639430) (lf 8265042165009354391606) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 68726792233005) (lf 1130511268676403222) (lf 68726792233005) (lf 68726792233005)) (node (lf 3162479) (lf 7674593213570546450452) (lf 3162479) (lf 3162479)))) (node (node (node (lf 10000343173) (lf 107213927071788) (lf 891813892295540772) (lf 10000343173)) (node (lf 35737416622121) (lf 1117015860944044072) (lf 35737416622121) (lf 35737416622121)) (node (lf 14027432137) (lf 138551887888456) (lf 14027432137) (lf 14027432137)) (node (lf 136905775308983) (lf 1130537660177088582) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 9961593105864873598982) (lf 1335374) (lf 16509747248) (lf 9961593105864873598982)) (node (lf 106115288719541) (lf 9150593961442522431532) (lf 106115288719541) (lf 106115288719541)) (node (lf 761933) (lf 138555109113976) (lf 761933) (lf 761933)) (node (lf 3514795) (lf 1071931485487235080) (lf 3514795) (lf 3514795))) (node (node (lf 172041) (lf 7084324430306089467934) (lf 172041) (lf 172041)) (node (lf 12819292319) (lf 7896026217641687826484) (lf 12819292319) (lf 12819292319)) (node (lf 1892455) (lf 1044920335097200652) (lf 1892455) (lf 1892455)) (node (lf 3522881) (lf 130851279847436) (lf 3522881) (lf 3522881))) (node (node (lf 26940786663433) (lf 123155906297886) (lf 26940786663433) (lf 26940786663433)) (node (lf 4899512329) (lf 16107618358) (lf 4899512329) (lf 4899512329)) (node (lf 1144046262788374758) (lf 1107975678689460260) (lf 1144046262788374758) (lf 1144046262788374758)) (node (lf 3416479) (lf 8560172037099036901396) (lf 3416479) (lf 3416479)))) (node (node (node (lf 4764852231) (lf 819754099167117364) (lf 8781695104366632828964) (lf 4764852231)) (node (lf 1482805) (lf 7896017206044386557996) (lf 1482805) (lf 1482805)) (node (lf 5839052823) (lf 1144026463994495052) (lf 5839052823) (lf 5839052823)) (node (lf 8121147497) (lf 1269868) (lf 8121147497) (lf 8121147497))) (node (node (lf 14026907785) (lf 14362001475) (lf 16510287990) (lf 14026907785)) (node (lf 1548467) (lf 8264961095818015064110) (lf 1548467) (lf 1548467)) (node (lf 15101321431) (lf 1135043461646352504) (lf 15101321431) (lf 15101321431)) (node (lf 3440925) (lf 7674737322161552801800) (lf 3440925) (lf 3440925))) (node (node (lf 10551960982613777367054) (lf 1080959578684112926) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 581699) (lf 9298077846437966217268) (lf 581699) (lf 581699)) (node (lf 16040911047) (lf 101165472792590) (lf 16040911047) (lf 16040911047)) (node (lf 3457359) (lf 90169483231246) (lf 3457359) (lf 3457359))) (node (node (lf 15772016811) (lf 1144046257351671838) (lf 15772016811) (lf 15772016811)) (node (lf 1044949476249747652) (lf 109964048269376) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 7852679219) (lf 1130538757541249062) (lf 7852679219) (lf 7852679219)) (node (lf 878296495940796446) (lf 9076536757075279380502) (lf 878296495940796446) (lf 878296495940796446))))) (node (node (node (node (lf 548871) (lf 94562496643112) (lf 7674737329858134196246) (lf 548871)) (node (lf 846771849111306380) (lf 918844280247222312) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 8117504253868195217548) (lf 9150548936441364922432) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 136905641205941) (lf 127555698122856) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 109960357789828) (lf 131954281570368) (lf 108862791794726) (lf 109960357789828)) (node (lf 9002857885867424759972) (lf 9371810775139363586092) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 991319) (lf 17046683726) (lf 991319) (lf 991319)) (node (lf 14020088513050675216444) (lf 666607514862911496) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 12080816274) (lf 131955757965398) (lf 9076843033735778336848) (lf 12080816274)) (node (lf 4094074925) (lf 11677581358) (lf 4094074925) (lf 4094074925)) (node (lf 1876163) (lf 1044920334828765192) (lf 1876163) (lf 1876163)) (node (lf 3326247) (lf 828744804203675660) (lf 3326247) (lf 3326247))) (node (node (lf 88255274378863047984037892) (lf 7527136360068471586846) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1630279) (lf 9371954894725486215220) (lf 1630279) (lf 1630279)) (node (lf 1117024664621465828) (lf 101165002874900) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3309923) (lf 828744804740546580) (lf 3309923) (lf 3309923)))) (node (node (node (lf 1089541) (lf 139648916504616) (lf 8781397866791225835556) (lf 1089541)) (node (lf 91277957943850287122137102) (lf 138546787237928) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1712209) (lf 1080976074177347656) (lf 1712209) (lf 1712209)) (node (lf 69826975162455) (lf 1130537660042870852) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 13758734477) (lf 1135017070347386952) (lf 107759387836464) (lf 13758734477)) (node (lf 105015777091735) (lf 1144008871808450604) (lf 105015777091735) (lf 105015777091735)) (node (lf 1826971) (lf 123159664394326) (lf 1826971) (lf 1826971)) (node (lf 1148555359906676926) (lf 828753600028393480) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 118208171532423) (lf 783713199668396062) (lf 118208171532423) (lf 118208171532423)) (node (lf 8523358271) (lf 9298122879135705120814) (lf 8523358271) (lf 8523358271)) (node (lf 7852630117) (lf 738675560435449868) (lf 7852630117) (lf 7852630117)) (node (lf 3359031) (lf 9395634188) (lf 3359031) (lf 3359031))) (node (node (lf 88859811120682653817520134) (lf 8265060166213724373022) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 57729259987013) (lf 8265060179407863906358) (lf 57729259987013) (lf 57729259987013)) (node (lf 69826438324271) (lf 10067337238) (lf 69826438324271) (lf 69826438324271)) (node (lf 3195253) (lf 1044916484390125588) (lf 3195253) (lf 3195253)))) (node (node (node (lf 11074117765) (lf 131954482970668) (lf 12349374500) (lf 11074117765)) (node (lf 1369129474381414440) (lf 1144050653250650152) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 132506252353737) (lf 9298122893429356281928) (lf 132506252353737) (lf 132506252353737)) (node (lf 140204310323383) (lf 114359612047440) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 11745222791) (lf 117658683621454) (lf 107764488437828) (lf 11745222791)) (node (lf 105565532897460) (lf 1144046258291195948) (lf 105565532897460) (lf 105565532897460)) (node (lf 16980353229) (lf 9150593984532266614870) (lf 16980353229) (lf 16980353229)) (node (lf 3227913) (lf 891813890416492552) (lf 3227913) (lf 3227913))) (node (node (lf 1269899) (lf 7895981169550786134046) (lf 1269899) (lf 1269899)) (node (lf 17114325151) (lf 105565196386356) (lf 17114325151) (lf 17114325151)) (node (lf 7047274535) (lf 1071941932861472780) (lf 7047274535) (lf 7047274535)) (node (lf 3227973) (lf 828744804337893390) (lf 3227973) (lf 3227973))) (node (node (lf 57727649128485) (lf 139648580960286) (lf 57727649128485) (lf 57727649128485)) (node (lf 57729796874249) (lf 1080981570527608886) (lf 57729796874249) (lf 57729796874249)) (node (lf 1144046262788341934) (lf 137999849750566) (lf 1144046262788341934) (lf 1144046262788341934)) (node (lf 3539325) (lf 8560226080294565445652) (lf 3539325) (lf 3539325)))) (node (node (node (lf 9597689991) (lf 13087703092) (lf 134151425392676) (lf 9597689991)) (node (lf 11363464594523139899412) (lf 9297969755648862617644) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 135804116164807) (lf 136353133035596) (lf 135804116164807) (lf 135804116164807)) (node (lf 136905775456441) (lf 16846274670) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1204243) (lf 15033983072) (lf 8560226106682844512324) (lf 1204243)) (node (lf 1564851) (lf 105564793733166) (lf 1564851) (lf 1564851)) (node (lf 14967038111) (lf 698134917183275016) (lf 14967038111) (lf 14967038111)) (node (lf 3359007) (lf 8560226073697495678984) (lf 3359007) (lf 3359007))) (node (node (lf 1581215) (lf 6715425577628246376478) (lf 1581215) (lf 1581215)) (node (lf 1630403) (lf 1008905279020580916) (lf 1630403) (lf 1630403)) (node (lf 15503777959) (lf 891797947900542990) (lf 15503777959) (lf 15503777959)) (node (lf 3342673) (lf 12349194254) (lf 3342673) (lf 3342673))) (node (node (lf 26941055131685) (lf 918828887084204072) (lf 26941055131685) (lf 26941055131685)) (node (lf 1044949476249747592) (lf 8265060184905422045248) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 16443662547) (lf 107762541953072) (lf 16443662547) (lf 16443662547)) (node (lf 819744752982736926) (lf 7231871356900223533078) (lf 819744752982736926) (lf 819744752982736926))))) (node (node (node (node (lf 1204357) (lf 98966985670696) (lf 114359276273686) (lf 1204357)) (node (lf 34637904994343) (lf 1008916274136809512) (lf 34637904994343) (lf 34637904994343)) (node (lf 990906280989720716) (lf 9150593972437638709312) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 1135043461982863540) (lf 138005085356148) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 7453250302387237781643) (lf 109956397858883) (lf 127554489745446) (lf 7453250302387237781643)) (node (lf 9002857885867424645268) (lf 918828887218683948) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 991305) (lf 1135024762163740750) (lf 991305) (lf 991305)) (node (lf 139104999932092) (lf 81372987424776) (lf 139104999932092) (lf 139104999932092))) (node (node (lf 2080563219) (lf 1135024764781297750) (lf 16509747308) (lf 2080563219)) (node (lf 8389107757) (lf 1116988373153202222) (lf 8389107757) (lf 8389107757)) (node (lf 1892547) (lf 1071941932593037320) (lf 1892547) (lf 1892547)) (node (lf 3457325) (lf 828752500785184780) (lf 3457325) (lf 3457325))) (node (node (lf 125906229502117) (lf 8265006123018195828766) (lf 125906229502117) (lf 125906229502117)) (node (lf 98531217785703672605851654) (lf 9372080995515052818484) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1117024664621449416) (lf 1130512368053829652) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3260777) (lf 738671705970737172) (lf 3260777) (lf 3260777)))) (node (node (node (lf 4630585349) (lf 878297596391964716) (lf 882795691481890852) (lf 4630585349)) (node (lf 855780147877691534) (lf 1966120) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 53331750395977) (lf 963880277192065096) (lf 53331750395977) (lf 53331750395977)) (node (lf 140204444672243) (lf 936857584546742342) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 25840603750411) (lf 13690830915) (lf 13288128560) (lf 25840603750411)) (node (lf 135802102669463) (lf 136350985551916) (lf 135802102669463) (lf 135802102669463)) (node (lf 2056395) (lf 139652339056726) (lf 2056395) (lf 2056395)) (node (lf 3195139) (lf 9002758780282980319240) (lf 3195139) (lf 3195139))) (node (node (lf 963857191810515078) (lf 918821190502776862) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 4228243487) (lf 9298167915131978907694) (lf 4228243487) (lf 4228243487)) (node (lf 7852564517) (lf 85221546786828) (lf 7852564517) (lf 7852564517)) (node (lf 3391803) (lf 8560172032700990390284) (lf 3391803) (lf 3391803))) (node (node (lf 819750800901554310) (lf 10603839518) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 44535120453641) (lf 963870381587415094) (lf 44535120453641) (lf 44535120453641)) (node (lf 13503516619794991923246) (lf 101166076878884) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3252619) (lf 891813891221798932) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13221798021) (lf 1144021519279570988) (lf 9076680879959936892964) (lf 13221798021)) (node (lf 92487031301390908245950482) (lf 783720898397323308) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1728595) (lf 9371954905720602493000) (lf 1728595) (lf 1728595)) (node (lf 9372063017957968363702) (lf 16846028880) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 783713206178758790) (lf 16107724878) (lf 13289062470) (lf 783713206178758790)) (node (lf 136352328261812) (lf 98967723868206) (lf 136352328261812) (lf 136352328261812)) (node (lf 6510338127) (lf 1144046261109768278) (lf 6510338127) (lf 6510338127)) (node (lf 3162383) (lf 12349145096) (lf 3162383) (lf 3162383))) (node (node (lf 156136825651220) (lf 9371720695450234617886) (lf 156136825651220) (lf 156136825651220)) (node (lf 175926223028284) (lf 9371810779537410097204) (lf 175926223028284) (lf 175926223028284)) (node (lf 7986798663) (lf 10403020812) (lf 7986798663) (lf 7986798663)) (node (lf 3162439) (lf 828752500919402510) (lf 3162439) (lf 3162439))) (node (node (lf 10920940892388331929636) (lf 9298122870339612098590) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 110514274869385) (lf 1080987068085829686) (lf 110514274869385) (lf 110514274869385)) (node (lf 16175186152) (lf 891803996086911014) (lf 16175186152) (lf 16175186152)) (node (lf 3441023) (lf 134150351650836) (lf 3441023) (lf 3441023)))) (node (node (node (lf 10134610055) (lf 918834390481076278) (lf 91266713255974) (lf 10134610055)) (node (lf 101716973740181) (lf 100067101294636) (lf 101716973740181) (lf 101716973740181)) (node (lf 122609976533143) (lf 9150593979034708475980) (lf 122609976533143) (lf 122609976533143)) (node (lf 136905708437688) (lf 5460866824533992112136) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 10134659219) (lf 16643981347) (lf 9076843027138708570180) (lf 10134659219)) (node (lf 1466539) (lf 9150449847353957941294) (lf 1466539) (lf 1466539)) (node (lf 1585320401457348688) (lf 738675560167014408) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3490079) (lf 127552476479496) (lf 3490079) (lf 3490079))) (node (node (lf 15033958558) (lf 8264952079822667284510) (lf 15033958558) (lf 15033958558)) (node (lf 11953940561512800755778) (lf 117659824472116) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 13282128667113555558440) (lf 1130531059349127182) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3391835) (lf 107761669537806) (lf 3391835) (lf 3391835))) (node (node (lf 59926672416805) (lf 918829986595848232) (lf 59926672416805) (lf 59926672416805)) (node (lf 13758980235) (lf 963875879145553984) (lf 13758980235) (lf 13758980235)) (node (lf 9224480056519836713138) (lf 127553751547952) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 10940039198) (lf 101165136478230) (lf 10940039198) (lf 10940039198))))) (node (node (node (node (lf 1204359) (lf 112161125400616) (lf 134150485868566) (lf 1204359)) (node (lf 25841409253391) (lf 963882476215304232) (lf 25841409253391) (lf 25841409253391)) (node (lf 44535523106831) (lf 1135039060378615872) (lf 44535523106831) (lf 44535523106831)) (node (lf 2023543) (lf 936856485035114564) (lf 2023543) (lf 2023543))) (node (node (lf 3020005381) (lf 13422362691) (lf 108863999754288) (lf 3020005381)) (node (lf 11437260579116744491030) (lf 1080976072298299436) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1827037) (lf 1135030259721961550) (lf 1827037) (lf 1827037)) (node (lf 14093884496544902529086) (lf 7674521149379438624776) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 5838725143) (lf 136355548954691) (lf 5838725143) (lf 5838725143)) (node (lf 16980123837) (lf 123156980039726) (lf 16980123837) (lf 16980123837)) (node (lf 1990851) (lf 1130538755527983112) (lf 1990851) (lf 1990851)) (node (lf 3178801) (lf 8781388846397831544844) (lf 3178801) (lf 3178801))) (node (node (lf 1026919682161262724) (lf 900806792127774750) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1035945575462789314) (lf 9150449851752004452406) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1126030764498567338) (lf 1130534358286712852) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3195245) (lf 8560027921910960783380) (lf 3195245) (lf 3195245)))) (node (node (node (lf 2483200005) (lf 918828887084204067) (lf 1098968476816900132) (lf 2483200005)) (node (lf 1071961176664227982) (lf 131955757334568) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1513262256791076936) (lf 117661166649416) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 140204444672215) (lf 108862053908550) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 43433863667727) (lf 1117004865827602499) (lf 127550597431344) (lf 43433863667727)) (node (lf 9076653869361651925142) (lf 9150548925446248644652) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510321741) (lf 139653010145376) (lf 6510321741) (lf 6510321741)) (node (lf 3318163) (lf 891787497708060680) (lf 3318163) (lf 3318163))) (node (node (lf 7896026205551422750854) (lf 131951998861342) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12953575599) (lf 1144046258425413678) (lf 12953575599) (lf 12953575599)) (node (lf 15638241445) (lf 1130511268005314572) (lf 15638241445) (lf 15638241445)) (node (lf 3408193) (lf 936825695555420172) (lf 3408193) (lf 3408193))) (node (node (lf 8486322024707295297670) (lf 1116979577060179998) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5436416069) (lf 1135007169977630774) (lf 5436416069) (lf 5436416069)) (node (lf 132507192058031) (lf 1130512369127571492) (lf 132507192058031) (lf 132507192058031)) (node (lf 3187075) (lf 1107986673335975956) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2617319431) (lf 11677491246) (lf 9002902910864219226148) (lf 2617319431)) (node (lf 12282388627) (lf 9297942734051098345516) (lf 12282388627) (lf 12282388627)) (node (lf 16309182611) (lf 963882476215320652) (lf 16309182611) (lf 16309182611)) (node (lf 9372058511608756486326) (lf 16846225512) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1171593) (lf 138551552344142) (lf 15570763880) (lf 1171593)) (node (lf 516139) (lf 9371756733043346669614) (lf 516139) (lf 516139)) (node (lf 6376054815) (lf 1135039062526099552) (lf 6376054815) (lf 6376054815)) (node (lf 3326223) (lf 882780301003620360) (lf 3326223) (lf 3326223))) (node (node (lf 1288063580368977934) (lf 783713201815928862) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 12953575609) (lf 918833285265195060) (lf 12953575609) (lf 12953575609)) (node (lf 16577798375) (lf 747682759824424974) (lf 16577798375) (lf 16577798375)) (node (lf 3293511) (lf 738668411462385678) (lf 3293511) (lf 3293511))) (node (node (lf 11745468587) (lf 9298167906335885885470) (lf 11745468587) (lf 11745468587)) (node (lf 128107132035269) (lf 1135039059707527222) (lf 128107132035269) (lf 128107132035269)) (node (lf 16175136976) (lf 91269867864102) (lf 16175136976) (lf 16175136976)) (node (lf 89620801413150) (lf 7231862349700968775702) (lf 89620801413150) (lf 89620801413150)))) (node (node (node (lf 13355901063) (lf 131953610481718) (lf 936849888703545382) (lf 13355901063)) (node (lf 103916265447589) (lf 9150404810258172526636) (lf 103916265447589) (lf 103916265447589)) (node (lf 1108007568553951382) (lf 1135039061183922252) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2056315) (lf 6124958618387998687240) (lf 2056315) (lf 2056315))) (node (node (lf 14161207443) (lf 16912769148) (lf 134153572876356) (lf 14161207443)) (node (lf 2056363) (lf 9150485876150976970798) (lf 2056363) (lf 2056363)) (node (lf 843877) (lf 137997836484616) (lf 843877) (lf 843877)) (node (lf 3227941) (lf 6051171644292049518604) (lf 3227941) (lf 3227941))) (node (node (lf 352291) (lf 7527091324072197799966) (lf 352291) (lf 352291)) (node (lf 11953940561512599404548) (lf 139650057355316) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 136905372803303) (lf 1130534357884059662) (lf 136905372803303) (lf 136905372803303)) (node (lf 3375457) (lf 8560226076996030562318) (lf 3375457) (lf 3375457))) (node (node (lf 90673421238059478307651620) (lf 963869282075574312) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 44535388872717) (lf 1144019866924728384) (lf 44535388872717) (lf 44535388872717)) (node (lf 68727329300533) (lf 130852286480432) (lf 68727329300533) (lf 68727329300533)) (node (lf 963857187447791646) (lf 882806692101259286) (lf 963857187447791646) (lf 963857187447791646)))))) (node (node (node (node (node (lf 90117) (lf 1144003926154002462) (lf 7674728322658879438870) (lf 90117)) (node (lf 103365704237220) (lf 131953609588776) (lf 103365704237220) (lf 103365704237220)) (node (lf 112713566560397) (lf 138551351017536) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104664576181) (lf 138001864130628) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 9740205152082650513412) (lf 12886237248) (lf 8560172046994641551398) (lf 9740205152082650513412)) (node (lf 134702591025301) (lf 8265006130714777223212) (lf 134702591025301) (lf 134702591025301)) (node (lf 794711) (lf 1966158) (lf 794711) (lf 794711)) (node (lf 2056435) (lf 8781289765007005958152) (lf 2056435) (lf 2056435))) (node (node (lf 434197) (lf 17046683715) (lf 130855172161606) (lf 434197)) (node (lf 4362575917) (lf 1080976072432517166) (lf 4362575917) (lf 4362575917)) (node (lf 1892581) (lf 891797947497889800) (lf 1892581) (lf 1892581)) (node (lf 3227943) (lf 828743704692031500) (lf 3227943) (lf 3227943))) (node (node (lf 1466531) (lf 1080963976730689566) (lf 1466531) (lf 1466531)) (node (lf 8412634141899923931268) (lf 1080987067951611956) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 136904835899593) (lf 738675560972320788) (lf 136904835899593) (lf 136904835899593)) (node (lf 3162467) (lf 135249460641806) (lf 3162467) (lf 3162467)))) (node (node (node (lf 1335443) (lf 123156241842216) (lf 7305658340891777351716) (lf 1335443)) (node (lf 91277957943850287122169894) (lf 117653516173352) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 100949364644900102929465414) (lf 918844280381472840) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 66528440148023) (lf 138001863508036) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 13758472331) (lf 131954817695811) (lf 891820483057057840) (lf 13758472331)) (node (lf 101717107957927) (lf 131952938696748) (lf 101717107957927) (lf 101717107957927)) (node (lf 1827027) (lf 1135043453861691470) (lf 1827027) (lf 1827027)) (node (lf 1148555360443678942) (lf 9002749773083725561864) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 118208171532435) (lf 1144052854756982908) (lf 118208171532435) (lf 118208171532435)) (node (lf 4362592311) (lf 8265105211006091182126) (lf 4362592311) (lf 4362592311)) (node (lf 7852597349) (lf 698139315498287116) (lf 7852597349) (lf 7852597349)) (node (lf 3309875) (lf 91268860657676) (lf 3309875) (lf 3309875))) (node (node (lf 30239724199943) (lf 918821190637289502) (lf 30239724199943) (lf 30239724199943)) (node (lf 1646665) (lf 918834384776822838) (lf 1646665) (lf 1646665)) (node (lf 13429720636300764741676) (lf 891797948437413910) (lf 13429720636300764741676) (lf 13429720636300764741676)) (node (lf 3244399) (lf 91269397528596) (lf 3244399) (lf 3244399)))) (node (node (node (lf 11074084997) (lf 11544059948) (lf 1044936279626416164) (lf 11074084997)) (node (lf 35737416605737) (lf 1135030259721961512) (lf 35737416605737) (lf 35737416605737)) (node (lf 132506252353741) (lf 139651399532616) (lf 132506252353741) (lf 132506252353741)) (node (lf 140204310421719) (lf 13288824902) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 10671480971) (lf 639043) (lf 891820490707484740) (lf 10671480971)) (node (lf 136901614297269) (lf 9298167914032467279916) (lf 136901614297269) (lf 136901614297269)) (node (lf 1024093) (lf 139654620758136) (lf 1024093) (lf 1024093)) (node (lf 3547567) (lf 1098953083654111240) (lf 3547567) (lf 3547567))) (node (node (lf 153933104447496) (lf 7527046288075924013086) (lf 153933104447496) (lf 153933104447496)) (node (lf 17114325175) (lf 8264961099116549947444) (lf 17114325175) (lf 17114325175)) (node (lf 7449944167) (lf 1130531059214909452) (lf 7449944167) (lf 7449944167)) (node (lf 3547567) (lf 828743704826249230) (lf 3547567) (lf 3547567))) (node (node (lf 57727649128487) (lf 16107421726) (lf 57727649128487) (lf 57727649128487)) (node (lf 57729259970569) (lf 136351656640566) (lf 57729259970569) (lf 57729259970569)) (node (lf 9372026984762366017710) (lf 11007123492) (lf 9372026984762366017710) (lf 9372026984762366017710)) (node (lf 3441021) (lf 107762072190996) (lf 3441021) (lf 3441021)))) (node (node (node (lf 2617434119) (lf 900818886352986164) (lf 9076843009546522525732) (lf 2617434119)) (node (lf 29140480991253) (lf 8264952087519248678956) (lf 29140480991253) (lf 29140480991253)) (node (lf 7986667543) (lf 117661435084876) (lf 7986667543) (lf 7986667543)) (node (lf 8121131113) (lf 2056300) (lf 8121131113) (lf 8121131113))) (node (node (lf 1712269) (lf 14362894422) (lf 7674737355146901635140) (lf 1712269)) (node (lf 1548459) (lf 1080963977804431406) (lf 1548459) (lf 1548459)) (node (lf 17114603743) (lf 1144050660901109880) (lf 17114603743) (lf 17114603743)) (node (lf 3473693) (lf 8560181037701221892104) (lf 3473693) (lf 3473693))) (node (node (lf 10671546511) (lf 9150368773764572102686) (lf 10671546511) (lf 10671546511)) (node (lf 614467) (lf 9371864822732938641460) (lf 614467) (lf 614467)) (node (lf 16040911015) (lf 138001058480142) (lf 16040911015) (lf 16040911015)) (node (lf 3178833) (lf 91268994875406) (lf 3178833) (lf 3178833))) (node (node (lf 15771984011) (lf 9298275992726942973982) (lf 15771984011) (lf 15771984011)) (node (lf 936859236700815496) (lf 8265042170506912530496) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 7986896979) (lf 16845684774) (lf 7986896979) (lf 7986896979)) (node (lf 783715955963707422) (lf 90170020102166) (lf 783715955963707422) (lf 783715955963707422))))) (node (node (node (node (lf 77978150488493595035746308) (lf 107213926793256) (lf 108861718052886) (lf 77978150488493595035746308)) (node (lf 103365704188044) (lf 109956397858856) (lf 103365704188044) (lf 103365704188044)) (node (lf 936861435992506508) (lf 9298122889031309770816) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 139104664461493) (lf 138004280049768) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1006739467) (lf 1116998268757737507) (lf 8560226090190170095654) (lf 1006739467)) (node (lf 9002857885867424759956) (lf 7527172396562072010796) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 8120967241) (lf 1008923970718318670) (lf 8120967241) (lf 8120967241)) (node (lf 14020088513050138345532) (lf 7231790284410349322248) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 98966046916740) (lf 131955757334595) (lf 127557308317776) (lf 98966046916740)) (node (lf 499765) (lf 963865983540903982) (lf 499765) (lf 499765)) (node (lf 1876131) (lf 1130531058946473992) (lf 1876131) (lf 1876131)) (node (lf 3457321) (lf 82472767504396) (lf 3457321) (lf 3457321))) (node (node (lf 88255274414891845003001860) (lf 864777995108745246) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 47834058006599) (lf 1117024661063794740) (lf 47834058006599) (lf 47834058006599)) (node (lf 1080992019110461640) (lf 138001058529300) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3178857) (lf 7674521155976508391444) (lf 3178857) (lf 3178857)))) (node (node (node (lf 872488965) (lf 139651063988264) (lf 9002758795676143108132) (lf 872488965)) (node (lf 131403384971431) (lf 139646433083432) (lf 131403384971431) (lf 131403384971431)) (node (lf 44535523156041) (lf 9150503904843137646664) (lf 44535523156041) (lf 44535523156041)) (node (lf 69826975162423) (lf 1130538759554515012) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 112711552835717) (lf 1144024269602144328) (lf 13153894448) (lf 112711552835717)) (node (lf 135802505339063) (lf 117659287601196) (lf 135802505339063) (lf 135802505339063)) (node (lf 1728715) (lf 16107880534) (lf 1728715) (lf 1728715)) (node (lf 9408965512754617893054) (lf 7231871349203642138632) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 118209782210711) (lf 810734797835272222) (lf 118209782210711) (lf 118209782210711)) (node (lf 4228309039) (lf 9371909855430677545006) (lf 4228309039) (lf 4228309039)) (node (lf 7315693637) (lf 1130493675819008012) (lf 7315693637) (lf 7315693637)) (node (lf 3408183) (lf 101164465881100) (lf 3408183) (lf 3408183))) (node (node (lf 88859811120685952352403462) (lf 9150503881753393463326) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 40136939708425) (lf 9298077847537477845046) (lf 40136939708425) (lf 40136939708425)) (node (lf 69826438291535) (lf 16845553686) (lf 69826438291535) (lf 69826438291535)) (node (lf 3228021) (lf 81371108605972) (lf 3228021) (lf 3228021)))) (node (node (node (lf 13221601413) (lf 1116987276527599660) (lf 7305793448880598712356) (lf 13221601413)) (node (lf 1466419) (lf 6715398563727063498796) (lf 1466419) (lf 1466419)) (node (lf 15101206729) (lf 1080987069293789256) (lf 15101206729) (lf 15101206729)) (node (lf 140204310192311) (lf 1071971070926241872) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 11745353871) (lf 117660831105102) (lf 13154844740) (lf 11745353871)) (node (lf 1116998273120780468) (lf 9298276000423524368428) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 138553499295948) (lf 9371954913417183887446) (lf 138553499295948) (lf 138553499295948)) (node (lf 3293449) (lf 936849886690279432) (lf 3293449) (lf 3293449))) (node (node (lf 4093812749) (lf 8264916051025648255006) (lf 4093812749) (lf 4093812749)) (node (lf 1581121) (lf 7896071253637961613364) (lf 1581121) (lf 1581121)) (node (lf 7986864231) (lf 1130534357749841932) (lf 7986864231) (lf 7986864231)) (node (lf 3260741) (lf 82472901722126) (lf 3260741) (lf 3260741))) (node (node (lf 57727112224777) (lf 8265105202209998159902) (lf 57727112224777) (lf 57727112224777)) (node (lf 7047028745) (lf 9150548930943806783542) (lf 7047028745) (lf 7047028745)) (node (lf 1144045712696983726) (lf 138001058676774) (lf 1144045712696983726) (lf 1144045712696983726)) (node (lf 3359103) (lf 114359142055956) (lf 3359103) (lf 3359103)))) (node (node (node (lf 10134560903) (lf 963869287243235380) (lf 101166210220070) (lf 10134560903)) (node (lf 11363716799950764785684) (lf 9371756731943835041836) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 118211661586583) (lf 138552156323916) (lf 118211661586583) (lf 118211661586583)) (node (lf 136905641238713) (lf 16846323828) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1543675923) (lf 1966243) (lf 9002947964452679057476) (lf 1543675923)) (node (lf 1564843) (lf 7896071250339426730030) (lf 1564843) (lf 1564843)) (node (lf 17114587295) (lf 1130480481410842632) (lf 17114587295) (lf 17114587295)) (node (lf 3408159) (lf 9002947931467330224136) (lf 3408159) (lf 3408159))) (node (node (lf 1843359) (lf 7527082316872943042590) (lf 1843359) (lf 1843359)) (node (lf 1663171) (lf 1116991671688085556) (lf 1663171) (lf 1663171)) (node (lf 1908841) (lf 1130512367651176462) (lf 1908841) (lf 1908841)) (node (lf 3293523) (lf 7305793436785970806798) (lf 3293523) (lf 3293523))) (node (node (lf 24741897609229) (lf 1008900880973791272) (lf 24741897609229) (lf 24741897609229)) (node (lf 1044949476249731208) (lf 9150503900445091135552) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 16577880275) (lf 138001863180336) (lf 16577880275) (lf 16577880275)) (node (lf 900806791725080606) (lf 7674593214670058078230) (lf 900806791725080606) (lf 900806791725080606))))) (node (node (node (node (lf 1335429) (lf 100066497314856) (lf 127553416003606) (lf 1335429)) (node (lf 26941189316623) (lf 1117002666804314152) (lf 26941189316623) (lf 26941189316623)) (node (lf 61028331806795) (lf 9298167925027583557696) (lf 61028331806795) (lf 61028331806795)) (node (lf 1117027414004498612) (lf 2056376) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 1155085) (lf 109964249645128) (lf 130853024677926) (lf 1155085)) (node (lf 1499191) (lf 112161729380396) (lf 1499191) (lf 1499191)) (node (lf 778333) (lf 1144031961552699470) (lf 778333) (lf 778333)) (node (lf 1139548161054572732) (lf 828744803935240200) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 3691175955) (lf 1135024762163740739) (lf 3691175955) (lf 3691175955)) (node (lf 1024061) (lf 1135002771931119662) (lf 1024061) (lf 1024061)) (node (lf 1892515) (lf 1130534357481406472) (lf 1892515) (lf 1892515)) (node (lf 3359023) (lf 7231862344203410636812) (lf 3359023) (lf 3359023))) (node (node (lf 810742502000967812) (lf 1080969474288910366) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 98531217821732469624815622) (lf 105565330604086) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449976939) (lf 936833944576983060) (lf 7449976939) (lf 7449976939)) (node (lf 3309929) (lf 828752501322055700) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1409392645) (lf 810742501865848876) (lf 891802890870849572) (lf 1409392645)) (node (lf 1071961176664260774) (lf 16912449576) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 12396644407632502292552) (lf 1117002666804363336) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 136905775538391) (lf 1130517868967493702) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 43432789794827) (lf 13691805772) (lf 1044949469739221040) (lf 43432789794827)) (node (lf 135801968320663) (lf 139649520484396) (lf 135801968320663) (lf 135801968320663)) (node (lf 1663131) (lf 16107962464) (lf 1663131) (lf 1663131)) (node (lf 3219847) (lf 91268592222216) (lf 3219847) (lf 3219847))) (node (node (lf 963870386419851410) (lf 10603528222) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 8523341871) (lf 9371954891426951331886) (lf 8523341871) (lf 8523341871)) (node (lf 6778560549) (lf 137998104920076) (lf 6778560549) (lf 6778560549)) (node (lf 3506491) (lf 107761535320076) (lf 3506491) (lf 3506491))) (node (node (lf 1035927981531652258) (lf 963857187447881758) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 7047028807) (lf 1008906378532208694) (lf 7047028807) (lf 7047028807)) (node (lf 140203907735787) (lf 882795697320525860) (lf 140203907735787) (lf 140203907735787)) (node (lf 3277175) (lf 936849887495585812) (lf 3277175) (lf 3277175)))) (node (node (node (lf 7231862348606289805445) (lf 810743601377476654) (lf 8560181053094384680996) (lf 7231862348606289805445)) (node (lf 12282405043) (lf 7895990184446622285868) (lf 12282405043) (lf 12282405043)) (node (lf 12470512451469747699730) (lf 9372062992111659581512) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 9372063017957968232630) (lf 127553751580776) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 9597722761) (lf 136347495546915) (lf 114361558204496) (lf 9597722761)) (node (lf 516157) (lf 7896017207143898185774) (lf 516157) (lf 516157)) (node (lf 8523620447) (lf 9298276023513268551766) (lf 8523620447) (lf 8523620447)) (node (lf 3211535) (lf 7305793433487435923464) (lf 3211535) (lf 3211535))) (node (node (lf 156136825651212) (lf 6715398556030482104350) (lf 156136825651212) (lf 156136825651212)) (node (lf 1441187619047702576) (lf 7527172400960118521908) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7986798631) (lf 16845471756) (lf 7986798631) (lf 7986798631)) (node (lf 3211591) (lf 7231862345302922264590) (lf 3211591) (lf 3211591))) (node (node (lf 1400875) (lf 9371909846634584522782) (lf 1400875) (lf 1400875)) (node (lf 128107132035271) (lf 9150593966940080570422) (lf 128107132035271) (lf 128107132035271)) (node (lf 132507124957392) (lf 1130512369261789222) (lf 132507124957392) (lf 132507124957392)) (node (lf 3473791) (lf 6125057705276382412822) (lf 3473791) (lf 3473791)))) (node (node (node (lf 11208351879) (lf 12215148598) (lf 1098969576328527910) (lf 11208351879)) (node (lf 134702591025331) (lf 7896026213243641315372) (lf 134702591025331) (lf 134702591025331)) (node (lf 135804116066455) (lf 9298167931624653324364) (lf 135804116066455) (lf 135804116066455)) (node (lf 1121531563521933496) (lf 5534653800828964536328) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 12013707411) (lf 16644333688) (lf 127556503011396) (lf 12013707411)) (node (lf 1466523) (lf 7527172397661583638574) (lf 1466523) (lf 1466523)) (node (lf 15101321425) (lf 747682759421771784) (lf 15101321425) (lf 15101321425)) (node (lf 3522847) (lf 9127690248) (lf 3522847) (lf 3522847))) (node (node (lf 1335331) (lf 9150395795362336374814) (lf 1335331) (lf 1335331)) (node (lf 11953832472922519257092) (lf 123157382692916) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 108807751456828358694338600) (lf 85221681496078) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3490139) (lf 7674737325460087685134) (lf 3490139) (lf 3490139))) (node (node (lf 59926672416781) (lf 1008901980485435432) (lf 59926672416781) (lf 59926672416781)) (node (lf 1053954476615417994) (lf 1008911876090347584) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 2007157) (lf 138004279394352) (lf 2007157) (lf 2007157)) (node (lf 10603749406) (lf 936831191234248726) (lf 10603749406) (lf 10603749406))))) (node (node (node (node (lf 1335431) (lf 112163272884264) (lf 135249997512726) (lf 1335431)) (node (lf 61026049810471) (lf 1008918473160097832) (lf 61026049810471) (lf 61026049810471)) (node (lf 52232238784527) (lf 1144046259633373248) (lf 52232238784527) (lf 52232238784527)) (node (lf 69827109511283) (lf 1130517868833275972) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 5167489029) (lf 13423370312) (lf 114361557975088) (lf 5167489029)) (node (lf 11437512784544503578662) (lf 9371864818334892130348) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1810643) (lf 1144037459110920270) (lf 1810643) (lf 1810643)) (node (lf 14093884496544902398014) (lf 82472499068936) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 5838921751) (lf 138554572562556) (lf 5838921751) (lf 5838921751)) (node (lf 12685058221) (lf 16107552814) (lf 12685058221) (lf 12685058221)) (node (lf 1990819) (lf 10402988040) (lf 1990819) (lf 1990819)) (node (lf 3211569) (lf 9002749775282748817420) (lf 3211569) (lf 3211569))) (node (node (lf 8412526040113556504708) (lf 109961766567966) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 963880284776317062) (lf 900819986267308086) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 68726792478797) (lf 16845537300) (lf 68726792478797) (lf 68726792478797)) (node (lf 3244397) (lf 90169885884436) (lf 3244397) (lf 3244397)))) (node (node (node (lf 4630683653) (lf 918828892922937388) (lf 1107975676205858852) (lf 4630683653)) (node (lf 8781505959233624260750) (lf 1117010363385823272) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1513262256791060552) (lf 123158724870216) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 140204444672183) (lf 138001997725766) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 9961448981879698046982) (lf 1135019267223158860) (lf 15570108464) (lf 9961448981879698046982)) (node (lf 9076626847213796245654) (lf 9298122878036193493036) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8389402717) (lf 16644964472) (lf 8389402717) (lf 8389402717)) (node (lf 3326211) (lf 936823494652854280) (lf 3326211) (lf 3326211))) (node (node (lf 1543675913) (lf 1116979577059868702) (lf 1543675913) (lf 1543675913)) (node (lf 12953575583) (lf 9372062977818008420398) (lf 12953575583) (lf 12953575583)) (node (lf 16443547845) (lf 891797947766325260) (lf 16443547845) (lf 16443547845)) (node (lf 3440961) (lf 114358605185036) (lf 3440961) (lf 3440961))) (node (node (lf 26940786663461) (lf 1134993975838097438) (lf 26940786663461) (lf 26940786663461)) (node (lf 57729796874309) (lf 1144014369366589494) (lf 57729796874309) (lf 57729796874309)) (node (lf 140203907735727) (lf 1044925283906158628) (lf 140203907735727) (lf 140203907735727)) (node (lf 3219847) (lf 12349243412) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4764803079) (lf 963865988708352046) (lf 9076689887159191650340) (lf 4764803079)) (node (lf 16308953267) (lf 9371729710346070769708) (lf 16308953267) (lf 16308953267)) (node (lf 1089988771729391762) (lf 1008918473160114252) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 2039929) (lf 130852286480492) (lf 2039929) (lf 2039929))) (node (node (lf 14026924169) (lf 139651063988302) (lf 1507436) (lf 14026924169)) (node (lf 417835) (lf 7527091332868290822190) (lf 417835) (lf 417835)) (node (lf 8523604047) (lf 1144046261780856928) (lf 8523604047) (lf 8523604047)) (node (lf 3424537) (lf 9002893888271801679880) (lf 3424537) (lf 3424537))) (node (node (lf 1288081172555022350) (lf 95668115193886) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 12953559225) (lf 112162266251316) (lf 12953559225) (lf 12953559225)) (node (lf 15638257863) (lf 1130494775464869902) (lf 15638257863) (lf 15638257863)) (node (lf 3342663) (lf 8781388847497343172622) (lf 3342663) (lf 3342663))) (node (node (lf 11611234443) (lf 9371954882630858309662) (lf 11611234443) (lf 11611234443)) (node (lf 114912455598217) (lf 9298276005921082507318) (lf 114912455598217) (lf 114912455598217)) (node (lf 1990771) (lf 137999850242086) (lf 1990771) (lf 1990771)) (node (lf 136350381572163) (lf 7305649325995941199894) (lf 136350381572163) (lf 136350381572163)))) (node (node (node (lf 13356032135) (lf 1116992774085738550) (lf 1044936279760633894) (lf 13356032135)) (node (lf 103916265447573) (lf 9371765739143089799212) (lf 103916265447573) (lf 103916265447573)) (node (lf 1108003719927611542) (lf 1144046260438679628) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1024123) (lf 639585917098639368) (lf 1024123) (lf 1024123))) (node (node (lf 7748434236364146507923) (lf 16912449603) (lf 8560226107782356140102) (lf 7748434236364146507923)) (node (lf 2056347) (lf 918829986730311726) (lf 2056347) (lf 2056347)) (node (lf 876645) (lf 101165472743432) (lf 876645) (lf 876645)) (node (lf 3309861) (lf 78074720927756) (lf 3309861) (lf 3309861))) (node (node (lf 417827) (lf 819741998834958366) (lf 417827) (lf 417827)) (node (lf 125907840344261) (lf 8265105214304626065460) (lf 125907840344261) (lf 125907840344261)) (node (lf 132506789404873) (lf 1130537656418992142) (lf 132506789404873) (lf 132506789404873)) (node (lf 3408225) (lf 114358739402766) (lf 3408225) (lf 3408225))) (node (node (lf 90673421238059478307651596) (lf 1008905279020367912) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 59928820162573) (lf 117660629778496) (lf 59928820162573) (lf 59928820162573)) (node (lf 13724936103172250681444) (lf 138004682096688) (lf 13724936103172250681444) (lf 13724936103172250681444)) (node (lf 131952335372318) (lf 891813891356016662) (lf 131952335372318) (lf 131952335372318)))))) (node (node (node (node (node (lf 286725) (lf 1144021518340046878) (lf 8560172038198548529174) (lf 286725)) (node (lf 95119165653132) (lf 963875879145439272) (lf 95119165653132) (lf 95119165653132)) (node (lf 114912724033677) (lf 139650862661696) (lf 114912724033677) (lf 114912724033677)) (node (lf 139104933028069) (lf 108864000450630) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 13490004103) (lf 12885450816) (lf 107763280150566) (lf 13490004103)) (node (lf 134702322458773) (lf 1080969475228434476) (lf 134702322458773) (lf 134702322458773)) (node (lf 8120885321) (lf 16643981390) (lf 8120885321) (lf 8120885321)) (node (lf 2056427) (lf 78074452492296) (lf 2056427) (lf 2056427))) (node (node (lf 98966046916740) (lf 17047249022) (lf 134153707094086) (lf 98966046916740)) (node (lf 532541) (lf 9150503890549486485550) (lf 532541) (lf 532541)) (node (lf 1925349) (lf 1130512367248523272) (lf 1925349) (lf 1925349)) (node (lf 3260711) (lf 7231790286609372577804) (lf 3260711) (lf 3260711))) (node (node (lf 1351717) (lf 9150404802561591132190) (lf 1351717) (lf 1351717)) (node (lf 1026930679425286276) (lf 9150593965840568942644) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 136905372803273) (lf 747682760227078164) (lf 136905372803273) (lf 136905372803273)) (node (lf 3195235) (lf 6124994653782087483412) (lf 3195235) (lf 3195235)))) (node (node (node (lf 1597587) (lf 136350381572136) (lf 8560036937906308562980) (lf 1597587)) (node (lf 91277957880799342247591950) (lf 123151745400872) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 100948774286038799349235726) (lf 112163608428616) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 69826975260759) (lf 1071964473856475204) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 11610988677) (lf 1117002666804314179) (lf 936856480001851440) (lf 11610988677)) (node (lf 135802102669491) (lf 1116987273641574444) (lf 135802102669491) (lf 135802102669491)) (node (lf 1827019) (lf 1144050653250650190) (lf 1827019) (lf 1827019)) (node (lf 1148555360443678910) (lf 90169080578056) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 118209782145171) (lf 1144052856904466556) (lf 118209782145171) (lf 118209782145171)) (node (lf 4362592303) (lf 1080981569990737966) (lf 4362592303) (lf 4362592303)) (node (lf 7047258181) (lf 1130484879725854732) (lf 7047258181) (lf 7047258181)) (node (lf 3391797) (lf 101164465389580) (lf 3391797) (lf 3391797))) (node (node (lf 56628540203047) (lf 112160789856286) (lf 56628540203047) (lf 56628540203047)) (node (lf 44535120453701) (lf 112162400469046) (lf 44535120453701) (lf 44535120453701)) (node (lf 1957999) (lf 1071941933532561430) (lf 1957999) (lf 1957999)) (node (lf 3285391) (lf 101165002260500) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13221568645) (lf 963864889196724268) (lf 101166076493860) (lf 13221568645)) (node (lf 11215908654132681343016) (lf 1144037459110920232) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 15101206733) (lf 8265105225299742343240) (lf 15101206733) (lf 15101206733)) (node (lf 140204310421687) (lf 16845946950) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 11745222795) (lf 1597518) (lf 936856486981271620) (lf 11745222795)) (node (lf 136902151184567) (lf 9371954890327439704108) (lf 136902151184567) (lf 136902151184567)) (node (lf 15101305037) (lf 139654889193596) (lf 15101305037) (lf 15101305037)) (node (lf 3178761) (lf 9127198728) (lf 3178761) (lf 3178761))) (node (node (lf 1302683) (lf 774706002561171486) (lf 1302683) (lf 1302683)) (node (lf 12819226783) (lf 9150404814656219037748) (lf 12819226783) (lf 12819226783)) (node (lf 7986815079) (lf 85221547278348) (lf 7986815079) (lf 7986815079)) (node (lf 3178821) (lf 81373390077966) (lf 3178821) (lf 3178821))) (node (node (lf 57727112241161) (lf 136350046027806) (lf 57727112241161) (lf 57727112241161)) (node (lf 7047094345) (lf 139650191573046) (lf 7047094345) (lf 7047094345)) (node (lf 1080995317913796782) (lf 16845668388) (lf 1080995317913796782) (lf 1080995317913796782)) (node (lf 3473789) (lf 7674737328758622568468) (lf 3473789) (lf 3473789)))) (node (node (node (lf 4764917767) (lf 12080930868) (lf 127554355527716) (lf 4764917767)) (node (lf 64324987412517) (lf 1080962878158569516) (lf 64324987412517) (lf 64324987412517)) (node (lf 65426781003799) (lf 123158993305676) (lf 65426781003799) (lf 65426781003799)) (node (lf 136905775554793) (lf 1130537662861443182) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1712265) (lf 15033720928) (lf 8560181070686570725444) (lf 1712265)) (node (lf 1548443) (lf 9150404811357684154414) (lf 1548443) (lf 1548443)) (node (lf 15101321375) (lf 1144052859924365436) (lf 15101321375) (lf 15101321375)) (node (lf 3490077) (lf 891787500258377736) (lf 3490077) (lf 3490077))) (node (node (lf 14966579351) (lf 9297942726354516951070) (lf 14966579351) (lf 14966579351)) (node (lf 680003) (lf 12080234548) (lf 680003) (lf 680003)) (node (lf 16577781959) (lf 882790748645785614) (lf 16577781959) (lf 16577781959)) (node (lf 3211601) (lf 101164599607310) (lf 3211601) (lf 3211601))) (node (node (lf 8633859947400709554314) (lf 9372062969021915398174) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8560226109437932765320) (lf 112163071557696) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7986896947) (lf 12349300784) (lf 7986896947) (lf 7986896947)) (node (lf 783713201077731358) (lf 747680004737122326) (lf 783713201077731358) (lf 783713201077731358))))) (node (node (node (node (lf 1106053) (lf 95668450738216) (lf 8560226081394077073430) (lf 1106053)) (node (lf 1433647) (lf 13422362664) (lf 1433647) (lf 1433647)) (node (lf 990906280989769868) (lf 9371909865326282195008) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 1135043461982863588) (lf 16845832300) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 9597722763) (lf 918844280247222339) (lf 9076734924254977064998) (lf 9597722763)) (node (lf 9002839869819446395028) (lf 900814488709169196) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 794697) (lf 131955757334606) (lf 794697) (lf 794697)) (node (lf 139105000128732) (lf 7305577260705321746440) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 12080816260) (lf 1117010366271782998) (lf 13959528528) (lf 12080816260)) (node (lf 8389107765) (lf 1008901980485697582) (lf 8389107765) (lf 8389107765)) (node (lf 1925351) (lf 85221278842888) (lf 1925351) (lf 1925351)) (node (lf 3309867) (lf 6125057699778824273932) (lf 3309867) (lf 3309867))) (node (node (lf 88255274414894044026257412) (lf 105563719991326) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 98531217821735768226848834) (lf 1135039059573309492) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1117020816129425608) (lf 882790749048438804) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3211625) (lf 82473304375316) (lf 3211625) (lf 3211625)))) (node (node (node (lf 1409359877) (lf 783720896249823267) (lf 91270471270436) (lf 1409359877)) (node (lf 131404458746023) (lf 14362001448) (lf 131404458746023) (lf 131404458746023)) (node (lf 53331750412365) (lf 9371864833728054919240) (lf 53331750412365) (lf 53331750412365)) (node (lf 69826975031351) (lf 13154607172) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 918828891447050372) (lf 112163272900684) (lf 936857579513495600) (lf 918828891447050372)) (node (lf 101717107859607) (lf 123156845821996) (lf 101717107859607) (lf 101717107859607)) (node (lf 2056403) (lf 136353804124246) (lf 2056403) (lf 2056403)) (node (lf 3162371) (lf 7674593206973476683784) (lf 3162371) (lf 3162371))) (node (node (lf 118209782145159) (lf 819741997224230942) (lf 118209782145159) (lf 118209782145159)) (node (lf 4228309023) (lf 1080987067548958766) (lf 4228309023) (lf 4228309023)) (node (lf 7315693605) (lf 747682759690207244) (lf 7315693605) (lf 7315693605)) (node (lf 3424567) (lf 12349177868) (lf 3424567) (lf 3424567))) (node (node (lf 100617059360903) (lf 9298077834343338311710) (lf 100617059360903) (lf 100617059360903)) (node (lf 5436416071) (lf 9371864823832450269238) (lf 5436416071) (lf 5436416071)) (node (lf 69826438291503) (lf 747687708499165220) (lf 69826438291503) (lf 69826438291503)) (node (lf 3277173) (lf 9932505108) (lf 3277173) (lf 3277173)))) (node (node (node (lf 11074183301) (lf 1135001675037114412) (lf 8560172045895129923620) (lf 11074183301)) (node (lf 3691421747) (lf 7379481350381815316524) (lf 3691421747) (lf 3691421747)) (node (lf 16174948553) (lf 9150593976835685220424) (lf 16174948553) (lf 16174948553)) (node (lf 135805189939383) (lf 1098992668690514000) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 96217938911371) (lf 16106766371) (lf 936857586492899398) (lf 96217938911371)) (node (lf 136351858475188) (lf 9372062976718496792620) (lf 136351858475188) (lf 136351858475188)) (node (lf 1826911) (lf 1117024663345496150) (lf 1826911) (lf 1826911)) (node (lf 3326217) (lf 1044936277747367944) (lf 3326217) (lf 3326217))) (node (node (lf 6241296397) (lf 1080958479172468766) (lf 6241296397) (lf 6241296397)) (node (lf 1441187619047702576) (lf 8265006135112823734324) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7449927751) (lf 1130537656284774412) (lf 7449927751) (lf 7449927751)) (node (lf 3293509) (lf 6125057700878335901710) (lf 3293509) (lf 3293509))) (node (node (lf 57727649128457) (lf 1080981568916996126) (lf 57727649128457) (lf 57727649128457)) (node (lf 114912455614661) (lf 9298122883533751631926) (lf 114912455614661) (lf 114912455614661)) (node (lf 132507192074449) (lf 882796796832153638) (lf 132507192074449) (lf 132507192074449)) (node (lf 3383707) (lf 127553281785876) (lf 3383707) (lf 3383707)))) (node (node (node (lf 11208302727) (lf 1008905283517022260) (lf 936839987327270950) (lf 11208302727)) (node (lf 11363716799950764670996) (lf 7084369473998944649260) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 135804116164759) (lf 139651667968076) (lf 135804116164759) (lf 135804116164759)) (node (lf 136905708437736) (lf 16510050422) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 3422724115) (lf 1966147) (lf 114362363281476) (lf 3422724115)) (node (lf 1564827) (lf 8265006131814288850990) (lf 1564827) (lf 1564827)) (node (lf 1843297) (lf 1130481580922486792) (lf 1843297) (lf 1843297)) (node (lf 3440927) (lf 114358336749576) (lf 3440927) (lf 3440927))) (node (node (lf 15101075615) (lf 98966650126366) (lf 15101075615) (lf 15101075615)) (node (lf 1728707) (lf 1135006070466002996) (lf 1728707) (lf 1728707)) (node (lf 13282196222757368004680) (lf 936833944174329870) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3342675) (lf 7674728318260832927758) (lf 3342675) (lf 3342675))) (node (node (lf 59926403964941) (lf 131952938418216) (lf 59926403964941) (lf 59926403964941)) (node (lf 5302231115) (lf 9371864829330008408128) (lf 5302231115) (lf 5302231115)) (node (lf 16577880243) (lf 138001997414448) (lf 16577880243) (lf 16577880243)) (node (lf 900827138461597726) (lf 9076545764274534137878) (lf 900827138461597726) (lf 900827138461597726))))) (node (node (node (node (lf 1597573) (lf 109955994943523) (lf 10067214358) (lf 1597573)) (node (lf 61026184060967) (lf 1144024264971190312) (lf 61026184060967) (lf 61026184060967)) (node (lf 44535523139599) (lf 9371954901322555981888) (lf 44535523139599) (lf 44535523139599)) (node (lf 1135041812513980596) (lf 891820488761327684) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 3020005387) (lf 13422362659) (lf 134151559610406) (lf 3020005387)) (node (lf 65424633258007) (lf 7896125292435443646508) (lf 65424633258007) (lf 65424633258007)) (node (lf 1007709) (lf 131956428505166) (lf 1007709) (lf 1007709)) (node (lf 2089087) (lf 7231799291609604079624) (lf 2089087) (lf 2089087))) (node (node (lf 2080563207) (lf 1135024766928781398) (lf 2080563207) (lf 2080563207)) (node (lf 12953559221) (lf 1144009971320078382) (lf 12953559221) (lf 12953559221)) (node (lf 1990891) (lf 1130537656016338952) (lf 1990891) (lf 1990891)) (node (lf 3457327) (lf 7305649320498383061004) (lf 3457327) (lf 3457327))) (node (node (lf 1026919682631049378) (lf 9150449838557864919070) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 127008023060679) (lf 7896071254737473241142) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040943819) (lf 1044920335634071572) (lf 16040943819) (lf 16040943819)) (node (lf 3342697) (lf 7231862348601457147924) (lf 3342697) (lf 3342697)))) (node (node (node (lf 2483134469) (lf 819749701120606252) (lf 1044925280483147812) (lf 2483134469)) (node (lf 1071952929991475342) (lf 17046683688) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1513254010252525640) (lf 1135017065582280776) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 136905775538359) (lf 1044943975603830854) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 25840603750407) (lf 963882476215304259) (lf 114356457701424) (lf 25840603750407)) (node (lf 7010591510958326464662) (lf 8265105209906579554348) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9224371956932425629850) (lf 136354475212896) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3227907) (lf 101164196954120) (lf 3227907) (lf 3227907))) (node (node (lf 963870385950048390) (lf 963857187447570462) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 8523341855) (lf 1117024660661141550) (lf 8523341855) (lf 8523341855)) (node (lf 16443580645) (lf 101165472776204) (lf 16443580645) (lf 16443580645)) (node (lf 3350935) (lf 108861046964236) (lf 3350935) (lf 3350935))) (node (node (lf 1035923583015338118) (lf 1008893184392675358) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 4899528713) (lf 131953609785398) (lf 4899528713) (lf 4899528713)) (node (lf 132507192090799) (lf 891802896575283236) (lf 132507192090799) (lf 132507192090799)) (node (lf 3342711) (lf 1044936278552674324) (lf 3342711) (lf 3342711)))) (node (node (node (lf 1006706695) (lf 107214061289518) (lf 891802893421166628) (lf 1006706695)) (node (lf 12148170899) (lf 8264925065921484406828) (lf 12148170899) (lf 12148170899)) (node (lf 16309215443) (lf 9372081006510169096264) (lf 16309215443) (lf 16309215443)) (node (lf 9150697582724241866934) (lf 138004279427176) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1171597) (lf 136352529055822) (lf 13960151120) (lf 1171597)) (node (lf 499763) (lf 8264952088618760306734) (lf 499763) (lf 499763)) (node (lf 6510338079) (lf 9372081014206750490710) (lf 6510338079) (lf 6510338079)) (node (lf 3244303) (lf 7674728314962298044424) (lf 3244303) (lf 3244303))) (node (node (lf 1279072875734794252) (lf 7084333437505344225310) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 175926223028272) (lf 109963242962996) (lf 175926223028272) (lf 175926223028272)) (node (lf 6912794663) (lf 1130485979371716622) (lf 6912794663) (lf 6912794663)) (node (lf 3227975) (lf 7305649321597894688782) (lf 3227975) (lf 3227975))) (node (node (lf 3154485291) (lf 1080987066475216926) (lf 3154485291) (lf 3154485291)) (node (lf 114912455614601) (lf 9371954895824997842998) (lf 114912455614601) (lf 114912455614601)) (node (lf 16175186128) (lf 1044926383417786406) (lf 16175186128) (lf 16175186128)) (node (lf 3506559) (lf 738672805482364950) (lf 3506559) (lf 3506559)))) (node (node (node (lf 13355835527) (lf 12214362166) (lf 11140464678) (lf 13355835527)) (node (lf 134702322573477) (lf 8264961094718503436332) (lf 134702322573477) (lf 134702322573477)) (node (lf 1108007568553951430) (lf 9371954907919625748556) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 136905708339384) (lf 630578717843881992) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 14161191059) (lf 16643981379) (lf 13154222148) (lf 14161191059)) (node (lf 2056371) (lf 900815588220796974) (lf 2056371) (lf 2056371)) (node (lf 15101305041) (lf 1130494775062216712) (lf 15101305041) (lf 15101305041)) (node (lf 3178789) (lf 130851011411976) (lf 3178789) (lf 3178789))) (node (node (lf 303139) (lf 9297969747952281223198) (lf 303139) (lf 303139)) (node (lf 97926681079912863791333380) (lf 16107601972) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 13282196222757367775272) (lf 137998239629326) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3539291) (lf 8560181040999756775438) (lf 3539291) (lf 3539291))) (node (node (lf 59926403915789) (lf 900818886352863272) (lf 59926403915789) (lf 59926403915789)) (node (lf 1679437) (lf 131954280874048) (lf 1679437) (lf 1679437)) (node (lf 68727597867123) (lf 10402758704) (lf 68727597867123) (lf 68727597867123)) (node (lf 13087522846) (lf 1107967979624464406) (lf 13087522846) (lf 13087522846))))) (node (node (node (node (lf 1597575) (lf 1335336) (lf 747687701318516772) (lf 1597575)) (node (lf 34637770711055) (lf 131955086164008) (lf 34637770711055) (lf 34637770711055)) (node (lf 61028331806735) (lf 9298276011418640646208) (lf 61028331806735) (lf 61028331806735)) (node (lf 69827109511271) (lf 1044942876092203076) (lf 69827109511271) (lf 69827109511271))) (node (node (lf 5167751181) (lf 963880277192015907) (lf 127555697705008) (lf 5167751181)) (node (lf 11437512784544503578646) (lf 11543363628) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1810635) (lf 136355548954702) (lf 1810635) (lf 1810635)) (node (lf 14093884496544365527102) (lf 738665108900970504) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 47830836371475) (lf 138554572824700) (lf 47830836371475) (lf 47830836371475)) (node (lf 16980091061) (lf 136351119769646) (lf 16980091061) (lf 16980091061)) (node (lf 8929278100447367282850) (lf 16845438984) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3244337) (lf 9076536751577721241612) (lf 3244337) (lf 3244337))) (node (node (lf 1368103) (lf 7896107270340352737310) (lf 1368103) (lf 1368103)) (node (lf 1035937878814244998) (lf 109963377180726) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 68726792478765) (lf 738675561106538518) (lf 68726792478765) (lf 68726792478765)) (node (lf 3309933) (lf 828753600833699860) (lf 3309933) (lf 3309933)))) (node (node (node (lf 4630814725) (lf 918841537910636588) (lf 11006246948) (lf 4630814725)) (node (lf 26941189365801) (lf 1135024762163740712) (lf 26941189365801) (lf 26941189365801)) (node (lf 123709085556937) (lf 16107765832) (lf 123709085556937) (lf 123709085556937)) (node (lf 136905775440087) (lf 1071965573368102982) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 9961593097067773902854) (lf 1144026466477916236) (lf 15972810800) (lf 9961593097067773902854)) (node (lf 9076653869361651826838) (lf 9371909854331165917228) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 794717) (lf 16913399932) (lf 794717) (lf 794717)) (node (lf 3350935) (lf 1044909887320358920) (lf 3350935) (lf 3350935))) (node (node (lf 188437) (lf 6420241643651337650206) (lf 188437) (lf 188437)) (node (lf 17114341567) (lf 9372080992216517935150) (lf 17114341567) (lf 17114341567)) (node (lf 16443547813) (lf 1130512367516958732) (lf 16443547813) (lf 16443547813)) (node (lf 3473729) (lf 127552744914956) (lf 3473729) (lf 3473729))) (node (node (lf 22542605918217) (lf 1144001175227056158) (lf 22542605918217) (lf 22542605918217)) (node (lf 44535120437257) (lf 117659958689846) (lf 44535120437257) (lf 44535120437257)) (node (lf 140203773485231) (lf 90170356236324) (lf 140203773485231) (lf 140203773485231)) (node (lf 3375485) (lf 7305793440084505690132) (lf 3375485) (lf 3375485)))) (node (node (node (lf 1543626759) (lf 131953073610798) (lf 108862657576996) (lf 1543626759)) (node (lf 16308920467) (lf 6715425585324827770924) (lf 16308920467) (lf 16308920467)) (node (lf 1761367) (lf 131955086180428) (lf 1761367) (lf 1761367)) (node (lf 66528440393833) (lf 138004682096748) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1712271) (lf 14362001443) (lf 15973417070) (lf 1712271)) (node (lf 11585104751533025017898) (lf 100067235512366) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 6375989279) (lf 9372063005305799114848) (lf 6375989279) (lf 6375989279)) (node (lf 3375389) (lf 9076680864566774104072) (lf 3375389) (lf 3375389))) (node (node (lf 1288081174635470870) (lf 7895990176750040891422) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 106115624304824) (lf 7896125296833490157620) (lf 106115624304824) (lf 106115624304824)) (node (lf 15638257831) (lf 85221681004558) (lf 15638257831) (lf 15638257831)) (node (lf 3457357) (lf 9002749776382260445198) (lf 3457357) (lf 3457357))) (node (node (lf 15772000427) (lf 1117024659587399710) (lf 15772000427) (lf 15772000427)) (node (lf 128106595131529) (lf 9372062982216054931510) (lf 128106595131529) (lf 128106595131529)) (node (lf 7986913395) (lf 1071947981182058534) (lf 7986913395) (lf 7986913395)) (node (lf 89620801191966) (lf 8560027923010472411158) (lf 89620801191966) (lf 89620801191966)))) (node (node (node (lf 7305658333200028598407) (lf 1135007172595253302) (lf 12349390886) (lf 7305658333200028598407)) (node (lf 134702859493557) (lf 7379562415175108132908) (lf 134702859493557) (lf 134702859493557)) (node (lf 1108007568553853078) (lf 9372062994310682837068) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1040507) (lf 828740405888663560) (lf 1040507) (lf 1040507))) (node (node (lf 1220629) (lf 16913031292) (lf 114362497499206) (lf 1220629)) (node (lf 9224227824150015983770) (lf 112161863598126) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 942181) (lf 138001058430984) (lf 942181) (lf 942181)) (node (lf 3326245) (lf 5534689831825006821388) (lf 3326245) (lf 3326245))) (node (node (lf 1351843) (lf 100066161770526) (lf 1351843) (lf 1351843)) (node (lf 112713432342661) (lf 1080981570393391156) (lf 112713432342661) (lf 112713432342661)) (node (lf 136904835915977) (lf 1130538755930636302) (lf 136904835915977) (lf 136904835915977)) (node (lf 3490145) (lf 127552879132686) (lf 3490145) (lf 3490145))) (node (node (lf 95119232770189) (lf 12214255656) (lf 95119232770189) (lf 95119232770189)) (node (lf 59929625468997) (lf 123158187999296) (lf 59929625468997) (lf 59929625468997)) (node (lf 13724918087124272316468) (lf 1269808) (lf 13724918087124272316468) (lf 13724918087124272316468)) (node (lf 131951999082526) (lf 936849887629803542) (lf 131951999082526) (lf 131951999082526)))))) (node (node (node (node (node (lf 90119) (lf 94568939094056) (lf 107762206408726) (lf 90119)) (node (lf 103365704237196) (lf 1008911876090232872) (lf 103365704237196) (lf 103365704237196)) (node (lf 990906280989769924) (lf 1080981571198697536) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 139104933028021) (lf 138001998348358) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 13490004101) (lf 13087801408) (lf 7674737338654227218470) (lf 13490004101)) (node (lf 6936804533563976614036) (lf 9150449846254446313516) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 712777) (lf 16912449614) (lf 712777) (lf 712777)) (node (lf 2072701) (lf 6124985639985762959368) (lf 2072701) (lf 2072701))) (node (node (lf 10000416900) (lf 131955757334563) (lf 135253218738246) (lf 10000416900)) (node (lf 8389140541) (lf 9371864819434403758126) (lf 8389140541) (lf 8389140541)) (node (lf 1990885) (lf 936833943771676680) (lf 1990885) (lf 1990885)) (node (lf 3309863) (lf 6051207673089068548108) (lf 3309863) (lf 3309863))) (node (node (lf 29140078370853) (lf 9297978755151535980574) (lf 29140078370853) (lf 29140078370853)) (node (lf 1026932878448541828) (lf 9298167918430513791028) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 9150666052579048063176) (lf 1130494775867523092) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3260771) (lf 675621311187435540) (lf 3260771) (lf 3260771)))) (node (node (node (lf 7158066364012550996100) (lf 138549404860456) (lf 747687705345048612) (lf 7158066364012550996100)) (node (lf 91277957943850287122169870) (lf 136347495546920) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 100949364644900102929465358) (lf 8265060189303468556360) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 69826975260727) (lf 1130534361507938372) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 13758472325) (lf 1135017065582231619) (lf 1044942872669356080) (lf 13758472325)) (node (lf 105015777091751) (lf 1135001672419491884) (lf 105015777091751) (lf 105015777091751)) (node (lf 2056415) (lf 1144052852273938510) (lf 2056415) (lf 2056415)) (node (lf 1148555360443547838) (lf 747672308155727880) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 100615985488007) (lf 774706000279437342) (lf 100615985488007) (lf 100615985488007)) (node (lf 4362592287) (lf 9150548926545760272430) (lf 4362592287) (lf 4362592287)) (node (lf 7047258149) (lf 698140415009931276) (lf 7047258149) (lf 7047258149)) (node (lf 3424565) (lf 936825693676109836) (lf 3424565) (lf 3424565))) (node (node (lf 88859811084653856798556166) (lf 7896125284738862252062) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 4899528773) (lf 7896125297933001785398) (lf 4899528773) (lf 4899528773)) (node (lf 69826438324303) (lf 10403102742) (lf 69826438324303) (lf 69826438324303)) (node (lf 3482023) (lf 882786895388868628) (lf 3482023) (lf 3482023)))) (node (node (node (lf 10000375941) (lf 131952939393068) (lf 1071957877390688292) (lf 10000375941)) (node (lf 1369121227842879528) (lf 138554572242984) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 16174948557) (lf 9150548940839411433544) (lf 16174948557) (lf 16174948557)) (node (lf 140204310323415) (lf 1044949473161969744) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 10671480967) (lf 117653516173347) (lf 1044942878038360132) (lf 10671480967)) (node (lf 136902151184565) (lf 1117024660526923820) (lf 136902151184565) (lf 136902151184565)) (node (lf 16980386013) (lf 1080987070233313366) (lf 16980386013) (lf 16980386013)) (node (lf 3211529) (lf 882806691161735176) (lf 3211529) (lf 3211529))) (node (node (lf 1269907) (lf 94568603549726) (lf 1269907) (lf 1269907)) (node (lf 17114325167) (lf 9371765743541136310324) (lf 17114325167) (lf 17114325167)) (node (lf 7047274567) (lf 137998105411596) (lf 7047274567) (lf 7047274567)) (node (lf 3195205) (lf 6051207674188580175886) (lf 3195205) (lf 3195205))) (node (node (lf 26940786647049) (lf 138549069316126) (lf 26940786647049) (lf 26940786647049)) (node (lf 5436416009) (lf 8265105215404137693238) (lf 5436416009) (lf 5436416009)) (node (lf 1144046262788374702) (lf 91269867372582) (lf 1144046262788374702) (lf 1144046262788374702)) (node (lf 3506557) (lf 108861583835156) (lf 3506557) (lf 3506557)))) (node (node (node (lf 4765048839) (lf 12080144436) (lf 9076870031144286797860) (lf 4765048839)) (node (lf 64324987297813) (lf 9150395803058917769260) (lf 64324987297813) (lf 64324987297813)) (node (lf 65426780905495) (lf 16107798604) (lf 65426780905495) (lf 65426780905495)) (node (lf 136905775554745) (lf 1130538762373087342) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 114358739894408) (lf 15033172035) (lf 108864805060676) (lf 114358739894408)) (node (lf 2056381) (lf 9371765740242601426990) (lf 2056381) (lf 2056381)) (node (lf 17114587351) (lf 9372081032898448162936) (lf 17114587351) (lf 17114587351)) (node (lf 3522845) (lf 108860778528776) (lf 3522845) (lf 3522845))) (node (node (lf 8191210140077751713934) (lf 9371729702649489375262) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1614019) (lf 963869282075787316) (lf 1614019) (lf 1614019)) (node (lf 16577781927) (lf 1130511268139532302) (lf 16577781927) (lf 16577781927)) (node (lf 3244369) (lf 9529851918) (lf 3244369) (lf 3244369))) (node (node (lf 1417261) (lf 783720896249823272) (lf 1417261) (lf 1417261)) (node (lf 1044945627757707400) (lf 7896125303430559924288) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16577896691) (lf 16845832240) (lf 16577896691) (lf 16577896691)) (node (lf 810737553727979550) (lf 828753600967917590) (lf 810737553727979550) (lf 810737553727979550))))) (node (node (node (node (lf 1138821) (lf 107214061027368) (lf 9076734915458884042774) (lf 1138821)) (node (lf 26941189349415) (lf 963880277192015912) (lf 26941189349415) (lf 26941189349415)) (node (lf 990904631520952460) (lf 1080987068756918336) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 9298276040563618513076) (lf 130854233006190) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 11476787339) (lf 109956397858851) (lf 114360350015526) (lf 11476787339)) (node (lf 9002857884217955877012) (lf 109962706092076) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 991329) (lf 1117010363385823310) (lf 991329) (lf 991329)) (node (lf 139105000128700) (lf 7674512142180183867400) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 1237015) (lf 1117010363385823299) (lf 130855843250256) (lf 1237015)) (node (lf 499757) (lf 131953072914478) (lf 499757) (lf 499757)) (node (lf 1990887) (lf 137997836976136) (lf 1990887) (lf 1990887)) (node (lf 3391789) (lf 738667307924226060) (lf 3391789) (lf 3391789))) (node (node (lf 99517413499013) (lf 7896071241543333707806) (lf 99517413499013) (lf 99517413499013)) (node (lf 98530627489893313900199942) (lf 1144046258828066868) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1117024664621465800) (lf 891797948303196180) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3228009) (lf 6125057704176870785044) (lf 3228009) (lf 3228009)))) (node (node (node (lf 2483101701) (lf 783720904101576748) (lf 101166076002340) (lf 2483101701)) (node (lf 131403384938639) (lf 15033172008) (lf 131403384938639) (lf 131403384938639)) (node (lf 53331750412361) (lf 13422411848) (lf 53331750412361) (lf 53331750412361)) (node (lf 113038991888536552793096246) (lf 16845930564) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 1171471) (lf 13691543628) (lf 1044943972181000240) (lf 1171471)) (node (lf 135802102669479) (lf 16107536428) (lf 135802102669479) (lf 135802102669479)) (node (lf 1728667) (lf 138552827412566) (lf 1728667) (lf 1728667)) (node (lf 3187075) (lf 8781397851398063046664) (lf 3187075) (lf 3187075))) (node (node (lf 819742003734659206) (lf 864777994169024542) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 8523341879) (lf 9150593962542034059310) (lf 8523341879) (lf 8523341879)) (node (lf 7852564549) (lf 1130494775330652172) (lf 7852564549) (lf 7852564549)) (node (lf 3359035) (lf 7674728317161321299980) (lf 3359035) (lf 3359035))) (node (node (lf 127005875364007) (lf 9371864810638310735902) (lf 127005875364007) (lf 127005875364007)) (node (lf 57729796874311) (lf 12214452278) (lf 57729796874311) (lf 57729796874311)) (node (lf 69826438094895) (lf 90170355744804) (lf 69826438094895) (lf 69826438094895)) (node (lf 3309941) (lf 882806691967041556) (lf 3309941) (lf 3309941)))) (node (node (node (lf 13221666949) (lf 1144008874291871788) (lf 8781532974780047196196) (lf 13221666949)) (node (lf 7717969971) (lf 7527055302971760164908) (lf 7717969971) (lf 7717969971)) (node (lf 16175079633) (lf 9298167929425630068808) (lf 16175079633) (lf 16175079633)) (node (lf 9372063017957968363734) (lf 13959913552) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 96217938911367) (lf 16106766403) (lf 1044943977549987910) (lf 96217938911367)) (node (lf 136352328261814) (lf 7527082325669036064814) (lf 136352328261814) (lf 136352328261814)) (node (lf 6510338135) (lf 1135039061855010902) (lf 6510338135) (lf 6510338135)) (node (lf 3244301) (lf 101164197445640) (lf 3244301) (lf 3244301))) (node (node (lf 156134677839884) (lf 9150359766565317345310) (lf 156134677839884) (lf 156134677839884)) (node (lf 1441187619047702576) (lf 9150449850652492824628) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7449927719) (lf 1130538755796418572) (lf 7449927719) (lf 7449927719)) (node (lf 3342661) (lf 738668407435853838) (lf 3342661) (lf 3342661))) (node (node (lf 10920688686960707141640) (lf 9150548917749667250206) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 128106595147973) (lf 9371909859828724056118) (lf 128106595147973) (lf 128106595147973)) (node (lf 132507124957392) (lf 1130511269750145062) (lf 132507124957392) (lf 132507124957392)) (node (lf 3408255) (lf 9932996628) (lf 3408255) (lf 3408255)))) (node (node (node (lf 13355786375) (lf 1116991674574110772) (lf 1044926379994775590) (lf 13355786375)) (node (lf 101716973740197) (lf 819749695416352812) (lf 101716973740197) (lf 101716973740197)) (node (lf 135804653068487) (lf 1080987069562224716) (lf 135804653068487) (lf 135804653068487)) (node (lf 1121531563521933496) (lf 16846340214) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 5570207763) (lf 1966275) (lf 1044942872938086468) (lf 5570207763)) (node (lf 2056383) (lf 1080969475362652206) (lf 2056383) (lf 2056383)) (node (lf 6510338129) (lf 698140414741495816) (lf 6510338129) (lf 6510338129)) (node (lf 3473695) (lf 1044909887589253128) (lf 3473695) (lf 3473695))) (node (node (lf 1843393) (lf 7896017198347805163550) (lf 1843393) (lf 1843393)) (node (lf 1613893) (lf 1144013269854961716) (lf 1613893) (lf 1613893)) (node (lf 13282196222757368004648) (lf 1044920335231418382) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3359067) (lf 8560172033800502018062) (lf 3359067) (lf 3359067))) (node (node (lf 26941055082509) (lf 900815587817930792) (lf 26941055082509) (lf 26941055082509)) (node (lf 15772262603) (lf 12885540928) (lf 15772262603) (lf 15772262603)) (node (lf 16309182643) (lf 114359611818032) (lf 16309182643) (lf 16309182643)) (node (lf 10603487262) (lf 91269531746326) (lf 10603487262) (lf 10603487262))))) (node (node (node (node (lf 1138823) (lf 109962102112296) (lf 130851950936086) (lf 1138823)) (node (lf 61026184060943) (lf 13690830888) (lf 61026184060943) (lf 61026184060943)) (node (lf 61028331806791) (lf 1117024661869101120) (lf 61028331806791) (lf 61028331806791)) (node (lf 1135043461982748852) (lf 1130512371275055172) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 5167489035) (lf 13423108168) (lf 107764488110128) (lf 5167489035)) (node (lf 65424633159703) (lf 8265060173910305767468) (lf 65424633159703) (lf 65424633159703)) (node (lf 12765696389844770111562) (lf 1117015860944044110) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 14093884496544902529118) (lf 7305586267904576503816) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 3691241495) (lf 1144031964036055126) (lf 3691241495) (lf 3691241495)) (node (lf 12953559213) (lf 117659421818926) (lf 12953559213) (lf 12953559213)) (node (lf 1925283) (lf 1107970729612066824) (lf 1925283) (lf 1925283)) (node (lf 3506479) (lf 8560027917512914272268) (lf 3506479) (lf 3506479))) (node (node (lf 1026915284114751620) (lf 7527172388865490616350) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 118210990497927) (lf 8265006136212335362102) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040943787) (lf 1071941933398343700) (lf 16040943787) (lf 16040943787)) (node (lf 3178861) (lf 7305649324896429572116) (lf 3178861) (lf 3178861)))) (node (node (node (lf 4630618117) (lf 864785697394393132) (lf 90167201628196) (lf 4630618117)) (node (lf 1071961176664260750) (lf 1008923970718318632) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1513262256791076940) (lf 1144024264971239496) (lf 1513262256791076940) (lf 1513262256791076940)) (node (lf 140204444672231) (lf 1130531063107223622) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 43432789794823) (lf 131955086164035) (lf 13959299120) (lf 43432789794823)) (node (lf 9076653869361651925158) (lf 1080981569856520236) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1810525) (lf 138553498501216) (lf 1810525) (lf 1810525)) (node (lf 3293443) (lf 882780298319101960) (lf 3293443) (lf 3293443))) (node (node (lf 963870386419851398) (lf 1008893184392364062) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 12953575607) (lf 1135039059170656302) (lf 12953575607) (lf 12953575607)) (node (lf 15638241477) (lf 882790748511567884) (lf 15638241477) (lf 15638241477)) (node (lf 3375425) (lf 8560226075896518934540) (lf 3375425) (lf 3375425))) (node (node (lf 1035927981061849222) (lf 131951999172638) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 57729259986953) (lf 1116992771199713334) (lf 57729259986953) (lf 57729259986953)) (node (lf 140203907735783) (lf 891802894427799588) (lf 140203907735783) (lf 140203907735783)) (node (lf 3449251) (lf 101165002752020) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1543577607) (lf 11677319203) (lf 8781541981979301953572) (lf 1543577607)) (node (lf 16308936883) (lf 1080959579623637036) (lf 16308936883) (lf 16308936883)) (node (lf 14430134419) (lf 13690847308) (lf 14430134419) (lf 14430134419)) (node (lf 9372063017957162926262) (lf 1071984265065775208) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 14026924173) (lf 138549404860494) (lf 127555697737832) (lf 14026924173)) (node (lf 516147) (lf 1080962878292787246) (lf 516147) (lf 516147)) (node (lf 8523604055) (lf 1117024664016584800) (lf 8523604055) (lf 8523604055)) (node (lf 3260687) (lf 8560172030501967134728) (lf 3260687) (lf 3260687))) (node (node (lf 1302559) (lf 7527055295275178770462) (lf 1302559) (lf 1302559)) (node (lf 175926223011888) (lf 8265042163909842763828) (lf 175926223011888) (lf 175926223011888)) (node (lf 16040927463) (lf 738675560569667598) (lf 16040927463) (lf 16040927463)) (node (lf 3260743) (lf 8560027918612425900046) (lf 3260743) (lf 3260743))) (node (node (lf 90068884478223274941366282) (lf 9150593953745941037086) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 128106595147913) (lf 1117024661198012470) (lf 128106595147913) (lf 128106595147913)) (node (lf 132507124957392) (lf 1130531060959739942) (lf 132507124957392) (lf 132507124957392)) (node (lf 3539327) (lf 828752501456273430) (lf 3539327) (lf 3539327)))) (node (node (node (lf 11208417415) (lf 963870386754863158) (lf 882806693175001126) (lf 11208417415)) (node (lf 134702322573461) (lf 1080963977670213676) (lf 134702322573461) (lf 134702322573461)) (node (lf 999917328870719638) (lf 1117024662674407500) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 136905574121656) (lf 76974940848136) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 12013723795) (lf 16644595832) (lf 130855037943876) (lf 12013723795)) (node (lf 1400987) (lf 109962840309806) (lf 1400987) (lf 1400987)) (node (lf 123709958095056) (lf 85221278351368) (lf 123709958095056) (lf 123709958095056)) (node (lf 3195173) (lf 135249057988616) (lf 3195173) (lf 3195173))) (node (node (lf 319523) (lf 7379517371482252951582) (lf 319523) (lf 319523)) (node (lf 11953940559313576148996) (lf 136351522422836) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 13282196222757233557544) (lf 1071941932995690510) (lf 13282196222757233557544) (lf 13282196222757233557544)) (node (lf 3318163) (lf 108861181181966) (lf 3318163) (lf 3318163))) (node (node (lf 90671650296583557193433100) (lf 98961281417256) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 59928820162629) (lf 1116998268757852224) (lf 59928820162629) (lf 59928820162629)) (node (lf 68727597867061) (lf 16845209648) (lf 68727597867061) (lf 68727597867061)) (node (lf 963859941058854942) (lf 10066722838) (lf 963859941058854942) (lf 963859941058854942))))) (node (node (node (node (lf 1204363) (lf 1597480) (lf 828753601907441700) (lf 1204363)) (node (lf 61026049777679) (lf 1135019264605519912) (lf 61026049777679) (lf 61026049777679)) (node (lf 61028197556239) (lf 9372062987713613070400) (lf 61028197556239) (lf 61028197556239)) (node (lf 69827109511255) (lf 1130531062973005892) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 9887797121270128132100) (lf 963880282359513160) (lf 12348915760) (lf 9887797121270128132100)) (node (lf 11437512780695877238806) (lf 963864884029276204) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 2056413) (lf 138554572243022) (lf 2056413) (lf 2056413)) (node (lf 115457101795695841518534718) (lf 828752500516749320) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 47832447049751) (lf 1135043456478969976) (lf 47832447049751) (lf 47832447049751)) (node (lf 16980091053) (lf 138550143057966) (lf 16980091053) (lf 16980091053)) (node (lf 1876069) (lf 698136016963354636) (lf 1876069) (lf 1876069)) (node (lf 3309873) (lf 90169349013516) (lf 3309873) (lf 3309873))) (node (node (lf 30239724216359) (lf 8265042151815214858270) (lf 30239724216359) (lf 30239724216359)) (node (lf 8486466154191170060422) (lf 7896107283534492270646) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 68726792429645) (lf 882790749182656534) (lf 68726792429645) (lf 68726792429645)) (node (lf 3342701) (lf 7231871355800711905300) (lf 3342701) (lf 3342701)))) (node (node (node (lf 9463472261) (lf 94568939372588) (lf 882806693040783396) (lf 9463472261)) (node (lf 35737416622125) (lf 131956428505128) (lf 35737416622125) (lf 35737416622125)) (node (lf 132505178579145) (lf 136352864600136) (lf 132505178579145) (lf 132505178579145)) (node (lf 136905775440055) (lf 1130534361642156102) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 9961593105863866925062) (lf 1144026468625399884) (lf 16375513136) (lf 9961593105863866925062)) (node (lf 9076653868811560468630) (lf 1080987067414741036) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8389369933) (lf 17047617662) (lf 8389369933) (lf 8389369933)) (node (lf 3482023) (lf 74774038839304) (lf 3482023) (lf 3482023))) (node (node (lf 188425) (lf 6641602572536254922782) (lf 188425) (lf 188425)) (node (lf 12819292335) (lf 7527091336166825705524) (lf 12819292335) (lf 12819292335)) (node (lf 15369543845) (lf 936833944040112140) (lf 15369543845) (lf 15369543845)) (node (lf 3506497) (lf 9396125708) (lf 3506497) (lf 3506497))) (node (node (lf 57727112241189) (lf 117658348077086) (lf 57727112241189) (lf 57727112241189)) (node (lf 7047028805) (lf 123157516910646) (lf 7047028805) (lf 7047028805)) (node (lf 140203773452463) (lf 1071946881670430756) (lf 140203773452463) (lf 140203773452463)) (node (lf 3391869) (lf 7674728321559367811092) (lf 3391869) (lf 3391869)))) (node (node (node (lf 2617368583) (lf 1116988376039227438) (lf 114360215797796) (lf 2617368583)) (node (lf 8929043885775664726162) (lf 7527082324569524437036) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 7986667591) (lf 1117004865827618892) (lf 7986667591) (lf 7986667591)) (node (lf 8121147509) (lf 138005084799084) (lf 8121147509) (lf 8121147509))) (node (node (lf 1155209) (lf 14362632278) (lf 16376070260) (lf 1155209)) (node (lf 1564861) (lf 7896026214343152943150) (lf 1564861) (lf 1564861)) (node (lf 8523603999) (lf 9372081019704308629600) (lf 8523603999) (lf 8523603999)) (node (lf 3391773) (lf 107761266884616) (lf 3391773) (lf 3391773))) (node (node (lf 1288081174635470862) (lf 8264925058224903012382) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 565315) (lf 8265060178308352278580) (lf 565315) (lf 565315)) (node (lf 16577847527) (lf 137998239137806) (lf 16577847527) (lf 16577847527)) (node (lf 3359055) (lf 9076536752677232869390) (lf 3359055) (lf 3359055))) (node (node (lf 11745452171) (lf 1135039058096914462) (lf 11745452171) (lf 11745452171)) (node (lf 128107132035209) (lf 9372080996614564446262) (lf 128107132035209) (lf 128107132035209)) (node (lf 7852679251) (lf 1130537658029604902) (lf 7852679251) (lf 7852679251)) (node (lf 774708756708950046) (lf 8781388851895389683734) (lf 774708756708950046) (lf 774708756708950046)))) (node (node (node (lf 1122313) (lf 1144014371850010678) (lf 7305793449980110340134) (lf 1122313)) (node (lf 101716973625493) (lf 105564659515436) (lf 101716973625493) (lf 101716973625493)) (node (lf 9076798001593970114710) (lf 14362001486) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2072827) (lf 7231763262812585050120) (lf 2072827) (lf 2072827))) (node (node (lf 172051) (lf 17046683683) (lf 1044943972449714246) (lf 172051)) (node (lf 1548349) (lf 7896125293534955274286) (lf 1548349) (lf 1548349)) (node (lf 876647) (lf 882790748243132424) (lf 876647) (lf 876647)) (node (lf 3162407) (lf 6051198665889813790732) (lf 3162407) (lf 3162407))) (node (node (lf 1368227) (lf 7896026205547059920926) (lf 1368227) (lf 1368227)) (node (lf 1026932878649893058) (lf 9150548929844295155764) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 136905372803301) (lf 16845488142) (lf 136905372803301) (lf 136905372803301)) (node (lf 3514795) (lf 130851414065166) (lf 3514795) (lf 3514795))) (node (node (lf 103915460010125) (lf 963870381587218472) (lf 103915460010125) (lf 103915460010125)) (node (lf 59928551661581) (lf 16107700288) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104933028083) (lf 2056240) (lf 139104933028083) (lf 139104933028083)) (node (lf 1116982328389730334) (lf 101165136969750) (lf 1116982328389730334) (lf 1116982328389730334)))))))
set_option maxRecDepth 524288 in
private def p27682 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1dc0bf82b303714a2e291866305554a1e0bf9286a51311841c9522182ee48828b0c17f055e4582943c2ad22c14a1603a916ea50714942a18570a493159c9245281809e4722365c7770d96020a93fc07b22d91e5636687950ae111be3ca86cc88d311bc234527d86d201e4239839ea35f134c8d747bba4be162a3ccc7bb0f3149ee29785fc8da31ee436847a38f621e8a93cc1f30a560ffc9285277803e034293ac041011149ce0b181308e5f1f3439782dca4e30c6c147523782ee070491b526f8a9a10841c8526d8a2a17121cec369073949ae1b4855b073b0f5c1ce526982fe45823dac62f0f6a1c228cfc17f233d499e320847a870b0d9c1c252658722498e05f92618daa1d5292fc5050b8949762c4851d03c216d411b525b85c608c2925c3dd249549661588134a4af0a0c168525585620b3a929c2d1059e0d04138c27b04e20bf2928c5930b4548a6914875888d311a425a524f8c621472926c05b24611ed639a87b48f0b1eec3c285008e9b05fc0db46b98d721d32925c5370b19492615781b6a48f0d7c0188376a48b05a4167524388ba0a4c09a52418dbe1baa8f1c1e105f91d1e8f18746a47f00c423e523d82ee154c14b81a8a47705dc2aa81a8a47315748d252378426069a91ac20d01a148ce02391c8a4630d842a8845f072548be2ee862ea45b003400c8106a457458c3a952298eee1c1a912c759244a15b2913c4a5080d48963bb8792a44747443c55221842a069a23ec35f0a5e0dda23dc47b094611f28bfc07b22fd487e2f3853b0a391e0e1b38782a43b0a5c905521b8aa2119c1c952198eee1b2a15ec06b01110aee15d82e90579485e29a866b0b19482e0bb920aa42b05dc10981a7242702ec908c7030dab1ec436a520f80220034097520d801a04c2905c54900c606a2904c5e70cce19521ccc36907310a4603a839c851b0a44170828ca40f19f426983350d364816891815ca2c301ec8b04137893e12641a186a6826704dc00c8132a40718ec8d0461782fa01240c946118c2e141c30847118f4e1c42155c5470ae5066e29f819a854b0aac15282fca40303c409851ff98b204644d147958e6a1e520c4c175006a07d40c4465781e2042a329c6530a1e195a0dcc567037147f619c9172a3f70d9c26283868e5b1edc39651f98ca2193c1598476a3ef0ac423b51f58ea61ea63dd87a8a3e706040ed8026a3e3006c28e51ef8aaa0e461b08390a3db0d8403383928f5b1e943d651eb82fe158c28e51e98b921b128f3c56300da06d28f2c0830def1bdc8f1c7bb0d8d1c763d8871ca3c315c40d391df8b921e2a8eed1d10ec5476e04187510f721b122f5c51d0d0617ac25a51d98aae16228ebc325069d47561928350a3a70c141a8437586be0dd21c6c361071947463dc8750a39f05d40c445e98d0617a28e6c35f0a4a0eec1ba45e98bd212d28e5c525077e15ca8e4c0f1020d471e27583490d51471634084e70c961a9a8e1c6a5055e08e28e0c32d022e05728dfc3310172057a8dec585087e17628cdc325233546ee18885a10d1546e62788353236f1df43bf873ea36b1a0419e86a88d23132434841098212004408646b382fa010c29e828103311ac600586b30d6146ce2ca83f2874301e41d051b18d0218c435384a30be146be278869d235b1f2c3bc46db8f6e1b6a1d0c36908e615941d051ab868e1aaa8d4c53706fd469e29c858aa34b05fc15681b6a347149c0c451a186861a928cfc55d036d467612982b6a3370c1c1a951998f721e2a355c6810d55465e1b3817d00a2009a8cac1d904011e863dc87a08d731ae43d74d799af235dc25a51938a7e01441c151918eee1d328c7c7bb0ded46361e986fd8ab6462a35ec6bd0df902460a4809087370da41cd518b86d20e728c4c5610ad208ca8bfc36922fd45d626a84dd15411ba68ba86e8a30f169411b5185884a460e35f86eea3031a040dc85630ace1aaa8bfc569073945f62b381b6a2f705fc0dc517981ee04ba8bbc0f1025d45d63e68778a2e7076411b51718aca45be1b483a0a2db0da42b483a0a2d705fc2b481b88813131421e8408a2d31d24367c7b10d9d1d7e3e6875e8f371ec43cd5167863a459633f8690a2c71eec3a351618ad206da004c009000214ac2d183750f361ec43a447618dbe1dea35fc6bf0ec11c3e3e0870ea2bf1efc3bd515d8e9a1ddc37d515b8e4e1edc37046a58d021a928acc7470f761e328abc5f7061a1a222c8c1d90465163e2c785030b21455628785150b81454e28185050b8145461aa87c6a29f024c8a3514d8abe19428a5c7cb0f79450e1859142a29306040c182fca28f076410351458dfe1ee43a2512b8cf644aa8a1c67b098617dc3445141a25e0d4289fc7390dbf1f0436f513da25e0d3a89dc31b040144e639c87258f821c9289bc36b06da12d289ac2532267076418d82fca263130c0a8512f8f7e1ce2896c24d053944ae26186888f0714ec1c247418dea17263dc86fe8b8f171c28685c88d871b0c3a046af8d5e1e0c28047158f4e1c52389c7cd0e251efe3e087bea2531cdc893c7cd0dd144960af91238faa1bc63bf86f08f971f343e551218126081a88fc31b040544761a986c18f961f3439b435789a213544dc43558d821b92169c35705a60d5288dc4bd060a054288cc4d5064e057288bc3ef080d445663b842d1939444e2cc82f70969) (ReplayFast.packedGroup 6 0x416c95a829703561c0c38286d50eda02fc8f785570f06163482c865b245d1da62ac86690b191b662a085530b1a19a482d4437886e1b643b44a7da0be29f4889804500de0222960d2230ae947867e9805f1fb63f747ea81c323c14afe1d69032a087410c80f81c3205d4af636a800a85573c1c7ee8fdb1fb2151c20c8061006e0aac90852b588c2118c82d528b8ece1d22889d11300de1edc94545778f1615d62bb84f90ae94a362308f06a3f31e2c2b651ef883a106482b4f8f80de0e6a7abc06f0f6d3d3e1d68f149b6f13ac0b34a7d875a4102447c3ad1fb508b61f88090829b36d46dc84b481df1adc38340eda0be01ac15e80110052011401f80ed01de04c409a8157052605340b4822d1df23d4c7a783f9111e4aac7a6841b0aaa3d6c2ab8db71ea2485c7ae852f06ea1d142e481ab048229f26dbd28d0e02458c1b9488fa4723d4220dcf4d23de22443aa422d8832018495d822d22fa15740da820d01821b4c36a91630eaa0e4427c855120a23c7420ac3f906e908b603084191e1a408495b808b017a087636986d522c61d5410cc37509f20e420a6c2bd00d603bc07687b7007e0114014905f1eaa3c54825808b07f240cc1b987490d9e027c0f9905481df01ac07687b7057a0114077414b88324172077d11320bd03b615e801100d6417c95a8131026a0a4c44780ed055a3d4420c904081db055c020803f008a00a482f80ed1eae3d5477c8f531e9a48443a285c92476070c7a740ed8832105420d90531b6e3c548258f972046022c1af921102ee017c3a286ad0da203bc07680bb029a052c10c821d0459223e82f82bd008a00fc8fc8029111e3d5c77c8f5307f248443a488918ece10d2447c06b057a004409a813102ae4ad482f8045007e47e40208029111e22445058f8f055a4104788903f1f26410c03092bc9f1f4ae403092bb1e1a40847c79025257b022c90880ff0d5a1d1295dc06125621d5436a80bd0182022c1098f0ea573414c81181c3206547e603591f8a56f3c341fc9020a56b01ac1cd52b3a2b2487a8efd1df243d47e61cd91f920a60eec825528b878a0ee48265243a43e149401d878d22c64a3a91bc3f5086948a602f82130a92069a90fc5250ae1486e2a3839123ba10e27acc3c51ead29f677c8f4f040a3d640f98a7ca42b48a491d521187f247328fcc3af074a41328f0c555042646068c091eea38700cc3584f5b8832105c7ad51bb817e48440d351a388be40ea8c0c75b0dfe069a8abc5630369444e1dc83ad20951f3614981328f830f141d690528f7315a41cf47b78ab60e7a2f4d1370bd11ece2b391f88f63017c90a47a78686470a3d2c54923c11e260bf91808f0f1a14889440586ce10123bfc3b325151df602c92368eef0d9c90f477586c2486a3b9c17523451dc633d91ba831b05d40c6418b82ea062a1b8c35f06e10dce1af837286f30d7c1bc41ab82ee06aa1c9c3610725069e0bb81a68d3319f434c469f8cfa1a7a34dc67d0d351a5e33e86968edf19ec8ab46898cf61a221c7c361071d1a2e33d868a8d3b19f434e4743877e490a379c7430de51b9e3a186e68e631dfc39847358efe1df235dc7350d751b6639a86d88d9b1cd436647218eee1c8235bc7770d6d1d663bb87588ebb1e9c3ae470b8f4e1c2a393c7b70e4d1c8e3e087228e1b1f0438647338f9a1cca394c7cd0e511ad63d286b48edb1e943d947678f621d9a356c7b90d5914063c485008ed71e1c28044978eea125a399c76f092d1cc63b984968e471dc424b44538eda114a390c76b08a50b7639982dc8e1b1cc416e42518e46094235ac72104a1075e38681d680171ad400546ad8d5a002a35bc6b700151aee35d800aa5631554033841907214abe2b08398a4df0184937523b80ce48ea926c3b524990a461b48290833705f40cd51e782fe479a0c4c52d031147be03391eea3670dac8d946918cfe1a428dfc4dd237d46a61b391a8a55b15748d340fb828e03ea2f8c6830be107960c081e48d471a0435146a78d021a9a354c6810d5106d60bf81b4836705fc0d943f386d60fca0ccc17d033106560be8194832f05f40cb41b182fe06c21c0c36707010e1e1b383868b331a142cc468f8cfe1a3a346c67f0d190e7e1b4839e84bf060c12f445b86da116a0c9c17d0325059e0a281668d2719fc349512b862644aa1c1c36707050dfe1b3837ea2fb01dc8be527d8aca49f291cc077247147161a191c4a38f1a048e3516b80f645aa8c9c36723254aae03080671e9910162028382a5530bc417582b6a54f009c28881b4a5371b443a252998186009a105c3bf253506a62a48177253206a2102c20505c6082a952c6410ce508b624b82dd045a1dca951c06f23154a8604580bea48700ec1bb51e183864782915c06f233315848c542aba4560e42151c547054646641555135867e44d2372c6e505ba08b63bf8732836f01b40bf91e70ac608ac11681b68ea30984085470980da492237fc7350e110a8e0bb83610dfe1d440d49243072506de0db82a305f947860bb821523c14a7e8ef8570a53b139c8d5529b8076472c8ac8376a533477c2b9517d82fe0acc8be52978c5e13f42b65295841a04cc0ab80c0a52705fc15785670365043613d810ca49305fc924437786be14941bb5291a27e0d32944c361251117a62f484b501f2116a947c35f06ed4a360bb81a88373)) (q (ReplayFast.packedGroup 6 0x22c931411d817a03ac1eb905c821b11847ec40bd818203ac1d1905f021a106403087910e12037c05e90631e2e154404583910eaa1b5405f820d23ce418410b9034817b417c086841900c203ac1d1854707221d5436a8791018201b47a7905f083201841d1854707221d5436a80df0e12047405e875701161e8405f84fd041a479a3abc6611e3913f63309066817b01842a3839123a21e2c3ab876d0eaa1e8c36a870900da15b427d84fd0f9a02f42b191e70e9a083414980bf01163c74946862e817b01841c887570eda1d5436a90671e323f7c22f808b0c5e045c05e411d80c2151c1c891d10f161d5c3b687550daa01b408e91a320763c3c2b6808b09fa02fc317820d052606c23d8c08b07f21ec26dcc33706b936d601b83f9043310d43b2876322c6474410c4791821a018482f8419018201b407583a30f2240d406f8f1701161e848308563036a1d3410680bf0daa1d541c7923108c2418c1598fdc8f430184937821724c51e4608680eb00c2417c20c80c100da0e8c2a383910eaa1b543c8856301be06d410680bf01163c423c8d05f0832018407583a30a8e0e443aa87670872123c0308547072247443c587550f4615b427d902f0f9a411a0a5c56703690436060806d01d6417c7ea80870f4236d46dc905302963d6c2b181b70e9a0ab47ed813d021a3e5a36bc56d0c5e1db43c8414b8182037c78a808b0e12416c330903320be03ac1d186d720ae085c0a5843507f6415236bc70920b619842a2806d0ac6479c3a6820d05260ab47ed805d256a02fc36b86d10eda1e2c94b4fd58f4241027e9c7cf0d393e667ec8f1300ba4a827afc1e10a393d768ac85749eb745b48f74f5588c618ba7a7c2ad252a06c2786c06124de0e3c2308fde9df348941c847cd842e16c23d0c0c100da45b20a5c5430ec61d9c3d0878f0b6213ec2b6411d8cc240bc384903a818303047b040ed891e052a060d02d01da018407583a320be4ac43ad86ff0aaa1f3410981ab08321d5436a80c1022e03b403080eb0746417c958875b0dfe15543e6821308321d5436a80bf0116047481347cd81da417c07583a30f9a3f5477c83dd2062037c958875302ee018420c836125763c3c045803702221ac277cc0eb074603b482f92b10eb61bfc3aa86d50aaa018420c8389207a084c06081ab023a045c8dd47cda5621d4c0bb806108320d8403580df25763c3c0ab808b240204c47c880e9238504763e680c081db03ac1d1905f01da408c1eb806f07a2047481280df20424adc78684352516106a3e0c52b011600dc0f9809f22d20dd2076d05f01d603b482e414b89063332076c3a307ae0f4406f806f00be3d3c07685490296070c77c92290f821724045878b243e3c4a076c21300be03b48268f171ea7022c1fc80bf0da21d8c21a4f4fa06a40c4787854908360fe43a487671e9e3be421a4f4fa06a106c8b1878d0a4a15b27a6c4ed02e11f360ab87cd0355052e0e1814a9df301bc77c4f4787ee473277cc41d01da45bc33085650ac2419a623c34305f925de8aa8658913b131c34648158a42489236cc5210ad90dde2b0916e8557477c914414ba45217242bb411d883a45bc2b0902881db10748b7856120c103ae07686d9023a01b43dc80eb1e8e0ddc7aa40eb823a01b43dc905f0296417c07686d9023a01b43dc80eb011200a4022803f0aba06d4106821d06ee0aaa3d8c0bf25360dca1bbc46118710aae02e904b1e2a41040458f4f242e02fc82c86d30a5e458c1bc421d9fb63f64783841900c2022c1fc821d017d03ae08e806d0f721b64076905f055601740448029008a00fc02080eb08321ec41bb813d1f310dde2a383910ea6458c1bb47b1827a3e52075c05d20a6412c78a8f9706be106c1fc808b01d61d143a486d10d5a1b3c44e8815013e046405d823d2065106e01b9210855701b43dc8089008a00fc155411d8db203b482f87b11eae04747a38f4d1eaa106c7ad855701be3be44bb8f51242e3d742aa806308c20e4c3aa87570ece1db47a992bd188d3d4e32d86691ebe0a5c917441b823a1ec47ab8f550db2417c06f8ef9083625de1fa83f914fa3d4a08ec7b10db203b482f89770832018408e8fd301be3c340459237017a4ae636a875508c20e3a91bc08b00c210641b08111023222741c787530eaa1ac43b38037204248dc53e411d92ee417c20c80ed0db21ec495887530eb61bfc95c80df25764afc618855502ee01841b08467023a047c0d5821301623c3c81d86b10ed200dc29b9030a57f417c07686d912ee106495c80df25764ac43ad86ff0aaa018408b81ab042640ba95cd2b10eaa1b5403084191faa084c05f808b204f037c7834a0b822202ea4bbc7b11eae4172447c88f133a045c5cf488f823604644bb47b19ec21b64076905f1f1e46ec06f888f0832414c81190331e2a4ae42a4808b141e04643d8488fa376017450592b9111e4094786854707221d543b3843507f6409a447c05d111e4ac495d875b022e1bfc0d5821320794af6247843aa3c3022c3e051bb9fb610648f051138426069a7acd2bd017d10de21b80be9e9f0fd41fc904b14fb011429b8382911f15242aa90528f83084c8dd46d9a0be1f0436c8f591eae0eb47aa47c1a2260114382c06d01111b6682f9113008a03b453e8f8f0f82223c06f92bf1e9e022c1d685370ed2017481182130db2) (ReplayFast.packedGroup 6 0x21041fd83f71a6d210669f83ff1c3120fe17b814705da05240a2823110621f84013883f0fbe38e441d47e1828a210441e87e11c7302e46b283ff1a3d35ce17282f7040e1dcc0a3814906ce465c0138d73100e38e41ee8cf39ca606ec0e38cf29ca736b40e08cf09c7338e40e481c31b5938e66dd81bb1ba935ce17282f7040e05240a38367004e142c3b984b309420e0c2068e391ae6144c28581c9037647346ea4e398292051c8cb8dad01ba05240a38367004e465c17693231aae084c4184d738292051c1b38807004d212617282f7040e1dcc0a381491a8a3764424802702fa36f40f781bb100d212617282f7040e1dcc6ec8d45029205141b383691c4238e401b855500ce35cc6de81ef0a6606ec8e788490de935ce28481969093172488981a7246a35ca3b9c4b3028e12840a4817f004e0d9c284840f0ee6351442481971b7921261b38e210a12158c0f7883d07f239244248e530b9a202c0e3858b07be3432405c1ef101521260e4880a8ee712842598367081e0da499781f10a5a20f49998d371a7600f44248d410a8e0ea40e48f190ee5212625084b306ce103c0f8883d266634dc1fb8d3f0b9a2122999c36726630ffc716532f8a120d9c99781f3107a0ffc0cb8db2a65f065c6944831828e0524418882f004d4cb60f88d28a48705240a391971a6e010c0268ce91a460f0c921532b85020652994c09d02a54c9e2dc918aa64b12ec8a0868a8e771cb439d5323830205fc1185321897a4ad298fc43f06fa0faa98ec1230252009a98dc4d30cfa12f4391531983be08da98bc36706d6101a98ac6030c161472989c50f0a06184a988c3eb07c6156c8b75295865e4a52987c76109e14c361de83bb1de14c2e8768edf079243ca982c303047e4c12984c347260f18e411cc4e70d4d08d611c82eb04694c160ea81faa60316ec980530389c64c061a386a8a5ff16940ce833904654bf62b381b2a5f712ec3b752f988ae03ea97bc31922c94bd624d847882c3137c19a862d02c14bce19a84df0d394bc627391b4a58703f496152ef83d209a2079c5ed01e5058608f869f224605828c3c0af230d089e38b8226a5db18ec35347178de21c5a94ac4d325291dc625f8770a5d7181c34952e98c320afa973c5a50d394b9635b8500a58f135c96352e386521a6a970c31f25a54b7e05280a1004d4b76129828aa5b71294206513da27a1a2296cc4df252d4b5e1a7912f0d1512ae255840ca5ab1cb437652d3898e4592968c56303654b3e2dd8347046601cc11b52cd8f961a72837c1bd20dd4b2e0d692c9819208c2963c61f0d354b1626e80b902c148262af9208a58717cc145442787da109a95fc0fd05194af60398026a57702a41035183a306109a4bbc55f12ed4ae62b28398a56f16bc34e52b582060542959c2eb04054a8626d9296a5370ce411b52998c5a1a6a94bc32f252b188434d528d819608da944d15324ef155c2c552738aba06ca936c53d032949ae0268192a4c3043c30c82b894af295c2d78ac8a46f14e40ca4aa39546027462e522f80f20e6a912c5331f31488629c921f8086065a7abc3d71ead486e2aa81a6a42347947cc40f381e6097a317c0730c5d04e6149820d02c601c493b8138a3df01c493944118612093420851e189c61a9a8efc075233147362e6858aa38709fc084421d80e60872086d18f021946ee287926c805b00b41e0928ea0a314fc82846cb8e0e0e8c3655031809a40c2086c10d03151d2e299874aa34b012407351a38a7e01447835181836a44d43a6516980ee4692142c04d0a7a0a140cc515980960e02833c53b070d11c6238916ea0c7149c7cc50618a7e01441c3505b8e720d4282cc71d048d415e28a85050c254156015905380aa020a828c0510709413e0158543208f1e5404144058a6e0f64202503b809e1e0a202c04b080940ce2a79220a06314e4814c27f0331409e03c86fc87a7156c1e944158a661052812c3d90b150fbe1f78598a047094c15c50218a6e0e127efc0750df93f762ad83cf242d3f6e04191e9034d0f4e1e982909fb315a40da4fd580be47827ccc03503de473a7cbc53d03313d8624c84789eb7140c8c54f4f8086022278ec31b228d3c6e29c81969e33463c78bc78d0ae13c5620c921a9e2711841d683929e1b157429c8f078e9a06d40cc9135032d3bfe29f81989a570bac10347cd8a7e065a3c8c06f24d51d5e02181928ea301bc37e474b807a1d440c542ab8a920aaa395c549038a069a208c1d506561c34395829c8817102c24e84108dab15540338215082e4602317c22f0ac645ea27ec0f12532480210ec22f22ad0476959841a821b098408440eb80ca4a2205ec0bd1ec103062ee847d0c5e1db43a540bd818202f407583dd07ae0e8c82f811d0eae13f4036855d036a083406f8419021a018410e928d1e0e34a4695838f0ea61d548b186d5017e04f40018eff08fa3c6c788866b050606dc1ad82d0843b018420c808b006e02fc95c821c821b01840868f9924c20e3a27ec757023a417c06080bd00da037c2ae81b5041a03ac1ee83a3083213f40308f0d0ea61d548b186d50ece02fc001808b08fa4a3478d8f110cd6323c24784388eaf047482f80c1017a01b406f855d036a083407583dd074648e48be84190eae3c4403084191ea51d5e0308f1320a2022c931923089fb01848278f1324de))) (q (q (ReplayFast.packedGroup 6 0x4c00a82e505ee081c25984a905da128417984af0f0e02c4119800900ae071c0e68249016a36fc72b80db1c1d092617984af1a52350469a80db8a7215749248378816b128425983db095212bc3c382f705da02c4119800900ae071c0e680b5081e08dc0148013002a0b9410381f301b6176c12483ff10820f4c70a4249895212bc1248e011c2a4a1c924847922d90926295824924f1176e70e83ff153203742e940db81b63874295927907fe0eac2a7c79d23220dd206dc54d06c207cc2c9855d01b636c470085390a5649e41ff851d0f2e20e42ed86ae81b7157417984af2472492406d853906f314740c6d32b0be1036e2548389095e11fc6d98d9d1b820ffc2338a94816b014406d405780120bdc17680b1046608dc25084a9096612bc3c383db00260054172820705e6015c05a8ce903e60de41b7818d0392342467d855d0a6e48e4924851d19de345c2f892171fba0f6468184771a0e119c20b8a9e86f302d467482f707b60bb4058823700ae00a467f852b24f20ffc124c79d23220de205ac2f705da02c406c823680af0364688400985ee02c410683db05ca081c0048029016a09246748045008634dc6ae8d290a56015a124c1f3048e1c6c3cc918f24f206240c6c18d00a20114678418d99fe010c6d940b5896612846a48d1103e60114418400985ee0bb40588233041a0f6c01480091aba06342968057a39e00b682c86f880130bdc17680b1046608dc1ed82e5040e12cc0a384a10292465c207804d0292051c8cb820d005205140048057005a02d40f982470e361e6493c8d8d0276367c70082ad241d02d669b83ab0d7900b60a48147232e020c36386c922c61c7412381f31a6e348c295802c80af352471281f3016900260a48147232e092402b805b0292051c8cb81450a9e0024097879f0fc30ab4702479f80ae0024943879e8013164c69380091b3d1e7e2c98d351c0200260f983ff0011153e02b805b1c7a36949438e0e8493016c1d186bd0a9e092471e46bd8746092469d454f83e6091c38d879924f23854124c569052106366ae8d291b7e091c38d879924f236cc06dc04f1b06051c0a2813b1b623674156812e8163153c06d818d04920b9417b820707b602c46ae8149028a279c10b80d11aad09266788cf3039a06d42ae8dba831b036c2a7818d19e6071c0e481b50aba34220c6c18d05ca0bdc10383db0a9e02c42c98d5d0a5a062437c879b0b460fec38e879f04920fd46ae8149028a1af40688d6c8d7b0b9417b82070d7a0d2c0a2844f02e11af625482ed15461aa452b418d81b60b9417b820707b6153c0588d5d1a5233a40e382e505ee081c0a481451bd2279a06dc2e505ee081c1ed854f016235740c68d2901b607240dd8d410ee634b206dc52d008a164c01491cf0df21e6c38e85a31082036c3cf8d1e831b128425983db008a103c17282f7040e153c05885931aba063435e852d03121be43cd871d24f2168c420879f01b635923cfc217048d1af602280b51b650636022818d1b660ffc52782150fc236b20c6c045039206ec0c683ff1c3a1dcc6e6418d837614b402085930052168c3cf86bd0fc206340818d848163357425984a11a9236fc0588d11008a103c71283ff13d207240dd880a816305d46a48029096612840a281c7031220244f389270df21bec36780b11b2e013c418c40f1c4a02d61ff89e88163352405880dd1aee022c05a80ff0d6d02c66a484b30942103472583fb096612a425084af029205145278943013e02c40688d788a9f0f6c17282f7040e12cc0a384a10292465c021840f0a9e38946a48d1107fe07cc4f481c1039a202e6ee8e570ee715740da454f894212cc0a48147232e103c1ed804d00860b9417b82070ee634dc6748d230a56153c69681b50a8215746a081cd2485153e0e0854e8ee705240a281f30ee60ffc52787e101a235623f0ca4f09520bb40da85670d562a6c2d78a908ee707cc67f87731b9a06d42b4855d1c2a387402d83b70a4207348274773842a07044f3454f842a153c02c81a70e02458c01643db85ca0bdc103883f0ee60b9417b8207028e0bb40a483db1092357441d87e1046e08cc0bf802706ce34fc1b38d451b7a38841fc8e4901b6202c0e38d0c8fc335740a3814910621f8472d82151bb205fc95347e1906205240a280d1028e05246ac817f004e0d9c3f04de9842e034468f4d5d9aba4cb46a2484987b61dcc17282f7040e12cc0a382ed094205242078367004e05fc1198d311ab220c46ae88491a8935760f781f31b7935666ac8217042637726acc4b3095212842578d59042a35e2698c149028a03421edc77305ca0bdc10384b3028e0bb42508149028a37d46988df91b5e0f6c0fa840f06ce009c0bf82331b8e20c410f80d11ab91dce17282f7040e12cc0a384a102921dcc6fa8d311c7236bc0fa83db081a103c1b3802702fe371c289850b100e06fc6f885cd20490f6e6d781f5028e052441d83fb07fe37bc6f48367004e05fc2858dc707060f6c67b81bd100d38e617282f7040e20fa424cd2d1a3e34a410981f1106120fe0a38149107d1dce42482e505ee081c0a381490ee607c40f9883f1a5135ce0a4814501a208347ed483f832e05f428480268ee70b9417b82070ee621246b984a10966103c41f883b1a7f0374420483d864e0d4241dc147029220ec41e80269083) (ReplayFast.packedGroup 6 0x17c235cc6b91aa13806144828b009a065a6fcc2570c0246c26fac639253937c612a80269bdf0c6c899914904ae1472113d1bf0662089a6f4c5f3051d367e3248d9e9bcb36d4006804522de0fa26eac2331baa08da6eed1491ebe0bf26ecc0491e3537361928dcc9bab01cc3a64dd1a27e0b4a6e6c32315c1371e12b82fc9b870d9c1b483e09b830bf48a481dd0a3936be18d8dae9b7f06441024dbd8df247026ddd129069936de00f81349b6b0fac1f0806f22dd36ce03681b0811f023c0f24db1831e08126d7c20304df09bc17e4dad89d60d243554da58bfa1eb43b54da38b7e14726cfc6450a39367636183509b2f0c9c0af4d9586820bf208fc11f09b205726c9c51d1b1e06bc15b4d8f8c6a18fc28e4d8d863606446c2c1d90405360e2da85b90a3935de1d28db49ae719f48d747958a921e526b7c30726490f361da83cc823b0eec08e42ab87760aaa6b6c5430db133be2988cee87a700bc1e94d6986164ad26b2c0651e2500ee01d928e9ac3017c889472186ca1c82229c36508a509460bd82508d6b05ec35a41d782f2075a69fc30f1a7d34d626f8d349a5b0cbc6964607863a181a688c3131a213576033921a9ab314f49954d57878248fa6a8c03b08f911c62b084709a93070c914477580ca1dd2679c53b19e51f861b487e08f9b01443e64d4586324b4a53ec3dd14f91ee603d87b8833701440cd4d41866a449c3e584df1a6a057430c810f08f134fe26093289a77130494893289a6f13041a8913f265134d619a869a9a630c4c26186df0f7e0544961912a9a5b135c94c4d2989c60d0c3534d27898a110c27b4d238b76471a68fc4d90232057268dd1ad0d35345e27583490d4d181e303868e811b08cc11b808d2579344626181529a1b0d1c2dd86a49a07137435386a3064216948c1815e99ff18dc9274cf7869213ac8e386a70b6e493a150c3491b6d0a7e15082d7053d1cae02c872a8e97463c3a54cf3809e0e1a3a8c3dd0ea133c6036856723453116248848f09123112677c267031533a6006918a95474a7c0d34a9b8a4a0efc3d2480f807a14cc8e7480d828e0524406880f004d2a4600e91f094bf03540034a578a4a15242b84a4f9c1207346f249e9858604ca4f3ccf31b8e36bc0de8cf69093107464648418c960afa35cc6b924f520fe2ac924a831b10840c6483b81be001a41cc55f0b8920c60208106821b0434363480b858604ba404c0e3000d1f860a3814902fe01ec01347c1a3ca473a3d0c1bd01051e7e26f815e8f2f4a2c1ba47958a4207142b8478789860c4c345471f860a1bee8df86f9a2520d4237ac07b1fb11af69248478875f0ebc78a465789be4b6489191c08bb707cc12345878c7211d2016c02d02e912ce23c916e882b051c0a48367008a009a1ecc41708690f4e1de83d907a50f6e2ff85f087b3457420a43d3838e48921e6c05b23b649321bcc5570b810bce03387a48493022c21087a0831b018493241758392418a0a6c04f0cad036e02d8392816303941f0409f8a8a19842b94057831e0802014c3dd0709001e6fe8e6107b60b9417b8207000e128402284b3081e354402281f301ca210454940098116027a003cd1b1aa200241ed802905ca0bdc103800700ae02c402d80db029a35bc698820d045e37540e08555034e35cc38083ab231e38740c480511b75053602d8521039a0edc2a3904681b7016c1b080290116036c0a68e1d00a2013c6dd8d9502ea071c0c4818d0de905361d580b481b714840e683b70a8e1e5482a40b1805202c40f98e35039a036c380871b048e08340a6804f1b1e34c46b492291ba204ec2b1917b0fc2368a0a6c4b30942103c70a83ff07862a642268a8a81b71484259814709521284257814922c6463c0c4814d232e38541ff83c306e902c625984a10ac2462c1d183cd081e02c406e80da816307cc05a80b11c3a08340e6824720aa486438f40db83e635941ff844d153102c602a80b51c3a02c40e682130e5647a482a40b1836a373202bc00703e601fc1ed805707f621047238051039a417c83186f90e3a091c1068d3101cd015e25984a1081a001c17282f7040e07cc2ec8a98800f07cc00483db00520b9417b8207096612841798057030a05d429681c71f321bd406d80b1081a001c1b0805b24220eac1d88e191c9a013c1478d9304ce297c04b818d81fe1ab2003c07f0052001c1d180e723be390a003c1c70a5a3e6437d92190df21b3c0f9921120aa001c04f83fb108235b471883cf23bd02c602b81c70a5a3e6437d921900120f6c0148149028a46340c6921120aa016c02c8d69016237420c6c3b51c85036e0e3852d1f321be4367855703e600a429a80db013e001c0459211074606342e685870cd60ed470291df1ac106361d1807f01ce477c1da83c71c61036e0e3852d00520fec99880db07460f641e7921100b638c206dc3f52351015e02b8dc303e6002417282f7040e12cc0a384a10292465c20780db038237341ff8a9281b727a442085cd13d902c611780d080af00242ab83db0026005417282f7040e051c1768149043a06d43a680b1232e14e491b80570a2a16d492e92ad05860e8c6b08e01016b0ffc3e040b19b6248e409f8d9c80af08742ab8015028e0b941798149232e013429c923723d6015c6b08e0105160ffc30087c10746163202bc2f3095e49240c6400987b6)) (q (ReplayFast.packedGroup 6 0x5c6db53c99a7e44fc99e53c785be1a9a9e2c23d03aa088a9e1d14b22854f063e6861708154ef60848f9282870934081936b277a06f40a1536b849a0c2c081915d26d609a29dec335022e4ef29dfc6df1a22024c10253bda5aa45729ddd14b0d1538164e58e04a30f0cb48c353b98a7a183a9dbccb70bee2dca9dac53d0c294ece72b8838a763060c011801b02620afa9d7c6050d1d4eb60e2907485b30cfc16c4abf947e061c55f53aba4da1a3a0a1c32f09be045c0a1815ca753190409853a786324e2619b9388a74b087c83a53a18be64e829d1c3070d154e8630c866c841f083c14c45eb8aca17aa9cfd15d0c42461e376872d230d4e76196833517a94b960ea83090e19461e126918684cb0cd497292c683f31c3c386826503f131be66c8c6f157d4e6e18f86909ba337446b45399863e0bf29cbd2411ad14e56081826ca2b7456c6b446e5849a1b929b6c30b02064db46b445ef9ebe1ce212fc5ef08ae097a9c9cf970d1d08a619c831704514d5619a9354a69b0ca49a6445988b217c29c8c5130a2e17023e8d1270f961f429c7c4d709b6322a9c6c301270d39361268e4ca7173af46b45389858a0d72726c67d0c4239329c3c32906a103be1b080eea70b0c8c1948bd4a70713249bf538189b2332a9bfc6050d19413e1a1904ea6fb156c28e532b85c20ae2131c341265507de13181f681df019c0778d5ca6e34dc49b7537b864e0d329bcc25905f94dde0ec91470093080c02481998a7206629bac04303310b6689387cb1fb20bc43e8422983b23d7c3e786eb0fa1089611482d904494dce29c8204a6e31b9c3e49142a6df130c6b4473b8e760d328a7c6df0e7241627afc6df229d1f4619a8f5e853b09343e787d10e4a1cb4135813d0539047e196811ea29f453c6884eff80a23bfa9b6c6e10e4e09a29b5c7270dd94da60c39048a6cf074c397536586720d729b1c4c30f8e0d546b44f97840e080c67dc0491f2d188e3118cfb17a9188e9b18cdd0c46332a9b1c6210c5a33229b0d2411a7d1b8e37187369b4716f46d1535fa3924d1a145c28b009a0a22870c65321c14d7614a86dca6b7137c19a815c8f3f0cd43cf45778b920e8c2bb5359808a102a9abd34700860a1a8bdd17b18754d561a8912922b931be2d08c6ea6a70e541f452bf8be64afa9a8c7cd08154d3e20c90b09397046c08b89caa69b3f6c34e534b830205fc119534989ce1aaa792d09f205e07d479252d5a5aa0a62892d2f3066a137c8925347850e4ce40cb5299a2a6065a8d6d1ad22b9364e12986090c02364a8f1c68523c50a563e592990cfa0cb489387cb0f3e0a54057872f03a608da090c1270242009a9a2d34300ee08c214ac32f09be34d414a815c9b8f1a0c6e35343846e08c49a0c5630e994cfe18e92eaa67b0c0c1a951978682465a99dc7bd0d153f6626f8335224e1f2c7ec52ed86864bb299cc2870a7a0a2a6cac341056d1b6e1298d9482871bb436d8142a66f169499ac7d50d3d4b963ea86f11a3d1b8e3e58d3483f71b8c0fd41a586520d4a0d1c1a503464b92999c071025d3e667cc81f6a6530ccc9944e4d86561f2c3948e4d0e5d3e6607e8f98a66313a40b3532f8c760ae2996d12f22554cae274812b02cd4ca67ee8aa0a64b0cac1998bd4a60b0d543ea52d9867a0d72969c5350b9d48d62db86a4a0df16cc1f750358aae48d275ed13f06a13a7674e903520de3af274ece9d038a072c80e479b8f361e3a034c06900da08c2961c2f104ea080a959d2b306b94af633f831b1b5e080c25082810d254ade7629075037a40f274ece9d037e3a9a95ac38720c2012c10052a78636182e305868ea53f15742c4529d839a070483d52998b4a4bca898c313226149ee22a86330c02095a902c33509be481497952659de207247524cfb97a6187c5e34a4f949e33ea930ceb31d8a070c778525f9d8a3eb409d8ff6a4bb449c8ae4f198626130c78c524f827a3a42921c60d051148fe035812ea46b1564355522985e2080290dc5590ca1484639486dca3f3067c75451f184a618ec15b51eba5a24bf435251e980da052a8f2c2370462158c8edc06d0e9946be1d18572a35b448c9794def868e37ba8d5c63b1a2d465e320812b0571461e08b829ca2f7124465a516d821e0afa8aec4df2381444e25f83fb0d151abe313862b0d5e47e2831d2fd22d606c403b847aa04b094c72991350d06409282cc32306a137a607e8de88c5f13ac1a4862ea0ab0c1c344504f8c961aaa823d291029d39367268698839f067c0e7502584a644d419f86851b2538662df91aa9bdf16fc2de8dee99ef471c2d98cf68c5f38643178dac9fbb136c95b4fdb9b3a1f5a7eccd3524c205727ccc185051937560c18df08b2307641a385bb1a1a37542b385909ebf4bcc8c3879e9e331a2c8a88d109e2b024c78e4f1389324b6a72dc2e9050d395e34281dd05f9394e18d81910c120a22726c2db04360a6a725c14704aa44ca067c4c30626392c0a840cd819e0332725d15122551c4698286e38e221b8a724c5f30d110dee1bd840a9c7b01dc0da4e39899612d271ac4dd238138c689481589c4b0c9c37c8d1e9c4344a40af4e1d864a0c9c4af4e1983721e2403982a09c2b140c92f462f8c5e1e2403b81669c1f0dec6da4ddd85e20b8c17b8ddc9c130bc41718288819b03340134e05978e04644c0425784ae) (ReplayFast.packedGroup 6 0xe8c3e6919305f20b9c95d40ef82ee03ba70dce1b07720e9c7194e1b9c2e0eb470d53b58cb6197470193b91c513d767ae83a320a238ba7aec3bf1e8e0f0468583a300de3d3a7a3c17d0a724df26f0c0311e8d1e16342868306d2501a002c59b000a1e126efc6830d02159c3274d8786d20f0c34284b105f6129c24f817d1b0e37842f5853d1bbe355c3318f5c9b0f0f0c29280310d0619fc2a28661013e082c3c68d8722c609fc23e93b51bbd4ee6341867f277151963318e28a8c714941e19246a8c31a0c33f8281276911be2b8846f0f614ee614093b8a8bb1a1417c82ef0d0215848ef82310b95514e34186810c9e194422e829328a5515630f8e6ea8a748548f6537d8d0a1a0c1b4937ca5d71a1425882fb094e127c7158e1706d217aa2b7c5210add4ac67228e2f0756347293cc0e51ca1480634286810ac2172a8e7c6850d0605f41b3853f0a39372e29483f706e1295e6e58a571c05203e2a385491ba51e5e1fb852b0f2e10ea3a0c555037635843a0880ea31b07c48e7513380be070c1098aa2a1bb0b1c9b250db8a9215ca6f7c3a507ee14ac1c8800106e92a8e2a48aa299f7111c2ea47a18d0237ba3bec31d098e4baa3a8c0310a564a3a367c28119f514be18d91331cae17121efc3df0a5e3b9a004cd6100121b3c38147498e920ed41e390fc8e933bb41d68ee6873b0e7487e83b921cd14be1e090e687bf0e9c1da8ede873b0e241d6945c8273515c3348559073a04e41d1858b0a5e0e0c1ef8ed10ea243441d6844721a90f7e1d183de8a5f00340228ed1078e0ed486a918d21a10f7e1da90d124fa14ba09cc39d0cd2515c09c8ed10053011401441398cd214bc1ce8669027243441e7927c827319a48be907d073a19a41ef86c50b9247448f6845d0aaa19a485081c11ac248ec6ae81391ed10f7e02d83df0eb61df486a84051e5a428401587488efb47b422e92b11ed201c40b1814124023eea1efc5550dfe0f7c7b4877d21411b3601787a087bf01c437f816307be070485043df828248ec7dd829322ed0e7633490a12196199486f839d1da2355c3a786cd006251543d883df20f91ec602c87498382020a297c13f20010f7e09f917d20010f660a08fba873b19a485094550cd2199486f90cb0a5e15641ef90d501be3cb41fc83710e8a1d248e8876721b60f64868806f07390f6601b83f907b243748f6907d22fa01b40da821d200208347b4806508321ec28f6c55523d9436e22e8f5721a21184800917d20fa4ac406c8f6887bf5154334866521be432c29794570ab20f7c2c585cd21b64374a29854f87fe00dc2a79278a8ab19a4865855907465152a2fc3b9075a439aa2ed0ed074e43f2a2dd2912235515ea2b85830afe30f2a2cc6df22613f6e7ed92e2a7ab134c9ea92e2a8af19a429b858321961564a2ac3a707823b4495190d0a8a703847964abf957e2e0aa28c187205d513e55785a118cd513625184f6a8973edc0a08ecea8933b3c84f81c72089511e06f840a9a37134c68d52b3862e4acaa22c0a90409510e2229441898a489c27b543f86321a3aa1ed13124820572a1dcd692482347aa1cc4d3060e50de194943589e236743c0543386321a42a18c3470d4950be2ad8398a85b0c041a853af8172460a039c0730ee547c616191f0875f01841d742ab83860aaa9c7c31f275d4c86269938e9fbb0ccc7ee4cef807233ba22cc30b2641097612e845888e301e423842f785ee0b94103542b805e417a151c067054502369a5808c8183197c0604219874a086227ec07109f950a62468be0a82b0c14a0a5427839206ec84553e3a7c61baaa0ed41d01595096241848d18712b9e194832506462b9aa11c48d14195086247894ea83f0a2481d8286a83b007c083541b861e054aa0cc2df0571505e053838494db34fc53654159d7a054aa09cebb037a41b2a08d07703823b1aa07c4d309aa133c4e95151a2a21dc2a06c3271a3d44866988d1105e244828e9c32723a5502e3bd84f0a81301e41cf46e98dd213c2a03c5690a39314e247848d18a550168be8474a8073b1c1d48ec8a19f431c1d590cea8030c7434953d5a7aa1f5268dcd1b09e14ffe26992e2a7f7134c19491b881eb03d408353d98376071c7564e0b82fa4fea6f3c3291ae533f667e8de68db7051436d4d37861e34da67eccfd039a382a245ca490916285294ed29d27b14ff61828152a7f7060410153f989722bf20d2c30703494fde828840aa7eb043c23d4f3983e207bc79c53f3838e3b2a615c48f18554fc629a853905114fbe2418bfaa7db0ca44aa53eb890632ba961c31b258534ee18782431a754fa618e93150d254a7694e93e903863aa29f4d29d1d994f9e0839346a7cb029c013535785e20b8c9ab4dc1863637029f1c6df02a54f865f58d3f150d4f7e36f8d3e925f0ba416f828e808301041474927924e24ba545c3ff1515388618383508dd31ba40ae4279864e3882137c27904dd311e3408253188d4f76247848d14254f6e17882e3051d4f668358eb5038a42729ebc48f091a30fa6f8d1491be20bf29eac73509e1490e28785030c1925060be8183128144f624789c492ab0c1c89e49418a36142c921492f925e255411e8940a7a713c4374815ea7a3070c6ae4929891e3002493d3d1125208fc49353d18482090c49e53cf89064f362478caca797120c2478c089b6f)))) (q (q (q (ReplayFast.packedGroup 6 0x1a0c34283690ac2147429e94651c5214840378e1b24d20a4c70192872492368471585450bba118c36b40e182fa1e1429e92690ad245bc0708663254a31a2070c4a7095a4a1c35e40d780020fdc2148e330bb2319a00ac00506d200042148e331c361a14341817d1a16344c680856107ee147429e8d150cc6005436c878d22c6372a00acd0b0a92151467a8d1900f6492467e85d91439001600a8cf90002005468083f706be342c2a185a5085238cc70d82f905de08642e98b03143a0dc41198cfd00ea4924a308d19000a345200ac0010b4a10a47198e1b002a148412285d305f60fdc2a7837101a6035c29e80e11a990dc650e85a505f20bbc11b86f51606085c27d42fb8a42169417c82ef05f6034c11b8d670dea44cc6e742fb85f20b9c1038d3907f607cc54c4245800210a4719824481c303846e542458b4a10a46f585d307ee319a06bc043032e079c29080010006386c0be80d725d634e49da83fb1ada1e6c92840d78086065c0f384a706d205f424f868509620bec2f585430a42000470d83f724a21e743cc91910f1a106c36c86611a9d00560008e1f07ee169400084291c66174c6334001800639140008f471cb100067178e510002005406b8d1c802b000c0728d048003000c72280011cc6148412280151cd109260e28248802b1a1434085610b96083400a89071c36361c124c059154509161b486850d0605f412485410a3a14f41b8916304890dc62b5807f19fa386c3c685750cc63842124c56b00fe33f473185211c3609148b18f16848b355c1224001800237fa122ce031c221d0c1428d8a81c3458c331878d1ad9000672880e10002035e021806f07aa0222000ce5101c2150c73185211c36000468081cd0ae21e2c2e480d71b9e005470140d7842a1caa00ac4a7095a15a4934807b250e0abc25940019ca203842a18e630a42386c2a7824501ae33ac3678d150002458c3c692830ada005432d865d0bf63462000c35f0a86386c23e8005000234643d2916119e9035e70d85210a9e169401881cd25061e343c991632432035c70d82f905ce081c6ac8d4d1aa2349413f926a848b386c2b58cfd25061e3c38e878d22c639440708e630a4219fc34083710ea20ff410c8a33141a28d451885a108920914a1c8a2e8433083410a86f519e9035e17c82ef01ae1ec4041823700aa1bd46ad40e19cc614840018e1b1c2e153c69e80e125061e348b18e071c361b3c7208d5123863642070c0031cc6386c2908e170a9e34f40e680e11a0906363a387b0817f45fca2e4015838607340728cf48007370c71786d51c361a14341817d071a02fc29c85570a3a005478d82f905ce081c73183f71bfe000c6bf821d0492034c68e40bf9c5e02fc1fb8e55071a38bc05f83f90f46151c1fb86d51c3637dc3d48775038610647068ddb1a421c2435991110cba397a05fce59031a38cc40f838d0712386c17c82e70d0202fc3d18093040e0864021929884330f9461440bf8d0a0be417786810b82171c2b18230800714ac0308419086a08643b2876300061e648b191d10da237bc05f84ff047a168a3bac5471c3635d427d8d5f0ac607346768d630e121acc8b48d7d1af6355432e88150ee91e8e36a821d0f46206c6e481cd01a633d240dc6d5038a070c0698cf88f4734cc0e18d2e8b63018420c8d7689f735c46af81c31ab50e367348417190606347198e2f0ba6105c2a68e1b0d0a0be434182ef0d0205f429c881b0a3a2a4444988db115a0fdc468858511aa21540da820d046e13ec1c6845d0c3e377c88844fb8ea61d548b187a30b6213ec1fb83f91a8e386c92380d31a1d21566fb82f905de376c119821510a9206e20b855d1036317417c82ef04662bd262ec3f718b92bd66ed8df7042a2c3a40dc55d0a72386c34282f90d060bbc0be857b10360fdc6ed8df70466085457a481b98ba308c456857b0a391b56717818d1c66386c342868302fa1b546fd85391b860fdc504881b0a3a15ec50e4dfb903e1b540c68e331b860fdc50e4dc3831a394240fc18d0bb11b560c68e51031a0e2470d8a0d07c214e470d86850d0605f46fb881f0a3a15742ab8ddb0daa39726ccc0df1a8d35e62c28dc2831b35e40c683891c36283407283e69af306346bc8e589a9714f46a54d7981ca34740e68dfe8f53343c0e68df68bf71a0c3408567055e1942002c5250bba19742b6878d22c61ea4a31928f06e217ec0028d0e9a4335d471180610a4a3be2483c1c51bc5186e0269028831b0634226861b0afa05f434186850a7223bc28e461b831a14e422685890ab239bc0c685391a9611342c486810ab235e495891d91a42164c48384a7071212b423a85410c35241e29585291c51186e1b0845f249a333466889070eb2186c2804d79895a129c1c484751cbe47348884d4b8d0619fc3064d219c36389c72e8e67006214ac926875322c611f401d8e65050a3662124cde3038237fa0c6c0dd01c614e47ae82ef05f208dc70d818d1a66352c690821708422bd20c6c5391eba0bbc17c82372562386c34284b10d060b9c253849f095a05f41038f1b002a003428e87730a8206346fd8d791c4e02d472e418d849237246af808b043e0632124c2491ab607044f7c21513dd4ac60728d1ca39b197c22f8cac9ebb155c8e64e1b9c363d741d19051256138ce258849f080d386e7ae80e51c36) (ReplayFast.packedGroup 6 0xff68a382df22e5007600e88e911de232c1fe4a1d868a4a32504c30306a1249627186a292430c149c3491d86861aa2482c3371209207e19e881e922b3d9c9d290bc920f1134471489b822e12ca292c44d0a4a226a482c2c1204523f619a8d1e91a3410c46881c9037641ea47bc5850ce91a9619e86a491c716142eb48db83ea07bc85a486985f221a246cd05f27b2504a46ad01f205e070474f48d1a0d606fc84e48cb8a4a35e444d48c58196098a45fcdbb281913ce18a84f2916707c478f48ada07a22ae83281c3205922a61978d7287533b7c1d48ee69143072482f4893815e4492443d3bb25e50ea61d48ef090d300041014855a61a4c2a428d30f1a7d20ae18781f302a5207e18c835c90371e043618815860a4162407c30120b1202637588058dbe11623fad30f1ad11fb618a87848f370b143cd4511868e14423e0d3df0ef51ec621684f08f530d2498347a5862a0b1c96c47a385c64b623ced069217e06ec84a479ba6564e223cac33128751e16163835c8eeb061c126936c8a570b0429547659cb60d723b1c0011e0d1d4618f868e8e8f0c7c8b2472b830e090c81743898712433c7664587847e14660ea82278172089a288c5bb046d1426897883c89e70b046dc4407860e38921dbc25306864cba1c4d403076e0f0c8614371a78634d21b6d03920560704751436ba27e05421b4c30720b10bee18291d484930cdc15a40b18b0a1762012c34323e1007600e816f110d0076012801d089202c436b8525071223f2058c025003a112417d80b1098e092447e40b1803a009419480b10b0a0da41b68249060a0dac46c892109b60d4439b87cb25c64b1c30c86e912290dae00e802501621614284851906cf4594346831d0c250bee1b583671056092449284c725c2161c428880504860c9c9e48407117d0076292801d06d60d9c1b683710cfe131c2c385110efa1b6417d84b509c213cc44d931101be102448287f511c60cd44598869098250ea279c01d06e2131c27986d98952202427b45118162144428485888b0f131c33f836b06da161a279c67f09e51b5e26386d589c613da1b8c52507122472058c36906ce009405883e6804b1494012837109e619fc36b4371803a2022012c52506d2009400e86d90daa13dc27084e511421fb4098811920160dc480846e989c211d236cc52509c61b5427b46d7871222a236ac4c7049222a22c3c1450b0d17ae27084768a4b14942f546bd8a5a463232ed0af077e428a2f5c36906ce0e722edc4c70b47138427b458789ca12d2292c0e50a4915b61da83cb078243922a7c3a707663b5a295c31525b114961b3836907bd13ce1b5836d09e512ce26a832d0dd10dc627288ab11261fb420c8417224909261b884b304920da42958525074e390a295c24906d20e9c722452586d20dac1b3836d073a13ce27a84f3096909261b4836728be0922290c3b9074e3b82259c4b311d113ee8a88d3e896712341b8446f82f205ec3864435862a43721b8c37111d20e2644d8389086a0c4c45984fb0e7205bc0b58887107a1fd21b8c371098611bc25988b311360d9c3bd86df1a22024c27fc441081512ce21a84b30ef613ee36f87bf1a220ffc3c344b386e2130c237c4f109a211bc24788d488df13342374435913610d422688ee886b0dc421a446f86d20db426784d109a6232c2c388da849310d427a8248886b0d9c8764389887a10d21b8c89b08520e2421a846f06e222ca237c42906d20d9c1f190e701b23dc420c88c487130e244744435898a4c5a1fec48f11ed0e3618986df0f7e444c688438988520d9c1b483e1091e23dc2c288ee86e30fe41fb8f1886bf17cc07e80ce85f71a04271913684930d9c7168e2f09e644da122d411212d08666b084ff0b4507160369274831b016c01787c0823b4594263817081c300f494740d78c7a11d205ac31322821e1a02ac3d11f1d005603385dd246247d42fe40058f9a02a48c94003a60a3f72000c0010f9a0be4173820700021f3405490608003000c00a8f47000a01fc000842907d645fa00ac01500063d1c00280011c36015429080b51bd6373c02c82490f4a08349008e26816b000400a8e1b000a000c7a380551bc2458c3c687951b9207346c38a5680ab387c6f98dd7006214ac1fb818d06e900560018f47000a386c7118e550062149400a8ddb1bee07142a4846e802b05f4341868500060da405a8e5d0ac2147429e8e5f000a388c0188e1b043a00546ba805501061b1c8b18d56816b000c7a380010852169400a85d3146100566fb80031e8e00140e68e548007000c71d80031c2e02d471b80010852001403f83e51c66386c1fb8a09039a37b2002c003002a001205ac003002b3d1c72240058006001468280031c36000470b8e371c7637b400a80df1a790056292854f016a005471f821d1ad500566e9880f0239001600280151a1e366410c8e231cba035c2928001085238cc1fc841b22c61e340be86830d0a0da42b0851d0a7a397c0378e1b0ada15240708dda823b070c08e42199c46386c2a180010a4a035c2b6878d22c6106c6cc40d78cb6352c3318e5e802b3954002ce1b000a005406b8e1f01b235c406f8df3016a350a06bc0d71c4e05f4341868506d2158428e853d0a42386ca3282191b9e15242b6878f0e3a37ac29091330386359c90080d3041a176c69c421982fa)) (q (ReplayFast.packedGroup 6 0x297c99145218ada14842a78ed299eb08dc9a580cc99df23444034ced86720c541ae46f98df20572675c325047e4f223d0c7a10db90fbe0f083ee979716946b94a91a25246fa545c5a52409292611f91d6942b115c09184789427191c3218208941f0ca44f7d2c70d82248244fc30725ad0dae182836b124120fe07e9458902f139c35147d786521ece18084c327151e8689391be8f1b4ebc8df4765855a36ca3a5c5590bda0822366c3b30cc24b0491845fb8c7634a2070c53301c10e6e03a839a8ae71954623864e803b00746e0456f803a4fa22a2c01d1ba9149600e8df082430074090451f803a364a28ec01d1b45033600e80cc89fb00743d044b1803a3772256c01d19ed127e00e9024891700746cf408d803a0232242c01d19fd103e00e8d82880b00746c742f5803a4c72179c01d26290bbe00e92de8547007427e421f803a47ca104c01d0a39009e00e802683530c543b2418989ce18e4351414da31e05d2078c0450701036e3eb86c320b1034e2ae91da81830164366409fa5ca1ce2038c4c3282900f601e80c0807700046e28e1301a639140388e59013e103c6cd80f11c5e14cc1d3803b0e8a47440a68de300ce47b4918845d0352036c737414d9c26034c72280711cb2027c2078d9b000237140788e2f0a660e9c01d874523a2062468e9239029a1c246d58525187106260008dc5037a49346f18e6f027217ea078c01d01a639140388e59013e384c29b87691cde103c6cd80011b8a1a1434184a7095a11d422f80f1113e14742ae8de3037a347402282bd027a36aa078c09f01a639140008dc5080a378c0dd8dfe813f01c472c80d31c8a384c25384ad013e03c433481a908ea08241da83a71a3a38bc02282bc81e3027c0388e5901a639142538681095a03c40c483b5075a34747288a7d107e163c524848b088611d42428cca83130e9c71740f180e239640698e13094e12b407884b123ee036a078c0d3094e12b423a8e6f01e2027c0698e45031208266d58e6f05de0bd42028de3057e0a5c4ff418981e2027c0388e5901a6391470992391bc628ec310923b0e02463c0c440f180e239640698e4508ba03c406dc6830d021564327409f80e239640698e451c261a0406d845d0352027c6f18ddf142a515450941a98cd203c622f8e6e813f00740388e5901e239a42ab80db08ba034c72280011b8a1a143418681102e285428e851f0a6e38bc04f870124760a4c31686591cdd03c62d2819d05f20bbc6ff823313dd036e0388e5901a639147098a0f01b639a42a680f10eb61bfc0a68de300ce40cc6ff414d894e12b491c847681e347b41c98de300ca48e46d540db803a283c0388e5901a6391470980011b8a1a1434184a7095a155c40b851d0a3e14dc717809f0ea647b46f1923908fe515c2fd409fa2c60382038c0d31c8a129c25683b300e239bc23a845f029a283a038ce130002371403881bf0396378c3848d1c80e3027c73480d31c8a384c03885fb1bc6034c722809f1cd20ecc0008dc50a4e0822038c3b30a8e00046e285270cb6199c2b98e6b0f1a1e2c8c791d119de03ac9378d9b1b5635fc07882b100e20a8c09a8de308ba1c2406d8d1c813f034c72283b30a8e384c0008dc50d06129c34084ad013e378c2b181a90f660abc38486670cb23474735845d0396036c911877e8353034c72283b3094e12b4737847508be30e204fc3b30002371429381bf00ce06a4737809f244648c20d4c067000237140df83b30a8e149c2af94530cb6436c0d4878b0526474424f420985e637fa0a6c0011b8a07246ff40d380023714069814d1cb206fc675414d81a6103c6cd8ced1cde384c0008dc505ce0bd42ad92171cd60a3c133886526fa197c5bb857f16e9034e6768e6f094e0bbc17a84ad01a638bc0a68dab08f2118c3dc8de3057e0a5c5cf83bf078239647ab8d1c829b034c6768e6f029a409c72c414d8002371471785450cc20efc10591cb1b361e34078874b008e0822069c14d0ab6396406983cb078a49e468e40d399da05342b4855b043e00046e28e590a4e034c737421f9cde39643308de3094e0bbc17a84ad1b5611e415f8463052e2f2c09e8a8b0cd905366768e6f0002371425384ad15223964293821f013e1e2c2e4814d1b5611e490e87b91bc505366768e6f152239640008dc50a4e087c069c09f0f1617243c6918f01a634740008dc51cde3964293809f0f1a463c017818b04c205040a68d9a81a7384c0008dc5250e378c6ff8d4902ea35fc0698d52843f33b47378a911cb219842a28e13094e12b41e58d1d00de4664148839f1cd2398c6bf84790ade4a1c3c58de30b92087c02f81a695231a1434185371522462a676c56519da4a8c68e4ceda4fa04fc6d54ceba2fe378a545d03b1b3512c634186812435101600e817f0d0a1a0c1d983a71cb238bc2ae85370a3906260008dc5075a0ecc1d38e511cb238bc2028d530312398a24fc55f0d061a048a6865908ba0e4c1d981391cb1103e6ff80011b8a071c0dd8d1d038a378a104ce2f1cc600046e282f909620b9c24f8d530412103c0fa8a8a98bb0cf49a44c2985e20b8c143402d839207bc0164af5803a028c9f24aa3945e120c5164a99a7de2ff252bc011241928d67ee9123237d28ce39b883c91df1b0c1b448e9a36e2482465c0cb068a45ca292c4671cdd007647785250039) (ReplayFast.packedGroup 6 0x1f643f18325101a0d44a0a80b50be617d439b87390dbe44c407e803301fe0a3c3f482df0fbe1a9c0f681f5012a45bc06886550e5e417495586b7052609423eec3051c4a20f442d8737224e1f720f4c4c3060a1f9c3e4868903d20c9c712938b10d51f9e18286c30dce20f489881030fcd1fee18289091c4a1fea401cd2f1a4a033a3f4c18302fa49c23edc8eb023e138c68c87e905be1a9c00d851322de113c271850b0026008c0be84f723f6041c401828d0cd236d43ed48038cca17623f4c44f1a32138c289850b0026006c011818302fa340427b91fb020e0a3c3358db522de1f6e0448521112d1b0648883051c4a05ac400435982fe06041ac93910465069626193ed034a18962f98739107e0a32124c18302fa092208fc11f1a32144c0bf801b0046146c0c186250cb20b0c68082df056a05ac098462d86520c1426186c08c4b047c68c80230036189409a817f02fa1f6c18d87e910fa244449188270c5a046c7f08fed03763fd23f4cd1902d61fa23fbc3290fed1fa669e87f712011f6e08f8d190c4a0c143ed816b1a7a1fa442788291066200a3f4c3510e6e1f2c6968e250fd120ce12188be904b21344138d3b11751fde182818302fa130c4068de906d51f6e08f8d190c4a0c1443b891726aa05ac3fb46c1901a4afc1b5464f848620a2314c1f5209118960bf82c30d81047e1828173023e2404194864f0fb6247c48684d70fae248405a880d0e6e14a43e5869d25c6164c31486251b491b0636082ba8c9f2404194864f13de2442327c9010652146c289864f060a05fc0c1817d0986283c406836b0be617dc07e886b051e0b7c0b593b0823f209448b887f102a1cdc893811f02d6200a412c32912421cdc3e58825258e21dc95088c8904b2434696887a9047138c6934813860e20f2284c4bb060e14243b7481189aa4702406d32d06a11f768df88c88f3b20d43ef8657109d1e1636e8d3e8e830d040bf818302562102371c4c90d1919e62dd82328ca320f439b912710e6470426e88c08c1f05fc0c083451a99153e25d895486db1b8c490435990ba211c11f8888800f001c16f83591a1505862d780b902c10d7e2d28915042e08547b1435b8dd64572144d25d0db907a63ff85f70fcd02b62d285d4800f001c05681e90a16146c33f860f1a9639aa0f4c00703d20a2440341e9800e02b468c835b058a0a2433c867f0d0205f440888271052208c409830d097609341978dc51bfe07a40f8872f26750d6e00382e706b902b600382e70f0a001c173867f1282001c0568007051305fc0be8dff1bc606ec6e240ad858202b2124c28906be0a1a056c8251026146c34085130ca220a43108e6e800f004c0c0801b03060084124831905fa001c34880ac84930db412481810036060c1ad854e8dcb05fc0be879c86db0924372836d108e1f7418a850b0a361d043078cff21bd1d062c287408fbb05fc0be8cee8e83004c00d80888dcb060400d81830a9f20ec17e436d84921d0406f817d06da22cc794836d82fa07d40f9903c84931d042a78d47062a0d6c124836d02fe06043ee86e501aa35441188853047a42821b6c50b0a36183c0bf817d100e33fc1b6424986b60c5412488071aa220ca124c31502fe060400d80231a8e1f7437280d502d23544118824910c21f9c429812f022e067c7f347dd82fe05f40fa88d48dcb05fc0be86e503e22352372c17f02fa3c8473a81bd1e1d153e0bf80130302006c0c1817d05fa0d7400389e70a9e05bc04986e5104a123c41146e5828a004c00d82c5058e1f744138807101a204c408830f0cf634440ea83310dc9352e47c8d2f9a9621923a0ce610e8245221b6c36d1a5e41cc0de8ec29a9b032c11848ad82fe05f44564cfda08a427c0f78f2a8e830c540bf8013003605f46a3835b11a235346a980e501b2037c04483a307ba0f5c0118013020a05fc6aa818719fa3ebc7a18fa51f3a1d047d84d5582fe05f482f8f51205e410480f8f11207e1064109805f1ea5354e18a8d4706b635346a8c35b062a05fc0be8d5111aa3ad40de906a9aa305fc0be88d50046004c082817f030e06ec0e38cfd1d0d35360b4816f10da35346a7c48f10dd35363f3801b00460924430812f022e3ffa6a5c5f711e5351e41384c3062a20441ad816902de1f744118d6909aa1b7437391270f9247048a1881304922092697c1c703763ac2360c17f0036008c0c181311b2a04d22cccfdd0d82475a28bc5170a261a9c69786a2849305fc00d802303060cdc2cc82489a87350c27b424982fe060c1244d438a26006c224918a9a7b0c9c19488029a730c8c6824d3382fe060c1a0812b0c820afa697c3470b89346668c8d2582062192690c44f09ed34660b78d1910ca220c185816b1a4220043eb913110061b7c2fd873920b21fa2690c8f9064e1eca68ecd1d1a423f141de8fbc9a430eac1d88fbe9a3b3a3474583a51d1d34664328d1502de220c68c830b098e13dc2708e2511bd346622788ea9a2b05ac3f84d13887a13da687c4c71a4e110c96d4d0b9a0221940818023002634040828fba9a0b0c2c9c54d018026008c0c1817d020e0a1a67fc84b106617dc4264cfd820620ca67cc4e3260133de26a84df09ba326a2ccd3a9056d127624e86a9093212948b282e30b31127616f82eb22ca12742cc4a5f8916468240bc647102d153e0a38149004e))) (q (q (ReplayFast.packedGroup 6 0x32c11a446782062d520d6c5dd0cbe3d52003c007035910560038800881f001c3604405800e297a17ac00714250bce0038af485df001c2b74121800e0482152c0070a3d0a8e003851c819b001c0664267800e12b2104c007093d0606003848a82ff001c242417d800e103a085c00708090416003841481d7001c17a4063800e0bca01ec00705dd00e600382a2804f001c3bb4023800e0822010c007004d006e031923c802b071c759401383823a92003c0130c9e001a009c88300262074121802080272074289850b02fe06040be80390036428400982d1059e09ec6fe8dff0c1a4adc15282710b1a0f5c154847a8027428401c801300460054085401b820a00e440e85130a1605fc0c0801b0046146c0be916f214203ac16882cf02620a0c13d82931bfa40f483a860d256e42c43728ff70ae615542c6924b21820e8c8558467007903ae8508513003645bc40e860d00722074289850b02fe05f4335866904ce162c81e9075256e03ac85886e521820e8c2aa83dd0526117c01e90aa84cf00e440e817f003605f42c29275256d04168508145007206040828dff24a5041601c80130046099c161810484cf00e4075c2c9002b0a0c130865b103a05fc00d817d207a41d430692b702721b94298927507ae43041d180152161038609e8ff0807320740bf8013003605f47d6903d0c1a428495b803901c2196c33586690dca430413385310bba17f43d7919101120e8c1ee847d2155038640e817f02fa4adc850860d20ea40f4289850b0036008c2c6924b07460f5c85590b101c2019c2aa874523a203ac1c992311fee117492c90c090b713848b748558c7236b2429c1031f49213e22586d6909b44040df908890972a448cd4711813a1c4469f4847a616215488583c31dd9211683e9049037a3b42421c4e11a4d21062d292cc907f17dc4aa483b8636311a41bc345046520d673082fc906749a4a02482fa5a24bf4351482989c234822a2c18f0a89209e02e808b1eb1209612c92f88c3714fc30d46358c6a096c15c48198a6a1a32403c011001a04d2401c0430e0920060a382ef05ed1ffe269934c8ff73bfc20541ad867e076411881ad0cfe0c7c3fb82ef028e4de23fbc31f228d1fc641e87e9860a1cdc39c91270dbe44643f3c13d02a11f8e46d8f268a3f0b0c28f46d989421b62000c00119e11d2e0008f0c8307060c3a547df89d228523eec31726c90ede16183b689630bac25847db8a724dd2173c2e710d11e761ea922a83f30c240fc41a382ee068a357c6210d5d147e19f851e8f2b0cb49cf449f8586127a3a0d1cf234509be000826e89630be425846c189ce284c353467985b21cda328c33d260d047e37a82ba8043047c010864f862e382a307c35f1efe084c8494021823e06040be8e0b223e0c7c0108882846719fc9cc41e9865202d208fc007106e201c1208847105e183c0038837023e34f442787df02fe06040f4884b0f3a0cfc11982310b4a224a0f4c64f108a137c0bf8183060a4d5437c8835021e19040f4464f860a3892316c79f042e4bca312c4c1282918360bf88ad0a2e41d40df90ba8a2f06ec0e490908a13134c987411f82fe060408f4481863e36120a9d29102a50d66182945a84934ba434d41e9867e0afa0d2c4bb113d05ce18284c102a1047e1a386788043008408f81731a9e21b20b9c11f004223946a588f3060a23e4284880d0fe20ca4191890110e612043a088de823f047c43284bd1a0a0c9c19187f110e6120c69988de823f2394010c02102e623e408f81a502fe060c0be862d049207a416f82b70c9624020f4c17d0c5a07a441a887f09f621c4411887883d30c1419190590c4a20320d2c8f9034a200a08fc8f9034a200c47c8173023d06960b980211a32340418d81a5109a1f6c0f493c911761384693891a83d321341218826834b34640b98d0106360b7c010817d260e0694316884e834b00840b98d191a020b7c18d84fb06963464270817d260e07a40d2824306b2349c40c41e983d209f6262844509ed05ce30681730c32008447c8d1905861e5413e87f70a2e2402306c64f02e61864328802109c2142c00980230a36060c0be81070c1a4f1c147465182d634f4480817302d6186418283510e6e449c285817f0026008c28d818302fa041c30687f1051e4d6c16f916d0ca105ce0b9802111f21f74360451789c2006c01187a9025e11e423d849b1a86145a3eecd19060a1e542f9827d101a39b4737832122911e563ca8d188d8323e43608329064e05cc3f88d1712011b061828351101a1ce42f986df226203f440187e911d60c141a887370f961b0441188c11202136c97147db864e0ca4191880112461d0443e47d9a5ea13da0b9c02102e6346416186670f2a21f4191891b0042138400980231a4e209408387e88f2b1384009802311d6349c08387e90d8322bc27d884283d322f427d884e82e705cc32781e904fa1b043fb89008d83248c49087370f964b8c26d88d683d3193c0098023020e1fa40f487370f96240469a8d148c9f200c47c41e992420b4c3278ab282e700841a5864b059d047e18d82488043047c36087db02d6138c3fd8cf909860c140c0817d004224343ff885f064e50343ca86eb224e21bc36f87371a220d34049823f2276212a010c4c30cf60c14289817f02e6006c28d818302fa00849b881e90fba) (ReplayFast.packedGroup 6 0x4c4c3474c8f8932489a623c2f101f6087a5fbc4e7209d11de2d28fd2837306e423b407d872e01f2092c12510492dc64e2876f138d2bd65488478809301241034667a0ea42ec0df903c81af126c24c80d6895f199c347425f895e097a022c04520cd0f661ec8ed09523409c23a435f86be35ca52fd08f03823bb212fc45504be395c0114a33849a040c1354a1587da02e46814a13891e307a4f7c0b91219279e1f0804507d1250627393009247483c8e4491f83ba41ba48dc48f18f924664908b06922f0ca41928b14906f076441b49138e9201141ce420b837e082a488c3e907c614dc1c3490f9d9641e40e0909a921b13549e9490b90721aa2079c6a70d5203cc9d94909825a04940104903843a0afa480c21f040d23ee12082d28eef0b0c3bb464d89363d8215fc253057d0076129864d003923e6729801c91eb19b4141867491e7123462140cd868a0332476d001027e3b42475d011027e3bb22b6d0cb1da20eac86843a98ada0ea2473c4550be123962478cc291c7123c64248e1860e4fea46fc4b918d9236e0cf829891af4b4497e8c5c91ab16ec6fa4015802a40b2467c45916fd23260c08d0c918705fc2db86a4827704ec7dd48c1a79e32a245ec17d0ba922ee081904681ef03dc11848b9a23a3f722b9c31f0ae61d4224ec5bb093a4c0424c937f116922de9c7817e82a70c140a948b582fe50c20fbc70f06020c940ea81f725c922ce9c791c71a2e22c631882a2915f0df42054551864a154243bc877153d228e26a88a2915b1adc28048a7897613c48af8770914b1b7c89048a389a226ca44ccee707663bc244bc4db2699224e1948323179d223629487ad8bfa1eb43b5476d8eda1daa43ac32710e9209e6588fdd18fd0d861b0882683470d840d146af86c21aba005c36100151aee1b086ba8d5b0d84356450186c214023b5c3610ed51ade1b086b68d630d843584889864e0c944ae4885a24e1eba441cb27237e323a440c317271121fe0818b7081570d140a2831b03b2363478e8dc705ce02ac0be8e4b19e91a5e262843d0da915461918ade884716ac34b8551084504d67259135026921f62478c8e90f71694454487988b22df243bca23030e2d9a43ac32312fd21ce1298d3090e335a45a0486d964e1dbc56946378c6e2492107c6eb0dda1c34396820e90cf067c120906a8e231684388486387da46fc05c85af230520768c391c081ef03dc40e485f8b5e4d3215dc2d10575216619483031fba08fc88e481d80ee04d23fcc42d0b5e379a3f9cd31092d036e18380db252d1f1e17391348f5f130c36e87bd10561e1a398c2df1fb1125e37587cf1a6a4d6c30c810f12090d861b0885910d90f6e2b283da86c7024ca0a436186c20d8c48143658dba1de43de8d11222613c21b0c3610f520d921b0c36102e20d8c436881d10b10d9642f886c86c721b442c886d097a125c3738d690f5e0d8c19a832f0fe6217c433887502561904482436391da21c41b2836310da4c6c3e784d30d36186425e867d091a1ebc1a587310f8e218c2f9912b10e61fe2438c86d091a21c444c887386ca0d8c436931b0f9e134c34e85a5097a1dec278842911c521c643684d3097a0d941b1931b0ef613c421688ce90c721b425e848d092e1b9c6b487af0ce219b4163858510c51ebe442886d06ca0d8c98d87ae8c7b16042ec449790da12f41b283630cfa134c24b43dba2de0e8403a82a084b718ec97684a304b604dc90185b70b664dfc011425b84b60f6a319c63d0c66008a437c2c119d921b61b088e690cb16cc24e486189d203ac0b3485f8906238242cc48f11e9207624189030ca2238240bc5b7102d1ff62db81888187031c06180208ff322044469433114d1fae0cf829e86c305bc1b088848dcb4bcc20e879e8cbf04f474544d9827a44c21b0c85f09220d8432f84d9114a207427086e51231197e42c87eb0daa197a3f5c36110c1197e481816b06c21364430865f0fd6121c3fc88290ff9218626288b08cbf21642d1885906c21364430865f10da21bc43288a290df4e0c6879417288121b64898487114d197e26f84c30cbd21ae2ea88698bfe05f2432c487121521864468487116921661b08445089e22da3f2c04b0f051b9669388b886c323b40b586e509c64c043f2885f10b2230c1b087f290bf136444c436188560d8242ec4c11a09197e183836306ca19f432f481d890e1244487480187020dfc0068f5a8dcb05ac481867d06521fcc26f836506c6130439986e50dba04f40b947e5864a0c9c3f2453b86fe14ec34647e3860a4a446b4436181720d8226cc4d902d61fca3d7c73912411dde12991968de71ce4a16436186c20d8c26e918502bd136622584d9098e13dc27088e1091223d405888ec89b3112c47d86f30eee238433d84d90232240c26184890dca23d419685fb10e91dde3798777023223823bbc8fb0cf6137c19a84c30dc91bce27084f7096e23ec3bb867b06ca0d8c39984970dba1bcc8e08875238a240c898813d26b51dde26e88c28dcb0d941b184970de60572360c4c51a25197e3998a32819b03340b3464f891e2fda306d1270f9618b22b9c1d91f2d15be0ec851101aa081a28fcd69242244b228ec30102063af40a7451b80ea1eda289cf390fc5142e9db8cb4895b01bc1eb9274893f201c15e448b83be0242026c04d033112160548f1288fb)) (q (ReplayFast.packedGroup 6 0x4bcc2d2844d0bae0f5c47540b1897213542788779224e11348df80b111c50d7e1af8b34927b05a4440893c97970b1c45249a1866e0b149c482e11fb10d7e04b93d7097219441af8bcb02d212344d04bcb8ca20d7c1998d730b5e05a4246899886bf0cc448680b906be123461b435f89a60ccc68d84f1121a18643bc80af224e0d7c9ad917f27e92be618b82cd25b1296610280e30bb1259e0b4896684eb158c71e41a9812e0c6413a8a59035210c49c4942320c6181c23381091f463eb40dd81c303823e6c7e687db1d212a46246899a835312e40d48275012e23cc59a83331ae6169468d861917962a2697b85d109361264548864c94b309d452c84311511296613a81a918a62be425c83331ae616bc2468a58979709d453d4b35891a2bda53dc48d187927be69f8a7a837306e423a407386662f2c03949e5891e258a13ac27513ca34642168c8293cb27bc13a4721891e329213bc42d13e109d60d4809704ea33ac68c8277274e12e426984f10ef2449c390895b22ba2b72390c4d309e21de43e58fdd190509de25c8c89164213442788779224e46fc4e44073a21e01cc85b42758352025c25c816904ea113485b848f06ae13c43bc912704ee2c743e58fdd0c1a26e213bcb3b0e422792039c215042e175c84780731ef509d60b48273891e12e41ab84f10ef2449c4ee8c9d237e2cd211cc4d10f6106a604b865127ae025c27391b504723484273833d0d4e190c97b84a1236a194418c867f035108e6273833d0d4e190c97b84a1236a194418c867f089a06a611c85050b2e50fc30982fd04ea09dc13981a89a4318f46784ceb82d2025a63ec48d184930ce692820497db0c7c25747e9897a1fa23d8c4b90f611bd637a906294670c2c51948c38a1a230a2b9c6070ae52036182880c8df30c9c37c4b6f891e26aa59ec325064e258256cc32317812a262168a59891e30ca46fd3f9146a237a3afc8650ebd217e2d2934c8fe310b425c848f19460c1c3f84097812e3d323afc31d00c61a3a04bc0970ebe296462b87a9060a2bf4268885f18d9296e182934c94b3025c5724917891e445204bc917012e1d7c2168a59064a2c2252cc305085a0d446438a2b871a1ce2513c305071a0c9482d4917944e025c3af842d0f52245c25c86071a0a2d92513c09713df10b4471421b8662457408b824d0dd61bb4902870d0e5a086a48cc10328792406216864e849f16743868223049e068a470c1a3105b088c20e8220904b10b45f747f9885a2fd23afc09717de10b45f24721a37e32922efd3972381167e8e28ba2837f0c940df459b86360b3c4524423a54e0bd204bc0971e990bee19889ee85a72b3427d8c7c84a32a2427d8bec83af3dec8478213216d073e1918d36812f025c57e809705a634840e784d118ad073e25e832509e21e0436188fb1c42287a0dfc23f0b42069204bcd2105a6117448c8097037e34ec25c84d10f621dec3df86df0ef21d7c3e583ed1a7e446c52d8a59105a03fc6f393d52636108c9d185a70bc61c842cf41bf837e33ac54e41bf864a0c1425c84d10ff246e411f8ab2812f246425c81bf1a6612e426887b10f021b0c3bd87bf0dbe1de41f681e708ba0c1488d93fd1ad203f407f8097039e19ec9d1905506d21ccc2cd85df0e42075c128872f12422b9c56c812b04c620940638900839f248459e41bf85f60c9425c83051a0a2384513842709e2134c2468b6f186e1ddc5dd83690e721cf436f870b1942446c5159063089a16140a08241037e073a513cca709a650d2470c48f194a328c4708241144d34f618d88a49a77294468ac4fb162531de55284fb1945246648c87a911c5246625c84d10f621de43af8d150f021b0c17d8d3a85a70b4c6908c771a7a2bec26884bd09e21e0436189189a7b0c9425e8d3d097a134427887790f963f746364c7789720b4c6908c77122e34f669e84d3191134f618294349a672c54696c4d311d213c263bc4b905a6348426887b10f021b0c63b82fb897213443d887810d860bea63bc92116410b4e16987a918be0b4c3d48d2118ee2c442478ceb154931de1698d2d18ed2c462478b1098ef1ea44f8c48f1939109e3c083051b390b4e16983490f52109c43291c5081e18bc30582cb20fa435406e80e521423da4681821313e1292e2478b04884f123c63b42d3897213443d887790ebe34543c086c30ef61b7c6908d3305a634fc40a8a4a85a7348425c84d10f621de43af8d150c5e1e0436183490f5234f443291c7081e1694305842705960b4c109907c9a7b1ea46974d3b902a2b72699c7a91a5a34be2478cba9a5b34941a48865040a1d4429e840e92034efc01e831b031e2402280c7210a0134961a480a5014203544304d1589d2413c13185a51a2934864948bff1a3250a2305c31d0c15346622680b094930c0c524459f8b3e140268ac0af084d086e10d829891c312ec4704c5f891e317a689d27b0c12008a685c0b111ee10a430c8d1a9a07428483e81c11da11bd637a9293055a11ea0e5c1cb207934060df905e99ff07340e0909099eb07340e3906499e316cc67849158b66008a0d9c1b325a215742e8413b82764002307c60f1229297e52f90b695f312342478af8884f134421341bfa84e06fa173c2e7062e36bc1ae4cf1867a103a572c48f18d106fe83681bf216520e68e08ae48473171c41c823899df) (ReplayFast.packedGroup 6 0x1db65ee82e71689096626a86dd224e47045eb420180e6001c25c848f222a226c5ed400783b20c5c19c84b910de1c848e2800701921054119824b04b200f4100818526da2e3a390c48f19c10b6626a833909720b643bc877b224e1f2c3e886df23824d6c69a81d91ad234fc087861914ca241453b42d989aa1ec44f8427380e625041ab82d91392134c13987210ef61b7c69f94208e431ec441c46cf9ad234fc49f427389a60ce425c81d90eda1de43bd87cb0dbe35a4367872119da4af4139472192d24a544b946cf91be21bc4ba42d980e625041ab84b909aa1b3c16c87210ef21dec89386df238223dc4f747218f621c8247bc4f311a50b66039835712821b3c26a88f7224e0b648e089170f62123c5db49178ef61b7c69f8a7091ef135436e87791a7e1ec43f3c48f15490b6603989410d9e135416c82c10eda12e43bd86df1ad234fc2478a668d9f135419c84b903b21db43bc87d10ef61b7c6b48779224e470447b8bdf0fce120624087f70ea21b3c67648f791be21bc5c848df800e03543fb476d8f62238a1abc76d06ae01cc27d88df129a237c32888f709a6278247bc3171ebe1dec46f87b1136d237e18984fb0ca20ce426a88df15920d943e8829505e229dc475c2c51fb10d9618984b906c9237e26a8651062e3d7c114877b0f623282469cd691a7e29aa453c117065a24623f3c7790ef6449c36f91c11ad22d1a3b6c3570eda01ca3cdca8b120d1db621a865109f6177c3b68951127e134c22c86df0ef61ec44a2476d89f610d432884b909aa1a5427887b1091a0e3437591c114de025c54646958ef21dec89386df238235a453589a114b9177e18b88811ebe1f3c375877b0bbe17e643d87b1091a26f44bd8999065e4b9c48345df89aa08a48e087b117750d5e03985f9091e1a5425c831706ae44542ef84f08d2b13ec56345f980e62504247868700e617e41698c7709a612e421687b1114e1de43bd894f224e1b7c18987e726b517e61ab83170bbe1ec465282291371177e7af877a8b3f0cac0cf93c489df084c75744778b423392211c4e7067a1a9c32391c50ca20c6496c875f05990b9e273833d0d4e4bdc250842303ba0b9a13bc4d5178a177c5bc41fb9a7e02740fd41ad926225ac3ba89788347043c08b8bab066e19043cd411f86321d443038d19023e0bac7cb411f8ea217fc97b849909364e3c303831906ba4e4c5f681dd08ea2a242b08022819f16740d140978c82033a039c073012e09dc0d6811f00e6025c23b84b709764bdc63c447784ee047c039809708ee194463d4477812e01cc08f847702d22dba23bc33118ae02e448b890c84ef047c039827716050e5622c8d1916a506a616293890c8219c417f8e48823f01cc04b811f15f606b40b489570d2a123c58288df0351047e04b807304ee047c3288c6c823f025c25e8169012e01cc13b8c5f1236139c8da8cf1023e2dba13bc09700e609da0d4c39503522b6a1cac9a109e61b746b48ace82bb268c1ca8ba3022e1234902815d18450e564d084f30dba11645ac435b9a3223ca08fc11f085210bc2ec8581185509de0b48c57146a26920d6cb070ca2292a0d4c117091a4814579815d8b4a241a08fc4d50662243427880b90ef2318489391c10b3d033e16288f680e7047c0d480cf00e610b427d8c9e819f047c039842d035234540678097023e01cc2168431035217e427d84ee819f025c08f8073085a10c40d480cf09f6346461a40cf885a033c277411f80e610b408f8b0f023e01cc04b815d085a2c543288b1082bb025c08f8073085a10c40d48b1314a205740b4835b12b1035e1ca80d682bb10b4588411f80e610b404b81ad04ee19446508277035a01cc21681a9012e327c0b4842d136e0e3419984d30dd645740ae8bb5021e047a13bc1ad04ee01ca0d6c0730352025c0d68477085a10c42fcc6511a3230da23bc097035201cc218842d035a05a423b8c35154e26ec48388810b4a46b45dc44778666025c0d48073035a134c04b8073085a10c42fc835b13320e3423b89068bf33464546435b910234645cd838d06b506b621681ad09df123c65141ad819e05a424784ef085a0e343758ca5137247048e28bb6819f05a4247842d10720ccc269842d071a1f3c375869b0d3a4d6c8e08bb711a618642a585a9021e04f448280cf16d617e42ee876d035909ce24789e28163123c558407384e602c4039809702d225823b0c7610f610d7e2478b1c84e7025c1398651016201cc0b4835e90f7134426989bc86bf12e44f083331ae616bc4db4273816201cc04b8169091e2772058c273016212e426a84f10ef61de4893807306be4704571435f812e194436f8337058a0d7c22c8ad686bf094c7ec8b3884e701cc0ab8272816312e426a84f10ef2449c0398097066246fc0ae810f016247045da811f8c820b1408f9266816312e426a84f10ef2449c8df88e280e70d7c0d48097016201cc43d88eb0ca2259a475c0b102d2279243dc0b1089a12e426984f10ef61efc0b4896513ca1dc42c2893d0bae21ec4a94073812e0d7c058844d097223ac328807302d22722475c09706be02c40b4913c9073123c4dc40b19a3202c425c84d509e21de489388eb1676471441c4b3b891e2cea475c4b909aa13c43bc87cb224e4d6c69a810f0c3223ac23d483989aa123c41c48eb8ef21f2c893935b021e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1cd42efc7b118fd15ce18d8a3b147a0b0c45244d9891e2dfa218cd3f14a50e5656f91c112b9068e0d1800705b10d962418c0685b3120c6554295999e13ec55b42599ad225ba0e7c77115724bec53041a3800e068c0e793ef02d213642418cb1281e09649d3836484b3503c21a84b904b209dc2788431072a1db43e785f884ef1dec16c827684b3503c21a84b927120a5417187b104b213ec54f44d9886a07642b985df0906096666a825913a106b66e3817c8347073c0038483034605a45fd41a3a81e068c0d6838d890632c20d6c483035a0d964df84b906ca13c45de8431022e1e6c61c43658ef21dec89386df22ba35a43038b40835b13b49d381708347503c1b281a30906503c5e78cd5035a274a0d1c483181a22040d143658906193c1c6898f18162e5492e8364871b12e424684d909e20e344e8897f12ba26741b2832b1082241a1c6c335071a1db63e786eb25e647042d28907173d0e3625c86df071a35a45c08c49058e342a26cc77b0dbe35a469f876d0ef61b7c3bc912723824d6c26c8bcc8edb252418b89d1179625ba327c4b909da0a542788171066e4e2416288810fda0b841ca87cf08a2186469a869b06662572228c67505720adc2bc8e3c872b1b7c1c68272852b1de43bd86df1ad234fc14a8c0b15022d2c1618d3c852b22044d08948839f001c9e741ada382449c1b241a399aa13ec55e415d8e6e1ebc99e409786460c9c4bc4073864e36f2003c15d00e61db446a8007012e068c63684bd17ca0c1419484d3068a032c47484f108524d34a0a85a501264c640738861010e31f20d4cad906a1068e7a68097812e05760038c66812f05a40398941000e05743b684bd086a2d8c6b486dd224e11444d784d523822eb404b8c2d085e31820aec16900e61db422881a3097a10d419c800702ba06a432781ad097a001c0398a93061e073c9ae8ba4835326942178313174a0a5436e839483471db425e8073086a114400393a70346057421781a9012e265a0d4c9a10f7a06a23b6c00715c906b60d68942834726b40d18b6110124d6a327c435040222044d68a1f1756050c5b0445188a201cc00384bd086a25040b4864f135e2d8c26a87f48c9f134c27887790ef6449c36f864f1342470422c8b3e8c9f35a44b54451897a01cc00381691282246c26984f10ef2449c2288b6f23822e92228c00700e6250448d84d309e21dec36f84f3039f35a45ad4007839e001c3d4864f000e01cc228876d0fa2123c3e08c9c8fa3032c131848f154a29e4268881b0f611db600381cf00e6032c150812904c61f42327c76d0c9d1f0626887c10f611db600387a9039d193e003845102d2123c60b4451839e001c691807285a7114439941cf800e01cc0658263039e193c1698ad91a6e2aba327c1cf000e05a43fc8007039e05a460d8073000e073c16984b909a613c43bd86df1a7e05a454242d3868a032c998812904c61db20e7c00700e60d1406593310252098c3f882d3039e10b4327886f1551193e1948d371539073e1698073000e032c1318345266204a43f8864f1566073c5e2464f821e12e426983291bce13c42d287790f0211f439486c3033a193c5048a708c9f0ca414c82d5270d0b4e0038169104a01cc00380cb04c605a41a2933102520b4c3f88c0502d2032c13184b909a613c43bd86df14da22a42d28907285114263bd823885a7001c039834501964cc4094812304c60b4c3278509107210b43f3885110df073c5dd4851865234da41cc4b9107221442478bdd013a0c8ca0a4851860612e42699436907334b4437450980e6001c1a280cb2662048c09482d30c9e05a425c8901091e284c28493e08c9f00f43fb42d3800e01cc1a280cb266204a4131864f05a610b43f8848f18ed0b4e25c87f11072214424782d319cd214625c84d310a120e641c886f891e2b3241cc4d309e2123c3c08acb11de29e23f8c0cb0fa30d143b6c1d92685193e003807302d2193c27d8c028c9f032c0b482631202193c2478a868c9f032c1a284b922e6193c2d284d10f621db43bd88a90fa1032606280c9004102b6056934c800f001c7a647e9860a1fa441e47d18dbe30846b48f5f06362d423b6c48f17311b3e26a84b90f6213c43f8864e8d2b24ec0c3894e86af123c66042d98ef21dec89386df238235a469f8a5c84e735a469f8a68800f001c1ab807305b209cc4e142778dbe1b3a139c65104e60ce425c8ce5274e1fb413b427389aa194419c84b90d2a4e9c3f6876d224e1f448e081d904e61ec45da476d89721b746b48b748d2b135419c8695224e1f448e082f111d62f6234ac4b90dba35a421a8b8c85b3001c328835700e60b6443d84350ca212e434a8573274e1b3c36e86df0f961dec2fc469592ea116436f877b0f6226ea16cc00706ae01cc16c84d5086a194425c86950ae64e9c46986dd224e47045e2469589aa19445c884590dba449c8e08bdf091a025c62a42d9800e01cc1ab84d5086a194425c82d90ae64e9c13987b116ca28840a18bae85b3135421a86510972096417181d9271209cc3d88bb916da050c51442738ef64f7c34a425989aa0ce425c87d10dba1de46b487b116d9080618c9365067207643a892bd1f2d001e89e827306ae01cc16c80070402123c12c8d3f016108068e2848f19c5001e03980070402123c25c82591ad21db408b91150965) (ReplayFast.packedGroup 6 0x5c4065826303f2090c395926b10a507e65208a45141e28da0a7cbfd155a053c1108cb304b62dcc1db838d03f10ede26484470d1a176408481030cd63e920fcc431149207e21c6c6c30e710886121823f13e5053e110817105a2053c65a8cb310ca101468b8181238a0e341db85d91c7a039494e850c871b16048bd424989be218a110ccb506520c141a887370f9608849948a54844305c458c832906a21cdc3e592c70e260d0433e885903aa08fc645812b04c602bc5b482210fc606743978493049609220a7cb33158a305411f8325071a2e246598a490e724f240a78c750126111c792819b08150a7614e869a8e772c340cf8a248d9f2ccc5ea819f14891b0e36f86a88d572b8456a8795165d1aa669f8c648cf3006400693e68a1b122451b41eb86460c0c1a681eb0e71125618e869084d7121c2448c4c83d7040c12681ea84d3061c49b41f986522cca0fbc4df2701053e36f941b029e12540fb41eb8e4a1b7c0a8814f04d209ac24a81f503d607e21f7c3472706143434882e10cf20a8c1f780228cf317fc8d8450d8a1a16fc45a45bd9a3e16f2324c489198d16f65e38e35191514263d08bb289d719e41a844a1902e1d7a09bc8650a1213ac09b41538982054a177c9d5165a28d464a408d863e07641019147068e1a047258191011a16fc2de84fd09420bba13ac343233a408c13a86aa82f703548a3417982f205ec39742d389be19f41698d408bdf17bc409434f864a09041a7464589c6113c1a18d290d52191432485b30bb24dcc01146a3945642da32ac1811a5117b62f683988c6f16dc31b409f864a093404f8a488c9f44e4136460b89824ff22fcd2c31f2d0bb620a800d03b20bb420a87e1259117b61cd85df8ac245fc11a4591801a03422b9d0cb1e5a0fe486a456f8a720a3a2a8c63912490ede1db82a08a7b090439d87ea811f345c04786548a6b0c64980849922c914be31d82c524060cf42dd938905c21142288c11b023225e2284c86505de1016281840489d7182c0c044b989e605c2202c5b70809009631d8dad004a158c129814506861a0429741a38b76068a257c1df00411276161887280c7120c003806318c510c6180834c885b21943a38751271e22dc24c842c876f03742ec4395808e5072188c6ed0e5a1faa0fdd203004a09d41db41e58b420c440fd408fa38e16cc6918d170692051434085e70bda1d4417e81e5011e0e521b4c31725b10a5640f849d059908e643285bb2602232424c88190ba1073e43292f70ea204dc1b48180834714443d387a2826b2534121893880c7018c0e781a3000e0a5409a91ab09060c142188d3f0dbe1ce43bd905904722ec2218ca9f0f3613448db87b0826b1fa42418134852b018c0038483052a34fc36f877b0fa10a562478ab8826b0a544d988a30ec1018e00381a3039e04d4241806281e70d2407b82a080c70d2c03184b9086203cc28491ab1166181c2a88d0515a503ce18f820d0a1205141a484eb2356345c30380f310fe12bc7dd44318696018c2478ccc80c713b443287470ea21264031938f116e10b62ff86a30b6e008a031c75110ca0c7c0b880631a2e33bc2f3802306d314f429a8a58826b073c0d18007090604d217dc2670afe17640718dbe84b30c94a1641358d02096417d8509028a0d241b481d901960a841188077026a10b43bd8239191910b636f887886d3323426887b10f021b0c2fc8a3885f710c417d91ab1a320da411c848d18610da63c086c30c9e23ec51e836913fd0bee17d842c886316ec9018590885b08e43f489b284b332ac12c84b90ade10c42168c91144e2c2a2b7c5bb119510c621884d110f910c6278877b0f021b0c2188e21091e334a218c7bf064a1544594886d0fea4efa12cc34b08620964284c7e9139910c611c86cf1365096625c877b0dbe0bec3f887e904b10bee28487810d860da43bd84b908620bec24788fb0ae61de2284c7e913a110c63f4895c872b36dc15041cf872a001c0e784831502142469f41cf8ade073a14acd3f129109de1d1905284e7513c65e41cf800e073c0b487c0839f13b40b883950346001c0e78483052a228c3b68c8d0f621dec36f93a70fcd073e24188a3039e177c25c8276839f12e40e793a710ca207c3e8877b0ef21b7c21885bb11921e9ca1f80dd25a5073e19e81cf058a4e2431d82e11a1a11420e7c4b90fa21dec36f87bf039e09ca3e8c23910f91de63bc877b224e1b7c3e8455f8656236a1cac3950ade1fe2031c75110ca345c8e3855f00c51fc634083471c96076418d8511259e031420a803d00ae14922b7c48303460cf400384ed0fda230217dc4b915be2ec44bf842d05f50e5600387c10fe20e5424181a3000e15bc0b488a30edb12e43b687790ef6449c36f8871238209622b7c3170add0e563f88007090605a425c88a30bbe1de43bd91270dbe0e543e8c7d1237e09623f8c7f10ff3001c9f747f58d020c6c36d81db0686094c0a28e570322063c0c081211b5a240c15047f189e61fc23e0c48309721f04284c6df0a122fc23f8c1a3000e1fc4275816925da4f2a3f8c4830fe2228c3d8887d11022fc23f8c4b90ef61b7c3e0831727121f9e24788ce8fa335a45b347c19ad22d2a1c6c303060229aa0d1c1a3000e0e323cdc81514e51db63d88c8c8c9f205456f45f991f62c920d1c1a3000e120c26989210e7e)) (q (ReplayFast.packedGroup 6 0x107420b86270a521ae43578f6f1d020f447ba40eb95ce109a067c0cf0185035e1198b1c819f03640b18141027a3a6a061cae7060a3af488d4025891e069403184950049026626585e8804b02640678cbb197a0b6442a85a5004a09045184025804a0c948cd873717821c4c3948a31033e089411180af05b60a84087855e8133033c04c806305b229ec42a863908821f7c06182a102520bcc205837d01d60fc411681e3081a035c2e240c38882031c06182f3115d033e067806305f64f3c18d92bb03b605440548dbf123e0d2417a88610fbe030a067c063056a02669e780b10132134464240998132238a058c34904c62fdc325812b1205026618284bd064a02c411f81d514920d648dc87370e2620b452487390dbe4ff404a80990e6e075411f8305064a33045e1867b12aa227c07f872f0a52178406742b5888e0a5613382858afe17620d2c1a5050a018c1198cc2850b0c1414281bf11c50a16119806284d30c6c22392bb19f617640ee85790b95096e93d80a906364aec6df81dd03b618cc0118cfb0ac209a20d2c06304b606941428cbe84d313a418d820702a20bac13442858636111c136d2bb03ba33ec135c5cb0aae1762134c86101d611fc22b80c284b7018c12d8305037e320a12dc30509a6217c67d41bf8b5e1ffa0d2c30500c6069455987ff0b5e2a720d2c325047e0d6407f81a5198629242418325047e0d6425e87390dbe4ff404a80330e6e1c4c3e581d5104e1ddc6628bc5191219ec4aa889f09a21cbc29485e10b3a23848dc41a594921cdc3e58fdd034a096c65141a5837e069212dcc870467132499f41a5864a292411f87370e7e153c0d287cb0e6a14a425d84d31fba4ffc27885dd091a17f444887aa8437111c05487fb2889084619388be841f0cc49624201888e4f020e8c6eb0dbe4dba0d8c2d726d906860d082230a8607420b0cee907663b820a5c4871951047e0278382820f379483340cd929609a44b8408f801e1642010c087010a008200ec08f2736007203ec26b188a332200ec08f063e19fc08f8161028a00740ec80cb068a20dc8a382311c96029401e8077019a17e424c9400803b05840b4811f0c0e023c0b0811f063e19fc953801d0ea21d1c961849b0932054408381b3029608e40d882eb040e028407580fb007a030c07180df0baa176403e85570b1906c60a282330362076c07541b181f6030c0b3414b850a4724101820505d60802083c1510db6076c083814a82a302946d8414b83b60d0424c849b0242311c0638166820f0d041428205014a0484083401d82c20074167820f047241f4274916b25fa06c46d9807708fe003476880f5027500760a8811f011e4a9c0b081450cfe094c1a0814b0c0608e400e82630256036415c828324bd052e3a8808e820f094c14181072046052c15a420f96322efc0cf8a2e840303540b34161823e023c0b88481023e181c08f816102e208045df89c1196a33dc8e086f10faa1bb43968117273a32e4310829f0d3e1cec2d78b188403023c1738238839f3fbc8098ff703862a8a0b0c4b9023d052e00c814a82a3303c5968241147d047e12d811f0402023a08fc08f04b605449d3810902d2073c216811f026638147c6810310fe2b545a1897116d205845c441cf82122e0c9d38bd1039e336c58c830b13aa19f410d41cf82064e9c328833d026638148f58d811f0e3e141858bd1049a073c580895f16461304196943a839f3814108819f041e16f449b415184b6073c5b9808f15f205a465c826d264a023c0b48cb90cfa4bdc25b831f052a09340a84295896e26042848d6884db1aac4af41cf811e096c18f8337039e09b43a88cef06ba415c2e587510ba21754226921684db096c0b482ef19b6073e047825b238a073c3248cd682a3040c185936d02a2061436e93670405096e5b9825b011e0c7c8b2868f096e17cc6b486e10e4e28cc5df42398472230212dcbfd16e6023c08183010ea21d1c25b84990be605c41a08d690dc21c9c1368185040a028405280d50242059a04fc3010c9e0d42047c08f092a027a047caad011e181c04f413799ee4702047c137013e023c2798169061e31945df89c1098202749f1915c8473122465a4137813e32cc09b84a1197104de65c8cb3013e023c27981690a6a2c643548bbf06561b748938ca91a3e2702047cbfd011e0ca4181838d06a1023e04f8171196604dc65c831d238e12842db808e826f027c6598137197108863e786eb0c5905fe264868d0bfe1a4416f938310ca05fc91a802283d7177c8c540279e26102c01386a6813f027c556414fa4824d6a04fc1eb1966027c0a7943302d2088465c86a90dba449c8ae89c0844304240b49433052a108c4e58133061e1aa45b98355049a2c6408181d50656360416e41eb829e2efa04fcaad16e62ff4659814f02e2027c1848bbf03d608fc58c81f9229e1aa204fc2cb0212040c6c48bbf0646093404f8b191a463e941108739271a32e2110c3090e4a4bbc386414f829e2ab45b98a2f030e0c24a1981030d521b84393826d0be650fa0a7cbfd029e2ab20fcc4c9088e4e0c435868c829f2dcc659814f03f205c406582630212040c5518243030e0edc7c8819b0c2e48dc3ab8fa71a323eac7808fa91d120ffc1e18c2683f332cc0a7823903f22e245c28171141e032c1318b7a83f30b44659814f0472) (ReplayFast.packedGroup 6 0x1cc424e40c58646261a055c5bb0ba9028e33e846e800f018c05181cf04c2025421a81e1000e14ac1608253062a1fcc472400783c2073c062848f0906135425d867b04c2025421a8007279e033c4788941065a045c40884b311ca02aca1e92070dd6152c64280ff0c4e1efc2d384130f0e44ac39185290a0107861308095086a001c89e41cfa866098404a843506ad031600384ed02e2098404a84351a5d028e0038f4c8123077c06283f1014602420dfc4cf1145033e2478bc2815744f4472848f240a045c5e140538cce22ac28b8666800f001c0314041a022118487e400780a6111c1308095019602ac00383450516033c0df82c30506479417882e30082022491681e1051d06fe0d28089245a4d5c03441a5814e06fa067c28b000e014c2238261012a032c0558d23068a16140438085045a033c16191e50ba6098404a828305c60bc42c2843509da16e41bb822b034a065c05e828f01fa47240e78aa315322134230835e819f098404a828b000e014c2c28447019602ac1a28221047628748f285b501be033c337428b80a6111c13080950196001c07380a7045a34642f68749090630e2141c6090c0219ac0be85d684770bc41718e09071a1f341aa42218c020cea079c49b0955014e0298d1704c2025406582a1068a001c6fc91c7054646ac3d4880723920b9ca2b860907b603cc9a282e3051e0884a124053800e014c3bb82d8844311043e683e503c3037c9a840538476001c110805304c2025416382830516032c0f080d3097a13b407380931532120c449941483c3032c1a2847d0462155c0f085c08517032c2209289143a08d417882e30aba4ab43a6922d051d0a0e065834526624d1491c81e106f211f2110c05304c20254003823b05ce19b4141822112ee032c50e823505e20b8c924800d245a0d92141c66d01960d14998822d268a0bc4171804106b229ea0e5c1cb19ea49920e5d0bb03963b12020c043008108ce9308cff275a42ea029c261012a001c11d82c7046617cc141828100a613b454c93eb0906224c406405381960d149988129024608b417981bf00a60df453d422d81960d14998812902462184179822c827704ec768423b84c20254173800704c202541a280cb05f60a2c9988309076e08ec17882e307850c2600382fb0ced0a2e33b828b100e47241f3428b81960d14094812305e608b4430934305e20b8c14542fb84c20254065834505f64cc416c42fb85f60dec1308095068a032c17d84ed080a201c55191c91e360c2461491e4880b098404a80cb068a04a409182f3045a218451881bf1a050dee03b919e85f7001c300860904c20254065834509da0bec9988aa30cea19642b388d1243e4a7217dc00705f645f433a42fb84c202540658345080a0dec17d440584c2496c04a437b800e1824130809501960d1433a863303c208c211dc23b06f61d34006922d07cf3c6c14643c3a7e238021dbc9770ce10e36145935e86f715f4944855d04750d960cb828e86bf32c425e836a86b30d149988129024611cc18e837d07cd0d566478166835b0d140a281d91b1a0c6c0d688ca868342dc9a78f66800f001c22e93ce867710fc0bf88bc863f010c8d2431d895e4d0a187c1e1046d0c2694e8f1b108903ce178825301e50bee403935f01ef0bc407b4007800e4f32173c31b0152451a16ec07924fe0ddc23e400784c202540658345000e4cc4094812305e608b443082dd05cd0bbe90981aa85cf22bc9eb42dd88824f5a02bc1d90636015a14ac02107c508b60ef822c8443141c2818658812b120c0b18025012a0a544df8223062a0b749e682c70fda0ba49f58d310dd646fc649822121410b763d293cc85b747ac83a429582c6025414a800705b6111c177800728660c5416e9389237a175447985a5146a4bcc90287cf022e0b9c5dc42ef800e194427391b519e205fc9eb42db85b6058a173c48d093a045c5ce42db85b6320c51a8cbe85bb238c51a88e485b7194469742cb847a146214ac025052a270c00391bd15210a56012913c837345ac0dc42858e2e167a134cc87146a33120c4d27b0c721ff40c485b31a26008c2bf866c84b716cc1428022849f12ec4e34225932608fc4a64223a866018a0b1cad1004a0d7c04a816312b6018c58d8233058e2c7c24684f304d246f48508add149a2214408416386be1e9404acf4d004b05a404a802515d102560b48095004a2d2204ac095004a058a0f1c2db0abd06962c08e0e82c7058c0b481a50f520d920dfc0e526b1069615a806282ff10fc31e410b8b5e2fd204ac02502fe042c01284bd09da018c0b18169180a19f419985af1fba1f3c3e987cb0dbe1efc38a8bff1532300c3bb83131a2244c434586891726040407f852904b629fc0ea87af012a093a0bfc06309924cfc0b1c1691251042e012816917dd035e19d87ec804b035c0128ad081af123c06b806281d7345c264844702fe1b8c2f386131032176206bc0d7004a03ac085812b89062df2085c447052a2dda075c02501ae1ea45bb40d7804a2d945bc8305037d030e05493f7288900962478063004a030c2418b16819f0dec08540c3804a2c6c01280c30f520d7a061c02501861ddc1af40c3804a2c2406780d7097a03ac26884f101860d7c2688ae7060a0d440a087370f9610bc59a8add1642215c58f8585269a4ffc4068d6f0b4e))) (q (q (ReplayFast.packedGroup 6 0x2dea278c003169913b60018b8489b3000c5c344d580062e22269c00314e913460018ac2899f000c4a544cb80062a82264c003152d12f60018a828977000c56044b380062082258c003146d12be00189fa8957000c4f944a1800627aa24ec003126d123e0018a00891b000c50344838006290a240c003148911fe0018a2e88df000c50d4465800628fa22cc0031421115e0018a4088a7000c64c443f80062eca218c00317e510be0018a24885b000c580442780062c32211c00315d910360018b2e87e3000c65943ef8006335a1edc00313690dee0018b6886c3000c64b435f800627621adc003189d0d660018c1486ab000c4ed433d8006336a184c00318e90bee0018cde85b7000c66e42d980062cca16ac00315890ad60018c4a84b7000c628424f8006309a11dc0031899089e0018b568447137c193811726aa470416a92d480e30ca403841559f3205520fcd009285e40320e8c6471c3105f60be84b1046d06a637884df2669061626384f682ff1a0c342802280e705ac42785fb0b0604d42c2816f02fe258458f8ae900e61374587407395ba0c1c039417f8b0a213c0b7817f1386320c8df91270e6e06145ff830704824dea0c2c8fb183105fe2c28a30826b04d40b1c34723c104d6458930282570b7c695410b99fa07c40f98f1081db1b8c64787e51e2503ae0018c80819b000c556409580060332031c0030c4500960018c9a800f042c5774003800e00940318003091e2ddc24691bd16a900965ba8003825612f4246845901d6134c3eb8003185e2f8417d8162800704ac07587d709a6116437387c9000604d40bf84bd004a061417d80ed02d2346404a40ed80c624a4076898c830b34641af40eb826a03ac1ad88e482ff4f3c68c942482c705a45484135825612f422c81350fae134c5ff816913860bec641413581d632fa095c4bd004a116436f873901d63314269938d190e300c17d8169138d03b6076822c804b000c01283390632018c1f884c902564e9c1ae86932756042433585f308b2040c3708f9b1f5a3f3439381c9146627f2095c025097a03ac47284d302d244f40b188e2804b00940e8800300c624a40fc8bfe804b000c03181350616116424786df004a1ce409581f9035104d6031800307e212f424180250fd237440c281f9026a23140bf418581d623920bcc7cb224e19f419a879f26b64bcc69a817906c104ae0758bdd101e307a04ac24f16e100960758c048007061404a80250256000c0e8d38d100a1ce2001c00315d104ae001812a81db021c1ed4003812a05a40768095004a0ccc25e8d0500062fba0c2c169012905fe0758cd081db02540b480eb012a009422c86df0e720964602409581da02544ad40038006116204ac17f01da02540c2896d26de1b743e58fdd136106160bf80ed012a018c25e896d066634144c69433138d05fe07680eb1391058e17d8d6881db05fc076816309aa12f422c82fb161105fe076812b81d62c82076c0ed146a02540848b6508b2040c36e860d1f5903b604a80ed025620248df412b81d62de2076cc8901d7001c09580eb01da348c012412b800e03ac5ba40ed81d603b43f4896c81db03ac0958b4881d703ac03180ed056a05fa076c063097a116437387c901da34146e882d726da06140e8878703e2511455741d181da12f4682832508b21b7c39c880f0fd2120c03180eb03a20fbc66789df118a2f620e8c9610f522c92076c48301d604ac0bf87a9180d03ae031848f01da05fc0758cba818b0c9c06241bf864e0d52076c1bf0976074411180ed238a34e45e140ed837e074411184bb09061fa46828423064a2c9c69180ec844704ac60041d1a6e206fe0df848f097a120c6828cd3064647145ed41bf8256123c60e417f9e9a04ae111812b0ca205fc16c412b837e001c0bf81d10ca204aa0e8c17f091e2e2a0dfc1bf02fe4dc465d41bf890605fc0df8651199d06fe390817f844605a40bf865106f6001c19e81bf00c6120c29784470612086c25e825b278218c48f586a50b4a07440b1823b14c22d9c16589f883a310341138a530eea2b7a0bfc007044605a40bf85bb19f6018a0bfc1d1097a05fc11dc0630436120c19e893f12de471416d417f80c6111c24184d9238a4bc467888d7059a05fc11d85d91a0614dca2341d18906074421180630436471446b8201091e0d62211c9d126e2273a0e8c063088e120c0e891c525e233c446b82cd02fe176429b840b01be340c9ee41d1891e334c0e88882883f19f433d8ce68827036405e4227881a089c55d8a73114e2522206ca3d126a229c4ff422783aa061c11e901d033e25fc1138bb0880b0b84a0c425b84b617521f8c0a90fed0d861b080b7883e02dc05987330d7611942f1845287cf51141738200811b015c04643db8b0a4c7a1dbc4dd0f19030e22380c281d712540754239a79e08e20a5c48d0295080610d8200871b4f5c8bd4057814a015a0fbc4d503ed0dee28188c286f3058c56a409584c202521b2c51320bd08ee4fa8163047627da16dc92b12d2058c0cf823d05b50d7e6438c850ede2d921acc6951276258c4c2819f20590d5e2d08c1886ab0c944b24309888e02aa17dc6dd0dbe502c151d1270f961b92145c23f10950a0e08786f884770cc405c842f1219028e05188fe844b0ca44de4221844a25820f0c5652509073e1f98e38819f) (ReplayFast.packedGroup 6 0x10e0b780430c3213cc0d1813902d206543208881012a153c26a85010a1a07dc19a811911fa029c378933719f502560ca80430c8218fc9c482e30dce45bc162888102d2068c35584f30216133c24e8095020605ec9de410b898619040fb81b109020b542c88187021506c63208619066a130c081936f28761b7425885bd0b6e449c3e5817b030e1e7c34f8421208106560ca84f30a0d06560b481390d5613cc18681b1043606542a180950bee450c3e18727272906560d186ab032a010c30c8d350f9e1b7c9b786aa836305a40d186ab008618640d8856506120dc431641b18d56130c0b481a3045e06c43b782db0452150a117d3630d5506c625f87710ede12ea09cc1a3027205a4355833d045214d209cc46509e606c416280430272428486c81cd03923b443ab9048836313cc00e83ee8347010c325863b047105ee0f3923724d6185c0c986e51e0607cc7d2404382de010c3554015898e0072009c015256e06ec009410b836250ea021c68700860b1427981090c2205bc285850702063f42021c4f302162dd4085816f003a05a402184f302f60cfc324868f0a6a130c9b7936d0dba092c16b91270572347c08785a726b6317419e417ba3fa0c5c0bd419b85f606569b882da8217010c19f835d05c64a6c06e85d4814f153c28484d5029e34fa021c4f3067e1f740b4816f06ba0c6417082b9021e1b6c37382b7045e068c053810b0b76065402193690d9d065626884cf0a1a0b548ba83351231010e0c986170336010c91b80e7089a4664372838906b62a3c2d0824e821705bc0b4810b0326065452b91c522a5042e342870d289229f407280df16ea042c35284c88347043c24184af093a4dbc36e912726b612040d18464814f0cfc1ae82e109e61b6c37387dd08820ae418c816f02d2097468c816f067e0d7417082b9056e13cc36d86e70fba08bc22081690632080412e8671088e4c9c33a857f014e0cec84d90991eca106407540a780521e0c05380e68677102c06f80eb067619bc20c93f320bd19be82081c71d910cee7a881c71cf90976308825d06760e3212ec8e704ba04c2220c35d05c20ae415b816f02d21b1c9e0926d246e1104337838c8d8f043c08486c7238a49fc5ba93690b7a040c7dc845f1f611b1e2d2872126d21b1a390c4cf240a0b5238bcc6713da1684523470da13e435c0e490448dcf0cfc96546e5a13e435c0e481cd208a010c76746e18906128427d846e8db708ac95446cf89b2143427d85088d8f153c90284d48217042ca28441b87f2106c945843a8d8b1b140a0813d1ce51b1677e813f1ce103860708fa48d87040c5ba46b991320ed41e5910086671ae4211833306b11ae6194832505b11abe2bc857f02fd08ee11d825b0c42180a00ac01520e91aae00e85c482f3137c0bc46a99ffa04fc765434d9dda1064742416182c20f1c1e283ad1dc5078e0cf832b0e261ca40f1882c82c305841e583b521f50aee59e8305069a1cdc89389c3163646fc6414007800e306a0c0c34303020afc15d42bd94ae0af2352d0c921a60fe479546298a22045c4d3461f82e631aa2b6ccab0a8b122465d40a183b602841034531860a22ea25ec4e305d607640ee890b23c111de1cc92b90ac22492236c61f08b30ca47ed4457807a4dca067c2c304a61cdc067873888872b2423b8c7a8823110c2ec43a186f6153c05c83788693157c05c8622839f0a340499350818f146427d84bc801f345c8e381690f520b3c2d982f50b7618bc1a484e9018e059c23683a1025205a43d48681003a051422b80e501be149400783e10821003e2c0840b0112003c0e744578b660bd42dd862f069213a40638167074205a43d4845901c614941f1841188ae124420845258a6e176222cc5b305ea16ec317834909d2031c0b383a102d2007422c85370a7e4a74619848d0906128433f84c302165054314889e88b316ec31780e7089a17341d4929d08b1031e0b487a9069213a406380cb01b214943c490351a2e49148e385b305ea160429b8411052215b2292c34909d2032c063878901b21ea40b482cf253a11fa22bc5130bfa10344338456831b0c6c17e85250a8a02940c6418ba262062a1f7c64916ea4dc41f744118a2e2bdc22c88670c0506f6211819f0bfd06361709228831705cc3234025804a46fc16c40c1876a00bc0de80c10a620f340c686c70d8a463c2e4818b1aba104491d4693877a1a4a001c0031c3901f6001807c8d2b000c367401d80060072285c0030a151a4e00187968d1f000c55f468d80063812345c00327391a160018c6e8d07000c9c2467f800637321d7c003075d10de00184368ccf000c52a46598006257a327c003166110ce00184328c93000c66c4647800631ca318c00318b518b60018c708877000c21d4439800610e2313c0031951188e0018ae08c27000c5a1460d80062ea2301c003174117fe0018b968bfb000c5e945f980062f522f4c0031875179e0018c648bc7000c4e045e180062efa2efc00317f917460018b188b97000c65a45c5800632da2e0c003197116f60018ab48b6f000c64545a78006331a2c8c003199515f6001899e8acb000c4d4455f800626022a7c00312e1152e00189908a87000c4eb453580062752295c003182514660018be88a2f000c5f1451380063042286c00314c514260018b5e8a0f000c5b945018006)) (q (ReplayFast.packedGroup 6 0x39a01ec4c3003a024c01e80c70d06505203ec16b07e2018c0658263068a4cc409486b90b9a467c11a406382d60fc4691816b07e20244223844d0bda03940b4801d01960d140a2806300fa020407b8483091a120437087d7041212ba040c0db0afe0dfc1ef407d87e2111c22685ed01b60074355807d010203ec2e691731dea3a147628ee7018e108412184ca81f701f4223844d0bda03de06d83a92326072a03ec48d09024c841414063812205ac1f8807d00c502460b58091047102b624880da81230d14065809102ce133425182a102d205ac1f8812101ce02b40d680f70b722a640be81650022006412a80fb032602242c2867705861aac14191db00a5064e073922104fe19da0b2c0cb068a02440b384a50242122c0b5816501cd05f6304860102f90596010814b8296036a0b0c2c3054a0a32056c16b02d22a641a280cb02d6024415081670b8205ac0b48195099a02b41f8412182d600742e28161019605ac04882a1024105860b581691531049e04080da8243024c03885c081ef08dc2eb890705e20b8c2bc857f02fa180412b8769078503861f4816101b5018e0b4816b04ba0b3c031409182d60fc404880db245e0e744898525070902663a480da812305ac1f880f70cb61614048809901be0b741f44099900e47240b4816b003a032c1a2820d268a02640ec80ed0592064c7d28f931f6a00b4781409182d60fc407b8585024e06bc6f2816b07e203dc2c28127055a0acc33981af02420244070412782d60fc41a2847d1a9a16e40ef8de5024103de0b5823880c7018c8704099868a032c1f885cb01ee02641718a1d268a08c42da82c3054a0a3418f82b3024e05143a5867281ef094c07b40998b960d140a291e301320b0c15292dc81330fc40d68807268e34641f880cb068a4d1417c82e3100e03dc6db81ad245e127c12d844703720fc422380db028a059404c828f23263c6c1d4425b81b6039c12d828f0cd6058212dc0051bb2096a141c481096601d4247425d9a460fc212dc3e50a42036a127c311041d055638786df02a90936197829c844f459c08440db81b6089c5f0423b95ea19d2113c16f0bd1036e06d8c43044e17a436b85e9089e30f2113c23b1882089c2f48a8f15ee05ac4cd828b185d08ee11d8c3d0bd2113c1828227018630945068c4115ee1a8c1a7424b86c6191211dc22715ee090450642278bd2089c67c8c3c845f1b7c39c91d2844f310c06dc0db09be30f411385e925c2113c1948305151e248469b934d0e6e309489384951b2e04242338c2f083a3f2a113c0db18820c1c26f85e9044e138461e844f26aa2e741178c3f0c82088c1418478845f225408a4227844e036e2f4816b133501d619483070f6602d440680db08b201d49a64227860a389461c4115860e0ca41a887370f964bcc26f91271b2e1be439c87bf0dbe44c43c3912b1a2214a42fa803306da0454088808b0c3a164c456422389365132101c4e10fb1029e34386ab089e029c2ea41d383a624b408d893483a7046408b89fe820f05ac00e40a7814e0072076c1030a0d03860838db4814f029c10185d8814f22740e9866b098e459416f82e10cca11442c2820309ee03b48d48d450bb64abc3be92e1246e13942d281090266038411180a7090e21fa053c9271a3a104c7c48119022e029c5ca8a730b0e2b7a111c77d0212119c7c4816b111d080e227801c818b031432e41f7913a00720e9c60510d1063626b846c80ef0ab403b818d0e9906e61f98595061d06360c681b903a648e41568077033a4d4c2b485670ac605840fb84e908ea126c27b85d7056907de087812f01f211d426684e10afa096c301868b23821bb4396829f053208ec1268227058e088c28b418d83a648e415680770e121d948b4818d1066129c25484e109d248fc8bc917703ee05c400e850306720c541638e4b05fa487c92193da83ef0b3400e85030a1e1854336418d855a01dc9a0923901f2063409741b983a60ab40fb84e700ee18bc0dc80f9025d07de0e984e7055a01dc0e8874c83a748e4156807702664d040c6c16b0ba60fc2062c3a70766429a03ec043089a05c4462807c814305ac1f8864b001d025e1ed86591fba0d52046c621065e19f412687cb0e5239343978699053619640e992fe80eb17742c9862b111901a603a837680af01a404687f1193e01a40fb816f00ae1a041a38e4b01920764118831b0fe202840c6807705422fd42f789b680d307dc0b780570d020d1c72580c903b20c6c3f880a1031a1b9c0349173228e024c2df809709ba031468886dd224e080c0c881350b1213f416791c1149e280a062c08d05ce1fc463c8097011a07dc0b78c0309ba0d1c0ec868106361fc4050818d0dce451c049860b0dba449c8e08bd8812f07dc0b780570d020d1c72580c903b208c404682e7063602840c6807705421b9c8a38093012e300c4d680c50c49025e0fb816f00ae1a041a38e4b0192076411882e7063602840c6807705421b9c8a38093098608bc4c48097282908be3f881f702de0c6c1a380570d02392c06491470126076411880a1031a01dc15086e71326260c191862483ef1fc41f8418d882a06320d8c4df0df1068e09e86f8818f031c295419586160c14278417b83b20374071812b046104e68ad8a328217135432b84ec814f21dc08c811b12f502563148511174d) (ReplayFast.packedGroup 6 0x49a407b408d8c4217dc186808c81030d84040845283db07b410c82b483e33bb40f890fc856b3b9c0e89100851308f4144429785be496a147cff708c242c2144c1872079092e2a6841701ad08fe76f81eb1dcd07b677882111dcd079e7bc82551ed9078e79782551e6d073e32a85b31239032e20680cb06f106860d0822d02fa3ada0d0cebb01b642920aec15d1d760864856415d841208b475c40d781ae098a0aac0610832027c12e4153844617aa06bd1dd0515029e00781708037006c14b87b4813f47741474091801a0e1203ac4490bb5001606b8071086a1fb4163816f0d560da444092b3036604ac68c80050126037c071809100ea12041448d108123123c03ac90f02fa0912038c9c3004f178c01389c900ea251c03880a680eb009c4e485e302de26340488075048624ca013c5e3013e251c01380a782de263204fc5e319f2256c0b7898d12660904053809f2141029e2f1816f131a33e44ad893304820c9497089c709861f8c4b6409f8bc605bc4c68cf912b624cc12084e3013e17ec02289e912fa20bc4df819f02363f9204fc5e325c2271c0b7898d19f2256c19284c304960b3a048c02713920ca40488d371349024601389c906521254371896d021217cc081851d1f9e07d404f40278bc6113c67c895b064a08fc053809110ca4f244d286e3092a1a44989896d05be14c404980268123029c2f18cf912b6113c0f389c7012226944e28a490e721b7c89880ff01fa0c9411f84c3113e50540fa873d0e160c0c0ea867b02ba1cbc389859d12aa17d4294883f12da0d2c0f387ef126605540d082cf0ed60a4c35a40a78bc633e44ad823f089e17ec31b8045014e25f44df8133138e046c3888a49134a1cdc34b893313620e640f180fb201101c609c89c70652073c03a89c700e2024c78e89330482256a03ac9c702a6251c2618307065219f43f787d7267a255444f815d0e7214a42ce87cb0dbe44c468889b101fe07b426d872f00ea1a6c34e85e50d6a16ac3b54153938e0c1c194815312b622e44d841539386271c1f389a506521f5c0a98f1512d9073e3d9896c82ab0d4c4aa87390be6073c0aa42ad85aa13ec18442a58ba23f7407542a1a42a098a14fc09d0b42100214ec31b040d0326064848a853734040df817d2106429c0dd904c81070e8c0414299874615c2147c3a308650a361d1843a85170e8c21c428787460dca141c3a306e90a061d1839284c70e8c1c8425d87460e3a12dc3a30ae9036e1e080da84ab0efc06d424d8856036a11bc3bd01b508b61e380da8443121c06d4219876a036a108c3b301b5082e1d880da84130eb406d41f18756036a0f5c3a701b5077e1d280da83a30f2c06d41cb8792036a0dfc3c501b504868c4812083730eec20d41af808a11da0d6c0310d2506960728412805314dc01441a389ce07420c4c33509d5047e195853c818b137c26181a306d5022629b811e80af27340228bc900ae301a022c08909ce01140d284f6808b0224022930705d60b7c3d4930909ce194431c8429088a113c07182070442319c6418a151635011604493090aa2139c0d284f7008a01cc2e68e151eb9011604484e7034a13dc9848551008a04240c48829088a385406241a58112154427386390936193423a807923320626044863900e619d42fd80450ca20b220bec3b901b5055e2a787b306bd022604488d507e104d626e88a68113007404486510a56011426c87a9037e193c229801d0a560c0437d835e81131ea42f185d10f52022418380030df603aa044c6510bbd01f671a842680a746fc217859f099501163d480450ca205c2022c639008a23d403985510aae062498487ba808b139c13e86390ca24c240c4930705d20b7c17587a90aa2011402986750112447c03e892680a701cc2ab858b0c1215ba022d30705d60b7c174818926121df42fd84e70c72196c09a828f050e19ac417911f02ae01140be80530e2d05f67d5911120e242e481b90a90aa6082a0abce9d0e2e3eac0a08ebe818b036c1bf80c50ac2462c951807924bd04d698382df05d206242a8863901124ce433a807324ed0226140866d00e6155c8d3407d8312055c984807d01120aea03ec65117fd015e1f881a5041a058c09a861928ae01f45ba805702f901f608b832d00f906965188b1b02ae064e12082ba81130224518407d80fa124c40e417d96360c149848aaf1462090c1088caa811b0934249808d0d11042e18984c30216150c2af83550a9e1dbc046c08d0f79042e08582db26e21352085c4df021617f49b886128217229c085416783e214b410982470e361c643cc85c9043105162b4807b10b502261208b1a8033004400c808881a3051409e81411d31005600a85a3003902661f18098803f007c00c80d082cb05047db41459f1604fc7474139802a1d1a094c84707d6036a091c9930232301a090d27f250a08c207dc38b01b5032e9b8864e818f12dc26184c125ee191a048c9c709f6251a040d37106f5018e3e6941e801f0d14065816b07e2018c99881290246003c22382f3045a0694073407d82724e8428f403d89a613ec306400f80c6032c1a29331024604a40b582630d560fc40078169007a020406d81eb00f9020622680e7010e0c7203ec16b07e201f4072839d14fa176203ec16b02d2032c031826307e2003c3558345266204a4091803d00fa)))) (q (q (q (ReplayFast.packedGroup 6 0x15e40318005007a0c5c02482f105d6165c12f835d0c66008c33585f0807b48dc0294005803a000c2ec8d190d56010c0768005058e0c543f682e9010200f430c86790dfa11ec907935e80c7007400185d90af215fc68c808d24f6001416383150fda008c17483c300c619940ab9116811b080410d80538d56010c04b8053019a0b5426981430a19014e04683790c260a14029408d81da0a240c382490cb1010e00e8043086a0be2021c2f9000602ac02186ab011a025e076849d091e120409a84ae811b03b42f080710b82050c283407d860e06c2029c0ed09aa184c8ae854e807b025c03e80ed03aa023401e8d3f03ca1b7411e871300a6127204bc0ed099e199c26584a1022e093a03ec07d26c210b2046c6eb0dde1b7c38a8d3f0b3e11ba040c0ed0abe134c311843f0596123a03ec0ed00fa196201ec0ed0aca18c408b820e803b028400e80ed007a0d542fc82db01021bac09b408185f21aac00186df0f7e34448a1809309aa0c5404682071e3a07740018080811b0b540cd82ac807b007417c86ab000603b401e85430abe0f6c95087cf0dbe02342a78d110126031c17b80fb0006007435582f9007a03b42af83db0a864a843e7808d0a9e031c18a86df1a22024c04b8206818f1b7c68880ed099e066c075408d81da023201ec01d0d5600f4076810b05f100f600e86ab000600f406380cb03361f3c97985a5000617520cdc4c30dbe1efc68887870126102c41581f50f9a40f2065c4bb0cae134a063c01d0d5600f417c8315000608a4136409783ba020613585d4807b0be4076803d0452031c0da8a350cae0d8201ec03d0cae18b427d84ba804b16b42d487ac803b03b400e80a105f2010c0f882f901020b0418a80a104a6010c0768d310f9e009424b8096804b0be40408253062a0b040508d310dd6010c076802506a90206040801d0142066c04080a101da007417c804301960d7c2a181d12285032e00e81df05f1020600e82f90086032c05080ed0a9e020426a41f186be0bec3278a3508a5077e02180cb010328d404041d1a296025a0dec1d90f8e1b9c20a41b5854a157a04fc09f04c506ce8308204833f417c0df817d209905ee116817d1d4206ec7554171847e08b40be8eda82d305a472381d11a0d05a611681bf1a11057e0ef81f0826b137c4534103a016118c88340f7887a13141ee84f701be129420440eb899e02742b240cd82d2133a001c44f088e179c22780eb089e000c06683ed089e1aac25f84290ee21f143ae829e8007038c10280dd00061134227847f01ee17342ae853907fa16340d981b5001a066416182e281ef111c22680e5000645fc07b40fb862e0764676833904de4652001c0e50005031e311840d05b2195c32c400385ce1134223812702f6113c00e8429026a000c063826101f60b248fc8eb5048217fa07dc44f08521134223801d02f60b9c09a800301f5031e214844f089a111c00e817b05ce04d400180c701f703ec2268127088e113c214819f0c1a10fc1f680dd02d2157c1a483b7042a39ea07dc2e7089a049c75940c78852113c2268447003a05ec17381350006031c30982c910ce13c2063c44f02f60b9c2268447024e04d4214801d000605c435580e301ba36fc06382411d4e3ad40cf82cf087e099c14d8694818f113409381bd1cf23a9c10b82331d5d000e0768003097203b4284837b0742153c1f6833109ba057c1db86ef0b5e1afc26a8425238a03ec280400381da000c06388811ad21b7489380ad06c246fc2a1400381da000c1998103047104d6227844702f6007417e80cb06f204d4440800308460ccc081413582f6113c1bc8427003a193c3118309026a1962184c17b089e0de400e844702d2108c33f810285fb113c0bd844d05fa0014056840c85fb113c17cc0ed02e10b9e223844f08de10bc1f6817b095610a405084810b5e0edc076849c85c7094c17b855d0d5e04ac71e863511f10a9621f8a350bf10a86072821884930b649b586228473108c1ac84310a3209242a5418b81ba183a08fc0670541041e083817d04aa42ca083d0a5037e429a081c10303161b7c37940ed87e202840b4800f0666041c18980ed0bbd046e916813a820f041c2e240ed86a21cdc3e582a50b81028608d823901421e9408f40a1814205c408d82390a5e046c08480ed01421a340998f8c8237046c08fc0a102e1046e022838d09ce46d4678844d0c7902860b485df02d2000c0078d1701421aac18986190c4e17442f0811b023e11fa0b1c5570b1e162c944945702c50b766a481c30aed0b5e01781c701050b3686280db1d9508fe16690ea843308fc10c80db21cd006e2a9801a83e307c476a821921c50b3606d8eea82c724940b18e14857f263c08b8b94857708240be8ed31d16409c09e8e94857324bc15f42b5a1ea0fec876429b860e16620efc29b03be082c76f429b9dce08dc873427984f208440e88ee484f33bbc10c90fe84b3096476c82551ddd096606d81d121dd08ee57e8ba5033e285a0fdca8506ae319a062c305018906560948f4f0535029e24c849b014d055e24c849b0475029e8fb84748007029c00140b184f2474a001c6ab03f602c42ef80030d0e06543d985d102ae1bec1bd41fba35602c40fd84f126e2144a0fdd1ab03f64dbc9b886df081a1ce412c41fb8a0e02c60b881fb016208e2119c5cd0466) (ReplayFast.packedGroup 6 0x6e54f8a81112e2af200cc3050df1004600380290013001c001801101ce0024025808d01e2100c82887e5070a408428180e102d2462c8bf8399245a01e401d84690276006402282d105720b3a00cc0030022001c073804b204203841c2850301e20e640f880188023000c008839b000e03c40f8801107360a4402980070a060e1404781a300310046003800301c214dc0ae80d500a6023400d8011070a013c52b808f0086055c061816f04421b145fd8cb1155632bc0f981e880870884655403f9fc6402c7f78e9b1b52030480c401181c214dc1c180890022295c10d822d04123a3409e8e968037000c070812d000e07d48d4401980a602340018015007d00260509158800f002400d80070ab6010c1488018808700243c880078036001c001815f01b23dcc0f58f6c80370024003800302fa08b400d815f1fbe39fa01fc071197a32fc0628bfe803708240be8009000e03643c88f6a8013001c0018129001205f40df80d91edd00260018129000e03640f34007807e02bc00180090252039c00c817d045a0aec0038221000604a42c7865b033a48cc74a8203206219a4335817b1dba05c42ee801a8033001c001812902be156c2c780e7003248cc354866903aa48b41cf4019800604a40af902701a1002600480190086025c0018fbf027a400c029806a80871e44021409783d6002400c8043012e014c09e80030f224024035c06b0579025e00187911f89010e00c80090006068408380bf00de04f47a7905f012e0954021927d2019025e01f800321d2352406f8701029a078a021c003001206840378f4f20be00fc0ce8195020e084c02f82552212154c06f81a703c61c048c792248013002400cc019106100260df817d007e067400180970342041c021806f24fa43c406f81951e9e154c798819f03de00d47ea824d0011025e003803f033a02bc00180970ab6155c100823504262c6a04bc007234e163c104817d044200fc00187910402412c04b81bb0cd228b40ef8062807f001c001803f015a03340be81bf0412420c83f806f0b1e12b47cf813d20ee02ec7f440cd800e000c056908104aa07ac845908700de163c06684ad1f410336001813d20f23fac05dc0530032202c36140ad815a420406d8eac815b05f41168eaa807f000c01f917f02bd00fe05681bf02fa001c001806d1006071405d855d0b1e034c382858b00321dcc01f850508ae05843618fa71f2a3c140f78aae81770684021856922d2431a056c003015a02ec8bf81a0817f3efc12a8fc88177200c036800700061574382858b003200fc22b8365155d02b600380030252057c2c787b9040602ae91c866903a9005e00b811102260bba00bc1770d6e1ac438386d30356045c05d400d8da2282c3564007801a005c06f80ab000d0036006856b00a6000c0af8019015a05f40f5806b042207e409e88311f8902b6001815f01be102c02980ad00d704b40af801903be054c23a806b025e0ac404b40ad82be0064108822118c631fc418824d1f7e04f480140ab845a05f406f800302be02ac03c922d0cbe3a52055c6fd0019001e006800302be156c00387b7281248b406840178006003400b80e7000e3d5a00bc00d000603640af80070a3500360018129034201bc00191990bad001e0018007002e19a400640178006005a003c007000602348e28045059e005e3c88202800f000c00a8006801b409c0ea4007815a0852001c0e3019a000c07580072326081407280ab23520dfc1c0853b0a0600348c5827304f1001e07582a1000e038c066800301d61e7495780bf233204b400b80ab236603742e391bb1c2a06bc2c7825906ce09cc17b812b08d21a9a06ec003000e033407580530f3a45fc8ef808d01c60a5c08e914704e6058c12c4007800e03ac06e917f01ca07b206ec18b01ba08d40018b1a800f023400180eb043215642ae80e500a603740d88235163628c411a8127000e3a0c2778ec0800f064c0034219800603ac2c5853701ca086437e9027245a012210dd1ef01a10856029808d004e300466180c5198103c68d4837f01e20e042818ce901c1084602982bc841f1ac438081aa8343083c0df81a0841f083c104817d21c9083e87481eb21f50686108825521c505ee0d0817b11b1081e6509205136d080e166817d045a3b1a04bc2030412025a101d0c503d64332100c201041205f48514201a15a07ac85240f787fe319a002c0f70009058e0b1800483eb09f4002415382a600120e7c1cf000901d603a8004828b051400241f1908600120f2c6c10009077e111800483ab080c00241af835e00120e8c4bd000906d6208800480e701cc0024185830a00120d8c9250009066e36a8004830f4784002416f99f200120b6c823000905ae2fd800482af343c002414b8db200120a1d443000904de6938004826b47ec002412d89c20012085c4e3000903ee272800481db05b400240eb88960012066c4450009032e21e8004818f13dc00240ab89ea0012050c4c50009025e0be90c2811b05bc0024081882e153404f40638dd20012029c16b00090126024924f1d3501260a0813f1f19010e7e0813d200900f60378376803b400423090d0800b0fc417c80a10006175400e8005007a16140a5403d80061762002c043003a001419b9389058a19041708405056e04b48ab40058b4a007400185d90afe)) (q (ReplayFast.packedGroup 6 0x2c88590f321763df401b83f90116003402a9090801b01740bb8213002e13e4141800d0e89002e00383d507ae0f4406f8009005204f402980d900de052c046802b0062015402c81b90015016687690b71ef6443c847805d1535015638481d524fd002e003800921da42ac7b890f700ba022c20e8217136e0a2c466843702221d9c04d800a808713fc63382b5037200fe1ff910c80630f441eb83d5007a00c40dc80f7221900c62b083d11c5e42ac7b88fc30062196c16e908523b6479c153822b012100c6717803105a100ae68c85d705a200ac0dc8e2f21563dc47e18031a4ae09ec87c81b70cc60b74842402b9ca242dc7e5827f04f6417c0db80428053436479690d50372432a007c4611eed00260048003202100260189007001200a40158a7d0a6e0f3c74d900b00b6015402488ed049633cc8189017007e003c94f40558062401c014802b079e402c0048a7d0042105c20c804911da405c7a58cf32062087401f402b885200ac070900b202603641d78f4a8057404c0148031200e0f4474d8009009233cc03d808920323c2c331825b0f1e1d9c14683fb202900a602a80090062401c53e88011d36082c80540098062401c01580590012402c10580291d35002602c802b006200248034059805601560df901280570fd40189007008e0204809802b1d360154805854700b203647a5405980c2023a015c3f5008e0204809842900fe038493f80891fde016404a8f0b0056020c36487670519025603f807b02823e32040c031200e00a474d83cf2016016c0f280fb021610a41fa80811e2603547a584190042081a01ec047025200f41f0408f8832027a018c031000e037c785808f07ae06e4809408f8062037c78580d91e9616c480540319fee3a6c018823706de10a4094804911da40c47f183d30a66071c78580d51e96043413b407b800615ac0948e9b2022072c044807b1fde023c023922d021245c41bb88f52036173c33085451999023e2a48e9b039603546798f4b2032198c29191af0f1617246b08ff680f7369c6d5814500f615a40f2839523020422044c1cd1fed01ce4ca811900e501e641e83271c6101ce9f08c1f029e2652035c07117f632bc65888dd022a32b2034c07117f630041328c04809b0c4c1828c02808f032c050804a804f2f941808e2518c5008e09e8fca804301340018007003e008400a8c89190e4dc45b2802317de03b427980710cae2eba011c003000e007c01080151912321c0628053004d0086003801f19120084001808d0046061407d8007003e013450780468043000c0468023030a03ec09c8069000e007c5f88c59153e008469b4023800e007c026808d00a6008a034c08d000604dc07d80070142012c00f804d0cb6008c24a8157044e037c16883d8809b321468c80068047008c4638c9317e2324408a89b28047008c023cbf904ca262a011c023194e101c4de402384ca063418389ba80430c9c112401185a2003e00780110b0a181c0fb81090cd61b0c7dd400f815a00440398585011a003c2d28021004602ec22140238176011c67240218b4a07ec601831304a2130c443400f8022161403985c700221614035808f011a01cc00185a5001e0764026866903be00849bb82df05fe048409684790156043c11880af004626dc4f088971325008e902802302b6056426e832717f1008e8938737107a3012010c003009a077c334866b0aae00442c2806b011e0bb40ec800f0b0605fc04680730b4a447c14e826f04ae40c4049832100461654024810f08e2008425b8cbf240a50544c9404d802201ac047804d014a0f648e488ec809b076409c80110b0a01cc2c1820500d23c74026915502761854239867080d700442c28073010e037c2ab820501121f6c03c85c280d3000c0738205053a01a477f83e2804301ac25a80f908b611ac04780df010e0324010408f80060f8c48880a5036501ae0ec800302920b940a382ed256a0a52023c3270169007e046801f00a6042c0608581039e3464167844d00d6021c90780e7008e04ea035c10b018216040e78d19059e15ec035851502de49cc226808f0266248c02582f508aa018c0b6813507ae030c04a944b07ee3ecc0a08eca812b025405f816481873b1c0a08fae817f02540d680a982823eca04ac23b1d51023e00f810b018216040e78d19059e15ec0358515089a023c2078095000a0f5c1ee80be812b03042c0857b00d61454047818703061134207801f0216073c68c82cf02de49cc34080e701520e1c04a8fff1ffa3fe40d68e92812b0e1c167809503a62114122890f032e07f40ff83f7106902a61fa80a9032e21140e980c2811f11342ea86a1011d030e7ff8fe71fe23f5c0b38f48811f007c08580c10b02073c68c82cf089a17542bd816d03aa0e1c0478911017f037c05f85730129023e8b7803d0235007e08580c10b02073c2bd816f089a033468b808f003e4ccc06181d5250903360b780cd00a6023a066c0c10af601ac32181e1018711340b680d91221030622685d8817f3fe47848ffd1ff616c47a440bb89be296a056c05300e1025e19a81a911f9024613881088113081478e819880f3077414e406b889a17642ea85811229012e09680c68087000c79d81d7005900ee82f802f805e1af437b82d6801314dc04886fc800f000c00380f10012000c06f8f1303e9) (ReplayFast.packedGroup 6 0x2640ef853700a60034149800f00ee0ac40318a57026a031c009942b11b20022009c003003900260018009079a4232007c29300fe000c7f980d12062417ca1581c7079a002480782af1fd50036001807f01c2026429b800b027e00140068ff302a60344818804f20be50ac09a81c7079a031c807810b0cd2194a006c00300a6001c099920f008e2442004c05b0012001a005c07f00060264001813f1ffa000c94080a880131b2c91d4005800643f2000c003000e021402980df01b200a400083d707ba00240028f3b21fa43b486a808b00c200dc91c800b211e075c098813302ee15540748293041d0016003800107ba000c0298009000a0f5c01480df001e018420c80270ae6002c09982a90562061c125800d08be01c404b8c88801f001c00083d707ba000c06f801b0031002e00181df011a012c05380630cd20b3a004c0070002001400180d907ae0f7406f8009002e004c00d40098006001c00083d702a60104007800c800300a400180df000e000485b910b1e7600ac004800b21aa01741f090fd0082151c1408753231e05d482f861b004500ae0018001221642dc0148007010e47247e5802b21aa0f4494390ed211e1d0c8a28d488057000c000910b21fa001c06f8f3b010e47247e580330052022c85b80d921aa01dc84781d7038603fc07740018052000c06c80df000e000401590bb1e7a022c016910100c2106486c8077005e4244131821324c500b60018007010e036400091c900563f3406f8f3d006600a404583d121e60fe486c8287250e1d3c848817700be03fc35d402b8006001c02980d90002043c01480df011a00ac1e8802d003e175c03885a5240a301418286f909ba0082016c02d1906107487b81b91e8100b60038003007a00b2015c02b075e42c2015c007011a000c1d790d100ee422416e865b0cc249548834029800603647bd8029000200ac7be40298006037c06c8efb1ef6001c1eb83dd1ee20fe4014402b821e000c06c8f671ef6037c0298007010e02342b5802b07a23ddc01884171efe3da401a8133059e012c68c804522a604d201ac07705623d8c7c181c300ce1b32018c02117ea26dc1828078805f15042aa9169212100b600185d918ce00b41fc804321e500b679983f71e7d00ae7be8efb03723dc2014c0930033001c00180d9000a014c0468017021e009c5f2807109ba0062013c02118cd006e87e8f3507f2439a008c01b0021007604c8051000e1f34242891080370384003813f0282002400d90d5216e3f2c87e910d247240c402d8a5f0075006e09f80090132006c09f80090282038404c8537000e48e400e8fad1f8e3e8c02d855503823f3c01780d71f3610640288f45026a03540638f1312210076940809880233bb4773801300223bca009c00700120194230800f0516477412e4011800e038404c8ee70022004c759923900374a041ec40139dce3bb42aa80670502035c3aa801d0ece39dc1fd828c8023014c003845d08be04cc52b8ef705260acc1588eb307b2340c2aa8039069a047a007c053001e0044038400f801204fc00e813d02a6001c0468a05001e3bb486a90b71f96004c1f0910b0c362282009c0d91e76001c1ee800521da00fc00b400f800e02340a98009027e281402982bf0526263c00e801301b2003c1ee8005002e15cc091801f1a32303416882a30f0a006a009c01d01c2039c02488ed1dce40c420b8013043a3bd2008c009027e04f40888117003a054c003808d0022393c7768e5121aa42dc79d8fcb21fa03647bd80b301721084887802704fe09ec82f81b7006a423c0dd80ee804f0c1416882c9112e34640b58cd0803b037c06a834d1dcd004619384dd02a6014c003808d003a006c18283510e6e449c6cb80af0832107407390d12206003c0028010803b0c9c26e830306a21cdc8938d97015e10641a080e721a23cd47e381ef001e40c482e401b800e007478e801a803b001c00e802715d62a0451a82f7181a007c0e8883a804f222400391d3060a1cdc37d82a3164a007c595401d972a21d438f8ade8037137455b8a81003e02c4182841d0035005e0a98053011a00248ff8341002e269c50c8be7004e09041218b5d15fe3c7454a40178012118408c8489003a040c33489aa801f0364000c00b02a6005c0008009001e3ddc7b38f6300ca151c0e18d650d9a1d6c3ac8f830dfe1e4c9e8920b0efe3da4307829324123e02007c00b02a6001c00b8001001e0a3c1d790890a92070c6a482dd0b92198c3c5910521a20a6435985270179003e0058153000e005c000800f2162422410981c31a921c0c06f871d0ece3cd4123809d0519003e0058153001d005e00580170011000600581530012000400bcf7d22021184007c419001b008464640018016001c1f0806d020a054c004800d00023ddc7b3800f00ca151c12582811efe1d4c2b1918f0e8205d40d24001801a002c00383e100da04144f3815300a6000400b83af0052417429f87630ac6175c4249102805307240168a23017224d200bc08b0012017400383412162097446389b302aa1d4c088809b0d61000603681050016054c14783af020600048f481a5041a00b2006c00d01be3bea006c00b075e037c79a400b800e0f541eb83d101be0364014800b1e763ccc79e8f291df60aac02a8f228017001c1ea83d707a2037c004802901b2))) (q (q (ReplayFast.packedGroup 4 0x1774012400f800e002c68c808d180202340058007003e301400480ad011a000c00a8c0326e2195c5f78be516922e4c51a84fb15d206f453f400b8016003c056808d00a6004439b9127281a004c00b8cd102d6015a00bc045197d004e00480ad064e319c42e8b75002634fc0088739155e04e404680170b3632f200bc00f001202b41938c6710ba2dd40098d3f155e182c049820503220bdc0a88f1d0ada32fc0968253063602343258343107609d472b81db0dea24240c04013845e02b2007c00f015a04b40048c670982004439b82d307da320a008d1d30159003e2b6800f015a0c140018015064e0024633885d16ea00449aa883d019e2f02008c0ad26aa0c9c5ec8c9f05861bec0c48b36801f02b41828e250012319c0568327060a21749aa8b751792181c66780cf06a10036046826517f5002e0468bfe80130234005800917fd002e029800d00120284001819b001632aa006c3051c4a01c2005c05300e204b4182800702860df40048003107a32fc39b84df26aa11646a086f91782186407980f5021e11ec0038397024a0bca004c0030016323c0c2800d011a01340038d19003e014c038800900d100360238006801706d400383cf07ba000c00840099c4a01aa002ce2515550006002800300023bb2002c00b027e01fc002800301c2) (ReplayFast.packedGroup 3 0x409c8075000a34dc6314001801202b400691d30e6e449c000935b02220c9c18280070016007c39c80a3022a1b7c30f8c6b02021304312826902f10006056800d0012474c39c87bf0dbe0c147128327000e002c68c801f011a000c6588c6d002a34dc312885d02e63314559809322262de407e859b277e0004092818f072e087c14e400f800e002c68c8009156234fc634400d800e002c00f808d001e0044006848918190036008800f001a02b2008c00f000e002c68c801f015a0024046805317d6222c60f8c0909820cd408c943b11fa01cc9028b4f0dd61bc409c831b0f7e1f546018f5f22561e1c69a8af10a52)) (q (ReplayFast.packedGroup 1 0x13043128cc1198623c439b836b0136137c52d836d00fa03fc05880b70041000e000800d015a04e4117800e8003003418280ad064e002c00480071c4a) (ReplayFast.packedGroup 0 0x15a003419380070016346400f80090002000c20f8c6923a6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27682 : (runProg 6 (evenMask 217) (s27682,get4 s27682 0) p27682).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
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
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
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
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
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
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3907 := (m.poolC true [14] [16, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4225 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4393 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4541 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 59] [16] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6171 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6191 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6291 := (m.poolC false [10, 63] [60] 0 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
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
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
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
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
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
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h12 h14 h28 h42 h44 h56 h64 h72 h76 h80 h84 h88 h103 h106 h118 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u108 := (R u44 Z2242 44)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s27682 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4246,(R (R (R Z7352 u28 28) u64 64) u128 128),(R u1 Z3 1)⟩,⟨(R Z1142 u88 88),(R Z5358 u84 84),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1948,(R (R Z5735 u42 42) u106 106),Z1948,Z1948⟩,⟨Z2976,(R Z6494 u28 28),Z2976,Z2976⟩⟩,⟨⟨(R u12 Z161 12),Z4515,Z7589,(R u12 Z161 12)⟩,⟨Z1348,Z5458,Z1348,Z1348⟩,⟨(R u44 Z2248 44),(R (R (R Z5818 u42 42) u103 103) u106 106),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6742,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u14 (R u12 Z470 12) 14),(R (R Z4670 u42 42) u106 106),(R (R Z7786 u64 64) u128 128),(R u14 (R u12 Z470 12) 14)⟩,⟨(R u29 Z1501 29),Z5554,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2505 49),Z5992,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3500,(R Z6905 u88 88),Z3500,Z3500⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5253,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1760 u106 106),Z5641,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2666,Z6171,Z2666,Z2666⟩,⟨Z3764,(R (R Z7171 u64 64) u128 128),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4293 u84 84),Z7491,(R u65 Z29 65)⟩,⟨Z1169,(R (R (R (R Z5390 u42 42) u84 84) u103 103) u106 106),Z1169,Z1169⟩,⟨Z1996,Z5752,Z1996,Z1996⟩,⟨Z3006,(R Z6550 u118 118),Z3006,Z3006⟩⟩,⟨⟨(R u72 Z276 72),Z4568,(R (R (R (R Z7642 u28 28) u64 64) u88 88) u128 128),(R u72 Z276 72)⟩,⟨(R Z1385 u28 28),(R Z5483 u103 103),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u109 Z2317 109),(R (R Z5834 u56 56) u103 103),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3255,Z6796,Z3255,Z3255⟩⟩,⟨⟨Z550,Z4724,Z550,Z550⟩,⟨Z1553,(R (R Z5571 u42 42) u106 106),Z1553,Z1553⟩,⟨(R u49 Z2523 49),Z6032,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3559,(R Z6959 u88 88),Z3559,Z3559⟩⟩,⟨⟨Z943,Z5276,Z943,Z943⟩,⟨(R Z1817 u103 103),Z5667,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2754,Z6256,Z2754,Z2754⟩,⟨Z3818,Z7219,Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4340 u103 103),(R Z7513 u28 28),(R u65 Z63 65)⟩,⟨Z1206,(R Z5409 u84 84),Z1206,Z1206⟩,⟨(R u72 Z2069 72),(R (R Z5772 u42 42) u106 106),(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨Z3035,Z6592,Z3035,Z3035⟩⟩,⟨⟨(R Z325 u8 8),(R (R (R Z4622 u42 42) u103 103) u106 106),(R (R (R Z7687 u64 64) u88 88) u128 128),(R Z325 u8 8)⟩,⟨Z1440,Z5500,Z1440,Z1440⟩,⟨(R u45 (R u14 Z2338 14) 45),(R (R Z5850 u42 42) u106 106),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3337,(R Z6825 u88 88),Z3337,Z3337⟩⟩,⟨⟨(R u44 (R u12 Z580 12) 44),Z5211,(R u44 (R u12 Z580 12) 44),(R u44 (R u12 Z580 12) 44)⟩,⟨(R u93 Z1591 93),Z5592,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2575,Z6078,Z2575,Z2575⟩,⟨Z3619,(R (R Z7033 u64 64) u128 128),Z3619,Z3619⟩⟩,⟨⟨Z995,(R (R Z5293 u42 42) u106 106),Z995,Z995⟩,⟨(R u44 Z1833 44),(R (R (R Z5689 u42 42) u56 56) u106 106),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R Z2834 u103 103),Z6394,(R Z2834 u103 103),(R Z2834 u103 103)⟩,⟨Z3875,Z7251,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4422,Z7553,(R u1 Z101 1)⟩,⟨Z1307,Z5437,Z1307,Z1307⟩,⟨(R u44 Z2198 44),(R Z5795 u103 103),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u44 Z3060 44),(R (R (R Z6686 u64 64) u118 118) u128 128),(R u44 Z3060 44),(R u44 Z3060 44)⟩⟩,⟨⟨(R u72 Z392 72),(R (R Z4651 u42 42) u106 106),(R (R (R Z7732 u28 28) u64 64) u128 128),(R u72 Z392 72)⟩,⟨(R u93 Z1485 93),Z5527,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2409 109),(R Z5869 u56 56),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3454,Z6848,Z3454,Z3454⟩⟩,⟨⟨(R Z750 u13 13),(R Z5231 u56 56),(R Z750 u13 13),(R Z750 u13 13)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5623,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2613 113),(R Z6126 u28 28),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3684,(R (R Z7094 u64 64) u128 128),Z3684,Z3684⟩⟩,⟨⟨(R u93 Z1083 93),(R Z5309 u56 56),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1865 u108 108),(R (R Z5710 u42 42) u106 106),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u49 Z2902 49),Z6444,(R u49 Z2902 49),(R u49 Z2902 49)⟩,⟨Z4196,Z7318,Z4196,Z4196⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4255 u84 84),Z7362,(R u1 Z11 1)⟩,⟨(R Z1146 u118 118),(R Z5373 u84 84),(R Z1146 u118 118),(R Z1146 u118 118)⟩,⟨Z1972,Z5740,Z1972,Z1972⟩,⟨Z2987,(R Z6510 u28 28),Z2987,Z2987⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R Z4538 u56 56),(R (R Z7604 u64 64) u128 128),(R (R Z191 u76 76) u84 84)⟩,⟨Z1355,Z5463,Z1355,Z1355⟩,⟨(R u44 (R u12 Z2252 12) 44),(R (R (R Z5822 u42 42) u103 103) u106 106),(R u44 (R u12 Z2252 12) 44),(R u44 (R u12 Z2252 12) 44)⟩,⟨(R Z3181 u64 64),(R Z6752 u88 88),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u106 106),(R Z4678 u56 56),Z7806,(R (R (R Z508 u76 76) u78 78) u106 106)⟩,⟨(R u29 Z1505 29),(R (R (R Z5559 u42 42) u103 103) u106 106),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2509 113),Z6006,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3506,(R Z6921 u28 28),Z3506,Z3506⟩⟩,⟨⟨Z906,Z5259,Z906,Z906⟩,⟨Z1765,Z5646,Z1765,Z1765⟩,⟨(R Z2676 u84 84),(R Z6191 u28 28),(R Z2676 u84 84),(R Z2676 u84 84)⟩,⟨Z3773,(R Z7177 u28 28),Z3773,Z3773⟩⟩⟩,⟨⟨⟨Z35,(R Z4310 u84 84),Z7497,Z35⟩,⟨Z1173,(R (R Z5395 u84 84) u103 103),Z1173,Z1173⟩,⟨Z2030,(R Z5757 u56 56),Z2030,Z2030⟩,⟨Z3016,Z6560,Z3016,Z3016⟩⟩,⟨⟨(R u72 Z289 72),Z4584,(R (R Z7647 u88 88) u118 118),(R u72 Z289 72)⟩,⟨Z1392,(R Z5487 u103 103),Z1392,Z1392⟩,⟨(R u109 Z2321 109),(R (R Z5838 u42 42) u106 106),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3261 u128 128),(R Z6807 u28 28),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z556,(R Z5194 u84 84),Z556,Z556⟩,⟨(R u29 Z1557 29),Z5575,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2527 49),Z6046,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3572,(R (R (R Z6981 u64 64) u88 88) u128 128),Z3572,Z3572⟩⟩,⟨⟨Z960,Z5280,Z960,Z960⟩,⟨Z1821,Z5675,Z1821,Z1821⟩,⟨Z2802,(R (R Z6291 u64 64) u128 128),Z2802,Z2802⟩,⟨Z3843,(R Z7232 u88 88),Z3843,Z3843⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4356 u56 56),(R (R (R Z7521 u28 28) u64 64) u128 128),(R u65 Z67 65)⟩,⟨(R (R Z1227 u8 8) u56 56),(R Z5416 u84 84),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨Z2073,Z5777,Z2073,Z2073⟩,⟨Z3043,(R Z6610 u118 118),Z3043,Z3043⟩⟩,⟨⟨(R u72 Z332 72),(R Z4626 u103 103),(R (R Z7692 u28 28) u118 118),(R u72 Z332 72)⟩,⟨(R (R Z1460 u76 76) u84 84),(R Z5505 u56 56),(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨(R u109 Z2363 109),Z5854,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3353,(R Z6830 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5216,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1595 93),(R (R Z5601 u42 42) u106 106),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2579 49),Z6086,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3635,(R Z7057 u28 28),Z3635,Z3635⟩⟩,⟨⟨Z1002,(R (R Z5297 u42 42) u106 106),Z1002,Z1002⟩,⟨Z1837,(R Z5694 u56 56),Z1837,Z1837⟩,⟨(R Z2838 u103 103),(R Z6404 u88 88),(R Z2838 u103 103),(R Z2838 u103 103)⟩,⟨Z3879,Z7266,Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4444 u42 42) u106 106),(R (R Z7565 u64 64) u128 128),(R u65 Z115 65)⟩,⟨(R Z1328 u28 28),Z5441,(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨Z2229,(R (R Z5799 u42 42) u106 106),Z2229,Z2229⟩,⟨Z3087,(R (R Z6700 u64 64) u128 128),Z3087,Z3087⟩⟩,⟨⟨Z406,(R (R Z4656 u42 42) u106 106),Z7742,Z406⟩,⟨(R u93 Z1489 93),(R (R Z5535 u42 42) u106 106),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2421 109),Z5954,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3460,Z6857,Z3460,Z3460⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z5235,(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5627 u103 103),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2617 113),Z6134,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3696,(R (R (R Z7127 u28 28) u64 64) u128 128),Z3696,Z3696⟩⟩,⟨⟨Z1096,(R Z5318 u84 84),Z1096,Z1096⟩,⟨(R Z1869 u108 108),Z5720,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u113 Z2927 113),(R Z6454 u88 88),(R u113 Z2927 113),(R u113 Z2927 113)⟩,⟨Z4206,Z7322,Z4206,Z4206⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4262 u84 84),(R (R Z7376 u64 64) u128 128),(R u65 Z21 65)⟩,⟨Z1153,(R Z5377 u84 84),Z1153,Z1153⟩,⟨(R Z1976 u118 118),Z5744,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R Z2995 u106 106),(R Z6524 u28 28),(R Z2995 u106 106),(R Z2995 u106 106)⟩⟩,⟨⟨Z244,(R Z4559 u103 103),(R (R Z7622 u64 64) u128 128),Z244⟩,⟨Z1359,(R Z5473 u103 103),Z1359,Z1359⟩,⟨(R u44 (R u12 Z2262 12) 44),(R Z5826 u103 103),(R u44 (R u12 Z2262 12) 44),(R u44 (R u12 Z2262 12) 44)⟩,⟨(R (R Z3208 u118 118) u128 128),(R (R Z6763 u64 64) u128 128),(R (R Z3208 u118 118) u128 128),(R (R Z3208 u118 118) u128 128)⟩⟩,⟨⟨(R u12 Z513 12),Z4686,(R (R (R Z7848 u64 64) u118 118) u128 128),(R u12 Z513 12)⟩,⟨(R u29 Z1509 29),(R Z5563 u103 103),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2513 113),Z6014,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3531,(R Z6948 u28 28),Z3531,Z3531⟩⟩,⟨⟨Z927,Z5263,Z927,Z927⟩,⟨Z1788,Z5652,Z1788,Z1788⟩,⟨(R Z2680 u84 84),Z6200,(R Z2680 u84 84),(R Z2680 u84 84)⟩,⟨Z3797,(R Z7203 u88 88),Z3797,Z3797⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4316,(R Z7502 u88 88),(R u1 Z39 1)⟩,⟨(R Z1195 u88 88),(R (R (R (R Z5399 u42 42) u56 56) u84 84) u106 106),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2041,(R Z5762 u103 103),Z2041,Z2041⟩,⟨Z3026,Z6570,Z3026,Z3026⟩⟩,⟨⟨Z314,(R (R Z4595 u42 42) u106 106),(R (R (R Z7659 u64 64) u88 88) u128 128),Z314⟩,⟨Z1396,(R (R Z5491 u42 42) u106 106),Z1396,Z1396⟩,⟨(R u109 Z2325 109),(R (R Z5842 u42 42) u106 106),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3319,Z6815,Z3319,Z3319⟩⟩,⟨⟨(R Z560 u76 76),(R Z5199 u84 84),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u29 Z1567 29),Z5579,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2531 49),(R Z6054 u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3591,Z6995,Z3591,Z3591⟩⟩,⟨⟨(R Z983 u84 84),(R (R (R Z5285 u42 42) u103 103) u106 106),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1825,(R Z5681 u103 103),Z1825,Z1825⟩,⟨(R Z2810 u56 56),(R Z6358 u28 28),(R Z2810 u56 56),(R Z2810 u56 56)⟩,⟨Z3854,(R Z7239 u28 28),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4368,Z7529,(R u65 Z71 65)⟩,⟨Z1278,(R Z5423 u103 103),Z1278,Z1278⟩,⟨Z2083,Z5782,Z2083,Z2083⟩,⟨Z3047,(R (R Z6628 u64 64) u128 128),Z3047,Z3047⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z4636 u56 56) u103 103),(R (R (R Z7704 u28 28) u64 64) u128 128),(R Z352 u103 103)⟩,⟨(R (R Z1465 u76 76) u84 84),(R (R Z5514 u42 42) u106 106),(R (R Z1465 u76 76) u84 84),(R (R Z1465 u76 76) u84 84)⟩,⟨(R u45 Z2384 45),(R Z5859 u56 56),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3382,(R (R (R Z6838 u28 28) u64 64) u128 128),Z3382,Z3382⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z5221,(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z5607,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u49 Z2589 49),(R (R Z6098 u64 64) u128 128),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3642,(R Z7084 u28 28),Z3642,Z3642⟩⟩,⟨⟨(R Z1011 u28 28),Z5301,(R Z1011 u28 28),(R Z1011 u28 28)⟩,⟨Z1848,(R Z5698 u56 56),Z1848,Z1848⟩,⟨(R (R (R Z2888 u88 88) u118 118) u128 128),Z6414,(R (R (R Z2888 u88 88) u118 118) u128 128),(R (R (R Z2888 u88 88) u118 118) u128 128)⟩,⟨Z3883,(R (R Z7291 u64 64) u128 128),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4478,(R (R Z7573 u88 88) u118 118),(R u65 Z125 65)⟩,⟨Z1336,(R (R Z5447 u42 42) u106 106),Z1336,Z1336⟩,⟨Z2233,Z5808,Z2233,Z2233⟩,⟨(R (R Z3101 u108 108) u128 128),Z6714,(R (R Z3101 u108 108) u128 128),(R (R Z3101 u108 108) u128 128)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4661 u42 42) u106 106),Z7757,(R u65 Z434 65)⟩,⟨(R u93 Z1493 93),Z5539,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R Z2459 u16 16) u64 64),Z5974,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3465,(R (R Z6873 u64 64) u128 128),Z3465,Z3465⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u78 78) 80),Z5242,(R u80 (R (R Z826 u76 76) u78 78) 80),(R u80 (R (R Z826 u76 76) u78 78) 80)⟩,⟨(R Z1733 u42 42),(R (R Z5632 u42 42) u106 106),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R Z2651 u56 56),Z6148,(R Z2651 u56 56),(R Z2651 u56 56)⟩,⟨Z3735,(R (R Z7136 u64 64) u128 128),Z3735,Z3735⟩⟩,⟨⟨Z1108,(R Z5331 u84 84),Z1108,Z1108⟩,⟨(R u109 Z1906 109),(R Z5726 u103 103),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2942,(R Z6470 u88 88),Z2942,Z2942⟩,⟨(R (R Z4226 u42 42) u106 106),(R (R Z7332 u28 28) u88 88),(R (R Z4226 u42 42) u106 106),(R (R Z4226 u42 42) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4278 u84 84),(R (R Z7396 u64 64) u128 128),(R u65 Z25 65)⟩,⟨Z1160,(R Z5384 u84 84),Z1160,Z1160⟩,⟨Z1984,(R Z5748 u56 56),Z1984,Z1984⟩,⟨Z2999,Z6538,Z2999,Z2999⟩⟩,⟨⟨(R u14 Z264 14),(R (R Z4563 u42 42) u106 106),(R (R Z7634 u28 28) u88 88),(R u14 Z264 14)⟩,⟨(R Z1381 u28 28),(R Z5477 u56 56),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u109 Z2313 109),(R Z5830 u103 103),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3233 u64 64),Z6771,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u12 Z519 12),(R Z4711 u56 56),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u93 Z1530 93),(R (R Z5567 u42 42) u106 106),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2518 113),Z6024,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3545,Z6955,Z3545,Z3545⟩⟩,⟨⟨(R Z933 u84 84),(R Z5269 u103 103),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R Z1812 u103 103),Z5660,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R Z2731 u118 118),Z6220,(R Z2731 u118 118),(R Z2731 u118 118)⟩,⟨Z3811,Z7209,Z3811,Z3811⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4333,(R Z7509 u88 88),(R u1 Z43 1)⟩,⟨(R Z1199 u88 88),(R (R Z5404 u56 56) u84 84),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R (R Z2055 u8 8) u56 56),(R (R Z5768 u42 42) u106 106),(R (R Z2055 u8 8) u56 56),(R (R Z2055 u8 8) u56 56)⟩,⟨Z3031,(R Z6582 u118 118),Z3031,Z3031⟩⟩,⟨⟨Z320,Z4611,(R (R Z7673 u88 88) u118 118),Z320⟩,⟨Z1409,Z5496,Z1409,Z1409⟩,⟨(R u45 Z2331 45),(R (R Z5846 u42 42) u106 106),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3326,(R Z6820 u88 88),Z3326,Z3326⟩⟩,⟨⟨Z564,(R (R Z5204 u56 56) u84 84),Z564,Z564⟩,⟨(R u93 Z1581 93),(R Z5583 u56 56),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2552 113),Z6064,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3615,(R Z7011 u118 118),Z3615,Z3615⟩⟩,⟨⟨Z988,(R Z5289 u103 103),Z988,Z988⟩,⟨(R u44 Z1829 44),(R Z5685 u103 103),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨Z2820,Z6368,Z2820,Z2820⟩,⟨Z3866,(R Z7246 u28 28),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4395 u42 42) u106 106),Z7536,(R u1 Z91 1)⟩,⟨(R u93 Z1292 93),Z5429,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2128 109),(R Z5790 u103 103),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z3051,(R (R Z6672 u64 64) u128 128),Z3051,Z3051⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),(R Z4644 u103 103),(R (R (R Z7722 u28 28) u64 64) u128 128),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u29 Z1474 29),Z5520,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2395 45),(R Z5864 u56 56),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3390,(R Z6843 u118 118),Z3390,Z3390⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),(R Z5227 u103 103),(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R u80 Z1638 80),(R Z5617 u103 103),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u113 Z2603 113),Z6118,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3649,(R Z7090 u118 118),Z3649,Z3649⟩⟩,⟨⟨(R u93 Z1070 93),Z5305,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1856,(R Z5703 u56 56),Z1856,Z1856⟩,⟨(R (R (R Z2892 u88 88) u118 118) u128 128),(R Z6430 u118 118),(R (R (R Z2892 u88 88) u118 118) u128 128),(R (R (R Z2892 u88 88) u118 118) u128 128)⟩,⟨Z3907,Z7310,Z3907,Z3907⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4498 u56 56),(R Z7580 u28 28),(R u65 Z129 65)⟩,⟨Z1344,Z5451,Z1344,Z1344⟩,⟨(R Z2238 u108 108),(R Z5812 u56 56),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3105,Z6735,Z3105,Z3105⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4666 u42 42) u106 106),(R (R Z7767 u64 64) u128 128),(R u65 Z447 65)⟩,⟨(R u93 Z1497 93),Z5548,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2490 49),(R Z5984 u88 88),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3491,Z6887,Z3491,Z3491⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5249,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1737 u42 42),(R (R Z5637 u42 42) u106 106),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨Z2659,Z6156,Z2659,Z2659⟩,⟨Z3758,Z7146,Z3758,Z3758⟩⟩,⟨⟨Z1117,(R Z5346 u84 84),Z1117,Z1117⟩,⟨Z1937,(R Z5731 u103 103),Z1937,Z1937⟩,⟨Z2964,(R Z6478 u88 88),Z2964,Z2964⟩,⟨Z4231,(R Z7343 u28 28),Z4231,Z4231⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4250,Z7354,(R u1 Z4 1)⟩,⟨(R (R Z1143 u88 88) u118 118),(R (R Z5359 u56 56) u84 84),(R (R Z1143 u88 88) u118 118),(R (R Z1143 u88 88) u118 118)⟩,⟨Z1957,(R (R Z5736 u42 42) u106 106),Z1957,Z1957⟩,⟨Z2979,(R Z6496 u28 28),Z2979,Z2979⟩⟩,⟨⟨(R Z164 u8 8),(R (R Z4526 u42 42) u106 106),Z7591,(R Z164 u8 8)⟩,⟨Z1349,Z5459,Z1349,Z1349⟩,⟨(R u44 (R u12 Z2249 12) 44),(R (R (R (R Z5819 u42 42) u56 56) u103 103) u106 106),(R u44 (R u12 Z2249 12) 44),(R u44 (R u12 Z2249 12) 44)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6744,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u14 (R u12 Z471 12) 14),(R (R Z4671 u42 42) u106 106),(R (R Z7793 u64 64) u128 128),(R u14 (R u12 Z471 12) 14)⟩,⟨(R u29 Z1502 29),(R Z5555 u56 56),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2506 113),Z5994,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3501,(R Z6906 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5254 u56 56),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1761,(R Z5643 u56 56),Z1761,Z1761⟩,⟨Z2668,Z6178,Z2668,Z2668⟩,⟨Z3765,(R (R Z7172 u64 64) u128 128),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4294 u84 84),Z7492,(R u65 Z31 65)⟩,⟨Z1170,(R (R Z5391 u84 84) u103 103),Z1170,Z1170⟩,⟨Z1998,(R Z5753 u103 103),Z1998,Z1998⟩,⟨Z3009,(R Z6552 u118 118),Z3009,Z3009⟩⟩,⟨⟨(R u72 Z277 72),(R Z4575 u56 56),(R Z7643 u88 88),(R u72 Z277 72)⟩,⟨Z1388,(R (R Z5484 u56 56) u103 103),Z1388,Z1388⟩,⟨(R u109 Z2318 109),(R Z5835 u103 103),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z3258 u128 128),Z6803,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z551,Z4730,Z551,Z551⟩,⟨(R u29 Z1554 29),Z5572,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2524 49),Z6034,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3560,(R (R Z6970 u64 64) u128 128),Z3560,Z3560⟩⟩,⟨⟨Z953,(R Z5277 u103 103),Z953,Z953⟩,⟨Z1818,(R Z5672 u103 103),Z1818,Z1818⟩,⟨(R Z2757 u56 56),Z6258,(R Z2757 u56 56),(R Z2757 u56 56)⟩,⟨Z3821,(R (R Z7226 u64 64) u128 128),Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4342 u42 42) u106 106),(R Z7516 u28 28),(R u65 Z64 65)⟩,⟨Z1212,(R Z5410 u84 84),Z1212,Z1212⟩,⟨Z2070,(R (R Z5773 u42 42) u106 106),Z2070,Z2070⟩,⟨Z3037,(R (R Z6598 u64 64) u128 128),Z3037,Z3037⟩⟩,⟨⟨(R u72 Z328 72),(R (R (R Z4623 u42 42) u103 103) u106 106),(R Z7688 u28 28),(R u72 Z328 72)⟩,⟨Z1443,Z5501,Z1443,Z1443⟩,⟨(R u45 (R u14 Z2339 14) 45),(R (R Z5851 u42 42) u106 106),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3339,(R Z6826 u88 88),Z3339,Z3339⟩⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),Z5213,(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨(R u93 Z1592 93),Z5593,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2576 49),Z6080,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3620,(R Z7042 u28 28),Z3620,Z3620⟩⟩,⟨⟨Z996,(R (R (R Z5294 u42 42) u56 56) u106 106),Z996,Z996⟩,⟨Z1834,(R (R Z5690 u42 42) u106 106),Z1834,Z1834⟩,⟨Z2835,(R (R Z6398 u64 64) u128 128),Z2835,Z2835⟩,⟨Z3876,(R (R Z7256 u64 64) u128 128),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4431,Z7555,(R u1 Z102 1)⟩,⟨Z1315,Z5438,Z1315,Z1315⟩,⟨(R u44 Z2199 44),(R (R Z5796 u42 42) u106 106),(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R u44 Z3066 44),(R (R (R Z6688 u64 64) u118 118) u128 128),(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨(R u80 (R u72 Z394 72) 80),(R (R Z4652 u42 42) u106 106),Z7733,(R u80 (R u72 Z394 72) 80)⟩,⟨(R u93 Z1486 93),(R Z5528 u56 56),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2411 109),(R Z5870 u56 56),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3455,Z6850,Z3455,Z3455⟩⟩,⟨⟨(R u80 Z755 80),Z5232,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5624,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2614 113),(R Z6128 u28 28),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3689,(R (R Z7106 u64 64) u128 128),Z3689,Z3689⟩⟩,⟨⟨(R u93 Z1088 93),Z5310,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R Z1866 u108 108),Z5712,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u49 Z2907 49),(R (R Z6448 u64 64) u128 128),(R u49 Z2907 49),(R u49 Z2907 49)⟩,⟨Z4198,(R (R Z7319 u64 64) u128 128),Z4198,Z4198⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4256 u84 84),(R (R Z7369 u64 64) u128 128),(R u1 Z18 1)⟩,⟨(R (R Z1147 u88 88) u118 118),(R (R Z5374 u84 84) u103 103),(R (R Z1147 u88 88) u118 118),(R (R Z1147 u88 88) u118 118)⟩,⟨(R Z1973 u118 118),Z5741,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2990,(R Z6512 u28 28),Z2990,Z2990⟩⟩,⟨⟨(R u1 Z195 1),Z4541,Z7606,(R u1 Z195 1)⟩,⟨Z1356,Z5464,Z1356,Z1356⟩,⟨(R u44 Z2259 44),(R Z5823 u103 103),(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨(R Z3182 u64 64),Z6754,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z4679 u56 56),(R (R Z7807 u64 64) u128 128),(R (R Z509 u76 76) u106 106)⟩,⟨(R u29 (R u14 Z1506 14) 29),(R Z5560 u103 103),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u113 Z2510 113),Z6008,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3512,(R (R Z6931 u64 64) u128 128),Z3512,Z3512⟩⟩,⟨⟨Z907,(R Z5260 u103 103),Z907,Z907⟩,⟨Z1770,(R Z5647 u56 56),Z1770,Z1770⟩,⟨(R Z2677 u84 84),(R Z6192 u28 28),(R Z2677 u84 84),(R Z2677 u84 84)⟩,⟨Z3793,Z7180,Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4312 u84 84),Z7498,(R u1 Z36 1)⟩,⟨Z1187,(R (R Z5396 u84 84) u103 103),Z1187,Z1187⟩,⟨Z2031,Z5758,Z2031,Z2031⟩,⟨Z3017,Z6564,Z3017,Z3017⟩⟩,⟨⟨Z292,Z4588,(R (R (R Z7651 u64 64) u88 88) u128 128),Z292⟩,⟨Z1393,(R (R Z5488 u42 42) u106 106),Z1393,Z1393⟩,⟨(R u109 Z2322 109),(R (R (R Z5839 u42 42) u56 56) u106 106),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3263,Z6808,Z3263,Z3263⟩⟩,⟨⟨Z557,(R Z5195 u84 84),Z557,Z557⟩,⟨(R u29 Z1564 29),Z5576,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2528 49),Z6048,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3574,(R (R Z6987 u28 28) u118 118),Z3574,Z3574⟩⟩,⟨⟨Z962,Z5282,Z962,Z962⟩,⟨Z1822,Z5678,Z1822,Z1822⟩,⟨Z2804,(R (R Z6292 u64 64) u128 128),Z2804,Z2804⟩,⟨Z3845,(R (R Z7233 u88 88) u118 118),Z3845,Z3845⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4358,Z7522,(R u65 Z68 65)⟩,⟨Z1254,Z5419,Z1254,Z1254⟩,⟨(R u72 Z2074 72),(R Z5779 u56 56),(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨Z3044,Z6614,Z3044,Z3044⟩⟩,⟨⟨(R u72 Z334 72),(R Z4628 u103 103),(R (R (R Z7696 u28 28) u64 64) u128 128),(R u72 Z334 72)⟩,⟨(R Z1462 u76 76),Z5506,(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R (R Z2381 u78 78) u106 106),Z5856,(R (R Z2381 u78 78) u106 106),(R (R Z2381 u78 78) u106 106)⟩,⟨Z3357,(R Z6831 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R u14 Z688 14),Z5217,(R u14 Z688 14),(R u14 Z688 14)⟩,⟨Z1606,Z5602,Z1606,Z1606⟩,⟨(R u49 Z2586 49),Z6088,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3637,(R (R Z7067 u64 64) u128 128),Z3637,Z3637⟩⟩,⟨⟨Z1005,Z5298,Z1005,Z1005⟩,⟨(R u44 Z1838 44),Z5695,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R Z2839 u103 103),(R Z6408 u28 28),(R Z2839 u103 103),(R Z2839 u103 103)⟩,⟨Z3880,(R (R Z7271 u64 64) u128 128),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4446,(R (R Z7567 u28 28) u88 88),(R u65 Z116 65)⟩,⟨(R Z1330 u28 28),Z5442,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2230,(R (R Z5800 u42 42) u106 106),Z2230,Z2230⟩,⟨Z3093,(R (R Z6708 u64 64) u128 128),Z3093,Z3093⟩⟩,⟨⟨(R u1 Z408 1),(R (R (R Z4658 u42 42) u56 56) u106 106),Z7745,(R u1 Z408 1)⟩,⟨(R u93 Z1490 93),Z5536,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2424 109),Z5956,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3462,Z6860,Z3462,Z3462⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z5238,(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5629 u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2628,Z6136,Z2628,Z2628⟩,⟨Z3704,Z7128,Z3704,Z3704⟩⟩,⟨⟨Z1101,(R Z5322 u84 84),Z1101,Z1101⟩,⟨(R Z1870 u108 108),Z5722,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u113 Z2933 113),(R Z6456 u88 88),(R u113 Z2933 113),(R u113 Z2933 113)⟩,⟨Z4215,Z7324,Z4215,Z4215⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4266 u84 84),(R (R Z7387 u64 64) u128 128),(R u65 Z22 65)⟩,⟨Z1154,(R Z5379 u84 84),Z1154,Z1154⟩,⟨Z1980,Z5745,Z1980,Z1980⟩,⟨(R Z2996 u106 106),(R (R (R Z6532 u28 28) u64 64) u128 128),(R Z2996 u106 106),(R Z2996 u106 106)⟩⟩,⟨⟨Z247,(R Z4560 u103 103),(R (R Z7629 u64 64) u128 128),Z247⟩,⟨Z1360,(R (R Z5474 u42 42) u106 106),Z1360,Z1360⟩,⟨(R u45 Z2297 45),(R Z5827 u103 103),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R Z3209 u118 118),(R Z6768 u28 28),(R Z3209 u118 118),(R Z3209 u118 118)⟩⟩,⟨⟨(R u12 Z515 12),Z4687,(R u12 Z515 12),(R u12 Z515 12)⟩,⟨(R u29 (R u14 Z1510 14) 29),(R Z5564 u103 103),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u113 Z2514 113),Z6016,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3536,Z6949,Z3536,Z3536⟩⟩,⟨⟨(R Z930 u84 84),(R Z5264 u56 56),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1789,(R (R Z5656 u42 42) u106 106),Z1789,Z1789⟩,⟨(R u49 Z2682 49),Z6202,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3799,(R Z7204 u28 28),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4318,(R Z7503 u88 88),(R u1 Z40 1)⟩,⟨(R Z1196 u88 88),(R (R (R Z5401 u42 42) u84 84) u106 106),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R Z2052 u8 8),(R Z5765 u103 103),(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨Z3028,Z6572,Z3028,Z3028⟩⟩,⟨⟨Z315,(R (R Z4596 u42 42) u106 106),(R Z7661 u88 88),Z315⟩,⟨Z1406,(R (R Z5493 u42 42) u106 106),Z1406,Z1406⟩,⟨(R u109 Z2326 109),(R (R (R Z5843 u42 42) u56 56) u106 106),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3320,(R (R Z6817 u64 64) u128 128),Z3320,Z3320⟩⟩,⟨⟨(R Z561 u76 76),(R (R (R Z5201 u42 42) u84 84) u106 106),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u29 Z1568 29),Z5580,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2532 49),(R Z6056 u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3595,(R (R Z7000 u64 64) u128 128),Z3595,Z3595⟩⟩,⟨⟨(R Z984 u84 84),(R Z5286 u103 103),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u44 Z1826 44),(R Z5682 u103 103),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2815,Z6362,Z2815,Z2815⟩,⟨Z3855,(R Z7240 u28 28),Z3855,Z3855⟩⟩⟩,⟨⟨⟨Z87,Z4370,Z7533,Z87⟩,⟨(R u93 Z1281 93),Z5425,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2107 u42 42),Z5787,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3048,(R Z6654 u118 118),Z3048,Z3048⟩⟩,⟨⟨(R u72 Z380 72),(R Z4637 u103 103),(R (R Z7707 u28 28) u118 118),(R u72 Z380 72)⟩,⟨(R u29 Z1468 29),Z5515,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2385 45),Z5860,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3384,Z6839,Z3384,Z3384⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z5223,(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R (R Z1630 u16 16) u64 64),Z5608,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u49 Z2590 49),(R (R Z6100 u64 64) u128 128),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3644,Z7085,Z3644,Z3644⟩⟩,⟨⟨Z1042,Z5302,Z1042,Z1042⟩,⟨Z1850,Z5699,Z1850,Z1850⟩,⟨(R (R Z2889 u88 88) u118 118),Z6416,(R (R Z2889 u88 88) u118 118),(R (R Z2889 u88 88) u118 118)⟩,⟨Z3884,Z7307,Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4486 u42 42) u106 106),(R Z7575 u88 88),(R u65 Z126 65)⟩,⟨Z1337,Z5448,Z1337,Z1337⟩,⟨Z2235,Z5809,Z2235,Z2235⟩,⟨(R Z3102 u108 108),Z6715,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4662 u42 42) u106 106),(R (R Z7758 u64 64) u128 128),(R u65 Z440 65)⟩,⟨(R u93 Z1494 93),Z5542,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u80 Z2470 80),Z5978,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3467,(R (R (R Z6877 u64 64) u118 118) u128 128),Z3467,Z3467⟩⟩,⟨⟨Z830,Z5244,Z830,Z830⟩,⟨(R Z1734 u42 42),(R (R Z5633 u42 42) u106 106),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2652,(R Z6150 u118 118),Z2652,Z2652⟩,⟨Z3739,Z7137,Z3739,Z3739⟩⟩,⟨⟨Z1111,(R Z5335 u84 84),Z1111,Z1111⟩,⟨(R Z1920 u103 103),(R Z5727 u103 103),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2946,(R Z6472 u88 88),Z2946,Z2946⟩,⟨(R (R Z4227 u42 42) u106 106),(R Z7335 u88 88),(R (R Z4227 u42 42) u106 106),(R (R Z4227 u42 42) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4280 u84 84),(R (R Z7397 u64 64) u128 128),(R u65 Z26 65)⟩,⟨Z1161,(R Z5385 u84 84),Z1161,Z1161⟩,⟨Z1986,(R Z5749 u56 56),Z1986,Z1986⟩,⟨Z3000,Z6540,Z3000,Z3000⟩⟩,⟨⟨(R u14 Z265 14),(R (R Z4564 u42 42) u106 106),(R (R Z7635 u28 28) u88 88),(R u14 Z265 14)⟩,⟨(R Z1382 u28 28),Z5480,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u109 Z2314 109),(R Z5831 u103 103),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3234 u64 64),(R (R Z6778 u64 64) u128 128),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u12 Z522 12),(R Z4714 u56 56),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u93 Z1531 93),(R (R (R Z5568 u42 42) u56 56) u106 106),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2519 113),(R (R Z6026 u64 64) u128 128),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3546,Z6956,Z3546,Z3546⟩⟩,⟨⟨Z934,(R (R Z5270 u42 42) u106 106),Z934,Z934⟩,⟨(R Z1813 u103 103),(R Z5664 u103 103),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2742,(R (R Z6232 u64 64) u128 128),Z2742,Z2742⟩,⟨Z3813,(R (R Z7214 u64 64) u128 128),Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4334,(R Z7510 u88 88),(R u1 Z44 1)⟩,⟨Z1200,(R Z5405 u84 84),Z1200,Z1200⟩,⟨(R (R Z2056 u8 8) u56 56),(R (R Z5769 u42 42) u106 106),(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,⟨Z3032,(R Z6584 u118 118),Z3032,Z3032⟩⟩,⟨⟨(R Z321 u8 8),Z4614,(R (R (R Z7677 u64 64) u88 88) u128 128),(R Z321 u8 8)⟩,⟨Z1410,Z5497,Z1410,Z1410⟩,⟨(R u45 Z2332 45),(R (R (R Z5847 u42 42) u56 56) u106 106),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3327,(R Z6821 u88 88),Z3327,Z3327⟩⟩,⟨⟨(R u12 Z567 12),(R Z5205 u84 84),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u93 Z1582 93),Z5585,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2556 113),Z6066,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3616,(R (R Z7015 u64 64) u128 128),Z3616,Z3616⟩⟩,⟨⟨Z990,(R Z5290 u103 103),Z990,Z990⟩,⟨Z1830,(R Z5686 u103 103),Z1830,Z1830⟩,⟨Z2822,Z6378,Z2822,Z2822⟩,⟨Z3868,(R (R (R Z7247 u28 28) u64 64) u128 128),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4398,Z7537,(R u1 Z92 1)⟩,⟨(R u93 Z1293 93),Z5430,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2133 u106 106),(R Z5791 u103 103),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3052,(R Z6674 u118 118),Z3052,Z3052⟩⟩,⟨⟨(R u72 Z386 72),(R Z4648 u103 103),(R (R (R (R Z7726 u28 28) u64 64) u118 118) u128 128),(R u72 Z386 72)⟩,⟨(R u29 Z1477 29),Z5523,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2396 45),(R Z5865 u56 56),(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3434,Z6845,Z3434,Z3434⟩⟩,⟨⟨(R (R Z746 u13 13) u16 16),(R (R Z5228 u42 42) u106 106),(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R u80 Z1644 80),(R (R Z5618 u42 42) u106 106),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u113 Z2604 113),Z6120,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3651,Z7091,Z3651,Z3651⟩⟩,⟨⟨(R u93 Z1076 93),Z5306,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1857,Z5705,Z1857,Z1857⟩,⟨Z2893,(R Z6432 u118 118),Z2893,Z2893⟩,⟨Z3963,Z7311,Z3963,Z3963⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4502,(R Z7582 u28 28),(R u65 Z130 65)⟩,⟨Z1345,Z5453,Z1345,Z1345⟩,⟨(R Z2239 u108 108),(R Z5813 u56 56),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z6736 u88 88),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z455,(R (R Z4667 u42 42) u106 106),Z7770,Z455⟩,⟨(R u93 Z1498 93),(R Z5551 u103 103),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2491 49),(R Z5986 u28 28),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3495,(R (R Z6900 u64 64) u128 128),Z3495,Z3495⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5250 u103 103),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1750,Z5638,Z1750,Z1750⟩,⟨Z2660,Z6160,Z2660,Z2660⟩,⟨Z3759,(R (R Z7151 u64 64) u128 128),Z3759,Z3759⟩⟩,⟨⟨Z1119,(R Z5347 u84 84),Z1119,Z1119⟩,⟨Z1940,(R (R Z5732 u42 42) u106 106),Z1940,Z1940⟩,⟨(R Z2967 u42 42),(R Z6480 u88 88),(R Z2967 u42 42),(R Z2967 u42 42)⟩,⟨(R Z4238 u56 56),(R Z7344 u28 28),(R Z4238 u56 56),(R Z4238 u56 56)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4252,Z7356,(R u1 Z6 1)⟩,⟨(R (R Z1144 u88 88) u118 118),(R Z5367 u84 84),(R (R Z1144 u88 88) u118 118),(R (R Z1144 u88 88) u118 118)⟩,⟨Z1963,(R (R Z5737 u42 42) u106 106),Z1963,Z1963⟩,⟨Z2983,(R Z6498 u28 28),Z2983,Z2983⟩⟩,⟨⟨(R u72 Z174 72),(R (R Z4527 u42 42) u106 106),(R (R Z7596 u64 64) u128 128),(R u72 Z174 72)⟩,⟨Z1353,(R Z5460 u56 56),Z1353,Z1353⟩,⟨(R u44 Z2250 44),(R (R (R Z5820 u42 42) u103 103) u106 106),(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z6747 u64 64) u128 128),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R (R Z4672 u42 42) u106 106),(R (R Z7795 u64 64) u128 128),(R (R Z506 u76 76) u78 78)⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5556,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u113 Z2507 113),Z5996,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3503,Z6907,Z3503,Z3503⟩⟩,⟨⟨Z883,Z5255,Z883,Z883⟩,⟨(R Z1762 u106 106),Z5644,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2671,Z6182,Z2671,Z2671⟩,⟨Z3767,Z7175,Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4302 u84 84),Z7495,(R u65 Z32 65)⟩,⟨Z1171,(R (R Z5392 u84 84) u103 103),Z1171,Z1171⟩,⟨Z1999,(R (R Z5754 u42 42) u106 106),Z1999,Z1999⟩,⟨Z3011,Z6554,Z3011,Z3011⟩⟩,⟨⟨(R u72 Z285 72),Z4579,(R Z7644 u88 88),(R u72 Z285 72)⟩,⟨Z1390,(R Z5485 u103 103),Z1390,Z1390⟩,⟨(R u109 Z2319 109),(R Z5836 u103 103),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3259 u128 128),(R (R Z6805 u64 64) u128 128),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z554,Z4732,Z554,Z554⟩,⟨(R u29 Z1555 29),(R Z5573 u56 56),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2525 49),Z6036,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3564,(R (R Z6971 u28 28) u88 88),Z3564,Z3564⟩⟩,⟨⟨Z954,(R (R Z5278 u42 42) u106 106),Z954,Z954⟩,⟨Z1819,(R (R Z5673 u42 42) u106 106),Z1819,Z1819⟩,⟨Z2787,Z6278,Z2787,Z2787⟩,⟨Z3823,(R (R Z7227 u28 28) u88 88),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4346,(R (R Z7517 u28 28) u118 118),(R u65 Z65 65)⟩,⟨(R Z1223 u56 56),(R Z5411 u84 84),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨(R u72 Z2071 72),Z5774,(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨Z3038,(R (R Z6600 u64 64) u128 128),Z3038,Z3038⟩⟩,⟨⟨(R u72 Z329 72),(R (R (R Z4624 u42 42) u103 103) u106 106),(R Z7689 u28 28),(R u72 Z329 72)⟩,⟨Z1446,Z5502,Z1446,Z1446⟩,⟨(R u109 Z2357 109),(R (R Z5852 u42 42) u106 106),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3351,(R (R (R Z6828 u64 64) u88 88) u128 128),Z3351,Z3351⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z5214 u103 103),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1593 93),Z5595,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2577 49),(R Z6082 u118 118),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3632,(R (R Z7052 u64 64) u128 128),Z3632,Z3632⟩⟩,⟨⟨Z999,(R (R Z5295 u42 42) u106 106),Z999,Z999⟩,⟨(R u44 Z1835 44),(R (R Z5692 u42 42) u106 106),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R Z2836 u103 103),(R (R Z6400 u64 64) u128 128),(R Z2836 u103 103),(R Z2836 u103 103)⟩,⟨Z3877,Z7257,Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4442 u42 42) u106 106),(R (R Z7556 u64 64) u128 128),(R u1 Z103 1)⟩,⟨Z1316,(R Z5439 u56 56),Z1316,Z1316⟩,⟨Z2205,(R (R Z5797 u42 42) u106 106),Z2205,Z2205⟩,⟨Z3080,Z6692,Z3080,Z3080⟩⟩,⟨⟨(R u80 (R u72 Z397 72) 80),(R (R Z4654 u42 42) u106 106),Z7735,(R u80 (R u72 Z397 72) 80)⟩,⟨(R u93 Z1487 93),Z5529,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2412 109),(R Z5871 u56 56),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3456,(R Z6851 u118 118),Z3456,Z3456⟩⟩,⟨⟨(R u80 Z757 80),Z5233,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5625 u42 42) u103 103) u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2615 113),Z6130,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3690,(R (R Z7107 u28 28) u88 88),Z3690,Z3690⟩⟩,⟨⟨Z1091,Z5311,Z1091,Z1091⟩,⟨Z1867,(R (R Z5718 u42 42) u106 106),Z1867,Z1867⟩,⟨(R u49 Z2908 49),(R (R Z6450 u28 28) u88 88),(R u49 Z2908 49),(R u49 Z2908 49)⟩,⟨Z4199,(R Z7320 u88 88),Z4199,Z4199⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4258 u84 84),Z7371,(R u65 Z19 65)⟩,⟨Z1148,(R (R (R Z5375 u42 42) u84 84) u106 106),Z1148,Z1148⟩,⟨(R Z1974 u118 118),Z5742,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R Z2993 u106 106),(R (R Z6516 u28 28) u118 118),(R Z2993 u106 106),(R Z2993 u106 106)⟩⟩,⟨⟨(R u65 Z221 65),Z4555,Z7610,(R u65 Z221 65)⟩,⟨Z1357,(R Z5465 u103 103),Z1357,Z1357⟩,⟨(R u44 (R u12 Z2260 12) 44),(R (R Z5824 u56 56) u103 103),(R u44 (R u12 Z2260 12) 44),(R u44 (R u12 Z2260 12) 44)⟩,⟨(R (R Z3205 u118 118) u128 128),Z6755,(R (R Z3205 u118 118) u128 128),(R (R Z3205 u118 118) u128 128)⟩⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u106 106),Z4682,(R (R (R Z7811 u64 64) u118 118) u128 128),(R (R (R Z511 u76 76) u78 78) u106 106)⟩,⟨(R u29 Z1507 29),(R Z5561 u103 103),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2511 113),(R Z6010 u118 118),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3524,Z6946,Z3524,Z3524⟩⟩,⟨⟨Z908,(R (R Z5261 u42 42) u106 106),Z908,Z908⟩,⟨Z1786,(R Z5648 u56 56),Z1786,Z1786⟩,⟨(R Z2678 u84 84),Z6194,(R Z2678 u84 84),(R Z2678 u84 84)⟩,⟨Z3794,(R (R Z7187 u64 64) u128 128),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4313,(R (R Z7500 u64 64) u128 128),(R u1 Z37 1)⟩,⟨Z1192,(R (R (R Z5397 u42 42) u84 84) u106 106),Z1192,Z1192⟩,⟨Z2032,Z5760,Z2032,Z2032⟩,⟨Z3018,(R (R Z6566 u64 64) u128 128),Z3018,Z3018⟩⟩,⟨⟨(R Z298 u78 78),(R Z4592 u103 103),(R Z7652 u88 88),(R Z298 u78 78)⟩,⟨Z1394,(R (R Z5489 u42 42) u106 106),Z1394,Z1394⟩,⟨(R u109 Z2323 109),(R (R Z5840 u42 42) u106 106),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3317,Z6810,Z3317,Z3317⟩⟩,⟨⟨Z558,(R Z5196 u84 84),Z558,Z558⟩,⟨(R u29 Z1565 29),(R Z5577 u56 56),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2529 49),Z6050,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3575,(R (R (R Z6991 u28 28) u64 64) u128 128),Z3575,Z3575⟩⟩,⟨⟨Z979,Z5283,Z979,Z979⟩,⟨(R u44 Z1823 44),Z5679,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨Z2805,Z6350,Z2805,Z2805⟩,⟨Z3847,(R (R (R Z7237 u64 64) u88 88) u128 128),Z3847,Z3847⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4362,Z7525,(R u65 Z69 65)⟩,⟨(R u29 Z1255 29),Z5421,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u72 Z2075 72),Z5780,(R u72 Z2075 72),(R u72 Z2075 72)⟩,⟨Z3045,Z6618,Z3045,Z3045⟩⟩,⟨⟨Z340,(R (R Z4633 u56 56) u103 103),(R Z7697 u28 28),Z340⟩,⟨(R (R Z1463 u76 76) u84 84),Z5507,(R (R Z1463 u76 76) u84 84),(R (R Z1463 u76 76) u84 84)⟩,⟨Z2382,(R Z5857 u56 56),Z2382,Z2382⟩,⟨Z3359,(R Z6833 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u14 Z689 14),(R Z5218 u56 56),(R u14 Z689 14),(R u14 Z689 14)⟩,⟨(R (R Z1627 u16 16) u28 28),Z5603,(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,⟨(R u49 Z2587 49),Z6092,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3639,Z7082,Z3639,Z3639⟩⟩,⟨⟨Z1008,(R Z5299 u56 56),Z1008,Z1008⟩,⟨Z1845,Z5696,Z1845,Z1845⟩,⟨Z2872,Z6410,Z2872,Z2872⟩,⟨Z3881,(R (R Z7282 u64 64) u128 128),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4450,(R Z7570 u88 88),(R u65 Z117 65)⟩,⟨(R Z1333 u28 28),Z5443,(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨Z2231,(R (R Z5801 u42 42) u106 106),Z2231,Z2231⟩,⟨(R (R Z3099 u108 108) u128 128),(R (R Z6710 u64 64) u128 128),(R (R Z3099 u108 108) u128 128),(R (R Z3099 u108 108) u128 128)⟩⟩,⟨⟨(R u1 Z414 1),(R (R (R Z4659 u42 42) u56 56) u106 106),(R (R Z7747 u64 64) u128 128),(R u1 Z414 1)⟩,⟨(R u93 Z1491 93),Z5537,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2435,Z5960,Z2435,Z2435⟩,⟨Z3463,(R (R Z6862 u64 64) u128 128),Z3463,Z3463⟩⟩,⟨⟨(R u80 Z813 80),(R (R Z5240 u42 42) u106 106),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5630 u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2649 u56 56),Z6138,(R Z2649 u56 56),(R Z2649 u56 56)⟩,⟨Z3706,Z7129,Z3706,Z3706⟩⟩,⟨⟨Z1105,(R (R Z5323 u56 56) u84 84),Z1105,Z1105⟩,⟨(R u45 Z1873 45),Z5724,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2934 113),(R Z6460 u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩,⟨Z4216,Z7330,Z4216,Z4216⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4273 u84 84),(R (R (R Z7391 u64 64) u118 118) u128 128),(R u65 Z23 65)⟩,⟨Z1155,(R Z5381 u84 84),Z1155,Z1155⟩,⟨Z1981,Z5746,Z1981,Z1981⟩,⟨(R Z2997 u106 106),Z6534,(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨(R u14 Z255 14),(R (R Z4561 u42 42) u106 106),(R (R Z7631 u64 64) u128 128),(R u14 Z255 14)⟩,⟨Z1376,Z5475,Z1376,Z1376⟩,⟨(R u45 Z2300 45),(R (R Z5828 u56 56) u103 103),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3211,Z6769,Z3211,Z3211⟩⟩,⟨⟨(R u12 Z517 12),Z4688,(R u12 Z517 12),(R u12 Z517 12)⟩,⟨(R u93 Z1527 93),(R Z5565 u103 103),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2515 113),Z6020,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3540,Z6950,Z3540,Z3540⟩⟩,⟨⟨(R Z931 u84 84),Z5265,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1799,Z5657,Z1799,Z1799⟩,⟨(R u113 Z2719 113),Z6210,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3800,Z7205,Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4322,(R Z7506 u88 88),(R u1 Z41 1)⟩,⟨(R Z1197 u88 88),(R (R (R Z5402 u42 42) u84 84) u106 106),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R (R Z2053 u8 8) u56 56),(R Z5766 u103 103),(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,⟨Z3029,Z6578,Z3029,Z3029⟩⟩,⟨⟨Z317,Z4599,(R (R Z7662 u88 88) u118 118),Z317⟩,⟨Z1407,Z5494,Z1407,Z1407⟩,⟨(R u109 Z2328 109),(R (R Z5844 u42 42) u106 106),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3321,(R (R Z6818 u28 28) u88 88),Z3321,Z3321⟩⟩,⟨⟨(R Z562 u76 76),(R Z5202 u84 84),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1569 29),(R Z5581 u56 56),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2550 113),(R Z6058 u28 28),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3613,(R (R Z7008 u64 64) u128 128),Z3613,Z3613⟩⟩,⟨⟨(R Z985 u84 84),(R Z5287 u103 103),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u44 Z1827 44),(R (R Z5683 u56 56) u103 103),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2817,Z6366,Z2817,Z2817⟩,⟨Z3857,(R Z7242 u28 28),Z3857,Z3857⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4392 u103 103),(R Z7534 u118 118),(R u1 Z89 1)⟩,⟨(R u93 Z1286 93),Z5426,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2121 109),Z5788,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3049,(R Z6656 u118 118),Z3049,Z3049⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),(R Z4640 u103 103),(R (R (R Z7711 u28 28) u64 64) u128 128),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u29 Z1469 29),Z5516,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2386 45),Z5862,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3385,Z6840,Z3385,Z3385⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z5224,(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R Z5610 u42 42) u106 106),(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R u49 Z2591 49),Z6108,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3645,Z7086,Z3645,Z3645⟩⟩,⟨⟨(R u29 Z1044 29),(R Z5303 u56 56),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1851,Z5701,Z1851,Z1851⟩,⟨(R (R (R Z2890 u88 88) u118 118) u128 128),Z6426,(R (R (R Z2890 u88 88) u118 118) u128 128),(R (R (R Z2890 u88 88) u118 118) u128 128)⟩,⟨Z3885,(R Z7308 u88 88),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4487 u42 42) u106 106),(R (R (R Z7577 u64 64) u88 88) u128 128),(R u65 Z127 65)⟩,⟨Z1342,Z5449,Z1342,Z1342⟩,⟨(R Z2236 u108 108),Z5810,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R (R Z3103 u108 108) u128 128),(R Z6719 u88 88),(R (R Z3103 u108 108) u128 128),(R (R Z3103 u108 108) u128 128)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4663 u42 42) u106 106),(R (R (R Z7762 u64 64) u118 118) u128 128),(R u65 Z441 65)⟩,⟨(R u93 Z1495 93),(R Z5543 u103 103),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u80 Z2476 80),Z5980,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3488,(R (R Z6880 u64 64) u128 128),Z3488,Z3488⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5245,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1735,(R (R (R Z5634 u42 42) u56 56) u106 106),Z1735,Z1735⟩,⟨(R Z2653 u56 56),(R Z6152 u118 118),(R Z2653 u56 56),(R Z2653 u56 56)⟩,⟨Z3741,Z7139,Z3741,Z3741⟩⟩,⟨⟨Z1114,(R Z5342 u84 84),Z1114,Z1114⟩,⟨Z1924,(R (R Z5728 u56 56) u103 103),Z1924,Z1924⟩,⟨Z2947,(R (R Z6474 u88 88) u118 118),Z2947,Z2947⟩,⟨(R (R Z4228 u42 42) u106 106),(R Z7341 u88 88),(R (R Z4228 u42 42) u106 106),(R (R Z4228 u42 42) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z4286 u42 42) u84 84) u106 106),(R Z7489 u88 88),(R u65 Z27 65)⟩,⟨Z1165,(R (R Z5386 u56 56) u84 84),Z1165,Z1165⟩,⟨Z1987,Z5750,Z1987,Z1987⟩,⟨Z3004,Z6546,Z3004,Z3004⟩⟩,⟨⟨(R u14 Z267 14),Z4565,(R (R Z7637 u28 28) u88 88),(R u14 Z267 14)⟩,⟨(R Z1383 u28 28),(R (R (R Z5481 u42 42) u103 103) u106 106),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u109 Z2315 109),(R (R Z5832 u56 56) u103 103),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3235 u64 64),(R Z6794 u88 88),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z525,(R Z4716 u56 56),Z525,Z525⟩,⟨(R u93 Z1533 93),(R (R Z5569 u42 42) u106 106),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2521 113),(R (R Z6028 u64 64) u128 128),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3547,Z6957,Z3547,Z3547⟩⟩,⟨⟨Z936,Z5271,Z936,Z936⟩,⟨(R Z1814 u103 103),(R (R Z5665 u42 42) u106 106),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2743,Z6238,Z2743,Z2743⟩,⟨Z3816,(R Z7216 u28 28),Z3816,Z3816⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4336,(R (R (R Z7511 u64 64) u88 88) u128 128),(R u1 Z45 1)⟩,⟨Z1202,(R Z5406 u84 84),Z1202,Z1202⟩,⟨Z2067,(R (R (R Z5770 u42 42) u56 56) u106 106),Z2067,Z2067⟩,⟨Z3033,Z6586,Z3033,Z3033⟩⟩,⟨⟨(R Z322 u8 8),Z4618,(R (R (R Z7684 u64 64) u88 88) u128 128),(R Z322 u8 8)⟩,⟨Z1411,Z5498,Z1411,Z1411⟩,⟨(R u45 (R u14 Z2333 14) 45),(R (R (R Z5848 u42 42) u56 56) u106 106),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3328,(R Z6823 u88 88),Z3328,Z3328⟩⟩,⟨⟨(R u44 (R u12 Z569 12) 44),Z5208,(R u44 (R u12 Z569 12) 44),(R u44 (R u12 Z569 12) 44)⟩,⟨(R u93 Z1583 93),Z5586,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2557 113),Z6068,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3617,(R (R Z7026 u64 64) u128 128),Z3617,Z3617⟩⟩,⟨⟨Z992,(R Z5291 u103 103),Z992,Z992⟩,⟨Z1831,(R (R Z5687 u42 42) u106 106),Z1831,Z1831⟩,⟨Z2828,(R Z6382 u118 118),Z2828,Z2828⟩,⟨Z3873,Z7248,Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4406 u56 56),(R (R Z7538 u64 64) u128 128),(R u1 Z99 1)⟩,⟨(R u93 Z1299 93),Z5431,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2189,(R (R Z5792 u56 56) u103 103),Z2189,Z2189⟩,⟨Z3054,(R Z6676 u118 118),Z3054,Z3054⟩⟩,⟨⟨(R u80 (R u72 Z388 72) 80),(R (R Z4649 u42 42) u106 106),(R (R (R Z7729 u28 28) u64 64) u128 128),(R u80 (R u72 Z388 72) 80)⟩,⟨(R u29 (R Z1483 u13 13) 29),(R (R Z5525 u42 42) u106 106),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u45 Z2397 45),Z5867,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3451,Z6846,Z3451,Z3451⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z5229,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R (R Z1654 u88 88) u128 128),Z5619,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u113 Z2605 113),(R Z6122 u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3675,Z7092,Z3675,Z3675⟩⟩,⟨⟨(R u93 Z1077 93),(R Z5307 u56 56),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1860,Z5706,Z1860,Z1860⟩,⟨(R u49 Z2895 49),Z6434,(R u49 Z2895 49),(R u49 Z2895 49)⟩,⟨(R Z4190 u84 84),Z7314,(R Z4190 u84 84),(R Z4190 u84 84)⟩⟩⟩,⟨⟨⟨Z139,Z4506,(R (R (R Z7587 u28 28) u64 64) u128 128),Z139⟩,⟨Z1346,Z5454,Z1346,Z1346⟩,⟨(R Z2240 u108 108),Z5815,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z6737 u28 28),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z459,(R (R Z4668 u42 42) u106 106),(R (R Z7775 u64 64) u128 128),Z459⟩,⟨(R u93 Z1499 93),(R (R Z5552 u42 42) u106 106),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2492 49),(R Z5988 u28 28),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3496,Z6901,Z3496,Z3496⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5251 u42 42) u106 106),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1751,(R Z5639 u56 56),Z1751,Z1751⟩,⟨Z2662,Z6164,Z2662,Z2662⟩,⟨Z3762,(R (R Z7162 u64 64) u128 128),Z3762,Z3762⟩⟩,⟨⟨Z1127,(R (R (R Z5356 u42 42) u84 84) u106 106),Z1127,Z1127⟩,⟨Z1941,(R (R Z5733 u42 42) u106 106),Z1941,Z1941⟩,⟨(R Z2970 u42 42),(R (R (R Z6490 u64 64) u88 88) u128 128),(R Z2970 u42 42),(R Z2970 u42 42)⟩,⟨(R Z4239 u56 56),(R Z7345 u28 28),(R Z4239 u56 56),(R Z4239 u56 56)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4254 u84 84),(R (R Z7361 u64 64) u128 128),(R u1 Z8 1)⟩,⟨(R (R Z1145 u88 88) u118 118),(R Z5368 u84 84),(R (R Z1145 u88 88) u118 118),(R (R Z1145 u88 88) u118 118)⟩,⟨(R Z1971 u118 118),(R Z5739 u56 56),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨Z2985,(R Z6500 u28 28),Z2985,Z2985⟩⟩,⟨⟨(R u72 Z180 72),(R (R Z4528 u42 42) u106 106),Z7597,(R u72 Z180 72)⟩,⟨Z1354,Z5461,Z1354,Z1354⟩,⟨(R u44 (R u12 Z2251 12) 44),(R (R (R Z5821 u42 42) u103 103) u106 106),(R u44 (R u12 Z2251 12) 44),(R u44 (R u12 Z2251 12) 44)⟩,⟨Z3158,Z6751,Z3158,Z3158⟩⟩,⟨⟨(R (R (R Z507 u76 76) u78 78) u106 106),(R Z4677 u56 56),(R (R Z7796 u64 64) u128 128),(R (R (R Z507 u76 76) u78 78) u106 106)⟩,⟨(R u29 Z1504 29),Z5558,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2508 113),Z5998,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3505,Z6918,Z3505,Z3505⟩⟩,⟨⟨Z894,Z5256,Z894,Z894⟩,⟨(R Z1763 u106 106),Z5645,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2675,Z6184,Z2675,Z2675⟩,⟨Z3771,(R Z7176 u88 88),Z3771,Z3771⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4306 u84 84),(R Z7496 u118 118),(R u65 Z34 65)⟩,⟨Z1172,(R (R Z5394 u84 84) u103 103),Z1172,Z1172⟩,⟨Z2001,Z5756,Z2001,Z2001⟩,⟨Z3012,Z6556,Z3012,Z3012⟩⟩,⟨⟨(R u72 Z286 72),Z4583,(R Z7646 u88 88),(R u72 Z286 72)⟩,⟨Z1391,(R Z5486 u103 103),Z1391,Z1391⟩,⟨(R u109 Z2320 109),(R Z5837 u103 103),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3260 u128 128),(R Z6806 u88 88),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z555,(R Z5193 u84 84),Z555,Z555⟩,⟨(R u29 Z1556 29),Z5574,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2526 49),Z6038,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3566,(R Z6974 u88 88),Z3566,Z3566⟩⟩,⟨⟨Z959,Z5279,Z959,Z959⟩,⟨(R u44 Z1820 44),Z5674,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2801,(R (R Z6290 u64 64) u128 128),Z2801,Z2801⟩,⟨Z3830,(R Z7228 u88 88),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4354 u56 56),(R Z7518 u28 28),(R u65 Z66 65)⟩,⟨(R (R Z1224 u8 8) u56 56),(R (R Z5413 u56 56) u84 84),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u72 Z2072 72),Z5776,(R u72 Z2072 72),(R u72 Z2072 72)⟩,⟨Z3042,Z6606,Z3042,Z3042⟩⟩,⟨⟨(R u72 Z331 72),(R Z4625 u103 103),(R Z7691 u28 28),(R u72 Z331 72)⟩,⟨Z1452,(R Z5503 u56 56),Z1452,Z1452⟩,⟨(R u109 Z2358 109),(R Z5853 u56 56),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3352,(R Z6829 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5215 u42 42) u106 106),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1594 93),Z5597,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2578 49),(R Z6084 u118 118),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3633,Z7054,Z3633,Z3633⟩⟩,⟨⟨Z1001,(R (R Z5296 u42 42) u106 106),Z1001,Z1001⟩,⟨(R u44 Z1836 44),Z5693,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R Z2837 u103 103),(R Z6402 u88 88),(R Z2837 u103 103),(R Z2837 u103 103)⟩,⟨Z3878,(R (R Z7264 u64 64) u128 128),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4443 u42 42) u106 106),Z7562,(R u1 Z104 1)⟩,⟨Z1327,Z5440,Z1327,Z1327⟩,⟨Z2209,(R (R (R Z5798 u42 42) u56 56) u106 106),Z2209,Z2209⟩,⟨Z3082,Z6696,Z3082,Z3082⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),(R (R Z4655 u42 42) u106 106),(R (R Z7740 u64 64) u128 128),(R (R u72 Z402 72) u88 88)⟩,⟨(R u93 Z1488 93),Z5531,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2420 109),Z5872,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3458,(R (R Z6855 u64 64) u128 128),Z3458,Z3458⟩⟩,⟨⟨Z776,Z5234,Z776,Z776⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5626 u103 103),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2616 113),Z6132,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3691,(R (R (R Z7117 u64 64) u88 88) u128 128),Z3691,Z3691⟩⟩,⟨⟨Z1095,(R Z5313 u84 84),Z1095,Z1095⟩,⟨(R Z1868 u108 108),Z5719,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u113 Z2921 113),(R (R Z6452 u28 28) u88 88),(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨Z4202,(R Z7321 u28 28),Z4202,Z4202⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4260 u84 84),Z7375,(R u65 Z20 65)⟩,⟨Z1149,(R Z5376 u84 84),Z1149,Z1149⟩,⟨(R Z1975 u118 118),(R Z5743 u56 56),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z2994,(R Z6518 u28 28),Z2994,Z2994⟩⟩,⟨⟨(R u65 Z232 65),(R Z4557 u103 103),(R (R Z7611 u64 64) u128 128),(R u65 Z232 65)⟩,⟨Z1358,(R (R Z5466 u42 42) u106 106),Z1358,Z1358⟩,⟨(R u44 (R u12 Z2261 12) 44),(R Z5825 u103 103),(R u44 (R u12 Z2261 12) 44),(R u44 (R u12 Z2261 12) 44)⟩,⟨(R (R Z3206 u118 118) u128 128),Z6756,(R (R Z3206 u118 118) u128 128),(R (R Z3206 u118 118) u128 128)⟩⟩,⟨⟨Z512,Z4683,(R (R Z7814 u64 64) u128 128),Z512⟩,⟨(R u29 (R u14 Z1508 14) 29),(R (R Z5562 u56 56) u103 103),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u113 Z2512 113),(R Z6012 u118 118),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3528,(R Z6947 u88 88),Z3528,Z3528⟩⟩,⟨⟨Z926,Z5262,Z926,Z926⟩,⟨Z1787,(R Z5649 u56 56),Z1787,Z1787⟩,⟨(R Z2679 u84 84),Z6198,(R Z2679 u84 84),(R Z2679 u84 84)⟩,⟨Z3795,Z7202,Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4314,(R (R Z7501 u28 28) u88 88),(R u1 Z38 1)⟩,⟨Z1193,(R (R (R Z5398 u42 42) u84 84) u106 106),Z1193,Z1193⟩,⟨Z2035,(R (R (R Z5761 u42 42) u103 103) u106 106),Z2035,Z2035⟩,⟨Z3023,(R (R Z6568 u64 64) u128 128),Z3023,Z3023⟩⟩,⟨⟨Z300,(R (R Z4594 u42 42) u106 106),(R Z7654 u88 88),Z300⟩,⟨Z1395,(R (R (R Z5490 u42 42) u56 56) u106 106),Z1395,Z1395⟩,⟨(R u109 Z2324 109),(R (R Z5841 u42 42) u106 106),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3318,Z6814,Z3318,Z3318⟩⟩,⟨⟨(R Z559 u76 76),(R Z5197 u84 84),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u29 Z1566 29),Z5578,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2530 49),Z6052,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3589,Z6993,Z3589,Z3589⟩⟩,⟨⟨Z980,Z5284,Z980,Z980⟩,⟨Z1824,(R (R (R Z5680 u42 42) u103 103) u106 106),Z1824,Z1824⟩,⟨Z2807,(R Z6354 u88 88),Z2807,Z2807⟩,⟨Z3848,(R Z7238 u28 28),Z3848,Z3848⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4366,Z7527,(R u65 Z70 65)⟩,⟨(R u29 Z1267 29),Z5422,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u72 Z2076 72),Z5781,(R u72 Z2076 72),(R u72 Z2076 72)⟩,⟨Z3046,(R (R Z6626 u64 64) u128 128),Z3046,Z3046⟩⟩,⟨⟨Z343,(R (R Z4635 u56 56) u103 103),(R Z7699 u28 28),Z343⟩,⟨(R (R Z1464 u76 76) u84 84),Z5512,(R (R Z1464 u76 76) u84 84),(R (R Z1464 u76 76) u84 84)⟩,⟨(R u45 Z2383 45),(R Z5858 u56 56),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3375,(R (R Z6834 u28 28) u118 118),Z3375,Z3375⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z5219,(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R (R Z1628 u28 28) u64 64),Z5605,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u49 Z2588 49),Z6096,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3641,(R Z7083 u88 88),Z3641,Z3641⟩⟩,⟨⟨(R Z1010 u28 28),Z5300,(R Z1010 u28 28),(R Z1010 u28 28)⟩,⟨Z1847,Z5697,Z1847,Z1847⟩,⟨(R (R Z2887 u118 118) u128 128),Z6412,(R (R Z2887 u118 118) u128 128),(R (R Z2887 u118 118) u128 128)⟩,⟨Z3882,(R (R (R Z7286 u64 64) u118 118) u128 128),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4458,(R Z7572 u88 88),(R u65 Z118 65)⟩,⟨Z1335,(R Z5446 u103 103),Z1335,Z1335⟩,⟨Z2232,(R Z5807 u56 56),Z2232,Z2232⟩,⟨(R Z3100 u128 128),(R (R Z6712 u64 64) u128 128),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u1 Z415 1),(R (R (R Z4660 u42 42) u56 56) u106 106),(R Z7754 u118 118),(R u1 Z415 1)⟩,⟨(R u93 Z1492 93),(R Z5538 u56 56),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u44 Z2440 44),Z5966,(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3464,(R Z6869 u118 118),Z3464,Z3464⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z5241,(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨Z1712,(R Z5631 u103 103),Z1712,Z1712⟩,⟨(R Z2650 u56 56),Z6146,(R Z2650 u56 56),(R Z2650 u56 56)⟩,⟨Z3733,Z7131,Z3733,Z3733⟩⟩,⟨⟨Z1107,(R Z5330 u84 84),Z1107,Z1107⟩,⟨(R u109 Z1905 109),(R (R (R Z5725 u42 42) u103 103) u106 106),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2939 113),(R Z6462 u88 88),(R u113 Z2939 113),(R u113 Z2939 113)⟩,⟨(R (R Z4225 u42 42) u106 106),(R (R Z7331 u64 64) u128 128),(R (R Z4225 u42 42) u106 106),(R (R Z4225 u42 42) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4274 u84 84),(R (R Z7394 u64 64) u128 128),(R u65 Z24 65)⟩,⟨Z1158,(R (R (R Z5383 u42 42) u84 84) u106 106),Z1158,Z1158⟩,⟨Z1983,(R Z5747 u56 56),Z1983,Z1983⟩,⟨(R Z2998 u106 106),Z6536,(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨(R u14 Z256 14),(R (R Z4562 u42 42) u106 106),(R (R Z7633 u28 28) u88 88),(R u14 Z256 14)⟩,⟨Z1380,Z5476,Z1380,Z1380⟩,⟨(R u45 (R Z2312 u13 13) 45),(R Z5829 u103 103),(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨(R Z3232 u64 64),Z6770,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u12 Z518 12),Z4690,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u93 Z1528 93),(R (R Z5566 u42 42) u106 106),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2517 113),Z6022,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3542,Z6953,Z3542,Z3542⟩⟩,⟨⟨(R Z932 u84 84),Z5268,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1800,Z5658,Z1800,Z1800⟩,⟨(R u113 Z2720 113),Z6218,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3810,Z7206,Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4326,(R (R Z7507 u88 88) u118 118),(R u1 Z42 1)⟩,⟨(R Z1198 u88 88),(R Z5403 u84 84),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R (R Z2054 u8 8) u56 56),(R Z5767 u103 103),(R (R Z2054 u8 8) u56 56),(R (R Z2054 u8 8) u56 56)⟩,⟨Z3030,Z6580,Z3030,Z3030⟩⟩,⟨⟨Z318,(R Z4607 u56 56),(R (R (R Z7666 u64 64) u88 88) u128 128),Z318⟩,⟨Z1408,(R Z5495 u56 56),Z1408,Z1408⟩,⟨Z2329,(R (R Z5845 u42 42) u106 106),Z2329,Z2329⟩,⟨Z3325,(R Z6819 u88 88),Z3325,Z3325⟩⟩,⟨⟨(R Z563 u76 76),(R Z5203 u84 84),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u93 Z1580 93),(R Z5582 u56 56),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2551 113),Z6062,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3614,Z7010,Z3614,Z3614⟩⟩,⟨⟨(R Z986 u84 84),(R (R Z5288 u56 56) u103 103),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1828,(R Z5684 u103 103),Z1828,Z1828⟩,⟨Z2818,Z6367,Z2818,Z2818⟩,⟨Z3861,(R (R Z7243 u28 28) u118 118),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4393 u42 42) u106 106),Z7535,(R u1 Z90 1)⟩,⟨(R u93 Z1287 93),(R Z5427 u56 56),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2122 109),(R (R (R Z5789 u42 42) u103 103) u106 106),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3050,Z6658,Z3050,Z3050⟩⟩,⟨⟨(R u72 Z383 72),(R Z4642 u103 103),(R (R Z7718 u28 28) u118 118),(R u72 Z383 72)⟩,⟨(R u29 Z1473 29),(R Z5517 u56 56),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2394 45),(R Z5863 u56 56),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3386,Z6842,Z3386,Z3386⟩⟩,⟨⟨Z724,Z5226,Z724,Z724⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),Z5612,(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2602 113),Z6114,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3647,Z7089,Z3647,Z3647⟩⟩,⟨⟨Z1065,Z5304,Z1065,Z1065⟩,⟨Z1854,(R Z5702 u56 56),Z1854,Z1854⟩,⟨(R (R Z2891 u88 88) u128 128),Z6428,(R (R Z2891 u88 88) u128 128),(R (R Z2891 u88 88) u128 128)⟩,⟨Z3886,(R Z7309 u28 28),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4490,(R Z7578 u28 28),(R u65 Z128 65)⟩,⟨Z1343,(R Z5450 u56 56),Z1343,Z1343⟩,⟨(R Z2237 u108 108),(R Z5811 u56 56),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R (R Z3104 u108 108) u128 128),(R (R Z6730 u64 64) u128 128),(R (R Z3104 u108 108) u128 128),(R (R Z3104 u108 108) u128 128)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4664 u42 42) u106 106),(R (R Z7765 u64 64) u128 128),(R u65 Z446 65)⟩,⟨(R u93 Z1496 93),(R (R Z5544 u42 42) u106 106),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R (R Z2482 u108 108) u128 128),(R Z5982 u88 88),(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,⟨Z3489,(R (R Z6883 u64 64) u128 128),Z3489,Z3489⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5248,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1736 u42 42),(R (R Z5635 u42 42) u106 106),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R Z2654 u56 56),Z6154,(R Z2654 u56 56),(R Z2654 u56 56)⟩,⟨Z3756,(R (R Z7144 u64 64) u128 128),Z3756,Z3756⟩⟩,⟨⟨Z1116,(R (R Z5344 u84 84) u103 103),Z1116,Z1116⟩,⟨Z1936,(R Z5729 u103 103),Z1936,Z1936⟩,⟨Z2959,(R (R Z6476 u88 88) u118 118),Z2959,Z2959⟩,⟨Z4230,(R (R (R Z7342 u64 64) u88 88) u128 128),Z4230,Z4230⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z4288 u42 42) u84 84) u106 106),(R Z7490 u28 28),(R u65 Z28 65)⟩,⟨Z1167,(R Z5388 u84 84),Z1167,Z1167⟩,⟨Z1993,Z5751,Z1993,Z1993⟩,⟨Z3005,Z6548,Z3005,Z3005⟩⟩,⟨⟨(R Z270 u8 8),Z4566,(R (R (R Z7638 u28 28) u88 88) u118 118),(R Z270 u8 8)⟩,⟨(R Z1384 u28 28),(R Z5482 u103 103),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u109 Z2316 109),(R (R Z5833 u56 56) u103 103),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3237,(R Z6795 u28 28),Z3237,Z3237⟩⟩,⟨⟨Z531,Z4722,Z531,Z531⟩,⟨(R u93 Z1535 93),(R (R Z5570 u42 42) u106 106),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨Z2522,Z6030,Z2522,Z2522⟩,⟨Z3550,(R (R Z6958 u64 64) u128 128),Z3550,Z3550⟩⟩,⟨⟨Z941,Z5272,Z941,Z941⟩,⟨Z1815,Z5666,Z1815,Z1815⟩,⟨Z2751,Z6254,Z2751,Z2751⟩,⟨Z3817,Z7217,Z3817,Z3817⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4338 u103 103),(R Z7512 u28 28),(R u65 Z62 65)⟩,⟨Z1203,(R (R Z5408 u56 56) u84 84),Z1203,Z1203⟩,⟨Z2068,(R (R Z5771 u42 42) u106 106),Z2068,Z2068⟩,⟨Z3034,Z6588,Z3034,Z3034⟩⟩,⟨⟨(R Z323 u8 8),Z4620,(R (R (R Z7686 u64 64) u88 88) u128 128),(R Z323 u8 8)⟩,⟨Z1412,(R Z5499 u56 56),Z1412,Z1412⟩,⟨(R u45 Z2337 45),(R (R (R Z5849 u42 42) u56 56) u106 106),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3335,(R (R Z6824 u88 88) u118 118),Z3335,Z3335⟩⟩,⟨⟨(R u44 (R u12 Z574 12) 44),Z5209,(R u44 (R u12 Z574 12) 44),(R u44 (R u12 Z574 12) 44)⟩,⟨(R u93 Z1590 93),Z5589,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2558 113),Z6070,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3618,(R (R (R Z7030 u64 64) u118 118) u128 128),Z3618,Z3618⟩⟩,⟨⟨Z993,(R (R Z5292 u42 42) u106 106),Z993,Z993⟩,⟨(R u44 Z1832 44),(R (R Z5688 u42 42) u106 106),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2831,Z6386,Z2831,Z2831⟩,⟨Z3874,Z7249,Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4410,(R (R Z7545 u64 64) u128 128),(R u1 Z100 1)⟩,⟨Z1304,Z5434,Z1304,Z1304⟩,⟨(R u44 Z2197 44),(R Z5793 u103 103),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u44 Z3055 44),(R Z6680 u118 118),(R u44 Z3055 44),(R u44 Z3055 44)⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),(R (R Z4650 u42 42) u106 106),(R (R (R Z7731 u28 28) u64 64) u128 128),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u93 Z1484 93),Z5526,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2398 45),Z5868,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3452,(R (R Z6847 u64 64) u128 128),Z3452,Z3452⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z5230,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5620,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2612 113),(R Z6124 u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3680,Z7093,Z3680,Z3680⟩⟩,⟨⟨(R u93 Z1082 93),(R Z5308 u56 56),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1863,Z5707,Z1863,Z1863⟩,⟨(R u49 Z2901 49),Z6440,(R u49 Z2901 49),(R u49 Z2901 49)⟩,⟨Z4194,Z7316,Z4194,Z4194⟩⟩⟩,⟨⟨⟨Z141,Z4510,Z7588,Z141⟩,⟨Z1347,(R (R Z5457 u42 42) u106 106),Z1347,Z1347⟩,⟨Z2241,(R (R (R Z5817 u42 42) u103 103) u106 106),Z2241,Z2241⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6738,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u14 (R u12 Z460 12) 14),(R (R Z4669 u42 42) u106 106),(R Z7782 u118 118),(R u14 (R u12 Z460 12) 14)⟩,⟨Z1500,Z5553,Z1500,Z1500⟩,⟨(R u49 Z2495 49),Z5990,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3498,Z6903,Z3498,Z3498⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5252,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1759 u106 106),Z5640,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2665,(R (R Z6168 u64 64) u128 128),Z2665,Z2665⟩,⟨Z3763,(R (R Z7169 u64 64) u128 128),Z3763,Z3763⟩⟩,⟨⟨Z1138,(R Z5357 u84 84),Z1138,Z1138⟩,⟨Z1943,(R (R (R Z5734 u42 42) u56 56) u106 106),Z1943,Z1943⟩,⟨Z2973,(R (R (R Z6492 u64 64) u88 88) u128 128),Z2973,Z2973⟩,⟨Z4242,(R (R Z7348 u28 28) u118 118),Z4242,Z4242⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27682 ok27682)
