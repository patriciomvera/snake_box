import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1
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
private def s27527 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3482023) (lf 8781623064364780814404) (lf 90117)) (node (lf 127005875364007) (lf 8855220865286147522584) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535120453641) (lf 1144037459110920232) (lf 44535120453641) (lf 44535120453641)) (node (lf 16175145161) (lf 9002758780282980319240) (lf 16175145161) (lf 16175145161))) (node (node (lf 13490004103) (lf 116558702215235) (lf 13490004103) (lf 13490004103)) (node (lf 8781505959233624260750) (lf 819749700650844204) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1513271053890756684) (lf 7896026214343152943150) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 1990771) (lf 7969876223440722624526) (lf 1990771) (lf 1990771))) (node (node (lf 46732801155093) (lf 878307492533633076) (lf 46732801155093) (lf 46732801155093)) (node (lf 11437512781245968695318) (lf 864777994169024542) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 1777753) (lf 7527136373262611120182) (lf 1777753) (lf 1777753)) (node (lf 210015244697710) (lf 114360350015526) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 48932092846089) (lf 14228676692) (lf 48932092846089) (lf 48932092846089)) (node (lf 864795044384964764) (lf 810742494416699432) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 123709958095056) (lf 116561923440716) (lf 123709958095056) (lf 123709958095056)) (node (lf 3375425) (lf 8707908128071660404772) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1204363) (lf 3441021) (lf 129755660517446) (lf 1204363)) (node (lf 10920940896786378440740) (lf 109961363914776) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 119311039013063) (lf 8855247897879028072492) (lf 119311039013063) (lf 119311039013063)) (node (lf 110016382146554406048989228) (lf 7674737322161552801800) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 42334217674757) (lf 918821190502998046) (lf 42334217674757) (lf 42334217674757)) (node (lf 12282405043) (lf 1080959578550435886) (lf 12282405043) (lf 12282405043)) (node (lf 14295916691) (lf 9371864819434403758126) (lf 14295916691) (lf 14295916691)) (node (lf 16443662517) (lf 8707601874500905631764) (lf 16443662517) (lf 16443662517))) (node (node (lf 117110136283269) (lf 12214362166) (lf 117110136283269) (lf 117110136283269)) (node (lf 9076653868811560468630) (lf 8855211861385427648542) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 119311441764505) (lf 123157516910646) (lf 119311441764505) (lf 119311441764505)) (node (lf 3482023) (lf 118760409858116) (lf 3482023) (lf 3482023))) (node (node (lf 972878684850667656) (lf 1144030862041055299) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 12953575609) (lf 1008901980485435432) (lf 12953575609) (lf 12953575609)) (node (lf 1990891) (lf 131955757547606) (lf 1990891) (lf 1990891)) (node (lf 3244363) (lf 108862791794726) (lf 3244363) (lf 3244363)))) (node (node (node (lf 11074084997) (lf 878296495538143256) (lf 134154915053656) (lf 11074084997)) (node (lf 59926403915789) (lf 9371900836136794882072) (lf 59926403915789) (lf 59926403915789)) (node (lf 12175328511995280900106) (lf 9371810775139363586092) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 69826438324271) (lf 8781713103371979554824) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 112711552966797) (lf 109955995164712) (lf 112711552966797) (lf 112711552966797)) (node (lf 93091568025198314593337364) (lf 1144014371380248630) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 121510599237781) (lf 9371765743541136310324) (lf 121510599237781) (lf 121510599237781)) (node (lf 17114783959) (lf 118757322850326) (lf 17114783959) (lf 17114783959))) (node (node (lf 84023517546404981246148614) (lf 13087801408) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12416639157) (lf 100066161770526) (lf 12416639157) (lf 12416639157)) (node (lf 23220338762) (lf 8855355995265201438784) (lf 23220338762) (lf 23220338762)) (node (lf 3195173) (lf 127557845188696) (lf 3195173) (lf 3195173))) (node (node (lf 303139) (lf 954848893110747160) (lf 303139) (lf 303139)) (node (lf 97926681115941660810297348) (lf 1144014369366392872) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638241445) (lf 7231790284410349322248) (lf 15638241445) (lf 15638241445)) (node (lf 3490135) (lf 8560172056890246201400) (lf 3490135) (lf 3490135)))) (node (node (node (lf 4765048839) (lf 1143997876692082712) (lf 4765048839) (lf 4765048839)) (node (lf 61026049810471) (lf 1080950782457413662) (lf 61026049810471) (lf 61026049810471)) (node (lf 130305886871749) (lf 131952938975276) (lf 130305886871749) (lf 130305886871749)) (node (lf 62129856946257) (lf 101164465455116) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 14026924169) (lf 864785690951942188) (lf 14026924169) (lf 14026924169)) (node (lf 9002857885867424759972) (lf 1080976071224852556) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12617969311018801217558) (lf 8265060178308352278580) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 16443449529) (lf 118757322850326) (lf 16443449529) (lf 16443449529))) (node (node (lf 6715326495144419672198) (lf 1144024264971190307) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1564843) (lf 112160789856286) (lf 1564843) (lf 1564843)) (node (lf 17114603743) (lf 7896125307828606435400) (lf 17114603743) (lf 17114603743)) (node (lf 3424565) (lf 8707610890496253411364) (lf 3424565) (lf 3424565))) (node (node (lf 99517413499013) (lf 900803493189976088) (lf 99517413499013) (lf 99517413499013)) (node (lf 12027736542807803314182) (lf 954875276826345512) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15638257863) (lf 130851011411976) (lf 15638257863) (lf 15638257863)) (node (lf 3162467) (lf 127555697705016) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 286739) (lf 3309941) (lf 129755526299716) (lf 286739)) (node (lf 1035927981061849222) (lf 100065759117336) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 48933703852101) (lf 7527055302971760164908) (lf 48933703852101) (lf 48933703852101)) (node (lf 16040943819) (lf 7674674271766769500168) (lf 16040943819) (lf 16040943819))) (node (node (lf 110511187370117) (lf 131951865233475) (lf 110511187370117) (lf 110511187370117)) (node (lf 1974447) (lf 11544002604) (lf 1974447) (lf 1974447)) (node (lf 132506252353741) (lf 105564793733166) (lf 132506252353741) (lf 132506252353741)) (node (lf 16443662547) (lf 82473304375316) (lf 16443662547) (lf 16443662547))) (node (node (lf 99516339626131) (lf 918841538447507508) (lf 99516339626131) (lf 99516339626131)) (node (lf 105015777091751) (lf 1008893184392364062) (lf 105015777091751) (lf 105015777091751)) (node (lf 53332287348809) (lf 109963377180726) (lf 53332287348809) (lf 53332287348809)) (node (lf 140203706269886) (lf 1359910) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 10330573028832560971784) (lf 15033983072) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 12819292335) (lf 918828887084204072) (lf 12819292335) (lf 12819292335)) (node (lf 843843) (lf 139651667968076) (lf 843843) (lf 843843)) (node (lf 3506497) (lf 130852890460196) (lf 3506497) (lf 3506497)))) (node (node (node (lf 7158066364012550996100) (lf 3359103) (lf 118761215164496) (lf 7158066364012550996100)) (node (lf 7181017131) (lf 9371846792941266337816) (lf 7181017131) (lf 7181017131)) (node (lf 119310502109321) (lf 100067101294636) (lf 119310502109321) (lf 119310502109321)) (node (lf 130307497500845) (lf 8781541966586139164680) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 13758472331) (lf 954849988058832926) (lf 13758472331) (lf 13758472331)) (node (lf 16308953267) (lf 918833290499686452) (lf 16308953267) (lf 16308953267)) (node (lf 1744981) (lf 139649654702126) (lf 1744981) (lf 1744981)) (node (lf 1103514964915290292) (lf 7674728321559367811092) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 7822230218758660702340) (lf 963877534855512118) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 31339772813337) (lf 95668115193886) (lf 31339772813337) (lf 31339772813337)) (node (lf 14564384969) (lf 8855392018564662329398) (lf 14564384969) (lf 14564384969)) (node (lf 3293449) (lf 134153572876356) (lf 3293449) (lf 3293449))) (node (node (lf 120958896808084) (lf 1144031961552699459) (lf 120958896808084) (lf 120958896808084)) (node (lf 565315) (lf 918833285130780712) (lf 565315) (lf 565315)) (node (lf 8929278100447367282850) (lf 139654083887216) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3178833) (lf 8560262118987189125158) (lf 3178833) (lf 3178833)))) (node (node (node (lf 13221601413) (lf 878307490654584856) (lf 130857722298476) (lf 13221601413)) (node (lf 11068532865973856059404) (lf 9372026936926361485336) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1679437) (lf 7896107278036934131756) (lf 1679437) (lf 1679437)) (node (lf 140203907735783) (lf 78074720927756) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 25840603750407) (lf 116561319460904) (lf 25840603750407) (lf 25840603750407)) (node (lf 99517816152213) (lf 963875883843240000) (lf 99517816152213) (lf 99517816152213)) (node (lf 134704470204565) (lf 7896071253637961613364) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577650871) (lf 1228822) (lf 16577650871) (lf 16577650871))) (node (node (lf 87421443301511) (lf 963877535526600768) (lf 87421443301511) (lf 87421443301511)) (node (lf 106115288703129) (lf 7527136360068471586846) (lf 106115288703129) (lf 106115288703129)) (node (lf 1827027) (lf 123158187999296) (lf 1827027) (lf 1827027)) (node (lf 3162407) (lf 129757942218856) (lf 3162407) (lf 3162407))) (node (node (lf 1351843) (lf 6346391613663047041048) (lf 1351843) (lf 1351843)) (node (lf 112713432342661) (lf 963875879145439272) (lf 112713432342661) (lf 112713432342661)) (node (lf 16443547845) (lf 81372987424776) (lf 16443547845) (lf 16443547845)) (node (lf 3359067) (lf 7969885253729721565240) (lf 3359067) (lf 3359067)))) (node (node (node (lf 10134610055) (lf 94568469520428) (lf 10134610055) (lf 10134610055)) (node (lf 1360147563759878182) (lf 100066027552808) (lf 1360147563759878182) (lf 1360147563759878182)) (node (lf 8117504253868195217548) (lf 9371900847131911159852) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1657386792662171752) (lf 7969930265536739541004) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1712269) (lf 11543085091) (lf 1712269) (lf 1712269)) (node (lf 9002857885867424645268) (lf 15033663584) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 122610110881991) (lf 117659824472116) (lf 122610110881991) (lf 122610110881991)) (node (lf 135256306548920) (lf 91270471270436) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 7896026205551489900678) (lf 13690830915) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 4362575925) (lf 9371864810638310735902) (lf 4362575925) (lf 4362575925)) (node (lf 17114587295) (lf 116561655005256) (lf 17114587295) (lf 17114587295)) (node (lf 3473719) (lf 8707691955289546227748) (lf 3473719) (lf 3473719))) (node (node (lf 1026919682631049378) (lf 1008889885857480728) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1035945575462789314) (lf 1144026463994478632) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16040911015) (lf 7969732104954111623176) (lf 16040911015) (lf 16040911015)) (node (lf 3309923) (lf 134152767569976) (lf 3309923) (lf 3309923))))) (node (node (node (node (lf 1138821) (lf 3277175) (lf 8560226107782356140102) (lf 1138821)) (node (lf 57727112241189) (lf 9371765728147973521432) (lf 57727112241189) (lf 57727112241189)) (node (lf 48933166948361) (lf 8855220876281263800364) (lf 48933166948361) (lf 48933166948361)) (node (lf 7584194667) (lf 101164197019656) (lf 7584194667) (lf 7584194667))) (node (node (lf 2885804043) (lf 810734798842003486) (lf 2885804043) (lf 2885804043)) (node (lf 1974465) (lf 1144008873822109740) (lf 1974465) (lf 1974465)) (node (lf 16174948553) (lf 7527172397661583638574) (lf 16174948553) (lf 16174948553)) (node (lf 2007157) (lf 101165002326036) (lf 2007157) (lf 2007157))) (node (node (lf 99516339658901) (lf 963869282075697204) (lf 99516339658901) (lf 99516339658901)) (node (lf 135802102669463) (lf 6641602572536254922782) (lf 135802102669463) (lf 135802102669463)) (node (lf 53332287332377) (lf 112162400469046) (lf 53332287332377) (lf 53332287332377)) (node (lf 3195139) (lf 118759604551736) (lf 3195139) (lf 3195139))) (node (node (lf 101715094462601) (lf 17046683683) (lf 101715094462601) (lf 101715094462601)) (node (lf 17114325167) (lf 1008900880973791272) (lf 17114325167) (lf 17114325167)) (node (lf 1925349) (lf 8855401037858544992332) (lf 1925349) (lf 1925349)) (node (lf 3195205) (lf 8707691956389057855526) (lf 3195205) (lf 3195205)))) (node (node (node (lf 4630585349) (lf 3473791) (lf 129756331606096) (lf 4630585349)) (node (lf 15772000427) (lf 8855355973274968883224) (lf 15772000427) (lf 15772000427)) (node (lf 7969930299079227113608) (lf 8855256905078282829868) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1080994218401956012) (lf 8560226073697495678984) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 10537246853) (lf 1080971123556745246) (lf 10537246853) (lf 10537246853)) (node (lf 64325255864371) (lf 1080962877085319220) (lf 64325255864371) (lf 64325255864371)) (node (lf 64327403610133) (lf 8855401021365870575662) (lf 64327403610133) (lf 64327403610133)) (node (lf 69826975162455) (lf 108861583835156) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 17044108140563) (lf 1144021519950659638) (lf 17044108140563) (lf 17044108140563)) (node (lf 35737953542185) (lf 7084360459103108497438) (lf 35737953542185) (lf 35737953542185)) (node (lf 15101272277) (lf 7822320312737077985344) (lf 15101272277) (lf 15101272277)) (node (lf 3326231) (lf 127556637229126) (lf 3326231) (lf 3326231))) (node (node (lf 19193389078) (lf 85772107841560) (lf 19193389078) (lf 19193389078)) (node (lf 1614019) (lf 1008905279020367912) (lf 1614019) (lf 1614019)) (node (lf 7047258149) (lf 9372026969911710318676) (lf 7047258149) (lf 7047258149)) (node (lf 3375445) (lf 8707908129171172032550) (lf 3375445) (lf 3375445)))) (node (node (node (lf 7231862348606289805445) (lf 10201096216) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11611234445) (lf 810734804814692382) (lf 11611234445) (lf 11611234445)) (node (lf 44535388872717) (lf 112161729380396) (lf 44535388872717) (lf 44535388872717)) (node (lf 1144046262788374758) (lf 127552744914956) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 10671480967) (lf 123158389325864) (lf 10671480967) (lf 10671480967)) (node (lf 103916265447573) (lf 918844285615964232) (lf 103916265447573) (lf 103916265447573)) (node (lf 9002984002601856041108) (lf 109963242962996) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 9372058511608756486326) (lf 7305793441184017317910) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 118207768879239) (lf 13423370312) (lf 118207768879239) (lf 118207768879239)) (node (lf 864792845495992472) (lf 8855301933377975222302) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 15101305045) (lf 8265096213702441074752) (lf 15101305045) (lf 15101305045)) (node (lf 3440941) (lf 135255768875116) (lf 3440941) (lf 3440941))) (node (node (lf 1351717) (lf 7822131139562495524888) (lf 1351717) (lf 1351717)) (node (lf 117111747289221) (lf 918844280247222312) (lf 117111747289221) (lf 117111747289221)) (node (lf 7047274567) (lf 91268592222216) (lf 7047274567) (lf 7047274567)) (node (lf 3539291) (lf 108863999754296) (lf 3539291) (lf 3539291)))) (node (node (node (lf 13355901063) (lf 107215269888064) (lf 13355901063) (lf 13355901063)) (node (lf 12819226791) (lf 1277992) (lf 12819226791) (lf 12819226791)) (node (lf 8707854109071898083468) (lf 8855446056262632734764) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16175194349) (lf 114358739402766) (lf 16175194349) (lf 16175194349))) (node (node (lf 14161191059) (lf 954870334929666092) (lf 14161191059) (lf 14161191059)) (node (lf 31339772698647) (lf 1144030864054665300) (lf 31339772698647) (lf 31339772698647)) (node (lf 122609976533143) (lf 8855392017465150701620) (lf 122609976533143) (lf 122609976533143)) (node (lf 208914994790460) (lf 114360215797796) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 31337759301653) (lf 954875284275494988) (lf 31337759301653) (lf 31337759301653)) (node (lf 499765) (lf 131951999451166) (lf 499765) (lf 499765)) (node (lf 23623114840) (lf 139651399532616) (lf 23623114840) (lf 23623114840)) (node (lf 3211577) (lf 8707745998485074772004) (lf 3211577) (lf 3211577))) (node (node (lf 30239724216359) (lf 7379472332187444281368) (lf 30239724216359) (lf 30239724216359)) (node (lf 1035945575395639430) (lf 16107044904) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 62129453998121) (lf 90169080578056) (lf 62129453998121) (lf 62129453998121)) (node (lf 3342697) (lf 8707755023276515573828) (lf 3342697) (lf 3342697))))) (node (node (node (node (lf 1138823) (lf 3219847) (lf 8707836089169320017990) (lf 1138823)) (node (lf 31338833158153) (lf 7896071238244798824472) (lf 31338833158153) (lf 31338833158153)) (node (lf 57729796874249) (lf 7379508371979579588652) (lf 57729796874249) (lf 57729796874249)) (node (lf 7584194605) (lf 8560172030501967134728) (lf 7584194605) (lf 7584194605))) (node (node (lf 11476787339) (lf 864777994370547742) (lf 11476787339) (lf 11476787339)) (node (lf 7717953587) (lf 918829991964803118) (lf 7717953587) (lf 7717953587)) (node (lf 7718232147) (lf 112161863598126) (lf 7718232147) (lf 7718232147)) (node (lf 7852564533) (lf 127553281785876) (lf 7852564533) (lf 7852564533))) (node (node (lf 117110136316053) (lf 1144013269854871604) (lf 117110136316053) (lf 117110136316053)) (node (lf 9076653869361651925158) (lf 7527046288075924013086) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12691760790363645214744) (lf 8855355989767643299894) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3326211) (lf 134152767569976) (lf 3326211) (lf 3326211))) (node (node (lf 828746454143238280) (lf 963886881576763476) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 175926223011896) (lf 918829986595848232) (lf 175926223011896) (lf 175926223011896)) (node (lf 1925351) (lf 117661971955796) (lf 1925351) (lf 1925351)) (node (lf 3342661) (lf 8781532975879558823974) (lf 3342661) (lf 3342661)))) (node (node (node (lf 4630683653) (lf 711652308504789016) (lf 8781713147352444665944) (lf 4630683653)) (node (lf 8633859947400709554314) (lf 123155503644696) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8560262142083443753096) (lf 7822284272944942678060) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 62129856929839) (lf 8781623031379431981064) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 13758603405) (lf 107214061027368) (lf 13758603405) (lf 13758603405)) (node (lf 64325255864341) (lf 918834390011314230) (lf 64325255864341) (lf 64325255864341)) (node (lf 12544308436063486623764) (lf 7527091336166825705524) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 17114783987) (lf 9003074038853966594068) (lf 17114783987) (lf 17114783987))) (node (node (lf 47832447000599) (lf 918841539252813888) (lf 47832447000599) (lf 47832447000599)) (node (lf 11511025036863824265240) (lf 9371756724247253647390) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 15101272265) (lf 112163071557696) (lf 15101272265) (lf 15101272265)) (node (lf 3440927) (lf 127557308317776) (lf 3440927) (lf 3440927))) (node (node (lf 122056462221454) (lf 819740904289386520) (lf 122056462221454) (lf 122056462221454)) (node (lf 1613893) (lf 918834384642424872) (lf 1613893) (lf 1613893)) (node (lf 6778560549) (lf 7305550239107557474312) (lf 6778560549) (lf 6778560549)) (node (lf 3359063) (lf 129753513033766) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1543626759) (lf 963853888912908312) (lf 1543626759) (lf 1543626759)) (node (lf 12684992653) (lf 918821195871780894) (lf 12684992653) (lf 12684992653)) (node (lf 12248998395249496195084) (lf 9371864818334892130348) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1144046262788341934) (lf 90169349013516) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 96217938911367) (lf 810742495423397932) (lf 96217938911367) (lf 96217938911367)) (node (lf 134702859460773) (lf 1080973872201597000) (lf 134702859460773) (lf 134702859460773)) (node (lf 48934106488855) (lf 9371846808334429126708) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577798329) (lf 7674737329858134196246) (lf 16577798329) (lf 16577798329))) (node (node (lf 100615985488007) (lf 963880277192015939) (lf 100615985488007) (lf 100615985488007)) (node (lf 1564861) (lf 7822320294045380313118) (lf 1564861) (lf 1564861)) (node (lf 14832803997) (lf 8855401031261475225664) (lf 14832803997) (lf 14832803997)) (node (lf 3457327) (lf 2015350) (lf 3457327) (lf 3457327))) (node (node (lf 55528894275589) (lf 774702701744554008) (lf 55528894275589) (lf 55528894275589)) (node (lf 8412670170696942895236) (lf 1008916274136809512) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7986798631) (lf 114358336749576) (lf 7986798631) (lf 7986798631)) (node (lf 3440993) (lf 8707836081472738623544) (lf 3440993) (lf 3440993)))) (node (node (node (lf 40134926082057) (lf 1277987) (lf 40134926082057) (lf 40134926082057)) (node (lf 96218744414351) (lf 131951865233448) (lf 96218744414351) (lf 96218744414351)) (node (lf 62128917192781) (lf 7084369475098456277038) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507057856721) (lf 1163278) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1220629) (lf 11678277678) (lf 1220629) (lf 1220629)) (node (lf 65424633258007) (lf 1144046257217454192) (lf 65424633258007) (lf 65424633258007)) (node (lf 9076798002144061571222) (lf 8855446060660679245876) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2089087) (lf 130852890460196) (lf 2089087) (lf 2089087))) (node (node (lf 48932092846103) (lf 1080976071694614604) (lf 48932092846103) (lf 48932092846103)) (node (lf 12953559197) (lf 9371900839435329765406) (lf 12953559197) (lf 12953559197)) (node (lf 123709890961617) (lf 8855401035659521736776) (lf 123709890961617) (lf 123709890961617)) (node (lf 3473723) (lf 108862657576996) (lf 3473723) (lf 3473723))) (node (node (lf 88859811084653856798556166) (lf 7895981166252251250712) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 57729259987013) (lf 1080980466318344232) (lf 57729259987013) (lf 57729259987013)) (node (lf 16175145191) (lf 7969741112153366380552) (lf 16175145191) (lf 16175145191)) (node (lf 3285391) (lf 8560226106682844512324) (lf 3285391) (lf 3285391)))))) (node (node (node (node (node (lf 548869) (lf 3178869) (lf 118760409858116) (lf 548869)) (node (lf 819750800901554310) (lf 98966247473176) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 57730333745223) (lf 1144046255204073512) (lf 57730333745223) (lf 57730333745223)) (node (lf 1080992019110461640) (lf 91268592222216) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 110511187370119) (lf 116561320050772) (lf 110511187370119) (lf 110511187370119)) (node (lf 12953444525) (lf 864785696924631084) (lf 12953444525) (lf 12953444525)) (node (lf 1513271053890756680) (lf 8855256906177794457646) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 7986913395) (lf 107761669537806) (lf 7986913395) (lf 7986913395))) (node (node (lf 86321931657363) (lf 900818886352986164) (lf 86321931657363) (lf 86321931657363)) (node (lf 11437512780695877238806) (lf 900806791724859422) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 53332287348821) (lf 105565330604086) (lf 53332287348821) (lf 53332287348821)) (node (lf 140204243271902) (lf 127554489745446) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 10330573011789929414664) (lf 14362001475) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 12953575607) (lf 819749693805658152) (lf 12953575607) (lf 12953575607)) (node (lf 123709958062288) (lf 117661435084876) (lf 123709958062288) (lf 123709958062288)) (node (lf 3408193) (lf 127554355527716) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1335435) (lf 3473789) (lf 134153707094086) (lf 1335435)) (node (lf 1400875) (lf 7822320290746845429784) (lf 1400875) (lf 1400875)) (node (lf 128107132035271) (lf 7084369473998944649260) (lf 128107132035271) (lf 128107132035271)) (node (lf 132507057873101) (lf 7969885227341442498568) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 9887797121270128132100) (lf 918841536971112478) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 12148170899) (lf 1144009973333737518) (lf 12148170899) (lf 12148170899)) (node (lf 16309215443) (lf 116559910174766) (lf 16309215443) (lf 16309215443)) (node (lf 16443547861) (lf 91269397528596) (lf 16443547861) (lf 16443547861))) (node (node (lf 6641530511650192507012) (lf 13087719478) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1515577) (lf 9371720695450234617886) (lf 1515577) (lf 1515577)) (node (lf 123709622509769) (lf 131953610063926) (lf 123709622509769) (lf 123709622509769)) (node (lf 3547567) (lf 127556503011396) (lf 3547567) (lf 3547567))) (node (node (lf 972878684850651272) (lf 1144030866671910996) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 12953559225) (lf 1080959575597105192) (lf 12953559225) (lf 12953559225)) (node (lf 1925315) (lf 139652339056726) (lf 1925315) (lf 1925315)) (node (lf 3375437) (lf 8560226090190170095654) (lf 3375437) (lf 3375437)))) (node (node (node (lf 13221568645) (lf 819738699561877528) (lf 8781713156148537688168) (lf 13221568645)) (node (lf 11068316684945203691532) (lf 8855401009271242670104) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 15772262603) (lf 7527172396562072010796) (lf 15772262603) (lf 15772262603)) (node (lf 69826438291503) (lf 129751499767816) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 7527046286980775231620) (lf 1335336) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 93091568025198314593222676) (lf 918839887569453120) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 134704738771141) (lf 7527136372163099492404) (lf 134704738771141) (lf 134704738771141)) (node (lf 17114783927) (lf 127553416003606) (lf 17114783927) (lf 17114783927))) (node (node (lf 87421443301523) (lf 954868679756505152) (lf 87421443301523) (lf 87421443301523)) (node (lf 106115288719513) (lf 8855256897381701435422) (lf 106115288719513) (lf 106115288719513)) (node (lf 1827037) (lf 9371864829330008408128) (lf 1827037) (lf 1827037)) (node (lf 3260709) (lf 129756868477016) (lf 3260709) (lf 3260709))) (node (node (lf 319523) (lf 963856092365504536) (lf 319523) (lf 319523)) (node (lf 97926681115943859833552900) (lf 900825483422728232) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16443613413) (lf 7305577260705321746440) (lf 16443613413) (lf 16443613413)) (node (lf 3539287) (lf 8707746009480191049784) (lf 3539287) (lf 3539287)))) (node (node (node (lf 10134560903) (lf 86871888125982) (lf 10134560903) (lf 10134560903)) (node (lf 61026049810447) (lf 1144001177240715294) (lf 61026049810447) (lf 61026049810447)) (node (lf 114912724033677) (lf 139649520484396) (lf 114912724033677) (lf 114912724033677)) (node (lf 62129856913489) (lf 7969876222341210996748) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1712271) (lf 900814488306475052) (lf 1712271) (lf 1712271)) (node (lf 9002857885867424759956) (lf 1144026466008154188) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12618104419557713788950) (lf 8855355988668131672116) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 15638143161) (lf 127553416003606) (lf 15638143161) (lf 15638143161))) (node (node (lf 7895918115861830975622) (lf 1144024264971190339) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1466539) (lf 7822338308443889827870) (lf 1466539) (lf 1466539)) (node (lf 15101321375) (lf 8265060189303468556360) (lf 15101321375) (lf 15101321375)) (node (lf 3522869) (lf 91270471270436) (lf 3522869) (lf 3522869))) (node (node (lf 125906229502117) (lf 918817891967893528) (lf 125906229502117) (lf 125906229502117)) (node (lf 12027736550504384708614) (lf 963882476215304232) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15638257831) (lf 1114120) (lf 15638257831) (lf 15638257831)) (node (lf 3195235) (lf 9003074058645175894072) (lf 3195235) (lf 3195235))))) (node (node (node (node (lf 548883) (lf 3162487) (lf 130855037943876) (lf 548883)) (node (lf 8486322024707295297670) (lf 7822239225953552613400) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729796874309) (lf 95669054717996) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040943787) (lf 8560117987306438590472) (lf 16040943787) (lf 16040943787))) (node (node (lf 13490135177) (lf 131954482839664) (lf 13490135177) (lf 13490135177)) (node (lf 1581229) (lf 954857689472204844) (lf 1581229) (lf 1581229)) (node (lf 15101206733) (lf 7896071250339426730030) (lf 15101206733) (lf 15101206733)) (node (lf 16577880275) (lf 7231799298206673846292) (lf 16577880275) (lf 16577880275))) (node (node (lf 117108525670547) (lf 12080144436) (lf 117108525670547) (lf 117108525670547)) (node (lf 135802505339063) (lf 1080950779504033822) (lf 135802505339063) (lf 135802505339063)) (node (lf 53332287348761) (lf 7896107283534492270646) (lf 53332287348761) (lf 53332287348761)) (node (lf 1148553160883421374) (lf 107764488110136) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 84122774184073) (lf 16107462768) (lf 84122774184073) (lf 84122774184073)) (node (lf 12819292319) (lf 11543085096) (lf 12819292319) (lf 12819292319)) (node (lf 942147) (lf 7896161338824648720460) (lf 942147) (lf 942147)) (node (lf 3522881) (lf 134151425392676) (lf 3522881) (lf 3522881)))) (node (node (node (lf 872488965) (lf 3383707) (lf 8707908152260916215888) (lf 872488965)) (node (lf 7181033515) (lf 112160387203096) (lf 7181033515) (lf 7181033515)) (node (lf 128106595131529) (lf 7822239236948668891180) (lf 128106595131529) (lf 128106595131529)) (node (lf 1080994218402152652) (lf 9002902895471056437256) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 95118293049483) (lf 954870333990141982) (lf 95118293049483) (lf 95118293049483)) (node (lf 8929043885775664726162) (lf 12080873524) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 64327403610195) (lf 7896161322331974303790) (lf 64327403610195) (lf 64327403610195)) (node (lf 2023543) (lf 8560172037099036901396) (lf 2023543) (lf 2023543))) (node (node (lf 7822230220957683957892) (lf 1008913531129298998) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 35737953558569) (lf 7822203200455068467230) (lf 35737953558569) (lf 35737953558569)) (node (lf 119311441666201) (lf 9371900852629469298742) (lf 119311441666201) (lf 119311441666201)) (node (lf 3326217) (lf 1605700) (lf 3326217) (lf 3326217))) (node (node (lf 120958896808076) (lf 1144031966183538774) (lf 120958896808076) (lf 120958896808076)) (node (lf 581699) (lf 12080021544) (lf 581699) (lf 581699)) (node (lf 1876069) (lf 8855401042256591503444) (lf 1876069) (lf 1876069)) (node (lf 3211601) (lf 8707836071577133973542) (lf 3211601) (lf 3211601)))) (node (node (node (lf 11074183301) (lf 900803493190197272) (lf 134156257230956) (lf 11074183301)) (node (lf 90673421238057828838834188) (lf 86871887904798) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 59928820162635) (lf 8265042159511796252716) (lf 59928820162635) (lf 59928820162635)) (node (lf 140203907735727) (lf 5534689831825006821388) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1215997189164187654) (lf 117653516083240) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 134702322573477) (lf 1008911880117026880) (lf 134702322573477) (lf 134702322573477)) (node (lf 9003002018649834406084) (lf 8265006135112823734324) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 140204310421719) (lf 90170020102166) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 100615985504407) (lf 1144019866924638272) (lf 100615985504407) (lf 100615985504407)) (node (lf 12953526453) (lf 105563719991326) (lf 12953526453) (lf 12953526453)) (node (lf 1827019) (lf 131954281152576) (lf 1827019) (lf 1827019)) (node (lf 3457321) (lf 130857453863016) (lf 3457321) (lf 3457321))) (node (node (lf 1368227) (lf 7379409281792660979736) (lf 1368227) (lf 1368227)) (node (lf 125908377215173) (lf 1008911876090232872) (lf 125908377215173) (lf 125908377215173)) (node (lf 16443547813) (lf 82472499068936) (lf 16443547813) (lf 16443547813)) (node (lf 3391835) (lf 8560181064089500958776) (lf 3391835) (lf 3391835)))) (node (node (node (lf 11208351879) (lf 107213927710764) (lf 11208351879) (lf 11208351879)) (node (lf 1360147563759878158) (lf 105563585773608) (lf 1360147563759878158) (lf 1360147563759878158)) (node (lf 8707800064226900869260) (lf 8265105209906579554348) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1657386792662171728) (lf 118756651761676) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 1712265) (lf 11544059948) (lf 1712265) (lf 1712265)) (node (lf 1499191) (lf 16107405424) (lf 1499191) (lf 1499191)) (node (lf 135804250415303) (lf 123157382692916) (lf 135804250415303) (lf 135804250415303)) (node (lf 1108019664322756792) (lf 101166076067876) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 7896026205551422750854) (lf 13691805772) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4362575917) (lf 116558836432926) (lf 4362575917) (lf 4362575917)) (node (lf 1843297) (lf 117661166649416) (lf 1843297) (lf 1843297)) (node (lf 3506487) (lf 101166076067876) (lf 3506487) (lf 3506487))) (node (node (lf 1026915284114751620) (lf 1080947480969150488) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 963880284776317062) (lf 14227767336) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16577781959) (lf 8560027915313891016712) (lf 16577781959) (lf 16577781959)) (node (lf 3342691) (lf 7674737355146901635140) (lf 3342691) (lf 3342691))))) (node (node (node (node (lf 1204357) (lf 3342711) (lf 9002947965552190685254) (lf 1204357)) (node (lf 31338833174537) (lf 7527136356769936703512) (lf 31338833174537) (lf 31338833174537)) (node (lf 57729259970569) (lf 9371729710346070769708) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315742797) (lf 7305793433487435923464) (lf 7315742797) (lf 7315742797))) (node (node (lf 5033287691) (lf 878300893987373086) (lf 5033287691) (lf 5033287691)) (node (lf 131954281660588) (lf 819750800162471982) (lf 131954281660588) (lf 131954281660588)) (node (lf 16175079633) (lf 109962840309806) (lf 16175079633) (lf 16175079633)) (node (lf 7852679253) (lf 107762072190996) (lf 7852679253) (lf 7852679253))) (node (node (lf 117108525703317) (lf 1008913530995081268) (lf 117108525703317) (lf 117108525703317)) (node (lf 135801968418967) (lf 6715389548831227346974) (lf 135801968418967) (lf 135801968418967)) (node (lf 48933972287513) (lf 7822338321638029361206) (lf 48933972287513) (lf 48933972287513)) (node (lf 3219847) (lf 127555697705016) (lf 3219847) (lf 3219847))) (node (node (lf 119307280507017) (lf 17046683715) (lf 119307280507017) (lf 119307280507017)) (node (lf 17114325151) (lf 1080958476085461032) (lf 17114325151) (lf 17114325151)) (node (lf 1990885) (lf 9371909871923351961676) (lf 1990885) (lf 1990885)) (node (lf 3227973) (lf 101166210285606) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1409392645) (lf 3506559) (lf 130855843250256) (lf 1409392645)) (node (lf 11745452171) (lf 9371864807339775852568) (lf 11745452171) (lf 11745452171)) (node (lf 8560226109437932765320) (lf 9371765739143089799212) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1067481769849749676) (lf 114358336749576) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 11610988677) (lf 1144001175226966046) (lf 11610988677) (lf 11610988677)) (node (lf 64324987412517) (lf 1144013271868620852) (lf 64324987412517) (lf 64324987412517)) (node (lf 64327135043605) (lf 9371909855430677545006) (lf 64327135043605) (lf 64327135043605)) (node (lf 69826975031351) (lf 8560226080294565445652) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 17044108140551) (lf 900825483422752832) (lf 17044108140551) (lf 17044108140551)) (node (lf 35737953542169) (lf 7527082316872943042590) (lf 35737953542169) (lf 35737953542169)) (node (lf 14564368585) (lf 7896107289032050409536) (lf 14564368585) (lf 14564368585)) (node (lf 3424537) (lf 129755660517446) (lf 3424537) (lf 3424537))) (node (node (lf 19193389070) (lf 774704908015599640) (lf 19193389070) (lf 19193389070)) (node (lf 1630403) (lf 1080962874132037672) (lf 1630403) (lf 1630403)) (node (lf 7852630117) (lf 9371954913417183887446) (lf 7852630117) (lf 7852630117)) (node (lf 3391829) (lf 8781695105466144456742) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1006706695) (lf 13087473688) (lf 1006706695) (lf 1006706695)) (node (lf 12684992677) (lf 819742004069449758) (lf 12684992677) (lf 12684992677)) (node (lf 59928820162573) (lf 7822338316140471222316) (lf 59928820162573) (lf 59928820162573)) (node (lf 9372026984762366017710) (lf 129751768203276) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 11745222791) (lf 131954482479144) (lf 11745222791) (lf 11745222791)) (node (lf 101716973625493) (lf 13423050824) (lf 101716973625493) (lf 101716973625493)) (node (lf 9003002017000365523092) (lf 7896107282434980642868) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577896681) (lf 7674728322658879438870) (lf 16577896681) (lf 16577896681))) (node (node (lf 118209782161559) (lf 954873077803057219) (lf 118209782161559) (lf 118209782161559)) (node (lf 499755) (lf 9371810767442782191646) (lf 499755) (lf 499755)) (node (lf 15101305037) (lf 8855392024062220468288) (lf 15101305037) (lf 15101305037)) (node (lf 3457325) (lf 1933420) (lf 3457325) (lf 3457325))) (node (node (lf 29140078370853) (lf 7895918115857467949080) (lf 29140078370853) (lf 29140078370853)) (node (lf 8412670172896167502018) (lf 13422362664) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7986864231) (lf 101164197019656) (lf 7986864231) (lf 7986864231)) (node (lf 3318163) (lf 8707800052675719594040) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13356032135) (lf 109964250284104) (lf 13356032135) (lf 13356032135)) (node (lf 11745419407) (lf 116558702215208) (lf 11745419407) (lf 11745419407)) (node (lf 1712209) (lf 9372026947921477763116) (lf 1712209) (lf 1712209)) (node (lf 132507192074449) (lf 127552879132686) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 12013723795) (lf 963864884029186092) (lf 12013723795) (lf 12013723795)) (node (lf 65424767508519) (lf 1080981568782991446) (lf 65424767508519) (lf 65424767508519)) (node (lf 135804116066455) (lf 9371900851529957670964) (lf 135804116066455) (lf 135804116066455)) (node (lf 25502318652) (lf 118758262374436) (lf 25502318652) (lf 25502318652))) (node (node (lf 48929945346069) (lf 963882476215304227) (lf 48929945346069) (lf 48929945346069)) (node (lf 499757) (lf 139648580960286) (lf 499757) (lf 499757)) (node (lf 23623114832) (lf 8855392028460266979400) (lf 23623114832) (lf 23623114832)) (node (lf 3277113) (lf 107763145932836) (lf 3277113) (lf 3277113))) (node (node (lf 56628003282983) (lf 7527046284777389129752) (lf 56628003282983) (lf 56628003282983)) (node (lf 1646665) (lf 17046683688) (lf 1646665) (lf 1646665)) (node (lf 13282160193960349040712) (lf 6789149491433807593480) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3178861) (lf 8781541999571487998020) (lf 3178861) (lf 3178861))))) (node (node (node (node (lf 1204359) (lf 3375485) (lf 118760544075846) (lf 1204359)) (node (lf 57728185999397) (lf 8265006119719660945432) (lf 57728185999397) (lf 57728185999397)) (node (lf 57730333745161) (lf 7527082324569524437036) (lf 57730333745161) (lf 57730333745161)) (node (lf 7315693645) (lf 8707745983091911983112) (lf 7315693645) (lf 7315693645))) (node (node (lf 13624270987) (lf 878307491057238046) (lf 13624270987) (lf 13624270987)) (node (lf 3691405331) (lf 11678220334) (lf 3691405331) (lf 3691405331)) (node (lf 102158438002440724053245970) (lf 7822338317239982850094) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7852433461) (lf 129752305074196) (lf 7852433461) (lf 7852433461))) (node (node (lf 99516339626117) (lf 1144021519816441908) (lf 99516339626117) (lf 99516339626117)) (node (lf 9076653869361651925142) (lf 94568603549726) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123709622509781) (lf 9371864823832450269238) (lf 123709622509781) (lf 123709622509781)) (node (lf 3350935) (lf 1507384) (lf 3350935) (lf 3350935))) (node (node (lf 972861642219094152) (lf 1008922877850550356) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 175926223011896) (lf 11677319208) (lf 175926223011896) (lf 175926223011896)) (node (lf 1990887) (lf 123159530176596) (lf 1990887) (lf 1990887)) (node (lf 3162439) (lf 107763280150566) (lf 3162439) (lf 3162439)))) (node (node (node (lf 4630814725) (lf 878288798956634136) (lf 9003074076237361938520) (lf 4630814725)) (node (lf 1417261) (lf 131951596797976) (lf 1417261) (lf 1417261)) (node (lf 1663051) (lf 7896071249239915102252) (lf 1663051) (lf 1663051)) (node (lf 69826572574823) (lf 118756383326216) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 13758734477) (lf 98966985670696) (lf 13758734477) (lf 13758734477)) (node (lf 64324987297813) (lf 12215091254) (lf 64324987297813) (lf 64324987297813)) (node (lf 12544308434414017740820) (lf 100067638165556) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 16577880279) (lf 130851816718356) (lf 16577880279) (lf 16577880279))) (node (node (lf 47830836371475) (lf 12885426211) (lf 47830836371475) (lf 47830836371475)) (node (lf 11511056563710483300376) (lf 7084369466302363254814) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 15101272217) (lf 7822338327135587500096) (lf 15101272217) (lf 15101272217)) (node (lf 3490079) (lf 129756331606096) (lf 3490079) (lf 3490079))) (node (node (lf 122058542669974) (lf 900805697582202904) (lf 122058542669974) (lf 122058542669974)) (node (lf 46734412161093) (lf 12214255656) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906709733) (lf 7969633025762309292040) (lf 15906709733) (lf 15906709733)) (node (lf 3408215) (lf 130853024677926) (lf 3408215) (lf 3408215)))) (node (node (node (lf 2617368583) (lf 963877532842246168) (lf 2617368583) (lf 2617368583)) (node (lf 130303739076749) (lf 10604478494) (lf 130303739076749) (lf 130303739076749)) (node (lf 12249124496039062568972) (lf 116559775957036) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1144045712696983726) (lf 91268860657676) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 783713206178758790) (lf 878300894926897196) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 134702859460757) (lf 1144024266984898632) (lf 134702859460757) (lf 134702859460757)) (node (lf 65426915254295) (lf 112162266251316) (lf 65426915254295) (lf 65426915254295)) (node (lf 16577667257) (lf 8560181045397803286550) (lf 16577667257) (lf 16577667257))) (node (node (lf 118208171532423) (lf 963880284506996808) (lf 118208171532423) (lf 118208171532423)) (node (lf 1548467) (lf 7896107270340352737310) (lf 1548467) (lf 1548467)) (node (lf 14832738461) (lf 8855446067257749012544) (lf 14832738461) (lf 14832738461)) (node (lf 3506479) (lf 6789149506826970382372) (lf 3506479) (lf 3506479))) (node (node (lf 88255274378863047984037892) (lf 810731499300388888) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8412670172895966150788) (lf 1080973869248479272) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6912794663) (lf 118756383326216) (lf 6912794663) (lf 6912794663)) (node (lf 3490145) (lf 9002983986652628320312) (lf 3490145) (lf 3490145)))) (node (node (node (lf 9740205152082650513412) (lf 1335452) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 131403384971431) (lf 139648446742568) (lf 131403384971431) (lf 131403384971431)) (node (lf 62128917192777) (lf 7527091332868290822190) (lf 62128917192777) (lf 62128917192777)) (node (lf 16175177961) (lf 8707601871202370748430) (lf 16175177961) (lf 16175177961))) (node (node (lf 46730922074131) (lf 13087653934) (lf 46730922074131) (lf 46730922074131)) (node (lf 65424633159703) (lf 774706000279437342) (lf 65424633159703) (lf 65424633159703)) (node (lf 9076770979996205891734) (lf 9371954894725486215220) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 210015244697710) (lf 1343524) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 31337759285257) (lf 1080976073842098252) (lf 31337759285257) (lf 31337759285257)) (node (lf 12685058221) (lf 8855401012569777553438) (lf 12685058221) (lf 12685058221)) (node (lf 1013431976714764496) (lf 9371909869724328706120) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3506491) (lf 8560262117887677497380) (lf 3506491) (lf 3506491))) (node (node (lf 88859811120682653817520134) (lf 8855211858086892765208) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 40136939708425) (lf 1008923970718318632) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638257865) (lf 8560036922513145774088) (lf 15638257865) (lf 15638257865)) (node (lf 3375473) (lf 114362363281476) (lf 3375473) (lf 3375473)))))) (node (node (node (node (node (lf 90119) (lf 3228021) (lf 8707908145663846449220) (lf 90119)) (node (lf 1035927981531652258) (lf 8855247886883911794712) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 48933166964745) (lf 6715398563727063498796) (lf 48933166964745) (lf 48933166964745)) (node (lf 7449976939) (lf 7231952413996934955016) (lf 7449976939) (lf 7449976939))) (node (node (lf 10268778629) (lf 117660831678550) (lf 10268778629) (lf 10268778629)) (node (lf 1433773) (lf 900814493943660588) (lf 1433773) (lf 1433773)) (node (lf 132505178579145) (lf 7379562416274619760686) (lf 132505178579145) (lf 132505178579145)) (node (lf 7986896979) (lf 8707836058382994440206) (lf 7986896979) (lf 7986896979))) (node (node (lf 99516071190675) (lf 900827139937992756) (lf 99516071190675) (lf 99516071190675)) (node (lf 101717107957927) (lf 918821190502776862) (lf 101717107957927) (lf 101717107957927)) (node (lf 48934106603593) (lf 8265006136212335362102) (lf 48934106603593) (lf 48934106603593)) (node (lf 140204243271870) (lf 129753513033766) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 10330573028832560988180) (lf 14362894422) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 12953575583) (lf 864785690750451752) (lf 12953575583) (lf 12953575583)) (node (lf 123709823844560) (lf 123158993305676) (lf 123709823844560) (lf 123709823844560)) (node (lf 3440961) (lf 8781713118765142343716) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1597579) (lf 3506557) (lf 8560262142076933308496) (lf 1597579)) (node (lf 3154485291) (lf 7896107267041817853976) (lf 3154485291) (lf 3154485291)) (node (lf 128106595147913) (lf 7379517379178834346028) (lf 128106595147913) (lf 128106595147913)) (node (lf 130307900154029) (lf 8560181037701221892104) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 10537246859) (lf 10603749406) (lf 10537246859) (lf 10537246859)) (node (lf 16308936883) (lf 864790094971142196) (lf 16308936883) (lf 16308936883)) (node (lf 14430134419) (lf 117659421818926) (lf 14430134419) (lf 14430134419)) (node (lf 16443547829) (lf 8707691946493453205524) (lf 16443547829) (lf 16443547829))) (node (node (lf 7822122132367603810436) (lf 954870335600754742) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 35737953558581) (lf 7084333437505344225310) (lf 35737953558581) (lf 35737953558581)) (node (lf 15101272279) (lf 139650191573046) (lf 15101272279) (lf 15101272279)) (node (lf 3178761) (lf 129755526299716) (lf 3178761) (lf 3178761))) (node (node (lf 103364630315148) (lf 1080981565829988419) (lf 103364630315148) (lf 103364630315148)) (node (lf 106115624304824) (lf 1144009971319816232) (lf 106115624304824) (lf 106115624304824)) (node (lf 1925283) (lf 131956428636256) (lf 1925283) (lf 1925283)) (node (lf 3457357) (lf 8707800042780114944038) (lf 3457357) (lf 3457357)))) (node (node (node (lf 10000375941) (lf 878301993096364056) (lf 129757942218856) (lf 10000375941)) (node (lf 11068532865973856059428) (lf 9371909843336049639448) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 13758980235) (lf 109962706092076) (lf 13758980235) (lf 13758980235)) (node (lf 13503521126143666995246) (lf 130851011411976) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 1171471) (lf 1597480) (lf 1171471) (lf 1171471)) (node (lf 101716973740197) (lf 12886179904) (lf 101716973740197) (lf 101716973740197)) (node (lf 119311307415701) (lf 105565196386356) (lf 119311307415701) (lf 119311307415701)) (node (lf 16577781975) (lf 129752439291926) (lf 16577781975) (lf 16577781975))) (node (node (lf 100615582834835) (lf 954870336271843392) (lf 100615582834835) (lf 100615582834835)) (node (lf 12953526455) (lf 9371765731446508404766) (lf 12953526455) (lf 12953526455)) (node (lf 1810643) (lf 116561118134336) (lf 1810643) (lf 1810643)) (node (lf 3309861) (lf 134154915053656) (lf 3309861) (lf 3309861))) (node (node (lf 352291) (lf 1080949682677350424) (lf 352291) (lf 352291)) (node (lf 117111747322053) (lf 12885426216) (lf 117111747322053) (lf 117111747322053)) (node (lf 15906676933) (lf 7674512142180183867400) (lf 15906676933) (lf 15906676933)) (node (lf 3211609) (lf 9002893914660080746552) (lf 3211609) (lf 3211609)))) (node (node (node (lf 11208302727) (lf 107212988186654) (lf 11208302727) (lf 11208302727)) (node (lf 61026049777679) (lf 95667980976168) (lf 61026049777679) (lf 61026049777679)) (node (lf 130306960629957) (lf 7896161321232462676012) (lf 130306960629957) (lf 130306960629957)) (node (lf 62129722695761) (lf 107761535320076) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1155209) (lf 918828892922937388) (lf 1155209) (lf 1155209)) (node (lf 9002839869819446395028) (lf 14228357204) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 119311441748167) (lf 9371864822732938641460) (lf 119311441748167) (lf 119311441748167)) (node (lf 135256306680024) (lf 129752439291926) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 7896026205551489900690) (lf 1144024269602144328) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 104466222563498) (lf 7896125284738862252062) (lf 104466222563498) (lf 104466222563498)) (node (lf 17114587351) (lf 8855355999663247949896) (lf 17114587351) (lf 17114587351)) (node (lf 3359031) (lf 7305739405685070168100) (lf 3359031) (lf 3359031))) (node (node (lf 125906229436549) (lf 954846689523728408) (lf 125906229436549) (lf 125906229436549)) (node (lf 127008023060679) (lf 1008918473160097832) (lf 127008023060679) (lf 127008023060679)) (node (lf 16577847527) (lf 6125057697579801018376) (lf 16577847527) (lf 16577847527)) (node (lf 3228003) (lf 129754720993336) (lf 3228003) (lf 3228003))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211639) (lf 134153572876356) (lf 77978150488493595035746308)) (node (lf 31338833174565) (lf 8264961083723387158552) (lf 31338833174565) (lf 31338833174565)) (node (lf 44535120437257) (lf 7822203208151649861676) (lf 44535120437257) (lf 44535120437257)) (node (lf 1071986469458493610) (lf 8707691939896383438856) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 900803497552822404) (lf 139651064234110) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 16174817453) (lf 963864888726962220) (lf 16174817453) (lf 16174817453)) (node (lf 16174948557) (lf 8265006131814288850990) (lf 16174948557) (lf 16174948557)) (node (lf 16577880243) (lf 7674521155976508391444) (lf 16577880243) (lf 16577880243))) (node (node (lf 117110136283283) (lf 954862082686738484) (lf 117110136283283) (lf 117110136283283)) (node (lf 101717107859607) (lf 1144001175226744862) (lf 101717107859607) (lf 101717107859607)) (node (lf 48934106505241) (lf 8265042165009354391606) (lf 48934106505241) (lf 48934106505241)) (node (lf 3162371) (lf 108863999754296) (lf 3162371) (lf 3162371))) (node (node (lf 101715094462613) (lf 16107044931) (lf 101715094462613) (lf 101715094462613)) (node (lf 17114325175) (lf 954857684640038952) (lf 17114325175) (lf 17114325175)) (node (lf 106994141370981130044981282) (lf 8855392030659290234956) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3547567) (lf 7674674288259443916838) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1409359877) (lf 3408255) (lf 127557308317776) (lf 1409359877)) (node (lf 11745468587) (lf 7822338305145354944536) (lf 11745468587) (lf 11745468587)) (node (lf 128107668971721) (lf 7896026213243641315372) (lf 128107668971721) (lf 128107668971721)) (node (lf 1080994218402152620) (lf 108860778528776) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 112710479093899) (lf 963857187447791646) (lf 112710479093899) (lf 112710479093899)) (node (lf 1482805) (lf 954862087518715956) (lf 1482805) (lf 1482805)) (node (lf 64327403610181) (lf 8855392014166615818286) (lf 64327403610181) (lf 64327403610181)) (node (lf 69826975260759) (lf 7674737328758622568468) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 7822230220957885309060) (lf 1080963977066709046) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 35737953558553) (lf 7895990176750040891422) (lf 35737953558553) (lf 35737953558553)) (node (lf 14564384921) (lf 9371909859828724056118) (lf 14564384921) (lf 14564384921)) (node (lf 3244301) (lf 114362497499206) (lf 3244301) (lf 3244301))) (node (node (lf 990895282651824268) (lf 1144046255204073539) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 614467) (lf 954862082686615592) (lf 614467) (lf 614467)) (node (lf 7852597349) (lf 9371909876321398472788) (lf 7852597349) (lf 7852597349)) (node (lf 3244369) (lf 8781623047872106397734) (lf 3244369) (lf 3244369)))) (node (node (node (lf 13221666949) (lf 918841536568459288) (lf 134156391448686) (lf 13221666949)) (node (lf 11068532865973856010252) (lf 774706007795662878) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 59928551710733) (lf 8855337969871575646252) (lf 59928551710733) (lf 59928551710733)) (node (lf 140203773485231) (lf 107761535320076) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10671480971) (lf 117660831105064) (lf 10671480971) (lf 10671480971)) (node (lf 134702322573461) (lf 1080969474155085888) (lf 134702322573461) (lf 134702322573461)) (node (lf 8117540287063797563540) (lf 8855301945472603127860) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 140204310323415) (lf 9076626829067826954262) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 118208171548823) (lf 918844280247222339) (lf 118208171548823) (lf 118208171548823)) (node (lf 12416622745) (lf 7822284265248361283614) (lf 12416622745) (lf 12416622745)) (node (lf 1728715) (lf 139650862661696) (lf 1728715) (lf 1728715)) (node (lf 3375405) (lf 1900648) (lf 3375405) (lf 3375405))) (node (node (lf 1400995) (lf 7526983234382605828120) (lf 1400995) (lf 1400995)) (node (lf 117111478853765) (lf 1080969471201902632) (lf 117111478853765) (lf 117111478853765)) (node (lf 15369543845) (lf 82472499068936) (lf 15369543845) (lf 15369543845)) (node (lf 3473755) (lf 8707755016679445807160) (lf 3473755) (lf 3473755)))) (node (node (node (lf 13355835527) (lf 107214464581684) (lf 13355835527) (lf 13355835527)) (node (lf 11745452199) (lf 109961632350248) (lf 11745452199) (lf 11745452199)) (node (lf 8707854109071898132620) (lf 8855401020266358947884) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1657386792662138960) (lf 129751768203276) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 114358739894408) (lf 13087637548) (lf 114358739894408) (lf 114358739894408)) (node (lf 31339772796967) (lf 17046929534) (lf 31339772796967) (lf 31339772796967)) (node (lf 119311441649815) (lf 131953475846196) (lf 119311441649815) (lf 119311441649815)) (node (lf 135255501242552) (lf 107763145932836) (lf 135255501242552) (lf 135255501242552))) (node (node (lf 1253401) (lf 954875276826345507) (lf 1253401) (lf 1253401)) (node (lf 532541) (lf 117658348077086) (lf 532541) (lf 532541)) (node (lf 193520556769360) (lf 123158724870216) (lf 193520556769360) (lf 193520556769360)) (node (lf 3522871) (lf 7305793448880598712356) (lf 3522871) (lf 3522871))) (node (node (lf 1026919682161262724) (lf 6715389545532692463640) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1035937878814244998) (lf 14362001448) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16577781927) (lf 8707601867903835865096) (lf 16577781927) (lf 16577781927)) (node (lf 3211625) (lf 7969885260326791331908) (lf 3211625) (lf 3211625))))) (node (node (node (node (lf 1335429) (lf 3449251) (lf 114362497499206) (lf 1335429)) (node (lf 57728185999399) (lf 105563317338136) (lf 57728185999399) (lf 57728185999399)) (node (lf 57730333810761) (lf 6715425585324827770924) (lf 57730333810761) (lf 57730333810761)) (node (lf 7315742765) (lf 7674728314962298044424) (lf 7315742765) (lf 7315742765))) (node (node (lf 9597722763) (lf 819741998096760862) (lf 9597722763) (lf 9597722763)) (node (lf 1466419) (lf 864786796436258862) (lf 1466419) (lf 1466419)) (node (lf 1080987069898653896) (lf 7896107279136445759534) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 7852679221) (lf 108861583835156) (lf 7852679221) (lf 7852679221))) (node (node (lf 99516071190661) (lf 1080962874132160564) (lf 99516071190661) (lf 99516071190661)) (node (lf 135801968320663) (lf 7084324430306089467934) (lf 135801968320663) (lf 135801968320663)) (node (lf 53332287234073) (lf 7896125297933001785398) (lf 53332287234073) (lf 53332287234073)) (node (lf 3293443) (lf 129754720993336) (lf 3293443) (lf 3293443))) (node (node (lf 101715094446217) (lf 17047249022) (lf 101715094446217) (lf 101715094446217)) (node (lf 1581121) (lf 1144008871808172072) (lf 1581121) (lf 1581121)) (node (lf 1876163) (lf 8855446073854818779212) (lf 1876163) (lf 1876163)) (node (lf 3260741) (lf 7969876236634862157862) (lf 3260741) (lf 3260741)))) (node (node (node (lf 2483134469) (lf 3539327) (lf 134154378182736) (lf 2483134469)) (node (lf 15772016811) (lf 116558433779736) (lf 15772016811) (lf 15772016811)) (node (lf 8560262138234951729288) (lf 7527136367765052981292) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1080994217999302828) (lf 8560262102494514708488) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 13758472325) (lf 94568939094056) (lf 13758472325) (lf 13758472325)) (node (lf 31339638464533) (lf 864791194482769974) (lf 31339638464533) (lf 31339638464533)) (node (lf 12544308436063486623812) (lf 9372026949020989390894) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 13798732086116386390102) (lf 114359142055956) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 30238650343447) (lf 900827140743299136) (lf 30238650343447) (lf 30238650343447)) (node (lf 31339638497305) (lf 98966650126366) (lf 31339638497305) (lf 31339638497305)) (node (lf 119311307448473) (lf 8265042170506912530496) (lf 119311307448473) (lf 119311307448473)) (node (lf 3359007) (lf 130855172161606) (lf 3359007) (lf 3359007))) (node (node (lf 105014031999119) (lf 783712107270357016) (lf 105014031999119) (lf 105014031999119)) (node (lf 1663171) (lf 864791188308672552) (lf 1663171) (lf 1663171)) (node (lf 7852564549) (lf 9372026971011221946454) (lf 7852564549) (lf 7852564549)) (node (lf 3424597) (lf 127554489745446) (lf 3424597) (lf 3424597)))) (node (node (node (lf 2617319431) (lf 954846689523949592) (lf 2617319431) (lf 2617319431)) (node (lf 11611185293) (lf 864778000343236638) (lf 11611185293) (lf 11611185293)) (node (lf 59928551661581) (lf 7896125292435443646508) (lf 59928551661581) (lf 59928551661581)) (node (lf 1080995317913796782) (lf 130851279847436) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 11745353871) (lf 139646432993320) (lf 11745353871) (lf 11745353871)) (node (lf 134702591025317) (lf 954873082634993736) (lf 134702591025317) (lf 134702591025317)) (node (lf 9003002018649834291348) (lf 8265042163909842763828) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16577896665) (lf 8560172038198548529174) (lf 16577896665) (lf 16577896665))) (node (node (lf 100615985488019) (lf 954873085252239432) (lf 100615985488019) (lf 100615985488019)) (node (lf 417835) (lf 7527172388865490616350) (lf 417835) (lf 417835)) (node (lf 15101304989) (lf 9371900858127027437632) (lf 15101304989) (lf 15101304989)) (node (lf 3359023) (lf 1949806) (lf 3359023) (lf 3359023))) (node (node (lf 55528357437477) (lf 8855148807692109463576) (lf 55528357437477) (lf 55528357437477)) (node (lf 7822338331541218279556) (lf 954873077803057192) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7449927751) (lf 107761266884616) (lf 7449927751) (lf 7449927751)) (node (lf 3375457) (lf 9002947957855609290808) (lf 3375457) (lf 3375457)))) (node (node (node (lf 7305658333200028598407) (lf 112160655638595) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 16040452263) (lf 117658213859368) (lf 16040452263) (lf 16040452263)) (node (lf 53331750395977) (lf 98967723868206) (lf 53331750395977) (lf 53331750395977)) (node (lf 16175194345) (lf 129751902421006) (lf 16175194345) (lf 16175194345))) (node (node (lf 14161207443) (lf 1080958479508570156) (lf 14161207443) (lf 14161207443)) (node (lf 65424767508503) (lf 1144031963566293078) (lf 65424767508503) (lf 65424767508503)) (node (lf 9076798002144061571270) (lf 8855401024664405458996) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 25502253116) (lf 127554355527716) (lf 25502253116) (lf 25502253116))) (node (node (lf 31337759301641) (lf 963882476215304259) (lf 31337759301641) (lf 31337759301641)) (node (lf 12953559221) (lf 7896161313535881281566) (lf 12953559221) (lf 12953559221)) (node (lf 193520556769360) (lf 9371900862525073948744) (lf 193520556769360) (lf 193520556769360)) (node (lf 3359035) (lf 7969885242734605287460) (lf 3359035) (lf 3359035))) (node (node (lf 56628540153895) (lf 94568200896536) (lf 56628540153895) (lf 56628540153895)) (node (lf 44535120453701) (lf 963886874261880872) (lf 44535120453701) (lf 44535120453701)) (node (lf 108807456308923179341512744) (lf 7305658325498614562824) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3342701) (lf 108864805060676) (lf 3342701) (lf 3342701))))) (node (node (node (node (lf 1335431) (lf 3391869) (lf 8707908146763358076998) (lf 1335431)) (node (lf 57727112224777) (lf 8855301930079440338968) (lf 57727112224777) (lf 57727112224777)) (node (lf 128106595147973) (lf 98967589650476) (lf 128106595147973) (lf 128106595147973)) (node (lf 7315693613) (lf 8781532959386884407304) (lf 7315693613) (lf 7315693613))) (node (node (lf 909820592747806859) (lf 900806791725080606) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 7717969971) (lf 954858788983832622) (lf 7717969971) (lf 7717969971)) (node (lf 14430150867) (lf 7896125293534955274286) (lf 14430150867) (lf 14430150867)) (node (lf 13724904574675183108148) (lf 134150351650836) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 117108525670533) (lf 878307492667850806) (lf 117108525670533) (lf 117108525670533)) (node (lf 9076626847213796245654) (lf 7822194193255813709854) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 119311441764553) (lf 116560447045686) (lf 119311441764553) (lf 119311441764553)) (node (lf 3416479) (lf 108864805060676) (lf 3416479) (lf 3416479))) (node (node (lf 972878684850667668) (lf 1080980466318344259) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 21475369020) (lf 954858784151683112) (lf 21475369020) (lf 21475369020)) (node (lf 1892547) (lf 131955623329876) (lf 1892547) (lf 1892547)) (node (lf 3227975) (lf 7969885243834116915238) (lf 3227975) (lf 3227975)))) (node (node (node (lf 9463472261) (lf 107212584583192) (lf 129756868477016) (lf 9463472261)) (node (lf 24741897609229) (lf 139648178307096) (lf 24741897609229) (lf 24741897609229)) (node (lf 7181279307) (lf 8265006130714777223212) (lf 7181279307) (lf 7181279307)) (node (lf 62129856897071) (lf 8707908112678497615880) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 95118293049477) (lf 107214463729704) (lf 95118293049477) (lf 95118293049477)) (node (lf 93089501971846011145191444) (lf 954863187030343734) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 119311307530389) (lf 8264961099116549947444) (lf 119311307530389) (lf 119311307530389)) (node (lf 16577880247) (lf 90170020102166) (lf 16577880247) (lf 16577880247))) (node (node (lf 47830836371463) (lf 12886237248) (lf 47830836371463) (lf 47830836371463)) (node (lf 106115288719541) (lf 7379517371482252951582) (lf 106115288719541) (lf 106115288719541)) (node (lf 14564270233) (lf 7896125303430559924288) (lf 14564270233) (lf 14564270233)) (node (lf 3522847) (lf 130855843250256) (lf 3522847) (lf 3522847))) (node (node (lf 122058542669966) (lf 918820096091717656) (lf 122058542669966) (lf 122058542669966)) (node (lf 97926681115943860034904130) (lf 1008906378532012072) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 16443580645) (lf 8707502788712033533960) (lf 16443580645) (lf 16443580645)) (node (lf 3424599) (lf 134151559610406) (lf 3424599) (lf 3424599)))) (node (node (node (lf 4764852231) (lf 1080947480969371672) (lf 4764852231) (lf 4764852231)) (node (lf 8707709974640019669132) (lf 954849992890810398) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12249124497688531337228) (lf 117659287601196) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 1974385) (lf 8707691942095406694412) (lf 1974385) (lf 1974385))) (node (node (lf 1171597) (lf 819749701120606252) (lf 1171597) (lf 1171597)) (node (lf 134702322458773) (lf 13691486284) (lf 134702322458773) (lf 134702322458773)) (node (lf 65426781003799) (lf 7822338320538517733428) (lf 65426781003799) (lf 65426781003799)) (node (lf 16443580633) (lf 8560226081394077073430) (lf 16443580633) (lf 16443580633))) (node (node (lf 118209782210711) (lf 1008916280780783688) (lf 118209782210711) (lf 118209782210711)) (node (lf 1548459) (lf 8855337962174994251806) (lf 1548459) (lf 1548459)) (node (lf 1008927826794610844) (lf 112163608428616) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3277107) (lf 7969741127546529169444) (lf 3277107) (lf 3277107))) (node (node (lf 88255274414891845003001860) (lf 819738698689347608) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1630279) (lf 1144024264971190312) (lf 1630279) (lf 1630279)) (node (lf 16040927463) (lf 127552476479496) (lf 16040927463) (lf 16040927463)) (node (lf 3514795) (lf 118759604551736) (lf 3514795) (lf 3514795)))) (node (node (node (lf 79791760605869319544422404) (lf 1278019) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 131403384971407) (lf 783720903631814700) (lf 131403384971407) (lf 131403384971407)) (node (lf 1513262256791060552) (lf 100067235512366) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 16175145169) (lf 90169483231246) (lf 16175145169) (lf 16175145169))) (node (node (lf 29138736029701) (lf 878301994975412276) (lf 29138736029701) (lf 29138736029701)) (node (lf 11437233557518980268054) (lf 783713199668396062) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 9076798002144061472918) (lf 9372026952319524274228) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 25636626550) (lf 101166210285606) (lf 25636626550) (lf 25636626550))) (node (node (lf 48929945329673) (lf 1144026463994478659) (lf 48929945329673) (lf 48929945329673)) (node (lf 12685058205) (lf 9371909846634584522782) (lf 12685058205) (lf 12685058205)) (node (lf 1013431976714764496) (lf 8855446071655795523656) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3522875) (lf 8707836070477622345764) (lf 3522875) (lf 3522875))) (node (node (lf 88859811120685952352403462) (lf 9371720692151699734552) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 48933703852103) (lf 1080981565829988392) (lf 48933703852103) (lf 48933703852103)) (node (lf 16175145189) (lf 8707610875103090622472) (lf 16175145189) (lf 16175145189)) (node (lf 3408241) (lf 8560262135479863541828) (lf 3408241) (lf 3408241)))))) (node (node (node (node (node (lf 548871) (lf 3277173) (lf 127556503011396) (lf 548871)) (node (lf 1035923583015338118) (lf 7379517368183718068248) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 57729259986953) (lf 7379481350381815316524) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040960235) (lf 7305739390291907379208) (lf 16040960235) (lf 16040960235))) (node (node (lf 13490004101) (lf 123158389817440) (lf 13490004101) (lf 13490004101)) (node (lf 1581231) (lf 918828892453175340) (lf 1581231) (lf 1581231)) (node (lf 14027432137) (lf 7527136368864564609070) (lf 14027432137) (lf 14027432137)) (node (lf 16577896691) (lf 129751902421006) (lf 16577896691) (lf 16577896691))) (node (node (lf 117108257235091) (lf 918833285130903604) (lf 117108257235091) (lf 117108257235091)) (node (lf 135802102669491) (lf 10603528222) (lf 135802102669491) (lf 135802102669491)) (node (lf 48934106603545) (lf 8855301946572114755638) (lf 48934106603545) (lf 48934106603545)) (node (lf 140204243140798) (lf 130853024677926) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 10330573028832560988168) (lf 15033172035) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 17114341567) (lf 900814488306286632) (lf 17114341567) (lf 17114341567)) (node (lf 827459) (lf 131955086458956) (lf 827459) (lf 827459)) (node (lf 3473729) (lf 129753378816036) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1597587) (lf 3539325) (lf 8707836094666878156880) (lf 1597587)) (node (lf 3020251147) (lf 8855337958876459368472) (lf 3020251147) (lf 3020251147)) (node (lf 128107132035269) (lf 7527091331768779194412) (lf 128107132035269) (lf 128107132035269)) (node (lf 132507057823949) (lf 8707754990291166740488) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 11610988683) (lf 13087522846) (lf 11610988683) (lf 11610988683)) (node (lf 12282388627) (lf 900818891990171700) (lf 12282388627) (lf 12282388627)) (node (lf 8929188018558074372242) (lf 123156980039726) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16443416757) (lf 7305793440084505690132) (lf 16443416757) (lf 16443416757))) (node (node (lf 7822230220957885309074) (lf 963870381587324982) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 31339772813353) (lf 7527055295275178770462) (lf 31339772813353) (lf 31339772813353)) (node (lf 123709622509721) (lf 7896161326730020814902) (lf 123709622509721) (lf 123709622509721)) (node (lf 3211529) (lf 130855037943876) (lf 3211529) (lf 3211529))) (node (node (lf 120956816359564) (lf 1080981571400237142) (lf 120956816359564) (lf 120956816359564)) (node (lf 1597507) (lf 900818886352863272) (lf 1597507) (lf 1597507)) (node (lf 1990851) (lf 139653010145376) (lf 1990851) (lf 1990851)) (node (lf 3490125) (lf 114360350015526) (lf 3490125) (lf 3490125)))) (node (node (node (lf 11074117765) (lf 864774695835664408) (lf 130857453863016) (lf 11074117765)) (node (lf 11068532857727317475340) (lf 8855446045267516456984) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1053954476615417994) (lf 7822320301741961707564) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 140203907735787) (lf 134149546344456) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 25840603750411) (lf 116553870237736) (lf 25840603750411) (lf 25840603750411)) (node (lf 101716973740181) (lf 954868684588482624) (lf 101716973740181) (lf 101716973740181)) (node (lf 134705007206597) (lf 7822284277342989189172) (lf 134705007206597) (lf 134705007206597)) (node (lf 16577781943) (lf 130851950936086) (lf 16577781943) (lf 16577781943))) (node (node (lf 118207768879251) (lf 963875879145463872) (lf 118207768879251) (lf 118207768879251)) (node (lf 12416639129) (lf 7379562407478526738462) (lf 12416639129) (lf 12416639129)) (node (lf 1810635) (lf 117660629778496) (lf 1810635) (lf 1810635)) (node (lf 3326245) (lf 1769560) (lf 3326245) (lf 3326245))) (node (node (lf 417827) (lf 1144000077460652056) (lf 417827) (lf 417827)) (node (lf 125907840344261) (lf 954868679756480552) (lf 125907840344261) (lf 125907840344261)) (node (lf 15906676901) (lf 8559955857719852957704) (lf 15906676901) (lf 15906676901)) (node (lf 3277145) (lf 107764488110136) (lf 3277145) (lf 3277145)))) (node (node (node (lf 13355786375) (lf 13087506472) (lf 13355786375) (lf 13355786375)) (node (lf 1360112928808026126) (lf 98966515908648) (lf 1360112928808026126) (lf 1360112928808026126)) (node (lf 8707854109071898132676) (lf 8855392013067104190508) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 13577312605488510992464) (lf 108861046964236) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 14026907785) (lf 918841537910636588) (lf 14026907785) (lf 14026907785)) (node (lf 9002857884217955877012) (lf 14362574934) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804250415315) (lf 116560312827956) (lf 135804250415315) (lf 135804250415315)) (node (lf 135256306679992) (lf 130851950936086) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 7896026202252887867526) (lf 13690830883) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1548349) (lf 8855355976573503766558) (lf 1548349) (lf 1548349)) (node (lf 14967038111) (lf 9371864833728054919240) (lf 14967038111) (lf 14967038111)) (node (lf 3424567) (lf 8560118002699601379364) (lf 3424567) (lf 3424567))) (node (node (lf 810742502000967812) (lf 963853888912687128) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 118210990497927) (lf 1080976068271767592) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040911047) (lf 6789140484234552836104) (lf 16040911047) (lf 16040911047)) (node (lf 3260771) (lf 130854232637496) (lf 3260771) (lf 3260771))))) (node (node (node (node (lf 1106053) (lf 3252619) (lf 7969930297422576746566) (lf 1106053)) (node (lf 22542605918217) (lf 8855256894083166552088) (lf 22542605918217) (lf 22542605918217)) (node (lf 57730333745221) (lf 7895990184446622285868) (lf 57730333745221) (lf 57730333745221)) (node (lf 1941613) (lf 9002839845076273135624) (lf 1941613) (lf 1941613))) (node (node (lf 1006739467) (lf 774706001822973982) (lf 1006739467) (lf 1006739467)) (node (lf 1974445) (lf 1080958479038808108) (lf 1974445) (lf 1974445)) (node (lf 15101206729) (lf 9371810776238875213870) (lf 15101206729) (lf 15101206729)) (node (lf 1108019665060905138) (lf 90169885884436) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 86321931657349) (lf 963869282075574307) (lf 86321931657349) (lf 86321931657349)) (node (lf 135802102669479) (lf 6420241643651337650206) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332287332425) (lf 9371846809433940754486) (lf 53332287332425) (lf 53332287332425)) (node (lf 3187075) (lf 114361557975096) (lf 3187075) (lf 3187075))) (node (node (lf 119307280507029) (lf 16107724912) (lf 119307280507029) (lf 119307280507029)) (node (lf 12819226783) (lf 963864884028997672) (lf 12819226783) (lf 12819226783)) (node (lf 1892581) (lf 9371900864724097204300) (lf 1892581) (lf 1892581)) (node (lf 3178821) (lf 8560118003799113007142) (lf 3178821) (lf 3178821)))) (node (node (node (lf 2483101701) (lf 3441023) (lf 8781713142954398154832) (lf 2483101701)) (node (lf 11611234443) (lf 7896125281440327368728) (lf 11611234443) (lf 11611234443)) (node (lf 8560262142083443769540) (lf 8264961094718503436332) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 8855504637150434525356) (lf 7969930263337716285448) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 112711552835723) (lf 963877533244899358) (lf 112711552835723) (lf 112711552835723)) (node (lf 31339638579237) (lf 963869286773473332) (lf 31339638579237) (lf 31339638579237)) (node (lf 48933972254741) (lf 9371900848231422787630) (lf 48933972254741) (lf 48933972254741)) (node (lf 69826975260727) (lf 8560181044298291658772) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 1237015) (lf 1080971125167358006) (lf 1237015) (lf 1237015)) (node (lf 31339772715033) (lf 8855220868584682405918) (lf 31339772715033) (lf 31339772715033)) (node (lf 123709622493385) (lf 109964048269376) (lf 123709622493385) (lf 123709622493385)) (node (lf 3244303) (lf 118760544075846) (lf 3244303) (lf 3244303))) (node (node (lf 1302559) (lf 711654513232298008) (lf 1302559) (lf 1302559)) (node (lf 680003) (lf 963869282075574312) (lf 680003) (lf 680003)) (node (lf 7047258181) (lf 8855446078252865290324) (lf 7047258181) (lf 7047258181)) (node (lf 3293523) (lf 118758396592166) (lf 3293523) (lf 3293523)))) (node (node (node (lf 13221798021) (lf 10200834072) (lf 13221798021) (lf 13221798021)) (node (lf 11611234469) (lf 783713207050420254) (lf 11611234469) (lf 11611234469)) (node (lf 59928820162629) (lf 9371846803936382615596) (lf 59928820162629) (lf 59928820162629)) (node (lf 140203773452463) (lf 114358605185036) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 11745222795) (lf 123151745089571) (lf 11745222795) (lf 11745222795)) (node (lf 103916265447589) (lf 1144019868938387520) (lf 103916265447589) (lf 103916265447589)) (node (lf 9003002018649834406036) (lf 7527172400960118521908) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 140204310192311) (lf 101165136543766) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 100615582834823) (lf 13422362691) (lf 100615582834823) (lf 100615582834823)) (node (lf 12953526425) (lf 7896071241543333707806) (lf 12953526425) (lf 12953526425)) (node (lf 122060556353738) (lf 7896161332227578953792) (lf 122060556353738) (lf 122060556353738)) (node (lf 3391789) (lf 130857722298476) (lf 3391789) (lf 3391789))) (node (node (lf 1466531) (lf 86871619387416) (lf 1466531) (lf 1466531)) (node (lf 125908377247941) (lf 1144019866924613672) (lf 125908377247941) (lf 125908377247941)) (node (lf 7449944167) (lf 90169080578056) (lf 7449944167) (lf 7449944167)) (node (lf 3490139) (lf 9002902921859335503928) (lf 3490139) (lf 3490139)))) (node (node (node (lf 11208417415) (lf 107214598799414) (lf 11208417415) (lf 11208417415)) (node (lf 16040452267) (lf 112160655638568) (lf 16040452267) (lf 16040452267)) (node (lf 8707854107422429315212) (lf 9371909854331165917228) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1657386792527921232) (lf 130851279847436) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 10134659219) (lf 954857684640227372) (lf 10134659219) (lf 10134659219)) (node (lf 65424767508531) (lf 1080980469271363668) (lf 65424767508531) (lf 65424767508531)) (node (lf 135804250415255) (lf 139650057355316) (lf 135804250415255) (lf 135804250415255)) (node (lf 134155989614776) (lf 108862657576996) (lf 134155989614776) (lf 134155989614776))) (node (node (lf 13745439023113) (lf 954875276826345539) (lf 13745439023113) (lf 13745439023113)) (node (lf 4094074925) (lf 123155906297886) (lf 4094074925) (lf 4094074925)) (node (lf 193520556769360) (lf 131954818023496) (lf 193520556769360) (lf 193520556769360)) (node (lf 3178809) (lf 7969876235535350530084) (lf 3178809) (lf 3178809))) (node (node (lf 8412526040113556504708) (lf 7084324427007554584600) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8486466154191170060422) (lf 15033172008) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15503777959) (lf 9002749773083725561864) (lf 15503777959) (lf 15503777959)) (node (lf 3309929) (lf 8560181070686570725444) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 1597573) (lf 3187075) (lf 8560262136579375169606) (lf 1597573)) (node (lf 57727112241161) (lf 7822284261949826400280) (lf 57727112241161) (lf 57727112241161)) (node (lf 48933703852041) (lf 7084360466799689891884) (lf 48933703852041) (lf 48933703852041)) (node (lf 7584194637) (lf 7969876220142187741192) (lf 7584194637) (lf 7584194637))) (node (node (lf 13624254603) (lf 878301993499017246) (lf 13624254603) (lf 13624254603)) (node (lf 3691421747) (lf 900815593455288366) (lf 3691421747) (lf 3691421747)) (node (lf 5839167571) (lf 8265042160611307880494) (lf 5839167571) (lf 5839167571)) (node (lf 7852564565) (lf 118757188632596) (lf 7852564565) (lf 7852564565))) (node (node (lf 117108257235077) (lf 1080971125033140276) (lf 117108257235077) (lf 117108257235077)) (node (lf 7010591510958326464662) (lf 7379472335485979164702) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12691792317210438565960) (lf 8265060179407863906358) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3318163) (lf 130854232637496) (lf 3318163) (lf 3318163))) (node (node (lf 119309428007049) (lf 963886874261880899) (lf 119309428007049) (lf 119309428007049)) (node (lf 175926223011896) (lf 819750793317302312) (lf 175926223011896) (lf 175926223011896)) (node (lf 1876131) (lf 9372026965513663807564) (lf 1876131) (lf 1876131)) (node (lf 3293509) (lf 8707745999584586399782) (lf 3293509) (lf 3293509)))) (node (node (node (lf 4630618117) (lf 85772108062744) (lf 8707908156658962727000) (lf 4630618117)) (node (lf 15771984011) (lf 117657945423896) (lf 15771984011) (lf 15771984011)) (node (lf 8560262142083443769480) (lf 105564659515436) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1957999) (lf 8707836055084459556872) (lf 1957999) (lf 1957999))) (node (node (lf 11611119757) (lf 107213926793256) (lf 11611119757) (lf 11611119757)) (node (lf 64325255864357) (lf 900819991501799478) (lf 64325255864357) (lf 64325255864357)) (node (lf 12544182333624451366932) (lf 7379517383576880857140) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 13798700558169410289718) (lf 118757188632596) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 47830836387863) (lf 918839882200670272) (lf 47830836387863) (lf 47830836387863)) (node (lf 35737953443865) (lf 8855247890182446678046) (lf 35737953443865) (lf 35737953443865)) (node (lf 14564368537) (lf 8855337980866691924032) (lf 14564368537) (lf 14564368537)) (node (lf 3408159) (lf 1622086) (lf 3408159) (lf 3408159))) (node (node (lf 104464276177038) (lf 810733705034629144) (lf 104464276177038) (lf 104464276177038)) (node (lf 1728707) (lf 900819985864507432) (lf 1728707) (lf 1728707)) (node (lf 7852564517) (lf 76974940848136) (lf 7852564517) (lf 7852564517)) (node (lf 3539285) (lf 8781713119864653971494) (lf 3539285) (lf 3539285)))) (node (node (node (lf 4764803079) (lf 954870333587488792) (lf 4764803079) (lf 4764803079)) (node (lf 15906218149) (lf 900806797362266142) (lf 15906218149) (lf 15906218149)) (node (lf 12249124497688531386436) (lf 8265060173910305767468) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1144046262788374702) (lf 1146892) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 96217938911371) (lf 139651063988264) (lf 96217938911371) (lf 96217938911371)) (node (lf 103915996881045) (lf 963880281889751112) (lf 103915996881045) (lf 103915996881045)) (node (lf 1761367) (lf 8855337974269622157364) (lf 1761367) (lf 1761367)) (node (lf 16577798361) (lf 107762206408726) (lf 16577798361) (lf 16577798361))) (node (node (lf 118208171532435) (lf 963880277192015907) (lf 118208171532435) (lf 118208171532435)) (node (lf 172627352502314) (lf 109961766567966) (lf 172627352502314) (lf 172627352502314)) (node (lf 14832804045) (lf 8265105220901695832128) (lf 14832804045) (lf 14832804045)) (node (lf 3408175) (lf 1998964) (lf 3408175) (lf 3408175))) (node (node (lf 29139809902597) (lf 9371657641756916432920) (lf 29139809902597) (lf 29139809902597)) (node (lf 8412634141899923931268) (lf 963880277192015912) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7449927719) (lf 108860778528776) (lf 7449927719) (lf 7449927719)) (node (lf 3408225) (lf 114361557975096) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1122313) (lf 112163273539660) (lf 1122313) (lf 1122313)) (node (lf 16040452239) (lf 123155772080168) (lf 16040452239) (lf 16040452239)) (node (lf 62127843418185) (lf 8264952088618760306734) (lf 62127843418185) (lf 62127843418185)) (node (lf 16175194321) (lf 130851414065166) (lf 16175194321) (lf 16175194321))) (node (node (lf 945853788350218387) (lf 1080971124496269356) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 65424633258023) (lf 1144037461124431968) (lf 65424633258023) (lf 65424633258023)) (node (lf 8191327264458147414166) (lf 9371909858729212428340) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 208914994790460) (lf 129753378816036) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 48929945346057) (lf 963882483530252364) (lf 48929945346057) (lf 48929945346057)) (node (lf 12953559213) (lf 8855392005370522796062) (lf 12953559213) (lf 12953559213)) (node (lf 123710025179345) (lf 8265105225299742343240) (lf 123710025179345) (lf 123710025179345)) (node (lf 3391803) (lf 9002902910864219226148) (lf 3391803) (lf 3391803))) (node (node (lf 56628540203047) (lf 7822194189957278826520) (lf 56628540203047) (lf 56628540203047)) (node (lf 48933166964805) (lf 1008922871206674472) (lf 48933166964805) (lf 48933166964805)) (node (lf 13282128667113555558440) (lf 7674593206973476683784) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3211631) (lf 7969930296323065118788) (lf 3211631) (lf 3211631))))) (node (node (node (node (lf 1597575) (lf 3416479) (lf 127556637229126) (lf 1597575)) (node (lf 57728185999369) (lf 9371810764144247308312) (lf 57728185999369) (lf 57728185999369)) (node (lf 110514274869385) (lf 7896017206044386557996) (lf 110514274869385) (lf 110514274869385)) (node (lf 7315497005) (lf 107761266884616) (lf 7315497005) (lf 7315497005))) (node (node (lf 1155085) (lf 900827138461597726) (lf 1155085) (lf 1155085)) (node (lf 92487031301390908245950482) (lf 963865988238589998) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 16309199059) (lf 8855355985369596788782) (lf 16309199059) (lf 16309199059)) (node (lf 16443662549) (lf 1212436) (lf 16443662549) (lf 16443662549))) (node (node (lf 117110136348821) (lf 900827140072210486) (lf 117110136348821) (lf 117110136348821)) (node (lf 9076653869361651826838) (lf 7895981169550786134046) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14564384981) (lf 117659958689846) (lf 14564384981) (lf 14564384981)) (node (lf 3449251) (lf 114362363281476) (lf 3449251) (lf 3449251))) (node (node (lf 7969822186296669536392) (lf 1080980471888609364) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 21475369016) (lf 963865983540641832) (lf 21475369016) (lf 21475369016)) (node (lf 1892515) (lf 139652204838996) (lf 1892515) (lf 1892515)) (node (lf 3162443) (lf 9002902911963730853926) (lf 3162443) (lf 3162443)))) (node (node (node (lf 10000343173) (lf 774702703288090648) (lf 130856380121176) (lf 10000343173)) (node (lf 59926403964965) (lf 8855392002071987912728) (lf 59926403964965) (lf 59926403964965)) (node (lf 5167996939) (lf 8855301941074556616748) (lf 5167996939) (lf 5167996939)) (node (lf 69826572574767) (lf 127552476479496) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 112710479093893) (lf 107214597963816) (lf 112710479093893) (lf 112710479093893)) (node (lf 93091568025198314593337380) (lf 963870386285101110) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 134704470319301) (lf 8855256909476329340980) (lf 134704470319301) (lf 134704470319301)) (node (lf 17114783975) (lf 101165136543766) (lf 17114783975) (lf 17114783975))) (node (node (lf 47832447049751) (lf 12885450816) (lf 47832447049751) (lf 47832447049751)) (node (lf 101717107974297) (lf 7527091324072197799966) (lf 101717107974297) (lf 101717107974297)) (node (lf 8265118743802991411352) (lf 8265060184905422045248) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 3178789) (lf 1704016) (lf 3178789) (lf 3178789))) (node (node (lf 999903581552427150) (lf 10470227992) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 97926681079912863791333380) (lf 1080963973643681832) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638241477) (lf 81372987424776) (lf 15638241477) (lf 15638241477)) (node (lf 3473751) (lf 7305793459875714990136) (lf 3473751) (lf 3473751)))) (node (node (node (lf 2617434119) (lf 1080971123154092056) (lf 2617434119) (lf 2617434119)) (node (lf 1433647) (lf 1008893188419354654) (lf 1433647) (lf 1433647)) (node (lf 114912724082829) (lf 123156845821996) (lf 114912724082829) (lf 114912724082829)) (node (lf 62129856946281) (lf 9002839847275296391180) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1171593) (lf 878301994438541356) (lf 1171593) (lf 1171593)) (node (lf 6936804533563976614036) (lf 963882480913006668) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 65426780905495) (lf 7896125296833490157620) (lf 65426780905495) (lf 65426780905495)) (node (lf 16443580601) (lf 114359276273686) (lf 16443580601) (lf 16443580601))) (node (node (lf 118209782145159) (lf 1080973874818842696) (lf 118209782145159) (lf 118209782145159)) (node (lf 1564851) (lf 9371846796239801221150) (lf 1564851) (lf 1564851)) (node (lf 15101321431) (lf 7822338331533634011208) (lf 15101321431) (lf 15101321431)) (node (lf 3391797) (lf 8560036937906308562980) (lf 3391797) (lf 3391797))) (node (node (lf 88255274414894044026257412) (lf 864774695634141208) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 47833655336967) (lf 13690830888) (lf 47833655336967) (lf 47833655336967)) (node (lf 16577798375) (lf 129751499767816) (lf 16577798375) (lf 16577798375)) (node (lf 3539297) (lf 8707908139066776682552) (lf 3539297) (lf 3539297)))) (node (node (node (lf 10268778631) (lf 1597596) (lf 10268778631) (lf 10268778631)) (node (lf 131403384938639) (lf 810742501396086828) (lf 131403384938639) (lf 131403384938639)) (node (lf 1513271052884082760) (lf 7822239238048180518958) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 1085498367919587536) (lf 101164599672846) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 46730922074117) (lf 864790088998453300) (lf 46730922074117) (lf 46730922074117)) (node (lf 11437512781245968695334) (lf 810734797835272222) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 9076798001593970114710) (lf 7379562420672666271798) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 25636626542) (lf 107763280150566) (lf 25636626542) (lf 25636626542))) (node (node (lf 48932092846101) (lf 14227767363) (lf 48932092846101) (lf 48932092846101)) (node (lf 12684992669) (lf 9372026940224896368670) (lf 12684992669) (lf 12684992669)) (node (lf 123709958095064) (lf 9372026963314640552008) (lf 123709958095064) (lf 123709958095064)) (node (lf 3350935) (lf 118758262374436) (lf 3350935) (lf 3350935))) (node (node (lf 100617059360903) (lf 95667712540696) (lf 100617059360903) (lf 100617059360903)) (node (lf 57729796874311) (lf 1080987063388209192) (lf 57729796874311) (lf 57729796874311)) (node (lf 15638241481) (lf 8781397851398063046664) (lf 15638241481) (lf 15638241481)) (node (lf 3457393) (lf 8707836088069808390212) (lf 3457393) (lf 3457393)))))))
set_option maxRecDepth 524288 in
private def p27527 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x13aa3d9c81f0f650f061d483c083f7070c0fd43e18ba20f82105c06f03960c5410547e3812e153a2fac72b0fe217d225ec4bd0a9d13ce1d9807109e60fba322c6050c8a16343fb88190fc545ee2f083ed8766019c1f640098ba6181435b880d102620643bf87e30e6216340048140a2f319d430145d982f60ae42ec476f8b6a12cc34e45d984260bcc3b785d8a2ef008406d51758ac216023bac82b0eea0d5a065c0cb22cd45ce3bf87308b43168432a51718766178421283eca2df072c85144d58d920c72268c4d10a8a13523cec6c909f50f661d883d88e5f0f84065c0cb0e5e1e728b6c559034d45ae2c88654a2d315342a584f485a30bd435b42c785a20b1c1b245d983861762139c27321a9459e2ea83e08d731ae42d45165883a180a890c77f10251e5e40c87e30b191c5e38b87969017200c40b880a8bb3176489050c98c0e19520c6c18d2191458e11a8364a2c3178c86c420983960822857c39304b315a40dd425184b209441b2506f8a96119a27ec3a90b6a12b41e044fb89f6152427e47ef80e642ba394c49d09f117de1d8906e80fb17dc02b87ef00fa1f4c39441938326457e031808c863f17ac03383ee863b0c741af831e8e5f203c397515d8026003c0b0515b801e058a1f4c3b307d10ba603683ec85cb0ba41ad82e4a2b31bf482dd05b0361455e2a891558abe15f2851c0732145454e0a6856709f145460898559099d13ae27583e8a29f163435a87e3103220328a6c36d06e6305a8a5c54322930e343834e9182d23a440be8f1082d305ec0c08e9682cb05a400d8164898f1b0c2635147a28e452477a82191e25452610e821f1dd5451e6ee8dd30436373a8a2cf571df60aec74f51438392011c0f35141a2823a5c78881711d8145068a08e9102f23a228a0c17f02e63afa89fc0ef024544f629c85828a5f1544297857c8c6b008405690788c6318d42c88630a277208c3a9c8010ea517de2e885f683df17340f7513986b20c2e2b181bc860f0c2c1838364a26f0e2418b513581de058a835c58f0b22194a135d06b04d51fc63bf87f0a267171484d513181de04a2897c11f05c503d607a854e841717b41054585876215442a983da8b0716142a18582a25b20d43bec3570f1a1df2895c301225320bc3b3c8150ecd449e2b1857ca24b127c3475123839a08bc014479b80ae1e6a890c2f303f5447e00e85a8a23b176c1f0511b8bd219521f0c3ab07c1446613a865483b700bc0ed48078e861d063fc88068e4b0a841b246598cb21c920edc1c10802083c02a81db0e4f01ec3a088190e4d445e88687a88f370eac1f0807b0f36205c3925115896a444e41087b5902a1ed2888c3b10852010c1ec481d83821f140ef471d903a1c743eb8570a21f0db437843bf87520efa886c8170f35442e0e081daa2130dc437846898d12153a3b7c3390e931d2440b876ea20f03bc09251058ad20e4c3845071871641c287bd0f70ae1440e2ab83c508d144062b286cf0e0d43fe09a81b0a1fb0e1c35c8706a1f70dcc30f86f4a1f315cc87bc39d21eb1f6c3ee8788a1e7158487650f18a1e15b2877c61720c943b61c38708a1d7138c096c71f0e71049e093801302591c4e02683d48e2300343898710a1d3182422343f180e20fc2873c57321cb1bfc871d0590fa91cce40a873287e30ecc27985eb07e143861c8870aa1bf16fc1e950dd8396081a86cc1cb21b1436e0e585ef040d43661868208a1af0d1c37644c7871a1c1225fc4bf098e153a86ac1cb0bc6081a869c55708d9434635386eaa19f0a8418c50cd809a04a2865c36d07391dc62108770a19303bc0b347738ff21dca101c1cb04050fae1d983eaa18f12742a74809883a1d1a38bc717101143162e6804f07ad430e3e98796884320643a043eb89da10841f547478bc242e238dc71b0e8d1f1e3fc87c6a1830ecc1f550b987660fb2857c3b321711cd68578734a17f1f542b950bd8c0e194285dc20b0bd217b438550b98bde0fb285bc5ed041142d60e5820aa16703bc0b050b186fe4142857c82b0fa942b608e810b0051045e0838117005141462ac9050a157155c26650a987660fc2853c7c10ae542960e585ef04151cb6407872c8ec7154c23447238e461d8a851c5ef04111ee641587b88e9f207c3a747c1a0c21f5a3dec7dd0f811c7e38f87bca1431f043ee876aa13f156c84ec37903551f163cb87d30e891e463c888190f89414e2ad9052a137181c316466b8ffe19aa84cc761102a208284bc59b0b421942414c58f0b221942337c81d0c321c743fe866e8fff20a441587fa8e431c843ff5095a0b2206a849c32106c60a02848c1cd039e0d92847c749102e1e3a846d07d073103d607a81ba8ebf207c3af508b876a0edc2a75089892e138a843c3b30bce01c41f650858c320922841c6190de94206150907f845a0dec1b2507da0c21e0a83dc37d022206a283cc1ab034e0df4094507784d60d541805075852e0c02839c119034541c60a581baa0df17241ec4659902e1d2232bc6570b321962836c8350fc30e643c5c7230f151c3e38787e10b1941ae37f88310eb320043ac475590561d52834c0ef0051419e24e84cea0cb19ac831c6f50ffa418640f881ca0bf1e0482ec82b0e69416e419873b8fba1cea82cc82b1051415e1ce9055905220ac3c0505381820dfc0d55051822606a2827c32d073d) (q (ReplayFast.packedGroup 6 0x496e1bf80b7034a040c08791f70a8e01fc014912301be02728c7c48b231d49560599254a4b30cc41cc52578c7e1bfa92ac0a70051494e15082e2a4a3152c236524f88d249362e283d8a4971dec4125249a11a1bca923c6ab025e0c72922c399248741f437a477f8efe115a920c119099d48fe2b0857e85830dc416086f2a47b17241eb523b8bd2081291bc37f246d1ede25080f68e471edc39182c2a473124c2c152378aaa47da91ac34f074948ce24e84f6a46307c417f522f816e0692916c58323e3124c8f845278abe149c2bf522b9dde11b2914c11905c519ae31f866aa44f1d643b45225904a1e9c2b6466b8cd61bfa84bc5e5212d488e2b19070a44344ec122475d852e07c43ae921f8eb209a2896c6b3052e44b290ec383068a0e92902c38f240942662f583e885834264160521ba2ba064a90cc49d0995485e2b09202a42b047c0d452138ef620ca908d14717e1483e2af85250afd44b68968700a41b155485d520b8d661bf2904c2970ee947fe2af91fea40f470c22b52038a62480a902c0d50615480e2a8857ea4030de407481aaa3ff146c2bf51fd905247428fdc5e3040947e63de88328eff1dfc41251f7816e06aa8fac04b03cd47ce09786ab063547c607491ed15d547be2e081e8a3db155484e51eb83d2079c2c7800f21b947a62aa81aaa3cf01c486051e587060d0c1d251e38b82207e02081ea884b109440f4659a37e0adc32c51e1807646fc3e284fca0d301a483451dfa38e0d928bbc06922ee05aa8eec5610e0d476e03690b685a70b4c09343c189660f0213fc06b04fd47663ba874d049116862cd85a0a3af19cc30151d5808e07aa8e9c5cb03d147462ee8602a2cb16fc8b251c58b9a47128e7c5670379473600781ec85bb012c2e582dd03d9472e02483d489e313c485451c98b9a013c1ed45f58ba2101c01785b10be9471e3058238a38b013c1ec45f58bea01ea274c4e909ca153a231c4c50e25109e2df842708c517de02685f688c7012423151c38f4a1e828dbc5bf236d20260398808a37f0adc8df51c180e21d1a211c5b9077d07e62f084228057175c01581f8a37f16dc0ee51bd8cfa109c30151bb888618328dcc5e10c051dc6150831a8cb31dc419c41f984ca01ec32c81f88847108c17451b7883a0f5a8dac24f06c946ce3d6847ea3630a841c4831aa35f150c27c51ad817611aa8d5c14701ed46a603181910119469e2e081eaa34b15242be51a38d4e13428d0c5cd03d9467e33e8602a33b17340f5519b84aa07aa8ccc04103cd45c60339170a32f0c8c0ce512182220df4238c55b035111ae235854708e11f6e0779121226909fe13f87da89830e2c18d44bd898212f28cac5710ef21f5a8c9c2a105bd44962f690dc85530aa4892519186ea0b8288bc7a908fd132626483da88fb1664315406180c2445c23e518f8aa615ea8c6c38d06c9425e84b86d0a3170d740d5413b8bce42a2006c13b001946261c987918ad206f21dec79107792d6e2a98466821b043407b43c18b6a0f0259ecb3d16b604d46854b3d827204dc59e518786b20c828c2c0430b7e0f5a8c1c46d22f3152c2c050bb86f206a2849c385036d421615180f6a0eb0a9c07b4f758aae3dbe266854d08d13bbe2a5857c9d7b01943ee482b9dde3bcc26c8ebc8bef13242fb481f80ce1f4240bc569037d2056222809c90230e248494483a22e120a407c5c507ad200605280288ff30e2c18547eb8aaa0df40d547e98aaa069a3f3c5610aa616023f2c549099d1f7613a87db8bd243723e9c7d31eea0fd47b747d388120ff47b645ef8bde0fba3e8c5e107dd01f6203807c8f9f072c85d478d86e64212231c3b108c517662ee917880ab01542ec41df8382077a0eec1c103b90ef61d483bc87870ea41e141fd864a41d20e1c1c303f907e60e181f887c70eac1f1476d8f1a1db239ec78d0e791dee3ee877a8f4f1f743ed477f8fba1e9a38cc77f0e311cae3bf872a89371f4c24d47158fa61c523d2c8010f491d2e400874a8ec320543b04779903e1de2386c81f0e191e7e415879e8ecb20ac3b2429f8ff20a7a3e6c7f91021110640784408f5b203c3d64777902e1dda006c817001916363f5858c8f971fa42c647c98fce16323d7c7e50b1915063e885408f431f342a0479f8f9215023bdc7cf0a811de63e5854089371ebc24d44418f4211023bbc79f08810d5e3bd83568ebb1de41ab470d8eee0d5a14fc75d053d0036386800c8e2b1c5400647198e3200328c0c5e707d1459e02e9166a2af1554893511d8a36455a18fc3b3063d0ba61d982e883df07240f7406180c24472874c3b521d11c4e1d8871287d701c41f550df8762437a86cc06f21b108e60e68238840b072c1024447876a111a0f6c1c903d907a60e481e883d707240f543d587620f521edc3b107b50fbe1d983ee8557073c15544a7876e129a0f3c1c903cd0f5e1d883d687a70ec41e9431580de0c52279c5eb09e54586037916084e701ac1395101871a4402852c073214943161d890c488c7118c1eb517f86c60d8418c420780521674103517d828600a2890c0cd00510b361668364a1c3019c85bc5e72171428e303862aa1030e248404305860a0d92214c0430852064a40cc56521c11cc689087308fef0194046431583960c5485b47f183960d1c851430f83960c3c2f682048c6b156c31a44eb8bd6) (ReplayFast.packedGroup 6 0x37c41088e3ea7430cb41cd4a0d941a0cdc1968bbc941b283419589e8900f201c34e50778ad2441498281bb037a18dc355812f018a41da9cfc36d0de54e76367870aa737195c7aa53998a5a05340ce53978d4e0464172532d86f64cb416f53958c0210da40bd1050c8e205a9c9c1d105c11e461c985690f214e461b0825c84cf031413342fb85f63c228f9c6fd23e606c20e7c1cf26c509de1c88569220a09dc0de52518a864942035c06b21b94e3e118836483c70dec0f186a505c10bde17b8268a71b0d7c1ac82e2a717206c41387e1a6361f829b3c60126cd45f60a4917ca7131aac37453878c32089412253858d564c129c1c1e327031a94172537f82861eda9bed05f03614dee290849d22a14de683086f481b317fc35286ea81af036406b537783c204541724edf9f4e3b7c1788fd6a57b046c95e537583a20b7a9b9c56920e14dc6084811b00514dbe1e2846aa25f0df489747cf82ce06ea3c8c7cf00d61e428b5c58f22d54db62f4936b80de437206bc0d700511c5e082802881eb06ec07a816680fb0a9434740398e2e00e2016c02d02f6087c03e536985c20b8c02581ea98af186462b53678a7a1baa40cc6c110314d968a38beea6c70a8c014492b92560cac46853618d4a1b9a99ec557078a4cf4265535f808e469a9aec06b04114d6e1d883b3085d4d6699682e6a36b4bb487f42c586f60b148da53578042059a9aac6171ea54d4e0328202a6a3026411c534fa60a4bd4882534d878a14d4268534b858a0d92401c8030d394d262b483930e154d1e08f81ac8c9f193c2d453218ab24c829a2c23123754cde2999336a53b14d494e534387160d92937c75324dd4d06097819ca337011c8cd521586fa485299fc13f03614cf62a68466a677185c37a53398232134299bc3c509a14cd61968f1aa6670cdc1cf53318b521af41008318a65f18647a9532d86c60972363c2c904b91af635e86c70b51130615084c0a57f0df40d440cb86da491202dc05d019500ae02d802a8c6b004431a45f58d4e17d295bc5c9257d4ac61b892b0a37b127495b51658b7e46f202bc21d00ad126e1d7849a853f071c14f4441875a11023bbc3ad0eed108e01d8422878317848b2403980720f02278c5e709e149b61b9926ca3ef0dfc8fb52158ab24852275c3b309d54cae1c2830aa6534234884519d86f24142264c5c909914616027919c885710ac8c245ef80e617ba0f7c04f03dd4c9682e905926494c9e1c292c2a64b1bf40d886ab025e13e2991c4790ae54c860d481ab012a42b22fac2a1023e17d298fc827263b1e2c86551498ac2452295fc3d30ab64afa98dd05d20b206c417a86fca63302dc8ec531781724a9298ac6c306354c4e3259104a1d743ac0d842f7a0b21bec17b8774a6230cac1cf530f86fa4142986c13703614c2e2858574a61315c4871d0e30df94c1e2819088a60b15a41c98706a4831a9c920530382960e2c18b53018d821ba297fc55b03551ae635f86b8902f0e4c2b491050e0e192435c44658726205a176c225072e0d5c176826688c31184232854e8b6300bc2d8807c8993013426452fd885645ea973c06301de062c0b345b98ce24b9a1dfc5b900760efa885c03b0b72442a88fc01f223d0efe1df87c5221516be2d783bea14f429c37a52fb86820d340b2425b808e096a97cc67125f11dbe06d80ec8e2f1c5c3b752f98bd209d486452f78cf6178c972425b8b8e096c0f551b98cf616ec8dc52f58bca1952979c60325e3166431647278b7200ec393910aa5df003c06d52eda0be0e6a86dc07321b54bae3c18396a5d31d4c3c352e78bce4322972c5bb0c054b8e36084f4a5630404958447d8b7611f430145f586820b8a02bc0570be91cbe02e872ea27f013489f442d885a180a319c5990c654b8633c860285ab172c16a52df903a0efa96ec61718414b6e08f811306a10b5616a81e88c47188c31385a8a5b317142e184caa5af159c364815d09f14b5617e92d387361d9c3c252d18c12153a967c5590136153a8d1c12123454b3624283c908714b2e0ab815b00514b261c5856702ba06ea963c38b029606da962c567029a06e2961c567029a06ea960c38b02b206da95fc5c90bee0f6495ec0bf03594aee2a6854b09f14ae60d9824d8e6a15c2123c24d06a6091a95bc52125394ad67fc8e3107f64042959c54b08da11a4026924ca5631a6c37b9113255d139e273854ea55f125c28384b8a55b0444172526f86d649ba955cded1f02085c7b052a987224a9e36085650e0d4a96089916ca3b30df48ec52a38b921b92950d22521f54a663259298a53f492c37a529d8226133294dc15103414a661c88708a52f155483d5295a0aa1bf2949c0b9034d4a4629d9238a51f0e1c944528d8bda0812945c34f24e54a261ba834907494a1e11281f104d1498e9318820a50b122c2c15283870e0e928ecc11103491a2e11291d881e303c434584a6a5030dd41d25129a2521c023a6c7750e9a091293fc34b074949f62e381e8a4f71b0c383527983e2099a93bc379243947fe2a891fea4eb03e40d2527386f20e92390c2251036208c3aa87530e4209a412282110cd149c605c909ea4df0894124526d8c3e1bda3a8c7610ea149ae34d82c0a4d314ec2c152678abe1602932c5312471498e3da84b8a26f07fc89b526186e21a6c379525fa3f2138a92ec63f21dd))) (q (q (ReplayFast.packedGroup 6 0x1f6a872d0e50ae152662df841d07b1525ea3b8f671c2f385c2058e34a92b0dcc379549382a61e72a47d0fb1505256ea47895b0a0625529bcc36d26f14e5e1a69396a923006400780c2a91f14242878998840f072c10351ab820a46aaa46c06f226942fe99290bea917308c9dc8c3a9f9701241eb4e079c0a0fe47034fc19f820fec7e55359a6b20f52a3cd4771c2e51e471a54898a9a151c26750e3a1c615caa43c35f06b20b82a42c1110345520e22a8e4ea90314f421b547f88660ec41e385a8a68f0df49a3410d89420432a3ec4131fed47168e2825508d551ee9b881a8a8ef51dc7fe83fb202d51e61fc8e22a8ef101c2098feca35712948d55475a18a0f4c38985c905c951ce2de85c105c151c6a3783d4942f51c450b850b1a9d51c6288850314314d660279358a8df0df408d8049034951b609285caa8d70d340d1546986fa073c17182e103924dc2a33c55b08cd51961b6839aa7a704bc12640579bb23ce479680571de14d2e5e4933f1769207e05a8028821b0a8c08645c78b8e207a8d5c2a3235518ce2c78632a31b4f4c7754fa99e0a3d241088ef69f1f4d241c984f303753dee1ac870a8e2f011438b4f67a01e40942038e2e9ebf17141e94f5d86460e6a7adc11500a1093612681b0859f0b3c9a54deb854246326f2cdeb1eba3d6c108821d1bc93d766f5821f042a37927adcde7042e3d6a6f5cdeb1eba083410c8de49ebb3e3c1078e0a9bd73d9c7af82131bd537a67bd8de9042208746fc4de99bd2085c7ae4f7b9ef638d41078fa8a6b30dec024804d26b1518e1be9363a1224d8c1b253db86da4f6c9cf52ff81724bfaa30d06121f5517e2b987350365517697681b2a8b7151407b535780324d5aa2cc55923ed503600d800f02551a7e34f940ca8af0d6438354558c7e4a1aa29d18524fa450c23554518a6e045c0d1544f97fe0cd4523544da4ae425499d544ba12a1bd2a24c2972859511e8a191f503491d463a882bca88b33ac62f81d317dd46f62ac91bca88715640d5544184a20d928efc021054e477a65eccbd177a2ec41928bcaa87f156426653cf817a1a3608781a486270e4c9d492a702cd0946189868c831b4c141bc93cf072615a40dd831127864624882868d06ca026412881a5254e0632a1ec2ab06c91a36079868d055502fe2ad810f017d50ee836920aa8730db4192908d24c148a63539228a25b08948965437827e44aaa1ac75f05794c0e0e98efa847b0dbc11e82b7055e4c0a3aec2250eb902fe05f81a6a8670db437a5431889e3592a17c101255d50b6112836f0e1950ae83086f11b2b1d3c38682b30489315e6ca861718ad36566ca8c70a8532ef499f8bfaa84f0c9497652d3864a4b4aa12c3d100a1505e3609416a8470ddc90e542186520c02894c297057d0c0e8948302a5ab0a5c19292d4a83f1a6c08082c0a83b0dc499d541b9b4e329c31f8da4a83304e489554178a3e1ca29cec38d27394f161ad831a84fb417c99f409984fa0262896c63f225944ae359912b24154c0e3be93c480d74b1c0a5806b26055056136917ea8271b240a984d521b64f329b7c48526dd504634886e8a5a74b4c0fe540f8cea44128d0d28d24761c2a682d0590d561bf2665c04f234132f66658cbd06623412665c3270656332aa06c6a30b514f4e9e98f12a817152c2345409876e0ec426554078a9606f2327c36b04891936326864e84930dac1245405801e0492a01c2e300960b82855c3d1024242aa9ffc37d27fd500629e84388083172c02082dea7ff04448ea91d8941b28346828a1b065e2f2a9fec549037d365630f8d94a7f708cc0568814a5e716ec97953f98a3a12749fbc3c5215544de0ac91368b87170c31653f5a0da1bfa2e5c2df0b9607aa9cac53d27291c063598700a6630a8435286a126614fce24e851d0aae0f1426553f182b2055401451c78aae419a17cc6fd05f206c2023c045008e0b92863c557218d026604c91c6a57b156c1be92bca7df0dac1ce53ed8e721ccc0c2415d871605729f5c6b32416141c24b813924bd44be353912ea7cb1a9c2ac93e4a3ab172c8ea82dea7271a449c951f3a0ba41648f9527b871a49ea2e5c2df0b960b8a9f4c37304924f9e89d86f6a6870a849a1422385c20d940e88223048943ae28390eaa7cb047c83343578e760d5a9f1c03f02490bde3aa82f6a7c3089412150678a3e419a9efc567037d4f7629e86010ddd4f6e83e839c9bf70e140de4df38aae119a035c06b063537966f98de5043637ea9ecd3c9224a0c6a9dbd3b71ba63bf410b8f12a7af068c0cc852d02d54f560978184a7a7084477e53d1829e44da328c59d0b4619429e7c38507494f1e1af83a489474f1c39c407d89461aec350807ca1d7125c875505ba0b61bfa179cf0905e63c6a9e6c52d09f54f2e1fc8e20a7930a8418b53c78e66061a9e2c8270ded4f0e0dd806903794f061bd811b017a06929dfc81b20b2482a9d1d3a31c0501ae2f6806aa77b20b490553bb894e153a9dcd20b027e416a6e8cdd10432084c7744dd19ba2373e1068dcea76f4edc10a82131bb94ede781821f1ba10b261648364a76b3e4c70182191ec54ece10d8ee8a7630a843618318a75f018c0b353ada4764a3438253ab80ca08229d4c6c326094e9e2568fc6a113141c844415d8d92057418d53478ab24d1a9d2d28d214a080c03784faa747) (ReplayFast.packedGroup 6 0x1b5c36986d90bfa16fc19d85ff180e177c1988e5f9fba37de1fb84111bed381636986d90bfe177c7e783ed1c1d37de70883ed1fa1301e6038d5306623f1a6d7c4551c223f5c0738e6098e33f8c7ed8fc50812104422a8fd51c1e039c72f4c078d36400c7e2850506620c9c6ac86c91a0d291e67883bb19c517be1ac835b09e617bc18b47739c0a12b47074653841a37da19dc33b0b7e16ec2fe85c10bfe1b6436985df0dae301c3298daf09521dcc638922d1d6e42fc2898a46a17f3f747bf820d1f5e01947b6c28721b93ade14580eb00fe0a1c072912508d6315c2878fdd1efe08347d74c718dae1b4c36c85ff0b8217f42dd85bf0676301c3298daf0ee603ac1458c4d0c3e3adc6b247739dca0a2c3b9922d18ae143c85f477385163b9425492710ee63df46be8c710a26291c0d094af09e633e47b681d31be13df62878ad89b5f194c603833b0b7e16ec2fe85c10bfe1b6436986d70d563df4772828b2322319c6b987731b5e142428a8dab147e1b040d093271b6204bc8ac8b76a3233b94145828717ce52ac85fcd650c3e3132825c4731be61024a185027a942387a6bfcd7f0d8235e27b6c411080a3efc10c8f6c9fb33f646f8820d1c213f669da8e1f0bde0fdc7164f7d8ca6301c2df85bb0bfa17042ff85970b2a1b6436986d7204e03ac7be8fd90b0636ba813c653180e0cec2df85bb0bfa17042ff85970b2a1b6436986d71efa3f646b98a3f0a2a3f7419783351a5233c415091909fb3134401f808d00360394a57812306f2510a7bec0eb00fe0a2c06f80e508d6319c26881170a9a02741b0835d074915362a685470995319e633861f1b19194e603833b0b7e16ec2fe85c10bfe1b6436986d70ca53dc61d2921d070e1b425f0d2352095194e1458653295e2f84a5890bf1fb2409c5138f7d1ee210446f650bf99ae281403c90bf1c75409e7ec81d313f53f6685f83351fb12f86a578287051603ac2c18be11fca48648138335146227ec51381d308ea3bc2813cce319ae281423a8515204d4866a278cf897c301fc90c46538ca62f84a58c1a1062a5016a028ded1c1a08346fe5405a80a08641098f60a80b3da41078f908ca72f9c3b98653148e501407590bea80b11ac07290bf9bbe060478a4a47947e291c2878a26980f0cec2df85bb0b821b64a028c07217e2f847214eb781ca11aa603d4051d6e0cec2df85bb0b8217fc2d586d90da61b5c30c8c069f7b00ec10694b11f7a1d1425690c3078552c60ef820d056e3ef228cd49f1f4208347e843bd877a1462603c44905161dcc5f38c5f050e301c23d94ab01d6529a603cc07188e140c6244c07980e1b249d28c2503e23c22a56c5570995207601d84ad056e2072a55d4ab082252867b982191f8d5016a509404a957387c6f88e1107ee083471690db1c05528630c86172941529e7788ffb206a529401d84ad103b20741e154a59de240d415b8fd6a9430a2c62854058b763d4a90cd12523c33f947c3820d1f7142fe7c382191fc941362f786c922dd3ade19d85c10db21b5c75b8ee59fba3dfc10c8e3a9d6f3dfc7ee820d1f5e019414391248ca7194c601ce3b17c30394075846a93c73dfc10c8fdc8ca73df410c8fd8867716fc2dd85fd0b8217fc2c886d90da6177c36b865306761dce24594a48967006ca02433b8dae177c36986d90b2217fc2e085fd0b7616fc32983950b56278c19d8be10c3212cc3b9850f05162e1a3b9c39517c21864259828b170e2e34284855724322e3a19dc4492006410419d8b9889670a2c5c8433b8952400c34d84b31fba3dfc2248395007607743a187450ee6430c211833b02da3adc5f48e3b007e023400d927102492fa61fd8175203613cc77049e38dae177c36986d90b2217fc2e085fd0b7616fc3298bdb17fe278c5f38bf920821a6ca578bb297cf155c265854d1be603a42374b999efe41047ee803b237e1f163e283c293c7143c2848bf929422ff2329c6531732278c5f38bdb17f22ffc23a8be90a2a14244f58bfd264e1b0424e8b0b217e300a5f4cbe713c640f430f828b17252f9e4f18617207a185c1ca8be1a0963f947c39009056e00ec8f083f7237e40843a184f30ee63b940bc833a93c72e645e88be717ca2f8423d904d0a2a14244f18be3264e1b0424e8b0517d242fe85f84caa09b2f9c81e861905162e225cccb990d364134a578ba8a09b413430b9235a07a12b48044bad877652aa5cccb99175a41365ed8bff0776143c8014bad8c2e412a5cccbd117ca143c8204653a95a528ca5894a7175a2ea45f38be10d36412c30c8b8906ee0a0c91a8b99070e2fa4329863f20992eb693494a3294e52cc5fc8bad0c2e3f947c382b7209552ce1dd94ab23e152c65ed935517a152b6a568bdb17a2185c81e90091fca3e1c8f0904aa95f0dd4a4383a4a95b528c5ef94ad26aa2fe2a56c3bb2006144c4f594ab8c2e4022a54c9eb17f214342a884cb093a2ff2a53d4872511528e2a894a2a17f150c85f54a58aa641bc2bd54a3899615242bf54a18aae4862a4fcf7907ee3dca994c3690c324ca2a4ec1350499526e1a793dca8330a5ca0c53b186da186492193ee8bc317841f45263a4c21a6c93151cd840a080c2c791cca6ff0d049d8529d8ab24a722d8c21d0b614a7e083937e8beb0df42fa44f180e213c23adc02f1de10bb63ad82ec8fb70db494f406980d2)) (q (ReplayFast.packedGroup 6 0xefc30c813d201a3dcc6ad820d1f3609cc0728ebd062a4eac7418e6520163b5c3648059006a10940ef8ff50e7e13642ea910d07c504f627e83bf0c32185c19d800d0b7e17042ff85ab0db21b4c2ef86d708120fdca5384230d924eac28c8fbd1ec613cc03380e703f242dc09e8e591cfa3b2c02f8f89006e0bc413285d70786423c0e1442387ee16ac2128e61103a408a1dfc00d0b7e16ec2e086d90bbe40248f083f700ca082481086c908490cee4f1800c83eb37447758efd041e374a0ebc5ff22f504f67b98f8b095a3dfa048c3930375003627e833b0b7e16ec2e085ff0b561b6436986d70f8e34bc0068091174e2fe41958cb68123003436986d90bfe17042dd85bf067613f4697836d0b561aac09e833101223f1c7f48fe51ed60ea434a86170c22070492c84230f021e3c82c870f0c761bea09ecbb7064a3f1c7f28f6b0c2e18641df4091801a13f42ef86d30db217fc2e085bb0b7e0cec69785ab06623f1c7f48fe51ed60ea434a86170c220704211878f221a1c3c09e8f9303ea024426b8be0827b4d748b7928d1cfe3f4413a91671fcd024610785db1c2210947e8400d89fa1b5c36986d90bfe17042dd85bf06761f1c69786c319a200345ee83311fba3f9450286171aea2f9c6b3400d8d561b4c36c85ab0bfe17042dd85bf09fa1b5c19d87c71a5e1b24668836d001a2f5c4ab8959066249647e38fe91fca3dac3c086950c2e184482c84230df61e3c31d870e801b1b5c36986d90bfe17042dd85bf067613f43e38d2f0d560034668836d0dfa20b4419883520c21e9c3c59261267649645ea8bd10a9a528c2ab8df317b2132c239930b0a9241c44f0400d8d8613f436b86d30db217fc2e085bb0b7e0cec3e38d2f0d5600342f78cd8801b17fc36182eb0da61b642e085bb0b7e0cec27e8d2f06da1aac2f78bdd17c2258c4b08b5f06620e7c7e38fe91fca3dac3c087830c2e075c159905d08461c340d881b30f1e024409e800c98071a6c9ed47c79a5e0ab42d587c717f2300c6038337140e0a84170837d1375301e3558bb70d8617bc5ee4c0386560cb44f04bf99f8e3f947b586170c3200ec96f47c7a55a4e5c3e38a6d15aa0cac5028fdc8f8f1f1c30c8a85156e0a840f14be197c21b243618d7a97c3342c3608d0e9733140c2b847c797c22b523cad3b1189117be94a90ca89fb0cec2fe85c10bfe1b6436984fd0f2a17bc5ed8d37066e289c9568ad88bdf16fc79587950db2170436985ff0b7e1f1c5cc85ef08120fdc20884ad17f238ac6f78fd9041a1b248b78e0097f32fe403280671f3e08347bb4bf98e8e03ac80945ef89fa1b4c36c85c10dae177c2ff879517322fe436482a105c217bc80d8ee517ff0fd4075902897f33dfc772820d27563eba5dfc553247d2e662fe8bf0948f406c279916f1dc20bc47d747c789fa16fc2fe85c10da61b5c5cc840907ee10445238bf9272e1f1a523c6d70da61b642ff85c10bfa16fc19d84fd0f2a291c1958bff1a524e5c5df4bff8da61b642ff85c109fa1b2415082e10bde40540758e2c97331b4c36c85c10bfa13f45cc92ad272e2bba5ccc6d70da61b642ff85c10bfa16ec2df833b09fa1e5452385ab17fe2efc36482a103c62e6419b89fb1cc240f41208ee501ca39aa5cccb93207a187c5cc4bff86560cb44f54bbf977e0cdc5074a47a90e2f346a993972346287403c832f1a0e1b246ac850d1c760234031806527911e564f186d30db216fc36b85ff0bfa3f743ca8d73140b4e9c7f449e38db217fc2df86d71bed1f1e4f594a90a2a2ffa3cac6d70b7e13f48d186d30db21704172811f272e17fc2fe8fdd1f8e2b641fb84111fa23844033808c8a2f41b437e44fd8dae1b4c2fe85bf067613f46668bb30a2e1e542688337140a044c55847958dae1b4c2df85170a9a17f42ff84fd19ae1b642dd8fdd1f8e10242088fe51fae36bc70880e719c61dce2ab846e8a2f17f427e8bb30676333436b86d90bfe17042dd85bf19e2145c3b993a71fb91dce6788cd7065632fc3648cf50a0a400c4f18c03148d145e2fe85ff09fa335c5d9833b199a1b5c3698517065632fc3648eb719e9145e2fe85ff09fa301c66b44fd8dae1b4c36c85ff0b8217f42dd85bf06761dcc5ed8d37066213f46b9869b1fd113f61988fe90a9a12a41988fdd1ab635f48258f6b03ae13f43ca87c718e21aac6bf90e30a2d31c62688c710a16289c0898ad89afb0cc47f24c71a94635f23b9c6d70da61b642fe85bb0b7e0cec3b98e051f9e31c436c85c10b7e1b5c2ff8d5b0bbe397c36b85fd06760c9c15b8d070d9239826adcfc7056e3dca638cc71064e341c3648d5920821424a518d5a98e315347ee8c711f8a350420885571be6383c073846e9f9f1b5c36c85ff0b7e38141988df79fba177c6fb4e058dae16fc36c85ff0bfa0cec2ef8bcd1c0a3f545df83251f9d3f5636b86d90bfe16fc2ef86c91cc20adc7e7cfdd1bef37dc7e34e618b7e17047bf8f73293e10442128df09c0b17f419d8bcd0dae16fc36984d1180e0ccc4f5811314f1301e2df86d90da638123b9c6d70da61b642fe85bf06761dcc5e68bf90d36301c5df83251c0b3f1436b86d91fba0fdc2088e04980f1b2475b8bfc8ee71b5c36986d90bfe17f42df833b0bbe301c7308d530d361dcc1938d070d92356475bc50520811dce7ee83f708223f3c1f687729cc3) (ReplayFast.packedGroup 6 0x4ab43c7d31903d51d6e2da881b104e1e2c1cd87490656235c82c83b3076e4c6c37e86ab09ea454c2a1907b10c91d2682c905d0766524c2da834d10de24c408886fd27321aac44b84fb025e06c2276c55509d91d0e829862c8e831d044bd861f11ed1d0630b861911cd1cfe2c1848f0e3707044a846fb870a473a274c113287d070627480eb03810c262aa857e83830c240e083b307ee102479641c187660ec418481c11e3d1a061c792c28cfb150c0d4430989d20ecc1d883090cfa3fb480b80eb0816403a184c0170b2a0c240f583f30b3a0a3c301430987663cbc27483b1061219f6075867c86130fcc2ce85950c060c2414788ec86130fcc2ca859d0c0613a407584e9003e0ec4340828901be039433a867b21aa1bec12083088df739a41fa8e628d030ecc1d887d31de119f633e8ff707f2409233ec3ff07ea3ff233cc135027222ba339d477080a106c2088fee8b830fdc2018e188b6b15942e044e989d216d420283f70762375232cc40f1c4916d627485b507660ec42088f1c8b6b0ecc6eb44e987660ec47908f2f07f6376a21ac3b30762180429e808b0869137e1c781bc89b3254426c83b31e6e18ec1fb84e91e8d0e9e00f8017011903861d98f3709b20fcc2ce8595074e007c00b83fb07ee3cfc7a38de3002a1b743718f591eae3c6c2da868306764b8404681931eaa3d4c070816d1d9239e402c82f509be002231dc3b307623cac1fa8f368c23104c9e545ff88120fdc71045db838a071c38644e989d23cfa2ebc48f0b0517061d983b725c516ee2ab94088a3311cc1d883b3011610c2229c4531e4913f627e89990a22022c42d44fd8a06142c045885689e725ac23c898e89db158484544e98aee15e484544d987623caa184cfab20723a1413288fa860b0c2418244af820229ca213c373210510962128e93095a3a72212c4b1095e3ca2211c4791ab90fbe29b84d087db431405d918487c711d423d8d8687c30d0486843dd8c024d6a1e1cd710c7e35ba19dc5dd23ad0ce6077818f02cd0bc627691e685731b1427a405d80ba0f8211ac57909d107ee23c8617214d07e61bc81a480730ae401c41d7a746087410b8ee8833f18fc873418186e61864853400d801a177c301417587264a2209ec3870e0d017e2b18385037500be1bd907f271e195200ac3f300761b4c2ef86d70c0600bc00b800f002a017c0268043027a413486e820902d21af433c8673046a46ec306948921bd04f636b8073005e017c02680430da61b64027800f0bbe01948b2813d05ca0fcc0b483dd09e60fbc0cf86c913b62774a528a47082e391c15b8df082d305a40ba901b080240a20bac405082e40520b4ce3b1c660ff4716413d82d238ec0bf8dc880cb4ed41098dce80bf00bc00785df07e61b5c02f90b9027a40547fa84092035017e01d85df07e6467a017c03b0bbe0fcc30186d700ca00bc33e805f1c3e38ec2048e3280bf017c20b84111ff5017e801840d205100be36b85df0da600ec039806506760fcc30183d907ae155c02f8e3b2082406c40484f31f5e3b84109817505e219ec0fd847303f2075c7bf802f0cb1017e1f9803b0dae177c03980650676017c20b818103f700ec1ec83d70aae177c30180730db21b4c8b2867b202a40d40fc84f31012075c76f8fa70eb63bc4109865880bf00ec1ec83d70aae177c30180730da6391c716880909e6380c6e6817900be0bc48b291b90cea07e472281d70bae37c415b820d06721d240fd433b87e6180c19d83d707860ff420291651c650f0e71d8401091a40a219dc33b1c760fec801433b87ee101470f40658dae019419d8f4707ee3caa09ec13d20060fd4814413d87ba0ff409e43bf817211aa19dc5df07e60fb479b40658076177c1f9860307b20f5c2ab833b01ca123414780650cf607e2032c6d3204600ec2ef860307ae12341ec83b100e6478c1df83c3041a01947d043c3856e16dc73380350aae12a48df87430e821a7434083c3272e023400e911f0c46110c23643c391762e04311824120410efe97e8f7886770cec1df83fd084e3cfa1dfc6d71e8d0cee1f9803b07ae11242ef86030cba01cc36986d70676410473585d90cf640fc81e86050b660efc31087f50e360f0c7bf828f23c50f0e01a82b703bd0efe11d824123c63dfa19dc3f307fa00ec1eb85df0c06123479f406580ca0a2489241f98076177c23690990e8e110c35d911e83af09548c241c384aa4d7a039c6d91e3500ee2df800d006200ec03981c301d604f20e1c40903830ff47fa413d9ff60fdc80a40738bbe00c42ff83ec807700c40eb803b0dae406a01dc6d70b7e00340188bff200500c62df86d70076400c36b803b1c761b5c36c85ff001a00ec7ee80730b821b4c01883fb1efe2fa4820865905d6291a01dc073001a13f42df85bb0b8217fc2d586d90da600ec7218411201100ee01d840508223f1c0c08ff5201a3dcc279802f1dae196417582f122de3e6a01dc6190c2e37c47238e1f095a442c01d87c480e700342df85c10bfe1b642ef86d7067604f48138ee508220fdc7ec8df10d9208349da8e2d00e6082209ec6d70da616ec2df813d20060ea419d84fd0b8216ac2ef8f7f208240f40e0820d00760adc30b86110c323ebc0ef8ebd27561cfc3a2903f0d92430c21283c320361a4c2ea870e827b0cec27e85bf0b8216ac36c86d30bbe)))) (q (q (q (ReplayFast.packedGroup 6 0x5841c985690182009c00f87ce82c3007c060802703da05841d984fc83db09f40f680c101220e34953844c89ff4bb4986444d889a22c4449837110ca07ec27f88a2889b21fc226836d06e22402226c4ff09e611340fd88da89ff0ed41d880b90ab611bc234860f08e6429a1dbcf1f1e5a0fe479c427d818207b4013801f0ade0d040b083b304fa007c060802702c20ecc33c801f0182009c0b08ec884fb212441d8845107a216c13e931087670ecc1db84fe8adf03040f680910766009c00f83b70ade0e340b088410b6a214c27fc5650d8213fa2dac01f0182009c0b085b5266a225a2dac0910b7616d449745bb826a0cb476745b586da43dc9ed81fb0a02144428586910b6a25dc2dd899890830ec442f884906da21c49ed93b103f611cc3488841109a521c12b91ac90a7226c4a4891d0a16527233cc679125204dc44b456f8182009c00f92a702c620ac27ec1ed114e214c27e905f10ed13f64a0904f1245113642f88b10ade269a0f6c287070e13f404880c1070e4a9c013801f02c611342d1859d0caa1c1443990b511e2005c2d382ab024623dc4338377074607b2439c027003e058c44f883a83db005c2ca81ed22821b5c8c68efb065e21ca47bc5a3004a0d94145823891e3168c01385a7004a0de414383a505160d2c46fc2392879227e42d8845027e3b2243bd0ff261a24a2439c8fd117e074c46f487186da43e2226c5a30b3a1b0c263834522320c72060c44d018103861d880e11e55113644f80910a7a168c2ce859507660ec4315844d10e2180c14587411e663c947a483f910e521c6445887110ee22be1b681fa889b024444f85a30b2a18ac29e85370a0222bc473844d11da0ec449a8945175a24e2476c36d21ed11362d185950c560ec44d3899f12be25ec24b83bb08ea4a848ca8f2511ee113405b8e4c91cf0e1c945489f8122227c43f48c9880e385221ac6d72609024621a8090915f14b42da4435886a0ec479589510c760382048c8af004e007c473927b02ce232404888a691cf15a445388c9930a214c464850b049915be285856f2619236e4bb884d11a3142c09b824c9193261409b8852917b43d41cd473587264a9a2b7c7350add22ee3538537267106262898079031122be9538393115d20264048fc11c1522be1d98027003e0edc88085650d82058427f48ab817211a244fc5a30b2a0ed41d8855b017211bc8fb862c910f02e49a34885884a3a5a3a4c3750e91220e1c992c290db156c949445da676185c41187a508b920ae150838d26292026703840708263efa3fac3fb1bb9172e1af828b0b951f4e1b692488f8b022c0d1474985420cf4171474385420cf41c183168e370e1493f44fd86964a02070c3b31e6e03841fc8f4c877b378c1078f08818303044a083bd0e7e26221dec743077a0e1c945834f074a0ddc27e45198cee441227ec595002e0ab40f68efb10ce074c43543bd8e361d0c1b883bd0a3215cc3eb906124c21bcc44186910b76526c43b933b11150ef62ca80170e860ab438d81ed069e0ecc2d383b1076e4a7435487c5077a235c4d1869b0a063c644d58327292624c21dec743069e165400b82ad0e3607b42d383b707624a7435487c529360dc43a484fd0d360ef4464899f1dd6074c0fd88f120a625c227ec71b0e860edc1d8929d06e21bcc41287a709fa4c9c45343bd8b2a005c15681ed06e205b40e083b307620adc34c869b1dda23244cf88ab064e07ec49283bd029620aa3e2cf451e220adc77947498e9213f43ea87d720ba416483081b10dfa498426d89988e930ecc3a4878fa0ba41640d886fd025e1aac27d4749903649844c04743838225440608941069e1d0c39f89130fa6221a3a1c4350b4616541da83b10e9211cc279887f0e86519a3a4c34f086a16742ca801f002e1e3c0458287290a43743a4478f91160604145886a8e9307b40fa88bc89d30dd41a5928281831e3c1b6873f03820ed41d883b709d2244c482874910da4a7427e87d720c21bd430787c5122e07ec30c890911b6156c060846e8f8b13a40e08435120913a6274880906da1fd492c886689d31cfc0e083b1076e25743a4887309d21f144aa886f8fae215e830926090130db43c787f510121d241d883b7253a207446492610f8213f240ec331073d202639f891324b223423fac78f0e7e07041d883b70f06418443f87f512ba244c94e926113351fd643f87890f4e1e0c8308749076e4e7c348915109fb1f141d983b10ae215cc23984fd08611e3e3a4873f07621e3c443888521961e0c3c490610f4e4e7c2b886910a064ce444144fd89fa256a3c7c34d27b61a4400b92ad0b2a1e3a3e9c73f03821f1c4ae47c592b615c23adc38d26fd1d261b6875b073a0ecca4981c1123e0edc1d8886f253a24943c087830e92418493088fc8eb70ecca4985b506da07042ca801707620edc3e9875b12ca223494e88d713460cac1cd878320c24e7c930869112360d343e247d386da1cfc0e083b1076e2574443929d1256266c1cd878320c24984489834d0f8f022ca42475b8eb61f1c192832b11791f1e1b681c107660ed41d883b70736032c3c087890c1e417482c87a70dfa15cc355847309ea454c27d8543025e119c0d884f3086a227a3adc36d069a1d6c9cf86910f8e0e6c3c0905927121bf23e3c36d0eb64e7c348832b069a165400b88670f8b) (ReplayFast.packedGroup 6 0x16942cb90530c5525460e58f088b1b1a6434a858c8dc3090447542e785ce1b8416f4949891624a24a2c12f11b524b6249917485e70bcc7ac48dd925a2372291c5230b05250614b941e92731b6c98249358a2215c2497c37303f523d609a8ec891cb24bc47a861711c914be247852e92631bfc3308572925f187c30c8978925b186449642b79d4a3ae415b8ea0925714e41ec49298aa648aa0ebc1d727463c0c1078ef4924b03ac9344923a68206c248fc6b311f92476930907d00c915ee2a885310af5246e09b888a922f245c48d8ead081a3a9a48dc3fb08023aa248bcdc31b820fd46e244d582a61352489c5390bad242638692ea920b1594a0b49018a4a48e247cc26511f123f614b942091f728ec23c8a2a91ef04dc5fe45ff8ce6525c2ff88f18b82384a46dd2ed0361235e45d90c5272d22e600c800f11710b8e150833f05c5234e2b18844919b0e3c06a81b6918b187c45148bf8a7621da45cc5630e8203440dc48b7819a005a433c3790aaa47a443381a8916306f49e186bc915712940ab84f88d9b008400d883a8d971b3436585a8914f142c2b8486780be219c99548a386da490c1ce489f869a067244dc5610279225e68287809127133c89f84ca911b1594381488ba7da06c243fc555241d21de2aa923e90e704dc87540898ac2195a041c089010600a2435c6c902a64f32433c095008a005a432c1bd10bf0d640d545c7a30a171c235485b8d864522344c06d218112fe34484bf0d51214e23581ef1de1213636190d69093157c24e82b8908b154c24585808fcb480c29887e4908305140a783dc802f005c834483d802e51ea41dc01728d1073e00b81ce903f005ca284817802e4d8a400c01728c51c5e00b87168f9f005c9b8469f802e1a7a3b9c01727e11d0600b917c8e7f005c998464d802e193206bc01701ad1cbe00b88168d7b005c99046b9802e1ae233cc0170d79194600b92ca822f005c08b4623802e188a31dc017215918be00b92548bbf005c92d4069802e01a22e5c017224516a600b85a88053005c01444838aca1b04381405d87fe120c02e45bb892e498a2d3c04307a9168e892831b0405167640d882520b21e9c37f86630ae51656192839a89e713cc96e8c1a89e7187c30c8ce289b30cb48da44af86e62c62226cda3194a18fc6d0442d8786324a211c33309fd0f8e1b1835d05bd00c62ef80310c050f7600b80a9103d0ef600b80b110010ed62578a6687670ecc1da8bf70a162fd21dac5110a0e2fea1d9c9e513d2140c4f341ed942e07b2000c72f00021e6a1d8c01322b50c5e1f184231ac9081e2248475084635ba0f6cd511aae141c50d4125867e46c2070c0d5258d01961b48333073500ae2b384de802f00ac00b8065131103062b0870280cb1cfc29c84d8802f005c4a88065263a1f7a032c0c100ca21fa060c5730ae211cc1ee84f280cb121c0f6402b8c76038200bc0171281009e1c68708802f0a2c00b401f8706007a012c33d219d005e14881251312005c445886b062e11cc0c0401f867a1dc200bc29124e21d0409289890182168c2ca862d076200ac18b8473004e007c00b802501d60a1c07481eb00ca081c0fc9405069604a21d8c3170ab248020e0c3bd1df5024672a8ef904823d3a015c12513120304015406591a622dc46b88b90c3219aa015c01f004e005c0128287040e0c5c075859503d60d3c015838323ca4a2c1ad831910ce01940398de480570c5c075829101d2007c0138017004a0a1c10383b5069e038c2ca81eb0b3a169c01581c101224c9c36886e7085a1ba2048c027003e02449eb41c18b461654316801703d649c43a09405118902462d185950c5a005c0f58027076204ac433853717ce1d048f0402b8122168c2ca85a70c5a1aa429b83b303821d0474390491f7239b4a02802b1c850ed61a780170b2a07ac8ec81f510cd0e9e1c38704862f0c5c0f6887e862f168c2ca82910c5e0c5c22643779c66083c7d34317824a262414884f285571c7437a4125804e169c092834b068a0aac1d083a3050e23da092c73f076a14ec29c83a70aaa16742ca8027003e005c0128125070a0e941bb81eb240a0a4410386031bca219a092c73f0a7216742ca81250522180a092c73f0a761494013801f02c6049404890f30b3a169c37386d11ee20e0c1ad8f6d062d04961da8555024a15442ca80170b4e1aa41ba85cb074916c61ff84191c250ed61da887e824b1cfc01380170a7614c409243b585220de48f680e90b02157c90e8287003e009c00b8025040e16548f6919b01ca49c491b85a30c5e1d0404890f30e7e16742d386d11ea214e447886030742379446b88cd0d6622fa0b0c4970202498a048c0911312136404889890a721cfa048c5b102c202441da865107ba16ec31b90e48ca325ac23a895088a3392c2288e8a8b633cfc1dac67702c102460b083b507621944048867128cd02460b085b1090a0584048863721ce03844b2465182c2024444685b10c6e439a27ece1f09fa38b22d8c3b5076211cc2d8946710fd137e06a84de87bb14041ee45bb82c202444ca45b5a8961bfa2d8c67102c113b6228844f1ca5058632884ed02c107b61da83b103d913b632884ed10fd15be2d88efa89fb0fe471f444d8e823cea1d9c3b507621dca13ecf1f29063cea0f6c55b115505864c480c182c20e4c95381612752)) (q (ReplayFast.packedGroup 6 0x106c6f1462d8abe18b42bf4d518886072a694c617240d26068c491db130132fe066837710d92f862af8be08b33045c01483d1099915f62cc857c8c5b154c4b445998a7635442c1457d90a215f42a985990c5a35442be855324ce34a4452462d91a615f62be8cbf10e916666a8850122aa244c2cc457d90a21554489857d1aa2499c2ccc94f0a1a260a2bec555197e35449338d570a6248e48ab8d750aaa35442be8549246e244c1d580b912524b64316859907d23cba6abc5551aa2499c65f8d571ab635d64ba812d1141356e2aa8d51122602e443692b31089355e5ec8d51997e122c4b44d378a82136c37e4d29825a260a685c3e92182202e2c7800f07ad0b461b683ad075e1dec41286f30ef21cdc3c4858b0b0e4c3403282d110161a72682c69b22290ba68a984f70d8a0ba265fcd05197e48e44c64d07872642bc07a935721d1341629885250892244c1d483ab1e6e281479549519226253a3bfc3a9075a1dfa096c951025a4c3265fc91307520eb430b836d2676208c3d28cbf08ad281650283d4997f11dc4a7477f86da185c3bf415d854205723bfc77f267531c687d861f17ff208c3d2845a97eb1a4437a8be98c1e4cf2244c55309112f662b185550b011cf63c593ee8a830ebc1d685410e7a06c25d6c6171145262e26d85ee92ef022c0cd42d18b16162441687370f061bf40d882d1073525861d783ad263a15024a8c3af075604dc270493d8ace48ca392c3750e492426112836b121124c6498900707f6407a498c413080e3fd2496c3ad075e1de247cc601090a10e23ffd261104a1e9c49a466d8cda1ffc37f48eb9e163c4c1fc8f0c8b5b0ef48c5809c88a7114c5f4402d8b5a00b2472c5630c9a06ea46ec36b0731230e2aa892c91730dac87c48b593d246a2458c0e510cf08cc04e4841864e20f614b926a903f1e243d3878120b224c44514807954e26ec0808ad485770aec40381dc803b00745ec47cf803a2eb23b9c01d12ed096600e82588e83007445c4083803a020a39fc01d10811b2e00e86ca8e5f00744584717803a219a1dec01d07790f7600e83dc802f007400b46bd803a20f235cc01d28fd1a7e00e881e8cf3007438b465b803a1f3a328c01d0d3d193600e87728c7700743a0462f803a1cfa311c01d0c99035e00e80d68bbf007439745a9803a1af22d2c01d0d71167e00e86788b2f00743284117803a045a1d0c01d0c450dde00e863a8483007431741cd803a177a034c01d00d1072e00e85a88053007401441c9834a069c1ac80db8a8606ea048c36921f1008e3609348803b230c0e6828f11d6073445a801d048232fc12081cd051216942cf80df2312196c1d0401d84820734144801d0046036c46e8e750396239407288dd039a07242cb867506ee02420e5c8dd0482072c78248e591ba0734144801d0046036c12081cb1e0a09040e688e50cea23e41078dbd06ee390247cc1cb03923d8473d83771f0923960e581c90dc123760e688b58cf634122cbc2410b2d1b86955821184223ec41078e3c842308741088dfc8b2f072c0e48fa88483073412085970cea34122cbc1cd051e07247c48c7101ca1b84737424197ea037c2cb80e50c1e073414781c9116a392412088ea916b073414781cb06ee2ffc4754597839607247b18e7d06ef073414488f885e70df497f41cd8b4a167c2cb81cb03920734143828b0caa262c17988c303ae31c43168603197e2394330848706ee3bc2179c98b0b4a167c0e682870caa0a2c2cb80df0c5a0e8417988b48743072c8248e8711f23ee2179c1cd0516072c0e4893d07420e0c46e82f312a2258477d493d839a072c0e4909107463c6c77d820d1e11090674382411cf907360e6898a90f743fc82f904e8c5709dc14941cd927a21ec0e6836d073a23ac3c19061084d073631581cc97d313b472641cd839a072405b8be888a709f427684529a0b072c0e48efb1e9a08447844cbf839607247dc8f87041e390a65bc20d1f6931c60e581c91f763e241078e44980f0dcc87d861f24412ffe1208e5a97fb18648324bf9a44a49825fbc50321ed22d630c88b497eb072c0e481c08913158c244858097d30dfc12e4be7a0ba41640d892470df92f8624e851b09f12f6634f8bac8097461402584d0975b156431d906696bf48ec94687028cfb19f40dd4a478a7a068a3cdc4010f35286e35386e883130cbc0c44a05801e430222fc09708be43a200ac6e9002a1bba42fc1b9036e150c42f49e98026003c0b349e786e649124f2c33727e9278e28590e4910b4ab48e4888493bb192426349db86da26ae82e87810739212624683be8e7f0d0439f44238a62212218bc3690845081e10383168e370dd438d45c1880a1702308c40b0c21269e194941889ab0d1c26a48ab8ace22aa366c0130d9900961c1802490570d0441546258c4a4d124d1c36f1b2908f6120823c81eb4f0c07a42ed8f120bb24cfc36f22591cfe1c4873e93373d7c9ac483d86fa20f24ccc257238926561b492d2931f0da496a498986e64e1a4c2c537248126062b48f8e92f74854a384979869a48a24bbc5650d961c1a4b8c78100c922de1c392a6863b436c18e425984b222dc8c4496ba72e461445d430d861a0a0245ec8bd0ae125969bc878292c3084410680731e99257e14b943692bb509c99f495b86820b824abc3472825255631f905a8c57) (ReplayFast.packedGroup 6 0x77c4a38959122223cc1998259134a0bd62ef83cb1e55096630c89e683bf15a404b86c1093a260427a414192c6025c4d440ada42a0ebc1d680ad10c2252c48c879f12e102b690a80ad075e0eb40ef879f125a1e0439b814110b206c499f84db10861b0c7ac41df9072142c45641418a16251c0328910815b241409785411149002e1c982588007000c22c82d1001648544bf400b801611241d480ad0d2205044d08f2b0992077a0a0c44921624674952809f075e0eb43d0877b0f4a20949cf845a815b002c2248501075e0eb405690b1233a044c95284d1013e07bc0a091c308b505064a8861f228a2362056c44907520eac4d0890d1e563cdc8e49145021e1c4c8db841f109a231c8b781c080071164168800b0892143c00180ad05ea05044a589631232526c1b881fb13590bd62548111084a47241a682e4815b116416884a90006115c28080ad0282252c993834f1166067409785408283239c49f40ad8d220ea41d783ad01f212ec3cf87b080071164281850f05a2002c224850107521dfc0a0800301f2044405689111206245436086011e56132437240ad87520ebc34d9261222612ea001c45905a2002c3bf836d0a1e02b400141df85ea17240ef83db0d0e01240d281a706b2150c38342f587523caa0efc5c907b651bc35440038952112400185890b0e0eac87d86f324c21a4425884251d2a472474781df08421fb42f98e99083a437a0a0c36d0952002c2248501015a1bcc930869109622464088834d110902b6440881a80171e8c056800b12fa2684890891924c2209c3c5881d11a9002e3d180ad0a020ebc1d6800b12de414c4778141132e14244a9924b06da0ea4a1986f3084e183c348899d090a1804795867f0dca0f1c32385a482830db428083af075a1de43cf878310361b04a3286f306465042005c7a3015a140c00589752242244493088270f162074465400b8f4602b4281858b0b12220c3608f590d6a204c8b9836d02da0ebc1d6800711424484448924b24c1001e0058007075e0eb43cf85410f02050417a839a815b115c056856507520ebc1d688b7128624dc2ad912111fe1e7c360869b0f6212ec07c9457035102b622b850112fa252c4d0855b017e427c28790bb015a258c0818083069e4a6c014445788ae239c4d4850313411e8e8ce87a3262e24da3d1d05106ce044c28083af075a1e8c2a0879f025e1e047ae819c8f4712a498b890685a3116416889830a061e8c42888c1120e260c460885111324a9404f88e1111d22664c1850312fd223e8589051254a2264447490792de2284471d051254a22661ad8359016202944a648518a1621423d1c9830a16140c28488991306230428580b90f4523061d783ad242634da44cd2ff06b202e441b8855109618b42439407220520de43680b90ab620da3d1c7a3254a20e241bc0bf020620da3d1c8ad0a0622a222bc9470a06250a168c2d1075e0eb422b905126f60d9c348924b0de5115e168845908ae25fa2bec3250fa5115e2878501097e15f41bc92710f46115c440881b24c2241c148847912291e8e1d4808b039a021448188e307aa511c46081d31dd915f61d783ad0f3e206c930896111fd12fe08891ab23b20ef40a8807f0335115e1d783ad24e212fc3cf83a9075a1e8c40d9261120e115c30b8291122912fe1a4948483930724962810f02062272168c4590a02214428a851112fe12fc1688541026a24fc1bc921d124112fe25f857d114912fe1d783ad097e1e7c3c044bfa42a226404b890300ca24ca04bc567242a12742ac893d20ce06a426681a70d460d641e684bf0376025c2cb493d8ace1274085811d0fc64b3c2cb802907ce24f23f1c567093a15640dc88650fc6165a44cc89100ca2262638c22504d52ffe1bf922e8393053496192c503920d7c1ac80d10352516c1de477f88f21dfa4c6d08d21f515f62b3857c894b12940ab810921091926324848292d30f04265495187520eb45ff9432929f05140a783bc929b4a7c44e863b036d217e44e885e91c30ea41d68c7088b70ea41d688e108b624da48fcc670de920de0d58359113a06dc4328149106e18ea44ec0d11139242e9638889113b0334014489591120e2c2ac81b7037a05542a583bd0b5a218a444c0d12581116622c83af075a465222dc61f08b521d62b4857c90d318b48c4486386ee45b241bc54b0b5918b60688cbe8afb0de41c2872e81b70e1406d90ba8aef1c6c0c64459930e04b643e812d24e215f2096c62d0aee244c096894d10ea14142aa8836825b04b42be83a9075a22044a887a308ae116430f809f23da22241468868825b244c4a78473112a04b431648378afa15dc1d483af106d04b62c085630b0614042be857707520ebc934812d106f42ec07c84b711021ec2096c863025a20da44ac55312d215f423b8291131922061d783ad0f3d15de440897f242e264a25ec5770aaa42ec8f690f308be12f2440c57d112a158c38b9203110122563168913075e0eac485889d1152218c90a8379233a224490e8839112a143409c891f21421382485c90b10fa46744bf490b8c5a244c1d783ab10a225fc43e894f026e0de428684e1242a48743e1890b12421db448f462d8c5a260a694c48b224d18b6292862c92a30ea41d783ad1a5115f62be893e8c5b0ea4489862d089225447a38f2b23fe437c1ea8f4d0086))) (q (q (ReplayFast.packedGroup 6 0x190c830894292c314443ff8935293a093466287d51a0604bc1a0879d21b62f9a48ac6c10906192488086e50c8e1a94328891492b3285456284a5259214a404b891492a711e46a549519a9611e469c48618c92191c430492790e2249a387c6130c361c3a4a6c6172865252e19b8a64924f32244388926928f0a3c58d4943927634e466283710dea1bcc30d86950d95249e4938d390e6224b61478c36924f249c438892c928321ec688493f825e20aa496d10112590c861c686cf0aca4e741508deb0236042401785cb0bd2057c190492d925a28542b987d520ba340c87f8b4a927b187c7a9492d90e224b249bd3b115d524ce8278d22926328ec0cf8a3c925b28545628d390e6230dca2c84a51221249e6a5819f1a990b062b382c10fc6034406685a910c60d6405889218b2e06ea160c4a525920b04504832514050b0648c8a09140628d44fa869b052e0dfc05b9275058124661b6898c8fc715642b387e30162219248acd451a0620e466249119a8a33142888bf8894b159c25289110162029444e8597037124462b384a5121a217c2cb889d0379098613082fc921b0df408d81a4920f185c63945958c7e352a0dec1bd06c2165443246a580fa1a940e5490386e2453247fc36d117923e628e872891e7010c1ed48ef8c7e4392470c54320dd23662b2939c89ef082c27b48d59b1e33943ff8a32919327142888aee89f3232427c42b98a8a150c15c46539de2194c704820f1f19194e10c86529197463446582152765232e65b8f829193470427a48c79e723c3c10a8f0082ff3a446df8dd302fe376a01dc437086200ec1ed48c1833e2dc2055c0290156027245dd3b7239a451a459d0ff18f922b620d840f1c292186328886091531ccc9ea48a588f2067a450c3d30b92266a44fc49d09ea01c439448618a3e1b04372860110c122366cf8ca3090a3672430c51f093a15943608905111a421c27a42e9829a159c174465fa05a197c81847f590c20fe43fa48619e62104c6eb40af90c202bc014444786a21baa04dc6090136111a383c5910e0e226697a8708912321ac3f784d48fc31f543f087de82bb0d040ae488f86da06c446d873706464184a08939e910322048de48858a8a46ba306c60d0395220691e937a8d8f0d8c363432185420c82430c861005121f6222837690ef4ad430888c91fd521d61968333198113f649884fc90c3172c40a485d8c7e361a2cac547013904960a98124828f0da42ca40bd82a2051a055c0ab0179216682c86fd20ba06c49cf943328ca1a0c2d9931b001121561998511117921460f882fc909b12742ab8984909711d4878464b8c9620620a3c147005114ae1f38430810714ac01480832535211e296889e9087416441fd257147520e619489408253006c0078128903f2914409c5111b591fb652185111b551f6e0ff8810894311cc87c40bd817a00a2210c4a108411f361a091b08cfb050c081867c8f97154c07840158dd2005400686ee85ef18fc11282f710351f266b585f117d91ec61e4846a8f5f50e468f47a586fe4f3a3d1c47308d91e8689d878c8f2f18fc135477fa4ae425493047738c8a1ad2398c5730e5f1f0487d4719957e2abc1938a748e2b185c30c8c548b1b1adc34c858c8e2303dc014470f8d061b2e35b858d8f9a1a1a253c4a707b1000e001858c8d8b000c38c40098006002235dc0030f5d1ad600187ca8d1b000c3cb468780061f22334c0030e1d191600187148c4b000c38845f38006453a117c22f0c99114e1968d1e84fb114c13e45eb8d36442221dc43b08d916960bb8ec88b3b472c38987e88b170df40224589878a14cc47c4587a0c2268c887454f86da0e5c3c18619044a268c9944541866e0ccc5d740d7a57a0df4150834124a644dc366865b01ae4fea26dc297246112f61b881fa89772fd437940f18a7648fa04ad20d23da15542b090f3113645d443b845f097a03c42a740458aaa47a40d480450716239404a830a894f004c25344b1869a4e0a242d05724ad116e831859d0cd111663488be885f3417482c82f90ee9115e35586910dd5012e0f391d3009510960018369073a1e0482c86ff0dfa174c9ed88a3103e1a5434c86448843042c9fb441d903e432a1e5c737105a1bf40d886ab025e007a1e3c36d21dd0ebe1de868c875b155c1ee83d11edd01b62f5806c83cb07949c043ab8d92007a1d4c6a727e50e46348936680db42a41f8806d08c90bd629b834d11764e5c35385cd0dd24f742d288d70c8e18948c242d18d8a1aec0e5412387a2048a0efc64d036d06fe2b38597037d04b64b28064800704b40018986831b3794147918482830f1447c4003800621f2056c6cb0ee622341c885e70ca9001e1e284870a9a11a2001c45905a2000c05680070282144428589a1116e265a0a0c86110aa22dc2818858800f02b42c5858902822184423885506da140c42c86c10e6a20e47ac86b50e62001a0a0c5110a1626844a189970d82050498288a882830ebc1d6879f0a821e040bc9464815b485428080ad06f2063428a850b0282264c45b88ad243a24b4493873721fd06361bc8861116e21640c6921d125a20e44218737267d050643a8140815b14041d483af075a02b41d58861108e15a41c981df0e5e21641bf8509107e212c17a885d0c321f6a1d5d2150a020ea428a850b028215a41c9872f06fe) (ReplayFast.packedGroup 6 0x31b2487cce900ca1e0c830828f12b11c3e871857321ce174c3eb87df20c21e2c032890f06da413c37a870f0de525d64ba897d08f22bca4becaaf051e04b430f8a8c92eb15cc3ef878b00ca2aba4b2c7d71073418441c4851865e21424b1c6b324bd254600f802500de058a130c26112a2353404b828b1b46142c6d484792542318a4a8c96304c2025c4a88d4b1a8e142c2b687d50fae4164830925719120a1441c496392ca098404b927712ea11e4991819f0faa41644b1920b050e31f24bad2771a4636844b8c50b12cf1acc984496595da25941308967158925be82c894292d3495c9058c7c92cf142c57582870ae21f5482c92571535259604b8da3012e2b2413080971b42258e23c819f050e32924b0c1391d91256687d8c5c9287482c55d4261812e0a446a3850b0ae21f5c83082609027204c4a149478dda0c6c18c85f926d5250e696949d16f925063c093ee8aeb11ec2ba48c1866e0ccc5d447e586662502161d49d1a01025e04b87e511820b0c1428d87276231423f2c7e5058634e24a0c32d197124c630083e0925b0dac26c48e58f82109a177c2ef0e192166196825889370ca40c24279893609e43a142c38586159c26f80968587216416189ce90b323943f288c10586216450f8927915e292248ad0611299216646082c311f60b0c3f284d728be15cc3ea905d036201643ef878b0fae418487388591429244630f8b2091cb4aa404b48b58c2e318241cd0fb186d0b0e04b82c310720a244464861825a2cd241cc7d720c220e44a687d720c20b0c04b90fb05120a14590483985862182406c11d0216034e06780d300510b0e40687e5118222d441c93231a4643fc82e87811a96019416193e519d920e645a87df0f1620e499987d520ba43fc5dd4839916a1f9441c87d4916b23044068097116a239449a9323050a367463093e50c3e04b467648e5916a025c3ea87df20ba1e2c0d88065025e0a1436487cd27de4ccc5c048b5918220343f28097116a24543eb906112a223948408910922b4f946a584bd198923a683088e59a96109c61b48c18512025a42ec7ff1a89203604b87e510ba203452d48b3a1f62932406c289158a20349918aea901b1f543ef905d0f1643fc0d88065025e203445993ef150122ce36488b3236122d69918d4a91670c8c1a0839b06d629fa447d0fb150122369918b7090c31f945a5485d850a025a41cd05d21fe340a406c06527de29fa3f2c287012d1eae23c92a08e53143c5fc472583a6301a342c47915d504d61129208812f1c9404b868502691c9604b8c99012e1c9442e86f927351a1645b8d88812f025c11d87250c6224f215cc3e50571025e392809708f204d41458c608c4b44c40d24097812e189409a880d1651025e31287290d0a04d4294828b0c621eac3f283850ace1bec04b81bb094a038c06e815703f2433413e47ab916e1eac406c6fb01c63cfa3f2c135116e189439488c116e51eae4608a628f3f43ec59046258d0a04d42b987d520ba189429481b1025e0c7445989fe8c4b15cc3ea905d0e521a1409a81b1025e22dc294862521fe0c74692819f1a450c763648345063a1e72394c68509223cfa342c6850e4b0a4409a46c78ffe2daa35bd0fb18c11ad687d8b808d5f43ec4fd468d876a3a7a342c56b092a3cfa27bc4f709e9189649889fe8c372d9c23d8b548157172c05540078aae001a1d7c013075d0b5e0c888b485930b5c164461386f61b1a24dc3830e49112e1c588e482c3141c0b042ed872641da160c36b05d909ae2a887e484c703141354179a63a20d209ac263145605e46ae851511da04d2131c135124e11d40bc8207118a0a3c622417982f20b041f98135124e3264515896716c20db429482631b0e11fc30088390f563624476931f09b21444a19939f1a2236042d986c907c2336c5ef869513ca190c320868c84c70db420e894113b643dc6c486c9036214442b2812f0e5236020bcc5290c4a04d4160892709ae1abc40688390d6e12a41b688ed04c64f9443084d908960ccc0bc8cbb0d92223a225c36d27ea519406588db0f02186c22586130c3e04c482c879f0dfa1a1414785d3093623a435a4861918a0a3c63146b791da144446286b69073180429485650d821c0c37286ed2202192432386a506a12036294847906da203498f90f709b24e7c2888d230d222234364849d111e1b94097879d110a25a2406c36d08f22bac406890527ca04bc676833311b520361618d9d0a222474126893f19d91abe23c8b71118a251a312c135124e23ec462828f13e90b0e5b88d231b3a1444a4e42c1858204d4493852907e61cd464c8a2b12ce36241b6841d08fe23b43d585111b02127496b8d11065a413c3e993f501961e042d986430c82416434686af0df90b064938479026a14a416184a52592025c160862511da1444673833312321ade1478c5a8c4b348c67688391b390b0e23c8aeb04c723141478a88826b249c09a8d3908ea34ba09ac927142a256409a8d3883b32184241413592a22b145a58c891276180429484d7122a35344b08d4527ca33141b88943026a098440d882120ba41643b081b103661bfc37e8133026205e40b980c704c61904321877505321adc406868d0c4a1a640ec82c284c343ec4964135a1fe04d414b83290e6e1ce482d870d0ece09824a1c571293a4c2487287d70c82)) (q (ReplayFast.packedGroup 6 0x22f49cf80650d560c8c348815919c50a0e04b8077004a360c45387d520b2482c3eb90610d0e348c92b842705051a1e93b85a9812e01dc0128d830a1616a434346b79a02107468c46878d0e1074561468791da35022d4c09700ee360c45387d520b2482c2d48ab88507309c1418c7a8b5301dc01280971b06229c3eb90610faa41645709257084e508c1438c08898301dc01284c111a22d9c2d4841d169116a64688077114e1f5482c9257164e1f5c830842705062c62260c077004a025c6c884c1083a34f2260c09700ee00946c8828b18aa1c541438be306e6109c64e84478c7e1c820ded20b0272258a012c077012e00940de8d93114e0db43ea87d70fbe4174830878b261a4e7c9d08b690d22346c22381e327de3162223c07706da4e8468d85a904c223520dec0250b5201dc04b84470d0e1adc28588a726121f5c359906126121aac03b836d273e22f43488323066e2ee40acc2a1098205640de46b7a42a362c35ac51111d91a1e2238077012e1a1c28588d106da22f419b8b048d0f2d941b684d91a2a17d46c5851121ed111e03b8447114e1f7c3c5836d11820e6a223c09700ee1974343839519be0db448e833300ca362c45e87810f060984280851520b241846b086fd273e18043558691088d1a1e34388d1114e2ccc3ef878b00c91a1e4b98cdf06da0ccc032812d117a4fd43c087890c0a145482c87a70fa61bf42b986990d2a174c3349116804b01dc01282911a85167e417871f211100962d486b500ee025c2cf850b114e23443ea87d720b241849058687012e2d2459f828d16324c24a4a86ab0d22007c012948d0e911ad603b80970b3e229c3ea905924161ad4661927719711ad645387d520b2482c35a8d0106f20a34a238bb92606309a35ad2771a7116a62d48077012e0db456f850b117a0cdc53746878e3634e22d4c07705222b0a2cfc2911a79126e029872688a7131c3ad936d10550f8e1ba921c85930a5c42842c5870e1b0c90e8345278906f61be94030d9a20ec1de889d0356150c0de42619112225406685a910c60ddc1ad80b1077a19343db422f8d3650ba0f1c37b07160d04150925328060b849c781e30592167c11741ad8e7620cc3804077812e01dc0d690cb0f061e2483087a7114e25620d6c09704c20b140d693a900d106b603b8097051e06b43c0878920ba1e9c498930d111906b60d6850b0ae21f5482e930d0fae4184999894d16150ece23c90f880d30dfc05b8068858b0b1403b8261012e0db4573850b0ae21f543eb87df20ba41843c5930d11664e849d4888e858b01dc04b82c50a1615c43ef878b266629c2162c28f035b2eb46d041878a2a35aa0c2c33d232501de0c38077030a142c4b28570830f025c03b8d47030b0a44318818505224d5428585710fae418435b4185812e0a44498897d0fad01de1d981ad093601dc1bd8261012e02dc0c28069a15e46244f480690349061604b80b7268e285c6a38453293a2d2a03bc3b3035a126c1bd8261012e1a1c564850b0ae21f643998ab5027242bc9ab89e9050a1e44535832f030e061403b80f9058a1ad412783e28d6b15a41c993c3102d0b161c982c5260a01cc0eb4687812e05946a3896108a5126e2748260835b0ecc130809705161a1c6a386250359114e4688b3a835b114c05b850b0ae21f64399837f02c21ad42ac81ad01f2340c09c849a8c4b02dc1bf90af28b227a431246879a8e142c2b88ab50faa1d943438139260a1aac47e8cc48d6b23445a643b384c20ecc361914b23ed0ece13083b328464ea4343c8d114a90ece04b83b288a7234459843b3a846351a130c4530766098404b86870d6a368c28585710fbe1e2c387832d121d1c3e9f78c328d6b1c3c1bf80b70f0a142c46885710fb21f7c399878b0d6a4f040d280f90212217c0978185209e0cdc5e04785816e4d1c1bf8d2d1b5a204c19685112782069482780f902121e14454885e8e1f21d4387890f8a1623fa387ccf728b224746d6468788a60ecc13080970d0e368c28585710fbe1e2c9f7933317291a1e6d1850b0ae21f543ef905d0f164c3434386b50b9702dc1bf93c1034a222408485cb26851ad69998b0c8d0f368c28585710fbe1e2c0328cee88a7025c13083b31b46142c2b887df0f164ccc53d43b38766142c2b887d720c243ec130870f0766142c2b887df0f16519419b8b8a853f0a7c34343b38e1e098404b83b312661ad41b5845307351ad68278c2c87671ad41308097121e0ecc4bf87890f4e17d44ba497f8d6a098404b89830a224fbc4bf49838ae21f5c83090fb171e0cdc47f497f8bea3192487c3b3121e4fbc54643b387665194499c97d0f050ece2b58337126614541d986ab0dfa20b44bed06112b124ce2b887d720c243ec5c74931a6463682387c6b504c2025c147870f1262142c2b887df0f1624ca498c931016e4d1c49987890f4e25d62b893230fd924ce1b681fb126524c655f832d28ca243e3c487a726462bca387c6b504c20a3c04b890f0e1d08be11784c0921f142c476470fa1961e043c490590f4e1bf42b893230d5614043f6834114350ece28083b312622f5a35ac261012e1c3c28586b50ae21f7c3c580650fae41844a6836d117a0cdc5d946b584c2025c387850b0ae21f7c3c580650fae418414788ff066e1ad2387c9750e1e243c23c8cf5025a247430f8dab28b2) (ReplayFast.packedGroup 6 0x19c4882405d80ae42bc9828251062a14641448291051e0e4c18886db06a21cd488286d90d7e052485486370c8e19c48c4843726a20d941b3805d019217fc0f781d704232e4430f8be48193312c30f8d6280bb2fbc370897f03de10246258c9719aa1d74686405780ae0a2c5f7805d2332202a02ec057051603248f7805d052218c462b8287280a178c102936b0589080e4c78203042a087c6fe42039f62084c71e40a18142080c10c821b1c79080e706821d1fbd032602e805705220a2c62b8631050e2fbca2280a103d2163c2c88655074e1b0c45d40a19ed23e0410f8dec80bb015c148828b18ae18c4a22805d23de3bda02ec05705160a1c148944517de0e8c62b863101920e1c02e80a10dc207a40f3858f0b22004432a8239060e0e9a050c30f060a0e9c305911a80bb4eb410892ab03d2079c2c985910022004c46f405790ea015c101828f22860a2407280e900ba19ec33a86010bf2131c2418973197a08141f48bef1326194c1f48c5f0c1a232c33b405d80ae080c147914301ca4d9202bc203051e450c144865d01ca03a406e80a106a2131c33a86710d1e361486d80570c1a39d47a4805d1e65183630f8c5e8143080c07480e5051e0a248a183470141102620488ad0c4910262048415082e3862050c0a10c1a19d491d868e814319c433d86330906081405049939c1a3f4c2008fcc931f3f7c70682171f21080e101887482ef3a5c74481771b7d261e7188f67080638824c2ce171c5d260e02683d692ff38dc81b82171f5525f60388162919f16848b586a88407080c14791ef101519de6f384011ec9080e144828f119e124433b80eb098e120c1014975991a089460348cf85120a3c46781e723321dbe008800f0edd233e147880ba88a3bea382c01125dd1a3e0eb8bee840725cc10180a103de07a427e858f07d1080e86d82050406202c27e460d8cfe1b7c36c85f90bfa1c14381835f06c215242a5868f0c1902060438081005102860eb8b9117962f945848ba1119e2ef4050942892e7312c66a8d0d192e1a1c69a496581ba462212ecf5f04b9258e03781a08cf34b148d5889c81ef18ec2a28543037606e41af80d1113a19e407b4961808206623dbc2a7020e1eda064d1991df5031e06480c70ee523561ee88d492b32ec414b8bbc929f121c1e4846892670d1c45449099212369a498cca703e22fba490c533000d077e1c581de923b3be419d8ef4921b121c29a933c921318fc65348fd8036003ca3648f583de49f423748f18116121c07648d588d611b41e884450051193e11293ef25d2193a174c2e92589098e13192c69197074c670487590ea3612055c0b7113a217c0a480aa9183043c0d34303827e1acc380830310620d5490f48b3868e253c0d048a982a614b40d0487590ea352244ac537254a044c4a7819c90eb228c30b8da48f8b14dc3e248518656491241dc07f0051204e15093fe9003235c3b8c537069a022c839470b871a433c3b8936d0e151f960458a46838f041408a8028838b07140e387748fa726bc09f89b88f0b0dcc4d9475b86e226da387c61f0e1e43ea3a2d3bf21f50ad660382b524c51c3e937882285db0e643c087550eca0bb215dc85b0575159e31f85b48613159c49041dd83ba0a4418446cd8ac6480a322c9b1066226da2dbc9b9065626c20eec309051e0772160c37d257e0424124c3bd0355077651589f5118a2852050c6870c3e08941b6873720ba1cec3a790610e1a1e0416082490c9e49b414d88dd0192031c05085b70c8a0cac3a281dc8d0f0c9414b8908835b4cfc31f81ac84bb472412e46259ff240942088e3089cf195c7aa845f88be27fa24cd4790ce623c222fc63f14790c2624c828b0c620c24518932f13e50c2624c828b0c624d5449e89fa812b226c2b090f30aaa47b404a830922ea117c27345f38a4a160a24cca2b142a2eb451d4435a63e4cea15dd1050e6a155415d43398d820302161c12f17c10aee2b48d068507489c9434159993e109c604403380660a0c0128077012e030c0ac82bb00d30e4c2b48069215e4f0c8c4935713d2200404c910485770aec28582c306720cb447f433991a22cfa15dcd151a7a21ec5b2415982b2030c15d88a70fbe1e2c03b904f15850aee03b82830186056445387df0f1634041cf83371771030e01984e9004900ce1418025012e1a1c2b480330c4a42bc26f812f0506009437c8077012e15dc061850b1a721f9447f40c392e6345466f8d3d18aa327419480cb0afa263c30e86150d2a07dc2f9899480670094343828300ee025c366850b114e1f543ef87b90f1600cc561904f157100ce2b4839309be04f43c89189215e4f0c355828b1e8e033409789e90672422427181e7086a1b6c36a80c31d3e126477d88cb1eae395c01985b705751b3604b807715bd1a1e141809702ca01dc3438ec90d6f04e409b8b3e85870b0c5a446879a2a23d45b245a9a15e22248c48155077a243444e4283804a4ea404b80770506360c93b88a70fbe1e2c46890cb169113061b8833311790a0e0128077012e360c45387d520ba4c349d48a58805f1b0c9a4875b0bd20a841c6802e804b01dc0128d8882b301dc04b8d82804b130403b8025012e360c45387d520b2482c2d482830d6e01dc45387d520b2142c3eb90610fbe1e2c0ac9257084e107461a8285190d05666a0836d2612))))) (q (q (q (ReplayFast.packedGroup 6 0x1e4409d896500ba11ac0f386b90b9a07b429f8de914d51e6e23d8d2e8f2b2a0c5638ac9084e1f045cc475d83f627ca0fad1a703e916a601185a90eba03dc56247878a1215b23aec385251116a6011871b0b511b6651590fb13e916a650a802505e62b1210ac3a915a5083692b8aea8157142c2818a408047008c0558c74801721b4005804d042a2122055c0230b5208343ae86d9215e050c1c985692786220c66d8aab19da33a405583bd08f2307495292a10a06339a3aec75d26e632ec55580ab183a2eac19589188ebb0e543ae9373155232e40558ba9229a0cac176475d906e0a3c39fc3810131099e65d8f0903e22eaa106c6d90b52008c5558cdb03920db40558c1d044a246487d8c0710361d545d5873f041a099c96340ab97fe47dc3d281030a8e02aa39fccef19d22eac3298cba8db316a441b8023155519e606880cd253e045c1d6889c8b53008c2d48a0321961e243d388a719d116a639a8023140633bc20e8ced0b9e0a3c60e4023804616a433c80f715351a1640080f7072615a48c490af278603340a181c700520794882855d0b42026c9dd46798cf21a14034803313691a1601289fe8cf316cc04b45a9804616a22dbc94b11fd16a61798a9a8b2f12ec54b45758d0a2b721c8cadd118a2a2211bcc5d118a360a011c3910ad20e4c2db8023231242bc9e180cd038e18ec042834d034608dc9bb86d5260908de1ca8292804716a42cb85b700460db482982371386432c87c90f70f0611cc8308678846f414c86587890f4e229c5734023a0a626fc2b480230d821b64829873f2196228c3c4860f0f4e08dc5728ad30a2215d239fd05315d5195628a85748b2f16dc2cb85a9812e01a401989be80d316a4034459785e61cfc1b690cb0f061e2483087a70b2e1954476474d951a4ec457945978ae215cc239868b0b2e19e44e1473f894a1c4649b8a888cab232432a93b113651956464851127622a2a2cbc50b0a2a1e546bc446593ee4ec451f42b99b3a4ec462d423780461b04243852911561c44232815b07ba11ac1e48597088a205411b846d05721952388c48701a222741ee87b08db3431c1d4851f113e42dc8b445b7851e15a41c985b7231242bc9e180cd038e18ec0f2c5df069a07922dbc6d90066025c9d48069137a26cc2db89188db315ac36c470b82aa043236cc48d2752177c39a87910b26163c2c885fd0c4e01a4982806d12ca017435c846b03ce14fc8c2816903ae29b2347cae70a062b922e5c36b27c10e461c885cb01ee2bb4147868e8d3b250c573468f8cae3d5407b863f15d5172e1c885cb0d1e00cc519828f124d1a3e8298aec8b970e4434785cb094a2ffc05b93c10212217c44e93af06da1284076468f883a0a3c575468b8a6612ea33cc5010a0614244e084bb137516ce29685b287231a2c1c880f7a0f6476405880a501ed0e461c88a888b6719e408a868e87231a2c1b68aed27de1e0482c84850dfe1bf432086430d5621e457593db11da228c1a685b30d060e44334850f10051a3e33c814d010a066a345c68b094a0df490a92ff006627d401993ef0f121e9c2b88a350a0628da345ca890d7e1a74345868e8d7f197457685cf137d1a769d88af88d1f4fbc42187808d174fbc3c0905924ae173a33dc36b1511173e46285ce8cef418425d46718d66482c8fc93068ca70caca1d46339522482c540462ba76230721c8cad307224f6a306d225129917fe2888ca28ba30d042e845f98d4e471a2e8c6c30e15173e9f787810f124f6c45190590f4e16cc37e85710ae624d434185150d3a46cc40245c386de08f204cc393220a4c148c48099215d16662ac9067101a4fec3e745878922500228cc491290113be2ab859889031cfc3db83dc888f0de4a2343a7891a514a187c085032a1c420f9d14311e900460f9801124e22ba2183d0c90b1e426a158c371285507ce0f98d48855f14cc1e29103088611ac2e18006847b089430c8251055e08f434541f383e600448298ae883e707cc6d293b118bd07ce0f98cea84e718b43f141f39a9207cc5f742518e9a0ac411c41f3851e317c198828f06da0e643c3874b0f061d3c3c087550022123432e844903a6094411293e10b0e027c30786150c3a214c0f985db285a0a6424087ad0d7507ce0f982690b9e0882128c289194d08e69f3824483cf11ac86983cf1aa100465f7801103ce0a2c62f41e783ce21d2008c1e7002208ec3188c5710ea0a1c11c825119c231dc67c8cfb06e6111c87d42518476315c31881d31f0d08e60f4906b283647bc8cc91eb2086390410b8fb683cf0a3c5f78c5f19d60a3c14882891b0a0dbc0f383311319079e61e81d3187a25d469f40c988122612050c35b230d015e009800f02d50046064805700ba004485781e7051609dc3188c5723122fbc05091ef04e65012050c20301424dac2c781e883cf015c02e801110e9032602b805d0022032414588748193015c0f380c88423038c8c441e7a15e0e4c1d19189260a441404cc0992881032602b805d002218aa02ec0df2311004602b940f042a4c1428c828905220a3c4b290af00ba0c54183821104a20c542b48393031a37940f481e723ea1644008823906ca0e048b683f1086603242ff880909de32f4838853e860f080c5c88ba106e6089439a93a9197a25640368e5d1fa63f347ef8e0d0e9a00d42e8879a842b) (q (ReplayFast.packedGroup 6 0x16a453041e7808e01640118291116e025c9388a6316e223bc92b819f105a418421382950752079a14ac28b095908de11287a1084d062631f8b70808f06240238d47052a2b9c1e19319046d0f0e03b8a36852b06240238d828497206c41187750ea60a549ba824a85f300cc51740478312011c02c8023097e118414783c3012e0be447644618b6e025a1f0d0a509ed06260c483e0853f089493c4189853e062402384e700b2118423f828f05f3140422e836d12ae2bb4544822527de1e0417c8aba88ff011c230850108ba0a7c0c4828f0d7e2a22230c29f0312011c1478566853f011c14793e50312139c224865d053e0f242308c5b1b3e173c51a446191da1444287836d13ea4fbc87c93db0f021e24451847f095641743bd86150f5206cc0498776853f01f4360864908ba120c2808647039617f49b0832311fd062602384e7158a01641e4818927ca351450a8511051e15c412687d50fae24ec6a68a15186e416483086ff293a04c41128373292a190c32087750d2e1a4c14f4189a7ca0df4880845d08c21404294857108e21f6407c8d45142a340c697873303122f122b3c5710fbe1e2c9f78a8889cf008c1798a5a895b27242888b1c88bb01f436086490906191c35281cb0bfa1b92190d3ef1635011e02383211b4110ee0198a428643011c02c843b06422b245d68ade86430c8422e93190e2a228a22ec033175a28ba190cd3d064211e498c91d9261e185c61d809f1a9e08941b992a108ba12b49f4443b808e0f866a38ae7110e44846cc86b5146d07967be8aee808f011c57580471a960f249f288ed1b3a144451d404780b2008c0f28047078615d443843c38792025a023c5670786011c1e4841d15d9011e426852d10e24f6c45189db08e61a4430781b1025e011a1e1c56707c2195c21d85d10752147c2738f471eaa14541e145d1883a367a21dc41d11da144451e43e18aca0f842ef80bb087628d443d85d11a3910ee21d88ed0a2226fa21dc55b219623b443893db11461e0c23984ab0c1e10ec3bc45df85724ec435a89f48acf159c2dbc3c914b516a62138a4c8acf159c20e8b728acf0f844e786b516d507960f284bf897e025a0f2c02300b22d2c0f284bf0ace0ea450a8d4d1a5e168e28a88ee8acf28546a28d4d0abb144447741e583ca12fe1e48ac483cb1be41f084bf06f628546a28511158a079423843e18aca1b0448283a9093a147c2fc889f09ea42cc3a383e0897f285461b8d4511ca24d2258c61906e6159a190c033143109065b881e788f62d5a0f2ca15293a0df46a683211a0501660048c74803f143c133400983ca008c004805905160a44120834d1536448408881e7003e081e3f2820683cf304c65a892f1941007e2b990e30faa1f5c355905d20c206c40ac812f0e62211c00f81e684832c3c597837303f62c9c8908a4e80b313a4004c1e500124c6454d402f93b64cfa004c1e512d609040f28023005e32241a684b100b200246578cab277231fc4098a9c80130db40048bf7181d00260f2834d02da063465980090a02143c64a808b290a2a7a0c6c36d17ed01661a6852d097e255c54e8a7d09ae05b455180090a1e2a5c04586010b0e1464852818d14c900261b6857125720934155930921ca1f5c3f080590c3a41840048693273d12c6644836d0aba12c45fb85a2896314b425f8a9a8483008c0f28b25048225ac595424186da008c0f2824117ee2cb2120c52d097e293a017c96b165232241b6834d005e11842588241195631fc09f88db06562e72258c2a110561b0c1c6812f128e1404126424186da2fdc640834d1e360cac5cf402f9912157425885a3005e140c12045a399624ec460744b1991214b425f84b08abb30349d88cac89632a849d88c0a808f0d3436093cd0dd64aec442846d08ce011ca4c4461869a19242308483094f191c352402f8a062e6412687df027e00ba230c52d26010f2629684be84cf109c23d922484c7071c0d141e7981e4cfc602402f8f1600ba0f2cc750046079c4ff84e91652099c0f2850b153e099c13180c283cb15c40f287d506960e0c15091f31545099e93880c283cf27fc011803303ce2ca454a88d1153e16dc131c5150a22098a0f3d21503cd098e54b83a9153909069e9882a83cf17fc2b887df0f163224a328337173500be0178c7883cb293ca4e8a9283c311cc33b41758b461d0a017d3ef1809008e011871b005e31d204dd0af028615a41c993c3231215dc87e834f21da1a7c04d855d277500be0ba8569005e49ec3c8826682eb00bc6778023051600bc0ba81e119da307431f9257044a20c41318759197651545d541e1804600bc0ba828b19de078406286fb140633b4674863f13c507866768c1d0c7e31c20bac291004504ee130862d021606dc9d780ec804700bc0118cc480d3525453f402f8b5200bc0ba806880db01b409d934880d315ac03490af2312033431d808503c2050c1c98569278609047ad81c725860d34342939709624ddc99683c90d42129c2304069a15e4624066863b072615a49e181c703ca0a4a02ec795159900be2d4802309d228540f3837b09d242bc8c480cd072615a49e185df00d2017401789e9039e4e3c9a745df89d2129456241e789d22854274873500d201746a388a711d21f5a02ec033072615a49e1856b0bbe4ea4882848d0b26163c2c885fd0c4e) (ReplayFast.packedGroup 6 0x3c6c7ab8039005a3d6436b8f4c80b7233426f854b01aa0214458863a80ab39e412f82d9059646141b291d501da395c13786dd07d6023c7aa84fd00b63cda01cce9f1e363d5c172868300aa46147848f2b22de00e41fd8f3682af0b6c16640cf911e2ae2000c2ad00ee0a14000409793a614244e540938ae21f5482e87d721ca4c240d981b10bb618142e986ad09ba1aec8ca80930881000610d800102ae00cc0ae80cf012e28c44ea8a1d0d5e063440d89c5147e41742fa933f1a45025e0ab815d0066025c13c823706da4ec43ae42798f0a07ec4f993b11425055e179815683831cf46814157838227140e0815704f22344579427980020704530415783820574156807704f22a3c566837302ae1b243e6812f14f20cdc46d427980022dc20e0c1c102ba27d49d88a148497276c98641c182ba070412581eb15062a441b684d913b606c449f8a80849705740f5841d150507ae9d88ac4838300040ae8a55276229320aec2ad050e01da0adcaf127722af20abcd23125a2a3a067c033012e28bc125843a815308cc0678445015202720aac487220504862f684fa80030ab403b8285055a01dc144800080bb155ca56854d08ce127c1d04001854a0ab403b805d0d4e0e3c090800104222594882893904de0b1c26894892266434a000c2ad00ee0e3c02e86a701aa055c090834104f20c8c179828705de07ac1468001234e05540e09161119905560aa815b0a1229d2000c2ad00ee01740ab812106820e3c35382ef03d60a34156807700ba055c1c786a706820bbc0f586e52132425c06a825f1cf23d347a38f551e6e05746f185d508060002177c2ad00ee01740ab838f0d4e03541a0827906460bcc14385010dc614cc0ad88cd032605720adc57102b629d2090c2ad00ee09dc09041ada30a13141724121855a01dc02e86a70242055c1c781ad002a07ae2ab83c5295a15342a480f4835b0ab403b838f00ba1a9c06a81210a6607ac1b191fd05de0a04104806f119904862ab81ad07a20484269854909bd07ae02e8533055a01dc0ab80d50d4e0e3c13c81eb032623320f5c2ad00ee0e3c02e86a701aa055c13c85330dce02ac27581eb05ca13148a384fd02a90b5ea3c84990ce6170432c42cf878a121c217428d85ae233213cc55707a204844f493fd09a505560aa8bd6835b0354150870b226e0ea401441578a3e06b40ab405d80ba0ab403b8289050a0a9202ec05d04370ab4144807683db100480b415d871e378c7a68217043a3c2477d826d059d056e3ef878b073e2ed45e7897113bd05565db8bdd12e2278206bc52925990176156807704ee0ab403b856b00ba4204150815d068244dc06b827901aa233426f81550a86152c1ee815b051a3d1c326894f0a7d035e150838f06fa035c0dfd1630c5d017615680770e3606fc19182f3050a00ac0ad85710fbe1e2c1cf805c837f0bcc1568077050a3c6c38d82ad00ee15ac466802b13d2441c0ad8f470a7e121c53881bf1e9a469c36e82e4837f086c10f8efb1bc603942e3415b8ad607b40ad881f083a1fb20adc56b03da140c285846482af03541c793df02b6055c0df83a987ba0a321b1c36306ba0be6a39936884f30d04150838f06ea458c31787492806441c13c81b685df17ec8fe85e3050107d60fa93b6854b00cc47d85730fae418436c406d80e201b2146c233102906b624e90aa823f11e4306407785f20a4403b40ab8b26163c36840778046016402382f9023e13a44df80770bea49c414581ad015629244fd8a3128c20f2a055c0ab11de22942818a2c815728cc05587ab13f906b64ea89d7114a273203bc077035a26ba03bd21500ee2e6428187d5051a41644ea925713ad01de03b89d0851b15c412687d5027e416450792571421047e02388d105f20dd490e803305f2008c02c80470696135c27483a9051a0bbc08f8a5312e2298a08fc6a706964d1c08f912f05ca0a948cd935f0b1e1b4437342ef914e1f5c83084d702ca142c2b582ef16262d14a4a93090d221aac1d542ef914e1f543dc87d712e204e45bc8b2321123b3c112837305dd0ea61d4850b11de49c4531447f96ee109c58e43a9968625c45bf42f988fe0ea402382f9095617d44df44ada7de262c9be44ab808e0ea423f802305f2135c0b292150fa63b2223fca150753011c01183a887571b9c37486010a7d0ea645387df0f16432c1a4c8d116950be64768503146908de2b58a1d13de060423c84271426209444387a703da15c20d6c9c7138a06b44dc407794164ee45204047808e0a44023828b00b2011c0f38375046e112403b83490c620be4636822515e604448ec809f04290be623c892f0c2e3cec54680e923b101de22480771486092e49789f8846f016402381e704960be46c88c55046e027c8ec8ade85f349c45798c5d24e213a42588af48497011c0f382f924e22b9a10ad0fb06e6187c12541e7808e0a4402381e700b222dc1a4821515d60a2c1a4821515da12c45444215a35604448ec80a501620ef405e807f0331079e02381e70522016404b9271116e11fc04b84ab137e145410a81b121fe0ea409783ab1a1112ae4df851115c9085628a82150e7620cc2888aed24ae367223fc5710faa41642558abb293a11fa255c38305420cf48f98aec88ff20fc51e41e7804616dc0f344618cde109a1e1c085107506260c48b72852b))) (q (q (ReplayFast.packedGroup 6 0x140c41b89671a9a362414887ab1b51036e01d806b038231f40ae803b038232241bc83850cfa32a4338812f01b6424c087889c82bb00ec0e78c5b00d607040118837039205746938d8b064a24620aec06b0382008c41b8d1d06d20c940ae89191b1d073e01d81c9039e31740358c290382008c1b48c630ca62e2a0e7c03b00d6070401181c9039e1eba10ac1c1039232920e7c06b0382008c41b8503092e073c11294391a220ad448c41cf80d6070441b8ca919321d1463e406b838241c4444838b068e150c035835b054e09220e0c4df119a03542a1854b0292050c1de85ad118200a2092cacf24162ad201dcae500764624062827700464dcc0928a9a82b70e2c0ad4121a41641540a3403b95ca0704993803b004604840398a9e83832b1401d8c03004501ce4378b9880770a1c466814302921a0407080d500b60024039803b155501ce00483dd01da11cc0398572837f00245554199a0b2482c68e415d864a50ea01dcae70a060a242ba856d0faa1f7c82c878b0076250c5608acf064a23720adc14b034201ac04282a712150496544926110361d5455d829f14e10486143829115da0834416906102422bbc2138a8a82432bb4106882d20c2498401140d98a0616ea043d449277901ce56287d50fbe41643c5803b06d601cc1cc89430e3101ce53d881d1565015605a8487010e03b2023c4271ab100ee3198a8c805f0dcc5fe4015827e19c2004c02f055a00041a68015008e008c02a85010a12140c0048b590f8e2972004c2ad002a011c02a85090a02036401d800900e60894017802300020464353939729120bd40e8812106d64fbc87c864f037e1e0c239860f013e418486993b1046d04865a38c07269a2d2202ac03b055a0054039802f004615c43ef878b00a9036601d8073005e0ab4000834d002a011c0118009024225ac28180d8824300042b887d70fbe41843c593ef21f62d248908a5481b3142428080d9169a2de45ac85ef27b6180422b403b80e600bc1568015008e135c011800900020a44274896b01b215c4090912103ca00ea06cc4d70a0603645bc847f0c3218fc1b9845a824315c43eb9061052901ce01782ad002a008c000807309d22c541b68121163a046435382f5164207ec87c8b1908f64cdc58b4121805e0ab400a802300e613a458a836d17ee011a039c02f055a0054023802300022c8c0398b15024225ac58e412197321f7c3c5832080e700bc1568015008e008c0048001052225ac5908b1d0a0623ba017c2ad000200bc088837d002a00241a680470242089403985010a12140c98791d910da521404f82150116357a090c02f055a00041a68015008e048428085090a064c3ca42808b188d048609082ad002a011c126812f027e20ac6144121805e0ab400a8047000201cc98781e502b901ce000802f02220df41a6824d025e47644b080a501620664151883a805f0ab400a8001069a011c017812100e61424281896b158e2b549d893db15de1a449ee4073824201cc01782ad002a011c1268571025e04fc3ef882b03810486000928f00e700bc1568015008e01cc09085010a12140c1b98ac521f212b446288a327b611cc5788adb08b22b8a090c5710fae1f7c830878b27de2b3ca47837305561874049407380e60dd48f2800080e70ab400a804700e6140c0ad407385220ab400a80470ae21f5c126813f00e600be00a802f08a60ab400a8001008e0484281896b1515048601781210ace2a0a090c2a1055a00041a68015008e0dd44bc812117322a2a090c38305421f548f98a90805f04841568015008e00040e7823312d6140c26b8125005e30aa119c24d0ae204fc3ef931d1845073e947800082430ab400a804709ae00040e7812106da25ac0ae90f6839f0a441568015008e0024000896b09ae057411981ce82b700044b5815a835b0d7ca439403234d057626b81ad02b9073e61888ef186506fe9f792e90b95047e23d8ad280e741842138d22802b00044b58289002900ee3ea87d720b2418487d8b3f16ca482c5b44015802a073c000803b037e044443683c920f6150c039811f04de15c49d880d8823f2c745898b19163e2e6428187d5023e4164590920b25322c8a039c03b00020f24088886d050e00540e78073162a2d345a7872f173109be3eb906111ca08de3cf8b66839f000401d811106fa476405280b1069a066403f81cf008106660d181990a024f4a119d3b9027e0574126421b8e2a31b20dfc11106fa0a841c481bf05c507ae4838c5883cb0cfc40941ad8a064ee4615415d98d2140c63741259872140c61d4121a916310206ccb770a062dea039c287169100ee544828900760dcc2b887d720c243dc21382871a9500ee00a803b14b501569f78b4a80770a24000834d007614041b9828701b24ec457c8aef0a062bcc02a8d232716525434886e90dde01cc1958a7081b307ac566403b81b20a1c000834d00764ec4090403b8a020794577803b0a062bca090c001069a14046a285030a1e34bc01d8d4681b3192c34740558d92049201dc07d0d82206406c8622807345bc0908208805b130c0d640158002016c4b5834d119a052426f854b071e035401681a3022a071c11980a9013a0a240ab80e9002a1ba41f8803a805b000402d834d119a03841c780d502da14f40c782f11bc63cdc01686dd00aa15bc7a6402d9d3e) (ReplayFast.packedGroup 6 0x26c0288c43031a314a070c36d0136038408b814d0296067429e81cf0366300c63241cf8116044c3e2819b064625120d9c36d01c2026c08b814d029625740ce808b0a7a073c1a381a1025e236c12683310a062e320cec09b022e03840a6814b033a312423a85730e521f7c632878b0382051c616419d8136045c070814d02960db44ae819d022614dc0e081fd0a1230920cec009033a11d40d98572839f01cc615419d80e6311a0a5c00906da307c0fd8c210296306404584910c024e54a0081ef1702451c3f881d68297002423a85090ae609343eb813f20c230540e0814a829b00241b680e1022e01ac04d8c1b18aa25740398c270382314a05ec113237a05348b683cd014a02f2070c0e1022f231408b414d8226148424e905122da06740cd835b014a01fc18741419a0a43ea028c113093a01448b64117822e01ac04d804900d6045c0a0814d0aca300c9d88d8d24f6192c689868719350536035811702820dac0a68c0312da363c0fb83250736073c3c141f78512255c68941cfa89210920c6d2610a1e1c720a6c06b022e00ec5b081410a5a18c47a38f5303f206340a6850f276236320c6c08b0a5a0dac0c688db07363c6c3c0834720b21e3c8b78d1105f61bf20c6c323064a22a4688414da7623592024c1130a4246f48b68049014a220405e8976822f053408b809b031a14dc0898214829b026c0c6806b001205340e78cdf0382345434382891939053608b809b031a01ac004836b0382336c4ae8d10822f045c004803b0136063459a81c10299045e01d811700d60a24137888c831b2314035800903ee01ac0c68d80822f01ac08b422b88e618c45b3861b0c32022c29e940103461b7c81d4215a1f6187c40d80cb20ba0c8c49141fd849a22f4097919683f318646cb41f799be300c6c541f386d612b487b41cfa76236420e0c3471129063e0c7878283671f5c0c7d061029730749308c5a817f0c9c894406b829630dc04d9317029600ec97f835d10da040c05f80b9001201ac246818f074e031466281c11a8a498440d905d036507069818b0080d70a4c0a5809b262e351497f835d10da040c05f80b901a623c40c78d2f08e61ca403541998f36352a0a5c09b25fe0d741b3886d020602fc05c8199029612840c741998076026c98b800916d6300c59a418f902a20ec076415d83122ca20adc009084e1bcc23f869b166d05662f88460829703144d581b282930a5c1ab933e81372b1404d83908283002466d409b8296052404d814115a60024481815915ce224454d8a8915561a1c55d41598a1243da0a6cb1b16521a1c5a0414b851205263888ac4822f00ec5b040e180762c6a04dc09b1589036e0048c1c819f0024676409b95122b940df80db27dd01ae0048cc7199a007c60b405b852e0c9489540518a6e044c2ac9151099a1a8c7e5403b80b642bc8c480cd0c76021401d80e111c600242b5805101361cfa028c05b215e4624066863b010a0e4c2b493c30076045c0a183dd07a201ac02840878a12099a035c1170d3e0b541f7405b80b6021c01d80e111c614dc0358abe80b7021c02d803b11c614dc0358ac1019e25bc40d40878076038404388e315cd021e043802306e2052c905882d20c21bd414b8149029a43ec0ac82911169056604380230296482c4168149052e20e40a6c02306e2016c830870d029a0a440ac822518a1053661a942d190d052e01d88e315d9021e0438149050e35320a4c05b0076238c0a4802302420c94548891915c5052601d805b11c60024043836d15662a44571861f064a4912070d2c501a2033408b814d0a4225dc0ae406b81c201aa043c087052e482c41787670d6623340e0812f03fa0c04193828714d5021e90588350f1600240118287183a4fbc662406b868e056a02dc009007601ac29b80870292347c0a580090076016c01180870a6e05240c7829118ba1a1c6a3418f8296002401d805b0046021c29b81491b46113437f882d289231720a5c03b0a6e0524043800900b632920a4c15d090e0662043c009007601ac02d8023106e05240a5818f010e2aea0a0c53701160502043c2910cba0dc422482970d66482c416882f20c21d9c37a86f30d321a5404385db0e1a08ac31087f30cd207dc17f8325064e2e120c7c149001200ec02d802300d60dc441b84d70d3a20b441990610f4e1bd4379860f0d222434575811f084e1e1c542414b807620dc004805b1535052641b8aec80d7155c83892c71112052c2a580cd09021edc0f98029022e0214a12405b8aae137c466805b015201ac2a58149028618ec0c783dd07a223d40284199a5864b141af867882bb1274174406b89be233405485490292050c277403b807601ac9b9815d0382008c85781432312227408783930ad24f0c1de81f9075e0d9c0cc8d451a3a0c94176419980760704651815d80d600ec2bb815d00464dcc44181990f5e351a0ccc06b215e0574011812f24c2206c3dc9385260d057613b806a81b7215c3c1406b8076072406d8c5b1b3200ec0ae80db00d60704011883706de367c0e781991035073e87d8d3b0522109c48f40db82ba00ec0e081c9106e036c62e80230a0630dc1488c5118c211e45fc40db82ba00ec0e080230392036c10a8da324c2206c82c92571a8e0a446d040db82ba00ec03581c1004620dc06d8225039e2eec3928d10839f)) (q (ReplayFast.packedGroup 6 0x25745048a35098e49ec36189dd0c8e494432882a90741025e26b803300d227444e493ef0f0643dc830868b012d01761b4814d00660a240a3806900021234147838100e6052c4ae88ed0a02282451a8557071a131c93d89dd0c8e477c2a4865100ba048c267414d80d228540a38069147a01cc03480bf146a0da4019848d00d20a3c98f90f703e61a2c28489f0829701a44d741478066123406d813580d226fa08bc0691429041e03489fe81c301a44fa40db80664bfc1ae835910da03e405c84d700d2036406b8815036e03b4973803f0c99035e3168a34819f0cc44f540c386d21212019c0690066077205fc069139d02f62b48026816f03e406c8a3480b7290c50e8a4900b6348a04dc9fd13f227bc02d89ec812716546a640918b2a3222034c015051e0054145801500d2073405b931906fe0694858905301f2024404d8d53199a01cc049409b998a12f469c409180d2005482990b1263202446768c031b39024604883690766300c6c04091915e336a034cac515d601a41b4809b012211cc1b4811f219643dc9ed87830a021a6c83084bb15c9026e2ba90f880d32bac4578aab013601a44388add08e6047c45193db11da14f43078691267a1a3a04dc2850029024e6ac8093107a0c9c5e640939266348a041c60101ad01de2ab88d48043472c12e401f801e008200cc019003d01c6280840880d74c640f2406989ae079a028c16d018501260b6800080770ab403b402582da0092019c16d0065008600983ac803f00842d64015803e012400a919d1511007e024834f002a007c29a919d0012022c14887c50342041c01d8631050e012c028893d15c1014630c8e431fca3e1c10c8a670b86299201dc487078a0abc218807107b9007e0248291009200548ce8ad314e2012400a919d15d611ec0ac4015803e005462d401f803e0a44024401f802a318400a801f0076036c024828724e201441b8944d181501463bf8c088077005400f804911ce318a00fca89002b012414880151b3a012400f88e7002a0a1c04d8d9e802b01241a780510fca03e400a808b050e140c01d80cf06de36844998d23052e498441e881b064e1dd41128ba280770054281801f00920d3c02887e5021e040c04592710c620a1c4738501001200ec034806b010624cc052909d0a8a150c1f084470c3212c4a028b9a80d70054280801f009249c4028850311ce0a1c01d806906de1c5422685b480d30dbc024834f0fca043c081808b24e218c414388e700121864213881b00d2020c49980a5213a15142a183e1088e50145e08135174901a602488e71b4500ee2808049069e022c0d0812f0076002402c806912aa33ba034c05916662ce41b9847924b9014600a801f00920a1c47392710a020024028806919e235cc6c68cad06e6142487d82251b56209c3be82971a46054c18e40698092007c4738009002a49c41bc834f050e0144318806b00d2024c04dc4b11945024e23d836f1b1e32bc30c8427044a209c3be8461047a301c159840f1fc64adc7e1406b801213cc66e8cf300b211e433540518a1e01446b7806980d212f42588c9080d312f46b34051999e016466b88a519b1007e572801500a206fc024834f116e007c03487e501f201ac691884114f101ae03584b1050e2a6a035cac1108229ea034c50f15a501463478014803f24cc26a886b01161fba00ac0150a5a3d1a00ac0150e3a43ea00ac0490522012400f927100a200546c8927111ce364c14384b119390056004804900d249c400a8d8d11ce363c14384b11935005602488e7009249c400a834301b22fe407c8206802b01249388287002a348c63d84b11a35005600a8d8880d349c4671927111ce339414384b100b10146024801f24e200ec0048b33095e2d8c5b2869b092e056c06c882101f22fe43da84b5077208aa00fc0490522007c1b78aeb0c320aaa00fc049069e00ec0048069070e0e941ad801f0d86131c1628319029e1f7200fc051155a2ac400f8aa680d301ac00483730ae21f5c830842700d21bd467a8cfd01261a5c678406b80920d3c04d838300d61b0c26382c523ca053c1ad87dd063101ae05e836f00920d3c01d806b14ae1f9407c815b1036416405f80d916ee2de492b8287165502fe5bd8b7d24ae0a1c596406b807601aa05ec03b0012294204dc049007600240288a5700d7298400f8a5c80a30d3c3f2853d011650340d080ef02d501260248051186d0126028806b013603840248d4501c202f4028800921f6208441287610f4e212c697808b126602fa070c0e1013602f4028803b0012045c87d8731103611d482e81470116180428c858703de052c0e0916f03ae4d2c580414b80a235120a3cd33168e34c499f81c119fd045e02880e1017a002487d8731104a11d43d38b99199234cc04586010b0e07bc9818bc881c302f402889530e6102fe662869b178a340c1b781d3017d02f6028806b1a71014604d8117001203840a5814d00a2022c05e8933031a30ac0c78146831b022c004818d092218049ca940107ce0f940f7820903ae50e45c1418d86da07ec34d857d1a4501460a6814b01c2026c08b806b00a20634623869b0afa2244612418d86da11d42b987df0f160e6c19887291719053600481171839052e070809b022e01ac0048c1b0296022c05e8c530d3615f44998c268297002403581171836) (ReplayFast.packedGroup 6 0x48e697851f0a2a4c2412682ab0d5604bc30792bb21a5042e06c88d10066351c033818721ed03d607a8aab0ffe2b9207ac8d10066036405c855b01ea339c35a8cc481eb0dc43ff8d991a8a136407086c91a39030e05e807711a201a401d8033021603d40618aab19d202040a540c3817a01a401d8077021603d4468803306e2030c575820d15ce067c08f882d0a3e0782061c8d100d200ec01980d901860204091841d21ee14546b741239a9606640cf40c38186351a085c5110ffe23bc67640f595ca367406c841d1a8901de034803b006626fc50180d90172156c1b88a15263e43dc09186f30dea4984280848d00ba1a443078a35146e419c42490d324a2042c1e7844300ee0b4444f40bd817a002406780f515da01a401d8033001202e405b8cef0012130409685150c1e4dbc6b840f580d200ec05e80cf00ba00240a987ff15e200cc2ad80b901b200243ff80f51aa902f600480bd15d9054e0048cee81eb0db426c803300121ffc07a80e10d9234aa0a6caeb0aba2b920a5cced0b463342061cda1018633a20a4c36910a9048e51d80c31405045e06c8116817b0364034803b001202f4091801d019e33bc019800900ca1e243d3813d1b52020432a8d70810302e42438080827b00246d1412380d200ec00480b7019e33bc00480650f121e9c49a8d9e819f01a40048a3c817b002405b8cef00d2002418b8a3c816f036400ec0091a9900560048b7280172bb4004c0a90016002405b80148013002c59a801d002a0174034800b00120a3c8a68a0309b233a48808cba802b0054054c069000100560058ced003a002c31582850029007600580091989005600580690076008c59a8015001601a401d80a900162aac019800b11da23442888ce9003a339a054c06914050056005800900d200ec662400b81520a2400a87ff0152002c05e80d7051e2b9c88081d9157a2a743438a8a8153002c054873515ce02f406b8014815302a40058a5a8153002c05e8369002a0ccc3ff8ae5062e13641cd88db0f1204bc3d380a90ae502f6004800b1589005603489bf001700cc05e80150246033c199800b003a019c0a5400b819e1ffc05e8033002a048c005855b017203d436080e116d5033e0198015024601a40674015806602f400a87ff027a21a482982b8827b02f400a8033027a00740a48006829735ac28a88fe800f0ccc01980b906d2019447f87830a02145483086f30d22001c6b54149817a035c00a413d802a1ffc05e80d716d600543ff80bd0066156c05c8d990d82038619983690736236c09688ff0f1204bc30785010f4e4aec3d18572802b00cc03480bd002a21a48298c0308c900560198069002a033e067801d146d033e03480bd00e7300c51a4015806602e403480bd002a01cc14280db01c24ec45138509019e23fa070c069017a27c428489d9066223fa039c0bd06d2052c017814901c208f42a7401580e600cc2ad8069017a27448fb801481eb0ccc1b488bd0a22366206bc333121d005600a831708c902f601980bd01ae00763608565093a431c28f84f50886111444f801d06ee179c7bd847081af002442e8116817b00cc03482ad01ae15a41c9886909be42bc9e19053001621b40778167219a02f41838211077d036e24382ae81af00246a380090692045a054caeb15762b9c08f85650d9e23e2028c0b908e609040aa844500a22db2040c155088a01469fc851d078a1084040852b06ed00be829803280130a1c004816d007600bc01188b719d20a4446888a7166e1f5c830842705162c42017c00900a249c401788b715cd00be004805124e205b4148838709ae05840178569275204f4882828b269e1aac31b860901ea155c54d8a73157a02a4545402f8012229c148800900a249c4017850b0fae418421380d7149e29f4a4e94231525035e3eb90610faa1d9414888d1052a508c5258a5302720b22017c8d114c1002614580d70aee052400a80090eb6035c01180db005e053445b89f8829b00bc21382251036482451b92c91411036e00a8291005e22dc52140d7916e005400480d702920384112814d06e628dc93b80db1405053600a89be829300544ff40db8292282206cd2710065035e00a89ce816f4c4c01140a98506026e19384da810f450c8fa81a680cf180424680b90b120f142999103059e019c43e8f7480b7051483a402f80d200bc0118a03050a0022017c03300d200bc09a8869016e21b2017c135006621b407c80d900d200bc51a806909ae017409a803324e221b407c80d9119a04bc02d84df0a9602a482980b9055a09844318155023a026c973806f010e0d440fa89e0805f04d4019886d01f2036497f835920a649c402e84d700d2036c06b8473090e06dc097805b005e27dc130809a805f021c216802e80b728fc130805a829701a451d405d80ba048c0a580490a1600cc2b887d520ba054c938814d261a2cc20a6c50b0ae21f5482e804906da4c340a688bc82a70174091814b0a1615c43ea905d00924c34528414d866e2bfa0a5c1230512008a091c4d700ba142c0b085710fbe1e2c0a58123006649c446880651695048e032812282970a4402e850b0ae2051e3ef813b8f1601945624123806649c424680691a8a025e97f835910da02e409d405d852201a40008a0300d228540198069029a0a3c0a3848d06d2017405c8073012e)))) (q (q (q (ReplayFast.packedGroup 6 0x644187412d825a0cac06440018002506a0a4c0011211051e0008930827b000462b413b80022832030c00100c104d60008d84825b000468b4129800235da091c0011b65047e0008a5e822f000461e410b80022fea083c001177903d60008bca81c3000456540d980022bda06bc0011801033e0008a76819300045f240c38002323205fc001147102f60008d62816f1aac16140a99d523acc1fc8eac8143378c2d28f46812f101470d40838d660cbc76640818aaa4afa03bc001185e1acc635407380023692008c001002101c60008ae880d3000402c801080cf00045f74065993248145b0405d8aa634a202cc0590a764a1202ccaab15ba01644a688270f1620745384059a5222baa028c5f1178901260648071009218942068ffc80931064a3e4047800235b201dd3bf0de500ce63386190c2e314a017c0011b3500960008c5e80470004690401d80022dba00ac6190c2e30d2005c001194d00260008da6800f3524000c0a900022aac004800b0a2a14442808001002a2b4c1b880330002001c24384bb104e1e2c0328287158900560008ae48013001c14380690011002e0348001137d00260048369000222f4199864480132b14000c00900020094024800b002a008c2858515003a011c0338cd2803b002400080250092002c00a80230a16145400e802f00764ec467a808119ad011e0408cd08077307c0408c18802b002c0008049002a008e06c80010092002c017914d21ee007606c80010092002c66240158a22339a005c00b0512001a005c0150002002c19983950012009400e802300ca1e243d3803b09ae01442b9403b8016000403287890f4e00240128395066600740118015114e2db2011c26110da4b6c78d401d802a002c000800700ca1e243d38935003a00ac5b5401d80160074000833306d24fd431b8049001200940b6800700460e3c06a81b725fe21b478d80ef06ba04a418681668047000400580650f121e9c49a801501ae2dd200ec00100160ccc0048025003a36c4829825918d100763ff8000802b0004005833306d20e6c3c09059001200942ad801d0dfa1aac05c80e1001600041b484d9062e347c0048001004a02e4005833306d20e6c3c09059003a1bf435593f50c6e0054003945d018a4fec46d812f0fb6218a00ec0150002002c199836911b604bc26c83170012009409e8d250a3e020405c855b0d921e743f780a103550056000800b06660da41cd87890f4e24d426c8d1d0012000401280b900160ccc1b4839b0f02416400a86fd0d564fd431b87890f4e24d4003945d018a236c09783170ab620446cc801d0a021e3c95d87ef090e11a420f80ec803b0da445e40158002002c199836907361e243d3893509b20c5c00480250ab634ac6d686c901720382005c0d9000e0a240008009004a002c28a80b9002a007406d8d2e803b0a14003401590ba0002005c00106e2002401280070ae20aac3ea87d720ba41843798691001602e44908199002a008c1428c37003a060469190ff00562d42011c55b050a007424e851f0b321b2437284cb02be0f0427d401d808e30ea00ac0b70002269c4688b4b04c2340a005c0010ffe001c6a98619050a30e2000c00700d20004067811704be280c4278424800f007406c800900ba00940058007004600ec00a8369066601943c1878920c21e9c49a8a9d11fe15cc280851508e6165a01dc00900ba00940b6800700e6123401d80730012016402e407380120174012800b000e008c32b80731eaa113464482730292328a039c05d0016001c011850b0982322202ec00b020d00760058a9a802b3224005c00b0522002c0048015004a001c011801d091a0174562836900ca1e0c8308123098101760a3893515c900760058009002a00940b68007003a002c004801500b300940b680070046017497f886d0c6a0d6402c89350ae214546cc8d69061200fc04140598fbe1e2c032885c80170054005800700460164039820d105a20cc83087a7001200942b885730a2a11cc04b807715b1025e239811f00ef0dc43454073802a0534005405980b2002400a92710049016600a800b000e008c02c820d027620d202cc0090cae0054012816d0016001c01190531eaa18fc2ca8c610ffe22e415c84730075005609a80d90016001c0118069006600542468a1500e600ee1398096802b20fc0bc8a148017002c00480cf004a49c400a401d84e6123404b4015802a00240678025000e008c00e80650f121e9c45382731b4500560038023019e1ffc0048d9e800f00540038a5a802b001c034803b166a00cc05c80d900ee016400a800700120dc45a584c1066604b428a93f50c1e05749b78b5680ef0164003806900761b1c59a4059800e02fa00ac015000f01dc54d803300ee02f40618557020e016406c80b9000e020407a848d0216019444b80e08217127402c8371190a147c28a82ab0ae2183c0a587d481eb01641b88c89083a136407086c91a45001e06c80770186041c4688059000e322a061c10700b21ffc6514077817a01a401d803300ee030c24680f502162aac1b88291158a4c7c87b81238d161454569410b80d200ec05e807701ea234401980d9021633a4662808106da43dc28a8cd0821700cc05c80d900d200ec05e8077018603d424683710216020424e812321ee019409685010f02183c0a5d2512649) (ReplayFast.packedGroup 6 0x25e70c84011fdd024e01083d306b21c1a048d049208e1994819405980224c64038401f8a6e007a028c0910126323a00fc01f023200442a88113051e0a1414580f1012e11cc247805901ee34bc6a6809100a219b207bc01f0232044c034405980b2352a04bc01f0232160c008401f803e025c074858301ed025e00f8077050a041404b848f0346066c88e80ed068e45da082c01f01ef1dc4008401f820e03dc082810b0916007a085c28f0516041c07b8013001e041403b81a30336042c1a391ff02d5042e02e81211a95041e2a8810481ef03dc082c01100ee51aa07bc57f0a92133c26685c9250a0f5a07ac54722f102f62a9884524a2152c92740af8a8e3bba045c5532816463a03bc92501ca03ac045828f015e01cc07a847d085602f403b8f3e81eb022c1478073008e02bc07580771e7217c403340af80220dec06f80eb0116021403f80af020a0a8c1a682df12f22662079c56106c208b4118889923b902661f490990bce030201ed29705e60772016cced02022bba015c01100ba00ac0a48285050e001c05f802500ce0cdc12c402b830e00ac32e939a80573d5414288cd09be13c42a585430cba20a402e8099213600ac03191fd011a010c01e846f092a01dc1db402b919a137c278865d00ba02648fe84fd230a00ac0b4849505e609d40eb80ce80574614015853f005a0c8c1a0827503ae03d408580d7020e0db4a1d405d80ba03cc07b807081e7017400840c5869a004203bc4770269017629d865d0132031403280f3240a195c02e87410242049486080772272160c07480eb23d201641a6947505ae43540d3812f0282066431f844d0a0a367a0cccff3080a38720a1c63f1a4905067ca900104ca3a02097c12f02820fec71c8df904ca36ea0a0ce231f92084c7ce412f88220fdc7148df504ca36e203bc741019a038c06f915700ee0162092d2c505d2038c2a291268243238c46b805881e71f2c29d9189019a42bc0a183c3240a26041c9856324061c249a785830b220f4c19d82d6818b031403692050cba0a4a062c199018a14ec1088582818b01b491b922301e61fec3fe905920c234e4062941d0b662a92079c099028219740368065012603cc333861700da34e2079c4771a7103160928ac88133011c0368d2f01e60314023809903560772079c047018a216c684816d008e019406290af0ac60e4c9e192050cba0cb4384934f0626182c079836506ce0bb2062c1b3008e019431f80c5024204bc2b18099037a281c0ee855309160174933857b0a02289451187010d66125c92f41bd837a06cc023806506da06fc1cc878120b2495a0dfc1bf037a031419693b1184906fe0de80c5037e0cb419b8bb6837f011c91b81bd0366031455b836d073250ec3c18ad720c214944a6805d15a106ce02381b3246e2b6a0d9cc4f018a343c0de809910b228a2062c1bd1ae2011c1c5830b018a01943cb8353090904860de81b3008e158c0dc80d103760e2c6b88ad30aaa0b049338cd11a1204846b541bd808e01b469741b3808e158c07181b8813302640234141813217c40a081a780ca14ec02e8bf317be18fc0cfc477078d05060368bc4813301b46978bd30a7601749118d091aba0db430b885080db01b499580e30be501b699580d100be48142b1865d028243cc44d828b269e234c2f2820b0b22244c38d9203119e07a430183d300da14ec1a786ee80db1c6c04c93a900da00040ee812713d202340008211074637941da891714d9050699580c5000201941458aed0c7e31c454440658d9a019204bc5630a5d01960d38065240a2a6a032c06510fe48146524065812e481424b819f13fe141c489856307264f0c90281af192606ac03283bb1536155491b82c11816050463a41ab89161f9a0cfc497012e48144ff8ca90a0e05840de8c7518fa162c54d4097812e48146548199033e48140d58ca503922a6a0d5d205035632249118969122a20b20d5c0011535069e9028ca2812f025c90289131925067e0d78064812f025c0d788d300c9025e04b92050ac6480c651409788920fcc32e90af0286462406683c3110601b490284a90776185c29d9105269e164430383d31fe2025c7ff41998a76017203bc34d04c501166308a8906fa01dc07b82f3242a07740cf81a5240a01140cc41a58c6204f47a94199980a303c09c8198833f0db42424199980a303c60686b3033101de5448c6100ee0df497f8153114501de544836d18c20e741b6848506fa1e043c1905d20b241840d886fd129a04bc355819f0f9a01dc94b92ff18aa1adc0ee419fa5fe30220c8c5070321067646982ba8333167c37e41918666040448d418fa756258c104418d8c2e31420c3c00100e10606143800a82f747ac93e91ef2332080a0bcc203234e50120b3c58f25e1057e75d8ee702e23f9a0adc1eb0c32187c6cb41598c322a1a0a9c6170c322c620a3c91116cd02c6547861f15c101be1b7822503a61d44121400180021c5c2528010802f3c546ef817b1d3500060a9800102b2424a000c017014a02c414592710e2e18ec0ac8dfb2312150c85d80ef02ce01bc14382910cae000409e86311f6e051c011415981ba005e1c28379034a06ac2a18dfb0376033400b810f13d1054e38b83791112054c0d281ab0a8637ec066865b0021054e05880a501ba077a0a6c06906a102f613e80bc8297)) (q (ReplayFast.packedGroup 6 0x2c2c0e98b2080bb017430c8617171101766c3861f1725016613d917e80ab024432f86610cc64112029c37300a3186417b86f4805719740c3802b009f0014149402b80864ec411d802b030e0382015c65d04ee0e3c06a81b709be06942a5802b106e21b417980b902aa01548984043800a009201bc45f1475009e01083ff1c690086006801f082a0ff4712401f8832105c0f6400d930e3d9c20d840520210016002801f051e0a2c006905300e100360ee8007001a0cdc033400d86da0e5c3c1906100e6253409a4005800a18dc0069105001a001491b828f15d60484032400d850a0a3c05d8005006e009c0ae828b00a20cdc02180210b06122c00640438a0214e4292842d089a01e409b84a326190036006858301d603a4247842d00f236dc6ea8ddb08aa103c6ef847d1bb9009e01b80050c6e02ec91b801f051e0a141458561004e0ce490180c112262d7c0b28099009e010c2c180eb006201649db82d303ad010e2bc81130dae1b6c021404fa2ea48fc07586d70db64eda01bc005051e00dc31b910517e2019431f8bf2806f0a2c142828f000a02ec01b8bc502ba013c2a9848b24ce092c226404f97e22eb40064037800a18dc05d923705161584013833901ed003608c8d86800b013c010828f050a0014239803700a601747a5913d001a030202ec28f050a45ac02e8f4c80c345ac02ec91323a1014e1f980531e4e0174791405387e610341fa805322d601848e88ddc80c317648708f3080a73d2c6f091711e6900de0278005006e3d54205805317a611cc205805300c20a14147916b0fce428c6ae84ed089e09546ef821d1ded0186142828f22d6008407280bd0fce3572029c473227900de002847300423c9c89e8021051e0a14145805300c2375401b8bc317b619944514061850a0a3c8b5847301ca3af405e8eff1aba46b42dc80611e39014e20c83ff1baa438478e4005809e1584010828f050a00147938f1f22d603ac247833b1baa3c8c01b8bd3083613f4790918109ca15e496880ac806f087410f82171dda3c2c0668efe800b00840538053227a0a14147916b000a474479c4005800a104c1fc8dd921c23cb2002c285051e45ac11d80b31c9e05dc01b8f01017a16bc3c987990e5a1cac0518005011e39c406f8dd9042e01ea05ec449214609f2059c23b01ca095406e8dd91de239c410e849a80a7029c245848f050a0a3c8b585a101d60cec00f9237017603a4071805301660a2c05e40cd849e094c182923a817b123c24581051add02ce20987f5081e46042f38ddb046a18240e54053867637747288e7300a610443fa80b31e81014e19d8ddd00a608ec6ae84551e92095c97c891d03ae1c9a059d181216e0bc428d84b3025d029e0278561051e3cf407580e901c6122c2478de11caa39dc05384131e9600c438140a780a608ec6ae84551e9e095c77c8727041e087478392f71e95013e142828f2735008602780210b0502862a291a4804314e429880208087231c0838f131e1a0ffc59e4021809e00840728043017a0f52010c04f00420a1429880f107aa472c3b7404f809e123c24590c501d602ec91b801f050a14c41e983d51142437c2c7800f21ba0522027c0eb01760284245848f218a03a40758021017648dc00f804f101e0f541eb85510b9215fc8ff854902ca133c449861306f6256a027c04d076245740bf831123fe0f4c86f92a28043007c2b1804f01d2038c245848f061606e489c90c506c205ac1c58021101e47fc4f4404f814e158c2bd88d3009e02ec91b82850476160c89e81930a4a1b8c1e983d508c6228450285ab0b1e003c86e81d70219029e469804f0ac602ec2bd816f0b8a02cc05380cd02d60c2a0b7c8f307b60f4c026853902fd02ce2b1857b009e02ec91b8285047616ac2c785bf0b9202cc444844b2592078c85490dd009a010c6f2810d876a3a3c7518dc91d62076c75a40b38b8a013c2b180bb003e0434059804d008605ac0bf81bb0a4a27a2086c5630af6234c89e83d4809f158c12a824f04a617340278ccb0b0a449c0c980ed019a034444e8817036a043449540bb803e07742458553017605bc07a846882df007c0be816e8327037c21481b882fb234c0ee416f803e0774142816f091602ec0b9858282ef09fc75e80ec82e714c429c91110ede0f620b7c01f03ba122c2a980bb0c52460a0b5c359272105a61d88192812f025c43b86110b61052609381d70d1905067628ddf02de3a6a097cec302de3a62095cedd1db60fd476a41259b8237142058dc681ef29a4535832d14ea03dc5254113866e042e1978ab4820f3afc90d93b681ef0db427f40938dd200c4377405982ee01640b7817d1d8101666ed81731b95007e07b80590bae0a3c00f8093246e2baa079cde517e1024e1478072803f007c02c408b8abe13d42a2920e80ef1d1c8e0801b001e06840cd834d0255007e083810b0226007c0cf405da2d6474200fc107050a01dc00f80f700ba022c91b828f0c6e03cc04981218c7e2bb2079c285246e2a6a049c56101820ce407980312132024c16b41199b1218fc64c4113850a01dc00f80f700ba022c91b8adc821748dc1458ac4820f017407b801f00ee0a14145808b020b34bc1b684351ab9022e24580bb1252022c0768705249903de29d805881e3122c05d88d301da1c1405e409790ee025c20683f51c49) (ReplayFast.packedGroup 6 0xf8c143800500ce304c9f58c0480cf00044898079003a052c01b8291000a186403380eb091618c471e404380861b9a033c00101ea160c00e861906e6125c1ba834b074a0d7c489812f050e001437b88210f6a4abc25a80f9018202041738009153100760008291050e00148f88ba3182248b42f992690a6232c45008cad00ce33b4274801c80cf0dcc0e9833502021a6c391822e803b32d45008cb117460dd41f1834b0e36059464183a5003a0d7c36a804381564da201bc28700020dd4002834b074a0d7c17c86dd0b0600ae07491ed153500960008005004a18fc0158375069648b41d286dd035900be1a5922d0dba52ba015c0050522009431f8c6117e20004143806123de33b40e991f121e648b493486e3006e0cd47b5402580020a1c03090f3052200145f98da918c6009411291ef19de0dbc0e9802b0286244c1a292f3004609447b4402b85d607c48fd8ee8804b0004143806121e618fc5f983e31a4a47ec0f880050002197448992f31f72008e30c8c62802314c429c924c801346145ad825b0ec5001e82c905d261a06c437e8c5b016e3172000c0110002001c0358070800f058c0ee8043000e002446280c880130cdc0114007800a00940a9807300220004003806b02d6097c258845301b1001e002816302a604f41b986f510461d4c00880010542001c0c080c301c20e241be9163068218bc1114007800a058c0a9813d005e0dcc37a88230ea601cc015801100020a84254825f1312074400380e106ea0cf405d80cf11fa1c8405680d70c6e236489a400780220df4002816302a604f401783730dea208c3a98073131207440ee88210f6a00ac00082a10962001c19e80bb05c203e40848691255e019c005800880cf254436181228003010c0008163000e008c462812c8047246409a4001852201cc01580230002047a011c005004a00bc0028163052204f40338181044a01cc1b986f510461d4c3c68989006a206c3ba8755038a02cc39086390c7a008c063c29f05360a74063416382c601c20b7d0db23f64d4c04b40d79036416406b87210c7e036206bd25701ad05ae0c0800682c70bcc008415d8bc23cda0aac373151100be0178011242a01c20a9c291000d03160cb80c501d6160a083c547020d039e0698866803f06542aa81a906b61fa40cb80e7014a028400f40478822011a0a5c5f1008d05262098046828f103c023413b8816011a097c50d008d04ae28280468253101c0234125880a011a090c403008d04461fd8046821b0fdc02340bf87ea011a05ec3df008d020e20d8046803b04e4041400180020072056c33d0179018633a806080db01b4015406580ca00aa03ec373047100fe2aa87e9007e41e2010c5bf1305002e09080110aca22dc090802106460d0403e9299090618dc14780ad000e0e5c3c087550046002c033928700490086010807da55222dc02740218042120c953812b271900860908021022201c2010c12100e2048403e852908ba01cc45b802b0042001c011801d10f602fa03ec6c109064a9c1af8359021a01f419d84830d824aa445b86e70256013a086d47326c101f6092852d254e0d641af84832202011c090807d116e1b0409486e70bee04ec086412b8c92129a094c5dd28e6072c3238602824b4a9c1ac835f09061b0422e86ed0bba51cc30141218a4a0ce4360920f0116244c8438884822f144c0234113800221fc93b8164811b054c0a3406380c64ebc3fc81628037068c0bf81dc8027004c00d808c8093012421c8046821b3f5c7e3840b1fc103de23b80468133049c016804701321f4448b407980f2011a006c437001a011a06ac3ed26be025e2198097008d033616b804681830eec023408789f21bb2023cad3010e49c404380cd008e0a448f89269144e000404a8555241e0302066c0cd008d021e0438d2e819b48dc32e86311ea6185c30c8c4281830a1c93b8657085a059459e8ec6810f0304023808701aa033404380d5008e216c6848ad3246e22fc0ce8c4d144e2d741b5832d09fd035602388c315a503366bc852501a9030600280cc810f35c404380051889021e9d88087008e24046b740879ade011c91c80471ade030404380f703ba12244e540f7808e124c08680f7160504360238493066e0db49fa8f1b0c6e1b8c33f860f114503de5ec8ad2810f043404380f717ad04360608a2081ef011c298808717aa064407b8ad28183011c9488d6e810f0cdc1b684ff02522b4c2aa923701ee0ab404383172606030207bc10d066e03da086c36d09fe0304669891905e6358207bcbd706da13fc5d382f3007a0cdc91b8b87118a2f4204cc12501323aa420c8eaa8133104c2068eb28123049c0b2831f01320242054c4511d19026604c80a902e223aa054c0f70151041e2a5857e820b0ec48af40f781ee3abc1fa8eaa81ef0ffc07b409981323b7476983f91db103de2058ea681e3483c8c040d5977e35745d68d6e819b4ec462240c195ae48dc62440bd85420e0c0ba40bb86ea0612059c1d50d2e187411c40ad86da0dcc08b4059a0c21d3c1b986f727260912013c37303aa1874122402186fa0a841c68deb0d9e23648bf831b0bd201649b5401f80fe052a006c00d0042007c0138e22814f122c23584c51291028e1eb83d50b9209aa04cc12b08160ffc768409182ca201c59e8e88811f074ca1a407b99da))) (q (q (ReplayFast.packedGroup 6 0x94015c48f0a450096000926900020024948804f0a7603ac0d0801b02a200ac0c7827122de0094136859b0b1e108c2f186eb02ae1aa2015c0010a7603ac948920f012600ac36980eb000a000494886310a764edc02e8ddf1e92020c7a1402d83ba000401680e924d100b60ee8037005900e608187e8806f2494000402d80020774005853b0342015c0049291009e006c07780d301da123c000853b00364a4404984c90059007603c8bc480170004002801d00162a2200ec0010ac6211401b8039003a2baa01cc0010017002c5ec40378002124c5ec8009006e488c0ee8ac500720cdc53840378002124c5ec80092522077401b8ac50073246456e4037806e042c5354037866e0cb4534401d803a019201ac009158900be01b80b0802b00240028015187e186430f8d86805b3cac7a380471bc500ae2a18545010d00462a9858101ea160c9288763009a0042001c00301fa1b12012c3150071008e79f8f2b027602fc0ae8f4c803b1974004825f009d002e00085550ac603a4071886480130a440008287000a244c00591f1245a17cc07a8531003a234c004802301ca02d40128b5b07b2163c2df802b068a4842015c20503ae2fc200ec00500160a4400091f10be63184916853124d2244c00e828703ba00ac1bc91e9241a49dc69180a50b3a044c04f80dd01ca03e40b7802d19da0a5c194806f17e100b693b8555012a48341bc834b0d7a49cc03a835f0bc2010c16e80f28057000400591f124d207741488d87000a17cc630922d0a62244c01580e501be004c03185a726564f8c016837506964f1c020402da33233b40168efb015201ec0e988f68057000400591f124d2077491685310be6244c14880050056472ca4890c101aa025c01780988057000400591f124d2077414880050c6248b429885f312260a1c076802b230a0f4c1ea90df08c6163c2e4800f0e0a437402f871b13d233b40168345056e379402e402b80020a1c1488913001647c491685f3000a18c407680350d1249a40ee8531003a025c015871b01a20262015c631011a00aa01acd870a6206bc38283d504f900ae03090f303123d3a005c06d0002244c1488287000a002c24581ab108a17cc2c180f50cae14c401180e5016a009447083d90b7e0152012c16725e6493401540238aa6122c3b1846d0b8a05ca005c001122600741488287000a002c012863f0cae008c2398035029619b2011c29100160a1c32b80050c6200042c180230dc60152011c0050002007414886310016009414386570b06012c2f9863f00da244c02886d723de008c8fd805306f247a407280351ba23c5a029c06d000217cc93480050522244c00580250b06007431882870cae012c02886d70046059429881dd0c7e049c0af40238a6249a41c19277243a008c1ad81050635014600282910c62002c143865700a9012e1ba834b074a0d7c02a86dd05f1008e0ee8631024e008c1a28165028200de30b8158804718c400b805d09e601e419a8e1080170004879828710b615841c391a109d2485c04a800b1136008c036891305220014030916b03d20f4c01b80eb24d2160c0ee86db012100de31880370077075c02e40378dc22eea012c291000a18c40008913050e056c0128657006e40bc07491ed15d900de07b8d88804b0074011800112260a1c0028d25004a318c5f983e3068a052c677817b03a63e02011c001122600741488287000a0bac011855f0a4a002c8ff85f3274a211407586310cae00dc0ad803b004a04645f98d9f0dc203040f891851f2d00ee7db81f117e500de31f8035029607c47d98fad1bfe437c0238f98806b18fc318805d2091008e011806d000a2c6c011806d160e000403680230c320bac489801d03e200d407b837300a22d840d58b72806b0004489814b006a00044898291050e0014318816725e6122c1028fa2806b052c0368287000200d407491ed14b500d681591fb1f49008e01182eb0002244c00e8291050e001462e87c917da0dcc30c81f100a2368c0d5856121e60e1c8d0863100c23ec2011c01d00020014011803503e2012c00080370b0614c46cf809515c900de00080e923da2b948f6921715d900d65f58b8b0a62485c30c858317e611cc3354023827e0004489801d05220a1c002812b004602244228637092e195c44d84e90d56138c3dd87bf0f8641843ac876d006a4a1c04d8c1c806b01742f58baa80470074002800121e6008c5f980531715008e09f800121e600dc00e81f10096019c00e863d0c720bac01d8225000a008c6778991004a0dcc059837506960e941af804300b21a443ab86f727d201f440d8035018e1dd2033c01d000243cc09f8037009600ec112800504d21d5c0118cef06ea0d2c9e38058809718fc181403b800a318a01bc4970002244c095801d000a0a5c01d814b03e20c9c17e87690ed61d2c3de822109c6074c01b403b803a00140258b9506e21a6c01d404b933e2fca01bc6b318c500ae1f48096803b0004143801d10fe2a6a00ec287194a0004143801d005649a200ec28713fe00044898287025e007401b8b9b0002019c1438005194631d429881d300963dfa033c287000a302a01bc28702c231d200ec01d00da00044898287000a0dd41f1834b09d200dc0b283a506be010c34886a700d6019c5d293eb172d01ae5ce814b165604dc771406789d2) (ReplayFast.packedGroup 6 0x3c2a080030cba000400e8013017221b4053801500260024006804e803b000c32e80050c62012c7a9401b83560002001c0130036004c90a8015002233a400a800b00220004009801d000649945bd401d8002004c00a801124ca36d2001c017073e1e0c3af878120b241741b68011001e21ec28b81b10dfe071409881330ba60074302861d00061dd414c86ca80070d54113823f057e000c15e401da0c20ac437882290d06163200cc01f0027004400a80091a8e000400e8013002a006417987eb01d214e44bd8022803300540088ce918060062009c017000248e4009401d802a00445734019802a00446cc4013802a004400280130e99005e0088009002a351a009c0011226004400a8d99001e045c0098ddb00f22fb200ac015000248e400a80010abe005c8c780010b060014318800f0002123c7a3811700663d4a00bd1ff0001005629280008027003c0b6800101ca004c01f4011801e005c125800f002e006419b833300020054144800b000a292c57d8afd15fe00443f58b05013e1c3a00cc00f002e0db427f800b14b6003c00b836d09fe002c00080050022032c5b0861f1635005e00a80012472005c0048ac5002a002400088c31a99005e28080150512002401a8017003a322200bc00f003204dc0d887370f66005c004886d05e603e4662888b045e009200ec00f0032005c0048005000230dc09b81b10e721c7c39b874f0a02089449d8d45178a34e424b88730ef2138435886ad087a10fc29c801d017a009c07f80fb0ee5007e9328000802f0004932801589ae003c002801f004200a40158015005e000401685390a620014010802b0c62003c00f813709ae002c018816d1d8a0ec497d9107002d00c6007816d00160004040897b02123b144be8052805f00040168539000a00ac318800f003e04dc26b816d001600bc0b48ec4805b0164016402f805600a4010801f09ae003c0028015802a056c986804520ba2502016c05f001e0084015812f000a18c400080e90fd6010c7a1402b80420bcc00f800f000a00d4986867b135500a60008561108a001401086310052135c005800f02da000442d8165003e04dc0178ec4805300042aa87eb01d245d2010c009009e003c00f80010496135c01480210a6200ac7a9800d8036003c0b680050c62059c00692ff017221b406d90bd01be0d641ae811d0fee0a02015c0010c1e005405c8948801b000429880050c62059c24580b901b60032010c02100123312010c0290042003c00092b100220052014c005001e007c0aa803509fe0cdc1998a66803b04dc98687390e6600740c14025998e0cd45e340218012351200fc00b14b6007c007800b000a0064010808d10c100860088000803f002c00480050002007c5a88b1514aa18642aa82f30582020408d87eb06e618c45a480e901ca45d45a98745289a2cec592834103fe05e4580401f803e008415080250016296a012c00f0016001400082f3242a02041be87eb011a2dac07c809f01d2039428384972866208441187b50ea612e425b869107720b840e881c3048e012458c853901810086005800f003e001401082f3011a228a010c4d702da0594529832d02723b3a00fc3230682003c0058005003e0bcc04680ca803f2984544885914a5003697283e90019006e90b8000801f000400d853b0002003c4df8011891621b405c801080370004942800e8033002c0048b4a801f002400081dd003e009401080190052017c24780eb0926038c027893300d2003c00a802b0fde006a015c0cd101e014200dd0992302479c408400f801e4304066804d068e006a014c0010b060004004848f01d6124c0718031009e0e2442d834723fa505414082010c0616f40494019800200242aa802b23d21fa401c835b021e4a441a3804f27a2034c0148107003100ae459800101be0394075808500fe47a401c80af00520d7404e4025803e00040ee80250a7601fc07580e501be000400280a1015e00ac1e181c700b500ae19f82a1013a219c1b0835d0082062c9ec402583ba007c19f80210342006c0a78145022a071c02f8009000203a4249804f020e039a010c05503b9007e00081dd0a76009400081dd004200f402f848f01d2124c07180010fd247a41ae836706b2001431892a50e2603e400f85550646002c004804f117e00ec29385e1005a00dc00a808d00ba13cc0ad829712be00ac1cc403b8002155406687ef01e20a02015c21b011e1e0a010c001004200ac01080250002077494880c523fe00ec0188077011500ee00091ff252203140028631007600bc023403b818a001431891850e260f541e9819b001e163c86c90b9007601460308051024204a471b40519c4e020c80c4021804a077402c800100be01446858005092618c4075800b00120d340a680150042015c01684c900c5015e0cd80570145018e90b86e504d602ac4c140218dbe008413590de80a30014000805f092618c400480eb069a053400a80470bc20142030ce3d206e049480e405f8b06000202cc5d70001015629d800080a7377c79281111e6501466f18f2b02223cda023c0471c6e386c0a38e3c808f011c7ff80832009011e0a48047206d00b6389802c809718640c64043800a00ba01bcd230c2e3442016c02d1c4e38dc0868e1a805b00b47ff81251fe100b602381112031009600081dd005a)) (q (ReplayFast.packedGroup 1 0x545738017002612a400a8011001e002c0028001242a0db40018b1f183e0ccc1cb8781003231b45d68c550036001c6374003802e004c90a80150022) (ReplayFast.packedGroup 0 0x22))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27527 : (runProg 6 (evenMask 217) (s27527,get4 s27527 0) p27527).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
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
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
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
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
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
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4089 := (m.poolC true [11, 38] [16] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4157 := (m.poolC true [13, 38] [16] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4287 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4337 := (m.poolC true [21, 38] [16] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 62] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4645 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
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
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h14 h16 h31 h39 h46 h47 h62 h64 h72 h80 h84 h88 h103 h124 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u126 := (R u62 Z3158 62)
  have u13 := (R (R (R (R Z6345 u16 16) u64 64) u80 80) u128 128)
  have u77 := (R (R (R (R Z6346 u16 16) u64 64) u80 80) u128 128)
  have u125 := (R (R (R (R Z6348 u16 16) u64 64) u80 80) u128 128)
  have good : Claims4 f s27527 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3830,Z7750,(R u1 Z4 1)⟩,⟨Z980,Z4975,Z980,Z980⟩,⟨Z1825,(R Z5411 u84 84),Z1825,Z1825⟩,⟨(R u124 Z2671 124),Z6815,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨(R u72 Z174 72),(R Z4163 u14 14),(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1200,(R Z5090 u14 14),Z1200,Z1200⟩,⟨(R (R Z2054 u8 8) u39 39),Z5526,(R (R Z2054 u8 8) u39 39),(R (R Z2054 u8 8) u39 39)⟩,⟨Z2893,Z7130,Z2893,Z2893⟩⟩,⟨⟨Z475,Z4428,Z475,Z475⟩,⟨(R Z1383 u31 31),(R Z5197 u84 84),(R Z1383 u31 31),(R Z1383 u31 31)⟩,⟨Z2242,Z5654,Z2242,Z2242⟩,⟨(R (R (R Z3237 u31 31) u47 47) u61 61),(R (R Z7415 u16 16) u80 80),(R (R (R Z3237 u31 31) u47 47) u61 61),(R (R (R Z3237 u31 31) u47 47) u61 61)⟩⟩,⟨⟨Z585,(R (R Z4624 u39 39) u103 103),Z585,Z585⟩,⟨(R Z1552 u126 126),(R Z5314 u84 84),(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R (R Z2485 u80 80) u128 128),(R (R Z5789 u39 39) u103 103),(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩,⟨Z3614,Z7552,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3876,(R (R Z7790 u64 64) u128 128),(R u65 Z28 65)⟩,⟨(R Z1011 u24 24),(R (R Z5013 u39 39) u103 103),(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z1849,Z5439,Z1849,Z1849⟩,⟨Z2757,Z6848,Z2757,Z2757⟩⟩,⟨⟨Z266,Z4219,Z266,Z266⟩,⟨(R u93 Z1281 93),(R Z5111 u14 14),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2116 109),Z5558,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 Z2976 124),Z7210,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z505,(R (R Z4483 u39 39) u103 103),Z505,Z505⟩,⟨Z1412,Z5218,Z1412,Z1412⟩,⟨Z2272,(R (R Z5682 u39 39) u103 103),Z2272,Z2272⟩,⟨Z3335,(R (R Z7446 u16 16) u80 80),Z3335,Z3335⟩⟩,⟨⟨(R Z616 u80 80),Z4671,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u88 Z1637 88),(R Z5335 u84 84),(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R u113 Z2515 113),(R (R Z5824 u39 39) u103 103),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3665,(R (R Z7604 u64 64) u128 128),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4064,(R (R Z7831 u64 64) u128 128),(R u65 Z64 65)⟩,⟨Z1114,Z5041,Z1114,Z1114⟩,⟨(R Z1894 u39 39),Z5463,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2802,Z6874,Z2802,Z2802⟩⟩,⟨⟨Z293,(R Z4275 u84 84),Z293,Z293⟩,⟨Z1330,(R Z5137 u14 14),Z1330,Z1330⟩,⟨Z2175,Z5597,Z2175,Z2175⟩,⟨(R u124 Z3031 124),(R (R Z7300 u16 16) u80 80),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z536,(R (R Z4524 u39 39) u103 103),Z536,Z536⟩,⟨(R u124 Z1443 124),(R (R Z5250 u39 39) u103 103),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R (R (R (R u45 (R Z2312 u13 13) 45) u46 46) u47 47) u61 61),Z5721,(R (R (R (R u45 (R Z2312 u13 13) 45) u46 46) u47 47) u61 61),(R (R (R (R u45 (R Z2312 u13 13) 45) u46 46) u47 47) u61 61)⟩,⟨Z3489,(R (R Z7468 u16 16) u80 80),Z3489,Z3489⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4914 u14 14),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1736,(R Z5362 u84 84),Z1736,Z1736⟩,⟨(R u113 Z2552 113),Z6754,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3722,Z7691,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4119,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1161,(R Z5069 u14 14),Z1161,Z1161⟩,⟨Z1956,(R (R Z5484 u39 39) u103 103),Z1956,Z1956⟩,⟨Z2843,(R (R Z6991 u64 64) u128 128),Z2843,Z2843⟩⟩,⟨⟨(R u72 Z386 72),Z4327,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨Z1355,(R Z5161 u14 14),Z1355,Z1355⟩,⟨(R Z2211 u47 47),Z5620,(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨(R u124 Z3094 124),(R (R Z7382 u64 64) u128 128),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨Z559,Z4585,Z559,Z559⟩,⟨(R u93 Z1490 93),(R (R Z5277 u39 39) u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2411 109),Z5755,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3566,Z7496,Z3566,Z3566⟩⟩,⟨⟨Z926,(R Z4942 u84 84),Z926,Z926⟩,⟨(R Z1788 u39 39),(R Z5383 u84 84),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2604 113),(R (R Z6789 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3765,(R (R Z7722 u64 64) u128 128),Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3848,(R (R Z7762 u64 64) u128 128),(R u1 Z15 1)⟩,⟨(R Z986 u84 84),(R (R Z4994 u39 39) u103 103),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1829,Z5422,Z1829,Z1829⟩,⟨(R u113 Z2719 113),Z6831,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z182,(R Z4175 u14 14),Z182,Z182⟩,⟨(R u88 (R u72 Z1237 72) 88),(R (R (R Z5094 u14 14) u39 39) u103 103),(R u88 (R u72 Z1237 72) 88),(R u88 (R u72 Z1237 72) 88)⟩,⟨Z2070,(R (R Z5534 u39 39) u103 103),Z2070,Z2070⟩,⟨(R u113 Z2927 113),(R (R Z7173 u16 16) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z491,Z4436,Z491,Z491⟩,⟨Z1391,(R Z5203 u84 84),Z1391,Z1391⟩,⟨Z2247,(R (R Z5664 u39 39) u103 103),Z2247,Z2247⟩,⟨(R (R Z3261 u125 125) u128 128),(R (R (R (R Z7422 u16 16) u64 64) u80 80) u128 128),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R Z591 u16 16),(R (R Z4632 u39 39) u103 103),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u93 Z1590 93),(R Z5318 u84 84),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2497 49),(R (R Z5795 u39 39) u103 103),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3618,(R (R Z7563 u64 64) u128 128),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3880,(R (R Z7802 u64 64) u128 128),(R u65 Z34 65)⟩,⟨(R u29 Z1051 29),Z5020,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1859,(R (R Z5446 u39 39) u103 103),Z1859,Z1859⟩,⟨Z2779,Z6852,Z2779,Z2779⟩⟩,⟨⟨(R u72 Z277 72),Z4227,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R u93 Z1293 93),(R Z5118 u14 14),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2136,(R (R Z5565 u39 39) u103 103),Z2136,Z2136⟩,⟨(R Z2997 u126 126),Z7249,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z509,Z4492,Z509,Z509⟩,⟨Z1416,(R (R Z5227 u39 39) u103 103),Z1416,Z1416⟩,⟨(R u124 Z2276 124),Z5689,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3357,(R (R Z7450 u16 16) u80 80),Z3357,Z3357⟩⟩,⟨⟨(R (R Z720 u77 77) u80 80),Z4691,(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5343 u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2521 113),(R (R Z5834 u39 39) u103 103),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3689,Z7612,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4080,(R (R Z7845 u64 64) u128 128),(R u65 Z68 65)⟩,⟨(R Z1119 u24 24),Z5053,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1924,Z5467,Z1924,Z1924⟩,⟨Z2818,(R (R Z6900 u64 64) u128 128),Z2818,Z2818⟩⟩,⟨⟨Z317,(R Z4288 u84 84),Z317,Z317⟩,⟨Z1341,(R Z5142 u14 14),Z1341,Z1341⟩,⟨Z2182,Z5602,Z2182,Z2182⟩,⟨(R u124 Z3035 124),(R (R (R (R Z7306 u16 16) u64 64) u80 80) u128 128),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z543,Z4532,Z543,Z543⟩,⟨Z1451,Z5259,Z1451,Z1451⟩,⟨(R u109 Z2318 109),(R (R Z5727 u39 39) u103 103),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3498,(R (R Z7474 u16 16) u80 80),Z3498,Z3498⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4922,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1751,(R Z5367 u84 84),Z1751,Z1751⟩,⟨(R u113 Z2556 113),(R (R Z6763 u64 64) u128 128),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3733,Z7698,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4131 u14 14),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R Z1170 u24 24) u31 31),(R (R Z5076 u14 14) u84 84),(R (R Z1170 u24 24) u31 31),(R (R Z1170 u24 24) u31 31)⟩,⟨Z1972,Z5493,Z1972,Z1972⟩,⟨(R (R Z2862 u24 24) u64 64),Z7009,(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨(R u88 (R u72 Z395 72) 88),(R (R Z4337 u39 39) u103 103),(R u88 (R u72 Z395 72) 88),(R u88 (R u72 Z395 72) 88)⟩,⟨Z1359,(R (R (R Z5167 u14 14) u39 39) u103 103),Z1359,Z1359⟩,⟨Z2220,(R (R Z5626 u39 39) u103 103),Z2220,Z2220⟩,⟨(R (R u124 Z3101 124) u128 128),(R (R Z7398 u16 16) u80 80),(R (R u124 Z3101 124) u128 128),(R (R u124 Z3101 124) u128 128)⟩⟩,⟨⟨Z563,(R (R Z4591 u39 39) u103 103),Z563,Z563⟩,⟨(R u29 Z1501 29),Z5284,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2424 109),(R (R Z5761 u39 39) u103 103),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3577,Z7517,Z3577,Z3577⟩⟩,⟨⟨(R Z931 u84 84),(R Z4947 u84 84),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R Z1812 u103 103),(R Z5389 u84 84),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2614 113),Z6799,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3773,(R (R Z7731 u64 64) u128 128),Z3773,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3855,Z7770,(R u65 Z20 65)⟩,⟨Z993,Z5001,Z993,Z993⟩,⟨Z1833,Z5427,Z1833,Z1833⟩,⟨(R u62 Z2736 62),(R (R Z6838 u64 64) u128 128),(R u62 Z2736 62),(R u62 Z2736 62)⟩⟩,⟨⟨(R u1 Z206 1),Z4203,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u88 (R u72 Z1247 72) 88),(R Z5101 u14 14),(R u88 (R u72 Z1247 72) 88),(R u88 (R u72 Z1247 72) 88)⟩,⟨(R u72 Z2075 72),Z5542,(R u72 Z2075 72),(R u72 Z2075 72)⟩,⟨Z2946,(R (R Z7191 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨Z497,Z4447,Z497,Z497⟩,⟨Z1396,Z5209,Z1396,Z1396⟩,⟨Z2255,(R (R Z5672 u39 39) u103 103),Z2255,Z2255⟩,⟨Z3319,(R (R Z7437 u16 16) u80 80),Z3319,Z3319⟩⟩,⟨⟨Z599,(R (R Z4645 u39 39) u103 103),Z599,Z599⟩,⟨(R u93 Z1594 93),(R Z5322 u84 84),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2507 113),Z5803,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3633,Z7583,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3884,(R (R Z7811 u64 64) u128 128),(R u1 Z39 1)⟩,⟨(R u93 Z1077 93),Z5025,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1866,Z5450,Z1866,Z1866⟩,⟨(R Z2784 u126 126),Z6857,(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R u72 Z284 72),Z4240,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨Z1311,(R Z5123 u14 14),Z1311,Z1311⟩,⟨Z2152,Z5573,Z2152,Z2152⟩,⟨Z3016,(R (R Z7264 u64 64) u128 128),Z3016,Z3016⟩⟩,⟨⟨Z513,Z4512,Z513,Z513⟩,⟨Z1424,Z5236,Z1424,Z1424⟩,⟨(R u124 Z2280 124),Z5710,(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨Z3430,(R (R Z7455 u16 16) u80 80),Z3430,Z3430⟩⟩,⟨⟨(R (R (R (R Z747 u13 13) u16 16) u31 31) u47 47),(R (R Z4905 u14 14) u84 84),(R (R (R (R Z747 u13 13) u16 16) u31 31) u47 47),(R (R (R (R Z747 u13 13) u16 16) u31 31) u47 47)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5347 u84 84),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2526 49),Z5849,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3707,Z7618,Z3707,Z3707⟩⟩⟩,⟨⟨⟨Z87,(R (R Z4091 u39 39) u103 103),Z87,Z87⟩,⟨(R u88 Z1124 88),(R Z5060 u14 14),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1937,(R (R Z5473 u39 39) u103 103),Z1937,Z1937⟩,⟨(R Z2834 u103 103),(R (R Z6940 u16 16) u80 80),(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R u72 Z331 72),(R Z4296 u84 84),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1345,(R Z5148 u14 14),Z1345,Z1345⟩,⟨Z2186,(R (R Z5609 u39 39) u103 103),Z2186,Z2186⟩,⟨Z3051,Z7353,Z3051,Z3051⟩⟩,⟨⟨Z547,(R (R Z4560 u39 39) u103 103),Z547,Z547⟩,⟨(R Z1460 u84 84),Z5264,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u109 Z2356 109),Z5733,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3530,(R (R Z7481 u16 16) u80 80),Z3530,Z3530⟩⟩,⟨⟨Z883,Z4930,Z883,Z883⟩,⟨Z1756,(R Z5373 u84 84),Z1756,Z1756⟩,⟨(R u49 Z2578 49),(R (R Z6780 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3741,(R (R Z7704 u64 64) u128 128),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4148 u14 14),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u88 Z1179 88),(R (R (R (R Z5080 u14 14) u39 39) u84 84) u103 103),(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1976,Z5499,Z1976,Z1976⟩,⟨(R u88 Z2870 88),(R (R Z7074 u16 16) u80 80),(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨(R u65 Z441 65),Z4344,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1368,(R Z5177 u14 14),Z1368,Z1368⟩,⟨Z2233,Z5634,Z2233,Z2233⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R Z7403 u16 16) u80 80),(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩,⟨⟨Z568,Z4596,Z568,Z568⟩,⟨(R u62 (R u29 Z1507 29) 62),(R (R Z5288 u39 39) u103 103),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R (R (R (R Z2458 u16 16) u46 46) u47 47) u64 64),(R (R Z5767 u39 39) u103 103),(R (R (R (R Z2458 u16 16) u46 46) u47 47) u64 64),(R (R (R (R Z2458 u16 16) u46 46) u47 47) u64 64)⟩,⟨Z3582,Z7526,Z3582,Z3582⟩⟩,⟨⟨Z941,Z4956,Z941,Z941⟩,⟨(R Z1817 u103 103),(R (R (R Z5393 u39 39) u84 84) u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2647,(R (R Z6805 u64 64) u128 128),Z2647,Z2647⟩,⟨Z3800,Z7736,Z3800,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3868,Z7777,(R u65 Z24 65)⟩,⟨Z1003,Z5006,Z1003,Z1003⟩,⟨Z1837,Z5433,Z1837,Z1837⟩,⟨(R u62 Z2749 62),Z6842,(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨(R u65 Z232 65),Z4211,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u29 Z1261 29),(R Z5106 u14 14),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u45 Z2095 45),(R (R Z5551 u39 39) u103 103),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u62 Z2964 62),(R (R Z7196 u16 16) u80 80),(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨Z501,Z4467,Z501,Z501⟩,⟨Z1408,Z5213,Z1408,Z1408⟩,⟨(R Z2266 u60 60),Z5676,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3327,(R (R Z7441 u16 16) u80 80),Z3327,Z3327⟩⟩,⟨⟨(R Z612 u80 80),Z4652,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R (R (R Z1628 u24 24) u31 31) u64 64),(R Z5331 u84 84),(R (R (R Z1628 u24 24) u31 31) u64 64),(R (R (R Z1628 u24 24) u31 31) u64 64)⟩,⟨(R u113 Z2511 113),(R (R Z5817 u39 39) u103 103),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3641,Z7593,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4055,Z7823,(R u1 Z44 1)⟩,⟨Z1091,(R (R Z5031 u39 39) u103 103),Z1091,Z1091⟩,⟨Z1870,Z5457,Z1870,Z1870⟩,⟨Z2791,Z6865,Z2791,Z2791⟩⟩,⟨⟨(R u72 Z288 72),(R Z4260 u84 84),(R u72 Z288 72),(R u72 Z288 72)⟩,⟨Z1323,(R Z5129 u14 14),Z1323,Z1323⟩,⟨(R Z2159 u46 46),Z5589,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u124 Z3026 124),Z7284,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z522,Z4520,Z522,Z522⟩,⟨(R Z1437 u60 60),Z5246,(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u124 Z2285 124),(R (R Z5717 u39 39) u103 103),(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨Z3463,(R (R Z7462 u16 16) u80 80),Z3463,Z3463⟩⟩,⟨⟨(R (R Z772 u77 77) u80 80),(R Z4909 u14 14),(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨Z1712,(R Z5354 u84 84),Z1712,Z1712⟩,⟨(R u49 Z2532 49),Z6739,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3716,(R (R Z7626 u64 64) u128 128),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4099,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u88 Z1135 88),(R Z5064 u14 14),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨(R Z1946 u46 46),Z5480,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R Z2838 u103 103),(R (R Z6958 u64 64) u128 128),(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨Z343,Z4319,Z343,Z343⟩,⟨Z1351,(R Z5153 u14 14),Z1351,Z1351⟩,⟨Z2198,Z5616,Z2198,Z2198⟩,⟨(R u124 Z3087 124),Z7362,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z555,Z4567,Z555,Z555⟩,⟨(R u93 Z1484 93),Z5270,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2362 109),Z5739,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3540,(R (R (R (R Z7488 u16 16) u64 64) u80 80) u128 128),Z3540,Z3540⟩⟩,⟨⟨Z903,(R Z4937 u84 84),Z903,Z903⟩,⟨Z1762,(R Z5377 u84 84),Z1762,Z1762⟩,⟨(R u49 Z2590 49),(R (R Z6785 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3760,Z7713,Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z161,(R (R (R Z4157 u14 14) u39 39) u103 103),Z161,Z161⟩,⟨Z1186,(R (R Z5084 u14 14) u84 84),Z1186,Z1186⟩,⟨Z2044,Z5521,Z2044,Z2044⟩,⟨Z2878,(R (R (R (R Z7081 u16 16) u64 64) u80 80) u128 128),Z2878,Z2878⟩⟩,⟨⟨Z459,(R (R Z4390 u39 39) u103 103),Z459,Z459⟩,⟨Z1376,(R Z5189 u14 14),Z1376,Z1376⟩,⟨Z2238,Z5643,Z2238,Z2238⟩,⟨Z3211,(R (R Z7407 u16 16) u80 80),Z3211,Z3211⟩⟩,⟨⟨Z575,Z4606,Z575,Z575⟩,⟨(R u93 Z1529 93),Z5297,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨Z2472,Z5775,Z2472,Z2472⟩,⟨Z3594,(R (R Z7538 u64 64) u128 128),Z3594,Z3594⟩⟩,⟨⟨Z959,Z4960,Z959,Z959⟩,⟨Z1821,(R Z5399 u84 84),Z1821,Z1821⟩,⟨(R u124 Z2659 124),Z6811,(R u124 Z2659 124),(R u124 Z2659 124)⟩,⟨Z3823,Z7742,Z3823,Z3823⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3842,(R (R Z7753 u64 64) u128 128),(R u1 Z7 1)⟩,⟨(R Z983 u84 84),(R (R Z4983 u39 39) u103 103),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1826,(R Z5414 u84 84),Z1826,Z1826⟩,⟨(R Z2677 u84 84),(R (R Z6817 u64 64) u128 128),(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨Z176,(R Z4164 u14 14),Z176,Z176⟩,⟨(R u88 Z1229 88),(R Z5091 u14 14),(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨(R (R Z2055 u8 8) u39 39),Z5528,(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨(R u49 Z2895 49),(R (R Z7136 u64 64) u128 128),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z486,Z4431,Z486,Z486⟩,⟨(R Z1386 u31 31),(R Z5198 u84 84),(R Z1386 u31 31),(R Z1386 u31 31)⟩,⟨Z2243,(R (R Z5655 u39 39) u103 103),Z2243,Z2243⟩,⟨(R (R Z3258 u125 125) u128 128),(R (R Z7417 u16 16) u80 80),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z4627 u39 39) u103 103),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u93 Z1580 93),(R Z5315 u84 84),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R Z2486 u80 80) u128 128),(R (R Z5790 u39 39) u103 103),(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩,⟨Z3615,(R (R Z7556 u64 64) u128 128),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3877,(R (R Z7795 u64 64) u128 128),(R u65 Z29 65)⟩,⟨Z1042,Z5014,Z1042,Z1042⟩,⟨Z1850,Z5443,Z1850,Z1850⟩,⟨Z2763,Z6849,Z2763,Z2763⟩⟩,⟨⟨(R Z270 u8 8),Z4220,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u93 Z1286 93),(R Z5114 u14 14),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2121 109),(R (R Z5559 u39 39) u103 103),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 Z2986 124),(R (R Z7226 u64 64) u128 128),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z506,(R (R Z4484 u39 39) u103 103),Z506,Z506⟩,⟨Z1413,Z5221,Z1413,Z1413⟩,⟨Z2273,(R (R Z5683 u39 39) u103 103),Z2273,Z2273⟩,⟨Z3339,(R (R Z7447 u16 16) u80 80),Z3339,Z3339⟩⟩,⟨⟨(R Z617 u80 80),Z4672,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u88 Z1643 88),(R Z5336 u84 84),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u113 Z2516 113),(R (R Z5827 u39 39) u103 103),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3671,Z7606,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4075,Z7833,(R u65 Z65 65)⟩,⟨(R Z1116 u24 24),Z5043,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u109 Z1905 109),Z5464,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2805,(R (R Z6877 u64 64) u128 128),Z2805,Z2805⟩⟩,⟨⟨Z298,(R (R (R Z4282 u39 39) u84 84) u103 103),Z298,Z298⟩,⟨Z1333,(R Z5139 u14 14),Z1333,Z1333⟩,⟨Z2176,Z5599,Z2176,Z2176⟩,⟨(R u124 Z3032 124),(R (R Z7301 u16 16) u80 80),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z539,Z4527,Z539,Z539⟩,⟨Z1445,Z5254,Z1445,Z1445⟩,⟨(R u109 Z2313 109),Z5724,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3493,(R (R Z7469 u16 16) u80 80),Z3493,Z3493⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4915 u14 14),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1737,(R Z5363 u84 84),Z1737,Z1737⟩,⟨(R u113 Z2553 113),Z6755,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3724,Z7692,Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4123 u14 14),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1164,(R Z5072 u14 14),Z1164,Z1164⟩,⟨Z1963,(R (R Z5487 u39 39) u103 103),Z1963,Z1963⟩,⟨Z2846,Z6994,Z2846,Z2846⟩⟩,⟨⟨(R u88 (R u72 Z389 72) 88),Z4331,(R u88 (R u72 Z389 72) 88),(R u88 (R u72 Z389 72) 88)⟩,⟨Z1356,(R Z5164 u14 14),Z1356,Z1356⟩,⟨(R Z2212 u47 47),Z5621,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u124 Z3098 124),(R (R Z7387 u64 64) u128 128),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨Z560,Z4587,Z560,Z560⟩,⟨(R u93 Z1493 93),Z5278,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2412 109),Z5756,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3570,(R (R Z7500 u64 64) u128 128),Z3570,Z3570⟩⟩,⟨⟨Z927,(R Z4943 u84 84),Z927,Z927⟩,⟨(R Z1791 u39 39),(R Z5384 u84 84),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2605 113),(R (R (R (R Z6792 u16 16) u64 64) u80 80) u128 128),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3767,Z7724,Z3767,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3850,(R (R Z7765 u64 64) u128 128),(R u1 Z16 1)⟩,⟨Z988,Z4995,Z988,Z988⟩,⟨Z1830,(R (R Z5423 u39 39) u103 103),Z1830,Z1830⟩,⟨(R u113 Z2720 113),Z6833,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u72 Z185 72),(R Z4176 u14 14),(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R u88 (R u72 Z1241 72) 88),(R Z5095 u14 14),(R u88 (R u72 Z1241 72) 88),(R u88 (R u72 Z1241 72) 88)⟩,⟨(R u72 Z2071 72),Z5536,(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨(R u113 Z2933 113),Z7178,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z492,(R (R Z4439 u39 39) u103 103),Z492,Z492⟩,⟨Z1393,(R Z5204 u84 84),Z1393,Z1393⟩,⟨Z2249,Z5666,Z2249,Z2249⟩,⟨(R Z3263 u125 125),(R (R Z7434 u16 16) u80 80),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z593,(R (R Z4634 u39 39) u103 103),Z593,Z593⟩,⟨(R u93 Z1591 93),(R (R (R Z5319 u39 39) u84 84) u103 103),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2502 49),Z5796,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3619,(R (R Z7565 u64 64) u128 128),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3881,Z7803,(R u1 Z36 1)⟩,⟨(R u29 Z1057 29),(R (R Z5021 u39 39) u103 103),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1860,Z5447,Z1860,Z1860⟩,⟨(R Z2781 u126 126),Z6853,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z281,Z4228,Z281,Z281⟩,⟨Z1304,(R (R (R Z5119 u14 14) u39 39) u103 103),Z1304,Z1304⟩,⟨Z2139,Z5566,Z2139,Z2139⟩,⟨Z2999,Z7251,Z2999,Z2999⟩⟩,⟨⟨Z510,Z4496,Z510,Z510⟩,⟨Z1418,Z5228,Z1418,Z1418⟩,⟨Z2277,Z5692,Z2277,Z2277⟩,⟨Z3359,(R (R (R (R Z7452 u16 16) u64 64) u80 80) u128 128),Z3359,Z3359⟩⟩,⟨⟨(R (R Z721 u77 77) u80 80),Z4692,(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5344 u39 39) u84 84) u103 103),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2522,Z5839,Z2522,Z2522⟩,⟨Z3690,Z7613,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4083,(R (R Z7847 u64 64) u128 128),(R u65 Z69 65)⟩,⟨Z1120,(R (R Z5057 u14 14) u84 84),Z1120,Z1120⟩,⟨Z1927,Z5468,Z1927,Z1927⟩,⟨Z2822,Z6901,Z2822,Z2822⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),(R Z4291 u84 84),(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨Z1342,(R Z5143 u14 14),Z1342,Z1342⟩,⟨Z2183,Z5603,Z2183,Z2183⟩,⟨Z3037,(R (R Z7319 u64 64) u128 128),Z3037,Z3037⟩⟩,⟨⟨Z544,Z4551,Z544,Z544⟩,⟨(R u124 Z1452 124),(R (R Z5260 u39 39) u103 103),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 Z2319 109),(R (R Z5728 u39 39) u103 103),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3512,(R (R Z7475 u16 16) u80 80),Z3512,Z3512⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4927,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1752,(R Z5368 u84 84),Z1752,Z1752⟩,⟨(R u113 Z2557 113),(R (R Z6764 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3735,Z7699,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4132 u14 14),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1172 u24 24) u31 31),(R (R Z5077 u14 14) u84 84),(R (R Z1172 u24 24) u31 31),(R (R Z1172 u24 24) u31 31)⟩,⟨Z1973,Z5494,Z1973,Z1973⟩,⟨(R (R Z2864 u24 24) u64 64),(R (R Z7021 u64 64) u128 128),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R u88 (R u72 Z398 72) 88),(R (R Z4338 u39 39) u103 103),(R u88 (R u72 Z398 72) 88),(R u88 (R u72 Z398 72) 88)⟩,⟨Z1360,(R (R (R Z5168 u14 14) u39 39) u103 103),Z1360,Z1360⟩,⟨Z2223,(R (R Z5627 u39 39) u103 103),Z2223,Z2223⟩,⟨(R u124 Z3102 124),(R (R Z7400 u16 16) u80 80),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨Z564,(R (R Z4592 u39 39) u103 103),Z564,Z564⟩,⟨(R u29 Z1502 29),(R (R Z5285 u39 39) u103 103),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2435,(R (R Z5762 u39 39) u103 103),Z2435,Z2435⟩,⟨Z3578,(R (R Z7521 u64 64) u128 128),Z3578,Z3578⟩⟩,⟨⟨(R Z932 u84 84),(R Z4948 u84 84),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R Z1813 u103 103),(R (R (R Z5390 u39 39) u84 84) u103 103),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2615 113),Z6800,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3774,Z7733,Z3774,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3857,Z7773,(R u65 Z21 65)⟩,⟨Z997,Z5003,Z997,Z997⟩,⟨Z1834,Z5430,Z1834,Z1834⟩,⟨(R u62 Z2742 62),Z6839,(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨(R u1 Z207 1),Z4204,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u88 (R Z1249 u84 84) 88),(R Z5103 u14 14),(R u88 (R Z1249 u84 84) 88),(R u88 (R Z1249 u84 84) 88)⟩,⟨(R u72 Z2076 72),(R (R Z5543 u39 39) u103 103),(R u72 Z2076 72),(R u72 Z2076 72)⟩,⟨(R u62 Z2952 62),(R (R Z7192 u16 16) u80 80),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨Z498,Z4452,Z498,Z498⟩,⟨Z1402,Z5210,Z1402,Z1402⟩,⟨Z2257,Z5673,Z2257,Z2257⟩,⟨Z3320,(R (R Z7438 u16 16) u80 80),Z3320,Z3320⟩⟩,⟨⟨Z600,(R (R Z4647 u39 39) u103 103),Z600,Z600⟩,⟨(R u93 Z1595 93),(R Z5323 u84 84),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2508 113),Z5806,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3635,(R (R Z7587 u64 64) u128 128),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3885,(R (R Z7814 u64 64) u128 128),(R u1 Z40 1)⟩,⟨(R u93 Z1082 93),Z5028,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1867,Z5453,Z1867,Z1867⟩,⟨(R Z2785 u126 126),(R (R Z6862 u64 64) u128 128),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u72 Z285 72),Z4251,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1316,(R Z5126 u14 14),Z1316,Z1316⟩,⟨Z2156,Z5576,Z2156,Z2156⟩,⟨Z3018,Z7266,Z3018,Z3018⟩⟩,⟨⟨Z517,Z4515,Z517,Z517⟩,⟨Z1425,Z5238,Z1425,Z1425⟩,⟨(R u124 Z2282 124),Z5711,(R u124 Z2282 124),(R u124 Z2282 124)⟩,⟨Z3434,(R (R Z7456 u16 16) u80 80),Z3434,Z3434⟩⟩,⟨⟨(R (R (R (R Z748 u13 13) u16 16) u31 31) u47 47),(R Z4906 u14 14),(R (R (R (R Z748 u13 13) u16 16) u31 31) u47 47),(R (R (R (R Z748 u13 13) u16 16) u31 31) u47 47)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5348 u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2527 49),Z5856,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3708,Z7619,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4092 u39 39) u103 103),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u88 Z1132 88),(R Z5061 u14 14),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1940,Z5474,Z1940,Z1940⟩,⟨Z2835,(R (R Z6941 u16 16) u80 80),Z2835,Z2835⟩⟩,⟨⟨(R u72 Z332 72),(R Z4300 u84 84),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1347,(R (R (R Z5149 u14 14) u39 39) u103 103),Z1347,Z1347⟩,⟨Z2187,Z5611,Z2187,Z2187⟩,⟨(R u124 Z3080 124),Z7354,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z548,Z4563,Z548,Z548⟩,⟨(R u29 Z1470 29),Z5267,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2357 109),Z5734,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3531,(R (R (R (R Z7482 u16 16) u64 64) u80 80) u128 128),Z3531,Z3531⟩⟩,⟨⟨Z894,Z4931,Z894,Z894⟩,⟨Z1759,(R (R (R Z5374 u39 39) u84 84) u103 103),Z1759,Z1759⟩,⟨(R u49 Z2586 49),(R (R Z6782 u16 16) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3756,Z7707,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4152 u14 14),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 Z1180 88),(R (R Z5081 u14 14) u84 84),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z2030,Z5505,Z2030,Z2030⟩,⟨Z2872,(R (R Z7076 u16 16) u80 80),Z2872,Z2872⟩⟩,⟨⟨(R u65 Z446 65),Z4347,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1369,(R Z5179 u14 14),Z1369,Z1369⟩,⟨Z2235,Z5637,Z2235,Z2235⟩,⟨(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),(R (R Z7404 u16 16) u80 80),(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨Z569,Z4597,Z569,Z569⟩,⟨(R u62 (R u29 Z1509 29) 62),(R (R Z5291 u39 39) u103 103),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R (R (R (R Z2459 u16 16) u46 46) u47 47) u64 64),Z5770,(R (R (R (R Z2459 u16 16) u46 46) u47 47) u64 64),(R (R (R (R Z2459 u16 16) u46 46) u47 47) u64 64)⟩,⟨Z3585,(R (R Z7530 u64 64) u128 128),Z3585,Z3585⟩⟩,⟨⟨Z943,Z4957,Z943,Z943⟩,⟨Z1818,(R (R (R Z5396 u39 39) u84 84) u103 103),Z1818,Z1818⟩,⟨(R Z2649 u60 60),Z6807,(R Z2649 u60 60),(R Z2649 u60 60)⟩,⟨Z3810,Z7737,Z3810,Z3810⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3873,(R (R Z7781 u64 64) u128 128),(R u65 Z25 65)⟩,⟨Z1004,Z5007,Z1004,Z1004⟩,⟨Z1838,Z5434,Z1838,Z1838⟩,⟨(R u62 Z2751 62),Z6843,(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨(R u65 Z233 65),Z4212,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u29 Z1266 29),(R (R (R Z5107 u14 14) u39 39) u103 103),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2107,Z5552,Z2107,Z2107⟩,⟨(R u62 Z2965 62),(R (R Z7197 u16 16) u80 80),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z502,Z4468,Z502,Z502⟩,⟨Z1409,(R (R Z5214 u39 39) u103 103),Z1409,Z1409⟩,⟨Z2269,Z5679,Z2269,Z2269⟩,⟨Z3328,(R (R (R (R Z7443 u16 16) u64 64) u80 80) u128 128),Z3328,Z3328⟩⟩,⟨⟨(R Z613 u80 80),Z4656,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R (R (R Z1629 u16 16) u31 31) u64 64),(R (R (R Z5332 u39 39) u84 84) u103 103),(R (R (R Z1629 u16 16) u31 31) u64 64),(R (R (R Z1629 u16 16) u31 31) u64 64)⟩,⟨(R u113 Z2512 113),(R (R Z5818 u39 39) u103 103),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3642,(R (R Z7596 u64 64) u128 128),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4056,Z7824,(R u1 Z45 1)⟩,⟨Z1095,(R (R Z5032 u39 39) u103 103),Z1095,Z1095⟩,⟨Z1871,Z5458,Z1871,Z1871⟩,⟨Z2792,(R (R Z6868 u64 64) u128 128),Z2792,Z2792⟩⟩,⟨⟨(R u72 Z289 72),(R Z4262 u84 84),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1327,(R (R (R Z5130 u14 14) u39 39) u103 103),Z1327,Z1327⟩,⟨(R Z2161 u46 46),(R (R Z5590 u39 39) u103 103),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u124 Z3028 124),(R (R Z7289 u64 64) u128 128),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z525,(R (R Z4521 u39 39) u103 103),Z525,Z525⟩,⟨(R Z1439 u60 60),Z5247,(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨(R u124 Z2287 124),Z5718,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨Z3465,(R (R Z7463 u16 16) u80 80),Z3465,Z3465⟩⟩,⟨⟨(R (R Z773 u77 77) u80 80),(R Z4911 u14 14),(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨Z1723,(R (R (R Z5355 u39 39) u84 84) u103 103),Z1723,Z1723⟩,⟨(R u113 Z2549 113),Z6741,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3718,(R (R Z7629 u64 64) u128 128),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4100,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1140,(R (R (R Z5065 u14 14) u39 39) u103 103),Z1140,Z1140⟩,⟨(R Z1949 u46 46),(R (R Z5481 u39 39) u103 103),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R Z2839 u103 103),(R (R Z6970 u64 64) u128 128),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R Z352 u103 103),Z4320,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1352,(R Z5156 u14 14),Z1352,Z1352⟩,⟨Z2199,(R (R Z5617 u39 39) u103 103),Z2199,Z2199⟩,⟨(R u124 Z3088 124),Z7364,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨Z556,Z4568,Z556,Z556⟩,⟨(R u93 Z1485 93),Z5271,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2364 109),Z5743,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3542,Z7490,Z3542,Z3542⟩⟩,⟨⟨Z906,(R Z4939 u84 84),Z906,Z906⟩,⟨Z1763,(R Z5378 u84 84),Z1763,Z1763⟩,⟨(R u49 Z2591 49),(R (R Z6786 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3762,Z7715,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R (R Z4158 u14 14) u39 39) u103 103),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1187,(R (R Z5087 u14 14) u84 84),Z1187,Z1187⟩,⟨Z2047,Z5523,Z2047,Z2047⟩,⟨(R u88 Z2879 88),Z7090,(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨Z463,(R (R Z4392 u39 39) u103 103),Z463,Z463⟩,⟨Z1380,(R Z5193 u84 84),Z1380,Z1380⟩,⟨Z2239,Z5646,Z2239,Z2239⟩,⟨(R (R (R Z3233 u31 31) u61 61) u64 64),(R (R (R (R Z7410 u16 16) u64 64) u80 80) u128 128),(R (R (R Z3233 u31 31) u61 61) u64 64),(R (R (R Z3233 u31 31) u61 61) u64 64)⟩⟩,⟨⟨Z579,Z4608,Z579,Z579⟩,⟨(R u93 Z1531 93),Z5299,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R Z2482 u128 128),Z5778,(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3595,Z7546,Z3595,Z3595⟩⟩,⟨⟨Z960,Z4962,Z960,Z960⟩,⟨Z1822,(R Z5403 u84 84),Z1822,Z1822⟩,⟨(R u124 Z2662 124),Z6812,(R u124 Z2662 124),(R u124 Z2662 124)⟩,⟨Z3826,(R (R Z7747 u64 64) u128 128),Z3826,Z3826⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3845,Z7754,(R u1 Z8 1)⟩,⟨(R Z984 u84 84),Z4987,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1827,Z5419,Z1827,Z1827⟩,⟨(R u49 Z2682 49),Z6829,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u72 Z178 72),(R Z4168 u14 14),(R u72 Z178 72),(R u72 Z178 72)⟩,⟨(R u88 (R u72 Z1230 72) 88),(R Z5092 u14 14),(R u88 (R u72 Z1230 72) 88),(R u88 (R u72 Z1230 72) 88)⟩,⟨Z2068,Z5532,Z2068,Z2068⟩,⟨(R u49 Z2907 49),Z7153,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z488,Z4432,Z488,Z488⟩,⟨Z1388,(R Z5199 u84 84),Z1388,Z1388⟩,⟨Z2244,Z5658,Z2244,Z2244⟩,⟨(R (R Z3259 u125 125) u128 128),(R (R Z7418 u16 16) u80 80),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z4628 u39 39) u103 103),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u93 Z1582 93),(R Z5316 u84 84),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R (R Z2487 u80 80) u128 128),(R (R Z5791 u39 39) u103 103),(R (R Z2487 u80 80) u128 128),(R (R Z2487 u80 80) u128 128)⟩,⟨Z3616,Z7557,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3878,Z7797,(R u65 Z30 65)⟩,⟨(R u29 Z1044 29),Z5015,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1854,Z5444,Z1854,Z1854⟩,⟨Z2770,Z6850,Z2770,Z2770⟩⟩,⟨⟨(R u72 Z275 72),(R (R Z4223 u39 39) u103 103),(R u72 Z275 72),(R u72 Z275 72)⟩,⟨(R u93 Z1287 93),(R Z5116 u14 14),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2122 109),(R (R Z5560 u39 39) u103 103),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 Z2987 124),Z7243,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z507,Z4488,Z507,Z507⟩,⟨Z1414,Z5224,Z1414,Z1414⟩,⟨(R u124 Z2274 124),(R (R Z5686 u39 39) u103 103),(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3351,(R (R Z7448 u16 16) u80 80),Z3351,Z3351⟩⟩,⟨⟨(R (R Z718 u77 77) u80 80),Z4679,(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z5339 u84 84),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u113 Z2517 113),(R (R Z5828 u39 39) u103 103),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3675,Z7607,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4076,(R (R Z7836 u64 64) u128 128),(R u65 Z66 65)⟩,⟨(R Z1117 u24 24),Z5046,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u109 Z1906 109),(R (R Z5465 u39 39) u103 103),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R Z2810 u39 39),(R (R Z6880 u64 64) u128 128),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z300,(R (R (R Z4284 u39 39) u84 84) u103 103),Z300,Z300⟩,⟨Z1335,(R (R (R Z5140 u14 14) u39 39) u103 103),Z1335,Z1335⟩,⟨Z2177,(R (R Z5600 u39 39) u103 103),Z2177,Z2177⟩,⟨(R u124 Z3033 124),(R (R Z7302 u16 16) u80 80),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z541,Z4528,Z541,Z541⟩,⟨(R u124 Z1446 124),Z5257,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u109 Z2314 109),(R (R Z5725 u39 39) u103 103),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3495,(R (R Z7471 u16 16) u80 80),Z3495,Z3495⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4917 u14 14),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1749,(R (R (R Z5365 u39 39) u84 84) u103 103),Z1749,Z1749⟩,⟨(R u113 Z2554 113),Z6756,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3726,Z7694,Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4124 u14 14),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1167,(R (R Z5074 u14 14) u84 84),Z1167,Z1167⟩,⟨Z1967,Z5488,Z1967,Z1967⟩,⟨Z2852,(R (R Z7000 u64 64) u128 128),Z2852,Z2852⟩⟩,⟨⟨(R u88 (R u72 Z391 72) 88),Z4334,(R u88 (R u72 Z391 72) 88),(R u88 (R u72 Z391 72) 88)⟩,⟨Z1357,(R (R (R Z5165 u14 14) u39 39) u103 103),Z1357,Z1357⟩,⟨Z2217,Z5624,Z2217,Z2217⟩,⟨(R (R u124 Z3099 124) u128 128),(R (R Z7391 u64 64) u128 128),(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩,⟨⟨Z561,Z4588,Z561,Z561⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u125 125),Z5279,(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R u93 (R Z1499 u77 77) 93) u125 125)⟩,⟨(R u109 Z2420 109),Z5757,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3572,Z7513,Z3572,Z3572⟩⟩,⟨⟨Z929,(R Z4945 u84 84),Z929,Z929⟩,⟨Z1799,(R Z5385 u84 84),Z1799,Z1799⟩,⟨(R u113 Z2612 113),Z6793,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3769,(R (R Z7726 u64 64) u128 128),Z3769,Z3769⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3852,(R (R Z7767 u64 64) u128 128),(R u1 Z18 1)⟩,⟨Z991,Z4997,Z991,Z991⟩,⟨Z1831,Z5424,Z1831,Z1831⟩,⟨(R Z2731 u125 125),Z6834,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨(R Z191 u84 84),(R Z4188 u14 14),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u88 Z1242 88),(R Z5096 u14 14),(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨(R u72 Z2072 72),Z5537,(R u72 Z2072 72),(R u72 Z2072 72)⟩,⟨(R u113 Z2934 113),Z7180,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z495,Z4443,Z495,Z495⟩,⟨Z1394,(R Z5207 u84 84),Z1394,Z1394⟩,⟨Z2251,Z5667,Z2251,Z2251⟩,⟨Z3317,(R (R Z7435 u16 16) u80 80),Z3317,Z3317⟩⟩,⟨⟨Z594,(R (R Z4635 u39 39) u103 103),Z594,Z594⟩,⟨(R u93 Z1592 93),(R Z5320 u84 84),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2505 49),Z5798,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3620,Z7580,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3882,(R (R Z7807 u64 64) u128 128),(R u1 Z37 1)⟩,⟨(R u93 Z1070 93),Z5022,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1861,Z5448,Z1861,Z1861⟩,⟨(R Z2782 u126 126),(R (R Z6855 u64 64) u128 128),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z282,Z4231,Z282,Z282⟩,⟨Z1307,(R Z5120 u14 14),Z1307,Z1307⟩,⟨Z2150,Z5568,Z2150,Z2150⟩,⟨Z3011,Z7257,Z3011,Z3011⟩⟩,⟨⟨Z511,Z4498,Z511,Z511⟩,⟨Z1419,Z5229,Z1419,Z1419⟩,⟨(R u124 Z2278 124),Z5697,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3375,(R (R Z7453 u16 16) u80 80),Z3375,Z3375⟩⟩,⟨⟨(R Z722 u77 77),Z4719,(R Z722 u77 77),(R Z722 u77 77)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5345 u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2524 49),Z5842,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3691,Z7614,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4088,(R (R Z7850 u64 64) u128 128),(R u65 Z70 65)⟩,⟨(R Z1121 u24 24),(R Z5058 u14 14),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1934,Z5469,Z1934,Z1934⟩,⟨Z2828,(R (R Z6936 u16 16) u80 80),Z2828,Z2828⟩⟩,⟨⟨(R u72 Z328 72),(R Z4292 u84 84),(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z1343,(R Z5144 u14 14),Z1343,Z1343⟩,⟨Z2184,Z5604,Z2184,Z2184⟩,⟨Z3042,Z7351,Z3042,Z3042⟩⟩,⟨⟨Z545,Z4555,Z545,Z545⟩,⟨(R u124 Z1455 124),Z5261,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u109 Z2322 109),(R (R Z5731 u39 39) u103 103),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3527,(R (R (R (R Z7478 u16 16) u64 64) u80 80) u128 128),Z3527,Z3527⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4928,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1753,(R Z5369 u84 84),Z1753,Z1753⟩,⟨(R u113 Z2558 113),(R (R Z6778 u64 64) u128 128),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3738,Z7700,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4140 u14 14),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 Z1175 88),(R (R Z5078 u14 14) u84 84),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1974,Z5495,Z1974,Z1974⟩,⟨(R (R Z2865 u24 24) u64 64),(R (R Z7030 u64 64) u128 128),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),(R (R Z4340 u39 39) u103 103),(R (R u72 Z401 72) u80 80),(R (R u72 Z401 72) u80 80)⟩,⟨Z1362,(R (R (R Z5171 u14 14) u39 39) u103 103),Z1362,Z1362⟩,⟨Z2224,(R (R Z5628 u39 39) u103 103),Z2224,Z2224⟩,⟨(R (R u124 Z3103 124) u128 128),(R (R Z7401 u16 16) u80 80),(R (R u124 Z3103 124) u128 128),(R (R u124 Z3103 124) u128 128)⟩⟩,⟨⟨Z565,Z4593,Z565,Z565⟩,⟨(R u62 (R u29 Z1504 29) 62),(R (R Z5286 u39 39) u103 103),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R (R (R Z2456 u46 46) u47 47) u64 64),(R (R Z5763 u39 39) u103 103),(R (R (R Z2456 u46 46) u47 47) u64 64),(R (R (R Z2456 u46 46) u47 47) u64 64)⟩,⟨Z3579,Z7522,Z3579,Z3579⟩⟩,⟨⟨(R Z933 u84 84),Z4954,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R Z1814 u103 103),(R (R (R Z5391 u39 39) u84 84) u103 103),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2616 113),Z6801,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3794,Z7734,Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3861,(R (R Z7775 u64 64) u128 128),(R u65 Z22 65)⟩,⟨Z998,(R (R Z5004 u39 39) u103 103),Z998,Z998⟩,⟨Z1835,Z5431,Z1835,Z1835⟩,⟨(R u62 Z2743 62),Z6840,(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨(R u65 Z221 65),Z4207,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1254,(R Z5104 u14 14),Z1254,Z1254⟩,⟨(R Z2077 u103 103),Z5545,(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨(R u62 Z2953 62),(R (R Z7193 u16 16) u80 80),(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨Z499,Z4455,Z499,Z499⟩,⟨Z1406,Z5211,Z1406,Z1406⟩,⟨Z2260,Z5674,Z2260,Z2260⟩,⟨Z3325,(R (R Z7439 u16 16) u80 80),Z3325,Z3325⟩⟩,⟨⟨Z605,(R (R Z4648 u39 39) u103 103),Z605,Z605⟩,⟨Z1606,(R Z5326 u84 84),Z1606,Z1606⟩,⟨(R u113 Z2509 113),Z5807,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3637,Z7590,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3886,(R (R Z7816 u64 64) u128 128),(R u1 Z41 1)⟩,⟨(R u93 Z1083 93),(R (R Z5029 u39 39) u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1868,Z5455,Z1868,Z1868⟩,⟨(R Z2786 u126 126),Z6863,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R u72 Z286 72),(R Z4254 u84 84),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1321,(R Z5127 u14 14),Z1321,Z1321⟩,⟨(R Z2157 u46 46),Z5583,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R Z3020 u60 60),(R (R Z7271 u64 64) u128 128),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z518,Z4516,Z518,Z518⟩,⟨Z1427,(R (R Z5239 u39 39) u103 103),Z1427,Z1427⟩,⟨Z2283,Z5712,Z2283,Z2283⟩,⟨Z3460,(R (R Z7457 u16 16) u80 80),Z3460,Z3460⟩⟩,⟨⟨Z767,(R Z4907 u14 14),Z767,Z767⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5352 u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2530 49),Z5859,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3710,(R (R Z7622 u64 64) u128 128),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4095,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u88 Z1133 88),(R Z5062 u14 14),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1943,Z5475,Z1943,Z1943⟩,⟨(R Z2836 u103 103),(R (R Z6942 u16 16) u80 80),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u72 Z334 72),(R Z4311 u84 84),(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1348,(R Z5150 u14 14),Z1348,Z1348⟩,⟨Z2188,Z5612,Z2188,Z2188⟩,⟨(R u124 Z3081 124),Z7356,(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨Z550,Z4564,Z550,Z550⟩,⟨(R u29 Z1477 29),Z5268,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2359 109),Z5737,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3536,(R (R (R (R Z7485 u16 16) u64 64) u80 80) u128 128),Z3536,Z3536⟩⟩,⟨⟨Z896,Z4933,Z896,Z896⟩,⟨Z1760,(R Z5375 u84 84),Z1760,Z1760⟩,⟨(R u49 Z2587 49),(R (R Z6783 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3758,Z7709,Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z139,(R Z4155 u14 14),Z139,Z139⟩,⟨(R u88 Z1181 88),(R (R Z5082 u14 14) u84 84),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z2041,(R (R Z5513 u39 39) u103 103),Z2041,Z2041⟩,⟨(R u88 Z2873 88),(R (R Z7077 u16 16) u80 80),(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨(R u65 Z447 65),Z4354,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1370,(R Z5182 u14 14),Z1370,Z1370⟩,⟨Z2236,Z5639,Z2236,Z2236⟩,⟨(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R (R Z7405 u16 16) u80 80),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨Z573,Z4599,Z573,Z573⟩,⟨(R u93 Z1527 93),Z5292,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R (R Z2461 u16 16) u46 46) u64 64),Z5773,(R (R (R Z2461 u16 16) u46 46) u64 64),(R (R (R Z2461 u16 16) u46 46) u64 64)⟩,⟨Z3589,Z7532,Z3589,Z3589⟩⟩,⟨⟨Z945,(R (R Z4958 u39 39) u103 103),Z945,Z945⟩,⟨Z1819,(R Z5397 u84 84),Z1819,Z1819⟩,⟨Z2651,Z6809,Z2651,Z2651⟩,⟨Z3817,(R (R Z7740 u64 64) u128 128),Z3817,Z3817⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3874,Z7782,(R u65 Z26 65)⟩,⟨Z1005,Z5008,Z1005,Z1005⟩,⟨Z1847,(R (R Z5435 u39 39) u103 103),Z1847,Z1847⟩,⟨(R u62 Z2752 62),Z6844,(R u62 Z2752 62),(R u62 Z2752 62)⟩⟩,⟨⟨(R Z244 u77 77),Z4215,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R u29 Z1267 29),(R Z5108 u14 14),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u109 Z2110 109),Z5553,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R Z2970 u60 60),(R (R Z7199 u16 16) u80 80),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z503,Z4472,Z503,Z503⟩,⟨Z1410,Z5215,Z1410,Z1410⟩,⟨Z2270,(R (R Z5680 u39 39) u103 103),Z2270,Z2270⟩,⟨Z3331,(R (R Z7444 u16 16) u80 80),Z3331,Z3331⟩⟩,⟨⟨(R Z614 u80 80),Z4659,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R (R (R (R Z1630 u16 16) u24 24) u31 31) u64 64),(R Z5333 u84 84),(R (R (R (R Z1630 u16 16) u24 24) u31 31) u64 64),(R (R (R (R Z1630 u16 16) u24 24) u31 31) u64 64)⟩,⟨(R u113 Z2513 113),(R (R Z5819 u39 39) u103 103),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3645,Z7598,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4060 u84 84),(R (R Z7826 u64 64) u128 128),(R u65 Z62 65)⟩,⟨Z1101,(R (R Z5035 u39 39) u103 103),Z1101,Z1101⟩,⟨(R u45 Z1879 45),Z5459,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2794,Z6869,Z2794,Z2794⟩⟩,⟨⟨Z290,(R Z4264 u84 84),Z290,Z290⟩,⟨Z1328,(R Z5131 u14 14),Z1328,Z1328⟩,⟨Z2166,Z5593,Z2166,Z2166⟩,⟨(R u124 Z3029 124),(R (R Z7293 u16 16) u80 80),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z530,(R (R Z4522 u39 39) u103 103),Z530,Z530⟩,⟨Z1440,Z5248,Z1440,Z1440⟩,⟨(R u124 Z2288 124),Z5719,(R u124 Z2288 124),(R u124 Z2288 124)⟩,⟨Z3467,(R (R Z7464 u16 16) u80 80),Z3467,Z3467⟩⟩,⟨⟨(R (R Z774 u77 77) u80 80),(R Z4912 u14 14),(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨Z1733,(R Z5358 u84 84),Z1733,Z1733⟩,⟨(R u113 Z2550 113),Z6743,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3719,(R (R Z7631 u64 64) u128 128),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4107,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1146,(R Z5066 u14 14),Z1146,Z1146⟩,⟨(R Z1950 u46 46),(R (R Z5482 u39 39) u103 103),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z2840,Z6987,Z2840,Z2840⟩⟩,⟨⟨(R u88 (R u72 Z382 72) 88),Z4322,(R u88 (R u72 Z382 72) 88),(R u88 (R u72 Z382 72) 88)⟩,⟨Z1353,(R (R (R Z5157 u14 14) u39 39) u103 103),Z1353,Z1353⟩,⟨Z2205,Z5618,Z2205,Z2205⟩,⟨(R u124 Z3092 124),Z7371,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨Z557,Z4572,Z557,Z557⟩,⟨(R u93 Z1486 93),Z5273,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R Z2381 u126 126),(R (R Z5753 u39 39) u103 103),(R Z2381 u126 126),(R Z2381 u126 126)⟩,⟨Z3559,Z7494,Z3559,Z3559⟩⟩,⟨⟨Z907,(R Z4940 u84 84),Z907,Z907⟩,⟨Z1765,(R Z5381 u84 84),Z1765,Z1765⟩,⟨(R u113 Z2602 113),(R (R Z6787 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3763,(R (R Z7717 u64 64) u128 128),Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z165,(R (R (R Z4159 u14 14) u39 39) u103 103),Z165,Z165⟩,⟨Z1190,(R Z5088 u14 14),Z1190,Z1190⟩,⟨(R (R Z2052 u8 8) u39 39),(R (R Z5524 u39 39) u103 103),(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨(R u88 Z2885 88),(R (R Z7094 u64 64) u128 128),(R u88 Z2885 88),(R u88 Z2885 88)⟩⟩,⟨⟨Z473,Z4424,Z473,Z473⟩,⟨(R Z1381 u31 31),(R Z5194 u84 84),(R Z1381 u31 31),(R Z1381 u31 31)⟩,⟨Z2240,Z5649,Z2240,Z2240⟩,⟨(R (R (R (R Z3234 u31 31) u47 47) u61 61) u64 64),(R (R Z7412 u16 16) u80 80),(R (R (R (R Z3234 u31 31) u47 47) u61 61) u64 64),(R (R (R (R Z3234 u31 31) u47 47) u61 61) u64 64)⟩⟩,⟨⟨Z580,Z4619,Z580,Z580⟩,⟨(R u93 Z1532 93),Z5302,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R Z2483 u80 80),Z5779,(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3596,Z7547,Z3596,Z3596⟩⟩,⟨⟨Z962,Z4965,Z962,Z962⟩,⟨Z1823,(R Z5404 u84 84),Z1823,Z1823⟩,⟨(R u124 Z2665 124),Z6813,(R u124 Z2665 124),(R u124 Z2665 124)⟩,⟨Z3827,Z7748,Z3827,Z3827⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3847,(R (R Z7758 u64 64) u128 128),(R u1 Z11 1)⟩,⟨(R Z985 u84 84),Z4992,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1828,Z5421,Z1828,Z1828⟩,⟨(R u113 Z2708 113),Z6830,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u72 Z180 72),(R Z4172 u14 14),(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R u88 (R u72 Z1235 72) 88),(R Z5093 u14 14),(R u88 (R u72 Z1235 72) 88),(R u88 (R u72 Z1235 72) 88)⟩,⟨(R u72 Z2069 72),Z5533,(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨(R u113 Z2921 113),(R (R Z7166 u64 64) u128 128),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z489,Z4435,Z489,Z489⟩,⟨Z1390,(R (R (R Z5200 u39 39) u84 84) u103 103),Z1390,Z1390⟩,⟨Z2246,Z5659,Z2246,Z2246⟩,⟨(R (R Z3260 u125 125) u128 128),(R (R Z7419 u16 16) u80 80),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R Z590 u16 16),(R (R Z4631 u39 39) u103 103),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u93 Z1583 93),(R Z5317 u84 84),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2493 49),(R (R Z5792 u39 39) u103 103),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3617,(R (R Z7560 u64 64) u128 128),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3879,Z7798,(R u65 Z32 65)⟩,⟨(R u29 Z1050 29),Z5017,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1856,Z5445,Z1856,Z1856⟩,⟨Z2772,Z6851,Z2772,Z2772⟩⟩,⟨⟨(R u72 Z276 72),(R (R Z4224 u39 39) u103 103),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R u93 Z1292 93),(R Z5117 u14 14),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2133,(R (R Z5561 u39 39) u103 103),Z2133,Z2133⟩,⟨(R u124 Z2988 124),Z7248,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z508,Z4491,Z508,Z508⟩,⟨Z1415,Z5226,Z1415,Z1415⟩,⟨Z2275,Z5687,Z2275,Z2275⟩,⟨Z3352,(R (R Z7449 u16 16) u80 80),Z3352,Z3352⟩⟩,⟨⟨(R (R Z719 u77 77) u80 80),Z4680,(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,⟨Z1659,(R Z5342 u84 84),Z1659,Z1659⟩,⟨(R u113 Z2518 113),(R (R Z5831 u39 39) u103 103),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3677,(R (R Z7611 u64 64) u128 128),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4079,(R (R Z7839 u64 64) u128 128),(R u65 Z67 65)⟩,⟨(R Z1118 u24 24),Z5047,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R Z1920 u103 103),Z5466,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2815,(R (R Z6882 u64 64) u128 128),Z2815,Z2815⟩⟩,⟨⟨Z314,(R Z4287 u84 84),Z314,Z314⟩,⟨Z1336,(R Z5141 u14 14),Z1336,Z1336⟩,⟨Z2179,Z5601,Z2179,Z2179⟩,⟨(R u124 Z3034 124),(R (R Z7303 u16 16) u80 80),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z542,Z4531,Z542,Z542⟩,⟨(R u124 Z1449 124),Z5258,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u109 Z2315 109),(R (R Z5726 u39 39) u103 103),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3496,(R (R (R (R Z7473 u16 16) u64 64) u80 80) u128 128),Z3496,Z3496⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4920 u14 14),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1750,(R Z5366 u84 84),Z1750,Z1750⟩,⟨(R u113 Z2555 113),Z6758,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3729,(R (R Z7696 u64 64) u128 128),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4128 u14 14) u84 84),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z1169 u24 24) u31 31),(R (R Z5075 u14 14) u84 84),(R (R Z1169 u24 24) u31 31),(R (R Z1169 u24 24) u31 31)⟩,⟨Z1971,Z5490,Z1971,Z1971⟩,⟨(R Z2861 u64 64),(R (R Z7008 u64 64) u128 128),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u72 Z392 72),Z4336,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨Z1358,(R (R (R Z5166 u14 14) u39 39) u103 103),Z1358,Z1358⟩,⟨Z2218,(R (R Z5625 u39 39) u103 103),Z2218,Z2218⟩,⟨(R (R u124 Z3100 124) u128 128),(R (R Z7394 u64 64) u128 128),(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩,⟨⟨Z562,(R (R Z4589 u39 39) u103 103),Z562,Z562⟩,⟨Z1500,Z5281,Z1500,Z1500⟩,⟨(R u109 Z2421 109),Z5760,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3575,Z7516,Z3575,Z3575⟩⟩,⟨⟨(R Z930 u84 84),(R Z4946 u84 84),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1800,(R Z5386 u84 84),Z1800,Z1800⟩,⟨(R u113 Z2613 113),Z6795,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3771,(R (R Z7729 u64 64) u128 128),Z3771,Z3771⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3854,Z7769,(R u65 Z19 65)⟩,⟨Z992,Z4998,Z992,Z992⟩,⟨Z1832,Z5425,Z1832,Z1832⟩,⟨Z2734,Z6836,Z2734,Z2734⟩⟩,⟨⟨(R u1 Z195 1),Z4195,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u88 (R u72 Z1243 72) 88),(R Z5098 u14 14),(R u88 (R u72 Z1243 72) 88),(R u88 (R u72 Z1243 72) 88)⟩,⟨(R u72 Z2074 72),Z5541,(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨(R Z2942 u125 125),(R (R Z7188 u16 16) u80 80),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z496,Z4445,Z496,Z496⟩,⟨Z1395,Z5208,Z1395,Z1395⟩,⟨Z2253,Z5671,Z2253,Z2253⟩,⟨Z3318,(R (R Z7436 u16 16) u80 80),Z3318,Z3318⟩⟩,⟨⟨Z595,(R (R Z4636 u39 39) u103 103),Z595,Z595⟩,⟨(R u93 Z1593 93),(R Z5321 u84 84),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2506 113),Z5801,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3632,Z7582,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3883,Z7808,(R u1 Z38 1)⟩,⟨(R u93 Z1076 93),Z5023,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1865,Z5449,Z1865,Z1865⟩,⟨Z2783,Z6856,Z2783,Z2783⟩⟩,⟨⟨Z283,Z4232,Z283,Z283⟩,⟨Z1309,(R Z5121 u14 14),Z1309,Z1309⟩,⟨Z2151,Z5571,Z2151,Z2151⟩,⟨Z3012,Z7259,Z3012,Z3012⟩⟩,⟨⟨Z512,Z4500,Z512,Z512⟩,⟨Z1421,Z5231,Z1421,Z1421⟩,⟨Z2279,(R (R Z5709 u39 39) u103 103),Z2279,Z2279⟩,⟨Z3385,(R (R Z7454 u16 16) u80 80),Z3385,Z3385⟩⟩,⟨⟨Z724,(R Z4904 u14 14),Z724,Z724⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5346 u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2525 49),Z5843,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3704,(R (R Z7617 u64 64) u128 128),Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4089 u39 39) u103 103),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u88 Z1122 88),(R Z5059 u14 14),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1936,Z5472,Z1936,Z1936⟩,⟨Z2831,(R (R Z6938 u16 16) u80 80),Z2831,Z2831⟩⟩,⟨⟨(R u72 Z329 72),(R Z4293 u84 84),(R u72 Z329 72),(R u72 Z329 72)⟩,⟨Z1344,(R Z5147 u14 14),Z1344,Z1344⟩,⟨Z2185,Z5608,Z2185,Z2185⟩,⟨Z3044,(R (R Z7352 u64 64) u128 128),Z3044,Z3044⟩⟩,⟨⟨Z546,(R (R Z4559 u39 39) u103 103),Z546,Z546⟩,⟨(R u124 Z1458 124),Z5262,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u125 125),Z5732,(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R u109 (R Z2328 u77 77) 109) u125 125)⟩,⟨Z3528,(R (R Z7479 u16 16) u80 80),Z3528,Z3528⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4929 u39 39) u103 103),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1755,(R Z5372 u84 84),Z1755,Z1755⟩,⟨(R u49 Z2576 49),(R (R Z6779 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3739,Z7702,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4144 u14 14),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u88 Z1178 88),(R (R Z5079 u14 14) u84 84),(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z1975,Z5498,Z1975,Z1975⟩,⟨(R (R Z2866 u24 24) u64 64),(R (R Z7033 u64 64) u128 128),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R u65 Z434 65),Z4343,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1364,(R Z5174 u14 14),Z1364,Z1364⟩,⟨Z2225,(R (R Z5631 u39 39) u103 103),Z2225,Z2225⟩,⟨(R (R u124 Z3104 124) u128 128),(R (R Z7402 u16 16) u80 80),(R (R u124 Z3104 124) u128 128),(R (R u124 Z3104 124) u128 128)⟩⟩,⟨⟨Z567,Z4595,Z567,Z567⟩,⟨(R u29 Z1505 29),(R (R Z5287 u39 39) u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R (R Z2457 u16 16) u46 46) u47 47),(R (R Z5764 u39 39) u103 103),(R (R (R Z2457 u16 16) u46 46) u47 47),(R (R (R Z2457 u16 16) u46 46) u47 47)⟩,⟨Z3581,Z7524,Z3581,Z3581⟩⟩,⟨⟨Z934,Z4955,Z934,Z934⟩,⟨Z1815,(R (R (R Z5392 u39 39) u84 84) u103 103),Z1815,Z1815⟩,⟨(R u113 Z2617 113),Z6803,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3799,Z7735,Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3866,Z7776,(R u65 Z23 65)⟩,⟨Z999,Z5005,Z999,Z999⟩,⟨Z1836,Z5432,Z1836,Z1836⟩,⟨(R u62 Z2748 62),Z6841,(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨(R u65 Z227 65),Z4208,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u29 Z1255 29),(R Z5105 u14 14),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u45 Z2084 45),Z5546,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u62 Z2963 62),(R (R Z7195 u16 16) u80 80),(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩,⟨⟨Z500,Z4456,Z500,Z500⟩,⟨Z1407,Z5212,Z1407,Z1407⟩,⟨(R Z2263 u60 60),Z5675,(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨Z3326,(R (R Z7440 u16 16) u80 80),Z3326,Z3326⟩⟩,⟨⟨Z611,Z4651,Z611,Z611⟩,⟨(R (R (R Z1627 u16 16) u24 24) u31 31),(R Z5328 u84 84),(R (R (R Z1627 u16 16) u24 24) u31 31),(R (R (R Z1627 u16 16) u24 24) u31 31)⟩,⟨(R u113 Z2510 113),Z5813,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3639,Z7592,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4051 u14 14),Z7818,(R u1 Z42 1)⟩,⟨(R u93 Z1088 93),(R (R Z5030 u39 39) u103 103),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1869,(R (R Z5456 u39 39) u103 103),Z1869,Z1869⟩,⟨Z2787,Z6864,Z2787,Z2787⟩⟩,⟨⟨(R u72 Z287 72),(R Z4256 u84 84),(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1322,(R Z5128 u14 14),Z1322,Z1322⟩,⟨(R Z2158 u46 46),Z5588,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R Z3023 u60 60),(R (R Z7277 u64 64) u128 128),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z519,Z4519,Z519,Z519⟩,⟨Z1430,Z5243,Z1430,Z1430⟩,⟨(R u124 Z2284 124),Z5713,(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨Z3462,(R (R (R (R Z7460 u16 16) u64 64) u80 80) u128 128),Z3462,Z3462⟩⟩,⟨⟨(R (R Z771 u77 77) u80 80),(R Z4908 u14 14),(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5353 u84 84),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2531 49),(R (R Z6716 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3715,Z7623,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4096,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u88 Z1134 88),(R Z5063 u14 14),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R Z1945 u46 46),Z5476,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R Z2837 u103 103),(R (R (R (R Z6945 u16 16) u64 64) u80 80) u128 128),(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨Z340,(R Z4312 u84 84),Z340,Z340⟩,⟨Z1350,(R Z5151 u14 14),Z1350,Z1350⟩,⟨Z2189,Z5613,Z2189,Z2189⟩,⟨(R u124 Z3086 124),(R (R Z7361 u64 64) u128 128),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨Z551,Z4565,Z551,Z551⟩,⟨(R (R (R u29 (R Z1483 u13 13) 29) u31 31) u61 61),(R (R Z5269 u39 39) u103 103),(R (R (R u29 (R Z1483 u13 13) 29) u31 31) u61 61),(R (R (R u29 (R Z1483 u13 13) 29) u31 31) u61 61)⟩,⟨(R u109 Z2360 109),Z5738,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3538,(R (R (R (R Z7487 u16 16) u64 64) u80 80) u128 128),Z3538,Z3538⟩⟩,⟨⟨Z897,Z4936,Z897,Z897⟩,⟨Z1761,(R Z5376 u84 84),Z1761,Z1761⟩,⟨(R u49 Z2588 49),(R (R Z6784 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3759,(R (R Z7711 u64 64) u128 128),Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z141,(R Z4156 u14 14),Z141,Z141⟩,⟨(R u88 Z1184 88),(R (R Z5083 u14 14) u84 84),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z2042,Z5516,Z2042,Z2042⟩,⟨(R u88 Z2876 88),(R (R Z7078 u16 16) u80 80),(R u88 Z2876 88),(R u88 Z2876 88)⟩⟩,⟨⟨(R Z455 u77 77),Z4356,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1375,(R Z5186 u14 14),Z1375,Z1375⟩,⟨Z2237,Z5642,Z2237,Z2237⟩,⟨(R u62 (R (R Z3183 u46 46) u61 61) 62),(R (R Z7406 u16 16) u80 80),(R u62 (R (R Z3183 u46 46) u61 61) 62),(R u62 (R (R Z3183 u46 46) u61 61) 62)⟩⟩,⟨⟨Z574,Z4600,Z574,Z574⟩,⟨(R u93 Z1528 93),Z5294,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2466,Z5774,Z2466,Z2466⟩,⟨Z3591,Z7536,Z3591,Z3591⟩⟩,⟨⟨Z954,Z4959,Z954,Z954⟩,⟨Z1820,(R Z5398 u84 84),Z1820,Z1820⟩,⟨(R Z2652 u60 60),Z6810,(R Z2652 u60 60),(R Z2652 u60 60)⟩,⟨Z3820,Z7741,Z3820,Z3820⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3875,(R (R Z7786 u64 64) u128 128),(R u65 Z27 65)⟩,⟨Z1009,Z5011,Z1009,Z1009⟩,⟨Z1848,Z5437,Z1848,Z1848⟩,⟨(R u62 Z2754 62),(R (R Z6847 u64 64) u128 128),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z247,Z4216,Z247,Z247⟩,⟨Z1278,(R Z5109 u14 14),Z1278,Z1278⟩,⟨(R u109 Z2115 109),Z5555,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u124 Z2975 124),(R (R (R (R Z7201 u16 16) u64 64) u80 80) u128 128),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z504,Z4476,Z504,Z504⟩,⟨Z1411,Z5216,Z1411,Z1411⟩,⟨(R u124 Z2271 124),(R (R Z5681 u39 39) u103 103),(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3333,(R (R Z7445 u16 16) u80 80),Z3333,Z3333⟩⟩,⟨⟨Z615,Z4660,Z615,Z615⟩,⟨(R (R (R (R Z1631 u16 16) u24 24) u31 31) u64 64),(R Z5334 u84 84),(R (R (R (R Z1631 u16 16) u24 24) u31 31) u64 64),(R (R (R (R Z1631 u16 16) u24 24) u31 31) u64 64)⟩,⟨(R u113 Z2514 113),(R (R Z5822 u39 39) u103 103),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3661,Z7602,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4063,(R (R Z7829 u64 64) u128 128),(R u65 Z63 65)⟩,⟨Z1102,Z5038,Z1102,Z1102⟩,⟨(R u45 Z1880 45),Z5460,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2796,(R (R Z6873 u64 64) u128 128),Z2796,Z2796⟩⟩,⟨⟨Z291,(R Z4268 u84 84),Z291,Z291⟩,⟨Z1329,(R Z5132 u14 14),Z1329,Z1329⟩,⟨Z2170,Z5594,Z2170,Z2170⟩,⟨(R u124 Z3030 124),(R (R Z7296 u16 16) u80 80),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z531,(R (R Z4523 u39 39) u103 103),Z531,Z531⟩,⟨Z1442,Z5249,Z1442,Z1442⟩,⟨Z2290,Z5720,Z2290,Z2290⟩,⟨Z3488,(R (R (R (R Z7467 u16 16) u64 64) u80 80) u128 128),Z3488,Z3488⟩⟩,⟨⟨(R Z776 u77 77),(R (R (R Z4913 u14 14) u39 39) u103 103),(R Z776 u77 77),(R Z776 u77 77)⟩,⟨Z1735,(R Z5359 u84 84),Z1735,Z1735⟩,⟨(R u113 Z2551 113),(R (R Z6749 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3721,Z7688,Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4108,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1148,(R Z5068 u14 14),Z1148,Z1148⟩,⟨Z1954,(R (R Z5483 u39 39) u103 103),Z1954,Z1954⟩,⟨Z2841,Z6989,Z2841,Z2841⟩⟩,⟨⟨(R u88 (R u72 Z385 72) 88),Z4324,(R u88 (R u72 Z385 72) 88),(R u88 (R u72 Z385 72) 88)⟩,⟨Z1354,(R Z5159 u14 14),Z1354,Z1354⟩,⟨Z2209,Z5619,Z2209,Z2209⟩,⟨(R u124 Z3093 124),(R (R Z7376 u64 64) u128 128),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z558,Z4576,Z558,Z558⟩,⟨(R u93 Z1489 93),Z5276,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2409 109),Z5754,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3564,Z7495,Z3564,Z3564⟩⟩,⟨⟨Z908,(R Z4941 u84 84),Z908,Z908⟩,⟨Z1774,(R (R (R Z5382 u39 39) u84 84) u103 103),Z1774,Z1774⟩,⟨(R u113 Z2603 113),(R (R Z6788 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3764,Z7718,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u72 Z172 72),(R (R (R Z4160 u14 14) u39 39) u103 103),(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1193,(R Z5089 u14 14),Z1193,Z1193⟩,⟨(R (R Z2053 u8 8) u39 39),Z5525,(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨(R Z2887 u128 128),(R (R Z7127 u64 64) u128 128),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨Z474,Z4427,Z474,Z474⟩,⟨(R Z1382 u31 31),(R Z5195 u84 84),(R Z1382 u31 31),(R Z1382 u31 31)⟩,⟨Z2241,Z5653,Z2241,Z2241⟩,⟨(R (R (R (R Z3235 u31 31) u47 47) u61 61) u64 64),(R (R Z7413 u16 16) u80 80),(R (R (R (R Z3235 u31 31) u47 47) u61 61) u64 64),(R (R (R (R Z3235 u31 31) u47 47) u61 61) u64 64)⟩⟩,⟨⟨Z581,(R (R Z4623 u39 39) u103 103),Z581,Z581⟩,⟨(R u93 Z1534 93),Z5309,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R (R Z2484 u80 80) u128 128),Z5785,(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩,⟨Z3613,(R (R Z7551 u64 64) u128 128),Z3613,Z3613⟩⟩,⟨⟨Z979,(R (R Z4971 u39 39) u103 103),Z979,Z979⟩,⟨Z1824,(R Z5408 u84 84),Z1824,Z1824⟩,⟨(R u124 Z2668 124),Z6814,(R u124 Z2668 124),(R u124 Z2668 124)⟩,⟨Z3829,Z7749,Z3829,Z3829⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27527 ok27527)
