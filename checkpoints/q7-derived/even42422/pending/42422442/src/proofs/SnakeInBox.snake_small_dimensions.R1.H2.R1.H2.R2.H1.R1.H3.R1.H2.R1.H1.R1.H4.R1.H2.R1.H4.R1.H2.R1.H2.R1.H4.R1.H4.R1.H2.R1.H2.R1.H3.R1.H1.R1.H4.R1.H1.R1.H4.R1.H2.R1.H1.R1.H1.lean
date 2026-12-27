import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
private def s39015 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457357) (lf 882806693175001126) (lf 57349)) (node (lf 6715398561535624495238) (lf 1144019869408149568) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 13490495621) (lf 8264952087519248678956) (lf 13490495621) (lf 13490495621)) (node (lf 13208400242012120989734) (lf 140748628738075) (lf 13208400242012120989734) (lf 13208400242012120989734))) (node (node (lf 7305658333200028598407) (lf 10940039235) (lf 1153030369411907652) (lf 7305658333200028598407)) (node (lf 25841409253391) (lf 6420241642551826022428) (lf 25841409253391) (lf 25841409253391)) (node (lf 990904631520952460) (lf 9371846805035894243374) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 8121131123) (lf 140754334613612) (lf 8121131123) (lf 8121131123))) (node (node (lf 3422724115) (lf 112163273556044) (lf 3422724115) (lf 3422724115)) (node (lf 65424633159703) (lf 774711505488019496) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804250415303) (lf 1008906378532208694) (lf 135804250415303) (lf 135804250415303)) (node (lf 141303956054201) (lf 1153030365653811212) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 14832607389) (lf 918841538044854318) (lf 14832607389) (lf 14832607389)) (node (lf 532541) (lf 1144026466142371916) (lf 532541) (lf 532541)) (node (lf 8523604055) (lf 738675560167014408) (lf 8523604055) (lf 8523604055)) (node (lf 3244303) (lf 828752501456273430) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1204363) (lf 3440987) (lf 17181229094) (lf 1204363)) (node (lf 101716168319113) (lf 112163272900684) (lf 101716168319113) (lf 101716168319113)) (node (lf 1035945575462789314) (lf 7527172396562072010796) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1941613) (lf 2056376) (lf 1941613) (lf 1941613))) (node (node (lf 13624254603) (lf 810733699330375708) (lf 130855172161606) (lf 13624254603)) (node (lf 1071961176664227982) (lf 783712102304301084) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 53331750412361) (lf 7084369478396991160372) (lf 53331750412361) (lf 53331750412361)) (node (lf 69827109511223) (lf 101164196954120) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 12147990677) (lf 139648580960323) (lf 12147990677) (lf 12147990677)) (node (lf 7010591510958326464662) (lf 963864888861179948) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 66526963769431) (lf 9150503900445091135552) (lf 66526963769431) (lf 66526963769431)) (node (lf 1720444884563640414) (lf 1153011674090078222) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 123158188507292) (lf 900818892459933748) (lf 123158188507292) (lf 123158188507292)) (node (lf 4362592303) (lf 7379481348182792060968) (lf 4362592303) (lf 4362592303)) (node (lf 17248821471) (lf 891797947766325260) (lf 17248821471) (lf 17248821471)) (node (lf 3162407) (lf 891795194960723990) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4630814725) (lf 3309923) (lf 129749620490288) (lf 4630814725)) (node (lf 8633859947400709554314) (lf 123158389325902) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 119310502125765) (lf 9150593961442522431532) (lf 119310502125765) (lf 119310502125765)) (node (lf 69826438324303) (lf 1130533261996294212) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 112711552835723) (lf 963856087936163868) (lf 135254426697816) (lf 112711552835723)) (node (lf 16308953267) (lf 819740899323330588) (lf 16308953267) (lf 16308953267)) (node (lf 16443449555) (lf 8265042163909842763828) (lf 16443449555) (lf 16443449555)) (node (lf 140204444672215) (lf 140746615816200) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 118209782145159) (lf 1008913530189774888) (lf 118209782145159) (lf 118209782145159)) (node (lf 864792845495992488) (lf 900818892124389428) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 16711885001) (lf 9371864833728054919240) (lf 16711885001) (lf 16711885001)) (node (lf 17249067233) (lf 1071934784022380558) (lf 17249067233) (lf 17249067233))) (node (node (lf 95119098552453) (lf 878307492667850806) (lf 95119098552453) (lf 95119098552453)) (node (lf 1581121) (lf 900812289685913640) (lf 1581121) (lf 1581121)) (node (lf 1876131) (lf 16845537300) (lf 1876131) (lf 1876131)) (node (lf 3326259) (lf 891802890870849572) (lf 3326259) (lf 3326259)))) (node (node (node (lf 4764803079) (lf 3187075) (lf 13289062470) (lf 4764803079)) (node (lf 130304812884133) (lf 810734804814692380) (lf 130304812884133) (lf 130304812884133)) (node (lf 44535388921869) (lf 7896026214343152943150) (lf 44535388921869) (lf 44535388921869)) (node (lf 17181819116) (lf 2056272) (lf 17181819116) (lf 17181819116))) (node (node (lf 1216014783430647814) (lf 95668115365934) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 134702859493557) (lf 9371846795140289593372) (lf 134702859493557) (lf 134702859493557)) (node (lf 1098999269451923604) (lf 9371954894725486215220) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 9372063017957162926262) (lf 1153011673955860492) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 1269787) (lf 94568939372588) (lf 1269787) (lf 1269787)) (node (lf 1548443) (lf 918839887703670848) (lf 1548443) (lf 1548443)) (node (lf 2056403) (lf 9371909871923351961676) (lf 2056403) (lf 2056403)) (node (lf 3449251) (lf 972858889278455828) (lf 3449251) (lf 3449251))) (node (node (lf 56628003282983) (lf 918841539252813888) (lf 56628003282983) (lf 56628003282983)) (node (lf 581699) (lf 9371909852132142661672) (lf 581699) (lf 581699)) (node (lf 7852564517) (lf 16845668388) (lf 7852564517) (lf 7852564517)) (node (lf 3440961) (lf 1153030367264423972) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 548871) (lf 3211601) (lf 1107986674543935526) (lf 548871)) (node (lf 8486322024707295297670) (lf 109962102161480) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8412634141899923931268) (lf 7527091331768779194412) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16577781959) (lf 16844980272) (lf 16577781959) (lf 16577781959))) (node (node (lf 9740205152082650513412) (lf 112163272884259) (lf 118760409858116) (lf 9740205152082650513412)) (node (lf 91277957943850287122169894) (lf 7379472334386467536924) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1062970472097415308) (lf 9150503890549486485550) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16712114419) (lf 6124985639985762959368) (lf 16712114419) (lf 16712114419))) (node (node (lf 12013723795) (lf 117658348077091) (lf 12013723795) (lf 12013723795)) (node (lf 11437512780695877238806) (lf 918826693564137512) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 135804116164759) (lf 9371909859828724056118) (lf 135804116164759) (lf 135804116164759)) (node (lf 1121531563521802424) (lf 140746884251660) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 14966579351) (lf 1008901980485435427) (lf 14966579351) (lf 14966579351)) (node (lf 4094009373) (lf 139648580960334) (lf 4094009373) (lf 4094009373)) (node (lf 17114587351) (lf 138001058430984) (lf 17114587351) (lf 17114587351)) (node (lf 3375389) (lf 101165136478230) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1597587) (lf 3318163) (lf 1507376) (lf 1597587)) (node (lf 828755251310133384) (lf 1008918477656555596) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1035945575395639430) (lf 918828887218683948) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7315693613) (lf 135252279517302) (lf 7315693613) (lf 7315693613))) (node (node (lf 7453250302387237781643) (lf 878301993364799516) (lf 1153051260267364422) (lf 7453250302387237781643)) (node (lf 35737416605737) (lf 9371729701549977747484) (lf 35737416605737) (lf 35737416605737)) (node (lf 1513262256791060552) (lf 8264961099116549947444) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 69826975260759) (lf 891813890416492552) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 3691175955) (lf 810740302842593320) (lf 3691175955) (lf 3691175955)) (node (lf 9076653869361651826838) (lf 810743601041932334) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 66526963769417) (lf 1116998268757852224) (lf 66526963769417) (lf 66526963769417)) (node (lf 14093884494345342271550) (lf 101164599607310) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 352291) (lf 918841538447507508) (lf 352291) (lf 352291)) (node (lf 8523341871) (lf 8264952085320225423400) (lf 8523341871) (lf 8523341871)) (node (lf 1153045214564942040) (lf 1071941932861472780) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3457321) (lf 140747555340310) (lf 3457321) (lf 3457321)))) (node (node (node (lf 13221568645) (lf 3244397) (lf 1062968266563715120) (lf 13221568645)) (node (lf 59926403964941) (lf 139651063988302) (lf 59926403964941) (lf 59926403964941)) (node (lf 118760746303684) (lf 7084360467899201519662) (lf 118760746303684) (lf 118760746303684)) (node (lf 61029808201775) (lf 140754334285892) (lf 61029808201775) (lf 61029808201775))) (node (node (lf 11611119757) (lf 1008913529384468508) (lf 11611119757) (lf 11611119757)) (node (lf 64324987412517) (lf 9371765730346996776988) (lf 64324987412517) (lf 64324987412517)) (node (lf 14832836805) (lf 7896125296833490157620) (lf 14832836805) (lf 14832836805)) (node (lf 136905775308983) (lf 135249057988616) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 963870385950048390) (lf 783720896249823267) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1116998273120764072) (lf 1008905283181477940) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 778267) (lf 8265105225299742343240) (lf 778267) (lf 778267)) (node (lf 17248821441) (lf 8781623034677966864398) (lf 17248821441) (lf 17248821441))) (node (node (lf 125905424130181) (lf 100060793167926) (lf 125905424130181) (lf 125905424130181)) (node (lf 1441187619047702576) (lf 9371846801737359360040) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1892515) (lf 1130522263792844822) (lf 1892515) (lf 1892515)) (node (lf 3359031) (lf 1098968476816900132) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4764917767) (lf 3416479) (lf 17181376592) (lf 4764917767)) (node (lf 1062952877763674276) (lf 918821195871780892) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 59928820162573) (lf 7379562416274619760686) (lf 59928820162573) (lf 59928820162573)) (node (lf 2097388) (lf 14496784472) (lf 2097388) (lf 2097388))) (node (node (lf 11745222791) (lf 107214464598068) (lf 11745222791) (lf 11745222791)) (node (lf 103915996881045) (lf 9150503880653881835548) (lf 103915996881045) (lf 103915996881045)) (node (lf 48934106488855) (lf 7896071254737473241142) (lf 48934106488855) (lf 48934106488855)) (node (lf 1693419988264583256) (lf 76971183046668) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1269907) (lf 1008913530458210348) (lf 1269907) (lf 1269907)) (node (lf 1564827) (lf 1116998271308333120) (lf 1564827) (lf 1564827)) (node (lf 9224371956932425629850) (lf 1008923970718318670) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3383707) (lf 140747420860436) (lf 3383707) (lf 3383707))) (node (node (lf 88858040197222780681601030) (lf 107215269249088) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1630403) (lf 6641611587432091074604) (lf 1630403) (lf 1630403)) (node (lf 15906676901) (lf 140754334023716) (lf 15906676901) (lf 15906676901)) (node (lf 3547567) (lf 1153040262869221412) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1138821) (lf 3277139) (lf 108862791794726) (lf 1138821)) (node (lf 26940786663433) (lf 1008916274136809507) (lf 26940786663433) (lf 26940786663433)) (node (lf 47834057990151) (lf 9150404810258172526636) (lf 47834057990151) (lf 47834057990151)) (node (lf 7449976939) (lf 138005084799024) (lf 7449976939) (lf 7449976939))) (node (node (lf 13490004101) (lf 107212988186652) (lf 17181474884) (lf 13490004101)) (node (lf 131403384971407) (lf 8264916049926136627228) (lf 131403384971407) (lf 131403384971407)) (node (lf 61028331806735) (lf 1116988373153202222) (lf 61028331806735) (lf 61028331806735)) (node (lf 136905641205941) (lf 675614714117668872) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1946329107) (lf 123156242350176) (lf 1946329107) (lf 1946329107)) (node (lf 101717107859607) (lf 1144006674933071912) (lf 101717107859607) (lf 101717107859607)) (node (lf 9076798002144061571270) (lf 900825483825446976) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2056435) (lf 17181016076) (lf 2056435) (lf 2056435))) (node (node (lf 1302685) (lf 1116988376039227438) (lf 1302685) (lf 1302685)) (node (lf 12953559213) (lf 1117015863494377568) (lf 12953559213) (lf 12953559213)) (node (lf 1843297) (lf 698139315498287116) (lf 1843297) (lf 1843297)) (node (lf 3490077) (lf 891813891356016662) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1409359877) (lf 3473761) (lf 17181376560) (lf 1409359877)) (node (lf 3154485291) (lf 1117004870861127756) (lf 3154485291) (lf 3154485291)) (node (lf 40136939708425) (lf 9371864818334892130348) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906726061) (lf 891820488761327684) (lf 15906726061) (lf 15906726061))) (node (node (lf 24740957888517) (lf 900805692213452828) (lf 15972810832) (lf 24740957888517)) (node (lf 3691421747) (lf 7527082315773431414812) (lf 3691421747) (lf 3691421747)) (node (lf 12470512451469747699730) (lf 7527136372163099492404) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 69826975031351) (lf 1062950676256882696) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 5838921751) (lf 900827139132686376) (lf 5838921751) (lf 5838921751)) (node (lf 136901614297269) (lf 918829992099020846) (lf 136901614297269) (lf 136901614297269)) (node (lf 15101272279) (lf 9371909865326282195008) (lf 15101272279) (lf 15101272279)) (node (lf 9445881521099734106334) (lf 1062927584633159694) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1400995) (lf 1008905279020367907) (lf 1400995) (lf 1400995)) (node (lf 17114341567) (lf 7896026211044618059816) (lf 17114341567) (lf 17114341567)) (node (lf 843843) (lf 891797947900542990) (lf 843843) (lf 843843)) (node (lf 3359023) (lf 17181098006) (lf 3359023) (lf 3359023)))) (node (node (node (lf 11074183301) (lf 3178869) (lf 16375513136) (lf 11074183301)) (node (lf 59926403915789) (lf 1117010363385823299) (lf 59926403915789) (lf 59926403915789)) (node (lf 118760746287240) (lf 7896017207143898185774) (lf 118760746287240) (lf 118760746287240)) (node (lf 16040943791) (lf 1130522267014070342) (lf 16040943791) (lf 16040943791))) (node (node (lf 112711552835717) (lf 1144003926019784732) (lf 112711552835717) (lf 112711552835717)) (node (lf 11363716799950764670996) (lf 7896071240443822080028) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 14564237461) (lf 963869282075787316) (lf 14564237461) (lf 14564237461)) (node (lf 140204310323415) (lf 828743704692031500) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 5972877333) (lf 819749701120606252) (lf 5972877333) (lf 5972877333)) (node (lf 516147) (lf 900819991636017206) (lf 516147) (lf 516147)) (node (lf 1810635) (lf 9371954905720602493000) (lf 1810635) (lf 1810635)) (node (lf 3195139) (lf 675621311187435540) (lf 3195139) (lf 3195139))) (node (node (lf 125906229436549) (lf 1008913531129298998) (lf 125906229436549) (lf 125906229436549)) (node (lf 17248559295) (lf 9150503887250951602216) (lf 17248559295) (lf 17248559295)) (node (lf 1990851) (lf 747687708499165220) (lf 1990851) (lf 1990851)) (node (lf 3359035) (lf 891813892295540772) (lf 3359035) (lf 3359035)))) (node (node (node (lf 11208302727) (lf 3539325) (lf 15839199340) (lf 11208302727)) (node (lf 1062952877763625100) (lf 1116979579476443164) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 12249124497688531386380) (lf 8265006131814288850990) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 7852679219) (lf 16846258284) (lf 7852679219) (lf 7852679219))) (node (node (lf 783713206178758790) (lf 105564056305728) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 9002857885867424759972) (lf 1116978477548552220) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 65426780905495) (lf 900819986267308086) (lf 65426780905495) (lf 65426780905495)) (node (lf 136905775554777) (lf 1098955282677366796) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 1279038238836817932) (lf 810743593928343587) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 2056371) (lf 963880282023968840) (lf 2056371) (lf 2056371)) (node (lf 1810637) (lf 1144037459110920270) (lf 1810637) (lf 1810637)) (node (lf 3293449) (lf 1062950677062189076) (lf 3293449) (lf 3293449))) (node (node (lf 100617059377319) (lf 963877535526600768) (lf 100617059377319) (lf 100617059377319)) (node (lf 11953832472922519257092) (lf 783720898397323308) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1099008066820014244) (lf 882796796832153638) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3293509) (lf 17181212708) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1138823) (lf 3424599) (lf 118758396592166) (lf 1138823)) (node (lf 1333088032240467976) (lf 1144024269602144328) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 98531217821732469624815622) (lf 7896071249239915102252) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040943819) (lf 12349300816) (lf 16040943819) (lf 16040943819))) (node (node (lf 1006739467) (lf 878296495806578716) (lf 118760544075846) (lf 1006739467)) (node (lf 855780147877691534) (lf 6715398554930970476572) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 100949364644900102929465358) (lf 9371909855430677545006) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 2023543) (lf 90169080578056) (lf 2023543) (lf 2023543))) (node (node (lf 10537312403) (lf 136350381883512) (lf 10537312403) (lf 10537312403)) (node (lf 135801968418983) (lf 864785697058848812) (lf 135801968418983) (lf 135801968418983)) (node (lf 9076798002144061472918) (lf 9371846814931498893376) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 25502318652) (lf 738668407435853838) (lf 25502318652) (lf 25502318652))) (node (node (lf 1581213) (lf 819754099167117364) (lf 1581213) (lf 1581213)) (node (lf 12684992669) (lf 7379472340983537303592) (lf 12684992669) (lf 12684992669)) (node (lf 193520556818520) (lf 747682759690207244) (lf 193520556818520) (lf 193520556818520)) (node (lf 3227941) (lf 1062950677196406806) (lf 3227941) (lf 3227941)))) (node (node (node (lf 2483134469) (lf 3162467) (lf 1062958370958917680) (lf 2483134469)) (node (lf 15772000427) (lf 117653516173379) (lf 15772000427) (lf 15772000427)) (node (lf 48933703852101) (lf 1144008871808450604) (lf 48933703852101) (lf 48933703852101)) (node (lf 15906480301) (lf 972885282054144068) (lf 15906480301) (lf 15906480301))) (node (node (lf 9887797121270128132100) (lf 89620667285532) (lf 140753998102608) (lf 9887797121270128132100)) (node (lf 12282405043) (lf 9150395794262824747036) (lf 12282405043) (lf 12282405043)) (node (lf 16309215443) (lf 9150449850652492824628) (lf 16309215443) (lf 16309215443)) (node (lf 140204444672243) (lf 1153029265873731592) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 118209782145171) (lf 963862690173468712) (lf 118209782145171) (lf 118209782145171)) (node (lf 106115288703145) (lf 1116988375703683118) (lf 106115288703145) (lf 106115288703145)) (node (lf 136904298930391) (lf 918844280381472840) (lf 136904298930391) (lf 136904298930391)) (node (lf 9408965512754617893054) (lf 107761669537806) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 88255274378863047984037892) (lf 1116991674574110772) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12819226783) (lf 7896071247040891846696) (lf 12819226783) (lf 12819226783)) (node (lf 1892581) (lf 140754333843470) (lf 1892581) (lf 1892581)) (node (lf 3244337) (lf 828753601907441700) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1105927) (lf 3252619) (lf 107764488208452) (lf 1105927)) (node (lf 90673421238057828838834188) (lf 1144037459110920259) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 13758980235) (lf 7084369475098456277038) (lf 13758980235) (lf 13758980235)) (node (lf 140203773485231) (lf 140754334302278) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 43433863536647) (lf 94568940027948) (lf 43433863536647) (lf 43433863536647)) (node (lf 134702322573477) (lf 7527172387765978988572) (lf 134702322573477) (lf 134702322573477)) (node (lf 1098999269854691524) (lf 8265105214304626065460) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 9372063017957968363734) (lf 7305649320498383061004) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 1261056275651919880) (lf 900814494413422636) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 11584834534455200006170) (lf 1008906382693105718) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1827019) (lf 1117004865827618892) (lf 1827019) (lf 1827019)) (node (lf 3293443) (lf 7305649324896429572116) (lf 3293443) (lf 3293443))) (node (node (lf 8412526037914533249156) (lf 900825483422752832) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 17248559289) (lf 1116985074618318888) (lf 17248559289) (lf 17248559289)) (node (lf 7852630117) (lf 138001058660388) (lf 7852630117) (lf 7852630117)) (node (lf 3522875) (lf 140749837729828) (lf 3522875) (lf 3522875)))) (node (node (node (lf 13355835527) (lf 3441023) (lf 140753998643318) (lf 13355835527)) (node (lf 61026184060971) (lf 756690504540028956) (lf 61026184060971) (lf 61026184060971)) (node (lf 130306960629957) (lf 900815588220796974) (lf 130306960629957) (lf 130306960629957)) (node (lf 16577880275) (lf 16846323828) (lf 16577880275) (lf 16577880275))) (node (node (lf 1155209) (lf 109961766568003) (lf 1155209) (lf 1155209)) (node (lf 9002857885867424645268) (lf 9371909845535072895004) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 103367511405016791359471638) (lf 8265060179407863906358) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 136905775325369) (lf 1062950676525318156) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 12684861589) (lf 864786796906020910) (lf 12684861589) (lf 12684861589)) (node (lf 1548349) (lf 112160789872716) (lf 1548349) (lf 1548349)) (node (lf 6510338135) (lf 9372062999808240975958) (lf 6510338135) (lf 6510338135)) (node (lf 3244301) (lf 9932767252) (lf 3244301) (lf 3244301))) (node (node (lf 127005875314855) (lf 1008913531800387648) (lf 127005875314855) (lf 127005875314855)) (node (lf 13758963909) (lf 9371729710346070769708) (lf 13758963909) (lf 13758963909)) (node (lf 7449927719) (lf 16845684774) (lf 7449927719) (lf 7449927719)) (node (lf 3293511) (lf 972868784883105830) (lf 3293511) (lf 3293511)))))) (node (node (node (node (node (lf 90117) (lf 3359055) (lf 101166210482214) (lf 90117)) (node (lf 8486322024707362447522) (lf 1144019866924638272) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 15369609413) (lf 9150395803058917769260) (lf 15369609413) (lf 15369609413)) (node (lf 16577847527) (lf 140754334040102) (lf 16577847527) (lf 16577847527))) (node (node (lf 1122313) (lf 95668450910254) (lf 972885277557784644) (lf 1122313)) (node (lf 61026049810471) (lf 6641602571436743295004) (lf 61026049810471) (lf 61026049810471)) (node (lf 1062962225558880396) (lf 918829986730311726) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 8121131109) (lf 1108016360619688046) (lf 8121131109) (lf 8121131109))) (node (node (lf 5570207763) (lf 10940039246) (lf 5570207763) (lf 5570207763)) (node (lf 11437260579116744491030) (lf 783718704742776872) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 119311441649815) (lf 1144014369366589494) (lf 119311441649815) (lf 119311441649815)) (node (lf 1153058410315284696) (lf 972854491232206860) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 8117414155484147122316) (lf 95668451000366) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4094074925) (lf 117658348077134) (lf 4094074925) (lf 4094074925)) (node (lf 8523604047) (lf 1130493675550572552) (lf 8523604047) (lf 8523604047)) (node (lf 3408153) (lf 90170020102166) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1335435) (lf 3473755) (lf 108863999754288) (lf 1335435)) (node (lf 828755251310133384) (lf 963882476215304227) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 963880284776317062) (lf 900814488709169196) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7315742797) (lf 138004548485228) (lf 7315742797) (lf 7315742797))) (node (node (lf 11476787339) (lf 878300893853155356) (lf 134153707094086) (lf 11476787339)) (node (lf 26941189365801) (lf 7895990175650529263644) (lf 26941189365801) (lf 26941189365801)) (node (lf 53331750395977) (lf 7379517383576880857140) (lf 53331750395977) (lf 53331750395977)) (node (lf 66528440279127) (lf 972852292208689160) (lf 66528440279127) (lf 66528440279127))) (node (node (lf 12147925125) (lf 139651064250494) (lf 12147925125) (lf 12147925125)) (node (lf 9076653869361651925158) (lf 1008900885134966828) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510288983) (lf 9371864829330008408128) (lf 6510288983) (lf 6510288983)) (node (lf 1720444884563640382) (lf 828753600431046670) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1335331) (lf 900827139937992756) (lf 1335331) (lf 1335331)) (node (lf 8523358271) (lf 7527055300772736909352) (lf 8523358271) (lf 8523358271)) (node (lf 15101305049) (lf 10403020812) (lf 15101305049) (lf 15101305049)) (node (lf 3227943) (lf 108861718052886) (lf 3227943) (lf 3227943)))) (node (node (node (lf 9463472261) (lf 3342691) (lf 130849266335792) (lf 9463472261)) (node (lf 1417261) (lf 136347495546947) (lf 1417261) (lf 1417261)) (node (lf 110514274869385) (lf 9371954890327439704108) (lf 110514274869385) (lf 110514274869385)) (node (lf 69826438324271) (lf 1071964473856475204) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 10537246853) (lf 963877533110681628) (lf 17181638744) (lf 10537246853)) (node (lf 16308920467) (lf 7896026204447548293148) (lf 16308920467) (lf 16308920467)) (node (lf 14564352149) (lf 9150485879449511854132) (lf 14564352149) (lf 14564352149)) (node (lf 140204444672183) (lf 118756383326216) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 819742003734659206) (lf 1116985077504344104) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1116998273120780468) (lf 918833290633904180) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 136904298930377) (lf 1008916274136858696) (lf 136904298930377) (lf 136904298930377)) (node (lf 17249067201) (lf 1107963581578215438) (lf 17249067201) (lf 17249067201))) (node (node (lf 125905692598437) (lf 900819985864613942) (lf 125905692598437) (lf 125905692598437)) (node (lf 1441187619047702576) (lf 7896107275837910876200) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1925351) (lf 140754333892628) (lf 1925351) (lf 1925351)) (node (lf 3375413) (lf 972867685371478052) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1543626759) (lf 3219847) (lf 1107994372333289542) (lf 1543626759)) (node (lf 130303739076749) (lf 819742004069449756) (lf 130303739076749) (lf 130303739076749)) (node (lf 59928551710733) (lf 8264961095818015064110) (lf 59928551710733) (lf 59928551710733)) (node (lf 1949932) (lf 138004547862608) (lf 1949932) (lf 1949932))) (node (node (lf 10671480971) (lf 98966650126371) (lf 10671480971) (lf 10671480971)) (node (lf 101716973625493) (lf 918820091125661724) (lf 101716973625493) (lf 101716973625493)) (node (lf 1098999269854576788) (lf 9372062981116543303732) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 9372058511608756486326) (lf 747674507178983436) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 237595) (lf 1008900880973791267) (lf 237595) (lf 237595)) (node (lf 2056381) (lf 105563720106048) (lf 2056381) (lf 2056381)) (node (lf 1728667) (lf 9150593979034708475980) (lf 1728667) (lf 1728667)) (node (lf 3482023) (lf 9932505108) (lf 3482023) (lf 3482023))) (node (node (lf 56627600613383) (lf 105558351282211) (lf 56627600613383) (lf 56627600613383)) (node (lf 614467) (lf 9150593959243499175976) (lf 614467) (lf 614467)) (node (lf 6778560549) (lf 1130533259848810532) (lf 6778560549) (lf 6778560549)) (node (lf 3473729) (lf 11006509092) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 548875) (lf 3244369) (lf 140749837746214) (lf 548875)) (node (lf 1384489) (lf 109964249645128) (lf 1384489) (lf 1384489)) (node (lf 1630279) (lf 819749695416352812) (lf 1630279) (lf 1630279)) (node (lf 16577781927) (lf 1269808) (lf 16577781927) (lf 16577781927))) (node (node (lf 11342520455) (lf 136350381572163) (lf 1153040265016705092) (lf 11342520455)) (node (lf 91277957943850287122169870) (lf 7527046286976412385308) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 61028331806795) (lf 9371864819434403758126) (lf 61028331806795) (lf 61028331806795)) (node (lf 136905641320629) (lf 666607514862911496) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 14161207443) (lf 117658684211286) (lf 14161207443) (lf 14161207443)) (node (lf 11437512784544503480342) (lf 92369580572712) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 122609976533143) (lf 9150593966940080570422) (lf 122609976533143) (lf 122609976533143)) (node (lf 1153058410315055288) (lf 118756651761676) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 12819095695) (lf 1008901984982138926) (lf 12819095695) (lf 12819095695)) (node (lf 499757) (lf 1008923974879150166) (lf 499757) (lf 499757)) (node (lf 14967038111) (lf 10402988040) (lf 14967038111) (lf 14967038111)) (node (lf 3391773) (lf 972859988790083606) (lf 3391773) (lf 3391773)))) (node (node (node (lf 7158066364012550996100) (lf 3375457) (lf 129754720993328) (lf 7158066364012550996100)) (node (lf 101166412513416) (lf 1008918473160097859) (lf 101166412513416) (lf 101166412513416)) (node (lf 1646665) (lf 7896125292435443646508) (lf 1646665) (lf 1646665)) (node (lf 7315497005) (lf 17181376539) (lf 7315497005) (lf 7315497005))) (node (node (lf 1155085) (lf 864780749122306076) (lf 1153056757825585222) (lf 1155085)) (node (lf 1369121227842879528) (lf 6715425576528734748700) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 1728595) (lf 9150404814656219037748) (lf 1728595) (lf 1728595)) (node (lf 69826975260727) (lf 101164197216264) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 5838659603) (lf 819747502097350696) (lf 5838659603) (lf 5838659603)) (node (lf 9076653868811560468630) (lf 819750800296689710) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510288969) (lf 1144019866924728384) (lf 6510288969) (lf 6510288969)) (node (lf 141304358953199) (lf 882783596853985294) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 417827) (lf 98966985883700) (lf 417827) (lf 417827)) (node (lf 12953575607) (lf 9371756729744811786280) (lf 12953575607) (lf 12953575607)) (node (lf 843877) (lf 140754333827084) (lf 843877) (lf 843877)) (node (lf 3309867) (lf 118757322850326) (lf 3309867) (lf 3309867)))) (node (node (node (lf 10000375941) (lf 3211631) (lf 1071975465952673840) (lf 10000375941)) (node (lf 26941055082509) (lf 1008923970718318659) (lf 26941055082509) (lf 26941055082509)) (node (lf 972888033719779464) (lf 7379508373079091216430) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 69826438094895) (lf 108862053679174) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 13758603405) (lf 1116982328255512604) (lf 13758603405) (lf 13758603405)) (node (lf 64324987297813) (lf 7379562406379015110684) (lf 64324987297813) (lf 64324987297813)) (node (lf 16443482329) (lf 8265060178308352278580) (lf 16443482329) (lf 16443482329)) (node (lf 140204310421719) (lf 17180983304) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 963870386419851398) (lf 783720904101576748) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 516157) (lf 1116991674238566452) (lf 516157) (lf 516157)) (node (lf 1558297153620230170) (lf 9150548940839411433544) (lf 1558297153620230170) (lf 1558297153620230170)) (node (lf 1157564758855778496) (lf 9076770939857856561166) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 99517413499013) (lf 963870386754863158) (lf 99517413499013) (lf 99517413499013)) (node (lf 175926223028272) (lf 918826688195428392) (lf 175926223028272) (lf 175926223028272)) (node (lf 1990891) (lf 10403102742) (lf 1990891) (lf 1990891)) (node (lf 3408183) (lf 1107975676205858852) (lf 3408183) (lf 3408183)))) (node (node (node (lf 4765048839) (lf 3441021) (lf 14497022040) (lf 4765048839)) (node (lf 1062944631225090188) (lf 86871888216092) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 59928551661581) (lf 7527136368864564609070) (lf 59928551661581) (lf 59928551661581)) (node (lf 1990771) (lf 16846094424) (lf 1990771) (lf 1990771))) (node (node (lf 11745353871) (lf 100066161770531) (lf 11745353871) (lf 11745353871)) (node (lf 134702859460757) (lf 9371864809538799108124) (lf 134702859460757) (lf 134702859460757)) (node (lf 65426915254295) (lf 8265006136212335362102) (lf 65426915254295) (lf 65426915254295)) (node (lf 206716307161176) (lf 972854491231944716) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1269899) (lf 1116987276527599660) (lf 1269899) (lf 1269899)) (node (lf 2056383) (lf 1144019869072605248) (lf 2056383) (lf 2056383)) (node (lf 1843421) (lf 1117010363385823310) (lf 1843421) (lf 1843421)) (node (lf 3178761) (lf 891813891221798932) (lf 3178761) (lf 3178761))) (node (node (lf 88859811084653856798556166) (lf 963875879145439267) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1663171) (lf 6715398563727063498796) (lf 1663171) (lf 1663171)) (node (lf 16443547845) (lf 91262686642203) (lf 16443547845) (lf 16443547845)) (node (lf 3178821) (lf 129753378816036) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1204357) (lf 3293523) (lf 11140726822) (lf 1204357)) (node (lf 26940786647049) (lf 1008916280780783688) (lf 26940786647049) (lf 26940786647049)) (node (lf 56630687883271) (lf 9371765739143089799212) (lf 56630687883271) (lf 56630687883271)) (node (lf 16040960235) (lf 17180262427) (lf 16040960235) (lf 16040960235))) (node (node (lf 13490266249) (lf 756694358065217564) (lf 972886377069412422) (lf 13490266249)) (node (lf 105015105872015) (lf 9150359765465805717532) (lf 105015105872015) (lf 105015105872015)) (node (lf 61028197523471) (lf 1144009971320078382) (lf 61028197523471) (lf 61028197523471)) (node (lf 16712114357) (lf 828744803935240200) (lf 16712114357) (lf 16712114357))) (node (node (lf 1946329093) (lf 123155906297923) (lf 1946329093) (lf 1946329093)) (node (lf 135802102669479) (lf 783720903766032428) (lf 135802102669479) (lf 135802102669479)) (node (lf 8191327264458147414166) (lf 7896107289032050409536) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2056427) (lf 828743704826249230) (lf 2056427) (lf 2056427))) (node (node (lf 15100797085) (lf 1144009971319816227) (lf 15100797085) (lf 15100797085)) (node (lf 12953559197) (lf 1144037461258649696) (lf 12953559197) (lf 12953559197)) (node (lf 53332690018385) (lf 1130484879725854732) (lf 53332690018385) (lf 53332690018385)) (node (lf 3522845) (lf 101165136740374) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2483101701) (lf 3490145) (lf 13153894448) (lf 2483101701)) (node (lf 90068884478223274941366282) (lf 1144026463994478659) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 48933703852103) (lf 963864884029276204) (lf 48933703852103) (lf 48933703852103)) (node (lf 130307900154029) (lf 1130512371275055172) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 42333143932933) (lf 900827138327379996) (lf 16375513168) (lf 42333143932933)) (node (lf 3691405331) (lf 810733700068573212) (lf 3691405331) (lf 3691405331)) (node (lf 1761491) (lf 864790089736650804) (lf 1761491) (lf 1761491)) (node (lf 65427854778423) (lf 1107986672530669576) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 47832446984211) (lf 918826693899681832) (lf 47832446984211) (lf 47832446984211)) (node (lf 106115288719529) (lf 95668115456046) (lf 106115288719529) (lf 106115288719529)) (node (lf 14564384969) (lf 9150593972437638709312) (lf 14564384969) (lf 14564384969)) (node (lf 9445881521099734106302) (lf 972878684111962126) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1466531) (lf 1008905283517022260) (lf 1466531) (lf 1466531)) (node (lf 12819292335) (lf 8264961092519480180776) (lf 12819292335) (lf 12819292335)) (node (lf 843811) (lf 1130512367651176462) (lf 843811) (lf 843811)) (node (lf 3457327) (lf 1153055655092715542) (lf 3457327) (lf 3457327)))) (node (node (node (lf 13221666949) (lf 3228021) (lf 2097200) (lf 13221666949)) (node (lf 90671650296583557193433100) (lf 1144031964036055126) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1663051) (lf 8264952088618760306734) (lf 1663051) (lf 1663051)) (node (lf 17114718439) (lf 13288824902) (lf 17114718439) (lf 17114718439))) (node (node (lf 112711552966797) (lf 1144000075715338268) (lf 112711552966797) (lf 112711552966797)) (node (lf 101716973740197) (lf 8265006121918684200988) (lf 101716973740197) (lf 101716973740197)) (node (lf 16443482309) (lf 1008905279020580916) (lf 16443482309) (lf 16443482309)) (node (lf 140204310323383) (lf 828744804203675660) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 5972877321) (lf 864785690750451747) (lf 5972877321) (lf 5972877321)) (node (lf 516123) (lf 918834390145531958) (lf 516123) (lf 516123)) (node (lf 2056413) (lf 9372062992111659581512) (lf 2056413) (lf 2056413)) (node (lf 3219847) (lf 828744804740546580) (lf 3219847) (lf 3219847))) (node (node (lf 6641602578041397330052) (lf 1116992774085738550) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12953559225) (lf 9371864816135868874792) (lf 12953559225) (lf 12953559225)) (node (lf 1990819) (lf 90170355744804) (lf 1990819) (lf 1990819)) (node (lf 3391803) (lf 12349374500) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13355786375) (lf 3359103) (lf 16376070260) (lf 13355786375)) (node (lf 1433647) (lf 1144001177240715292) (lf 1433647) (lf 1433647)) (node (lf 130305886871749) (lf 9150449847353957941294) (lf 130305886871749) (lf 130305886871749)) (node (lf 7986896979) (lf 15973179502) (lf 7986896979) (lf 7986896979))) (node (node (lf 9597722761) (lf 105563720015936) (lf 9597722761) (lf 9597722761)) (node (lf 9002857885867424759956) (lf 1144000075715428380) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 103367511432038939215151174) (lf 8265042165009354391606) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 136905775554745) (lf 140746883989516) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1279055281468424212) (lf 810743601377476654) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 1400987) (lf 1008916278297755720) (lf 1400987) (lf 1400987)) (node (lf 1810589) (lf 1144050653250650190) (lf 1810589) (lf 1810589)) (node (lf 3326217) (lf 140749837598740) (lf 3326217) (lf 3326217))) (node (node (lf 96218610196615) (lf 1008911876090232867) (lf 96218610196615) (lf 96218610196615)) (node (lf 97926681079912863791333380) (lf 7895990184446622285868) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892455) (lf 1130511269750145062) (lf 1892455) (lf 1892455)) (node (lf 3342661) (lf 1153052357497307172) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1204359) (lf 3490135) (lf 8781623047872106397734) (lf 1204359)) (node (lf 101716168335525) (lf 112155421147171) (lf 101716168335525) (lf 101716168335525)) (node (lf 98531217821735768159698950) (lf 8265006130714777223212) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040943787) (lf 16845832272) (lf 16040943787) (lf 16040943787))) (node (node (lf 5033271307) (lf 783715955829489692) (lf 8781623065464292442182) (lf 5033271307)) (node (lf 1071961176664260774) (lf 7084333436405832597532) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 100949364644899552838074382) (lf 9150593962542034059310) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 69827109511283) (lf 828753600028393480) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 12147925139) (lf 136350046027843) (lf 12147925139) (lf 12147925139)) (node (lf 135801968418967) (lf 900814494077878316) (lf 135801968418967) (lf 135801968418967)) (node (lf 9076798001593970114710) (lf 918839882334961728) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 25502253116) (lf 828752500919402510) (lf 25502253116) (lf 25502253116))) (node (node (lf 1843357) (lf 864790088797028387) (lf 1843357) (lf 1843357)) (node (lf 864795044384964764) (lf 774711500119310376) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 193520556818512) (lf 137998104920076) (lf 193520556818512) (lf 193520556818512)) (node (lf 3260709) (lf 1107986673470193686) (lf 3260709) (lf 3260709)))) (node (node (node (lf 4630618117) (lf 3195235) (lf 140750776483888) (lf 4630618117)) (node (lf 11745452171) (lf 117660831105102) (lf 11745452171) (lf 11745452171)) (node (lf 44535120437257) (lf 8265105209906579554348) (lf 44535120437257) (lf 44535120437257)) (node (lf 130307497500845) (lf 1130522266879852612) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10537246859) (lf 85767142006812) (lf 129756868477016) (lf 10537246859)) (node (lf 12148170899) (lf 9371756723147742019612) (lf 12148170899) (lf 12148170899)) (node (lf 14430134419) (lf 9371810779537410097204) (lf 14430134419) (lf 14430134419)) (node (lf 136905775538391) (lf 108860778528776) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 100615985488007) (lf 1008898681950502947) (lf 100615985488007) (lf 100615985488007)) (node (lf 136902151184565) (lf 1144009973467955246) (lf 136902151184565) (lf 136902151184565)) (node (lf 136903762043081) (lf 7896125307828606435400) (lf 136903762043081) (lf 136903762043081)) (node (lf 17249067257) (lf 7969885230639977381902) (lf 17249067257) (lf 17249067257))) (node (node (lf 88255274414891845003001860) (lf 1144013269854748707) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 17114325167) (lf 8265006128515753967656) (lf 17114325167) (lf 17114325167)) (node (lf 1925349) (lf 101165472841748) (lf 1925349) (lf 1925349)) (node (lf 3162419) (lf 7305658340891777351716) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1006706695) (lf 3277175) (lf 13154844740) (lf 1006706695)) (node (lf 95119232770189) (lf 1144037463741677664) (lf 95119232770189) (lf 95119232770189)) (node (lf 15772246155) (lf 7379517380278345973806) (lf 15772246155) (lf 15772246155)) (node (lf 140203773452463) (lf 118757658394704) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1215997189164187654) (lf 94568603738156) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 134702322573461) (lf 900805692616146972) (lf 134702322573461) (lf 134702322573461)) (node (lf 990910679371776148) (lf 9150548929844295155764) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 9372063017957968363702) (lf 7969732107153134878732) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 153937533648916) (lf 900827139401121836) (lf 153937533648916) (lf 153937533648916)) (node (lf 1564861) (lf 1116992773750194230) (lf 1564861) (lf 1564861)) (node (lf 2056415) (lf 1144026463994495052) (lf 2056415) (lf 2056415)) (node (lf 3326211) (lf 90169885884436) (lf 3326211) (lf 3326211))) (node (node (lf 8412526040113556504708) (lf 918839882200645667) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1153027620231151800) (lf 1144006672785195048) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7315693637) (lf 882795697320525860) (lf 7315693637) (lf 7315693637)) (node (lf 3350935) (lf 107763145932836) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11208417415) (lf 3473791) (lf 891820483728162884) (lf 11208417415)) (node (lf 26941189316623) (lf 7895963154052764991516) (lf 26941189316623) (lf 26941189316623)) (node (lf 121509793800333) (lf 7896107279136445759534) (lf 121509793800333) (lf 121509793800333)) (node (lf 16577880243) (lf 16510050422) (lf 16577880243) (lf 16577880243))) (node (node (lf 9530605704) (lf 109964250300488) (lf 9530605704) (lf 9530605704)) (node (lf 1499191) (lf 9150593952646429409308) (lf 1499191) (lf 1499191)) (node (lf 103367511432038939215052822) (lf 9150503894947532996662) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 141303956283609) (lf 107761535320076) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 14832345237) (lf 878307492130979886) (lf 14832345237) (lf 14832345237)) (node (lf 4362575925) (lf 963882481047224396) (lf 4362575925) (lf 4362575925)) (node (lf 6510338127) (lf 9372063005305799114848) (lf 6510338127) (lf 6510338127)) (node (lf 3293453) (lf 140747421122580) (lf 3293453) (lf 3293453))) (node (node (lf 100617059360903) (lf 1116998271643877440) (lf 100617059360903) (lf 100617059360903)) (node (lf 125907840344261) (lf 6715425585324827770924) (lf 125907840344261) (lf 125907840344261)) (node (lf 7986798663) (lf 1071947981182058534) (lf 7986798663) (lf 7986798663)) (node (lf 3342663) (lf 11140464678) (lf 3342663) (lf 3342663)))))) (node (node (node (node (node (lf 155653) (lf 3457359) (lf 972878685722574886) (lf 155653)) (node (lf 8486285992611741450374) (lf 1144021520621748288) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13758931077) (lf 9371756731943835041836) (lf 13758931077) (lf 13758931077)) (node (lf 16040911047) (lf 12348424219) (lf 16040911047) (lf 16040911047))) (node (node (lf 2751537159) (lf 105564055560256) (lf 13153992772) (lf 2751537159)) (node (lf 61026049777679) (lf 6715389547731715719196) (lf 61026049777679) (lf 61026049777679)) (node (lf 1062970472097464460) (lf 7896125293534955274286) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 8121131061) (lf 140754334679156) (lf 8121131061) (lf 8121131061))) (node (node (lf 10134659219) (lf 10603839555) (lf 10134659219) (lf 10134659219)) (node (lf 11437512784544503578662) (lf 819747501761806376) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 135804250415255) (lf 8265105215404137693238) (lf 135804250415255) (lf 135804250415255)) (node (lf 1153058410315284664) (lf 9395896332) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10671546511) (lf 107214061289518) (lf 10671546511) (lf 10671546511)) (node (lf 4094074909) (lf 123155906297934) (lf 4094074909) (lf 4094074909)) (node (lf 15101321431) (lf 747682759421771784) (lf 15101321431) (lf 15101321431)) (node (lf 3424537) (lf 828753600967917590) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1597579) (lf 3490139) (lf 12348686384) (lf 1597579)) (node (lf 101166412513444) (lf 963882483530252364) (lf 101166412513444) (lf 101166412513444)) (node (lf 1035937878814244998) (lf 8265042159511796252716) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7315742765) (lf 134152767889524) (lf 7315742765) (lf 7315742765))) (node (node (lf 13624270987) (lf 819744752848519196) (lf 135253218738246) (lf 13624270987)) (node (lf 35737416622125) (lf 8264925057125391384604) (lf 35737416622125) (lf 35737416622125)) (node (lf 12396644407632502292552) (lf 7527091336166825705524) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 66528440279095) (lf 9127198728) (lf 66528440279095) (lf 66528440279095))) (node (node (lf 810733704834072708) (lf 774711505823563816) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 9076653869361651925142) (lf 1116987276192055340) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 5973401673) (lf 963875879145553984) (lf 5973401673) (lf 5973401673)) (node (lf 1720444884563509310) (lf 747675608838094862) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 303139) (lf 918833290969448500) (lf 303139) (lf 303139)) (node (lf 4228309039) (lf 783718699374067752) (lf 4228309039) (lf 4228309039)) (node (lf 17248821469) (lf 16845471756) (lf 17248821469) (lf 17248821469)) (node (lf 3309863) (lf 1153030366324899862) (lf 3309863) (lf 3309863)))) (node (node (node (lf 10000343173) (lf 3359079) (lf 17180524592) (lf 10000343173)) (node (lf 26941055131685) (lf 136352529055822) (lf 26941055131685) (lf 26941055131685)) (node (lf 119310502125705) (lf 9372062976718496792620) (lf 119310502125705) (lf 119310502125705)) (node (lf 69826438291535) (lf 1130534361507938372) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 11610988677) (lf 1008895937198424092) (lf 1153052360986968152) (lf 11610988677)) (node (lf 8929043885775664726162) (lf 8264961085922410414108) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16443400389) (lf 9371846808334429126708) (lf 16443400389) (lf 16443400389)) (node (lf 136905775440087) (lf 1153040260990173192) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 963857191810515078) (lf 1144006675268616232) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1116994424628740264) (lf 98966650339380) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 1117015867454570696) (lf 1117002666804363336) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 17249018081) (lf 140747018469390) (lf 17249018081) (lf 17249018081))) (node (node (lf 99517145063557) (lf 918834384642531382) (lf 99517145063557) (lf 99517145063557)) (node (lf 1441187619047702576) (lf 8265042157312772997160) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1990887) (lf 82466593529878) (lf 1990887) (lf 1990887)) (node (lf 3391797) (lf 11006246948) (lf 3391797) (lf 3391797)))) (node (node (node (lf 2617368583) (lf 3375485) (lf 140750777417798) (lf 2617368583)) (node (lf 130304812884109) (lf 864778000343236636) (lf 130304812884109) (lf 130304812884109)) (node (lf 59928820162629) (lf 9150404811357684154414) (lf 59928820162629) (lf 59928820162629)) (node (lf 17181819116) (lf 17181139024) (lf 17181819116) (lf 17181819116))) (node (node (lf 11745222795) (lf 98966986539060) (lf 11745222795) (lf 11745222795)) (node (lf 134702591025317) (lf 7896125283639350624284) (lf 134702591025317) (lf 134702591025317)) (node (lf 1761367) (lf 7527136373262611120182) (lf 1761367) (lf 1761367)) (node (lf 2039929) (lf 101164465389580) (lf 2039929) (lf 2039929))) (node (node (lf 1286299) (lf 1008900885470511148) (lf 1286299) (lf 1286299)) (node (lf 1564851) (lf 963875883977457728) (lf 1564851) (lf 1564851)) (node (lf 2056395) (lf 9371954907919625748556) (lf 2056395) (lf 2056395)) (node (lf 3514795) (lf 1062930883168043028) (lf 3514795) (lf 3514795))) (node (node (lf 30239724199943) (lf 105564055650368) (lf 30239724199943) (lf 30239724199943)) (node (lf 680003) (lf 9371954888128416448552) (lf 680003) (lf 680003)) (node (lf 16443613413) (lf 1130537657895387172) (lf 16443613413) (lf 16443613413)) (node (lf 3506497) (lf 118758262374436) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342673) (lf 107763280150566) (lf 77978150488493595035746308)) (node (lf 26940786663461) (lf 963880277192015939) (lf 26940786663461) (lf 26940786663461)) (node (lf 47834058006599) (lf 7896026213243641315372) (lf 47834058006599) (lf 47834058006599)) (node (lf 15503777959) (lf 2056240) (lf 15503777959) (lf 15503777959))) (node (node (lf 13490004103) (lf 89620802142236) (lf 134153572876356) (lf 13490004103)) (node (lf 96218744414351) (lf 774704903049543708) (lf 96218744414351) (lf 96218744414351)) (node (lf 61028331806791) (lf 963865983540903982) (lf 61028331806791) (lf 61028331806791)) (node (lf 16443662517) (lf 828743704423596040) (lf 16443662517) (lf 16443662517))) (node (node (lf 7748434236364146507923) (lf 117658348077123) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101717107957927) (lf 963862689837924392) (lf 101717107957927) (lf 101717107957927)) (node (lf 135804653068439) (lf 9371954895824997842998) (lf 135804653068439) (lf 135804653068439)) (node (lf 1153058410180837560) (lf 8707836057283482812428) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 122608365592727) (lf 1008901980485607470) (lf 122608365592727) (lf 122608365592727)) (node (lf 499741) (lf 1117010365936238678) (lf 499741) (lf 499741)) (node (lf 17114587295) (lf 16845438984) (lf 17114587295) (lf 17114587295)) (node (lf 3440925) (lf 140747555078166) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1089541) (lf 3408225) (lf 130854232637488) (lf 1089541)) (node (lf 101166412497032) (lf 1008918479804039244) (lf 101166412497032) (lf 101166412497032)) (node (lf 44535120453701) (lf 8265060173910305767468) (lf 44535120453701) (lf 44535120453701)) (node (lf 13429720636300764741676) (lf 17181376667) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 24740957888523) (lf 864776894858919964) (lf 14496235600) (lf 24740957888523)) (node (lf 1369129474381414440) (lf 7084360458003596869660) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 7718232147) (lf 9371765743541136310324) (lf 7718232147) (lf 7718232147)) (node (lf 69826975162455) (lf 972878683709308936) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 3691175943) (lf 864783498371137576) (lf 3691175943) (lf 3691175943)) (node (lf 106115288719541) (lf 864786796570476590) (lf 106115288719541) (lf 106115288719541)) (node (lf 8120967257) (lf 8265105220901695832128) (lf 8120967257) (lf 8120967257)) (node (lf 141304358953151) (lf 78070694674446) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 1351843) (lf 963869282075574307) (lf 1351843) (lf 1351843)) (node (lf 12953575599) (lf 7379517376979811090472) (lf 12953575599) (lf 12953575599)) (node (lf 827459) (lf 738675560569667598) (lf 827459) (lf 827459)) (node (lf 3391789) (lf 1153040261929697302) (lf 3391789) (lf 3391789)))) (node (node (node (lf 11074117765) (lf 3285391) (lf 140751984590896) (lf 11074117765)) (node (lf 59926672416805) (lf 1008923977362178134) (lf 59926672416805) (lf 59926672416805)) (node (lf 110514207752328) (lf 7527082325669036064814) (lf 110514207752328) (lf 110514207752328)) (node (lf 13503516619794991923246) (lf 138001997496390) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 13758734477) (lf 1116978477548462108) (lf 13758734477) (lf 13758734477)) (node (lf 11363464594523139899412) (lf 7527136358968959959068) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 14832836757) (lf 9150503893848021368884) (lf 14832836757) (lf 14832836757)) (node (lf 140204310421687) (lf 1153056753664835592) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 7896026205551422750854) (lf 810742501865848876) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 499763) (lf 1144013272002838580) (lf 499763) (lf 499763)) (node (lf 1827037) (lf 9371909869724328706120) (lf 1827037) (lf 1827037)) (node (lf 3162371) (lf 1153040261392826382) (lf 3162371) (lf 3162371))) (node (node (lf 125906229502117) (lf 1008906383028650038) (lf 125906229502117) (lf 125906229502117)) (node (lf 175926223011888) (lf 7896125290236420390952) (lf 175926223011888) (lf 175926223011888)) (node (lf 1925315) (lf 16845553686) (lf 1925315) (lf 1925315)) (node (lf 3424567) (lf 140748494602276) (lf 3424567) (lf 3424567)))) (node (node (node (lf 9597689991) (lf 3473789) (lf 1108004267937939544) (lf 9597689991)) (node (lf 1062952877763674252) (lf 963857192145567772) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 12249124497688531386436) (lf 864786791201767470) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 7986913395) (lf 1130533263338471512) (lf 7986913395) (lf 7986913395))) (node (node (lf 96217938911371) (lf 100066498166838) (lf 96217938911371) (lf 96217938911371)) (node (lf 134702322458773) (lf 963856087936253980) (lf 134702322458773) (lf 134702322458773)) (node (lf 65426781003847) (lf 9150449851752004452406) (lf 65426781003847) (lf 65426781003847)) (node (lf 206716307144792) (lf 9395634188) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 1286173) (lf 1144008874291871788) (lf 1286173) (lf 1286173)) (node (lf 1466539) (lf 918844285750181960) (lf 1466539) (lf 1466539)) (node (lf 15101305037) (lf 1144031961552699470) (lf 15101305037) (lf 15101305037)) (node (lf 3211529) (lf 101165002522644) (lf 3211529) (lf 3211529))) (node (node (lf 88859811120682653817520134) (lf 963875884313002048) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1728707) (lf 7084333445201925619756) (lf 1728707) (lf 1728707)) (node (lf 16443547813) (lf 91269867372582) (lf 16443547813) (lf 16443547813)) (node (lf 3195205) (lf 130852890460196) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1335429) (lf 3359063) (lf 1071947978161913894) (lf 1335429)) (node (lf 10920688686960707141640) (lf 1117002666804314179) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 98530627489893313900199942) (lf 7527136367765052981292) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15906726091) (lf 17181138992) (lf 15906726091) (lf 15906726091))) (node (node (lf 900812293645844612) (lf 878294296783290396) (lf 13288210502) (lf 900812293645844612)) (node (lf 131404458746023) (lf 9371720694350722990108) (lf 131404458746023) (lf 131404458746023)) (node (lf 100949364644900102929465414) (lf 8265105211006091182126) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16443547829) (lf 82472499068936) (lf 16443547829) (lf 16443547829))) (node (node (lf 3557007381) (lf 123158389833824) (lf 3557007381) (lf 3557007381)) (node (lf 135802102669463) (lf 810742501530304556) (lf 135802102669463) (lf 135802102669463)) (node (lf 9076798002144061571222) (lf 8265042170506912530496) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 25502318700) (lf 828744804337893390) (lf 25502318700) (lf 25502318700))) (node (node (lf 1581215) (lf 1144009973803499566) (lf 1581215) (lf 1581215)) (node (lf 12685058221) (lf 1144050655398183032) (lf 12685058221) (lf 12685058221)) (node (lf 1585320401457315920) (lf 738675560435449868) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3178789) (lf 972878684648833046) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4630585349) (lf 3514795) (lf 972886377069330480) (lf 4630585349)) (node (lf 11745468587) (lf 1144026468625399884) (lf 11745468587) (lf 11745468587)) (node (lf 44535120453641) (lf 1008900880974069804) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906676941) (lf 107762542051396) (lf 15906676941) (lf 15906676941))) (node (node (lf 42334217805837) (lf 918820090991370268) (lf 16509747280) (lf 42334217805837)) (node (lf 7717969971) (lf 7896017197248293535772) (lf 7717969971) (lf 7717969971)) (node (lf 1990867) (lf 7896071253637961613364) (lf 1990867) (lf 1990867)) (node (lf 113039213253971786519593046) (lf 882780299124572168) (lf 113039213253971786519593046) (lf 113039213253971786519593046))) (node (node (lf 100615985488019) (lf 918841537642201128) (lf 100615985488019) (lf 100615985488019)) (node (lf 136902151184567) (lf 963865988372807726) (lf 136902151184567) (lf 136902151184567)) (node (lf 16711885015) (lf 9371954901322555981888) (lf 16711885015) (lf 16711885015)) (node (lf 9445881521099733975230) (lf 12349194254) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1351717) (lf 1008905279020490804) (lf 1351717) (lf 1351717)) (node (lf 12819292319) (lf 7527136365566029725736) (lf 12819292319) (lf 12819292319)) (node (lf 942147) (lf 10403037198) (lf 942147) (lf 942147)) (node (lf 3178801) (lf 1153056754604359702) (lf 3178801) (lf 3178801)))) (node (node (node (lf 13221798021) (lf 3277173) (lf 140753863868464) (lf 13221798021)) (node (lf 90673421238059478307651620) (lf 1117015860944044099) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 5302231115) (lf 9150395804158429397038) (lf 5302231115) (lf 5302231115)) (node (lf 16040911023) (lf 16845946950) (lf 16040911023) (lf 16040911023))) (node (node (lf 7527046286980775231620) (lf 1144021518205829148) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 101716973740181) (lf 9150449837458353291292) (lf 101716973740181) (lf 101716973740181)) (node (lf 14832672917) (lf 1116991671688085556) (lf 14832672917) (lf 14832672917)) (node (lf 140204310192311) (lf 738667307924226060) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 5972860937) (lf 864785697394393132) (lf 5972860937) (lf 5972860937)) (node (lf 417835) (lf 100066161967158) (lf 417835) (lf 417835)) (node (lf 1810587) (lf 963882476215320652) (lf 1810587) (lf 1810587)) (node (lf 3227907) (lf 738671705970737172) (lf 3227907) (lf 3227907))) (node (node (lf 8412526040113757855906) (lf 1116992771199623222) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 141300197728441) (lf 963862685006020648) (lf 141300197728441) (lf 141300197728441)) (node (lf 8929278100447367282850) (lf 137999715532836) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3440955) (lf 1062950678135930916) (lf 3440955) (lf 3440955)))) (node (node (node (lf 10134610055) (lf 3383707) (lf 16510287990) (lf 10134610055)) (node (lf 26941189349415) (lf 6641584557038233780252) (lf 26941189349415) (lf 26941189349415)) (node (lf 112713566560397) (lf 9371810776238875213870) (lf 112713566560397) (lf 112713566560397)) (node (lf 16577896691) (lf 16846274670) (lf 16577896691) (lf 16577896691))) (node (node (lf 1171597) (lf 107215269904448) (lf 1171597) (lf 1171597)) (node (lf 9002839869819446395028) (lf 8265105201110486532124) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 103366625961301253300994070) (lf 918834384776822838) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 141303956299993) (lf 972878683977744396) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 1279055281468424204) (lf 819750800632234030) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 2056363) (lf 1117002669354844232) (lf 2056363) (lf 2056363)) (node (lf 14832738461) (lf 9150593984532266614870) (lf 14832738461) (lf 14832738461)) (node (lf 3178765) (lf 107762072190996) (lf 3178765) (lf 3178765))) (node (node (lf 127005338443943) (lf 1008911880586788928) (lf 127005338443943) (lf 127005338443943)) (node (lf 11953940559313576148996) (lf 8264925065921484406828) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7986864231) (lf 891803996086911014) (lf 7986864231) (lf 7986864231)) (node (lf 3162439) (lf 101166210220070) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1335431) (lf 3359067) (lf 1153040263003439142) (lf 1335431)) (node (lf 92919941079177) (lf 112161125417036) (lf 92919941079177) (lf 92919941079177)) (node (lf 127008023060679) (lf 9150449846254446313516) (lf 127008023060679) (lf 127008023060679)) (node (lf 15772246187) (lf 138003206307928) (lf 15772246187) (lf 15772246187))) (node (node (lf 9597722763) (lf 878297595318222876) (lf 1153040265150922822) (lf 9597722763)) (node (lf 1071952929991475342) (lf 7379481341585722294300) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 44535523156041) (lf 9371954891426951331886) (lf 44535523156041) (lf 44535523156041)) (node (lf 69827109511271) (lf 7231871349203642138632) (lf 69827109511271) (lf 69827109511271))) (node (node (lf 99516339626117) (lf 136352529367160) (lf 99516339626117) (lf 99516339626117)) (node (lf 135802505322663) (lf 918828892587393068) (lf 135802505322663) (lf 135802505322663)) (node (lf 1777753) (lf 7896125303430559924288) (lf 1777753) (lf 1777753)) (node (lf 208914994790460) (lf 7305649321597894688782) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 15101075613) (lf 864790095440904244) (lf 15101075613) (lf 15101075613)) (node (lf 1564735) (lf 7895981175048344272936) (lf 1564735) (lf 1564735)) (node (lf 193520556769360) (lf 101165472776204) (lf 193520556769360) (lf 193520556769360)) (node (lf 3309861) (lf 140749837615126) (lf 3309861) (lf 3309861)))) (node (node (node (lf 2483200005) (lf 3228003) (lf 118753162035248) (lf 2483200005)) (node (lf 15772016811) (lf 123151745400867) (lf 15772016811) (lf 15772016811)) (node (lf 48933166948361) (lf 9150548925446248644652) (lf 48933166948361) (lf 48933166948361)) (node (lf 1067481769849749676) (lf 13154607172) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 11610988683) (lf 107212853329948) (lf 130856380121176) (lf 11610988683)) (node (lf 16308936883) (lf 7084369465202851627036) (lf 16308936883) (lf 16308936883)) (node (lf 16309182611) (lf 7527172400960118521908) (lf 16309182611) (lf 16309182611)) (node (lf 136905775538359) (lf 1153030365385375752) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 118208171532423) (lf 1008898686447255592) (lf 118208171532423) (lf 118208171532423)) (node (lf 136901614280873) (lf 819754098831573044) (lf 136901614280873) (lf 136901614280873)) (node (lf 15101272265) (lf 8265060189303468556360) (lf 15101272265) (lf 15101272265)) (node (lf 141304358969569) (lf 108861181181966) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 88255274414894044026257412) (lf 1144013272338382900) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 17114325151) (lf 9371810772940340330536) (lf 17114325151) (lf 17114325151)) (node (lf 1990885) (lf 138001058529300) (lf 1990885) (lf 1990885)) (node (lf 3277107) (lf 91270471270436) (lf 3277107) (lf 3277107)))) (node (node (node (lf 1543577607) (lf 3424633) (lf 108863999836230) (lf 1543577607)) (node (lf 130303739125925) (lf 774706007795662876) (lf 130303739125925) (lf 130303739125925)) (node (lf 1053954476615417994) (lf 7527091332868290822190) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1144045712696983726) (lf 138003205521488) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1216014781350232070) (lf 107213927727148) (lf 1216014781350232070) (lf 1216014781350232070)) (node (lf 103916265447589) (lf 8265042150715703230492) (lf 103916265447589) (lf 103916265447589)) (node (lf 1098999269854691476) (lf 9371909858729212428340) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 9372063017957968232630) (lf 90169349013516) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 153937533648904) (lf 918828892922937388) (lf 153937533648904) (lf 153937533648904)) (node (lf 1548467) (lf 1144014371514466358) (lf 1548467) (lf 1548467)) (node (lf 1826971) (lf 8265105227498765598796) (lf 1826971) (lf 1826971)) (node (lf 3350935) (lf 828753600833699860) (lf 3350935) (lf 3350935))) (node (node (lf 1368103) (lf 918839888039215168) (lf 1368103) (lf 1368103)) (node (lf 1597507) (lf 8265105207707556298792) (lf 1597507) (lf 1597507)) (node (lf 7315693605) (lf 891802896575283236) (lf 7315693605) (lf 7315693605)) (node (lf 3375425) (lf 108862657576996) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13355901063) (lf 3506559) (lf 108864805060676) (lf 13355901063)) (node (lf 61026184060967) (lf 8264898035527627112476) (lf 61026184060967) (lf 61026184060967)) (node (lf 130305886822541) (lf 8265042160611307880494) (lf 130305886822541) (lf 130305886822541)) (node (lf 9224480056519836713138) (lf 16846340214) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1204243) (lf 112161126072396) (lf 1204243) (lf 1204243)) (node (lf 30239992635415) (lf 9371954881531346681884) (lf 30239992635415) (lf 30239992635415)) (node (lf 103367511432038389123694614) (lf 9371864823832450269238) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 141303956283577) (lf 108861046964236) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 12684861581) (lf 918829986595848227) (lf 12684861581) (lf 12684861581)) (node (lf 4362575917) (lf 1008918477321011276) (lf 4362575917) (lf 4362575917)) (node (lf 8523620447) (lf 138003205521435) (lf 8523620447) (lf 8523620447)) (node (lf 3162383) (lf 17181081620) (lf 3162383) (lf 3162383))) (node (node (lf 127005875364007) (lf 1116998268757762112) (lf 127005875364007) (lf 127005875364007)) (node (lf 112713432342661) (lf 7084360466799689891884) (lf 112713432342661) (lf 112713432342661)) (node (lf 7986798631) (lf 1130537658029604902) (lf 7986798631) (lf 7986798631)) (node (lf 3375437) (lf 1107976775717486630) (lf 3375437) (lf 3375437)))))) (node (node (node (node (node (lf 90119) (lf 3178833) (lf 12349390886) (lf 90119)) (node (lf 8486322021408760414342) (lf 918844288233209928) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 15369543813) (lf 7084369473998944649260) (lf 15369543813) (lf 15369543813)) (node (lf 16040911015) (lf 138001863180336) (lf 16040911015) (lf 16040911015))) (node (node (lf 4899282953) (lf 109964249595939) (lf 140750642348100) (lf 4899282953)) (node (lf 91276186993368266130636814) (lf 7084324429206577840156) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 8707854107422429315212) (lf 8265060175009817395246) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 13724918087124272316468) (lf 140753998102555) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 12013707411) (lf 13087522894) (lf 12013707411) (lf 12013707411)) (node (lf 11437512784544503578646) (lf 864783498035593256) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 118211661586583) (lf 9150548930943806783542) (lf 118211661586583) (lf 118211661586583)) (node (lf 9445854497302812229816) (lf 1062926485121794060) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 12819095703) (lf 963865988708352046) (lf 12819095703) (lf 12819095703)) (node (lf 499765) (lf 136350046027854) (lf 499765) (lf 499765)) (node (lf 17114603743) (lf 85221278351368) (lf 17114603743) (lf 17114603743)) (node (lf 3490073) (lf 1153012774138593302) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1335443) (lf 3539291) (lf 118759604551728) (lf 1335443)) (node (lf 92919873962120) (lf 1008918473160097827) (lf 92919873962120) (lf 92919873962120)) (node (lf 8486466154191170060422) (lf 9371846803936382615596) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7315693645) (lf 138005085356148) (lf 7315693645) (lf 7315693645))) (node (node (lf 13624500363) (lf 819740898585133084) (lf 17181491270) (lf 13624500363)) (node (lf 35737416622121) (lf 9150368772665060474908) (lf 35737416622121) (lf 35737416622121)) (node (lf 1513254010252525640) (lf 7896026217641687826484) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 66528440148023) (lf 140746615554056) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1237015) (lf 783718705078321192) (lf 1237015) (lf 1237015)) (node (lf 9076626847213796245654) (lf 1144008873956327468) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8120901719) (lf 1008911876090347584) (lf 8120901719) (lf 8120901719)) (node (lf 1720444884026638398) (lf 7969741115451901263886) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 319523) (lf 918833285130903604) (lf 319523) (lf 319523)) (node (lf 8523341879) (lf 8264925063722461151272) (lf 8523341879) (lf 8523341879)) (node (lf 17248821465) (lf 1130533258238197772) (lf 17248821465) (lf 17248821465)) (node (lf 3326247) (lf 10066984982) (lf 3326247) (lf 3326247)))) (node (node (node (lf 11074084997) (lf 3195245) (lf 14496235568) (lf 11074084997)) (node (lf 59926403964965) (lf 139646433083459) (lf 59926403964965) (lf 59926403964965)) (node (lf 119310502109321) (lf 6715425586424339398702) (lf 119310502109321) (lf 119310502109321)) (node (lf 69826438291503) (lf 140750642962500) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 13758472325) (lf 1008892084880957468) (lf 1153056759033544792) (lf 13758472325)) (node (lf 1482805) (lf 9150404801462079504412) (lf 1482805) (lf 1482805)) (node (lf 14161584277) (lf 918833285265195060) (lf 14161584277) (lf 14161584277)) (node (lf 136905775440055) (lf 134149546344456) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 963870386419851410) (lf 1144021519011135528) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1116998273120780456) (lf 963869286907691060) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 778323) (lf 1144024264971239496) (lf 778323) (lf 778323)) (node (lf 17249018049) (lf 118756785979406) (lf 17249018049) (lf 17249018049))) (node (node (lf 125906229469349) (lf 100066497511478) (lf 125906229469349) (lf 125906229469349)) (node (lf 175926223028284) (lf 9150485872852442087464) (lf 175926223028284) (lf 175926223028284)) (node (lf 1892547) (lf 101165472858134) (lf 1892547) (lf 1892547)) (node (lf 3424565) (lf 1071946878650023972) (lf 3424565) (lf 3424565)))) (node (node (node (lf 4764852231) (lf 3391869) (lf 1507408) (lf 4764852231)) (node (lf 846771849111306380) (lf 900806797362266140) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 44535388872717) (lf 9371765740242601426990) (lf 44535388872717) (lf 44535388872717)) (node (lf 2097390) (lf 17181925456) (lf 2097390) (lf 2097390))) (node (node (lf 10671480967) (lf 98966650249268) (lf 10671480967) (lf 10671480967)) (node (lf 134702591025301) (lf 8265060165114212745244) (lf 134702591025301) (lf 134702591025301)) (node (lf 65426915254343) (lf 864791189248278582) (lf 65426915254343) (lf 65426915254343)) (node (lf 66528440393817) (lf 891789696731316236) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 1302683) (lf 1008900880973979692) (lf 1302683) (lf 1302683)) (node (lf 1564843) (lf 1008911880251244608) (lf 1564843) (lf 1564843)) (node (lf 1663131) (lf 9372062994310682837068) (lf 1663131) (lf 1663131)) (node (lf 3547567) (lf 1098959680723877908) (lf 3547567) (lf 3547567))) (node (node (lf 56628540203047) (lf 105558351306816) (lf 56628540203047) (lf 56628540203047)) (node (lf 1614019) (lf 9372062974519473537064) (lf 1614019) (lf 1614019)) (node (lf 15906676933) (lf 140748494503963) (lf 15906676933) (lf 15906676933)) (node (lf 3522881) (lf 8707836070477622345764) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1106053) (lf 3162451) (lf 1153029267886997542) (lf 1106053)) (node (lf 22542605918217) (lf 963880284506996808) (lf 22542605918217) (lf 22542605918217)) (node (lf 56630687948871) (lf 8264961094718503436332) (lf 56630687948871) (lf 56630687948871)) (node (lf 1108016365720617126) (lf 138004547862576) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 11342520453) (lf 86871888125980) (lf 135253084520516) (lf 11342520453)) (node (lf 131403384971431) (lf 7895981168451274506268) (lf 131403384971431) (lf 131403384971431)) (node (lf 44535523106831) (lf 1008901980485697582) (lf 44535523106831) (lf 44535523106831)) (node (lf 16712114405) (lf 81372987424776) (lf 16712114405) (lf 16712114405))) (node (node (lf 1220629) (lf 117660831694934) (lf 1220629) (lf 1220629)) (node (lf 101717107957911) (lf 1008898686111711272) (lf 101717107957911) (lf 101717107957911)) (node (lf 135804116066455) (lf 7527172407557188288576) (lf 135804116066455) (lf 135804116066455)) (node (lf 2089211) (lf 1153040261258608652) (lf 2089211) (lf 2089211))) (node (node (lf 8191210140077751713934) (lf 1008913530592428078) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953559221) (lf 1144031963700510806) (lf 12953559221) (lf 12953559221)) (node (lf 1144037465621446814) (lf 698136016963354636) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 3473693) (lf 882806692101259286) (lf 3473693) (lf 3473693)))) (node (node (node (lf 872488965) (lf 3440993) (lf 135252279214128) (lf 872488965)) (node (lf 1400875) (lf 1117004865827602499) (lf 1400875) (lf 1400875)) (node (lf 48933166964805) (lf 9150503889449974857772) (lf 48933166964805) (lf 48933166964805)) (node (lf 15906726093) (lf 17181925560) (lf 15906726093) (lf 15906726093))) (node (node (lf 42333143932939) (lf 878307490923020316) (lf 140751984590928) (lf 42333143932939)) (node (lf 1466419) (lf 7379508363183486566428) (lf 1466419) (lf 1466419)) (node (lf 5839151123) (lf 7379562419573154644020) (lf 5839151123) (lf 5839151123)) (node (lf 69826975162423) (lf 12349145096) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 5838659591) (lf 900812295390167080) (lf 5838659591) (lf 5838659591)) (node (lf 101717107974313) (lf 900815593589506094) (lf 101717107974313) (lf 101717107974313)) (node (lf 8120901705) (lf 9150548936441364922432) (lf 8120901705) (lf 8120901705)) (node (lf 140204310388959) (lf 972855590743572494) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 1368227) (lf 963869287243235380) (lf 1368227) (lf 1368227)) (node (lf 12953575583) (lf 819747496393097256) (lf 12953575583) (lf 12953575583)) (node (lf 876647) (lf 882790748645785614) (lf 876647) (lf 876647)) (node (lf 3457325) (lf 135249997512726) (lf 3457325) (lf 3457325)))) (node (node (node (lf 13221601413) (lf 3482023) (lf 15838576688) (lf 13221601413)) (node (lf 59926672416781) (lf 1117010366271782998) (lf 59926672416781) (lf 59926672416781)) (node (lf 118760746303624) (lf 810743595673223214) (lf 118760746303624) (lf 118760746303624)) (node (lf 17114718443) (lf 972886381565771846) (lf 17114718443) (lf 17114718443))) (node (node (lf 95118293049477) (lf 1116999920441557020) (lf 95118293049477) (lf 95118293049477)) (node (lf 11363716799950764785684) (lf 864776895597117468) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 16443449541) (lf 9371864822732938641460) (lf 16443449541) (lf 16443449541)) (node (lf 135805995245751) (lf 666609713886167052) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1543675913) (lf 819749693805658147) (lf 1543675913) (lf 1543675913)) (node (lf 499739) (lf 864791194616987702) (lf 499739) (lf 499739)) (node (lf 1810643) (lf 9150593976835685220424) (lf 1810643) (lf 1810643)) (node (lf 3187075) (lf 17181032462) (lf 3187075) (lf 3187075))) (node (node (lf 125905692565637) (lf 1008906378532118582) (lf 125905692565637) (lf 125905692565637)) (node (lf 141300197744825) (lf 8265060171711282511912) (lf 141300197744825) (lf 141300197744825)) (node (lf 1925283) (lf 140747554906134) (lf 1925283) (lf 1925283)) (node (lf 3506487) (lf 882806693040783396) (lf 3506487) (lf 3506487)))) (node (node (node (lf 10134560903) (lf 3506557) (lf 140751985377368) (lf 10134560903)) (node (lf 8707709974640019669132) (lf 1008893188419354652) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12248998395249496195084) (lf 7896071250339426730030) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 7852679251) (lf 15838961772) (lf 7852679251) (lf 7852679251))) (node (node (lf 96217938911367) (lf 100066161877046) (lf 96217938911367) (lf 96217938911367)) (node (lf 6936804533563976614036) (lf 1008892084881047580) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 47834326425623) (lf 9371810780636921724982) (lf 47834326425623) (lf 47834326425623)) (node (lf 141303956300021) (lf 1062926485121531916) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 10478020865789331144716) (lf 1144021519279570988) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1466523) (lf 109961766617160) (lf 1466523) (lf 1466523)) (node (lf 15101304989) (lf 1117015860944044110) (lf 15101304989) (lf 15101304989)) (node (lf 3227913) (lf 972878684514615316) (lf 3227913) (lf 3227913))) (node (node (lf 88859811120685952352403462) (lf 963875879145463872) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1613893) (lf 7527055302971760164908) (lf 1613893) (lf 1613893)) (node (lf 15369543845) (lf 101166211096614) (lf 15369543845) (lf 15369543845)) (node (lf 3227973) (lf 135250937036836) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1597573) (lf 3408215) (lf 140748629082150) (lf 1597573)) (node (lf 1333091880732508196) (lf 1117002671837872200) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 98531217785703672605851654) (lf 864785691690139692) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15906726059) (lf 17181925424) (lf 15906726059) (lf 15906726059))) (node (node (lf 1138699) (lf 774708756574732316) (lf 140750776565830) (lf 1138699)) (node (lf 131403384938639) (lf 6641611578635998052380) (lf 131403384938639) (lf 131403384938639)) (node (lf 100948774286038799349235726) (lf 9150548926545760272430) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1117027414004498612) (lf 828752500516749320) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 99516339626131) (lf 136350046027811) (lf 99516339626131) (lf 99516339626131)) (node (lf 100617327796375) (lf 819749700785061932) (lf 100617327796375) (lf 100617327796375)) (node (lf 9076770979996205891734) (lf 9150485886046581620800) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 208914994790460) (lf 6125057700878335901710) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 1843359) (lf 1144021519413788718) (lf 1843359) (lf 1843359)) (node (lf 12685058205) (lf 6420241649148895789096) (lf 12685058205) (lf 12685058205)) (node (lf 1585320401457315920) (lf 1130493675819008012) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3195173) (lf 12349259798) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1409392645) (lf 3539297) (lf 13288128560) (lf 1409392645)) (node (lf 11611234443) (lf 117658683621454) (lf 11611234443) (lf 11611234443)) (node (lf 48933166964745) (lf 1116987273641574444) (lf 48933166964745) (lf 48933166964745)) (node (lf 15906676909) (lf 138001863278660) (lf 15906676909) (lf 15906676909))) (node (node (lf 9887797112474035109892) (lf 918841536836894748) (lf 2097232) (lf 9887797112474035109892)) (node (lf 92487031301390908245950482) (lf 8264952078723155656732) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1728659) (lf 8265006135112823734324) (lf 1728659) (lf 1728659)) (node (lf 113038991888536552793096246) (lf 107761266884616) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 118208171532435) (lf 92369916117032) (lf 118208171532435) (lf 118208171532435)) (node (lf 136901614297257) (lf 1008901984646594606) (lf 136901614297257) (lf 136901614297257)) (node (lf 123709622509769) (lf 9372062987713613070400) (lf 123709622509769) (lf 123709622509769)) (node (lf 9445881521099197104318) (lf 140749837549582) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 29140078370853) (lf 1008913530995081268) (lf 29140078370853) (lf 29140078370853)) (node (lf 17114325175) (lf 864783492666884136) (lf 17114325175) (lf 17114325175)) (node (lf 106994141370981130044981282) (lf 16845488142) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3211569) (lf 747687701318516772) (lf 3211569) (lf 3211569)))) (node (node (node (lf 7231862348606289805445) (lf 3162487) (lf 140753998102576) (lf 7231862348606289805445)) (node (lf 90673421238059478307651596) (lf 1117015865977405536) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 15772262603) (lf 9371756733043346669614) (lf 15772262603) (lf 15772262603)) (node (lf 17114718383) (lf 140750777180230) (lf 17114718383) (lf 17114718383))) (node (node (lf 1171471) (lf 92369916772392) (lf 1171471) (lf 1171471)) (node (lf 99517816152213) (lf 9371810766343270563868) (lf 99517816152213) (lf 99517816152213)) (node (lf 16443285653) (lf 1144013269854961716) (lf 16443285653) (lf 16443285653)) (node (lf 135805189939383) (lf 828752500785184780) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 153933104447496) (lf 878307491996762156) (lf 153933104447496) (lf 153933104447496)) (node (lf 417819) (lf 963870386419318838) (lf 417819) (lf 417819)) (node (lf 1827027) (lf 1008918473160114252) (lf 1827027) (lf 1827027)) (node (lf 3260675) (lf 828752501322055700) (lf 3260675) (lf 3260675))) (node (node (lf 8412490009117514285188) (lf 1144014371850010678) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 17248559293) (lf 1008898681950814248) (lf 17248559293) (lf 17248559293)) (node (lf 1876069) (lf 101166076878884) (lf 1876069) (lf 1876069)) (node (lf 3506491) (lf 1107986674409717796) (lf 3506491) (lf 3506491)))) (node (node (node (lf 11208351879) (lf 3408255) (lf 2097336) (lf 11208351879)) (node (lf 26941189349391) (lf 7084306414808068325404) (lf 26941189349391) (lf 26941189349391)) (node (lf 130305886871693) (lf 7527172397661583638574) (lf 130305886871693) (lf 130305886871693)) (node (lf 16443662515) (lf 16375832692) (lf 16443662515) (lf 16443662515))) (node (node (lf 1171593) (lf 109961766567971) (lf 1171593) (lf 1171593)) (node (lf 9002857884217955877012) (lf 9150548916650155622428) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 103367511432038939215151126) (lf 7896125297933001785398) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 141303956299961) (lf 12349177868) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 10537312397) (lf 864786790262095907) (lf 10537312397) (lf 10537312397)) (node (lf 9224227824150015983770) (lf 1144024267119116360) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1826911) (lf 9371954913417183887446) (lf 1826911) (lf 1826911)) (node (lf 3195149) (lf 108861583835156) (lf 3195149) (lf 3195149))) (node (node (lf 100616656707719) (lf 1008911876090257472) (lf 100616656707719) (lf 100616656707719)) (node (lf 11953940561512599404548) (lf 9150368781461153497132) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7449927751) (lf 11141341222) (lf 7449927751) (lf 7449927751)) (node (lf 3227975) (lf 91264834207782) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1597575) (lf 3391835) (lf 129753513033766) (lf 1597575)) (node (lf 101716168335497) (lf 112155421147203) (lf 101716168335497) (lf 101716168335497)) (node (lf 118210990497927) (lf 9371810775139363586092) (lf 118210990497927) (lf 118210990497927)) (node (lf 9224444023324234301610) (lf 1507483) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 11476770955) (lf 810737553593761820) (lf 129755660517446) (lf 11476770955)) (node (lf 1071961176664260750) (lf 7527055294175667142684) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 53331750412365) (lf 9372062977818008420398) (lf 53331750412365) (lf 53331750412365)) (node (lf 69827109511255) (lf 91268592222216) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 10537312389) (lf 139648916766846) (lf 10537312389) (lf 10537312389)) (node (lf 135801968320663) (lf 94568603828268) (lf 135801968320663) (lf 135801968320663)) (node (lf 53332287348809) (lf 8265060184905422045248) (lf 53332287348809) (lf 53332287348809)) (node (lf 2089087) (lf 90169483231246) (lf 2089087) (lf 2089087))) (node (node (lf 1843393) (lf 864790088998453300) (lf 1843393) (lf 1843393)) (node (lf 4362592311) (lf 8264916056523206393896) (lf 4362592311) (lf 4362592311)) (node (lf 15101321433) (lf 138001058463756) (lf 15101321433) (lf 15101321433)) (node (lf 3326245) (lf 107762206408726) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4630683653) (lf 3260771) (lf 655408) (lf 4630683653)) (node (lf 15771984011) (lf 123151745400899) (lf 15771984011) (lf 15771984011)) (node (lf 48933703852041) (lf 9371909854331165917228) (lf 48933703852041) (lf 48933703852041)) (node (lf 1957999) (lf 16845930564) (lf 1957999) (lf 1957999))) (node (node (lf 13758472331) (lf 963859940924637212) (lf 134154915053656) (lf 13758472331)) (node (lf 12282388627) (lf 7527091322972686172188) (lf 12282388627) (lf 12282388627)) (node (lf 14564352197) (lf 900818886755680308) (lf 14564352197) (lf 14564352197)) (node (lf 140204444672231) (lf 9127460872) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 118209782210711) (lf 1008898681950724136) (lf 118209782210711) (lf 118209782210711)) (node (lf 136902151184553) (lf 864790095105359924) (lf 136902151184553) (lf 136902151184553)) (node (lf 16711950553) (lf 9150503904843137646664) (lf 16711950553) (lf 16711950553)) (node (lf 141304358969537) (lf 9530114062) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 99517413531813) (lf 864791194952532022) (lf 99517413531813) (lf 99517413531813)) (node (lf 9371810785588483047582) (lf 7527172394363048755240) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1876163) (lf 10403086356) (lf 1876163) (lf 1876163)) (node (lf 3309875) (lf 101166076002340) (lf 3309875) (lf 3309875)))) (node (node (node (lf 2617319431) (lf 3449251) (lf 972886383511928902) (lf 2617319431)) (node (lf 130303739125901) (lf 783713207050420252) (lf 130303739125901) (lf 130303739125901)) (node (lf 1679437) (lf 819750794927980590) (lf 1679437) (lf 1679437)) (node (lf 17248936173) (lf 1269840) (lf 17248936173) (lf 17248936173))) (node (node (lf 9961593105863866925062) (lf 95668451655726) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 103916265447573) (lf 9150485866255372320796) (lf 103916265447573) (lf 103916265447573)) (node (lf 1098997070428668052) (lf 9150593965840568942644) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 9150697582724241866934) (lf 9002749775282748817420) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 153937533632520) (lf 918841537910636588) (lf 153937533632520) (lf 153937533632520)) (node (lf 1548459) (lf 900825489194156096) (lf 1548459) (lf 1548459)) (node (lf 1728715) (lf 9150548943038434689100) (lf 1728715) (lf 1728715)) (node (lf 3416479) (lf 101165002260500) (lf 3416479) (lf 3416479))) (node (node (lf 30239724216359) (lf 918839882200670272) (lf 30239724216359) (lf 30239724216359)) (node (lf 565315) (lf 9150548923247225389096) (lf 565315) (lf 565315)) (node (lf 7852564549) (lf 11007123492) (lf 7852564549) (lf 7852564549)) (node (lf 3408193) (lf 8707755005684329529380) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13356032135) (lf 3539327) (lf 9076689904751377694788) (lf 13356032135)) (node (lf 61026184060943) (lf 9371702679952213475356) (lf 61026184060943) (lf 61026184060943)) (node (lf 1062970472097464516) (lf 9150485876150976970798) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 2007157) (lf 2097403) (lf 2007157) (lf 2007157))) (node (node (lf 1543675923) (lf 112160789856323) (lf 1543675923) (lf 1543675923)) (node (lf 65424633258023) (lf 9372062967922403770396) (lf 65424633258023) (lf 65424633258023)) (node (lf 122610110881943) (lf 963870381587415094) (lf 122610110881943) (lf 122610110881943)) (node (lf 136905641107641) (lf 8707754992490189996044) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 14832345229) (lf 918829992434565166) (lf 14832345229) (lf 14832345229)) (node (lf 4362575901) (lf 1117004868378099788) (lf 4362575901) (lf 4362575901)) (node (lf 6376054863) (lf 17181925403) (lf 6376054863) (lf 6376054863)) (node (lf 3211535) (lf 738672805482364950) (lf 3211535) (lf 3211535))) (node (node (lf 127005338427527) (lf 1144019866924613667) (lf 127005338427527) (lf 127005338427527)) (node (lf 15369576645) (lf 810742496161595436) (lf 15369576645) (lf 15369576645)) (node (lf 6912794663) (lf 1107976778201088038) (lf 6912794663) (lf 6912794663)) (node (lf 3391821) (lf 140748628820006) (lf 3391821) (lf 3391821)))))))
set_option maxRecDepth 524288 in
private def p39015 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x47d2871c3b321c51e463c88359106a1f5a900c3d5240148ce0829232a46b01c410f91f08f4f1f6c3d35233863e0522918c5a70cd148be22c8484a44f180c913522d8b124522895c1af063e44aa915c701068d48a60d783130c16080a8f8c1af23e1479638091e4a38f18248e344d5a1de0f0a263c4d5098d0fd61ef83f483db069c0f652278e561b628d2c07b035e0c7c8d2522582ee0492889c1af2225476e2b585a89043069c8ed48198a96206442f8820a2270c4488951f18c1647c2911c197028d488603f911c8987130c2b4521f8ae213728a7c57d229d211e4318846a43b012404a477d90c21df290dc7a10555486607882730555485e01080f0a42b011404a47d190ea1f441ac5213872a0bda8f4c1a7042247a23b8c0890bfe0f843b987710fb620a43fd87a5083204c48f552118cea1b62249c493240e483e2fb8493082d48360d79112a417473406f44e38d920c9a26fc4df0a9e138a8f7d1ef2395482620b920781be1e043fb52058abe156428847b586da0a623d0c7b50f41480e2de86d8a3eb0f9c02791f4a4030b7c1a451ff8a0a0c540a351fd862a0d1a8fdc2df05aa0dda8fcc6110c5947de2e385c90055478e1f0830123a647ac3fcd1e30ff147d623e840888f711ec23a8568a3e71ae42ea431d80c2479a18cc319063a0dda41dc863107616da103c1af040d215e4308856a3e30c4c10351ef832a0d1a8f6c3df006a0fd28bfc23d06ed1fb68bf87eca3d7069c2ff81eca3d309ec0f551e787c217ec2738418a3cb169c2a251e390521e928f0c55908fd477e30186e323bb172c32e51db84fa07aa8ecc3df0bbe0fd228cc185028d145e28b85570a3144b603f912ca3af12cc28a51d58cea17ac2ea51d38bf613c420c51d190521dc2194c06f01290c9e19383650651473e06d91cd8f461e0642c8780a397004c0078142a393003c0a2442187d2108217cc1c502460bd617c835d05e9444e03f9112a38f140421051c587020e2c5fe414b8aa615341db8734828f052c00d8146a3871b0c26951c1835a01340e951bf820a04928dec86d0f5f213c3d751bb84620a2a8dcc5ef03b5131e2638568a36f19d434b51b58cea17ac34b51b38cba198a104c3b5077208228d8c3b3064146be0828144a1b3436414541b9834a00e412881b8a35b048417951ab8c2618f28d4c105013a00aa370c70f0e951b7636e85c50dc1469e0d791a58c1608228d1c3ad22411f661ac87e90fb14686183919f90f21f3642f87cca33b180c39586daa3371b6c36c831f0a25466625a867ca32f0b540925195836208dc015518180c246028c9c01d0ba946462ff841787c2105a8c7c3e100d610628c6c79b10ab213442a518b85720dda8c4c6e720d5461e0d786070ba946163f3876aa2f710d48bd479781121e5c8bfc8630ed91ee642c87b88f6b21843da517ba2f645fc0445183a2e2201a8c0c3e1082e1fd604487f522ff21843b5517d846a0a628bdc3e1034e1e843fa81ed0d4e10628bcc3590fba21d43e8486787420f123afc8670ebe45de4168598a2eb0e841e3517386fe0f1a42ec86b0dd21d863b0885c8e2f0e0438b43f387be0fca8b8c8610fe945be2aa8567090145b60d281b8a2d70e1c38b51698ef21e628b3c45508dd45962c683bd0e6d45668ac8598a2c715c41fc8480a2c31c3c2c486d50e6944fe1d0913ea2bf1a7c390515d871618ac38d515b8b3645661e49157906620d43f2515587621cda3a9c1ad008e17b4172822103b11d4600687530ea1454e30c845c885301f421451518e1e1ae439a85570cf9453e2cd914d8e4e452e439882a8f0b217c3c2442987d2143c3048428a2930eec39c44d3876e1cca262c4c509a615a28a3c2c106ed45162b88484a2871a4c384514185720c8a89fc381079144f60108144a27704140a447398e1e1ce289cc3e7035a01540155137896615a289ac23504cd44ce2f78055081144c643187968f3f041c1bb475d8eba1e7a054c16b0151108e1f48422884b0fa4212512d87d244b2897c70f0412181c3058738a25b1834212512b8c16081a894c1af0411449e0848142a24b04140a15123823e04640155121846a0a7a401c57109b51da62bd84970ed2200a88fc3e9085144761f4860d0851446e0d7860d0411446625984e08ef321643bc511790ea200a424c8591091445643187eca2271834103481590ea2052402c78b10591d8e3b188048f5b21a43d647698ed220ac2cd5111a1aa20b240dc8351035443e3b088188fe31fc4414879ca21b0e4487d510b8f8e217c3c647338e1e1cca884c685070e1c62883c7c710be21aa882c2350535440e1e6886ea20302ac31090faa1ff21cc43250f5870a43d287ec1b103660dda87dc23504d943e622c8568a1ef0d7c14d50f58d0a1c62879c39f107143c686d83c6a1df1f7c3c5c8690f1543b686d83c4a1d706fc874c39504cd1f1643487c4a1cf0fac1f68568a1cb043c33f84dca1c70ae4870c235072a0dda0b9c16302e5437e34283c521bb1c5c86dd0d50fbd316e1d0839f18b520e615883068fcf21843d047678ece1f9a3a7c74f107216da86cc72710f61ece42787b28f6321d43d850d78966137286ac86910cd21ce43a8872a1a702ac13650d186ba0c8a867c39504d143361e490cb90e621d43ee47658af62e1a1e6c7650f210f2e1e6834b079543260b1837f02e5) (ReplayFast.packedGroup 6 0xbb40ec51538142454a949c7df078d4a463dc82aaa51f186c12051138436444a946c50308822132945c45f07e54a261718124a50f178493b48218bf22082942c2e303b149ee2f183f2a323178c8c845f78bee00bc93d528388ae187a940c2b906491dce1fa87f30ee6022293fc08924fb46140f5527b891a460293cc60d04093c760328f1ca4ef00e4125916ca4eb17b40ec527385720ecc1925271808e0252937c39521f549b60668482a4d701c404a52698bde0762933c36704d949962f781d68913011c0e944838906154424447a78bfe01ac13e848d0f4d498e31c86629eb30a5c78fc60722513b7614b885a90c30ed419244c38dc612f433d810c84bf1334261413382663c7a04fc25f0c2e027a099cfe3026610ac7ac8861088e3f6c033848f22be03e476e51e787560f6a8afc03b08ce3fb27f7c5990faa20b27f6c4a71012201c88a917122bd21867ac80671fc6123c4308071026610ac7f28fc5012603e476e809924c63fb43038205040e09cc06f87810fee10548f384e91fde0c7c7c1526380ce483c13f9206a4c30ae41774f599eb23f7292fc2c12331497643b8726a23b08f42ea4fbd8622051a7acc86100e244721eac2e107aa0d2276ac61b013f027c12048619e3e3ef4099842b10c23f8c24780f91da921867de8fe302663f74215844301f201cc7e2827b00ca21847ed8edd0132119c7ac525b8b22068292cc3b706ed495e03791aea4ab181488f5253901e1e22926c56b09b5217e032885ea2cf19d437792269eb7184c41a48618922447c3028fec826704cc03888611f06459c04a80451fa63d6c8f28ff09eb73f940a88f5aa2cf459c0995197823604327acc0df0efa201c25341339e3e47a40998fe31eb203e48cb4f1d8132494a434c27b03d504ce78f813300e221347f188690092459c04a48598bfe09ec42c47fb86b60caa3aad24d01bd038678e80e0826747a43fd88611fc621a47c180631f7a069c92a80f91dba3f147ee809904f60f8424780df0f021fdc3d1841b03de04cc3aa803709a23d6a92ac5ff1fb9494e13d884e8ff73f8c8f487faa4a30afc086524f8b560fca926c7810ea9492e2b8924989b6491e2af8480a467202c3f7520b881217ac26e51e980e6108a8f1c58d031d475622c80a8a3a70db419551cd8eb21e928cdd11507e1464623383f2a2bf0fcc2d5841690c34644430915f1fc521864308f1ea2f7202c253486180de2184009814923223f8c024804322f6465c1888fd2a32f3f747de8ed580ce491c3fb878101ba038404c827b1da945ee037917aa32301bc211517b884621a64348fdc90c301bc4308094a2cf087c7e9515f9fba123c78f512f814211d48a94861841601bc2118fe31e3e3f4c10f80f910c23d662478fdc90c33c7c7e288611e2e3ef47ac8edca1a3181421347f98ff247aa7ddd0d107b53d6613d80990bfe213a78ed1cd03d1218678e8ed901323eec7e0827b00ca218406f81050f0205243d182fb03d121d638686750e1521a62168fda8f4f1e9c8c848638bce1022430cfc11e3a3eec7ac8ed9034e09ec03280370132037c3bf87810f4607a40f582fb0b62052407e8750817702ec015485fa48e17fc13d87a6909f037c8e681ea8ff7213c7f247a78ff61e9c0f5485b8c0e081242cd20b03dd213e2198fdc909b183421348458bfa45ea421c60b233521060d7912e907f01ec919483d80be47a241ac3e723a920ce03591e290530f848e94827820e465a412c58122bd1fa624f9166837b06940de41bb834a06ea0bac16302e905be0b1816e82e3058c0b843f187be0fc21fbc3df07ed07be0d381ee83d3069c0f4441987c210620f5c1a703d510561f0841488370f8420d47938fd21e4a3ebc8350fad1f6e41a88328f0f20d43c347ab8fb61eaa3adc7db0eb51dce3ed87728fa720a43e9475990521d623bdc8290ef5200642788008f53213c3d447c790be1f1a3eac8690fa91ef643487bc8fff21a43ff460190ea1802407c875101d1f2643a87c88f8321343e04757909a1d5a411c84d10b5202e42c880a8eef218c3bb44b190c212c23ddc8610f751d36430874c8c03211430045b7908616da40fc8410b6d207641f85b6902720f42db454b904e152a408c8230a95203e40e854a8faf20942a547d5903e152a258c80f09611f4e40984b08f83204425843598fae0d623dfc7d506b11ef63e98358856f1efc15b47bb8f760ada3d5c7c1056d1d5e3de82b684671eac119400d8eae00323aac75500191d363a6800c8eb31d64006475b8eb60032923c5ff00d6123c20b52458c0a1082907c067241d47ae03591ea863b10dc18e4209835e08228dcc1ad237146663889198837317740dc519180d646428a9c3eb22a545563879154821b05a4086467d8e2219f2120c1b104811cc638787308e6b1c3c39a47378e1e1cda102c1af0409080e0d7820288bb0fac22e418382ca060a0edc1ad03b507660d681d883ab06b40ea41d7835a075a100c1af0401187e389861e884f0fa421342c583660b120e9c1ad03a5063e0b3818ea4870e3438c440987ce1022895c07b225545861db9160a2cb1c3c8b2511b80fe446a899c3e722653c5e033806b1e2d49061b68367064548fe01585c7040948f6259851085b7087c889427185b60dda135c26b06be09c291dc443084948e60398424a46f181421251f58bce)) (q (ReplayFast.packedGroup 6 0x4e246f8809312b2376c5044df1924a24dc6edc24b091e36b21b7c16902d610b46d7804906de00aa6d7cddb1b5e37c4125848f04f62fc21b7c36106de10cc6ef8e69099e13441258e771b7e0bdc165894c930b37d41b985670aaa0f9c2408e5f1c160da44c252199cbe1dbc705856706e605a41b4855502d606b489c8047090200ac6d88df5130b0a6490c8985251b37dc13d8db4930b26044c28467091e36ba90ccd991b1e123c13d89849beb03dc3b74db187d21dbc7058da11c62119c07b83e91bea0dcc1b482991b6209ec4c0519b8cbe3992889c0f705311dbe70591130edd36a66d48da0a32310b401d84a722be202400387778eee02e26d4c48d1b511dbe2b381690aaa05ac0b38da31b16397c729802f086a01843b791910496377c0d691390902113471e8a07005601446df919b0eda0224108814f1bee4e3c70f51919b46362c72f8e530ede10d42b3816902ca15540b591911bbe06b489c8481089a2b646108a07005601440e58dbf022a32f28c8c76f00c210d4017816b02ce084c2fb8089254239cc3b685ab0eee4e6c6da927f01e20a5c6fb476f80c210d4017816902d6059c2338e3d2272377c109824b01124a843b785ab0f72460424792191b69444e9cb8d8b222605ac0b483e9035e00ac0298dbf029e372c94693b2a227382c72f8d8b1b4605ac0b483e9272e06bc015802d1c7a46446ef80511b7e4a9c0b5816907d206bc015802d1b46397c8c88ddf2226387a953c14f1b95464621d9191254d46160449185104146463f89190a72f102c705816902d6368c6c58e5f1bee00bc108805f276a39cc9d58e3d2272377c07d9397254216ac93f53ab80be08440178467087602243b6876b222a1f9c1f985ab107a07ac9d58db4a76b017c108802f02d205ac13e88210f461e943dc91d105560224125843b1bbe44e471e53b382aa39a29c7d38f1b9545a68b480b8a7630cc417953af806600bc6ca52a784264a9a9b1c05126c54eb63f3883d1b691fd603087f506394eae139938ca7534a7407d45cb8b9618f2741c067241137fe02991be9bf737ec30386031bfd37ee741860b1bf54e9e3099186a74b072c13353a38b4e0f640d051f782d205ac8fb53a18b8618f29ccd3991c154e7e2f684e0a7334e64737539d8092011426d539b813202e2545c04702ca2a2c016811507ee1fcc3ae81bd1bbd4e666d1939908d2397a9ccc5670aaa12141b0837304da093c0b38b1ca72f10ac94e8e52a72b04546dd45638aaa158c2705393810603ea9c8c0f7053d4a469488798a71f0c448e547a184fa17e402f82ab0f4207aa9c6c16b02ce03c26c2c16902d636129c5c093089949fe0b5816701e209cc93f4d8583ae06b42df802a92bb05a40b5895d12be00aa6c0cd81041a084c6c24d819ba208446c053899bbe08346fb53878a6a14429c2c093044d4e0e17f8288a70307dc115537f83e607d488f537d816a05d29bdc65508494de631786350ba94af61f683e90a2511c624f80b502ea4af423853778bce179426c5375a1e21c6a9b9c58b0d9204fc28a537183ea183a9b7c39f06060f1c9b6c7cd0fc14dae0d881af05314da6091869309bd4d9e09b813d00554d962be81630fa94d8e1769348a6c308ec14f535f87ce0fac23f535d8afa4b149add14b0b314d662bc857d1a614b161d392c4a6af107422453558abe156428a53538afa2daa9a8d0851d7e10c484a534f83e20a729a6c1f7064d4d2e2dc85c30c7a198a9a2c37d054a4d129a4c5ed03b50a8636085890e690a76150836705394d1e970915ca68b08c412b534383e20c9a9a0c741267f195c99c533d83e2490414d533b8ece152a99cc3bb0e6d4cde8658724a66b18fc0ee83ad05354cce3d882868407182c101533189760432997c54f0a294cb62c4915485a30e0c0db82d0a65717a40eb52e9821e4ba2994c85d24854c9e1a68302a64b01ec10041d58bd20752991c6c30e694c860f8829aa58b15f4962531f8e76195c8e1531d86a20b3a238c45508e14c6e31f8726a63307ec8d853178eb2207a98ac6cd0da64c4e31b86310ba94bd62c092f4a6230e8c392530f88161442986c0c5017a00aa985c1bf04454c2615c82f2a60f156424250eda1da1c62982c1f706414c0e1e290db0e354c0626e92ff8abe121297ec307233e1c92883c387220e1c6297dc60704054be632b83bb053601dc14f4ffb841e3fea97bc1fb01d20a6297ac69f0e494bce13392f18bd20762977c38d0c421c6a976c1bf05e14bae2598512a5d319fc17952e783be0c12972c45509314b8e03b802aa5c321bc3ed8594a5bf088493852dd8c72033413652db8c12108296cc64b0e4d4b5e08a8172a20f441c16752d585ee4b4e1b68268a5a3160c96352cf8fae21f2260c4c10ad14b3620684faa5971ac439252c982620c1a963c3a7258b1a8439252c385920962960c0eb053d4afe3b0886aa5674acc0ab52bd90021e3a40dc81b10f94aee3049238a5731a6439252b78bda075295ac45d0ad14ace3c58782a563014c43152af80a2074a956c1f105314aae0ea81d30b72003c10252a980fa108a953c5e324ed4a9602381d6a54717fc0f552a18f2e49da90bc27305f6139490b529f820e0b127acc0771eb1485e0c28075242e053294ec079246d3b7603b8edca53701340eb5299809a03ea94bc07b0622081a94ac0510bda) (q (ReplayFast.packedGroup 6 0x478e1c2852d0b32201496b519ba26647d413351939b0e17a40ec9191823e060a8c0c2b902424ec28b7c38d0f1643540b992e9248544c60f891b0a1ef16049654f5b88fe120c2af80ab09c2043c0b74e7b8d7a1b1c9bc4e778b0e0edc39a4e738ada16a2737c57d0b31396e34984dc9ca707d432a91049c9f1d0c8aa4e4b8af21662721c6571c7b1cec8b24e3990e61c9c391854905fe1f4271ac36706b609a2718d0f707b538662cc8e0ba2961c926fdc3b3255937de2c683bd0e6937d68ab859a9be30a6c14f809d25c537b61ca833d037e4b4c9764ddf8c7209b26eec6210cc9376e1dd86570e65374e27687d49b971afc8f94dbf877a16348b287350ca647ca6dac0c9073206fc19e90eb045a0db4045808f05de045c8ca4dad877a478a6d1c04d04c6076a23cc47308f215a26d0c21b23e10c2e2f293a686130c2c1a88308869f0d3c4084d9d80de44ea6cac52f0a5a149c6a4477382d205ac3b94ba587f211424c2c07501e1158e2b18e4f1c9610e471845638ac638e42198e348ac710bc2168e5a80bb261402e80731b5d0176729805d1b16382c2b1837306d2397c6d7807100da36d414c928d091e022c5d2498580ba362a41ec0f9044520a670c8da11cc91dc600f919287eb03d41b7405d80ba1dc4737842b23ea38f421d8e5e80bb1dc42b18e0b105238f401a805d1bee0fd4729883d0bfe017c0448985275a1daa41ec05d1bee017c3b88e0b105238f401a80830ac639bc41e80891bbe1db42f48d8704c6076c88a822b05ca476473b43f580ba37dc02f87711c1620a471e80350ac639bc0b2816b07ea003c03c883d1b6a02246ef876d0ed6098c88a87e701aa21a422f924e87eb0fa43b8816902d60fd46ef8773835a013401543f58ee201746fb8e0b0ac6017c4148e3d006a02243b691150bc60fd202ec7711c16059c6ca83e91b521dcc70f805d271d1dce3b88e0b105238f46ca83e91b5201346ef85e30ee536564148e3d006a158c737816502d6394c0308d951bbe098c02680d508be022472f876d222a0fcc07a85ab1b6a123c8c04d95905238f42f180610ee700d42b18772907b20a471e85e3006a158c0b2816b0112213c3b68243222a4a2c06a48298ac639bc0b4816502d60f9c027847d23ea035412182631bbe00cc41e8df7035e36a40158e5300b201dc03d80891b6a372c3b6876b226245c48b6920f105217847398e7b1bf6374a41ec0330106017c044876d0ed644c43f3916d0b56178441e81eb1cee36d413984cf1b2a113a4c2c05f001e00b493f47f188fa11323b8c56306de4e4c03b8771130a36fc1b780591c16368c6fb8e73005e46123b8c36f001e1dc401787f11b391dc62b1836f00b226149c9807700ea39bc32f8e571b5a37dc3b88dca9ba73d6c73b4dbf9ca636b621a8e5e930b0dbc041807901f5158e737820b0ac636b42f48d8706de003c70f81d905c6261403d92a71b7d36b670582131bbd158e2b18d8a9b0f01346d64d819b0237b46e9820f1b0d374623e80d49b631b541954dad8bd2098c0eb45639c3e158c007804306dd1dbe0b4816b0edd158e2b18dad1b5f03e41b74dad80e24e247054563841617a40ec81d704c6158c1b7808d0c72218a2b1c2e30ea6158a6d4c16902d606bc03f802a9b4305940b393a2909f178c02087978f2e45b22fcc2850bf212444274d998efa036a6cac0792719364691983f29b0b01446c24d8f8a7a16a25d0c38d0e352a2e37f8544943b01fc93c4a098f5e1f8a4c2cdf70422382a2fbc4350bed25fe13e921b1041256636085108fe305a40b28031275e4a246c8476f8b7e1704015436f86de25fc8cd939886df1dbc1b781af1306382c0b4816b1b462614105821d0fe20fa44ac47f19c7a377c72984670076092c2f1916d085a1fc41f9498586de159c2aa876f035e260c240897f1dba382c6d1837302d20d840b58e3d08ce26141f4802b008e01141338ddf1b7e092c2f18a8a930b36d44c18e3d02d205ac729842d091e28844c28d3892ff159c3b7836f0aaa06bc4c1848112fe0d841b9821d04ce4e640478a1c92ff397c3b7836f06e60da4504804723ee25fa504ce0b0ede0dbc50485670aaa06bc4c1848127320dcc1b08267143a2e84306809108492e862b3855509022e846148e3d08ce368a5d0cda91742119c0488c21085a394a5d0ce31091a390a50ec16902d600ac2df85cd0c7928261218a09008e3612504ca091b452616048802a92ff4e44102495d88ce46421b7cdf51c164a34705895d06d20dcc14c836f06c24864133876f02ca26142e4894b1136092c05a8ddd12fe48ec8b749859cbe382c4ae836906e60a641b783612432099c3b7856702d215540b58983090236c40159389130a28261258dde930b023c5cb498382d205ac1f38049005525761b4837305320dbc90c8e5f0ede382c6d08d991b1e3654106827b07d205a40b5895d23ee00ac2128093124d25762b3855500921204048808f174a2e8424e8ba286df486472f876f1c160dcc0b4836902d626146fa829906de36646c78d95041a123c13d8ba513062566047802a86df0da41b98df50532159c4c283612432099c72f876f1c1615541b78959090236bc233895d1412092c0488c209413374478b8dad0bfe123c04c827b241125760b4816b005625746ed8a1c92b30da41b9829906de05a40b580490056) (ReplayFast.packedGroup 6 0x4a6aa6bc2ef296a075a8ded1bd04b153560fa829ca9a718fc39054d18d621ca2a67c2b90d221a2c946517f8e2645faa66cea1029e3e22a65c4b30a6653262b883f909b1531e09d81350055531696494c380f60a62a60c571295d4f3e38893cea97f012c02682f4a5930a7c14c928f8c0e081a89bc571226d028e051928e90371a9c96444f3903613caa5ec4bb0ad152ee1be83c8a9731e140ad545b876a516a514ca29145a00aa8d6c69323595046349857328214a6ea5a929b05dd52de432871aa6470edc99154b585de17b417954b3876a0c8aa58c07d02914c161da9304a5c70ae49715411824252ba98bc2f10bd24fba798c225045a01c4894424184820dda78ccf3104a23c6212bd41104ad079e1d183c883cb079c0f29316a85f50bc1295417874a21cc3e494170fa150661d29418a95f14d486b542f821e50baa56c58b031d52ae3618324a953436c921545985725162a53c57108fd52963c6878502b1528e2c5813f031d528609381dd2915527e1d8874307b5520e3c99482a93b194c39952838c9e4a0aa4dc5610aa6136aa4cc58d21cd3fee87783c69d4b3f147fd8ea4a92f01b4038829885b30db416c8268840308047fa5469872a072ca3454958422401aa49c38d02e5524633f82f0a91f12e435d868b27e15236685869f1a09509e1c69426a9170ae419054898a5e05729f1c52f27c54efe03793bea8e302aca3854879d4e52167b4814f1f1950a61c69428a90721c438e548180de050aa3fc36d04cd51f64398722a8f7467ca2852ad8ae64ab2a3cc60b00ee0812a3bc3a925e94ace1c692b302e551d616b8376a8e71f243c45471879a4862a37c2b90d860c8aa36c06f029151ae3e68308a8d3010c1334203a5f6080c3995467853e0a64303946580e2081aa31c22d044a469e03891a69e3f01c478f530582764c12a30c6c31bed517e0938daca8bb0ee4870527b8c6e49ea98dd31b0539516e3649459827e0c929d5c5732755515e234871aa8ab080c88d820100f6145aa20c2b92846438c3889440a8a70e7c1e3545182621ac4184544f8ae24c02a26c57121ad46368c68686a80716341de9402a8970db417b544987021c62a23c6d50e7151160ee829ca82f505c391544383be0852a20c2b921c60ecc389928ca50718bc941543fa3ee0bd2a1ec6030dc550ee0df826a8cb7196c8a454398d22071c17a54378c7209aa6dfd1650c9e36faa02c3bb0cb60a6c30593b0a8075014a0193b0a86b18fc34c93b0a5b3160c96c543383e20c8aa18d38d10fd50be0da82f4a85b06cc9f453d9846a0eec32b8ddb27b2182c882542b8cae4592a14c71b22064862a13d0d50f16486438d80ab0c4249ba983c54d260d5096389823906ed508e1ca81cd0d220bc2a10c63f0cc54f9606993e4a83f1cec8e1540d8f921ec40ef940ca83b06fc112541b81564512a0cc2af0fa1505e1aa8283060950560b482bb21c1504e1c6941302e54fce07793f2a827440c92154118f5e1e3aa07c0d71b5950369738355050d4fae33f8718a7cf01ec1025333874244fc11893330fb9045e08b811d00551dc61db82b90e764fac8e186c327ce458432786531bee0c8c1928771230e00a40a253b98ae24ee2a05c3f9090546b61cb91aca8130e8459b5407872a0db416b8266a80b469442080771b59500e7ac884100f6063aa00c13102b54ffe0559218a7fb077c7fa53fb82623e729fcc3fb27794fde1b6835f06e644729fac36d06be0bc29f9c0ed00554fc615e867ca7df0bc417993ed80a2075a4b4c96512d217529f5c2bd0d164542916c6c124594fa615d802aa7cf1a4438252cb8ae20fe496584d8a7cb15d40c153e38f0a05729cbc6d3272d4f6614d93d9053d090622b845904814f861fc844ca7bf013c228511da1fa44741bb53dd873e2d629e8c3a127a14f6e09381dd06114f6603b8206a7af47dc17b53d5868e4f4e0df8226a7a30e7c63153cf857a0dda9e6c3e707d211229e5c3ff0d2a17c29e4c5bd0b721b7a945d28b05ed4f1e1bb90fd047217529e2c07b10814f0e0e6826aa78300840a453bf80da36b27ffc1df1ffd4ef6228844900e6447a9ddc07104014ee61fc847ea76f072c13553b585a60dda9d9c8510d0d4ec62c683bd0e714ebe343885510394eb60938156a75704840c153a38cb617529ccc2d304dd4e5e36685d4a7231504950538f873e43c29c6c767078d4e26921937d821e4d1633f84dea5db0e64069826ca5d3195c33052e3876a0dda96bc7af26894b4e093815ca597157c23f52ad872a04840698182a54f071c11652a3846a433a950c3f909bd4a362ea928903fa0c8a945c36d04dd4a2635e86c70ba9218615c8860a4ff06fc116527b872a073411a8268a4f3194432a85d4a2bf10b48af40e180ca038242cc06b10b1464e2b991929c630eb471845f980ca17e2932c38126e911c61c484708feb10dc3fa449380ce124a8c0c6932301493e1c292d6a4670e5497643d58dfa0f52434c06510d11f4e1f287d289630f9425847c187ca1f023ddc1ab0f750ade0d582b68f5706ac3d5475783561d5a119c1a90465486e1c4937ca1ef0e9c87b5219871a05d2907c04124f5482603592a2a3b300fc8ec51c787d2471a86fc38121bd368e2f48da29b530fa46d451f780aa4992426c07f109946e602a91b8a3e70eec32d81f5220947c61e390ef26f9)))) (q (q (ReplayFast.packedGroup 6 0x5c453f563b86b60c92b1cd15d150d58de5a790f716d558d600c800f01a948fe0d7923eac67486c60356319ff605d2b17c57d0af22e3ab16c4d1294d58ae26782f2ac53440c8ae56278f164864055839504da0db48b750d3a2de48641b690d2ac4b20b42cd56238c1a1752b10c52b184d587e0278408ac3b14b42958d52ac3744ac288423f847e187ab0cd5fd1d85585e2af855109b958561c48172ab8f571c43e4e0b9c16166ab09c57d1cde0e8c8a656118afa4c42b07c36506b60bc2b06c57d0746456ab05c59d22ae0f2aafdc1ad2bf558262a0844eac0f0e8c8a75605a266137a15dc0130576046ca6b53ab872e4eaab01c4b7232d053625b814cabbb0af4aee52e382ce4b8a8f8c38923e158068b7882ca92b525481455ff86fe05d2afed08908624262afdc1b104d1079e1c081e6abf317a431e55f78c420172afac60d26f13c1e126824b1e0d57ce19e83390e9557c635086b11a5d57be1d583ad2235573602a95ccabdb1a8456142d9872a0b6270cc57d1c315256a4a8eae8b9716f42e555eb872e50b417982f1035a045aaf4c57508fd088e0d68222abcf2c6490d8a64abcb031c01551978576465aaf1c5e925494e862dc93a0abc3012420442eda2660bb2aefc69505e1577634691989a9714b4291852b1a95576e34a82f6abb347dc176c4db05da1362260c4cb0981575e1ca82f2a78f0e549e355d586b61ce2ae2cd21183a486c56a4223835e088a999c2a526654b561ca92d496072c0cae255d387020f1aae8d3970e714ed616e93b4a4b31c3c15c9258ab9f3f4c803820f1d5d57361ca804f00a64a2aae5c36d06be0bdaae4c39702ca4fa687e93e906ed571e3ed859aa03709fc13d901aa0970a1482550ed870243b2ae2cb07165a0a8c58c4f8ba1aa4572775ceeb04a23f0a7b0c39f18c92c0e7b08b03054a2c027b0c2a705522c4a751cf8b1d46053c7b055c38fb61672ae0c52d0dd556fe1cf95bd8c564992addc5230a5a34ba9e0c019278156e62e885c70dbd543e344950eab6f486c87794baab6b0e8c5c955b3854656caad3c1672b4e063aad9c231051156c603d8512aadb0e343c590d524321c6c055956cab0319fcac0430d86ee0c3414c55afa9d62d62ad6c5ed0d2d56ae19b81f1248237eaad4c5e903b5569e18d8376a8730cf4a1c55a58ae6136aa68c3bd28c20a840a4431b86365342ad1c1b3004e00740a2832aa9a30424973c67b0589467e1d386b129a2467c97355a1836e2eeaacfc16314dd567686d8866a7cb0e649f25191869240c2067c5730732033c8c8559b874e5342accc0f91d49565e2c591d6a56f4adc0ea91c123724abca7e55958d920512aacc3ab2ab1564e33f851d2b1d560e15f95829b47368c116559187021c6aaa6c8732a9a1524963558f8d321c0aac5c6bb2b15563635d86c52625562e3629378ab1308c41c187bca5db18e4976558781060572ac2c5b90bd23cc28eec5c523b9560e19b9130ab03043c167557f8b1e15a2abec6c90a6a1c1aabdd45326da0c22abcc1d904d555de19b8322aa47548c0b95575838609aaab9c1c3044955c614087d0814b029422e554f8d82553aab7c5710ad211d4270556d8c4209aaab5c10f09c155a629394008cef19dc34b510ba216493a3c8d24f074a0ac43c85519870a0454a8c924e8c77070c31d826aaa8b0ec439f9544aacf0b0419154dd8746537225ec4bd0cf955961d394d10d6204c48d055638dea558a9b7c2b126dd558e37d867c9ef73b047bd814f1f5155862c085831ad12e962a08ba4aabf0decaa554d18b025342aa6c2b12a9955060b99243021e5502aaecffb249d556e0d681af0449556619a83daaa7b0d54157953caaaf0704068826aaaab1d1caa25553826254e2aa8c2bf0649553e29a91d6aa9b1a84a0b554b87460f1a879c6a721e555261cf83a31a19551e33a86daaa8b0cfc1ed5447876e511aa51c3ab06660f6a904c3b529451efe3e387bea39b01ac8e69208aa7f54fc6fd55438e7e1cd2aa0c67f295d3eee1d5873f0d863eeaa9fc36d226152e6a5c878c85231ceca3040a38522028aa9ec32303ba0a22a93d527249d54ee2a0870caa730e9c35891a121ed54de0fd8298862f0c5c14c5535858254ce3449198aa631884334552f822a4acaa96c40329f954ae3108482aa53539c2af9162aa4f1e4c43890f4aa4b1a3c34493a2aa470b2c92155218fbe514a880c38d0f164354880551f856221dc43c87c50f9a1d84167830702a21ba2a8ec5b90d2d440690c91010e35546e02a9268aa331e343e382cc9fb306dc7ec5517875a0f6aa8ad10b059d544e921951190de0f34927550f8d1e1752a86c38d29064862a85c26d04d2013493a550984263abaa46d509291a3432a84d5091af61a9c6bb55098d421ac46ba425586fa09529d1c6592745541e09d8dacaa0b0bcc02882f0aa07011411155018dba41e2a7fc4050246200a9f1d3e30fc153f62b884870abe1382a7dc049090553e6a6b804705dd53de9d883151b5953d62ab818ea9e7107422754f18a4a34b2a77d06909223cda3c3c78702b953b61d18583078e432c96354eb82622e2aa74c5330966539e1fc8802a9cb04ec98c411d823a538e0e882f4a9c33a847c4814f1ebd537e30586dea9bb50c439354db836206bc14d54d983f64c6403a829c9dcb40ac7df82511dc94a6e1cb93ab0242) (q (ReplayFast.packedGroup 6 0x38dc5e1853d17ba127c5ea4e378e1e1a7c5e4853d17ca127c5ed4bcd97a61a7c5e641ed8fea39f4388870f03da1b647068df90c061e9e3d38e749c4720cc3fa809d0aa61c3c2b08e37252a13647308e230076119c5df8bd307e2150429987eb17a22f343f3869f0e1e39f40f686dd2cfa37e2711ce61013a38dc94a85610aa6136441987f50e221c3c711862108ca2efc5e985410a662f445e6869f1cfe39f491386629c4702747118d910bd239c2711ce23013a39766c38da49c9b03e41364e3b80765a7a71bc5530ac21384a4d81eb1b79106638084189bbf154c2b0956a9b9b08447064d9180a24a126a9c7011c4120ce04e88331b0e15942a9847e906702742b28553106647dc240483386ea0d8c6ef45198a3236323fac7f51caa20cc2158869813a47dc899837506c64b7242fce55106738fc2168e60904310cc72a47f98ff22084728842d1cb9208621c842f1c991fe67198e37086638ea3fac42b0fea363404e87f88feb1fd471f8819835a17bc3d28df9013a47dc706821126c51fd604e87f51b1a10ac3fcc07324e11e96389871107d2588a3b6cd310c9631ba18ec4d12c55027604e821b1c4107b6388870f0c161b620f5c71105ca1bfcad6409d83d65a84b4d8d8d1bf2017c706820b013a39d441087a512fe47441218089006a00c471f8dc105c646e204ed6a12d3639840f5809d1bf2082c3898711035a0c740f683e900f2181494e85d5223e5a5422885e90a6e19a420cc3d90dc107b6706969b0416395420c96950ff207b473e44199caa17fc706969b1b1a017c10581ad0b8e180c73e88331b9a07b402a876d2cfe10643b5476d80ea00bc0188da5235237020f6ce550bfe3634730805f0e1e38fc22680352cfe21143b58d530fce45c40f686b1231d0c766fc8e0d0e260dd41b5870f053236dc32e885f0c0a39520f5d69b1b1a07ac3fa8e3e83d710acb4d8d8d03d61464b508df92d36363410585530ac24d8c8dc82e505c65a7426e41ebad4237e4b4d8d8d0416373418e8e5526c646e417181ea863b5a6c6c684371cd613440f5c14f1b810276b508df92d363634105833d013a37340f5831d1c7e46e49b185199caa10d4730431d863a36320f5c33d2d36363402f8e0d04161c4c38881ad03d638fc01a80890eda1dac88a87e7104239d428c8e5507d2206228cc83302a639f437c8e6a83d746e49b18e551066146473e409dad420cdc19e8df92d363634706820b013a38fc01a81eb0fea59fc1f4969b1b1a017c10587130e2206b43b6876b222a1f9c4108e75103318142ea85d723d91fd621d8e60863b10f473f87011cd507ae6c68e3f006a37e47068e551b2217fc3fa81eb1b6e21a43d291d12cfd07ae2ff803500be1c3c03a967f0eda1dac88a87e722e207ac8c7827309ca477c89d8e7d1b820c748ec8e6b0dfe39e23facdf900be38348c28e74813b46e404e85198dee39fa04ecdf926c6395402f8e0d1cfa02746d28e61086a206442f876b1b6e45c48c784e50a3102769b18e5500aa0f9c0d682631c1a398421a885f1b6e01d404e802b020a370401887f51cd65a8e3808668a6c75a543028e750486017c4bf8e0ca42f04149b187090a0652c23fcc7110e1e1b6436d84e505f61fe48c74d93805e00c46c944198fce45c48f581eb242e1062220c07d0a06110421156a1ad3608aab4fc46b07e55a7628192a8ad37088471056998c0a1972b4bc6030cb95a563898711035a0f9c2f785d49b23395471f84311b1912a623285db1b2212a276dc24d1db517ae2f590d6ad271d1c19d9516ad23181c1134001885a11942ed841700020fca923c571248e138218bc36d062d5a3e737968da2ae514ab45c3a32cc557461d995d0aa870ec4aa1568986920c92b43c03d0bc206f2b42c4df09665a0c26c854d25d55a0e03792148f4721a49cd87790f4559f617d91ea9d8b3b14b3e909d086a42bab3ec437087e425a762cec51d8210cc75e508ba116425c84084392139422eb3e908b085a42bab3ec40b086659f2b40c0cb090520660178818acff017c40cc211011113f640c84fca31f17fc8c7567da10e10bc84b533789aa43220f3c3a30b024cdc0f35431a8624c42ae3c57d2b8e4c42b3dc56b09b159e60db8fbeacef157c2a884d8aceb161497556738aae16a2b38ceb12056084c7ea4e0b8afa382ab37c57109b159b60388204acd70e3cb0783daa1af15ac29890d6a5170e540df928aa7330e541b69398acd316548889242aa5720b43c590d524322e84055952aaaa70ac4aa956678afa0e041d19665acc2166ab31c3811cde59869c68836acbf2174a24565d8a5a1672ae1c3c72b861f92b2dc3bb0e6559660db8fe2acaf455caa556558a821122b29c37b078d14862bc85210b3159461c28172ac9f0ea470c546f866251bab26c3310ee1507619e941caac315f4ab052d987524b628c0c397230112f616184bcac970dcc02e862106c209b26f8d4db1be138e61d38e38ac93018c6cc4fed885a3fb2422c06b1089591e1cb8117285a0bdab22c4012c0600aab21c3a718b158c61bf9630abeb0834809514d8afa45342cc4c6787460e841cf8c66a0970fa40d795f4a03714b42918c3c9ff314b45924f2f85e2135c1774f279ff23c9c7a4827d1e5d3fe680d904b1ff159061c58718ac7f4eac0d0563d871205d20b8c599105620b4439878b0e42) (ReplayFast.packedGroup 6 0x59c5208ddf0e1e06544fc8df3a8a60f1c4e883a121c6263a6efca4d0b8e0fa42e883e714b61b6434f8825091a41fa6e6c57f1481285e29e8a5693034f3428e8981142620b46e04981a79a26044168dcc93034f341f3878b21aa48645d080ab0c42120c6e688370ece493c4d483e70f16486405590d517421884241838d07d228844c0848f20f9260631080ab07ce240450b898101d649bc795824f12bd285e0ca917513c1202e0f193cd0a3a364c5d18a2d1b9a20ac41690d51742490c2ef83e70f16486405586210906176c3f788490a8228c42998a17144a1a04a4981111112202c3bc87eb007e20bc3c2881507ba129c3a791f91bbd1d3e05686250e9a1d3c09784110d4613ea6efc3e70f16486488b93cd0a3a058c1f480b90132026c24d880f09de0574041844c9b9b14746e0c5331b712e8e29e93cc945b28b42b88ba29b73285c2cc4be78b4216948734a178af615e451d4a13871a211e3c590d528ae48620f1cbe71426078c1f483ed108e36e42ce859b0aee15e42be8a0f14321444360852d142d36e60f183e7105a367e3c590d52712524a423cbe71426078c505849f108e281a5e6cbcd09b1364e23384652851354e8818ba097cf078c4d1c3e707da15ac4d18bcd89b62f0633f810f2825268e1f383ed2cf5078e0f1895b832e23ea498c70f0b0e439a443c3e707da1e2c86a94932486043c33f84e083c72f9c272851d1782281c5e6816314261664416878b21aa524c90c921b24862e8408780370156118c057895b0c4211ac31386230faa12bc256867f110e0f74014801f002e0f9c0128545249e1b944d18687251649bc4288931247e02543a781e30e992f9e28e8bc1140e2f34443816307ba00a400f801707ce0094507853114261664416878b21aa524c90c921b24862e8408780370156118c057895b0cfe188423586270c461f5433781030f822074006924f13464a2c9378931247e02540f1c08503c63a725e6cbe7141e14c45e64be78afe282a5e0cbc1174615b45e6ca130af6282a5e0c3e7174615b4509952b0b312e8e1f583e726be12044aec62110d302aca14484787d60f9c1f6857109b2529c24088458cfe1884055950c9067148c507481987d20f9c21f843720f5201e2af94a68feb010c9ef47a79e063f8c125903c8f4b184c30b829e8f2f01c490a406180c200cc3cb44938132124a2edc5db1c7502762f0824b252249da017d20b09b500060178e1b0f4e0274000951b0bde154c2b087a48fdb1b1428847a7813a0004a8d836306e20c74079802f1ccd1dae1c690f11741106622191e883d70cc48a1402f805e000404e85ef0aa6158420c84471c421d4c0f5441990d20002017c001005e363440c8e54805f102c00085ef07ce1c4c388802f230e1064227876a8f4b0b940f5476b813a00048fb9263226510667108e7f01e7169c20c402f9c1a1fd400096951b1a018420580f3013a47dc38787a50c0639c46fc8e7d1b0e08440178089108a1dac3f3917123d6463c31c86b1226658245f347a59bf21fd410887a6805f00042f7809d005e2f046c940f381e6363404e800123ee18841ba83631c9918b631691f681e7188407980012d2a1e9430286628f4b027400091f706ea0d8c1368083089e18b6066913283db364490f41eb9b221372079c62124620004310809d2a360d8c1b884cf09a20bcc20c8668800714cc89940018002000c03f860d01e6020c896911f0a66114201ac52d2d15000e00180f31cc21fd471f8e0d1bf200d42ed846503da0fca001ce710006398404e8d871c7e119c6d24003800220cc04e837506d606b40018e410c5a17a431f87a51c0e1fb414d8df304fa2e8a001c00107d203cc41987f50e2206b401a8e710bd2000c98987a51c1a17cc3028df91cea09f40f547ed9c1a00041f480f310661c440d682111ce237e4001860d262503ce079800180023952316c3e90e261c440d68e411c8a17a430285d481e718b41f48e6110661fd404e871306ea1c441b585530ac206b47388e3f1b1a361c2f48da50f4a175470684671bf2181473a829b04fa31dc2228e2101e61362316cd8d0c420fa404e87130e22154c2b081ad0cc618142ea85ed09b201cc2a98561088a485427045af8c425082079c09d252a03ca0f6c7ed2cfd07ae108805f24fa59fa079c1eb2935000e38995f88003398471f809d000211942338e5d1ce1000604e8bcd1cba2f344ae8e3f03da1fd404e8e711c1a36940008db71dba37e410880f31b1900062ed8067091e129c7f68809100e000c423911522e21df400080df0b5e0a8c3164bcd9c1a2f3471f8bd112ba20cc3fa809d0cd2354c37280ab06ea0d8c13687110e1e39c46db85db1c76093c76e87eb186237e48b8918f09ca1a7c9138e7c9aa702ac1ba836304da102c738824f185e30846a98448979b257432f88330bd225740f6809d179a380c6e68d8d013a38843a98d911bbe37025e8c067091e457a5e6c7111dba4e9c510848f1b7125764ae8e74978f1884331495d8cc638fc246809d1b0e20cc38985e90c7a090c4ae8da4978336446cf41ed9c7e3984711810f293620cc3fa809d179a07b45e08bbf0a822f425e0c09d0fea2f340f68bc7093e2f025e3ce37178e14fc5e24e378a8214f45f14bc197b215045e04bcd8a6614c45df8bc5093e2f020f6c6e50fea027438781ed179a))) (q (ReplayFast.packedGroup 6 0x295e06493aa945b0e3c5164a4d85720edca554a458d42077c8044a41a1de05ca51dd08708d63c22518c51d0b3a128c6dc85330fcd28b615c832d05e528a61c09452942f0ae419683ab064127e624f934693a320142ce49b78b3215ec51049a9acae39ba4d1c3a92299263e04d853d0fcd257e10f820692b722a446a90f7118511c6315847092b30edca374941a296165249ac49f13d124c601f88d4919305942b7893090330fa41f3844902da256a3fcc5850a211f9e01f88b28f47083480c45fd8b0a144a2fcc52b0a5e295a2efd0391f82094477345d1807e22ba0f4c3ad22f905b60f485d102d907a60b6842f087207a22edc03f119117461f483e720fa10cc84245a38b0a16a20b6c3e70b4605b22e6c0f904d5171e1258f0c8b4742b421690888ac757f421b843d20f9132e2c48568890f10bc49a41b9871e527a01fc03f004a026e0dc83e907d60fb4243809b0b4e167c2d1842d1cae39642b4448787d20f9c2658563090d132e1f483e70ff1121e1f483e717ce422a0dcc3e907d60f9c1f681b9211616942d087f90ac615a20dcc3e70b4e167c2d18e491c8e439a012c03f07d20f9c01281b903d210e483e41e987d242520dcc03f07ce10cc2179084804b121c01f83e91032009421d8d93085a06e475d842d04160fa407c80f70bb6132c10e8f3d1dfa429c80880990bf200ec85081e9049e197c84f41e984f601942e383e90ba21e8c9cd85fd0eea42943f3872b0dea07a417d86da899710b42e684cb0bb70fa481b45cd87d23f72265c0f701f210b410583e90082178c79e8efd0132092c8b492768373206401f8025085a05b61f49098804b206424381b9215a00fc1f483e7004a03e49a84025945a00943c98871174211ac7824025945a121c01f842b02da17342e385bf0ba2524c90c921b021e28c44b4924f136e06fc1ca802521d6132c1b6837521ce0bbc19c8a8b0b1606820dcc20b07ce1674416878b21aa176ca49921924862e8401b80ab0bbe188424183f70fe61d740dc8fe3249e26a40df895f049e40fa40cc3e7210a0fa41f3907d007e10d41f583e71d6e03e407b8f39091e290425184cd1441121e01f842b003e005c04a803f090e206249ac4331d6920661f483e726a20fa440c8829885a3aea40cc3e71d6d121e01f83e907ce20a4243882d1032167421d8889886a41f240cc43d1031121e01f83e70f1643542439219174202ac3108483010e24d2443c51d0b3120a601f80871281121e01f83e907ce284c9a840258b9a171c2df8029003e005c2e88025090e28a4414886f079a524c90d810f12d20e540df944b21d520a62e685c70b7e17445d0915d0c4250ec4b4448787d60f9c1f6857109c2121c08786211017354ca49474fac52486a2aac3912a8912c62bb859a88c312c49d943dd835206ac3de41e3871e5a4a04dc5a70b3e168c7328e6721cd00fe0f1803f0a7a268a01fc1e301364f3440580170052009400f803f0ae228a42ed88770aaa154c1ee8a5b0e9e078c2a08a170a664b1c52689d128ee22244c7409b807e0f7452d874f03c6221c4ac88770a82285c2998a4d0d3e2454988809a87bb00fc1ee858d12290f7600f846110de0f3490c80ab06de078c01f83dd0a82285c230886f079a486405588292926043c299851d0e1e0fac87384c113f128c6055801f06dd20a61f583e7099b15c4240446187d60f9c5d08621294e490c33f83dd0e1e1184266882921cd133601f81e307ba150450b85330a3a13344fcc80b002e00a4012801f007e28a42ed87df2a4e26dc1c68a3b13f21e4c4388a31122927e640580170052009400f803f1452176c3ef9527136e0e342e685c70b7e174490d89691be627e41d887430e6928ee34c95b9122a28ec4db8685265128ee1c685cd0b8e16fc2e882b9146221bc1e6921b12d20e546f982f3065a27e2518c5cd0b8e16fc2e8915d12d237cc04d4a25871e0ae44c0c32d22dd22262e685c70b7e17444c0886f079a486c9278888930317342e385bf0ba24574884888992d2438c4db43dd807e0e341f38d9f0fbe25642a6888907ba29324acc3e707da2f32444c4e503c6171c1f393bc8e9f1d3c01f81e30a6614f4444474f807e0e341f389a31b3e1f7c3a788899b9a29323a7c57707bb245495e813f13a2514c04dc19513f100fe23081e301360f7401f83e72a550f7640583dd105a176e3c590d5243211ac5d043dd88c2078c04dc59d0b3615ec04d852d1489026e2bb8a3a807f118401f89810b3615dc4ac403f9112202c23081e307ba0f9c415882d222e20543c590d5292648649218ba1007e176c2ef8e1b1b3e1fac3f78a310a3a14cc42487790d022894088857914421d3c05c8099013647e424c495987d20fb42ce859b0a3a15e42be8a2512b228d251dc3e907da15e42bd857d1476381c5244e1b8a82367a703c53b12b1377e1f483e727152e8e1ec962693035974518480b88c20f9c842446183c6202c5d193cd1302150451693cd1302284c50b85330fbe14741c681630b9a171c2df83e90ba20f9c1f6853d149a377c432886f079a524c90c921b249e043c2308969136e37344078e1b09c219fc70389f928a60f1cb2f89d1073a0e8448a84ed0572263c0b38e3321c1386e6f989f91c0f065448a4df38aaa154c6f94ddf94261f7c43b838d0b9a171c2df85d122ba44244b489b7122a) (q (ReplayFast.packedGroup 6 0x178c02084651cfe1c4c38885530ac203cc46a863d08be483c3f9875d03760b1c26c88e98dfa1a5a46ac5530ac24dda232ce3f1ce2154c2b2847f1cfe00041ba836304d23784730824d08ca3084464c43901e639aa45ec24f1b2d22de5cd8b99081a2e72459c20d1c2d22be259853109b11cbe39786d891330db41af82ee912b01548fb926f24d1030e00b80bf2bc902ee00b80c3017520ce00b85e9274d1dce00b877306dd206600991c88fcf11ac84145db85520f2a2dfc76707db0dfca2943e98d3e4c4204dc767145100fe1d1857d1cf10096737801fa2ae377a00bc017003e065c0c885db07da0fa404d851d0a8214d401f80eb077244840128e5d002e22f445788d5116622641d184a10b3a20ac41b88730ece256ca5d82a9269e225201fc09b0a3a007c0cb85db07da27049ad801f032e06441f6803e87d3397400f81970bb60fb44e08191002e1d2c45b852d0b3220ac416887321aa00fc07583b922421994310895682c303ac1dc91208137007c0c887e6803f007c72688c907d9007e72e88f5003e026c29883e90bb5026e72e881903422f3409085db1c9223d449188e90746367c1bd85bf2cc9007e72e8923120e243c2c1809b1032007c2ed81a10b1e058429185731afa439a04dc8330bb614f404d88fa9067397447a83e9924614741d189070b0605b61c08029acc2166200fc029003e051472e88190342163c0b2857321ce367c9e688190bb605b41f488331ca2283c6e44e598746574a704c3a90c964532518c3b9258124c62c38730807f28c401f89309bbf0dfcaa54dd3876e1cda1f6c3ed0bb500fe96c803e94170eac5054dc1865a4502524c52d110d28d61d6910494430324133494192824b1250cc10f02e5282e1969280940f3b2c1079020940b0f6481449f19fa640a4106900693d31d1c38549e187621cca4e0c57d13d1265e3a38664931f0944125904092f71d7c38d496f80023f8c1268e0891230dd47734017802e176c0cd80171122176a4a3c213041a3a7a49ac00104cd22464c7881887d73ee47df82111d2d0f9e1d19630802f0f9c00b863f07d624d40c88890926b06641f5c63f002e0f9cb038e5907d60f9c00b857d0c7e453c2cd83a91382278447a897b120303ac9044891ac0e23d21f3c3eb112224041f380170c7e0654b0989349203240451084a31415240624f84a1140d22461f585bf920e127c48043e78a3a4f3200bc3ed002e28140cc8930802f0fb41f58a351ba6197c00b8a191e1a05b425188910a3a167407c882d0f160f9c135822120cd0f9e51a896f243623540c88922802f0fb41f58a351ba6197c6e083e907ce112428e8a490b3a20b43c58ddf128e0a9c154899712de005c05589f0802f16fc00b926f2af129261f683eb149228d26e0c3ed1e5628646ef8dc09e57128c81f4dc187d20f9c78684490a3a0f2c3f287db1b813c3600f80171432128c04a88909ba70fb41f58a35216e292624f8a4893e30324aff88d493d315ec52449c187460e9c4e049e18c7e20ac4168873222e1c9c3908353074627844f889e908aa374c24a4a5b871e296a770c24d1dc13c262be872093a30e9c8a7488793a2493a1f5cd9f07da24c42be88870c7e0fac1f3914f0b360d2c41690d50e361884a53488787d60f9ca538f090c7218841f683e907ce367c46a8899117a15f41c584a10e3622cc43784490fb6221a4abc71b07020e2c4ab4f098b220092781c0c903053b9e00082689d6b0e2412781749cf30e048ac4e3b86f6514a70dc3372685381e29191589b9b0e3c71d48c387621b0c19a832506ba22a639f9558913b0e6470d403f807e2272448c3e907ce4d422e8c3c103410fb62e883ed0fcf0fa41f3816d08921f9a1f6c5d107da1cec6e68541007e22a4a3088909153007c014814907d222f445988c3115210340988fa4941f281c5078a0b08aa13bc7f745d187da17446e6c73b1b9917460b2870f0ba215cc87345d18b1a174448348dd81ee06dc09945d18b1a15dc6cf83ed0e7617441f38901121e127c29183810b2e4d1c41688dd21aa032451d871a923b103424a45f9a1aa51221f6c5f91b3e17e40b283ed120215cc70343ed8bf239e42b98907123a0fb42e84e9d936e148273cc1910bf1354e4db852d0b3126de1c09660919f0eec6a943ed8af6127c2cd882d21aa0f9c1f69449221219fc474812109c1228e24f859a8bf317441e0870f0b2206840b38e070bf2377c518857b116e00fc44a83810a5a1664416883711461d9ca2983cb11520aa415382b91132517444e48b7807e233a2fcc7e70b2205b42fc8571136e20b441b88a30ece28c42bd84a1007e22dc1c0934714520f1c44c88a90742438c44e4a31807e22f24dbca31136d228e86a803f114644244674e67877a0a82732c38f0676527a2e8c5d11cbb066472cc1951c9b00fc44845d191ea059c70385730ba139262bd89069c8f165c402c805249d39162b884e09c8318e49364e3b86760f6a71bc1b71c670ac4a8c4e23865a06e249ac93513c1386e06490fa9c0f1c3ca4c4df3836e0aa47df4dcd85420ef41f48029003e0fb439d91610b121b040a1851a9b73441c43883512719367e1f583e70ae6032c2404d9381964eaa3dfc7bf0599354e32b829e922b0d941ed45db8bb6064448a4be78aea032c0c14bcd87ce0fb4ad24a8b8776441252dc32d23cd) (ReplayFast.packedGroup 6 0x554c45f839d056217242598535031a52bc26f90d70a9a23142be8517104208a228bc5110a261a6409392fc831b14d4259839d0b920074013867f0dde08a40c6882109b6153470e851511560ebc0a1418d803a009c28b8511031a050a114c1af035a573c11488929c3b0e1c38c8dbd90e21d9cb294d898ac21c3c2ad8dbd0556001c08a86ef0df6234470e949b2aa6055445f8d890886144213ac28104ea3ca26f7c3bd0e7a06826ebc5892a9d36ee00a802702ce05947e9812520f62394013801d02ce387c0a181af035a37bc6eb8dc71b760c041658e291c4a1bbc716507b804e387c00a81651fa6049445293951331387e1b48167035e007401381b31c3d3f4e0d981ad0d260bc279dcf3b07953db64b5868512993b9e4a68115112d3aae2c3933e9c3f0c84aca832289a72e742694da58cae1ce25cbc6d50b1246646d29148961707c48a04b0982d205ac01583f526d501de70f807685af2c2424f8b0a80ef41ec1d6838f21fa08d416b90cf039a4f3c03b9415009a255c5cb4a359f263db40a78eaa85af01dc1d68235071e4f3c16b826305ea179407a897f853e25fc14c4077a0f6438c1d690e1046a0e3c8758267039601dc6ea80e5259101de1c78235075a4f3c03b80e91dcd01de8d1807714690b5e11a907b071e0eb416b94072c960dda16bc3ad046a3f4c867838f20f60b5c70f83769fa708d41d6838f20f6012ca0a8b970cbe0f6a502ca052a123f4a841c29f29b6366a83dc38f06e2000417782f1075a0f6c38983750e2241ec09184d7023641fc841909b01e6198c00087130e2223244ab909f844a27c4492509b81ea2e5c4648298a1071c4c1ba85650aa618f432f8b97090141fe00083751122099c32f8b96a0f70dc400095dea08352e4a49503985724c6280cc21d28c9401e1d082a52b6d07fe0ff829c9fdb18fc8a74fc1854a219a7dcc4bb026e14527d2c6d10d9617527c5c5231c953d2612783ca9e77455c2cc4f2b87464bd48658dde9e1b0e049814ee7846a0a6487d883304cd29061bf8a411bbd3a7e3c590d52a8137fe26e8dff09b11cc62c487309d070e8c73fc37b2ab939ee3c590d52926439438c4e798d0a597a73ac2db0891098618893ba84bb097413083769ce3170c19882b90b8a16e44ad4e6da3ee578c2414e6b818654b2731c2f523ee53f272ec6c31ced395603c84229ca3120c8dc8fe29c9b150c3814e498e8a199a71fd0db1451389e25987ec9c4319d437786de81431854050845c802f005cae84e0f802e59126fcc0172bd537c600b96469bc7005c9e34dd5802e50b26e5c01727d1372600b95c8822f005c08b4dbf802e543a6dbc017298d36d600b958a9b67005cac64da7802e533a6d2c0172745367e00b95249b37005c9f94d97802e44726c6c01727ed35f600b8dbe979b005ca204b9d802e4e5a5ccc01726292e5e00b8df0941f005c6e549c1802e39ea4bfc017274d0c2e00b830a92f7005c6da496f802e4c4a4adc0172519255e00b92789247005c944490f802e4d9a483c01726f123ee00b912291eb005c98648d5802e4652464c017230d175600b85d48057005c01548bd884a170c22e48b78b121b04398484f909e3d24247909a909f12342488f3a904301cc91d47b9866245023dbc57d12f51e862478e828f3321943cbc87325b11dde08292248ebb0e049c7944888cb21fc3b39452855b1bbc8da84da855700046ec8e27059636f2079c0010f2e37546cd82511c1d017e0138142800f001c7104041a2f20f12003c0071c1900ce7c587de800f39fc02080330092017c8fa886308be197c03f8da5000239d46f085f70072092c6fc827d12fe0aac00387770f6d0226892832f237d01fe10f926a80bf01040198e7f00fe0224024808300be15942ad836b0aa603dc0c780f301f2064409384850f2e2a24156810f2565022603f804108ca017c0448b1a8bef08346fc407f9cfe010401985f708ca01cc0388df9041a0dd41b5806d0532156c037805f0ac2022c3ae807f0a262e5c45b827b1b651d76045837500e20dac036829900de000438983630e1e0dc438084cf0cc61974301832b09a20bdc1a245f7808200cc90e821f00921c4c1ba856506d6154c38780f901ee121414c84090b7246ca03fc07f049a208473645dd91ae237c15188d8855b154c2b0920a80c348dc3314033808239fc0008033055a17dc6f08e611ce2363472a85dd042610d403045f7a3ea197c2328e611b1a369472a8e75042617da232c0011bc10ab600082ad23ea37841258da4855b39c4000824d1bc100ce0208e7f000211940198de101130934738407f92de398a019c75d08ca0004389870f1bc239847388d8d0bba084c019916d0f321e7442487b923a20ab415583c104e601fc22f91f92d3239d203fc04f081216e403f80f51b6d01fe13980011bc200cc109805b04f602246fc843f00fe213450e91291cd614c419b86e08ebb11943ae479780021e5c45e8de28f2f09341258da68ebb4ea4331446580be1c4c38885e723ea18f432f904b000237846c68da51cea37e44a3824b0f41017e000837506c6099c8fa8890808300046f08e611c7e178c020824308ca363421d8213109e018402f8e55225a37e2232c37506c6000407c8266808338fc7308e7f119239fc02080f3000237841098d8d041608346fc87972935010671f80011bc2))))) (q (q (q (ReplayFast.packedGroup 6 0x161429885a89b5f0df41e383a11b1236ae75588de9b030df42d285a71b021f7c1e387411b1136063c590d5243623f45d094932432188408780ab26010636298818c9aff0e5c4d54a45a926275e08790d6910b0c04aad804112aa221447849ab836606b409082f692a30a1413f8ff6910b27ec0d781ad032e06444a189f5115625e42968885065e267492781150f1a1e140af8083044d22164fd852d137e22143ed8950910b0e94118838902c622140d781a3035a21bc1ac8ba1056a0acc314862512a220b43c581732c7a3ad401b80ad04a225ce0f28fb692a316642bd89e48603556c020833d066e0c044aa899d137e0e0c15888f1032222ac0b1924f079a250c4bc8231074a0d624a1c1af03620ee47444301aab60cdc36d88ed2ab60cf4481833704522444013801d028606bc1cf94530fba1f7c43988e511b20ac44a888df128604c448583011bae247a180c2a505620e7cb089589060237aa4a8c1af1256247c4a8857d263525460d781ad01ee089a4a1c2a5046237143e8492b835e06c41dd89298cae0a6a481c37b06fa25323e1d24f11351b6e0b381910082556c19e839b044606bc0d881b3035a089c049800706ee0e741dc85cf0b92499431091b28bbb1be46fb4561a2b215ec4d543d187f259dc8b142238e1e0ef487e420f9eaa3b3c1288f6482fb06c40d981ad11b2239434283cb1c221f7c1bb90d502fa088c8b5405f93ae273401288a48083083c1d5856100be0d6c19d83d10332010202fc20f07620ebc48f85d3041e0ec41d585c90db60f442b083ad075e017c19c85dd11ae1f0c35089188f8706bc7fe81df11bd017e2e9820f07620eac2e486db07a20ebc0d787c300be22ce8178f8906023fd202fc01d00bd1f0e0d6820f06b615840d982ef05e2174c1d883ab0b921b6c1e883ad035e1f0c48188b312d629144924903835e06b44c889270d4240241068fd691670a8c6c047c3928615821e8c561041e0eac1ad81b3035a25441e8892b06720bc4177810f0cfe04844b943d187560eb44ba82a307a2414a2b0c561041e0eb41d583af073a236447288ed11be0ac4118838b0f861f440b188b28f870e2c3e182cf022a22ce0cc888c8bef06dc1518fcc8ac317dc2b0820f075a0eac1d883af073a06bc0d688d911ca247c47688df071615f415882311166219438d89030e4e21dcac48de7049a384a481c64b120522ce43987d10e4e384c13e8e008bef0f4410745618ac208a410783af1221158610783af048b246434288e4841f083c2fb82450332009c00a8125116624a42a9c5c10ba61a5c2a98561002a06b40118de91c2e092c1268dab1d0237442704929804e00540cc8125032a17042e9869707b20aac47248b38bee17042e9820f048a1a5c7b68e850e9206b42fb85c10ba6083c12286971eda379470881af1bfa0834492896b0e1e25b44a689650afa4424aad8865066621cc9638950848b083c6d7833f1bc209144598924848b083c6f085f71b5e0cfc19a8245116706bc0d68e03116637a2122c70f035a24a44a2892b070e0ac41d38d7f1bd2385c122824d0fa252da6f0c3d91b5f083c1b1874707b5360633f810f0242504c44945f79286083c0d685f70e8e0cec349966a92870ce4aad45f787260d8c0d981ad0bee0cb40cc82f105de2f0444945f792861c3c4a285c90ba61b6c49586a11cf90e4e70681af035a17dc6f0420f8726083c0d8801d03660f4c6c04393872606bc0d6909e8727083c1c981b1003a06cc6c0cdaf06ed0e4e1eb820f072603e40d68d811dc23bcc6c0c1ad04a2093c7e64223844609441278fc884473b7c1268ef0841f36041e9838f044638a40ca820f11c936060d781b1036606b41bb81671b02089c46b439380ba0e4c87e4e8981d60a6272ec1ad1fe138e60d781ad1fd6407c106904e9c5f3f54815824b1df10e4e0d781ad1c5e0f4c4f8420f87a60e4c1c781af035a38e41f58ea1041e3fd271cc1af035a0fac0138015024a06bc0db820d04263b9c7444e2f9c520f4caad4e2daa221c72715d511174138a60ca88d69c4b06c40d983912bf657dc1bb4e1f835e007401381b3028a52cc0a44e1da5b2432c4334defaada54826ecc39f074225d26ddc6b1107136261d1891e92e7504c4524275835e06cc1da813f0d920caa114c2290336065c446826f822a2392114c19b032e22340cf819711ca23c41c281971d06524c48f878b0e7a39743ef945311d906362b585a2831715ac29f85a8830f377c4de40419b7606c40d68fd3031a227c114899d073e010487e8dd90ed658c431080ab04a209bc4a6404184ea06347e98229133a227c0138015024a0ef44de83b912e60dfc0b1818703160e7c0d78d89026226bc29a8def02a23d740208f129bdf0e7c8028f3300830bf40204d89873e06bc7c28f1504f60a0414283c31c721f7213acfd3031a2392114cfd3031a0654472418d9b76063411482751156362471790fc9b130ebc4464275845206346dd81b1036638bc1bb888d06f60ac40d783b90316226c1cf8a291c56402c79b95710fb90106140827b008108a608a8027002a3f4c0928f73031b009c00a8fd3024a36ec0d881b31b120ddc114818d1bde3a0c0d781151eba0e140b182b104ea1e24927427587a20e743e888f10772062c13a89789bdf0e7473f83d114010636114818d11a108a61d88dee831b) (ReplayFast.packedGroup 6 0x84c74d48e59c4a0102440c37f266d15861d183a11329061e0c3899c84df15e41c683c9266e43b48ac915b0fbe043c33f851d0a3e1e2c86a84df125e48641fc9457126505f60be81a30ba105f60c382ff04ea05f4741924f14a609163c5882d1f1505f613a83b5030e0bfc1e081af03661b0c111817d06560e6c0938245106e09bc21387de84df0dfc0d683c707960d44ab68783022a3e2ca8c8157042624e2122c793249d061e0d182ff078206b44d98187048a20b441b876711ca377c4de82232ada0e6a122c2451f1626bc13a88e4848b26641cf837f110a514c3b596310cfe1f7c3f2862101561e2c3ed90c9021e09144d2857129fa0fe474f89a1135e147c725424586fe06b43a78def1299061e0d189b305fe0dfc4dc818713320e7c137852d0ac1061e4dc82ff034626cc0c383c1035a14b4b4589bd0aa626bc1118e4b073655b44164187834626cc17f89b9048a0dfca24886f10e21f6c3b3852128a626bc4cc88e50aa6061a0d1c881032e0bfc0d1837f1b12246248fc7411bed24661e388850fbe19fc3c58a449217160c98848ed8cfe275a46fd32f0b51222e17090d69103226c0d1426f86fe06b41e388850ed658c43ef824f2ada3db20d1c2ff111623b40cb85870e82220c48c837f02c617240d781a3003a174c0d981ad0046549c137888111be0e8444283c72c621dac33f86810fba1f7c3c59493021e00dc08882f712060d6c46c873504920944056911f01e21b7c3e88fe11e2e1d6417d82b684df0dfc1378871048a1c62137c79304de524a481c1b3035a484a476c88b11a31cf42c3818a8dff0bdc37f82ee8de31be437882f4919714f495048c5865e2c2a452c2f117820bba445c88b045217240d7801d004e174c0d988a50dc60cc47e9835b064222fe0cb8144914b222c11488a505fe0dfc45f81971b12247c1e387dd10e643dc47648bf832e242a452c1af0662232a445c2ff06fe068c45288bf074623144458a4f0b023a0c6ef876b110a1f742ec88730e4e4c4430886ad0d524eba465ce1f064d231645f83a30ba6172436c837f035e06cc0d68f2b110a290433f8685021e26bc17b835b032e568a452c2ff114a22fe0cb891e914b0e8c6ef87dd10e6229497a89cb25a228da452ca4f21ee274a44fc5871205226e2b585310b0e1d042d442ff911a065c17f48838b0e4d0217fc88311960e0446282ff117e148444688370ece0f1c1d0894311350bfe44188cb118a14b4b4588d105fe22942a9888c85ff220c46588c50a5a28a43f287db05fd220e4b088c512ca23444b988a51106148c45f82751119220e1d18381036206b4737803f0f6e20dc44186210ece433cb29889e92e715f41d18a2924ca1f74310887328421c9a4b2c8c5003a009c39d888d077a37dca6894610542229445f81310a463e7437c8fac92c3065c44648978e8a39ca441c883112d24a632f826a92071d0473948b9a2221482441c2a900be224a36dc7012ab517e637e955a884f1e2c927417d835e06cc1db957680bf556c0be867f00be06442fc833d066e1b6c213890306011b6e02088f08bf305f42e085d30d2e017c0c8804111e2556c0be805f065e064433f8381084e0c061e385f90fbd017e0be955b00be17042e9832f066e1a5a02fc0412ab605f433f805f11060e0436d833d11960c044e94885a9520f1a36dc0412ab605f433f805f110617042e9869704521b6c0d0488393f62554455833d066e0e244ce89bf249e0454158951480bf05f433f955b008217042e986e50d2e0cbc170805e8dc319fc9214301a952514a02fc05f11e226fc0cb822313ea280417ec52d26b9017e1c082fd032e088c02f889712ca0b244b642fd911a23b4a548a2880bf017ca2987df21aa5902164c52d00490a1629386a70dd1088e0b3822280bf2734296805e82fb22140be82fd03220a144818015004e06b40cb894312ca26cc4628125131604540b183a1054a08c47aa8f6707860b248bc428582fa0bf40c888850602556c0d6832f032e250c4b289cd118a262c9e8837d02c60a9411883cb0fba1f7c3c5876b24321f443108251050a3f322a9c3b5035e06cc09f8db085fb05f40c8859102fa059c180955b0082005401382fd068604941cd83b5044643f43a58dc30aa63b9a17ec17d12861b8444283012ab6082c1978dd912860e041e387e50fb60bf429682ff8b3215ec45c42fd878e1f943ed82fd0a5a16642bd896085fb0f1c3f287db2c621f7c3c590c90fba1dac05680370a42058c0d781a3035a188475a824904a23edc7e687d1020224a417e82ff050a3dfc7e58883130e473421485050a5a40d2494c9c70a5a24462bd8598850b06bc0d68fb70ba60bf417f8f7f1f9606148ce8f19050a3f1a370c17d110a0c04aad81af034606b44b5888b06fa06444a188cb1322058c152823107420f0c3ee87df0f1643548648175249e044c08880ad13720cbc4e9926528921f44314862504a219c44b94427873e23b20bec88511b20c0448c955b008206bc00a81b1003a008c2138165033624446c086e10e9626ac6e4817d054a24a446f49ab86b60edc4d583429b032464296968b123e35fc48c81af068623941db91611cf21a64ad14427834222346c08daf0fc21d842b585c9003a009c6e281451216149c795891f0b0e16a429e84271b563e3481d84f10dd536ae1528daa9b8b)) (q (ReplayFast.packedGroup 6 0x17c0d6817b035e3a9400e883d041603e40c9873b0dfa1c0412181b3002a02542e785c11bd20f4433141b380be06b40bd81af1d4a01040d883b3222505ee41e83cf0db626ac2fc404180be082c41e83cf068e064c3a286fd068201042fc894311c9010641e83cf00be082c1a381930e760d042e785c9035e06c40d68ea501ee03e40bd835b05be0a648d9883d079e017c1058347032606b40d78ea5003a005404a80410e02173c2e095290c7905ee02f81ad032620f410583cf068e06bc752801d01f2005404a873b04de010437e87010682173c2e081b305ee043c0bd82ff07a30f4431e42ff808220f41e7805f04160bfc1c6801d002a06b40d78ea5012a502c99b802282f7007402f81ad032620f410583cf068e06bc75280f906de0e4c87e81b30dfa0d0417b80f7002a0254020873b0dee1c04013819102f6050c42283bf07960a7446c87df0cbe435444988f1090a37ac902813311fb094477648f1a2ba23f2020c05f041620f41e78341035e06c40d68243072a0104acc826691cb35fc0d048939c72017a422c83d079e23c241ec05f035e06b44f845f98db617e21e7c05f0726064c1e788e48db7017c15480408bf3017c4bc82a300811586273903a8047173c2e08015004618f406a8e0d12aa2774777455382a23e22111c15102aa3a420c9c92f00bf064c0d781ad00be24e41ec822480bf24ac11185f9107a0bfc2a98f6900be06b47e685c10ba61a5c49b818680bf064c02f81b1035a433c87588451205154e0d68015032620f402f82ff0362009c09290cf12ba43aa111c561107a06842fc8015004e1d2c2a986db04460b7c09245538ac220f40d085f90326017c2e080150ba606b43a5889302fa088c20483950d2e1b6c1a1855323ca137a36dd55b032517e60c9805f126606b400a826b0b8206bc11380930c72102449c81930362017c49990eb107a005401381250db617e426f49399256414a49bc2cb20a924ce0c981af035a03e4113483d8326017c0d881ad129515860cf85c10ba620f41148697125625844ce85610336005401382ff024a04547b3483d832620f419c8197125b2584478483d832606c402f90eb035e06b441e492b8326017c1218040924f14a42bd84a125c24422492c6c12761235e1d490d8912706bc0d693848ac327ec342899c84df09bc6c489430ac109be50083a911e2250c4bc41939c5224b446b8193127a24ac4a28925128606444938893074209bc2bd89369257235c714892d032624f41d1857d1c26384413781911125249602082a51256249a137ce13124a1d3c499838121da09bc99b91590cfe24e4087851d2899384e1c081ad0486010478683c90c421f7cafd956d0732224a708c925125a0a944a1892693bb18ac4ee49618336068a39bc3690aba1cda455c09912c10bfe17f88aa9c1b255445580b513b9380e3a594f7068d281e5038ff09b1f15ac6c741938326068a700c2511fc537f61d0868521d937ae2e4801d223e110c22293552bd137a62e785c90cb9379e25985310a2937666df8dd89bcb47dc02884de9bc3435438e4dd98ae623eca574dc5a41a586a6e1c6670c2619a22d1c7450b4503be0e58dd481db03bc076802b1b6e560a6e0c22b008e08923a6c0ff00c61d323aac06301321d526d8c2bf266136be35e82c1064936ae259937290bb1a1442e91089b4f004c00781488ea7011c93541ed8ea608840f64da582d223d4b254d8d8afa53725d5cbab14fe2f945f08245848a493a6c1c235119d36061358d7daa36120a5e6c3b30e22448438982350532232431b889096170dfc8ac4a539ede053c7564a4f87660db4160897e931f263c77449bf866226fa4dec3a5137929363a28e4c84bb000412e43e98afa0fa2522c16728b9121e21b8486862f0d9418b4a378b163ee2510c3912a2d27d61dd8da493db0eac6e048af8ad622ba3bbc04b0eed27961988a4c93af0b2cb43498b86ce262a050c477014122461b1889093a700046c141e5834e07924e6c5711eb50c361d9830c93970d44a9e495b8766256a4e3c3852a4526fe1d98da6937b0a9ca0649b986f64dba4d9c3311799268600093b493230cd47dd498b86ea36324c3c73b1af925d62c48fa50e692236160867c8fd30ec439f82a08f8708d4976417d819a50da020c04102fa0e440d881ad04ce03240d881ad0722099c05595fb0c4250a40ca888c82fb261c02081b1035a1f0cafd826b219e0e640be81ad04d602acafd8399115648643c988710362433c0668187221227ec921867f0f1e2004ab6882d13ba08a44fa8015004e04947c589ed0a6a137c1f787e913c905f60c380ab05fe05f41d0963082fb068c17f81ad131625cc90c89750f2605f4438910913211f0e4c38041134218840d881ad12960bfc4d99429174202ac4378267079a0e543e18186936706b40d8894b07420bfc4d7c6210ed526863108041134202aca1480c9115526863108041036206b41338399072a22ac715899c930f268402081af036206b44d58391130e07a24d5c94311e1268602081b1035a252c4d082fe934b55b43ef49a186fe06b44a1956d0fbe0f1c4958d88933355b4949499587760dda4c3c0f504cd25ce1bf8dee92cb0e8c3b5494b87322882020c04112aa017c49282a71296250c46c4961807245a48b6492f835e397448cd053041a40821f5c3eb041a) (q (ReplayFast.packedGroup 6 0xf941f188b512ae539c33f8693021e22841c3871910ca21ac40787c706ae0b3a507c52314a12436291890c92c3283c4b08816972f0e046dc94489383455c51449618a5a1474291896113821cec0c8890d0d8222dc45387030c9e173a400c57b120911b63f4891a869f0f7c1f283e308da2004436834f0e35283e0c8819911e628062be89fb87460e044fcd4dd0b5e49924f0c67f14592776310889c91ff160c51f481791fe205a4e0c191123526fe2c484b3077a061c9d8818f2b2e26ce28d8533253926762bd89f891ff23fc0c8819911e60e04482857b133926ae1de86d528b1239e2bd8a3891c31b042c489f50e7637dc47048dba2ba0a94ace48c78af6291a453c653116d205e40b84f3118e229c2be88e6914f234c44788bb09e6231c2bd859911b6230427988c70af6065445683e107c620ac41b91170ece229c31f89ab0935229e2c49447114d26ae06b9209114f28a4453498381ce038c01148db91b6205c4c1857911cf0e044ce48db8322236a45cc8b92211236e4c181990af223cc47380c911b60df44ce48e78af24eac473837b133b0f941f1802906a63fba4c3c69f0dd1260e279897891ff13cc47f497992260644463496d83be0c224b0c191124123fe0c8891289e713cc4b648ef821e28b2476c457004d226e9299492902f22b40ca888e89eb0f941f084f489e72584279819711f11ff6a1a84948a7343543c5949311da490a279c19712f20f941f187fd0336223c0b1837f09e62484441889b133a24341e3857f267513ce29c86e5102e13ca3fec52f0a711cf62c28de68a7314e40cb891a8a7314fc2b5873d13561ff40cb88ff130e065c0cd896107c2223c29f81630a7224343a28e83213a260c473912d25b64aa44778331064d14e62b68538930f065c4b0856b11f2149429c890c92d3108421185b9001e1022498c409115d247e3a0842125b624c23fec7fd0b0e1d0448f91da8ffb065c490896111f226cc43287890ffa12740cd838128ae486445d47fd92d226cc3fe878907be0f8c236846f0c4202ac0cd898707ca0f8c3eb887d111e241490d8e8325b2236c473926f11c126ce1f283e3120a160c0cd880f130f058c447491f930e247c4d5c197124126761d088e0923f066c48f8197111d247e29f856b0b4e161c387845f12c20f7c1f0899d02ce459448f864f210212fc84b856908ba454c0088f0110c611a4854499d8b0e169c99f896111c20e84b18876b08d2267248fd1c7123d26761bf845f07be246c47095270742401cb18876b110a41a484388e711b602ac310867f273244cc2689212931f54c43b549318ca624c24c3c51d0a7e14c40cb84f3923613cc486498387ca0f8c2c092cf21ed13561bf84d5249d25864b085870e82363a4b0c96112f3065c4824961832e24842c1896d07ca0f8c0cd888f02c625824bac7df1bbd25be09f86d52b2d13ce1d183e507c2160434f84f325e924de3c593fe925f0ae4a2d486987f224bc33f92cb2cee18844349162902f0e8c1c08a4111da221227ac937102e13d24b6c19f032e23ca4b5c67f0e36188496549698b0624124b0d33b1bbd257609090d692b7024c5d24957a99222d239ec5870e7a16a24aac38f2315208630488208f471e8c7f2494d8a5a34a24a2d3ab02420e5c94d825b05dd250e296960a809b08d41ae82bf04d243ec02680228b47424421890a68a7314e42d1493d846a233c39d8ddb01ea1afc35c81b104d924e60df94629073493ca398838926f0f8c1f287d492670dec08a8ffb02dd24be2b894132486043c4379471249124b6783898e92570ecc199933c924718e4886490f9b4e0ca2483c4eb09ce3e42481c23b015123f615c95d691f703ac14e48f58e7e2782478c19716ed23967c88f9b09ce3e5246cc2cb037746340dd4753843a1d4a465c5e50c2a009a00ac0151bb103b600a80ec912700546d24845802a25d241ec015172d134e00a84d2906b00547d246db802a39aa2fcc0151ce102ee00a80ba818700540614017802a005a2eac0151c1d174e00a8df0822f005408b45cf802a36fa2e4c0151b6d170600a8db487ab00546d943d1802a26fa1e7c0151b3d0e4e00a8d9a85ff00544c342df802a26ca13ac015173909be00a8b988453005450741b3802a27020d8c01512dd06be00a895a835b00544ab41a3802a248a0c9c0151305061e00a890e82f70054483405f802a23ea020c01511e900ae00a8834804f00542ea4023802a00aa00ec25d03ad00560bd883d079e064c02f820b035e005400e81ad1d4a02540138187069201041ea839724020e540d188cb00450106013883d00be082c1e7818706920e4c02081b125c624b20c3c041107a0cc41144027907a0f3c0c981b305be1cec137817b0dfa4144020833100be06b40d78ea5002a06c401380f705fe252c0c3812503423d8c13a82cb02650bfe0bd883d079e173c2e485c10ba625344b4895512da0dec78685af1b190b7e02f81ad02f606bc752883d079e082c1a480f701f20b7c17f83cb12a90bfe41e805f04160f3c1a481ad02f606bc75280f905be173c2e085d30b9225a44b5852d0106064c3f0878502ba049c3a58dad11b10b7e0d881ad21d106ce02f820b035a05ec0d78ea5107a0f3c0d9834901ee03e4b1f805f035a05ec0d78ea5107a082c1e780f90082064c90481331c06197c47e88928367) (ReplayFast.packedGroup 6 0x26f62a092ca936b18e4069940a934f18e4a054979846a0ee40b3870f0b1a390c4fa8657280a0ddc882867b06321b7a4bac39f18c125ae1d08c988e43191439085fb0929259e93f93d3065e500a237c0d3286d0fbe05583ef08dd2486a0a90e30291246e61e874f1abd24362968d6a91df23bca4949058c7e274247fc3f911f31514b0b485d8a5a2172479c63f1bb9239e3a38dcc91c3195ca0f8cfe918f0e7c5ab48a592d61c6244dc2b922dd215e64b910918a1152e296854a809b06c402647d783be0a9c7fa477d872a06fc15c88a48ebf06fcab644f58fbe28a2084c10909e91b8632594dc8d6b0e8c1be92d9054a43322d8c7b70b5e45322a5c75f221113d603d814888db127c325960688cb0ae4196960087cb457488888a287c70e0423292c687c31e244328eb517410d3e08c94e685431d1caac400b8ae2030c202924880130f84150852d0b62002423689fd07c21474005854b069e0a840b183e507c6290c2bd896f13aa4cec27a45b58c1223fa2d8c0090542283c1f0c34f0542058c1f283e31fde002c2a5846d069e0a842bd85b113ce0e341f089c928a60e7c3ef87e524ca1d74b18878b21aa1f6c310867f0156524c2ce810f28ae287ca7e91450806101422b85ad88b2126e41a89be87c3002c2a583df8daa04fc4ab400b869e11b43708a0306fe0a840b183e507c6002c51985ad0dc2231c150400b8dc20a84463834f0542058c1f283e31fde147400540098dc20d3c150816307ca0f8c0048a470af6203c7f7882b0a3a228c0058a32801300242a5858d069e0a840b183df07ca0f841f1873b1c7a0bfc3298df71cce4c8c31f869911fe16c42da90811fde126c1ff852b141916d623689e7145227222d8c7d7054116b640785938f1220ac432921928ae166a005c34f071a058c1f283e3101e226c3c48865021e4864921871b015619fc310944e80130d3c15087e50fb63e2c3ee816307ca0f8c407857b147216c437285b505420d3c3f287db1f161b842d687df0f16493c86a92430d0e214442b86b50efa0f8c1f287dd02c6203c2bd854b001600243608dd70a6a061406e8f4b0b263d0a400c73b1ccd1f5e2bc88e68a970a843eb890d0fae0a842a5852d1235152e2a586e112420d3c23688f306fe45d4470454b869e0a840b183e507c61d9c482857b0a951f5e1a782a102c60f941f188011fdd1b6e36d802688db1f5c47c82a1032a2434296846c91f30a841a783e507c6058c7f7857b032a24123ebc6e1032a2482370c2a10afa0d3c1f283e326ca20b40b18fef0a3a14b429586e1142a290c4518869145d1b86150834f07ca0f8c0b1857d1fde14ac4b38793249e4d944168f8b0a3a1b841d388f9069e0a844b38793069605d40558173021e25d42be83e507c64d94416859b02c63fbc28e87d710de54a44da897928ae269a4dac34f0542259c3c9834b02ea0e9c2be83e507c64d94416859b02c61f5c4379457138923e650688f91b56270a4c6c69329951b861f283e305420d3c9b288770afa1c9434c81630fae21bc370898c93671c9c4cfc63f0ccd2636150834f07ca0f8c0b1857d1fde25d428e87470e0525d6150857d069e0f941f19365105a166c0b18fef12ce1e4c4ba8f8b0a5a493c29589ef13fa267c4ec8693299626344ef497585420d3c1f283e326ca25d24c6c49f13cd25e63498a2c92cf0d3c150816307ca0f8c2be854a92c312842cb48ffa23e10a4466c0791b5913f62e7870489e71b1435d8026854313cc46689f7069e0a8452c816307ca0f8c74189b511fe13f249fc23b0b91244e196807691370d3c0b183e507c6226a47fc8ff101d20461db86cd0e711b6e25c93f089eb0fb41a742a189e613d4525834f119a27dc40882a10966549c4da838d12260f1c44296310ed61f7c33f80ab0c421e2ca49810f127e4ec49f886530c9e009c4ab8137027a1b6c515874f2786259a4abd3b1096616346d689b30a2924fe2798957131a0d3c46689f7102213d452582a1071a244c1e387df0f16524c087876b0c4258c405588850cfe549c4da84fd0f921a6436a89cf280625846d6960301ae03dc4c189bd127e071411349618d3212cc1a784f3024e1414184921f03be28ac49f874f2516259a4abc4f3119a27dc15084f514960d3c4089527136a13f43e4858d13ea03ac32b86990daa36b414e93db139d244e27984f5149620442c688cd13ee0e841cf898d139e234e36a89f489fb0d3c1c684f30f121f7443295ff078e0f2c38d80ab0742093c31084fd131913d615084f3147e204446689f7069e0e340b183e507c615fc40784f50fba049c6d680eb22ea2632150c4f3147e20441de858d14aa244c31f873b0e6a0a8434c88d2922738f440848d38936292a408c4f3122513f6937896689370d3c0b183e507c20f8c2bf881109fa1d8c093940f093513d61a783e307ca058c4078865071a13f427a86e70e3113f61a7816307ca0f841f184fc919b13cc0ca8912918319fc3ae48bb8b02537245ac3991e0522c62c58187031d0d3e279834f12f122b611c8237256922866de9590911f06b433148178e16170433443578e7622da1a7c961102e14b429188cd11820d3c46986c1111e1cec6fb434f92c2205c29188c10a5a233429588b10afa22ec1ab849f0afa258440b852d119a0d3c31086690cc61d1c31f960711590d5e25988170a3a)))) (q (q (ReplayFast.packedGroup 6 0x11c23cdc3a90c961ca424a8699261d11c62bd8e4702c6165c41690d50f16524cb348ba11fde044433785d908c108662bd85971056445c22a858b0d82249431f8495081612cc9c340038006346c6948acf129a1d3ca93859d182e32cc416839509661e2c86a921929262e84055810f0c4240acab6826d1fca072c09f920901ce3d6a001c57b000631ac56689db1a42549c2cd852d196220ac416966910e61ec43c590d50d061a0496c921929262e8469180ab022604441ef8ce5074a40ac60a8231015a093c31281e5050e0a2406c86490eb1000e2bd84e508aa000c4bb8c73153614b40b18e471fc2228cb348fef189220ac41686830d0221cc88b878b21aa4864a498ba101560444311902b0f8231d4390881c8007139400182190a5a2b542388c1c843311542bd8597105620b488b878b21aa5714b1c8163071a486c0ba817312a602cc05781110e363fbc38c86230c4e1a043e0881d001a192406c8f6c800711542bd84e50486000c451882b105a20c4439878b21aa1ea496c8db915ae27fc69b8ee902c62e84921921929263fbc31086230c4e1a0405580b3015e0444a1d87c1177a1e6c40e800d010a275c0f08218800740d480581b500061474296896f15aa33b48158e331971000e81a900b0af6165c415882d222e1e2c86a8ffd2806413c1a1900100064862800cad522122ab2001d24f016602bc65c8ca129262e8492186230c4e0444235868103ca40140019000a09f40ac81ac3bd018a02f407a88b0a0570e54707900b04da072c0e682370472126a7fec58b288e482431f8ffca03f4b646914feb9fd62b5a7e0c37d1f81402e707826a91b70e0446d50098c4e207a801c04104d93ff606b8f6c9fd72af456a8fe98a5a25062be89409fcb34a46958ce7129a4d724a1c9431ab13f866368bed18d615ec5174fd79fae583a2d7c5af29b93f5ea478691004d08fe22d823e9fab0e1c8e2404d846a01327e9c53323ad287e86a8a1e9f97011c022889928d13f26826901d041a3fa27e3cf671fc5287e9778a1e9f77173c3844fb9a266466c1344fa584263fc27cec64f10893e6e32780269f0b4bec3304eef9dde41127bfcce3110e2bfa7b9c52b0a5a31fa7b7c52d15fd3db62bd92e49ecf57d481f441b8bfe106a422c3b1108901360fd804d0ee60dda162c01303820b127b2c075224d013616081fd00993d8e4d0826689971c3c2654f5d8a9a47827adc36d021a23520afc51b0a9e060c087815e9eab1624a234f4b84da198c11c96969e8718fc92e4f139e262a9a49cc1bf1272089488d85109e6708dc0544f1980de01cc9754f179652442459c4f15969a44245ca4f13a2122a5a25cc4b91e25144e8d285129e271b3c4464f07844e5a4489442ad855a1372781c5891082446cad847a38f46411a3f6c4b30cce3c0c30287ec9e0719a46e183d51e03173c3814ef9846a0e44979910c8f3f05a43cf4ef38cce370c32e4ef184da17a41334eefa02e0844760414183f605042714eed89e64b9ca1242cf856204541674eab8b9e3aaa774c52d1a6d3b9e46492409dc307349e54edf867a450a767c239250536de34a8db69d8b12cc288807d23ad3ab62968d669d5714d4360873b0e053a8620093689d370e8c1cf8b5c9d230e8c1d08c929d0b0e7c1d08c5e9d0315ec22a849f092d2f06a658bc129d139f62598e798a6a4dca469c58911a539c672c8b4c81a3101406884829c4b14047124e6b8c962b3a733cec50092422a72ec04910c536d60b494bc818336d40608022932b1c3c11a89949c9b400c10890249c7319a439586629c5309b4135805111a938969d8929d1b59029630c80a49c3f2cfc8848b689c2f050409c80229c2709ac136821b23a5384676e8dea9c1f0ef43188637106a2114706c65f2761380e46a826c9be30a9c1e542c5858a1714103492f866224ba6f5c2b9065536d66da80229bd3116402f4de7898e12026eec6fb0e020bca6ecc00128e936fe1d183a92c8536f609e818711aa02a26dcccbb221234da45ec8bd0ad1168e2d18eca9b6f100cb374db591aa47526d9c51d2b2d369615f83209b3f12e433e4d9b804212ec95a4d89870258326bfc657245933fe20f844a98a31a848d092c4987b1a64a69829c973b0284abf48f58452194c47a4b998a5a2e32084c1090531296615f8022869f12dc1a74a558d320c22528d1f30cae0eec39d92e90e661ae40d84a4b9a6257c46744a4787664c82521c3190cf6537a409c5d910252426a35887890974334968464d90e61764b0887270cda17d4308864d1096242441d496b874625aa4bac3a112e9204e40991f8947f15dcb178a398e864cfa3acc759103d28ce2bd8d24945f166c515d11122b9287e3c590d2942b2bdcaf68af8941f15ec5c14a0d8b065372501c3a3073e34224fec5d910ab1a1c42a881c90931c448a3482387462e3a35bc66d0d6e208c40e48139092204a3a6c2751bed0026004874c8eab00243aa41e580120792006c00900191d6e004875a90270024409481f8012207a41dc009107516de00485b6903b002440e475980121d623a8c0090ea127de11b85c893df0e8459a49e783e2277e6fd89d981ee08aa4eac5430e19273e1c882a0939318e433449c58772059c31c8395046a49ec93793cf112203440d694152105270e31c80d3260d1826224860927791c5686a867f0e29) (q (ReplayFast.packedGroup 6 0x9e414180411dc524de29d948f072a2e6c20e81b11dc2198c013863f0c361c9c136893710ed2e6e25988010b164bac2888137027a0f540208f4a850f000c5cd8c6b1a362b34690857b071a549c2968599196220ac41688730f621e2c86a92d902e64864921871b1a46044c08886830d020f7c8278ce5182a0e9411880ad049e18940f2828909220a1a5cdc591093e2b3c694874f2a4e305c659904f0e962e6a714c52d22992e6e6368d2b075225344cf914c8d6f486c60f415f8c46189c35b400382be2e6c71480032cce2cea714cb9b00062cb26fad2430cda02ce90c8ba1016602bc31186270eb12e6e5cd83a11bea000c71496070c9615f42cd88370ece594c5a294110afa166c41b87671bbe29aa714cb9b1bea057c0018e289c8f29fc54a8ac9157651240df833d05720e54a484e2987422e0446d8b2724b60594064839928222d3425985350ae6594c45081830fca188408781190fb609b41358b971c52166c1b3867f0aee136476285ef0d923bb24dbc82b10e626da6facb9b2cce2e6c0af80030742391c5ca4b9b8006057c9a9859b105621cc5b589b7a5b22d8a45bc8370ece45d20afc15f000622dc59883a10702382c5bf873b16f245842bd8b9b16a522de0af8003116e26dc39d8b3322c215ec45189c1165526de1c08589167214b4705859d073e20ac4168b2b222e43548b094470daa3c5c8ae87190c7e194c327865f166612cc15c8b130cfe15ec22a8d9f092a009c20581cd0be2144426892d4916f057c00189b7114f1cec45b88a70c9e3aaa4dbc3a10702382c4db87650b3536c6049844e9b1308dc11c845c82bf16240018d8922c2511c36a815e9b5703ec06481a082bf18fc5e9859b105e1e1441690d51056445c2c4859116c22d8c517845509322c6424a80d708161cec70f8b69072a14b40d080c901f6020c969815e9b13000c5e9859b105a2d845178b1906ae194c3278eab1b110d5e1ab8d89a1aa387c5e58a5714c92f2e1ca956d1796287a5edca6517b3493c59f4bd38af62d8a5e5c1bf068d2e6e6fa8a2895032bfc622874f1acd25be60f8ad70e9e348a4a1cf45202e09ec82247d3a436007c9628c1e8467486c9278bfc803f58cc55e40038006007c11987d319160e8c2be83810b36382c41b8c890ece594c5148c4d125e31723e9c3a10fa6356c6c4857d07020a9c152859b1c162f2c614882d106e356486a87672b225124b2986210cfe37b466347d38af61f4c2cd882b106e21cc3b392d91f8230c23e9c57b0742166c415882d106e21cc3b392d91be2594c5e98ccf032206fcab68aea8467007c0018233190615ec2cd88370ece28a42cbc3df18b908ce00f80030466165c61482a51002250a2cbc3a10af60e0470583a122b60a944008c2e8467007c0018191206a0e84119857b15c639fc8158cc684670e844db859a803f000c0c884e512de007c1198ffd0af6228c41690d50b2e1d7e8ae8a808b2f15ec451882d21aa1e2c415911710e6115490d90c917f2252408896072b8e4d9439095910c8219cc236c7d3201108ce1c083a11c1608cc7b6846d15e62a341528d8888db0e848038e7f18722ffc6c495c7054e1a645cd85351dbd08ce1d083811c1615ec23688a322b620dc1528767188a28a429a8dab1825007e4b7875f003e15ec45188370ece08cc72c8aa8846715ec45188370ece20b486a878b1056115412184e502c60dfc86495ff249e043c08880af2b225124514880f0c4619bc3e98233056e1f446ef8c6718ae04fc9048db101ce165a3afc3a11fc21d7c57983811b1215f470582a70b362bc453c882d106e43543b395912892594c310867f1bda2aca3afc3a11cfe1d7c40f859b0b3a15f428e8cd7125e340c51496310ed61f7c3f180ab0c421e2c3d4943b21922f6ca2a8155054e3d9ca21475f87420dfc7058e7f1ae633546c4857d054e166c5ec875f10593f861d0857b08da228c416883721aa1d9c6f8965322e629fc55d83812b22512470586210cfe37b457f49e3872a287a4b7c96f13c63f847fecbf10e9e2a827f0c57b114620ac4168837222e1e2c3b38ffd13ae486c5148bea93c70e041d089e31c1620047b6cc370e9e2bc24f1c3a10af65984451496fa06a25bc4f18aa107be3a1473f902b189d278e40083a113c62bc4723c3811c1714b4ae149e3874240d41bf8e7f22ea1f943ed859d0a5a40ac66a496f8af6228c41591171ffa20dc3b3882d0f1625bc4eb924f206a0fb48158c4693af28a454c496f8af6228c492c8370ece20c61d095d2803f2a84649857d003e166a40fc83706fe4e322dfc5bf106d08661be94528007064400186e5043231b44f18acf100234ac2be83a9229e382c2cd86430c8e20b43c590d5249e490c5d085d90cda21522cbd0d517421884ab68041072a072c7014219800608642bd84e518d625dc54d845502c6200463a88a3105620b44399117101e1e2c86a87212926490c5d081110cde176431184718fa6207a10cc003043211c428e84b326e633944008d230c962742238c57b0b2e20ac4398801203d086637284e5043211c4230c4550af6228c415882d10e61e2c86a92d915ae058c5d092432926493c40786270cde044423044718a3a11542bd858b0d82249431f88a31056445c24a840b2479086622a857b0b1613942cb882b10e6445c10c84b30a6a1e6c56b84550dca) (ReplayFast.packedGroup 6 0x40562ce882d21aa065478a500b9c4a000c52d8ffd032a296c8b0859d105a435441588731e2a4b647924e25800638947f6c1951e59389671280030e863fb48029009832a2cea802c19520072cac4a08b389ffb167441690d5032a3c5a7f6c0030332000c7128f9d1efe3f860ca838f0b3a20b43c5874314e631441ec8a1e9eff167441690d50e863dfc0ca910916993e762ce882b10e64b647a0c19516aa25045c34e25800606547128f2d8a5a14ac5ba4e25800606647124f25968a44245c34e9f9ae6442466b4e259c4a1674416878b105621cc00181950e863c941c7832d1d3e3a16196838f1d09328e96c878b19453c962ce882d21aa06543a18f151dc706542ce882b10e64b647714d39871a34e2771cb45110e29aa5cdc325064e0db415f82c103f207dc5cd4ee194ba2c545248b249d3f314450f8a729d0b1e2c0ca92d91947328c50f8a6a9c4b000c0ca819900060f642ce882d21aa000c52f8f17071e226a5cdc1b12005254686a8c9f155245748848bf9143e315a13ecb9b12a23cb413e8f248c3b187422e4dd98c0e4f9a6ddc6950246538a6a3d2430e3234e61c38a60998f023c07d4cbd9532486c5f54ca3963e486c5354c8b94be221c5944c8394e6221c5a64c799592486c6094c778246008a289c5130a2131761d48fed0ccd3146593921b14e530a62968b38984314cc857461d8c3a0dda5dfc57b11452e6e821901504f63d02584d03520150b1600782c495c70e9c628401d8bd20072502c3d914092b663a18f9c94ab18dc77045038a063892167c385059d286e1748dd891eb170c47a49d58e8a27524a2c36d128925561d58954926f0e9c49b472f8c061cba4bec2351bf5098610f8260918b0ecc46245f9876617e249cc38d1d3d0dae1b5907e910b0dfc4424937826236ea1b4c369161120ee56c82c91a811a961d0839f18b919165bf8a6905922e022d8c3a11661165eb298a291945122e1d08b3885070e841d18b3a825b0df401440038916000c5bc85970916000c0968d390a560a0c64183a11002598c6ad45978916000c5bc848b00060a0c6ac812d1a7214ac64183a107025a2c93283c71ab61f743ef83df0f621f243c590d519ea4424a248cc70bb21a040c8904f15c630a4b18949304620a9431280ad016204440f293330512035c31f8dad2762049c52a40038916000c09682830942165c5b68c770742162c4008d4125b21ad443f8c210ece594c6f88cbd177e12cc29a892f067a24e22cbc283091604b400184a118ee0e842bd8d531a7d122e1418003094604b424f8c7909162dbc24f84a31002351c2cb851d096606449b98adb19e2284c27a459787020e842d8448b8506000c251812d093e31e41d0926508d258c4245819115b504b62cb812d16f20a0c09685970d4a15ec598864510130e0437046a58af62dfc59886478742354a322c597025a229c5c045978b2e0a0c09680030a76127c59983a1070219145c4857d1dc629aca088b450b5f16bc45046458d821cec38191610cfe1d745aa459780060a0c096848a894f54c4ac8448b893e2ccc5c383a111b60e0458f9265078e11a43ef963121aa29ac88480c927562d1215ac37d1ecd04b67428283000604b429d842b10023d1415a8c831436356c1c0857d094e2024259937319ea28a43ae94dd24ca1f742ec86470c8621cc41d86ab2c210ad640081910af60e0415a8a9f0dc22baa15ac57b1e8a13940b18e7f0b2e25f46458c4d126e24bc5f78c5d14521d74b18926529ba29043ee87df0bb20924312848b0c8a04443e887d5056a11c22cbc57b1e8a39fc2cb86e1199d165e349853b09664dcc0b18f45078e2214b1892650fba1f7c2ec80ab0c4221cc3d8878b25b2432467e810f0226044426f84010b2e30c411882a5015a18943e882b51fc1165e29d839517363d2c136841f146e2352096ce85050604b47a283810b2e35646ad857d1ecd165e1c08f450af63d9c64486e11acd04b6742842b0506000c2cb8d591906286c1d0838124ca0f1c3ee87df07be1f243c590d519ea512488486810d06331c0c88ae32c6243240898111209e129c6148809015a189441d875103ca1a9409683088b2f3a14141800303223ff41d0839f0b2d3ff62bd8ffd1aa62ba27fec57b02c60dfc73f8f67199a0f7c8278cfb185e4994b1886290c4a02c40568c8922ea1f7411882a50f621f4415a82b31fc30794999849105113d9e29680289e8b0e841d18c8a9ddb0e84748c37f00513a1600182831d0a064424f88011d223bb457983811deb15f44fc4eed893e20047488ee29d0b0644001849f05063a147488ee315e200d45794e85893e3a145788aa111b614b41d08a8d24ca40d4234853307be40ac1a18ef49d0b127c77183df1d093b8eb1884690ed53aae50987de9a370dfc50983a12525211e5798e7f19ad0a0e00182830a2f145c68d84a11a1d145e251849f1a210a0e001828316c2127c5b14287871a211c41642838322000c14388010a760a0c6358d1b159a348c2bd8163071a0ea432592d910ee21ec3c590d50f66493c0b9921924861c6c2598cb1022604442ec9373126e339460a8231015a093c31287bd05120ad40f242838a7620042c5849f18da2b3c6958163071a1d3c2be83a9182e12cc9b98ce7126e32cc92782b10f121e4c3e894170a2e21cc4388699083e446c3939457146e))) (q (ReplayFast.packedGroup 6 0x59628a4c89d0b2a2da429691158006234c9a98598913b227441b8767105a4354870800311a6033c72c89429ca70e8c5ca425d9aa62c92067c3b302ca0e6411a80c9129643ec87480cf04b922768708595000620b486a911505bf0ecc0b2915d16320e6411a889d05be252c42481b11ca6464a88ac82d21aa44548a3d15d1631450608f91238232447607280e9004544561d98165046a22744a5825d0572387a889c337222307c4883c0930455033e0678a5981ca03a452c404d80020132881d15d183d43f647994dca1e32274877c6212b2143a61d98165073208d4064889d10923bc44bf50e783622272872c3b3053a4d840fd805ea1c3165492d50d9866249ca869cc170e9e2b3a542d15d150943364168837219a1d9c74d95d2a19f4d4c4518b62a19b1e2c532942717b542a63c58ad7249e44041ca8cba949333b455e8a491941427e8ae8ff8a13729ac3a78b1e8d6f1adc56b459583321652841cb250eca4d1a83fc78b20a941ee927921b18054156927921b1629164e1c68592a013493c90d8c04933f493c65645958b2a000c3f49009133e29cc52e857d145e127c535499f8e8e273c5398a6b14c6127c4cf89d0a013078c3f4874f1d0a2c9c58a857d249e1e2c41688a3163d3a163a38391139e440443b882d13671fb44518b8916aa0e9c4d945958006165451cc5891471165600190090a5a3a142ca49418bea37d22cac52d128216542be90518b3220b486a900ba2ba29724a0c74f2a4e2c541c78b2712822c7c2be82b9065a58044514e8587223a1441690d5220244245398a6126ba01dc1968a62a013000c8048a8120163db2742c5990b3a15f4742504f94d6549c5a2500b8afa127c5178b24a0131d941c8900911462e1a804c82d220229c2802c3a503be56ca801c52b15c13ffe1518ffe92832c7c5928ff9162e127c4a0459595e6267454a45298a5216527fec75b0fe53f862bd8c389e8306545384257a43602d412b4f03871618ac90d80b50f121e3ca8687d10f5e4b0a614c53b18513a7e04782269c9f127c74f4d59a3ee4abc26d4ab1a2122ac2614c6c9185131768f18a68989b54c45d045d7871e066419682b9096345bc53440038962000c2eb8f408e2b31349278a9e8baf000c25887151e06000c0ca87151ab208c41c5800309622de42bd8b810b120ec40cc87431c9e2b6462e87350c7e175c34c8b7f14d22d4c2968163074a1664994882b105a1a043d887d10f164354159963d0e3602b40588625049e07941444f43a1aa54c438d4d598962000c6ac8f41832a2cc2781c7e9032a2e026acc003032a1c5400184b117022c742c4874320a2393a38ac003032a1c5267acd5905fa33d238ac3a90afa1c7c00184b11e061d1c7a0853b0cce19a4779863f0c421b1439387030e2a21da7a0c3a916f22db432584a1229d3c0e1d48b7916fe192c7144c29866a27a2258c003185212c424f874f032a06645354ca390e626ca614c003185212c424f8195166530a6258800318520654651849f0fd22e22651c003032a0ea400184b1185206642be80030e8e12c424f8a6b14263d0c3334c5d8e864582614c1951852127c58f4c29985206540cc8c5d19463a1624f84a314d62e245b785891c9e549c56c8a551689328e24f8af1142620b43b2859898530664614819518bb127c7704c298afa127c2cc882d142606542be8599105a4354415887315e24b148848a631d0a2982610c52d15252fde8ae8bf69287457459349058b361fb62bd857d171112c600184b10fda24143f49008920b24140ca8c28920b1fb42ce882d032a435459d8f1722ba16240cc8e4f15b22c4c52f81cd2ad91fb62be859b105a43543f68195185245743a3900b0cce241459547ed8afa166c41690031ffa40141c78195065a0ae40cc916f14bd12c60018ca312861fa429d87470cd231743108199032a29cca1480b517422c9c43787ed0fb612c24a1c003194630847a081951fc214747bf84b30b120ec43a18e4f15b23c0c1ff894301ee11427f0c3ab032a3dfc2c48743209d3dfe2968b949e830ea48a7864b032a3b862968b869843000c0cc800319463d047708fe118413b862ce882d21aa3dfc333819519063b84828d01f15b1413e36a87349e831674415887300064b648278f410005413e0cc81950b3a20ac43992d9105a1e2c7428ee29c4b0f648124ca3800638946519051105a413c2ce5051a006413e0ca90158a562cba805c195139e2c4a801c199032a1e2c52f921b19162c4c7cec38f0676287a651c0031c4a328c3f48f9d032a3fb62958b769f3b0ea48a7864b032a3e162958b6e9dc72d149278a6a9947167441680031c4a1fa43a38ee3071e373419d819506ca0664651916f14e5328e2ce882b10e6328c4164ee383321fa47718195190538960018fed1c4a000c2ce882d0f16402c7c28ffd032a066452f90032436486459d8b13015616248aa904315b13e16805859d105e1d8441690d51c4a000c7ce9015071e06547c2858907624554a4f873515b20ce434c9229201e410c8ae95c11649410e31b93c2a01f03d44a14f858b3a20b486a8b5d172a45745938f85033229ca7c2d0d50f162e84a499219248655b408886210c46189c01b846b015e1a0489981bf03ca3e1480750159f3a167441690d5202a16248aa819915b2407c0ca8ee1a2ba3b8280fc6370cd1) (q (ReplayFast.packedGroup 6 0x60c87280e900bd145e0e481910136109c28b800318162e0433986570bad19ce1cf8b528baf198c31092648a2f109c04d800311a60e045c08c1d01362dfa213c1c90bae026c0c88b6083a3493c65841c9800607246bf809b0bae19cc075920903a2348c5758cfd07020e7ca299265110a39fc3ef86210cfe333c3c58535291e43246ad810f0af6137c014852b1a820ffc44741d18afa27ec0e8424787463bd20e8c57d077203aca56813d026e48245668ce5074e14d42138c151076166c28b82471962523c0e886c50a1e5824224809307fe262c96441d1a91e1a4c29a84b3077203aca56813d2412162c76f85110e063714964841d11f608ec4c5865f116207449e54247871a058c92782b10f121e4ca8c87d110e2091c5d0483b8a6a12cc075920919ca0e9c1dc94ad0b1620ac41688730f161c9c392924f0c7e1a6465888fb1dbe3712213cce5074e15f411a912100824b2431f90eb0e4e32c421388768c8315ec7b341c98006026c2eb86410ce60ee407581c9241252b46918aeb1d5a33f4093839f07da58c43f080ab0f0a561c07d46418006026c2eb86410ce603ac904857d0e3e16443a5883b0b3214b46178ae91a420e241d190fd24c920ee41b8767107614b49ae8ce51bbe2afa41dc8370ece20b43c595c51bbe2ba2322c64516c119064b9871f0006026c2eb8673077203ac90494ad19ea04dc09e84a10c82343c41d8d3e92e7000c11a85d7013619cc0758a31241218fcb0389d119c919ce92d85d7833206540018a3901362e040ca80030bae25cc3a38c1103c6026c5bc84a10afa22745b68b530f1214ec3338357074e21cc3394c118bae25cc04d8b79094230a45b645d7832a026c2eb800314722e022ebc1950136175c605cb7f05fa2d4a2ebc57d1816175c2cc852d16fd302e2be884692e706644b980030136078c51c8195170215f42cd8c07905a1e2c44e4ab1994a493c55f489d913a29a24e0cae9249e33324b9c1950332026c0018a39170225cc5bf8fe916a525ce2be859b105a43543c589730baf175c4164973913a2ac4574489da49e2d0a423cb4318ba2dfa339c63f0ca21ca42e7958e8c8308d40208cf1259116fe54683ed18150ad661b8a93182215ec2df88a28137026c15a80030393162c4fa86d10d96195c4698a3910020ee4075829d146236b49b0912b06da0d7c4c581870392023c11683430246576a2cbc4ab101d128e0e2822c820715ec2be8d2a8137190424f84a30206000c15a80eb241206540c883b9295a04dc09e809b0b2e11b41c086730066552a339c57d056a000c1c083b901d652b4093920918165374b47863f0a3a23ec9b081dd116226e45ff8ea1184519060818003056a03ac904819503220ee4a568137027a165c1c0966708da15ec451968d113911b66228c388207000c15a80eb241206540c883b9295a04dc09e85970206127c869410380060ad40759209032a06441dc94ad026e04f42cb84e512de434c2be8455114628bc415882d12a6301c5438873222e1e2c86a936513a20e9c1c687250e42524c38d86730c82040c236459781d60ee411a912100824b2431f90eb12e6211c2be83a32c0e1c9c251887f01f61d9c0498596908f39c41cf88470af627044514e719592340c656857b100a228a4b9c23521d6304c4b9851719e3024c07d4c13a15234ac524c82d177d25ce2be89d10b362af44028ca081370ad400183b901d652b409e813703224824524809b093e25cc1c08c131eda3074622c74f15e530762be83a31ecd304e61c857d07463d9c61b4973893e128c07583b9046a010414c92c901f6024c3a98cf112e62b6a04dc1950b221d2c0c88c1d0702026c6098a810a5a382c2ce839f105a1e2c63c4c138afa28ba04dc09b188a304c1cf8e0a813715f41d1859b1c1620dc04d8c10983b065407583b9046a010496490eb068641a2524c2b5000606440ca80eb2412292460e874f1fd529261dc80eb295a04f409b8191032a48245248c1d893e3f92524ca49183e30747f48c06949303ac1dc8235224201049648fe50c7e43ac2bd88a3149220b44e890a8823f047c89190e49ab31954a6a49dd964a442458a49058766462a44eca2f18250d5e32a8666856b4384001889d06ae0ad448285891afe27d436586d121ce277424f8b552b7e2c7a4eec59d0b3614b43b249059d36241424f8b891cde14b45c3911313ba49925e9c399046a0324778494b846a252a15ac357113a438400182b5106e1d9c5e9849f14522d525e9cd7f0fda20dc3b38bd3145228bc58b4bd3905a435487842b5906e1d9c41690d5056a16244fa86cb0da2439c84f8a29160f2c5c4ce8b54856b0ad424f8b55170e2e24770935c856b20b486a8b070fda3a6c84f8d59056a420a583c8370ece3a6cb2980c9275639c22cacdd71d8a366c0a14357960e0d5c2ca80031afe433a583c3570b2a4384001882d21aa457458c8399019243ec310871b070e504459f43578006165444e835716d214b45e9859886af2d3c5b4882b10e64b145b5882d21aa195c1ab9146913b4384001889d160e3fe446980cf120a127c5c483a322272c7c315941111422d127fcc89d0006234c7fc849f17123b847374ff98b3a166c2be8f7e9ab33fe4b458b26960f452444e90e10b2a000c0679115163214742958b5f222612cc2b99411160e35645b18b3f093e) (ReplayFast.packedGroup 6 0x4d642ca834b09323e2c291882b105a21cc3c582330d6e43dc00f833105721e2c90d911710e6058c1c681750f6e284c8b7846306be203c518863f182e3c2427684948933306490d878b105a228c692434b8b2a03ac1dc816726b208d48908c130c7e12647c58523105620b48a68873222e1e2c1a58f09249e05cc356811111fa43543c5899b196637d450984550822125224cc9eb1a4a164c22a849f114621cc88b8721092a12644168f0900ce1e2c86a8df50222524a2cac59510763e2c416878b2bcd20ee3a78c188b2b2d947c5882d0b2a4332187c19503c63a1418787d31f150c3eb17874703c60c3c3e9859b142621dc4d947d3a0fe20b2187d62f061e228c3a78c3288c3127c7714287810a000c143846126b256ec56b8ad115aa29942cc83b901d620ac416887321aa209431f91212c7111860ca8a732c5e1184536852320a11186536852314e24d74531891311722982143c08500060a1c0b383b901d611849ac95bb0b3220b43c5924f0fa61adc65d823511fa44823e9d3592b761664416878b2436493c4178761105621cc07583b902ce20ec4b795c504661f4c34f92f5104a0ae41a5863f02e605d4518934f021e02ac1af86e90cfe0bdc33195e301f525be11a91210c7e209465c88fda4f60e5441ed3cf035920ee6978cb518324d7493d8395046a44846748849035911860ca8287810a16440d082871f1620ec41690d508c2250a41dcf8b105a1e2c90d882b10e643dc2308b17144a4152359c38f130111861c89100850f000c5c780032c5e0a1c48d852d0b3220b43c5876c850f0a1c5c6852d26ba2d5a143c3912c5e244c14388a3209e35aa143d101105902160018287010a11840ca8ad715a22a6c2918517875239ac8a6446194ca109eb178a6d0a461664415882d10e6435453990f714c645744e78a5c810b000c143851702c6109c230883b0af23e2c291882b105a20bc3e4878b21aa1e14927819518ea27fc67786b7197604c41c6921929261c6cab681bf0222118c5de880f03be12b40ae8309010a1acc059446180060a1c28b842708c23e2c415887321ee065462c92d919cd1186001828708c2145a213c195084e34c47c5838d12de20b43c590d5249e524c38c8cbb021e19fc19888fc884f065437284611f16148c415882d10e61e2c86a924f2436109c1c6895317da1edc38c964f0c46189c324c6a90c031ab442a4427832a18042138c488c03065496c8427196511860ca86e518de11846924517ac5e145c5c78f8b105a1e2c86a924f12862dac7ce8b4c8a2f145c7c5882b105a21cc3c590f7249e486c2ca8b3d162e3e745a745958f16486c2ca8b19084e2f6a2cac747139e296c82a45178a2e2d943a38b57166a164c1d28ca28a2f1644187859b0b3214740d08747066a284c43b870b0d321c941d48b34861f20b43c5924f24360c3c60c8cb5084f0cc44f1430f939e2c82143c003061e0a1c21386010a5a19243624427ac5e29c42968599105621cc539935d153251dc561428780060c3c2138517050e14b4324888f0a4220ac41688730f1606543e942878a2e0a1c5404427884e165429686491076148441690d5032a2f2c6dc483b832a34c2324c57d26ba166441588730c9251dc0ca8c588c93065467445958b2a0a1e2be82870b3620ac439864921ee06546764649832a34ba213c6dd028e58bc2138b950a5a478c2cc882d171e2d745a68b6b02621a9c1ca8a1f07b23ed2213c4270a5a4d742cc882b10e62d5ca3b8b2a884f2e347c5882b10e643dc5ad430f80060c3c41d8649084d20ee28b883b107a223c290882d0f16065435b488f8e9e30fa41ec52d0afa478c2cc882b105a21cc3c5921b107a51dc5f48a2517d920f60ca8c189077246c7c5882d0f1641ec51295c48a2f58bc28b8a810a5a1664416878b18a1145e28b852d0b3220ac41688730f16486c3b6947716251db690d8b208a2f246c7c5882d0f16486c592430f80060c3c28b86498c921b160ca8ad68c9315f4300852d0b3220ac439819515a251dc54d4601832a2b5228bc3b502ce058c28b85950a5a0654698935913fe31d429088b9071a164c4168cbb0f164354ab682b9072a287c90c94930e361c6400081bf03960ddc171811108c61a045de82371fde17242558f5b1a56016405986a3081e078432486008bf315e42bd8d6c8b2b065469b45178b2215f428b852d0b3220ac416887321aa16541a583a9032a1d2c637871b11e620922cac57d0a5a166441588731c524bd40ca876d1a49145e2be82870b36145c416834b07521e2c86a817318e6493c921810f13c23152143c1952b760a1a28bd14f032a31cc3258d28861f000c187842794e629b452f83cf94e2149c34f964e861f000cb17830f172a3dfc5b591e30b320e445a683cf10590c3e18785991f162e62187c82b105a21cc3c590d5249e109c28b9477165a0c3c78b451796ca0c3c5a3442796d20c3c5a543cf865a287a143c2870b310c3e19689e283932ce43258b8682831f741f094ba8007145c0e48003032205049168659061e1b042c4870f02ca15cc29a8594861f1b049168589096615cc29a8dd7079e144476284d9246e0ffc384830f1079050604d81c903222e045008426823b1b241d98165072e0cc42fc82b9291e43640a0917f004e04e41e894b5023a008c178823b1435175e11d835f0ae6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11822d7c5790a461664416878b17b511862bc85230b3220b43c584610af2148c2cc882d0f16208c1c885790b3220b43a194a321aa1e2c69c871b117229842d78174904729c49278b4a8b5f55b405584edaa3628ea236c303141e1664451890d1a4a0fbe1c888a8860720b43c582de82bf2b449278cb4825b15cc0c183ef09c100ce1419652803f04b40af801f000600cc181846d0af2148c2cc88370ece064410ccb2704322d72236c191171d0d3629180288607295c18181911d350c0e18185790a4600a41bd84ec860733741a68302806704b40af801f000611b401985af187e0d341be819110463d9c8c08d788067000c00f815f025a11b401985af8af2148c2cc882d21aa06444a1403388da30fc66e80330322208a019c0332ca511b623685790a46166441b87670b5e07dc0c880cf167637c458845af819e11b42bc85230b3220dc3b384ed2ca6064414144ed83222d32236c0c9069a11b418193ab19b907de064832f037e43ac44c8237022e022c0fb930a88db25ac41180eb21d10d360c8962e8607594c3f287db114635b2096c15f003e000c181834d08da2be45648a950af2148c1cf812c88db0dfc2368f8b105a20dc3c5876728a631e2236ca0323e230fa1a6c003003e057c181834d0af2148c2cc882d21aa11b48ae8a9488db057c00f800306060d3400f837f0af2148c2cc882d0f1605d405590c9021e057c90d83c12012058c4158c5121aa445c2c88a1328921c6c33f846308d63fbc2ce8bf908da0cc407682f523ee4162236c74b147611b48fb832f20d111b607582b9076a0bdc17a835f14620a6431f846d06260c4424a84ed09de3ed22cec5790a4622da1a6c88f15f10c0e4a885af0b3a15e42918599105620dc3e4876706060d345398aa9159208d41dc80eb073e04c414c945303ba4c9a1a6c37f0b3220b41ca80292202319a181c5790a46166441b876710561f241d08df1116e0d341bf8ac914fe04c4181881b03ba507457f48b7916e16622cec5af072a2be45018d0906fe514cb1887df0156435438d859d0c4243ec64c459d86fe514c3ef878b2192043c3f287db0fc61ea486a875d14261c6c33f8e0b0b3a18846bc81551bda4b545f081b5054e510a2d7c5af0af2148c2cc882d0f1626dc1cf899f159116be50185ae92a326ec4e885790a4616644f5882d21aa0ae44a88a73155229141c0871b0c4222424a8c37f0af2148c2cc882d0f1605d405589eb05720e544fb893512a20cc48b74935872a08d449a8a4492a30e542bc85230b3220b44f588370ece27dc1bf878b02ea02acb2583c7073a4324088810f02c620bc3b090d51326254464f94490e3655b43408463039626847f78237095617247ad805901661a8cae049f7a2022cea4f5c2fb0b3220dc3b38df1074220b486a82c704863a4472389e19aa62bfa4e8c2b915f22e3c4e88c99148a03ac5e649d193a2127c6b649d187420dfc15c83951c1635e4198869322de48cc3ef8df117c126ee4f085790a46166441689eb1376127c5098af2937727442bc85230b3220b43c589f7190615e42918599106e1d9c1d98235105e1e14415911701d6058414c863f0c0e07ec88f89bb15762bccb298455092a0d4c7f7840d09de2b840ae85410106113a4ddc5790a46166441690d50f1620ac88b8163249e43244dd8cd70222115424a8fef13f7104420784ad016527ae4e889e10af2148c2cc882d0f1627dc86a83c10b221d2c78a80eb12fa2eac72789ea93ef315c9278aa893d7082c1a4906893c3337457c924f0f1620b45df8d6c93a30e842d785790a4626de2cc88370ece594c8b98aba8b5f337473f8af882bf007c2d7815e93670db41af82f293371d5c40e415f82be266a4d6cc0d07da2a3a4cdc01f000615f472c87df0fca43543ed88a3010926065f9874f1545218646d8a8e8c9b27dc430415f82be007c00185af0afa260472c87dd0fbe1f943ed859b1146295c1d1857d10e61c9c31f90d524ca5124509864d02c22a8a4c0c3a30afa39643ee87df0fca21cc3ed96110e4e39bc2cd863f14ae147434c80351302266c5098edf14f5266e1d182a7178e3c324bdca291a0e25ec5d8498194262bda4b9d0d505720e544b981bf065e0bc433f944892e70e545ef8a7b0662287a4b7c1911571057e00f800302be16be291968a82bf057c24f8cd1074615f41bd85ae859b0d54166415f874615f4ae3859b2c0e17d4416883721aa1d9caaf89ad0702354c514871b02be1c6249fc3a30b5d03b619b81f11b8203b46fd893f2a7d24865178b1291fb07c461e95aa8d6f1d443bf4595a9862482187c63f11f50b7e536924f168d0a1eaf8869f19d902168ae8c32803f000c00f8085061e06649ac85950a461664415882d10e643540c88199050e440c0cc90f705be2d3a143c199050d16560cc859383222d9224cc49f1a490c3e00f8003033206441874427a2ba305a187d35916d62d942918599136e2cb2042c01f0322000c00f808503324d64add859916ca0c3c00195bb0697166441690d5228d0c3e4158873050f033cb1b4085803e0644001808526b256ec2cc882b10e62dac5b28b2d28ee2da2042c199003f000c0428287003e0c3c9ac8ad715a229942918599105620b486a9639222e21cc07583b922422b3c31f8455093e1c9c784849506a613b4407430f80060654213401f861e) (ReplayFast.packedGroup 6 0x57c2c68461105a20dc3c58767243611b44d6415f8e9e2c8202dc1c1015e0e0400f80030932057c2bc85230b3220b441b90d50ece514c16b805b0ebe0d2c542405b815e0704001801f0932057c16b83810a4615e42cc88370ece514c416878b24364324088805b056a15e42cc88370ece20b43c5921b105e1d8486a882b102a16344fa834b0d3216fc4a786e901d61a046d680b3024e13ea1a5c58d06950ad62c682b5069703ac32b89f50b5e36b202dc5230af21664416878b2192044490d8163105e1e1486a882b102a445c5fb8bf112921154a2487d50d020d2c059815d1d0213ec02d86a31be9057e2c6815f0af6228c416883721aa1d9c2ca898101d636b48ae89ad0cae27d42d7c29d269e44aa2cac381074221847b3891a87df0ef40b3870f07dd164e3298026884f27ec24a41c18006007c05781c1084e15e405785230b32007c39d84ef905a129e86a84a6895b0e84b294499860602ba213c427003e000c05781c10b5e195c1dd8235053e035c24c8a711172084453044998af2148c2cc882d21aa5644a24878b2202284c86495ff249e0e5408884631e4a2d2c47187690d0202ca213c003003e02bc0e085790a46166441690d5060620dc3b382d7084e275c4478f12884f15e42918599105a0f04ab68427101e2f2a213c5230af2058c2cc882d21aa56443c595ff08c63fbc25690c90222493c509882f0f0a20ac40a9117189e25c41a580b302ba13ec24a8e8100b62502181c3c124b50b5e2bc8523046724942cc41c184661cec16f849903820b5a16fc73b0cae2944a0f93d8846708cc2d782df093e2bb468d8c8c85bf0b7c2bd8d6b191a0e041d08e0a85bf166c41688370ece574c86a83a112ea2a8c2358856846708cc16bcbbf170508ce416878b0382084416f41c1906e1d9c514882d141e27bc59a8b571aa637c44b98302815f02bc00f800304660b5c0e081910af2148c2cc882d21aa45742bc85230b3220b486a878b1056205488b8953150e058c5d094932432284c23181111fde109c256834b01661ff427d40b38822103c059434b824e13bc6d680d71d01070660c819115a2070490d42d7846602bc001834b16c908ce0ca8233015e0b5c0cc801f00061d0c2918e23028e426c24f8fa902622c1a16bc0af00060664507815f114620b43c5876d14d908ce119819105ae02bc1198199069715e4291834a85af08cc0cc800316c908ce057800305ae06542c985790a461664416878b21aa08ccb1c459390762b4216bc0af00060b5c2bc85230b3220b486a87d3201513b619a89910d86507c303864f09f90b5e16b8461977e057a16bc7d314d9057e619874f15d9052e5df890d0b3102be0578a57029504b6255812c8297052c057815f05ad0fbe11a80eb0b2a36b216bc01f24b6000c2aa82d70af2148c2cc882f0f0a20b41ca897928060fbc09884ed093e11840ae808312cd11861a384611c9a0572276cbcb159d11865e58a7687df2f2c55e42d795a234942bd88a3105a2f2cab681cd05fd084638783bb282a08d41ca88cf25f203944498041274a372a0afc199032a007c00184ed02be148c2bc8599105e1e1400f83b1072a1d0ca4f83390406084409883ee8423000c0a385231f1a3e1c0ae821105ae3ea21f7cb2b0006051c29185790b3220b486a839514c62d54582849f174255b48078621039a072cb01826d14762354204808d1ddd057e00f800309da065400f800307620e543a1949f0672080c5ab8b3517062c3424f81df202d02be0a5801f00061184057815f032203242bc85230b3220bc3c283990ae6060c0879401169d057e2c980af82be0fbc05745af8cae0582057c15f0b5e02bc2aac73b0933407c17f40af8af2148c2cc882f0ec21e1441690d50f1620ac3e490010932328465c8c49026255a414286a717424864340815d0062044434183090c4602ba230c461003e000c276c23507220ec438786570e862a2c39b8733127a290c4ca44618332052c001801f08c2148c2bc8599105a1e2c0ca8ee3032a148c2bc8599105e1e1424f8c8b0e8620b486a878b10561f241d88d391a8e1c6c31086230c4e22a441185550406403c276826a915322e43408b3d14c204c43539569022648641848111015f02bc0f2446183320654507830311462e0a0a5c14b14ae11840a5801f24b6223e447880f837e203a447c70f072a4b8c11b83b70572059ca12888f05ee1a3434a8de304ea194c9d8488f8246046c2e489831b59203e387839525c608dc1db82b902ce50940e681cb04ea17249d88e111b5911ae1db83950572059ca12916f2ada0734172827512a111860a58e23003d0fbe29185790b3220b43c58d8301d62f6a0afc15f03831e2c5248d2482b703d46d6414b803e000c0e081990b260e6406483ef03221b0c2bc85230b3220bc3c2882b222e507c39d863f0296060c087815b16c6115424f849509e213bc743880e87df06442bc85230b3220b486a8e1e8383007c00183ef08c20fbc2c6846d07de06542bc85230b3220b486a878b09322ab486a878b1426490c5d0956d243219fc31080ab08d6223c0e181c111520d744a882750c9e198a4a8d3b12332250e3298f9a91530edc13682370472172413a8e131735223e1a4951b20b11266927900088c316340ca8ad1196a1184236c73b26451186add8499110d0fbe23685af07de)) (q (ReplayFast.packedGroup 6 0x3e2c41b8767105a1e2c41587b10176095c00f8a29159a524c0878e3d1c860bfc2aa863f18d650e460a900517690fbe00f805704ba0b747c588370ece0b7c41690d50f16148c2bc8ce5157e564405d805704ae007c0018e9107de0f2a16fcb6114522d4a16ec25d03a2015c12b801f000633dc5728d1d07022dec3ae94530cfe1f7c3c58173021e0b7428e852b09be34ec1ff82fe85bb33dc1c094530fca1f6c16e859884bb074405d8e6504ad074602b801f0006074420882df032211aa0e8c057003e000c208846108da3e2c41787610a4615e412e8d2103a22ba2236c01f00ae10440018257017611842358f8b105a43543c585230af2339455f8cfb2b223a4424f83ef8d4a3ad41f78c0888d715e45bf8b61070219cc7b3446199ee2b946af8d1d0a5a0e7c16e8e9088230654001801f00ae11847c5882f0ec22d4c5bf825d8d4e57020e8c39f1d2102ee05d81910176015c00f825d1f1620b441b878b0ece06540e88a2915610ad62f088d884bb000c00f8057017633dc5728cc9249e1e2c3ef8a2904b902ee05d80570006007c5bd8b4303322d8433985230af20dec01440bb803e000c2368b7a80af02ec0c88056814716e405140bb88220ad402b816504ae0e5c92c801f000659345bd8b6116fe0e042588657275603d414e934f03f6251405d83112c050ad612b801f000610445bd85230af20ad4361873b1bb62d0c5988b61070e22da208c19900ad0ad615a8b4285bb15ec6aa40a38ca6134a02bc01f04ae000c24c84a700ae2b34534857905222ba46a983a106962a7a02bc59504ae13bc001801f0932129c7c588370ece20bc3c2882d21aa1e2c2bc838d174211ac02b80a31ece127c1d08eb506962fba051c291185e3f041a58c8880af095c23590d517421e2c90c80ab2926043c291801f0006164460a824f04a2028c02b82dc881f103c208875885bb16740c280f72999015e14882dd1f8615142ce80e701c6061407b85d52c06015c4c140a388d643545d086210f164864055870f25c6167405186628b3b36b407d81272b0d1656001801f04ae12642538f8b105a1e2c9278cb1070213bc2bc829113823d9c1d0834b0e2913be24c925a896315e45b085b11ecd129e68e838116f635542bd82911abe3d9c1d0834b1909127e2968f3a89330654001801f08c2126419682b9071e3e2c258882c8933000c00f846108db301c7c54461832a2dea1f2c523074e1ac470c42df83222dea12bc01f05be2e040c8825685bf0b7c12b8191074615f400f800316f60d4e291816c85bf095c00f819103322d8215ac8b916fd095e12b801f00060e0415a8ae515d615e429183a300510ad61c082b50af23e2c41688370f1643543b395ff249e514c16f8b81199e33f4ac883531ace0b147a48c3086a7514c67e82b901563d9c1e58f45049e24d461842df8a460092162c69301090ad65118d610afa0e8c1648e83056a33dc514875d29ba1dac3ee85d90c2221ccb0886ab0d5e215215ac2c91abe3a0c664869307462dec0428c2b028221ccb088699056a14740f542b5874615f48ac8e6f0f6e20b43c58eb484af0ad47c5882d21aa1e2c4158873106e0b7c2918257003e0b14163819513b6348c56690f702c60e34a4992191742490c672810f022202ac2ec867f076a0cc414d808505ea0d7c60a82490c4a0c0c63580ed01d647dc14c84df0a821d4c07d43038752593c3ec86a90d5a266a162c2b51f1620b43c58257003e0b1216fc01f04ae0ad42c88f8b105620b443990d5032a348c3a58acd1a4220944798ba085af08ec01142c5832a07460e88acc856b095c00f800304bb065468e425784ae007c12e8f8b14d220ac41688730f1622745b08b81071e0a6c87b8b5285370cc444d425d84ae007c322825d18162e0212ec01f000658bc4238a6914b60ae47c5882d0b221acc3a542578006007c5bd4211a38625646ec89e483ef0454a5c41c1871a18ac1188256822f045c0c1414b8b9e04b62a08702815f061407d4085872a059c1da833105724c24a8282f1284a508c50d81a30c99016e349953a803f000c00f80af00b604b40a5819103821f7c3f290d50fb62efc7c58084838307042bc85231f1620b486a873b070228a48ae8b07163e1b0c24f8ddb22ea24820e0ca0f145207044708657093e507c5178c0c83830e044f783c68297016c0c8812d015e007c001873b0296129c3ef414b85be1cec4188b350af2148c2778598825b016c001812d0322052c2bc8523145616620afc0f50bad052e507814b0a5a26745c1414b87ca35aa096c14b00b602bc001901b03222c842bc8599105a1ffc86a89dd04ba2c7c1cb83532892115424f867f0faa0484096414b80b606440a580af00b6007c00185230af2166441690d50732059438782d703ee295c78b414b80b602bc00f80030322283c0af87e50fb6052a0afca0f07320594387815f038207de11a83bb12962f4c0678211132a195c97c829b119e0b140ec8677148607d40728023097a439a0e0c9ef1aa6325a0afc3a11be2594c0e08cdb02be25ea0e0c3a1141e354a0afcbdf03ee336a02dc1c1015e007c001838100b6057c15a85790a461664416883721aa1d9c805945305222a1215aca8f22ba21bc3ed846082bf016c0e080af003e000c0af83031f1620b43c58381106e1d9ca29859d1c861ceca308cbc82bf) (q (ReplayFast.packedGroup 6 0x5b2497c801032224bc554857d15320e7c4eb838102da1f7c28e852b21aa19364528a9c82b702bc0ad864c92eb1664725857b19191936326837f0b22250464b89670a461664416878b21aa05d486494492b2215c447cc0ab021e19fc3108485281623e2326c64d06fe25cc28d882d0f1643540ba80ab12b225d44ac8571076a564431093070d5204ec0c7497586fe146c416878b02ea02ac86a857101ce43bc2ea464d98ce0dfc32689738a3a148c295886918f52446b01811b0216487a144c7df105a2444144464dacc2146a144c3ed18bd056e057815b129e20046328c91073e15ec144816c82b702bc0ad892f193e0094144cbc11ee5056e057864d0a36056c326857b0b361284144851d18ce0dfc1e387df21aa207c4528c7e903f043c454464d98ce207a28dce6f0b3215ec649428998ce0dfc7fd90c882b7324462f83ed11461f7a057c0af0511037641a851a815f0e8406e80af02b60644326896b8af6354a326ce9d15d9056e1d083810c820644001896b0702253c1d08a8d158208c47e08d530eba49943ee85490cfe18844a587d12996140c157864d0da21b2c282815b0ff919362c6870f02ce44dc22c83bd2762466428d8653018e1ff2057c0dd0c9a015c1bf83a10c8202ba440d40b11f24512057c58d077a220431c817d019a1d64a1d880f015d22061bf83a11ece1b941d085910af230cc4429265054a58c433f8621110202aca059145021e23e2326c0dd000619348b286531bee1b2c4b8c17b0cd1193606e864d0da21cac365800311c305ec331464d81ba4ec432f80030b1a1c3c1d081672c6202ac2419137080a193246ccd6d0942353206ec6e5078216443a580dd1392095a06ec19107021b9406e88d9054a2a54610968a91b31b943af83a107921f7443988d925b227823afc57d0af62bca06ec3810742037415288e11ecd037637283c10b221d2c1d083c90fbe43543af857b11c2037447995908ebf0e847b342898ebe0a2249ec93505fd1d7e3af80570b1a0ef4066863902fa50ec3ac880f12d602be49e801b2816580c04a80ae92d70334815475f80ae25043af896b12ce06441d0838115262bdc1528e0692d71d7c1d0819107022bc4549857b054a456428e894a8ebf1d7c4b389531dd9259e2bc857b1ad5256609a960292a714744348d4a929f0ef49048f5513561b5409f8deb065e3b723afc37f02c616341de870f0742059c2b89137096611644a5851d1dda15ec61b82a50462050487688810fa219fc08782af09c210140c3875e929716343878167226e116422b84b31b6e20d44df8ec5146e2526091800a928b14ac6a2494185fe1cec49ac6350cd10a2602b8289019a0e541e085910c724b74983875906da0d9c11c823724c6197430186050c0e19a43a5851b0f7224d449ec98301f651b40c749358d2612dc08d8ddd243d146e45881870a3612ec4c14925ac06260a490c64b1b1924762a088a4851306441d083810512015c48e8a93152a2a34325914d0a56148c544898d151d24761d082a510a62bcc8768f0d0af6456433f86210a3a14ac9658ae08fcb0cf40e38f3081bb0e8415282311f8222043ee87df0f6204443c591bb2bfe026401b80dc85130e0402b828911c20e843f2816d0a3a21a4b1047e58742363432596630a3a14ac4348c2285133f043f287db07420a947c58853051235cc6bc857b178258748ac42899f821f943ed8f8b07420a94440810f11520e846b68693272215ec6a6852b22b10376144828b034e037248dceb52b21243601a8aa891db00d45fc48e38d3e3862470c57d1fc1214e46d885291b3354c57848b78d7a54d2383c51d0e0d22a634994c090a70e847e082a50fba1f948768f0d10e61f6c42948a38ae224e2429c5d90afa4b64b088e6f0b3619b4295868722f6214a1a9c579073e0d4a44ec0cd0c72360244dc7430cae38c2436c6d30d9a21860bd87fc90af0cdc33481b30e09211e39d883b8cae199a3dfc2b1074a1efa418c62b016a46f48ae466183aa1982411cfbf09124aaca4a47ff9fc6075472842178c42506a0f0c1e1042d1ff62419145080623b23fdc7d31d851f661ae87fa8fa70fbc21c843f1d6d01d603a913d13091ed602984088c4f2c8c3138b4881e30044078476d8122023401146458c8a36546ba42239d46088c7a881531d151da6a788d148ebf04344c1818e8eb303149db47378c06009a399cda7237d1ade007812481bb019435b80dc8e2b07e492042dd85ba1092374c0e526c11ace5738aef093a2b72356c2a9054a2e9a354c0c30ba91a968dc84828cef547c3924673993a34340ef8be48c9b11644df44998932009a322c5250a4e353a313c1b7161d17562418485080a116401145bf86ee0a3c195425584623f0450482548b631ed419545af86da0af44bf4595836e2eca0d5cc1b016a2b4a0d4c1a903561f42277c7570019134e315915d25ae21b2258c57f08aa127448e44a7828e3e3224cc3b303e20cdc0d1956688db15ac26e446b871a39ea137c7411cee09bc3344461a1fa1daa21ec2751ced0b7e16f842088230ae417b42d985b2542a1f7d085215a10f475f42df9caa0b76302912d053903c600780f084bb1a1444241f783ee493a0e8c5412265015e02b801f000609740e8819116f615e42918b610ce605b20e8c2dd04ba074402b801f1f1620dc3b382df07de) (ReplayFast.packedGroup 6 0xd6c96e45c5903e524a0dec795037916b6355885488cb0214594808508ca02bc02b838f0b8a2cec2be819914be15c42d6859d9f1616742cc45c58e8e0cec3f4964d166a2cac0a393fa8b5b20b414d8939166a0f94595459da02a2f0459a451b9b26015a232c085015e2ce40cc851b14be14b41c78b3b0afa0bf42cc84651655146e0cc8a5f0e8614b402b8591166615ec2cc8571105a1e2c86a85292926490c99684b3021e19fc3208ad88a070ce4a4f40af810a02ba06ec52d125e1662057c0571b26496a042c195010a03740578591189231b42bd851b18e614b402b8191153616644168529129e500c2814085832a03740578c4904ae16746378c7507ca31640c88a9b18de3e2c41690d5057216449218ba10cfe18842b889590a521aa41988085260a0d322cec58b09ca064454d816318ea15f44bb81670b220e342b88bc118da001c6349137094214ac229859b2cd21edc7f7882b105a17643378873222e1e2c49c872129261d2c08889c90f822fb4312881c81bb065406e41c38b8a547206ec0af01ba228c43e8941032222045568ecf113a18e40be80cd2aae070c2ce85ad2289228e00f8cb0910303740578bfd046221f4659857b0b1a0ef43878167238a250465c852d03222ab41cd81630b3a16641ef913710563284a0c82408b3b164465a859d1f1521f60ca80dd015e32ec12b83a9110238a465c914d0a4621f465a48818c9632ca43ec191155a32cc96c88a310ed214e1288bfa902f27c42449494902708946e095a8901314ac55746478a76205a290c5b524aa4ec206ec0dd015e1482320c40309c11486290849f00ae15964ac80c311d91486a01851b0322015c0ca85910a0656ec29085650b3b14a441645659f1628cc2cc45298ae21e2c86a94932432490c47c8ba089eb157c27a4521ab762b4456a8abd0a421a9c41787610dd5140e2b8858d0e1e059c89b894b08b2115c29985030a52004c00780c70246101435492470c6a1a3446588350ca6183a294c187124a36b228dc94100ad13de09886a709ed145e0e395de89eb15c447f84e0892b0a1c52543af959e128456540dd815e03740ca83ae87bb1a7c56343af84ae16441ee874b03222b542968ad70752272454383af11c62b421d7cacf25b221dc43e90d50fb659041d7867f29962b2a1eec3dd03222b44291851715ad0f7612b819115ae26345678acb060714ac70440dd81ba02bc18143af8af6128429442418aca0902181c057060606541d783a90c964b648a688770a3a148c295857110d224e468943af875e147429588691a310ebe2b8838d0af61664415882d222e1e2c86a893924321c6c48e8d310156188468c848509421034229942109290d3686a878b071a4864a49871b0156043c3108e628607015c0ca83030752192c714914d0a3a14ac4348d16860716440ca874b00ae15ec774838d0b3220b43c590d52432524c38d87190156043c310867f29fa0fe468c84a11392307c75a904481bb095c0578303069a06542be869301ba34941f283af19ce021460b40dd8ae224e44c6882d01ba34421d7c52301750e2686a891c869b02bc1818591032a1d2c1c683a91a52253471488f30f6d0c0e0ca8d2a851315f42cc882d21aa45340b1838d0f6e1c641ee881282b70ebc47340bb875208c41c481631c964534b2787b7105620b441b86430d6218a43e8878b07ba0c0c0808172815f02ec057815b03222a5a0adc0bb015e015c1bf815b18aa14b41648c57189e15ec0b68599073e20b44178571188e1e2c86a8785093e05d486495910156043c31084850b3a1aa42af818524a1056e02b8941017602bc02b8c5702b625cc012415b8ae224e45e0882d189614ac28d40bb82b60e8405780bb12d60d3205dc15b07420dfc320828902b60e8405780bb06fe163438781671ece0f1c2bc87df0ae233443c590d5226e4324a24845708b2043c33f911909371014201849a8513056c0578289069a15ec323428986fe056c1d0864102b602bc1648cd682b702bc05d828902b602bc4a0896e8513056c0578289074216444a0896719b6148c7c58b0b105a0a943c590d518064324a2480cd0c72043c33f88808513056c1d080af1782200466a8cc30af614ac748415b82b602bc144819115750a262be8288869b0644559428983222024559415b84ae02bc0ad837f07420a242bd84f5069a3372144c37f19ae3634429863f24c62ffa0adc0af0ae212cc0ad84f519c639e414444f586fe2482144c4b319c632b429a846b09e9056e2b88cd519ae2f0449c857d197e20b406ec52b0b3102be057815b00ae064406e890d05122a8c2908353105a2a6486a89590ae2564431086a9093f039ca834289921a0e044a78a99073e3d9c2bd8aa081bb0a2406e837f0dca0f044b98975105a1e2c0ba80ab11da2f2c24f48ed90da37dc9d886530cbe1ff4346925e893f20dc3b383ed105a43543c58c6117d615e448d849e851303741bf86e5078216443a582c9193215e4290849f105a1e2c86a81752b22093c4e488ec81bb25ec4a783bd0e1e162c0b38571129644dc28e85330a06115c22c82890f164354864810f289219fc88c8405080603724bdc6e5078216444bd874b139125ee1648bf90a5a324c28d857b125f20b424f878b21aa246a0adc057032202bc0ad8aa7128206444978aa30a4615e455489798746)))) (q (q (ReplayFast.packedGroup 6 0x7fc1a684dd057636dc16a91fb07f2262ca9986f711de199c23e828f01f604cc28f891909950d3638086f90cd257740bd425f82ce0ee4349833d066203ac0578405100e53141ba95cb227636740ff80fb0312097c15d8475098d0aee2b8966f2cee158c23f425f8e02097c23b866882e70b1c04d80e10d260aec17c835901d605cc00382df069a580c3f88081811607cc040434d81d635640768693077204241a6829900f6052425b811b02ce0bd410e80fb031255ba1a6c69306be21f417995331b3a20fc11542bb858e026c2b880e103c6390c34983b902ce03ac05782bb031e155c1a68db72cde57641fc93f5053e18fc0d693cf06f2419c83585230a5623646c68d128997238c2508bd5175e0d4c5db434d858e026c07080eb07721a4c26588f90576580c16b81ff031e155c0578e430a820b7c1a68635265605ec2d782f527ea558c26894670b462154471434d8ab23d74b16943e85770b1c04d80e107721a4c07584cb11f2390c05785f903220424a62835f27ea0aec98b82f30a361c248fb921705ae51b44de851d00f6525447193510942166453c834d1059158e25a817a890f58642b184871d7523fe1fc84488bbb1c042ee48078ae20b4c171801d23ee201c27044058ae210140918da729ea138228fcfc711c623fc28f90ac91ff2ee45f08a7b0a560092471c8e3178517e62be85f891f303ac15c895929ca1fc63f88022899715c420281231b76132c47c84e1096a25fa057c535015e20f21acc6930772059c2c58535131a2444003839306b244da47cc405024652fca7e48f3aa0a37e2477c6f70cd1239e80c80fa82e70cf42518cf1012602fc953822b11ce07cc9bf8023089e05cc33486630dea12f40d648ed886a4262473c6910d16228c0d686fb053a198c825844e91c72eb41f28bc8919f153c97f4855a0a63e94765483d81d60ee4a56813d026e22c43f8c0c30175128e04784a28a37027c9f7836d057a50f414f44cb86da0d7ca82417381261fc467840e181c2015a0b8c3b902ce08d493d8395107a0582070c2c7013603ac46784cb0ae20bec4e28855285605cc27283b904e6148c0b88f4d0a36063c2ab95d911c641bc189829d203a3f2432a80e124221904b3783f905bd238e7d684e5218e37ac27892212139146e4ac80eb0276030c05d89490b9105c6163809b01d6233c265885502e615e4272859102e21512265c4cb0cdd05c62b883f9114612d434684e1021e577434c85bd12b227140ca819101d650ac1dc93ed0a36063c2ac9163015603e406181fb053a18fc50381708a3744ac8fe851a919f2154163809b285605cc27286dd11975774451c35712e12266023929885af0b5c9644881847a0a7a0ffc65503fd21f61b68517131521560b984e50b220b1c04d8855032a1d2a417d5dd004d1586826856120ad19be197953e899707c46fd813b065e04d411d8023038a540c44c410986da04220b9c19502e5126e25981670ae2132c22b849a86b3116445842c98236008a0b9c057058e026c0758591032220bc42a874b059215ec3378953071a1664416878b02e605d408780ab01f621f47a690af0c8201cc1ac487d8a8a111c1ab940b248e1a340bd466f8cde2b4242ac0eb0b1a0d2c467942b0cae27d46d6836d06be0a7441f860b00f6388417b8da105e520be07583b9295a482409e8137018602ec07d88b1011e011c022834711324b221acc2c906b2447a0f7d1cf03dd1bae11a8395274919067a6909d091e42ba28dd3f505310b266928aed1ada0b246b543cf81f60124240407d80fa14821acc491091e4314302909c817708ec8ea40af896653fa04fc5bd0b721b8a04dc0af010a119404d809f01761d1c52d40bb80ae02bc04284650136027c19d8523071e13940a383cf0e8e190428d835914c62c5c05d8b5c86b33e2c3ed882d074a0f940988b2714e6373c118838b22de0abc1ac451b8e8e0cec1c7891523590f3e732809f80ae0e3c28d82b9065a027c95686eb079d027e28d832d05720e3c711809f079f3e2c416916f079e29ca04fc32d071e05949d5812124c200044aa8ed5013e198a375c6390d371d0c334451b89ca015c29185910a363e2c416882f0ec214a4531869b14e11a765ad83e517291a6e35386ea8c8f46040d0464394ae06820e4c39717cd026e04d8085015e0724321962f0332015c14486418c82239a321c1991cca283c14445c5819a269a144ca6d0b8a015a0e4c465010a02bc04d81c914da015c590838f051258bc5c783a90b8a0cec3a3869307b60d948b7887725721c122e2c59112a614a48bb428987621d0c2818e23161a080c7ff8b5683930664057401f88be007a04dc1c908be026a0e4c0af08ca02140e4874700061fa419d838f033237341b286470512171428e86930e1917162be8599134620b4325916f14d50a260018a731fda2ddc2e2878b105a1fb44b08b88839302bc2328085000606643e08289172a29c45e08f2d0392268a144c7c1033214b400187ed0b3220ac416887310aa21f41d4964f13464b6434e869b0c860a24535487d964e29cc31c8ba3139121563f68599105a43543c5882b10e60e2cb20871b0cfe207c9ae92d914d623bc5aa481f80062e2453994cb1d6a2ddc2508e2520891f0600187430b1245543cac93515b1140e1c785028d57446c289466f95ee00d457c464186ce) (q (ReplayFast.packedGroup 6 0x194c333421981962e941fc854122c623fc0398de92495037635f949c807f0bf457f86a71591009600b803f00ee03740cc8b3f00ae03742ba80cb002e00fc29185790b3220b486a802500ee0d4ca249591167a19fc31083b72d024c1c24284030abe115c436888d0b261ce206ec017007e148c2bc8599105a4354012807701ba1cec6268a60804b005c01f8077004a066459f852300ee0e044d48b4c804b005c01f807701ba00945a68017007e148c2bc8599105a43543c5807700ae0f9459f8a611a722cf43a3921924862e844e7867f0c422c544e68eb504a246e47e640258a4601dc5a6802514c1037600b803f0a4615e42cc882d00ee015c27285910a52298201fc0170a4615e402b80850322207c0758077007e16340ca8657108e0d2c6d689f511f6049c34c81dd0b3220ac3e48309194232ac55580dd17f500fe02b8017010a207c03b81910a4615e410c81951faa1664416878b21aa1c6c310803f155a32cc5fe921904a202ac728891d094232ba01fc057002e021440f8077032a3f5429185790b3220b486a871b0c421e2c07583b9017e13941a9803f243202ac07d8483260e010c8dc818f02661724429403f8a4615e400b8057010a064440f807704321664415887301d62aec5418471007e23f41548a748433015c00b8085103e06440ca85230af2166441690d5105621cc03b85911faa1d2c1f4871b0c42199431f82191976209465c4219843236346714219806a037455d40178a4615e41c382190b3220b486a871b0c4211dc02b83af0aea032c1c385230af2166441690d50e3618842428457260e5a0445c8219032206645b485230af2166441b876711720d4cb298b5b0916100c32b8016875f08641c385230af2166441690d50e36188434d925b032a0e1c29185790b3220b486a871b0c4208641d784778e7619a21d7c5230af2166441b87671172091410c8ad506a6594c56383a106962a9a10cc387058e148c02b857911721664416883721aa1d9c38d8621075e032c0cc8191095e2e5401987c30432307c48e856708ed08663e182c70796086459382a90bb720c458840338a4615e42cc88370ece00cc5b544af8a4615e42cc88370ece0ebc0c88387105a435438d862100ae066406588b9058e0f94aaf8b4f16d22d8c257891d16322d7c2508477925a39421d7c3870a4615e42cc882d21aa1c6c31088b9048a0ebc23b8a710a3f1d1c3344477848a29cc29185790b3220dc3b382452abe29921d7c1950a4615e42cc88370ece20ac43988b9048a0e1c02b883f08ee207c07583af15ae2a541a985db159203b453f43af8a4615e42cc88370ece20b486a882b10e609141c382c700ae0f94aaf8abd11fa24741d7851e88ef21f456b84772ca521f6aaf8a9b25b22b3a41fcad513522bfa41dc76d174920c63e181f1066e089440991b92d0112be0658639113a49b49f28399066e134426b84ae903f03ac1dc8161046a03340be87f112fa19544738298895f171c3844427895e109a40bcdbf18ea0e946774807821e58123ffd65321b644223f8c63902fa1bac066926e87bb1ac41ee4255854a0952144c1cb051113de29384f68fa7082c40b44958e3e12522eac5710ba91aa62b886a88f370e2c41842d986da0b62143c4e5050d002e007800a810303a40404043808653ea390c51d0fa51bae44e92b68b87031437540a38b86028a34ec5b911e918a62328c5281370b1c04d45f58b061e6a2e3d0fb1e9516be0b48d9a86d704dc6de400b8026002a0ddc5e103750ad61b1836a807b00f415a45ad925a3f8a166c2cd0b473bac1278eda859b3f9c2e3904884a70b3412945978b2e11aa2b3cd19094234aa2b1c1b70ffd147e54392b72cb229da28dce0d1bed132e158953887d330145fe83e9180511fe1588ae288ef0e841d18aa888e32aec87b8aaa880b43dc8658e3a87bb242487b42fd8d620f72120c56704810bae32b873b0cc90b9625f847885130b946f242718b1a27d2057c2eb04e101de2c882c7013602bc14480570c860e5411a83ad00ee0334b258f628513015c6c98288859315ec1ac88d316a90a262028199058e026c0f180af0512148c2968f2d14e22f045c64289858e026c1c781e3015e0bf415c8e23065a02fc2388a3f0b320a24415882d10e643548b78a7114ba29ccb2088250cfe18fc516950529b20b22238c2c7013602bc05f832d1c460ae41c787ed0b3220b486a916f14ba590433f8a2d2a0a046c70b847685fb0b1c04d82fd08a71d0c41d42fd858e026c0f180af0b22114c51f8599105a0a24294869d14c60bf45394453858e026c0f180af0fda1664415882d10e6445c86a845316b62e54592891714e20e9cb208ba1229a386431486250bea16b2229d0d50f1602bc3f6845314e62c9c5d092430cfe207a229d0d50f1613949628a63162e23ac5aa8bc1292648645d0924316a2044405586210c52189434084a1228a114c9b2872108e111de98c802288eb14d48a14405815e496a1fac0e907e902fe11d80e508b202fc05443cfa92e02521acc579141d0d3640c94d685ab030c24142bb92323fc212fc5590a9a031c1e741ff8572241400082f082e706b433340af80ae0b1c04d89c5015d03862a094c8815f015c163809b0ae203840f18e430d260ee40b3817306620cf40758191015e1014403825f2c06063c16b85570ab6) (ReplayFast.packedGroup 6 0x3aca56812708fe007c1c380570006166441f882d21aa15c4259853500661c620b6c01f02da2992164c01f02da2b42122c57d003e25e455e4103832a298a014c09b0006040c00f800314e61b1400f8003070e026c0148ac88207493c3c587df105a16642bd8d031c76040c0ca87ec8207000c0814233a29a18fc1c387b70c42265a04dc09b0afa021404d8233032a091419a857d003e0e1c2cc882d21aa1c6433f80250e8e55f45364245832a005e00f801714e108ce04d801f002a08cc48082448467009404d801f04662b4212bc01f24b509161198a648137026c00a8003249e1e2c41685990af609144808b88848b000c2fc409b803e0054001802515f224045394085900a1662014c39f0ebe00a200fc077003e026c0c880848137026cb458191003e01dc10cc0031699026e0cc801f00ee064459f40858006095c296852b169608645a0401f8322026c1bd80030fda007c1d189f8803f005400182570fda009406587c301360dec03b8b27171e007c5c48fed16ee00a449384a11d362e5404285da8137066404d42038f8a53a4ac094ca8137000c12b809b0a560644101821916bd026e00a800304ae1f0c1c3809b002e01dc3db8621019600940c8968123722da45b28b190a6a0b32101c00304ae14b429595bb003e345a04dc199000606445b5404d846a0ecc42481ad046a0ecc424910503fa01340d88268810b082c2b140358a821c22019c67f1bfd0056101800304ae026c0198085006a00542be824506f60e8caaf87df0f164354927816d0a3a14ac3264245802a15f401a800304ae026c019808518da2a6c927878b105a166c2cc84a10a3a21a46344015806a026c01980850006005463a8c991552324c9278e7f0af61e2c63391e3105a04fc64f85990d9236ca119c37b1351026e01981950006095c04d857d0066021401a824506f6557ca6e87df0c961e2c86a924f002e08cc1a78af0848b09140018257004a15f42cc851d0a560b2496c88770f1643549278acb070e2292164cd25159e2f046884245905620b441b88730f161d9c96c924f2abe2b3a04dc09b04070654019409b806a00cc04283870006095c012809b07421ffc2568e7f15fe1f7c3af8af90a6a435411988a52005026e001825702062b5c698924f17821e2c2b39624806b0644019c00300ae00cc2328b3b0afa00d452f924f0f1620b42ce4035800600cc59d857d00ae06645968283004a2cd400f901502d900ce04d8057006600d41018a61004a2d1c5e083888407026c01a8d39006615f402b8017004a080c53582c90c9653741224203802e15f492787890f161e4c439882d10e24b642cc8203123a3e12164c02500ae00cc00b8035000629ac5388a6d06061d1c1648a66806b00cc04d805703320d6459f8035169608641c4cb4106062d121acc0570196066401983a90afa0e1c00b82450466228429594dd0c42192ca058b6e848b2d8c5b492d9060621dc1c48b5e8067026c02b8003169a1fb40198a73048a493c5c7878b178220b47f685988067000c3f6809b169a015c0cc8b6b006608cc5c7801f1fd90d3e48e852b15b50b2629a83f926ae3bca00fc0cb069d005e2be854a802b119400182451551000e03b80150006005c2c6808513ea195c34c801f00ae00941a580eb02c223ec6d691c503ba049c89582c9095e20f2164d57b194d007e00a8017010a195c2c689f5077a000c02b802501d602fc47d8cb51b5a22c4257912a802f0054012801f108e005c5a38b4b168a234c296857b167a0e7c0b6401f804a00545a3801f114e2d2a00fc01508ca005c1d08d530af62d1200bc01500062cfa00ac2c900ae1cec49e83e900ae007c1648191002e211c00a821906b227bc0b6852b16e1007e1648057003e0056360858902ca1c3c25991370a6a144422b84591d8a005402f86052baa2f9a00fc2c90006005c39d801e873b11ec401434fa2c611641a742c9873a0644164849b09da14241cf848b11a62d6a284c057070e0f1c3ef90d50e321d9433f816d29963cb2276c00316d1126e164802517190b261ce81910a5a442443787db0b3215ec342800316c61ffc3ae83a105922cca1a7d4e90a660fe41a7876d19fe017a1cec057073a13b42fb83e90f4e09c405f80eb1b5a141428481670b121c3c89b849b2cee1e5440147a782ce162427680570e1e0f7c89b845909361e9c73f8aa715e22b1c2bd875d046619fc28e96768f4f0e847b04795821e19fc5cb45f7873a13b40128af71cfe1e541d0839f192e0d2c68344ed80ae000c56a82451a5e2f0468b852b110e1284694439d800614b4a93885d22121a6443787db0b3215dc2bd8acf0ffe0e741d087390cae2a82272d36d28a50fa6001925a84071d946b5859917822512001c199032a1e9c3f480770e860ec402b802509da211c4e483e9256e080c00184e515462a3c2fb8a7a89cb2c342728bf31c6e31823d3c077032a1e9c001c743004a000c5a347a7804a1f045368795aa4e2e3235fc1f90d8e0c9a01fc03f14291a6e2a083f90c1227a22dac06f0289000e99687950005164607b81328af3213c3d344e5961a2c840db82a31f6e077c5ab44af818e331a00fc01f1a3a24f45b2447786ba58ea238c1b30cd10fa619f86690cce204c3038f31102656140ed800f22510ebe1ff93bc850f0a1c69b86a719dd0d4e2da8df685fb))) (q (ReplayFast.packedGroup 6 0x410414e80ad0162189408881e485670e3434c897912f6112c48e88870fba1d74abd839f0f920774b18876b060e0a7405680b10c4a24bc3408683056607960f2859492f71b44365817b07f60ff44bd497997821ffa420c1950322200416983bd0b16063c093813d026e10a4282815722ca1f9c34c89790e9e1fec406839f10821dac20083ff0c4225ee0b68022908306540c88979071a1d3c3fd880d0fda0e24abd852f03ba3c9c14e893e8fcf1b44365869905aa210422487e712f3248c392895707025114abd47e78e9e1fb44b987e70fbd25de42089570fce1f7c3a7897292af1d7c2be88db0e491f9e86a878b071a486c1c481751742284c29787e690831b843ff844b123a221c3ef875d0f164df4b0a42d582f60b52225c91d1452221a0abc3bd0b160b4c0c785050852049c0ca88010cae1cac3279403106a112c1a18347038e2c2411380830126121c33485e509be043c0ab87850fc2422c4b9887d1f820f92225c64f106a195c39583bd0b160b4c0c785050852112c24384490cd21794ac296848897193c41a865728061cac1de858b05a6063c2828429090e0b8e22582e2890f179c33442e3890e08aca4a862685a706144ab83bd0b1603ac073884101ee0654400819105a608aca4a87650c9a252c3b586211c710b4e0759403030a065407b80e301ce0d0c1a3822705a60b8c0e29331004525d649786c10e9e1fb24b9c7fb145220324b8c6dd0e9600947da491790ba245c2a587d70bf103be1ca83771b9603bc06284a892df158c0ef891889530d74a3f4497887612a2059c0b3092d000e00194088d67000c3594645800619123b4c0030ed11ab600186ac8ce7000c33941ab800606aa254c003095125ae00194ea92cf000cad74963800656d24b0c0032b3d254e0019548929b000c9ee494b80064f424a4c0031a0925160018962927f000c5fa493d80062cda49dc0031311129600184a49273000c6ab492f8006358a496c003144d249e0018c629247000c5624921800632a248ec00319f1246e0018cf29233000c67549178006342a48ac0031a1924460018c3a921b000c6b4490980063522482c003171523fe0018af491fb000c6ae48f9800634b247ac0031aed23ae0018b7291d3000c53748e780062df2471c00316b123660018b489173000c5c8488d800627ca443c0031a3d21f60018d1490bb000c6994853800626c241fc003180120de0018cca9063000c66c482d800632da415c00319bd20960018ce0901b000c607480980062c8a402c00318691ffe0018c2c8ff7000c60d47ed800631023f4c00312751f6e0018bdc8f8b000c5d447c180062e9a3dbc003173d1e9e0018b0e8f2b000c5d9476580062eea3afc00315211c960018ad28e43000c57e471380062b72370c00315cd1b160018ab68d83000c57d465b80062f92326c00314f918be0018bce8c4f000c5e245f980062f8a2fbc0031479176e0018aee8b3b000c680459b8006349a2ccc00317ad16560018c868afb000c552457b800632522b3c003191d158e0018c708a97000c64d453380062e12296c00319a514ae0018d6e8a47000c69a451780062e4a284c0031ac913b60018d7a895f000c64e44a18006310a24dc0031aa1122e0018d4288ff000c5084465800634f21f7c0031a9d0fa60018cc087cb000c63e4389800630921bcd1bf09bd0d66a938e8317290d3e31b95748607188431b805d00990b26a17816e84af1a5415c832f038e145c17a83791431091e368865a848b06b44c5829e847f1c44389802684670d6c93342199c5e09341278ed684071d6c40641af800629f46f98a9082db1cac11f8834820f41cc8c4907482071fec39083ef0876422204dc0031836568465b40858006189a03bc5830dc1015e0018b6680671af44464029873e43b200fc003003d0096001948c803f16546074017800635c200ac6c92865002e98e8724800701dc0018195002a015c0018029003e005c1c680330afa00945e08b45162a2d0429584a10b321edcb34882d0c4219fc3c589cd00164862012c025002e2d1a019c0170431002e8dc8e008007015c00a801f04ae03ac1c68003006620f406380fb008a010c31087b70a3a002a019c01f00060e340128017048e32d2001c01504ae03ac02b8025002e000c66e8cbb107a24040638cad01f60e7c93286210085007e02b8015017e005c00f80031576009455a8a6101d6065440f883d12022ab48e28013018e2aac07d968f0eda2022014c0cd1245005e00a80170a3a015c014857110d20214295924f022a3a0c3c9941310e219fc5d08621006612cc26e84d900a620f45af851f1e5900ce01280331a25021602b8029002e14744348571004a0054001961d0a5604546a69413096619fca5784d900a620f47f64033832a2dc2014c017003e000c295802915c215f40428acb032a299a014c01700ae00542918033070e02fc28e801f07f2229441d844910e212dc3b394e72cde041c3478689035a228c47486630e8e18bc0bd81af083a00a4aa58ad0810b0e1c49f4033870e015c28e801f006614b42958adf114a21c43b3955f1e822b52019c0031edd00a600f800315922b5c1588e3b06f6148c29587df15f2080c5704017805215f40428029013600cc08183a7032a08cc00b4103803e040a019c09b005209142be83a702da00541dc83e50592) (q (ReplayFast.packedGroup 6 0x67c000874702ae067c0ca80af11b100060cf8195000224ac0578a210cc2202446c8fd90f4d000605783b3033200045108195033e0f6c1ae832303e20a5c3d380311012031c7ec82aa81e7086477240c785c6074a018c0bf076600041ed835d06460a5c0fe81f1064a0d8c1b0819f032a28840ff8035015e194432b86eb0ae213f481480f301f61ddc06180c729d2042c1fc8b9d2ce2083c74b8fe31f9e00c47ab420f86e2084c1268eb309421a7c48840f3817e0a5c0f881ff006a03e410783f90122385c91080f2841f03e49bd8095009203ce0799066818f1ddc06380c31c2e042c2c78545073900c6018849681e7418477b8f3517a2416a000c1ff006a0f5c000403587664bda000c19f033202bc0008013006a03cc155865f05a607c414b82c10e8e0b8c5029067008a024410786b32a4e1fb2171d1c1008e03ea169c19f076606640ff829901ee08aca4a82c18f6e19343a7862e83ff0a3c92040f38002004c32f86a8806b010432f90fa80030ecc0cc80af00020db416082bf024a008c88e80bf05320c5c6fd81ff006a010477c4035833e074c155865f01e60254107803481e7197c079420f81f2083a01ac3792a4e00d43f6420f8b62193408a8219041d07fe0cf9275061609a407980f9012a02a42ac81fe855720fc362874f106d07fe0cf927501e6067c0ca8fd3010a16420ebc4a1036e2eaa079ca0505a61edc315862e80030da40cf8195076606640578323064a07c414b828f237e0ddc4248001179a2364155867f01e603e4502864d022a2672079c67f061603cc1bc9513107d02be1d98913071e0ae4196819914b6067c1a6810f015e27b446281fb03ae0a3c0ff867f252a267450280f906de45fc42486951191075e05789ed03fa265450540af83ae0c7c4cd81d703e207ec1a6810f033e296c0cc832d071e244c1d9828f03fe19fc94a8675133a0c2c50281ad01f201143b780af01e6504c1bc41ff83e207ec15c82f11b0a07fa0ebc34d033e065452d832d05720e3c48983b329160fd43b982e322ce495c40c82f10e561d1c36c822b0b7a075a171c3b329160ae4367850f0a0a06b417180f7008a0a6411d8e1685c70b8c2f78f2e8ee70ae41968195069a26541fac6030dae53648d7434d832a0cb41c7891307661dcc1fa86030c160a7407b834c87eb0e3c15c8773065a0bcc33a94b5039e0ecc6cb898b132e0fd4a9b434d85721b5c305948b04560d323b9c38f065a49840e789ed141607ec0fe877312aa0a3c4cac2b9065a53641c783b3132a0ae419694d9032a0ecc37491af0246385a4ced4130c99266e15c832d29b20e3c1d986e9142e07f44cb960318ed265e15c83b3132b073c93082f3296a1dcc3468d968b6303e410c9678870719847f98f2109223f8a129c3b30b6105be1c1825302dd24c64ca89308aa7409c2a98f5e932b22bc02990d69327429485a842d211d26364c685630752148a4c6c3a3074212ba4c4c94b1cfd261e2ca93fd1239261682d906b0872419a4c0c1910af925fe4128a0d0a59088e0c280f7044525f67d88ecb029e3df24bdcec312f223b42198eba91db10fc476412d8d2604b24bccebf215a10dc84a4977869210461ca841092eb0bdc15c834692e70ca440049579d5e418421a9066920f241c83144e789ce13a47d748ad90320ca2444cfa71f4610b47cf42ef85de1bfc1a348418cb61d94520864c90530f9c3264801a6a2200421d88289003222475b437386e622b23f3c3a3110a19fc386475f821e202a207c40f20765a748f494868b2f058c3ee85970fbd1b6e34f8697874650c230fc4630fa917b64a5857d0bab39fc31445518b925544011451b907e1284488955310191256250883f1d061fea143c495050e34c2269c9e30fbd112e0c8871286f329740cb875e86e31fb40db882a84a71e3c3c687af0f8e094a1b5c527130d0c1e11f856885a73e647b8814f1d610ace7498f9502aa3d4a0e7c37100020bba0b6c8e911b2055ea9388b8820f221c3fd874f0e4903060c886c081630ef42c58191032a059c40082d3031e049c09e813701624ec428d89f50ca6193ca0180c1020e055c113808301f2024c2ea897502da25cc9f1838882db073c3ef87e10f161e140b6921b12ad05b64ba948908c9055e1a3816d13e203e43b287b70d5a3b92083c157068e245c0b6808301f24a9473685ed0566041a0b6c0fb292a02ac06187650f8218bc26987b682af055c07d822b1daa26841a14157810603e4023809302ae05b48dc848312ea25dc159c51d02ba1e143f08973039f112c3a7895682db071c36d4157a69217b441740c18b1602c428d83bd05a6063c09b813d024e06544008191161240d407d8083008e2354060836b04da157c2a88395068646fc0ab81d9012644cc26d851d02ba1e0c3c287e10896419c50986b282af17bc9cf40b1877a162c169818f026e04f40c8850502ae45940588b091c1e40d4159816d2086073c2f6837882db02c47078b0902ae45941de858b05a6063c28286cb027a20043878167106a05b411c88b101de187c02886972c2d0ace89c85ef02d902c60ca8801077a162c169818f027a04dc0ab91650a0a10a409381910fce210436886cb0162079437040b18da21b2c34c82b301620796061817b0ba902c61c687ff123a221c232892f0eba55ec1cf852f0d021a0c0ee96310ed6) (ReplayFast.packedGroup 6 0x188444783690712236c232431b82c2126c1e080a1073e0c6c05d83ed1cfe1dac3ef83e92c621884055835b01620da4232874f0712278c821943b05fe0d1a1b4c4830a52100c17f435b8ba20c6e0c888ea82c311fc475848b0b06058405083f5052f0e8c1c08e7f0ed622141f1869706d253720b0c16111d60c6c73e829282c323ac14b83a3070224242c08143078e1a5ca6e82930fba1ac431f88730142122c96c83e501d606440b080ed01760e2431382df07ce0aa481184931e510a5e38f838107820d6c14b835b01420e8c0c880bb07da39fc3ee83e9148221cc08790f7121222a4245846525b21d3c1f2817107110d6e18d829306620fa474183f48637064405d8ddf1e561f7448488731202122c96c83e485270fbc0cb8b74851b0d741ad968884c323c424d421b8a9e59ca104c58511bd061e0c38f78833b051c40c806f066e02520c3cf77085a3dd20c1c61b1dcd05a6363865503fa183a0a1c5810db502ee389819714cd02865a8819712350086130819d08a20d1401083ff047d00861888261033a113c18d83d70a0e142c228807b068a081c10d9129017605a48e59125028600840cd819f03060d0c05080fb05260a344458dca814311ec06a80a12545060e010821b030603ec23d80d5014238d40c0856b1b69028605084c521ad060e7ac8e4882d3065c05dc31104c20674227831b07ae141c285845100f60d14894816907fa0fec23d8479030604dc0c383930175060e188831b0a1e142c03d82072252449c8928143041215d46da818308ae0f4c1cb80270686367c67886fd1eb21992104c20919e10c6e0b391cb1b51060622e8619110105a61eb8261033a113c2858451068a0c4403d912902d206448938143030203ec0bf8db5225e0b86050866283033d64149828d06ee06046da85af0c2a198a0b4c261033a113c1a2831100f644a40b480fb01d63d94104c28d05c105a61eb8261033a113c2878451068a0c4403d912902d2077409380ab0fea0c6c1048137032a03ac0c3804126c219441ff88c92bba0aac0838953137224cc491431b862201ec89381430042035411a82e183420f4caf78376833b0984170819c861317ac204419da25a0d14188807b225209840b4819d06120c6c24d819510fa03ac07d80ab07cd0c6e0cb8309833a0c4403d83d703ba049c18d86990a1a23ac5a883090f9a1f842b585a907b20fb45af419d862201ec1a28207043605a41eb83f52396050c18d80210a1a23ac533819d0ade16a437b83432a8e174a1fac19708950d1613083d7062201eca79860d0c16031c18d858b24790c6e0a1810b0a221614475426187ae0c4403d821f04c24a3c94b831b1b8a15342ad858b2902472c89283291cea0d141fa8e5b068d0fd61d6941507b70fe49a54345868a137437e8356863712cc1eb416987ae0c4403d85890636091c4af81688637162403d94030d56042c0a1416987ae0c440e4816885c344b406341c9832e02c20b4c31b062201ec1eb83bb07b61c3c8e59125028600840b4810b03920a346e58dc905c2435c0d041c98e1e0eeca0a8169004216241fa81a10392372407d823d02fe16ba1fac5890e1e03ec0cd80d508f615b426d43db8b120c441d88339278a091c94b431b87ae0f6c2c4831107624f14387807b07b20f4c99c87351eb20a3c32c831b2b4e20d41bb91cb0edd0f6e18883f506850f5e91083d707b60fd41ed83d7089e0f3c18881dd024e112432b88830cce242448d83ef0e861a9c43e830907021392224c3db0622500c0a343f5862201ec39d83f50436199c4238f0687eb01ec947912b2cb64c921edc3d7089e0f3c18881dd024e0f6c188922287b7242448d83dd09350f5e188807b043e51b4a328261028e4a3c4878169021605842248a310cc60dd49d0818908f10f3e188842b018e087c487439d81ea4eaa1c5cd5904890e160c2892486f724f4a93898086e314cc49e92d90a2d0c1635083a7056221cc3e4954d0fa21c8c182893d045e4cd20e6c637039a1a5496a43698cda184435789fc85a306dc08a924f2a321e3415787c7064a0b44093867f0e0e07da1aac07924a903be44980ee835706ac443434d871a26941e243338e4a248c39086c10bb60e04425430390ee435462642f18e96414a171c9190a461a8442e42d387020e2c3fd42cf859e20b41bf86c4859f0dec1c28724803f007c49042978916126c1f7887d29da246a0b9d01f02e5084e439820fa5b2166a053c0a706ed07fe88582ce83d317246d2802283b7554c48c415791f215fc43e87692599031e4bc88ed12f502be02483ce801704c45aa4001833e02bc0ca88d90016000436486c705420d7c01a911f066a273c0cc819512c2055c05788e910121e9c0428533120a546408a835506a2031c7818fd111ce103434d88ea8017065405788d9032a002c88488b880170e1c0ca819908a6000434c886510d621cc3e38517117223a42998685022a160c00541578666076c0f4815683b70ccc0f883ad07b60d7c4ef415786660eb400089e706da44c411d83d703e2055c057955503b627649a741db8c0608946e081db1c2e480a0f4c1f11135055e1c881e901ea0394181910c818f082c12181d5255e47048388ed1049e3d7a000c19f018e0004057819507b254c4405811511b1031e0cf8199006306544744001833e06540cc88e9032a))))) (q (q (q (ReplayFast.packedGroup 6 0x1bdc8d8407b81da0ee4075803d031e07ec0fe922100f61a6437b86bd0dde1bd412280af04be4fe40508095018d02be0cb80ed077203ac0c785770a9a155c6d68191032a042c11a80ae821740a4160810705520e0434b84a0812f02fc12f802280f700f486c83b901d607f491081fb01da063c2ad854d0aae06440ca8167012e0e6c03d80bf04be008c15f95330b7e238204bd121046a194432f85cf0066091404b83250e0202be26c83ff015e042606380a0812f0d7415f804121f501ee0cb80ed032a00f486c8191059e0ee4075818f0aee156c2a685571b5a059c1cd8107055601ec331863f0b7e5374157872103ae546203dc7a50cbe18f414f937706da1c04192403d832206540cb80eb077200f409d8135062e01ec05092a9012e172444c810901da05a4085814906220c7ca9982451b76101c347880105aa17c490a81b1030e041c1558115035d05260cb80ed014204d409d812703220ee447d8e890cbe08d435482c1010e06247e387b90d6654bc155410b832e05a407680eb012e172444c8317026a04ec0c883b9021623ec7448651046a05220c4c31513e105260a486bd03460c5420389f105aa0b020a4d533004e19a415d86350581042e18b8311063e54cc27e85bb0489042601e807b2552025c2e480a1032e0d2c0ca85450e96399a04bc0a101d60ee4008823b1bf60a64194831112ad01ee01e813b069603ac1dc842b00f6025c374823b0ca2195492a829906220c7c08485411f7504260ca819701d609cc3a5839280f700f409a813b032e0d2c0ca85c90eda100422885410e960d5c88f835a807b4f040c480eb07720bdc03d92210292042c01e8109298a081c947823503020f6cb2a4181832a065c138834707a5042607583b902ce3564049844f06b613241fc83ff03020c1a01ec2f72442065c050803d0a8a19141e7906a807b0bdc03d8149021648846d381890322065c07583b902ce390c01e9121053e0dd4084866307af11e44314109847a028403d8149021604146d393c1024e04242e78d5912e504260508e4501aa03ec04a821d2b960f5a01ec6e501420bdc03d81490216041491083b901d604240c48191032a059c3288655051e4a3c2e7820b07d203e410e8591043e0bd41fa885f030e0ddc1cd826b036219ac01e907287eb390c03d8149021604146d383b901d604249e083f50e12487c04f840887eb062426480070322065407583b902ce0ddc2b4839b103e06021f4c0fb018e146440084c9225e15a217bcda70772065c07593c1031206440ca816711f63a2432b86510caa0dd411a82f701424aa41f785cf07d20ca407d80d5018e200426884bf2add0fa632a86510b9e4aa405082350cae049c1f4822b044a367407c89b32372491c1ebc187055604541eb43e98caa19442e792a901420b4c32b8127067a1ccc1fa87010cbe146c1f483d7018e585c3a7956101f2451428443f5867a1ccc32a86510b9e195c6d38109024e19a4ad482270266020ca36810b07ea50f437c921f0b950fd6310820b0dca0284a998f01071614742438187132605743c18de10cda00f21f7c195032e1d2c01286dd0a8a191486342f7832e0ee4744823511f6195c6d393c10322065407582f7012633c411580d5174a1d2c36e88cb06850bde0cb83b91d120dd41af88fb0cae03ac084819507de0d1c1a082f7020a3674a58960887df065c1dc8e89046a23ec32a8657032206541e98541277a0fe48fb89f105810f76390892307ba23fa1f4c3d707c7076c4a98e7f10a6209414b892083b720b447c81db0a450f5e36287211246132c47f43d38e960094a804393a0d241e479b90650bf61e8217bc16707720ddc11d819102e203ac6d394d705ee03ac1dc94c506be0424954890f014203ec1c986ff018d0e4e316835a85ef0b4c1c980d5020e254c1e387df21aa1a4c2a0959105ee137c310889487270e4c07d8e6d05ee1bf434588a2872703e41c983570cd211f46c386ff27790e4e6ee86fd27ae1142178c65b0fd21e5414b864c8183217427685f9018205c43f682a905e1030642e882b1d060302138c0eb0cae09c46d6912b05390d6e226880101410b2627d854709f10a4e34285270dd9045e1cb811684df134c89f42178f5a1e2c16441758ae20e343c590d508d605d45d0855f042d09864368e7681770e9c33b40a1814202ec5af80a10176065c43e4161837e59aa05dc19f032a23aa050c35b04c20f4c1378381052602841c983c90fbe43543c587dd02c2161c2b587410336065c0c685a90176058c90c94931742490c0d4810f006e1a0c3408b1b16e202b43128111081e2dba137c26f07a50e4e1d0839281430f5c0508393872605840cb8b2e84df0e4c0b083e304de316a050c0a107420f8a1f2c6310c9e19921f1c161033602ec3a0898e81430a4c1c9835b02c232041d082a5054e0e046138bc9033602ec12e80a119890f5e1ad826184c223440b040a1871206fc6f780a087a70d6c130439386b60e4c47881608727220c0b04389865e1df21adc35b07020e8c1e387df02c2066c29c80ba86b705840cb819b01760d6c3a288f716e23a0c2c08b41052e0284198853f0fcd0d6e1498b7106370e040a1416191d60c6c0b0849b07be0c6c0b0849b06960f941d08191017658c4055831b02c2126c1a583e507420e041e387df032202ec73f876b07d2) (ReplayFast.packedGroup 6 0x28431a80330e9647bc83b4033a98a0d7c1b680fb0066523ca7c82ef048a06b41a2829c80670d0429a8984804b007c07583b9295a04dc09e920900660094050853b007a03e402087f5021253cc45882d7085208ec14c80210e1208b4063934880f707dc0ff9593107100960758197003e0ee4a56813d08560b740198191241204dc058858b032a01ec01280ab0082041c4a9963106f256f4370407b8a6a389a012c0eb01f603ac0cb801f077248240588191032a01ec66388b10dd208ec14c821f043a00940579076804b041c012865f01e60de42508945100a2034040c583052d01ee0758197003e0ee4a56813d085600cc09b9209016206440ca94c5040e0b5cb4182351132009416089f10dfa572c1a0403d99e203ec04882d68067065c0ca819101d6007c90480b10e9600940b8834320ed0096169810712a60f1c7a187de803f06540cb80eb007a36b400f874b004a00cc1a490768067065c0ca8191004a0b3c075803d1b5a007c3a583b9031e15dc2ac85570cce19a431f8621030e50a405580fb1206331c678808b00460fbc15f875f021900960cb80eb007a36b40ca801f0e960ee40c78577032205c4019866f07de009436e897105a6024c76686670cd2053c31f86211016061a019c19701d600f46d68195003e1d2c0c88033015603e402786691b0e2152027c7651052196a019c0eb077200f40c785591206065c07d801f032a36b4060818102e21d2c2ad85570cce19a4af19077006649443b680a10a8a14bc8614033832206540cb83b902ce043c8fd8841051e0aea00fc3b901d600f40c78557003e465c07583b9007a063c2ac807b1206065c0ca81911b5a013c00f80330cce195432880fb0aee059c3b682df0136003c0408071292e0db4076801d0cd103b63338655018e4fd419882bb05e1031e348868b0489026e0118899008a023c04d94670b9e572a04dc33107a20bd2019c66701f623e42cd80330cde19a46638cf10116246405082df0262580c444809710c500ce29188f90c7e03ec019891928ce1ac4098959b0476580c43c876d221e055a019c65106620f44a4590391b5e19a441982f500b6485200fc19701d601ec07d804f077200f40c785571b5a06440ca801f11f2148c392882d249e1e243e48937123203b401981730912026c2c8401f832e03ac02783b9007a063c2bb8dad0322065400f80ed07c6052200fc19701d601ec07d804f077200f40c785771b5a06440ca8149018e0bc41a09467046a122424a8591055237cc00f8f89026220c2063c3b901d6065c0ca8191007a36b40c78577009e052403d80fb0aae031c412865b006605cc24488dd0929031e1d18197032a0644167857708c101ee02783b901d600f40c785771b5a06440ca819700f6042c0638149859e176c39088ff0d8a061c20286970c7e248c34c95ab22420e0c32681b706f1031e08583b901d6065c0ca8191007a36b40c78577009e03e403d80c70156155c1f38825022a052407683e2829320941a0865b006605cc24a81b7055205ba085c3b901d6065c0ca8191007a36b40c78577009e03e403d80c70156156c2ab816711f2148c392882d24321e243c787c90f5e24dc48c80ed021605cc019c6890065042e39282cf01560e6c24a809b061a08bca988258810f021c05040c781560b3c0638149021623e4291859b0eca20b490c878910e61f2449b89191b5e05cc8e0849501360b447f18f1b2a321a6424883510e51042e063810a8293176ca778186821702ac90c83e70f12005c47a865b104a445c0859121019a08d431f8509053212c491096090141042e8e08df30929031e6d1866880f7013c1dc80eb007a063c2bb8dad032206540cb81710cce0b4c055863f030e54c4a14404f877203ac01e818f0ab20644027870100f603e4084922105be23ec744865f24aa08d49dc963480f7013c0cb807b077203ac01e818f0aee36b40c8819501f6031c0b8833d05a6052447d863f0cbe042a063c197077203ac0c785771b5a06440ca8341035e087c18740af92524482027c0af009e07cc0cb803d244201ec1dc80eb031e15dc2ac85571b5a06440ca81690c7e1944147865f031206bc25181d7038e16f4ab180c70213113c08440c781f2024c98380c6838f3564371838b0e1250e40e384d10be1075e2518dd5057a02a41c580f9254d06260758d590b9d05a66ac829f047a173c3318621053e0db489082d31ab215dc2ab81690b9619f404b86990986043c40587250d2e1c820b4c6630c420a7c8908d59071623842f4810727ea254c45082aa809f01ec0ca8197007a02bc91083b901d6063c2bb8dad0322052407d835b009e05a431f928f0032062406a8171035f0b3c1f18186831301ec05783b901d6065c0c8814901f600f4910835b02d24a3c31f80ab032a063c2bb8dad103e0b4c8fb818724321e4c43892430cfe062417a83e28313006c00c835b09a220ec08441878e4a53743904169809e44849b08dd10cc505260cb81dd077203ac01e818f0aae36b40c8946500e2519c32a836d046a198c31093a1012e0434087880b124623fc09883dc815f065c03d83b901d600f40c785771b5a06440ca88fb1d1218fc32f823505a602bc07c810ba60e041c4a994dd0e4212848f88508818f02842048984815f525411582f10ec901ee01e80eb077201ec744825306da)) (q (ReplayFast.packedGroup 6 0x8c41528fc10fba1f7c40a81a90fa21e2ca499219006e044405681e5125e078447e90ed0ed6147434186810c4a1eac3ab85b7001a1a8c209812f059107960148fc10fbe253c29440a3834200c43fd85630462593401480a312b2253c24f858d042e4ec440886d30e9e079210bc85d11f2149c32786530cbe49542cd82750d52221c3cd8217036a4f2a051d64d129e256424f80a322ca37dc1a9859b06961b34058824103cb079444342419bee217447c8527090e0d6c10b80930eda1d9410280e313e247f46d642178142031c2a29092816317a433440318062223c02b40318062223c49e4031874200a40d0837f101e2662014c8e90bb6007c2be80290e42192c018872507022832014c02906f215541bd86c100621c9400f857d07420e04014837911fe02c449183c70fbe223c86a91090d8902c600f80310e4a0e0417d945328061f743e4881502621a9c0188725003e15f42ed802906f243cc4b686c50c9a06fc9c280c7048e0b22014c0310e4a00a439088e9003e15f435a85da80530e0c47480b10d8a00a449180310e4a127c46d85650dc102c61c180b10052248c10b83df11d1085e01887251f821f843b080b10052248c47f88e905220a4c36040b180621c9439083a32ca61f7443988e9003e085c2be402991d200c4392801f0afa0a941cf82fb06fa090c160802911b60f1436286e10fba1f843e488150ec20ccc38783bd0b1a500c05885db11fe15fc36086a70ae2007c2be816700621c941cf813109ee206c293828512da12ac15782c90cfe19342b48241018e13d41749384858300c4392801f0afa0a941cf837d11b60f1437087dd128221cc160402980621c94360868500510e0e2be801f11d106260db82a3031102ee3508685070e02ea03ec07d119a148210ecec1043a425a1bdc3df03910dd62a1889686e70a8c1b940b9910e02e44974373836e3f120adc15b0a110d463f6883f1bfa24fa1a5c64f0e9907fe416885d0d0a07fa1a2c517141a14ca18fce490e8a2754385901f1b860b5a18bc4872c3d0ade7a38f3f04763cf20a6d0d7029a11b2145c43d0c9e374a138c37b0a950976922835a845f019c24782710447460c14f41e18172007c2ca82a51f823c3487687df0cfe1e2c90c94930156043c26f81e111fa090c29385a323ee44cc1118cf083c3007c2ca89390d6a14241ef80b081730c3405c891d03c20e7c1c086e507820f1c3ef8a5717961b820f0c8370d0a1d7205cc317063e1b8405c825d106d02e6186831f0dc20d14186831f0dc20d442ca834b072a0b1c0b1831705f60e04496886721da3c343ee87df0fc61a0c34086210f621e2c3d4834d2c62524c0da80ab02260444136822f0fa2078415b87570ef6207405c861101320a2a1a8c01f11cd0d2e1538345871218ba18fc19111cd0c5e1d088e7062b007c2ca430f8a720de2186c7ff032e2c72184cec7216608f4851416191ca058482f84f120d9058627489068217043c72d401d85720e54b2582350b8649bc1d9801d04cd014e07680530215056e390921b0941016e19d87471b9a016c28f863106ca508c0acc70d0e160b5c333405b8a3a1d1c1c88dcd033e06641b2833b02b6273c02d86930a6a05841798967021e23a4a49878d0f0a056404387a6860f1d1c724854313aa19a430982d713d10c16197911085ef239c40488db12790bc6107852285df28749dd835a85bb0424267835a85831c8410bd2d90bb50856250874f0a1104061c083310ee22634080857d0e420f143ee87970bb504061da83310ee226341c083c90fc21e143f187a90fbe1e2c34983311e1a524c90c8621021e02ac17a81b523ee137ca7e851d0a820b0404382152942057206cc3310ee2263417d856311f2148c34985810e4a058c3fd823105a62234163859b25b2192c43b88d70f1643543de821701320364a4992430ce2040401b84ee85b3249c48a92d90b3907063fd88870382158a13ac275105d0b5692682d508d90b5e33a873685ab180c01542d1a07e08ec81b42bd80920c22017c56b005d00962d682cd04760092159c39504d9083681b9011041a3f72155d00d206608347ed429f8856129214cc42b07e10a3e21583f2851310ac20b427188561052050c49d0141097e29780a0849f10ec050424d887e0282123c5250141091621b80a0847b10d4050423b8866028210ec4310141081e21780a082df10b4050415782de055a060c73f018107a61da81e883fb0dd41b941f3876a154200ac3b30029058619c816083bb071414441d786ba0b6206ec73b01b9073e6338816838f0d8c0e741af8b12091a0c4c20b1045061e8f480ec8037006c35b4181887202820b9c8d91cfe23a20b8c6ad127e0a9c3db40f384861a9407940bb8176152438c830510c905be2738fab09e243020b4c23507220eb41bb41579f46426427590a482a718742b44151a7aa0d0a09cc1392c050526047808b004504f66c484c0826f149c0ae410b8566294c0a881531d19040e6c484c681db040c22880a081d726cc6e54013801e004c45f40c7881a0282060c001238626446ec88c2815f4b64412409ba4aa0422021d2550cc500f67548f91029e3daa019c65526e100962ef80251db2093477f40258496093c7ef401f877203ac0cb8195003e4824a5680b1027a04dc012881f018620f407d803d198e2264b4180490086) (q (ReplayFast.packedGroup 6 0x644014838d02c607842b18919105a148c3c882b104f2467c47c81e90a6a51520f4c005032200a40ca801f019a26340f08919105a38cc0da8563071a058c3c8827712de0d0479180f707d5078615385d4819b03340ed889d032200a4002801f032a0d0481281e10aaa26340f4811509aa3d7c4b7801b040107a641688371d560f2a0f0c00506820644014801f001a09d4a018ff512de077c4a584d51241033600281910052007c3e287950f820e9426a80cc83b7007c0ca80ad000a0d0481441d9914612d407041d7a5e219a2069c63908de034c6be413b824a0e841cf813b1c864c7c471412592c600144a9404b8f3e0494028804b0951060e0c1826c8377088c14441b78cc6094c32e41b39cd2397c1268d8a831f08ec77e417183c208720acc33f0e1904fe6e18158816b202405a88e6827724f40028926826b159c00f8532825f0654404410185520f143ef90d522ba142449c88e703ce0c52073c1a127560d0a06cc1951279034611c81a3248103360ca8764818b02bc7198e7f123102be4bf882c815314d40ed404f91c638cc46c4043815e14b2002c1950009005ea9385f8800b00140c88030801b09c43144005802e482407b8005032a064409f874b0052007c021800d10ba158c2cd952725b220b443b8873070a43540918ba1290e18841f087590ff500364c6802906fe0034506863f135e1992021c0172412039c0ca8191003e263401485231cfe1dac412862112b20e1435487590429005e00f8195131a00143a581910052005c4c78522802f0644014801f0086005c2a5885d06fe22ec325800c808700a447c857b001a0dfc03b401786064bd2002c1951cfa010c002804f003e005c0c8802902c602a448884a1128a24fc3ff8581001a115432592d910ee21ec3c590d514261f543b1842681530a943a78594802f007c4c6804f000a010c73e81910052135410a80171e19013e00f804f000a06440068043116e02a419b80c50572256425193051306030c354802323aa06cc38a817a818b0644014898d000a010c24a85d50d6a0a9426a882481531edc3e086b50cb5013e002819100860e04014898d041605c417481010fbe1bac3c590d51f8a06dc4e38284800b010c73e87fb0322013c416801f0ac600143b282a301b100162918191009e20b400f856305f61b94021898d000a166c325857112b20cc415c86931cfa0be4982895b10ae260c01180c30d521da422c848123aa197c85e835f063900163fd8563046200a40b182d30356221c0e0963d0c560a8c3c4878f2a1a1f443d7867104b217840dd8687000a1eec428404f8a4600a4927878910e6007c107856280870b1400f81910052010c310804f00ab38ac416404f8052263473f88250c5256443cc812e808739f4027800f018a09ac02a804700860d6a027c01f058a0ed4027813b026a172446a8041130602a4135826d08b60d74331865d0b721b1c303957703b1013e1da804f01c602f40c785591e65013e1da80cd0322007c1628e7d01a2013c0f487d9064e0cac1b681d7104e09a4334951b0e02137a0f4d2210cc6216c303865d0b7601c4b04840906b5013e068801f1cfa1b1c477804f244259b4a3c82c901f5013e0c883b506420d741b6826d015603e4a4a804e81a339f419b866901a21bd40f9822b011607a20f9d2210212024c3a985cc81a34d340f940cd858a22dc2b88639019a2274068922f0ffa0cdc2e486be85d305c41e442c981f23bcc37a81088583064401442ab8e76211c3338dc32b0a164a14dcea5128e3e0a149c3e50523164c33341538006234c4a640a7814e054a142c62903ce14b213ac74b232106de250865b036e209210ec21d210d01ae035841a84df097c793420d855605bc10642618cce0d541ad4257898e044e2dc811300321092121c9750691090686a915d061d085e3a0826083cf0e0470e41e58b720eba0f0c1e102de08f475c41e19d7a093c8404185a48a4b6c39c40a7814e15a209bd3c11b4e0352089c5bb0806117206bc37f06fa0de205ccf0b217611a485640a38002028a056c1710ac61fec1518764802f0dfc0b183c921da02e43ee85d90352005c3ff89110c46050c32481e6802f0dfc1e481630fba06a487685d90e9e189411888fd0fa2050c0f386710c010036097803100520dfc17d81630bee005c40283a301ae0b1c0d0801f0ace0a9411883c921da3c343a781410fbe188449c87d10f1619c4a4992190226044405689590d521d5c02c800c81af035c014412f806200a4299801701ae0e541d183b502ce0dfc00f8567071216646f882a70fbe09bc1a6829b1342072c2958959046e17240a18983295a243206bce830a5902e62ca95b7127d02ce2ca82a5017100c601880a3803e0682018c0a30062015c001817281470a440148031014620b4a93885c81470a4401480a3249e549c3c5854b0fbe12b2051c2910b1a00a401882cf076e214c314882b07421dac4429631078e188434080ab0fba1f7c3f083df06d2445c3c590d50f0a20c441b94931426118c08880a3031e14b406b857f0165028e0938185272604da018c0292c9a00c41c680a30342253c097893f07420f1c3b588852c621f7c310867f01560da405c8a13078e1f7c3c58e390572254481f825702e104be014849f2c9a04bc3a785650b2904be014894f058e0bec0b183a1200e) (ReplayFast.packedGroup 6 0xe04092934f053a1ba43d381fb05520404065857501f639b408b80cd810a3f12062c00500ae02a406283810122508450640c58c42001447183811c7e1c6a058c005101102a60028516812300142994087890e578203ec967094d01de00281a08087166c0508886802f0a9c0f34005800a007c02180770a3a065404880b1002e158c48c85230eca077c29a88f928a204c42a087cf010e1e1a00bc195000a02c40c88029071a010c00f898d00ee005c03e9631078e221431087df0cfe1e2ca49810f018a278c05440c5a45619a2054c01f0162065405680ab0c42001400b80a905ea40948fb846905de120c4c340b18122005c19e8005032200a41c681630086007c0ca898d00ee02c437d86f500fa18846f686630c7e03142b18919019a1fec43b887b10e608c43d983e10f7a4e0c81740c5812202c403e86210cc601dc37d80171bda1bd419e84a3000a0644014838d0086007c0ca898d0a3a58c41e380ab0fba1f84439878508ea0e1407d80831e3e0b640ae8127026222cc2bd82a5122102c6334862100fb06440148043003e065403e4091808606543a5809080ef0654002807701620644014838d0086007c4c68017018a03341e388852c621dac3ef867f015618843c59493021e0374257865b0ce60a9c0ba84df02b61424ae68a13070a3fdc9dd80fa81bb001403b80b10086007c4c680c5019a0d1c16c819100520e340b183c70fba06a406e9561052d03760c8802900ee0e341e387df0f16524c087876b0c4223bcb1880ab110a19fc00b858b0966137c762851100c2110c200838501f5033600f82f10ac50316002807701620644014838d068e010c00f898d002e21dc43c887f0f1643543e68767292648649218ba1078e043c055867f0c4224643b2896f0a4623bca2888f90b1628dc762817509be06ac1ca95cd1c0502c60218017067a57cc048c1910052010c00f898d000a199c334863f0c422e843b588650a460b8ca3e407d931a2e843b588650ac6084c29140778086005c002801f032a01dc03e911b02123c7c8d386671dbe1d2a03ec077002e08940df9107032a064401482d30086007c4c6807d0a460854040c3c702ea1f7a03ec02905a6010c00f898d00fa158c2cd810725b205d443b407d878e221452087df0cfe05d44034077803e00140488005032200a41c681950086007c03e8919122a249c03b859c80fb02a40ca8043003e01f429187d7095d01f600b80a9032200a40ca8005003e02042b1896f0b364b647fa807d10ed020600f87d71276020409a40a9800a0644014838d032a010c00f87950f821d9432d94530fba21cc96c85988123446c9dd810880fb278c0564043800a007c0ca9403008602440e4807d000a007c05489170162149c83540b1800a007c47c89490af61f5c3ed40a9a20e076a03ec0050392010c00b819501220644014838d068e02a41c28dad024e01f40418d9d012619140ae878321aa05d4058862110c64d1438e40b1800a005c0c880290122010c0ca834700fa02a41c28dad0392020c09380930c8a05743c181750f1648643c287e101f20884a1d82cd03560fb4406407d800a0724048807d021102a60028043002e06541a38091003e500c0ee8e9e8123001400b8195008603141a380a9003e07242a280b1039602440918da7015a5382058c043000a02c40e48545002e06540628347015214740c88029003e0e146d681272082043c06680ad2051033600281950b1a0ef41a3870f02ce07342e280dd01f64efc06640dd872a0ef400281671b0e096c9e780dd004e1b7c32793b081bb194c33140cd872a03bc09e80ea818b02a40218017037e07140c8800503920e142a28dad012633c409b807d27c102c60718dad03924f02054c043000a007ca0180a9270a07242a240a98a3a010c00b81910052001400f9403032a0d1c48b80a90cfe1a3434a93290d32250c9d840a9802e064401482f5021e048c820838528bd010e0028017032200a41c683bd032a007c34985550e76229c06e82ff128237dc1a984870fca19a41ad80ad2bc607044a583c30fbe1e2ca49810f0de2137a00bc005003e005c06681910152010c0589403077a1cec06e82ff0bba089c74f86691b86173c2f380f709be46fc6d640b1808600140c8802902c6005c0668195059e007c0588563123220b42918791249e08c43c487fb10e6445c3e4817d126e221c47c858b0a6a12cc2cd86ab08aa4e1405085f48163064401480050162214c4128921052e160c29640b1803e00140c889890051010e06680430e7602c417f4043800a007c0ca8191005206d40f0894b059e0f1c2f68e7f008502a600b80cd0152001400f81d10cc63c7c11281b5032a19a439d898d0c7e064401482cf0189078648c8e331059074600b8191005200140668195003e1884ac282ff131a1dac02a40a9802e0334002801f045608b488d835b021246e4054863903a102a60668195003e0014a01898d223604240c880290cc63d6407d80ab2c6202a2066c1950582001400f801706860334a019107039215140edc64520d503360668005003e252c1c6800d1cfe0f1c021d0cb0085033600281e0802f001400f8191005203340ca81db001a005c15381e183fe246200bc0170f89076e0ed8195032200a400f8555131a07843e28e7f0ec907860ed8195003e15544c68005019a)))) (q (q (ReplayFast.packedGroup 6 0xcfc5109463036a013a02fc0030e8e0cfc43a851d000a259c3888055033200a433380150c42017440985cb1eb215c42c78b9d08f2491c07d810f01065294a49405580060cfc00a954505560d7435c95328063005431080bb005200c4028805500060cdc00a8001139e1d1c40986671b8607e418587050d861972028c8b7000500c60028031071e015a018c003000a0a8402b401580060014334874700ae000c33487470e76031401880150cc618fc002813b015214cc2c1872710e6017c0288172802b1b2419b801503e256ac15f8dc12239017e00186690e761d1c0548663000a14cc0628337127a477404886b510110146002805e8063000c33487470e76198c31f800d027602a4ab0872710e600c4062800500a2017e014838902822022028c0030e8e1cec06282b9066e46b2018c0030cd21d1c0028051024e015c00186690e76198c31f813b01520e04ab0872710ee43549f58003027619a439d87470152198c31f95610e4e21fc3b380c5066e001401886f51c36477402f4031800604ec334873b0e8e02a4331863f2ac21c9c43f8767018a0cdc00280310e12023c35e80a100bf24f402f809102e502868988a592a7d014600186690e8e1cec06283370cc60014028881901420ecc328865503e21264112822b0bde55cc9a485b524ae0afcabb86f509bd028602880030cd21d1c39d800500eb01d4002805701370374054409181920e641a785c70305017e0028fc11011014600186690e8e1cec06283371f2d00c69c0809a800700c405a805100060ec43a180b10052140c02f80cb0cae193c32992fb012216242598bc1108a1cd42de8635080636dc8e387fd01f205c2048c0a1000a259c0a380911f0e077c3d340cb8e86199a02fc0b500061d0c33380b10052014400280a100be04dc3a7880881430014471405f80a202d405880290006028432b805f01210286329864f0e860014a09810f039a2b640138967028e1a347d94091800a24f202fc003016a140c32b805125f6193c0dc8743016200a4002813700be02444b587a7108a077c52a80a1202d017e1d8800511721e9c02f81df0d321a9c3738f870e6a241427f901c817700140cc8056816b001428b8051018a001447183a70a6622e4968887721aa02ec46c80d30052258405a8ba10c42278c1ec8668816b1e2c90c80051012032c05a40bb800a02ea069c05103320312065c38d071e1e2c86a9219174202ac31084831d6a09441248fc50f7a47dc157833922dd017e002833907b21e9c0ef896d202e284c3e540518006032c0cc8029065a0e3c02f82b9000200148b78050819702cc058802900be001400180011172040487a40b3800a2362058c1990005017e00180050332388c0b6405190ee0dc2018c003000a06640b64003800600360028056800703bc054800500060eec32b800d024200c4028813701624574438876707960aa43d38a4702be4d3a028c381000a25341e387df21aa039a018c5732242450445a400d801a0e041e080ef015200140288029006214a44a6929280a3000c00683c101de02a400280cb1b261f0c02f80b310da051c1a180d327923b4c8db80b101e6092c7c095a92372014492340b381de02a400680030f86364c06585710cae00144fa85590902458c8dc85450c8a0b7c2998809021203dc2bc405f9b26032c32b8005024e259c436811f0bae2f9c523828c800700341c080ef0152001400183c70fbe017c29480291b2602cc08b83c101de02a40068381078e1f7c29480290196364c069886d076e046439c87350cbe502c2a28645208d046600293070c4222e486f88d881a700144b3814706863e22059cd9301964bb44da93e50c72034c4e18233046e15140c281190292042202fc3c10702001400183c70fbe435445c82f72212190c46c400d87020f0407780a9000a16240a984b3078e1f7c86a800d024215cc091805f01664574ac88621016203241cc81fd04d9017e07780a90b12059438784b30ae615a422c80cb1b26115c08b88b501a6390431d805f09a220d476241238b1206bc4fa86cb21ce039c065886081cf02c48ae8136801b039c1e080ef0152048c1c0800502a60f1c3ef90d50fba1ec425985890e1e00c41db8f5511a61b540b285730c7e193c329865f0ad204d49d5800d027a1ff4092845d014a0d2400c8f291c0a272c10287d105023fd209ec4b90cfe43b2092c0050ffa009c1a788e722ba0d42073c3c1000a06841e080ef0152039c25985890e1e05942b98569026a049209bc00511cd04d6065915281cf03bc05480050b12048407389f5026a032c06482f6826b0f040908125a7560d0c8144121878201da073c3c101de02a4091872d0da21b2c25985890e1e05942b980e702424a7c0bb817910c2029a073c3c101de02a42b981230966001409293ab01ce40b481282ad0a02408c2468090824b03bc054858902ca1c3c259857305c215a2091c4b30b121c3c002903122c2385407381a101f205dc0bf80cb1d4e3da42b48155290a454c82691ff0e61045e002800d054a2022083c38107464dd2080d0ff06e103be1e0871f07021d2c1d1800501ba0f1c3ef90d511720d1431f86650c421dac38b80290d0a0e7446c40eb854e038e00287a681bb0e0400280dd0a6624f4325834481bb031403b8381000a037431f834481bb43a400288090766) (q (ReplayFast.packedGroup 6 0x116428a804b10064e74082802281b304c453640cf890e1022029c08312f901460568422802742cc846816f2145000e0018053001a0404009804f00a2003472e912d24724aec02b81c3096603648eb82ed05ce0894b414053801a47a40804013801a004c2dc85e7247203b2009c00d00aa015c067801327421082009c84d23d203b489992b110c6089c009805312ee0542080c01101d9000e006802f1cba000a05cc00d0212003407c802f2266012443182cd04d602e418640c7848e213c063401192d2001c259809100da06cc2b4811308121ed40078010818f091c0639092805f00bc080411d802e22b208cd0c7217208ec855402f805e08ec0c0907c805f42141039094802301b401781b3002222f208bc04b02d643e2074c5e5027d036625980d8816b03a441080b4822b42f4850823b2161040684490ad02de4262000c217000103ce120800081e30b5400040ef863e0002075c2bd000103a6b3a800081cf0a2c00040e586ea0002071c307000103762fe8000805f00bc00040d9a49a000206ac14d0001034e23680008027004c00040d184360002067c9310001033610480008197257400040c983160002062c9d50001030648f8000817714e400040b58e7a0002059cd8f000102c67248000815f227c00040ad831a0002054ca4d0001028e45780008143435c000409b9ce60002048c58500010216298800080fb14fc00040778a7a000203ac537000101b62b5800080bf1d04000405b8b0e000202bc745000101563a4800080a31694000404f8b420002025c56d0001010e2cf80008053001c1724027833e000200cc7f90001005e0cb8000802b066c000400d8b4e0002002d43d0cbe21d2001c0010b4e0422000c02701ea006400281a1002e000400a800301e2003439d80290d72295c34480432331003600c80010019009e0138017003200146d5404383ae12a2013c0010032000c00b80270052003600a8005001a02a449e80eb03ce14ca018c07110b5009e0288027002e006400a8003018a1cec1f2901f045200a434483410e0900a639d901f0525009e00b80190006009c062873b07ca407c11495dd0521009e00b839500060ae41989423004e00a40688043116e00c2021c00300025934002833100321b1c03a83268063005c00c81b104da032403b40298062023400180012c9a005442d86630c42005c52b80010032263400280290ed6015a018c027002e000c1988fcb2c9a0ae4a118395002e006400a8003012a01c4036807301a24b7404d8042804f005c00183311f9600540138095065201c4271402780061b2429d81ea802f005c0018019004e03140028646804f005c00a8019000202b400180050e76229c108807c802f005400c8001015a000c00b873b114e009c8dc81d30912098444c4027800a033200bc017004e006400080150006158c3fd882d06e606248dc81d509125a8c07640178002009c00280a9127a005c2994027802a038a00cc003003200c43a383b11b9a1a740cc870f07ca27241c8901f0b9e08a401391512a8612d41b6804b0a9a13840a58fb880630054001801901820664014838d0e8e0ec46e6800512c20004471893d11b204bc042811504621efa00cc0030e8e199c0008015000a18fc018801901c603640548905000a238c0ef947b2b3500660018747000200544e7833514b6006400a80050fa61e9a00cc3ab05420cd402786c703321d1c4e7885b2cda51e400c800f01f611c406a404f86ba11dc6ec83228063000c3a38031009e1704048833b00be1c12027c0310c26000c3a3804f00b60cec6e6863d274217a47eb404f8062005402a81d5009d0156001803107aa1d1c02a85350e0501560cc8029071a00c431080548123000c3a380150dd62724027c001002a038c09780b3000a0dcc49e404391f2166c02180c720b90006001804f05d60014000809103c6031408e81a081230244001804f05d6031400286630c7e028406782d3068a0032050c00500520b3c05781152ca21e2c3ef8057000604ecb294091809e00c628f80028003000c02782eb0002147c06240018006013c04882eb0002028419882b90062026c07280e901460e5c47940a18002001402b80030002001409d80a1019e05ca050c003009e0bac16980a92ac25084a6e4091809e198c32880a10005013e0018621009e211c06281e3033200a41c680b301220454b28867f290502460278003108e03140488005028e259c0cc802903c602cc0fb952f0a3a02c416f824d048a3e82058c0910006013c42380c50e8e188402e866706ae07640f28dc30e0608fc31e81ad0cf605a2048c04f0006211c06287470122199c6e180a18caa173a048c04f0006211c06287470cce000c29a804f108e03143a3819900521884309870309e6121c3af84de809f000c310804f0063000400640158062000c00a8621009f04ec9324031802a000c018804f067a024406282ab0d725772048c003009e0cf401880150332140c1c781e30e8e373401495850cce370c1b2863f00be1c1417984f3021e524c3c58877000a145c471959b1209017e3498002809f00c400a86210006003419f8747033200a41c6804f0e0a015633f871d10de0f3492780b2809f015400187471b86199c00a8603009e50f401385e50a6a0562027c0030d7619e433a805f000600140cc80290e8e) (ReplayFast.packedGroup 6 0x18f2015c077001a00aa004c00d001200cc03b802b810a00aa01ec07702e100ce004800d002e021403b84d10066033a004c00d00ee021c03e802700ee021408e80f701f200f490a8095005a011c2c881a5207e3e9c79f8f05210a419c7bc80990496178c1a48009058e06f201ed03f00ee021408e80f701f2003400f805900e200e67d38f3f1e0a421484a90130bfe026413d803b01b5007e039801e806720647bd402b84ba199a014c07300a1003e03b84d1001a005c04280cf001e20640248a35003e13440428077002e00340678819009200f411e8eae804b01dc00680430cd2188402e80288047416c0b79060803f4344333401b801a19a2008cf7702de3dd2002c09900d5000e0018011000a39743348011000a007c8f480b9003e004400282470006005c72e913323d203e4012826b1641001600b845f0022007c001804901f200ac2ab805b260e179c00281ed00fe006c0198039015e008a01cc033002e007c123804a8067006c0088003009203dc00f80f900564c1c2f38557000a07b4099807f23d20adc00b845f033a1bcc0118033031e3c12019c011003e47a416880990072092c9cd87750ef61e74019823b20223e8c13d964880673f1c94390b28047004407b801f026647a415b80f90f463c2c01188ab0496411a011c5e1217d006e008801f000a47a400b801b033a055c0018011009203e401593070036013c38186930cfe007c2f38557000a07b403f862100b6005401380170576008c19b8033196a544c5684033918e0e0486e83c680472f845dc8a7b0746221200dc0110006012407b801f01f200ac98385e70aae00140f6807f009e016c2bb8015004e47a401f811d068e008c3ec801b06ce18fc1338079057601840198bb8807f00ac027803f00f3091c861403f8056013c333863f002203e49838639000a016c2bb80f7002a009c00b801f23d2046401f832f00c200cc08240619ada35e412f8640807f00fc14388c70101006e00880030092001403f8060800b004407c802b260e013c02d8557002e006c002807903f2022203cc02b009e01e43858005002e155c02d801101f24c1c00d820b0c42007c8f480f7004e089492081b513ce025c309865d0c7217cc04d80bf0096190205fcc33191a0954692409b8022007c8f482b7048e15843208f0f1e3a407204bc02b009e01e43858061802e018203cc005002e00ac2ab805b009e004407c93070036000c2f3855d0ab60054013801f00f2025c04d80afa422180c030409b812e009c00a802b0ab61574027801101f24c1c00185e7002e155c02d801b000a01e407b801f243e495ca9f806123ba1cba04bc02b009e004407c9307002e155c02d801b000a182c044c1f11de501e638681a30d2618cc30b839b0632204a002c02b009e199c00f8011002e00ac2ab805b009e03e4983801b0116000c2f380f7000a1c2c03c8097020206b203cc02b009e007c00b81471f62007c00880170056013c07b91e900f2091c320800a80f300ac02d8027039e007c00a801716ca0204044401b800600440248015003e47a404a811d00e2199c00d80050e1641ac0b0804b84be2e32002c0050db9006e19386130c0603c432e9039003500ce06b94dc8057004407c8003002e012c00f809b000e00ac057866300ae1884239805d1bce15a425b84b50b6a05ec008801f23d20454001804901ee0adc00a802700c201c430580950066087c06f827f0aa5018600880f700c20a74008801f23d2045415b8079092209f459a4079853a35ac1378c8c80c3004407b829d003e47a406382471e4e2cca015c02b0136004407c865f015e18fc00a8027002e007c8f4807925be09ac0304079802e007c076906a805718fc04d801101f200540138017003e47a4001808b00de01c4057865f00ae01e41a386dd02c23e5c04480bf0fe222541c68025005502fe0e7808116c9022606c8ac281030dfc0404079802203e4025865f090a115c4678057015e03dc0138017003e47a403c81b7064e16e4011823303da03b401287a3160101e602b865f015e18fc00880f9002a009c00b801f23d2000c91391dd0fe22254030c02506f20e340158b1911762c9a015cc331832283461f4023869237ac1a3401f8122000c008801f01d6001c0258f190966064c2b4847908ae198c03080f10031007e00f8091002a000c008804909663c6400b8095000e008c8998225011203740088003009202442598f19002e001c01184090326095a011c0911e32012408b80b51c2e449200fc4b3000600440248071012a01e40f8801f004644940fa923901b9008e0018011009201c404a807903e207d400f809101d6012c05f8023000e12ec6da84572472006406e802b01a901e60088003009201c404a809109661aac28981f924710046008800300f203ec8fa8109248a198a082c015002e009c5b48b3f2a4e2992080c2c3028e1b7408684d70979037e06f8c97018e324206fcb35018e2a846498f2b18d90046001807901f602442598007021206cc23d801080f3000c07a8109253a01e41b780111caa024400380de81db097c12380ec81bf198c259847881b7036c09481ee81b7069c3a8877f01b501ae247806704f6216406f81310f021fdc03540ed80ae2e32001c0ed005e01cc0808061246e000c3334101805e03b403980f9099a061c95d855f0ab2))) (q (ReplayFast.packedGroup 6 0x4afc1b5401f804e0094001801510d2299200cc003004e009400a8a6510d2009c012802d16ca00e443783cd004e00945b08091002a29940018031008a01b405684b3020a579ca499219072a043c05580d32c961a3400f865f03621074a7980dd0032023404980f7108647f436b829d038e449c1df80a6803f12cc048806d003d00e6013802516c200b45b28091002a2994001802b21ea490c5d0915d167e19fc3108b190142028c08d803901f2010420f810880732244b258103056500b60138025000600c45b5802b0b024bd443b878b21aa00545328163071a2e8490c806d08d62294255861f16c1009600a8381007a0e8c015800300da00fc0a183c70fbe0094434963112ca02ec5bd84630072165a012c02b07460e041e387e10f0a1f7c86a87dd10e6050c0018a6d01220094023804d009600b4762404d8966046c09c80d31182298a025c0c3008203cc5344047896601b4a2480fb0cfe020c26e84d9021e4eb405a403f805600f400a803f0d0a0e041d18300807f29846ef8f2b0fbe02ec5a3403d800600c401e801514e500f60018031005601141ac8b4d10d22e043a78b27072a00f43ef8a13220255b459d81bf162202ec1538b8f0a4e40f201ec003006201141ac8b4d10d22e043a78b2714aa0e541c09453078e2d741418389003b007411a80bd006a224c026402b808a005453880030062009c5b48e53172a21a45bf802b0073160c005402b80da0e041e383e700562592016c6991216002a012c02d002e00541c083a3004a29c41e380bb0fbd009600b8015070203d404883a3078e1f7c86a806d096602eca24867f0d0a532c5308a6901e65644310801f83fa0aca005c027007e009400b800b015a00e2005c03d004a272401f86e5004a016c01e8047126a039c0258343015a005c0a3803101821c3c027800b003e371c7c484bf237211ec23c821880970094056803d002e016c023893501ce051c17e96030096000402d870f01f2052443084b5022d012e012805b007a24d40738031015a030400b81470012002e0058b82807b00f40188047004a02b4025404f802e2c7a01ec03f004a02b401e404b8cce491400280870021011e01280ad004e005c0018031007200fe01f804580fa00b4001402580ae009401fc017170d009602f8055004a00f600b803997062d8c18d8b88804b00e40068025000500e600b805516c500960188025002e2e22012c01707460e041e387df00aa00b405d802514d500ce03b91f48063017c02d80b2805b015c016805b019100b601680570cd201f407480c4805b00cc33f802d0662015c3348621006200e401e803f19760e34716403f807a00e4019867f005a0cc400b8b4d06fe015c33486211c5900f601c80570cd200cc33f802d0662188400b803112ca0e3438e886f079a2f6201cc0570cd200b43108015002e00c4539810714c900ce01680571b8601f405486c90346121c304403180ae0cd433480c50bca038a016c057015a01f402b80d1005a027c3348017002a02c46e18621028e180ca1e82d700ba08fc33d91df007a038401880390066098c11a80f904ca0ddc14a9385020e2e3c098829b162100f603e8057004e02c431f8015002e0344019803f16d500b600b80a90cfe00b401e8057004e19a400a86212a1a299201ec0a900ae0f040588dc300fa1c2c349814b068218146d8402d802a02ac01680170073015c01c803300fa02c431f86690c42009c068803d020e00fe532807d16ca566cab28877056201b43c58b3f0216524a01ec02716d629cc74d8057203e00e4019807d01de02c40688b8f026201ec0368b4d1cb60cf41ca812d1b2244d48ef403380ae19a4310802700662d7201cc057015900ce0838b4e805b015c01680ad0063015c33480b12742172c8d586e30bca02a2016c0ab01ca15648b1402b88c6165a012cb63170e0e8c1c083c70fbe43548849449168a19fc065400980123a52011c24f1d95007e7c98f9102de3e3a004c0091f45004e7478f77047a3de2008c00d216e0034848800f82de429a004c23d1f4d001685b90a7047a3b2a000c005004a01dc03e80270022008c00f80f7010a0474002800f099a115c2af8483001a000403892151c8a1794333803105ae0c2c1d98a4f064a1a341a4400180ee01f4013801100460014007800100ee009c00680110012001400b89c91606021400f8005001e003403e8077023a03dc01380110046199c4e48e6d0b220024139865504a648449238013242a016401c8009041a02747884023868e008c833401f8022003401e4011801e003404280771caa00a407d400f810a01dc007800d248a199a007c0f9001a01dc0b8802500090026015903e800b01dc03e8027001a00240078085023a03dc07c801f010e00140168045008e16440d2803f02de199c01180111f3e40cc77d8f3905f603fc24780330eaa40341398030807f02140078005008e16440d28045005a01dc0068087003e03e407b811d0012004483e85e31e7a3bf47d184670132018c07f8ffd07ed00160078077012a01c40068087010a007c07c80f7023a00140044033891e026442c4005a14e05bc819900d1f3e3bec0028f3880470d1c011402ba06605bc81b400f801a009c021807d00ee01b401584cf097e1344899800f062e121c1a48347048603ec208836106c615a405286650c2a) (q (ReplayFast.packedGroup 4 0x8bc008829f0256004e2d98202801f001c22290a6800f00040098007001e42da003c001000e424403781930031004e0378050801702b492b400980123d3c853848f0015002607c8f110002110c7d8907701ee42dc84890531e9e00ec233809900260024810401380c609ec06d85ab051e36643f54009a46a03349104001800200a40094001801202b4009801d0002006a00ec0ad0831006e0038e570033000c02484bf00860f5c33440139d9642dc127909100061344029401180ce123c0dd4009802200ba000c0030032102c1ad8043003e00044e98d8b00363a62000c01f08160064001835b09a2004c16e8309000206d4165822d044e0074197831306223b2400b800909e22d1a00ec35b0006007433386691eb200cc07d401f88160064001835b09a2004c0008043047a398472f801b045a089c0a78009002e3ef200dc00322660b9400d4019800600040458019032612fc0478043003e001c1eb401f8036000a00ec00d00050066001840b002100560138025003e2d8400a8a6500321d3c58c4019804a009c00e8b65000600c45b58019074e2d3c1d48b2d046a00d44498045015a04142e190e302720ad200ec027004a007c5b0800300622dac00c83a7169e0ea4596802b005a2cfc00a8a65060a1d3c58c839514aa0072016c6852212) (ReplayFast.packedGroup 3 0x5c00080770029000600180050006003400090b700464242002c00d000d00060008003001a001c0024001800611040068000800f42dc008800701ee03e400180930012414c78880990016429c033848f20ee00840079021051209ec903400b800e000c00b80f70012002c7be80f91e2200dc008809908864244233907705320b6c3f787f320421de40d38065016e04443ad401181ee3d3a003d0b701f2001a007c5f30bfe4a5c81040078032003c003844700ea023400b80f7028a3d3c07e8067091e4244788803b08ce02640088013053d006607b800f1f62001c22380f9216e01a47a7848f21223c4401d84670132)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39015 : (runProg 6 (evenMask 217) (s39015,get4 s39015 0) p39015).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1.H1 := by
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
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
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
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
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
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
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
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
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3907 := (m.poolC true [14] [16, 32] 1 0 (by decide))
  have Z3919 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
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
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4629 := (m.poolC true [38, 47] [16] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5926 := (m.poolC false [43] [12, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [63] [12, 60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [10, 23] [12] 0 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6289 := (m.poolC false [10, 63] [12] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6397 := (m.poolC false [17, 63] [12] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 23] [12] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6445 := (m.poolC false [18, 63] [12] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [12] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [58, 63] [12] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  intro h12 h15 h28 h46 h52 h62 h64 h72 h76 h80 h88 h103 h104 h106 h116 h120
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u126 := (R u62 Z3158 62)
  have good : Claims4 f s39015 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3675,(R Z7578 u28 28),(R u1 Z3 1)⟩,⟨Z983,Z4550,Z983,Z983⟩,⟨(R u106 Z1753 106),Z5438,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R Z2600 u52 52),(R Z6445 u64 64),(R Z2600 u52 52),(R Z2600 u52 52)⟩⟩,⟨⟨Z139,(R Z3907 u15 15),(R Z7740 u64 64),Z139⟩,⟨Z1160,Z5088,Z1160,Z1160⟩,⟨(R Z1972 u104 104),Z5550,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u62 Z2947 62),(R Z6688 u64 64),(R u62 Z2947 62),(R u62 Z2947 62)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4220 u15 15),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1380,(R Z5193 u15 15),Z1380,Z1380⟩,⟨Z2223,(R Z5682 u103 103),Z2223,Z2223⟩,⟨Z3097,(R Z7008 u64 64),Z3097,Z3097⟩⟩,⟨⟨(R u80 Z713 80),Z4388,(R u80 Z713 80),(R u80 Z713 80)⟩,⟨(R u62 (R u29 Z1504 29) 62),(R Z5284 u15 15),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u45 Z2394 45),Z5974,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3385,(R Z7309 u28 28),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3737,(R (R (R Z7622 u52 52) u64 64) u116 116),(R u65 Z28 65)⟩,⟨Z1029,(R Z4592 u103 103),Z1029,Z1029⟩,⟨(R Z1812 u103 103),Z5464,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2734,(R (R (R Z6512 u28 28) u52 52) u116 116),Z2734,Z2734⟩⟩,⟨⟨(R u65 Z227 65),Z4139,(R (R Z7783 u52 52) u116 116),(R u65 Z227 65)⟩,⟨(R Z1199 u88 88),(R Z5107 u103 103),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2035,Z5587,Z2035,Z2035⟩,⟨Z3006,(R (R Z6818 u28 28) u88 88),Z3006,Z3006⟩⟩,⟨⟨(R u106 Z504 106),(R Z4251 u15 15),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1407,(R Z5216 u15 15),Z1407,Z1407⟩,⟨Z2248,Z5722,Z2248,Z2248⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7094 u64 64),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),Z4430,(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u29 Z1555 29),Z5330,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u80 Z2471 80),Z6066,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3498,(R Z7362 u104 104),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3773,(R (R Z7662 u88 88) u104 104),(R u1 Z45 1)⟩,⟨Z1091,(R Z4632 u103 103),Z1091,Z1091⟩,⟨Z1846,Z5500,Z1846,Z1846⟩,⟨Z2801,Z6552,Z2801,Z2801⟩⟩,⟨⟨Z283,Z4167,(R (R Z7821 u52 52) u116 116),Z283⟩,⟨(R u93 Z1293 93),(R Z5130 u103 103),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u106 Z2165 106),Z5612,(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨Z3031,(R (R Z6862 u64 64) u104 104),Z3031,Z3031⟩⟩,⟨⟨Z558,Z4296,Z558,Z558⟩,⟨(R Z1460 u76 76),(R Z5237 u15 15),(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨(R u106 Z2282 106),Z5760,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R u120 Z3298 120),(R Z7148 u104 104),(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩,⟨⟨Z921,Z4472,Z921,Z921⟩,⟨Z1606,(R Z5374 u103 103),Z1606,Z1606⟩,⟨(R u113 Z2510 113),(R (R Z6212 u52 52) u116 116),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3561,(R Z7503 u88 88),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3866,(R (R (R Z7699 u28 28) u52 52) u116 116),(R u1 Z92 1)⟩,⟨Z1139,(R Z5060 u15 15),Z1139,Z1139⟩,⟨Z1928,Z5526,Z1928,Z1928⟩,⟨(R u120 (R (R Z2888 u88 88) u116 116) 120),(R (R (R Z6608 u52 52) u104 104) u116 116),(R u120 (R (R Z2888 u88 88) u116 116) 120),(R u120 (R (R Z2888 u88 88) u116 116) 120)⟩⟩,⟨⟨(R (R Z325 u8 8) u15 15),(R Z4199 u15 15),(R (R Z325 u8 8) u15 15),(R (R Z325 u8 8) u15 15)⟩,⟨Z1346,Z5156,Z1346,Z1346⟩,⟨(R u106 Z2187 106),Z5646,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨Z3050,(R Z6958 u64 64),Z3050,Z3050⟩⟩,⟨⟨Z618,(R Z4338 u103 103),Z618,Z618⟩,⟨(R u93 Z1487 93),(R Z5259 u15 15),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2323 109),Z5806,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3333,(R Z7231 u88 88),Z3333,Z3333⟩⟩,⟨⟨Z943,Z4520,Z943,Z943⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5407,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2531 49),(R (R Z6380 u52 52) u116 116),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3616,(R Z7538 u64 64),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3690,(R Z7586 u28 28),(R u1 Z11 1)⟩,⟨Z988,(R Z4558 u103 103),Z988,Z988⟩,⟨Z1761,Z5445,Z1761,Z1761⟩,⟨(R u113 Z2615 113),(R (R Z6464 u88 88) u104 104),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z164 u8 8),Z3938,(R (R Z7748 u52 52) u116 116),(R Z164 u8 8)⟩,⟨Z1170,Z5092,Z1170,Z1170⟩,⟨(R Z1976 u104 104),Z5556,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u106 Z2975 106),Z6751,(R u106 Z2975 106),(R u106 Z2975 106)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4229 u15 15),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1384 u28 28),(R Z5199 u15 15),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨Z2231,Z5697,Z2231,Z2231⟩,⟨(R Z3102 u116 116),(R (R Z7015 u64 64) u104 104),(R Z3102 u116 116),(R Z3102 u116 116)⟩⟩,⟨⟨(R u80 Z757 80),Z4401,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u29 Z1508 29),(R (R Z5291 u15 15) u103 103),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2420 109),(R Z5988 u28 28),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3451,(R (R Z7332 u28 28) u88 88),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3756,(R (R (R (R Z7637 u28 28) u52 52) u88 88) u116 116),(R u65 Z32 65)⟩,⟨(R Z1039 u116 116),Z4602,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R Z1817 u103 103),(R Z5473 u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u62 Z2752 62),(R Z6526 u28 28),(R u62 Z2752 62),(R u62 Z2752 62)⟩⟩,⟨⟨Z244,Z4144,(R Z7790 u64 64),Z244⟩,⟨Z1212,Z5114,Z1212,Z1212⟩,⟨(R (R Z2056 u8 8) u56 56),Z5593,(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,⟨Z3011,(R Z6830 u28 28),Z3011,Z3011⟩⟩,⟨⟨(R u12 Z515 12),Z4262,(R u12 Z515 12),(R u12 Z515 12)⟩,⟨Z1411,(R Z5222 u15 15),Z1411,Z1411⟩,⟨Z2259,(R Z5729 u103 103),Z2259,Z2259⟩,⟨(R Z3237 u61 61),(R (R Z7107 u28 28) u88 88),(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4436,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1568 29),Z5347,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R Z2482 u104 104),Z6086,(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3512,(R (R Z7376 u64 64) u104 104),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3813,(R Z7668 u88 88),(R u65 Z65 65)⟩,⟨Z1105,(R Z4648 u103 103),Z1105,Z1105⟩,⟨(R (R Z1865 u104 104) u116 116),Z5510,(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨Z2806,(R Z6568 u64 64),Z2806,Z2806⟩⟩,⟨⟨(R u72 Z287 72),Z4172,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1316,Z5137,Z1316,Z1316⟩,⟨(R u106 Z2173 106),Z5619,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨Z3035,(R (R Z6872 u52 52) u116 116),Z3035,Z3035⟩⟩,⟨⟨(R Z562 u76 76),Z4313,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R Z1465 u76 76),(R Z5242 u15 15),(R Z1465 u76 76),(R Z1465 u76 76)⟩,⟨(R u45 Z2305 45),Z5774,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u120 Z3310 120),Z7154,(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩,⟨⟨Z925,(R Z4483 u103 103),Z925,Z925⟩,⟨(R (R Z1630 u16 16) u64 64),Z5381,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u113 Z2514 113),Z6268,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3572,(R Z7509 u88 88),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3875,(R (R (R Z7711 u28 28) u64 64) u104 104),(R u1 Z103 1)⟩,⟨(R Z1143 u88 88),(R Z5064 u15 15),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1940,Z5532,Z1940,Z1940⟩,⟨(R u120 (R (R (R Z2892 u88 88) u104 104) u116 116) 120),(R (R Z6630 u52 52) u116 116),(R u120 (R (R (R Z2892 u88 88) u104 104) u116 116) 120),(R u120 (R (R (R Z2892 u88 88) u104 104) u116 116) 120)⟩⟩,⟨⟨(R u72 Z332 72),(R Z4204 u15 15),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1350,Z5162,Z1350,Z1350⟩,⟨Z2198,Z5657,Z2198,Z2198⟩,⟨(R (R Z3075 u28 28) u64 64),(R (R Z6974 u88 88) u104 104),(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4352,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1491 93),(R Z5265 u15 15),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2328 109),(R Z5823 u103 103),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3341,(R (R Z7237 u64 64) u88 88),Z3341,Z3341⟩⟩,⟨⟨Z957,(R Z4524 u103 103),Z957,Z957⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5418,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2555 113),(R Z6400 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3620,(R Z7551 u64 64),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3703,(R (R Z7599 u52 52) u116 116),(R u65 Z20 65)⟩,⟨Z995,Z4569,Z995,Z995⟩,⟨Z1783,Z5451,Z1783,Z1783⟩,⟨(R u49 Z2682 49),(R Z6484 u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u72 Z180 72),(R Z4124 u15 15),(R (R (R Z7758 u52 52) u64 64) u116 116),(R u72 Z180 72)⟩,⟨Z1190,Z5097,Z1190,Z1190⟩,⟨Z1987,(R Z5563 u103 103),Z1987,Z1987⟩,⟨Z2987,(R Z6767 u88 88),Z2987,Z2987⟩⟩,⟨⟨(R u12 Z460 12),(R Z4234 u15 15),(R u12 Z460 12),(R u12 Z460 12)⟩,⟨Z1394,(R Z5207 u15 15),Z1394,Z1394⟩,⟨Z2236,(R Z5709 u103 103),Z2236,Z2236⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R (R Z7026 u52 52) u64 64) u116 116),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u80 (R u72 Z805 72) 80),Z4410,(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨(R u93 Z1528 93),(R Z5304 u15 15),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2435,Z6034,Z2435,Z2435⟩,⟨Z3456,(R Z7344 u28 28),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3761,(R (R (R Z7642 u28 28) u64 64) u88 88),(R u1 Z37 1)⟩,⟨(R u29 Z1044 29),Z4612,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1822,Z5480,Z1822,Z1822⟩,⟨(R u120 Z2764 120),Z6534,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z264,Z4151,(R (R (R Z7804 u52 52) u104 104) u116 116),Z264⟩,⟨(R u29 Z1255 29),Z5118,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2107 u42 42),Z5599,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3018,(R Z6834 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u12 Z522 12),Z4276,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨Z1443,(R Z5226 u15 15),Z1443,Z1443⟩,⟨(R u106 Z2269 106),Z5742,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z3258,(R Z7113 u88 88),Z3258,Z3258⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4449,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1583 93),Z5357,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2497 49),Z6134,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3536,(R (R (R Z7387 u52 52) u64 64) u116 116),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3842,(R (R (R Z7675 u52 52) u88 88) u116 116),(R u65 Z69 65)⟩,⟨Z1114,Z4683,Z1114,Z1114⟩,⟨(R (R Z1870 u104 104) u116 116),Z5515,(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R u120 Z2817 120),Z6576,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z292,Z4186,Z292,Z292⟩,⟨(R Z1333 u28 28),Z5142,(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R u106 Z2177 106),(R Z5626 u103 103),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z3042,(R Z6906 u28 28),Z3042,Z3042⟩⟩,⟨⟨(R u12 Z569 12),Z4322,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u29 Z1473 29),(R Z5248 u15 15),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2315 109),Z5782,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3319,(R Z7176 u88 88),Z3319,Z3319⟩⟩,⟨⟨Z929,Z4496,Z929,Z929⟩,⟨(R u80 Z1642 80),Z5387,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u113 Z2518 113),Z6350,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3589,(R Z7513 u28 28),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3879,(R (R (R Z7718 u28 28) u52 52) u116 116),(R u65 Z117 65)⟩,⟨(R Z1147 u88 88),(R Z5070 u15 15),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R Z1948 u46 46),Z5537,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u49 Z2902 49),(R (R Z6656 u52 52) u116 116),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z352 u103 103),(R Z4210 u15 15),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1355,(R Z5169 u103 103),Z1355,Z1355⟩,⟨Z2209,(R Z5664 u103 103),Z2209,Z2209⟩,⟨Z3081,(R Z6979 u88 88),Z3081,Z3081⟩⟩,⟨⟨(R (R Z693 u16 16) u46 46),Z4369,(R (R Z693 u16 16) u46 46),(R (R Z693 u16 16) u46 46)⟩,⟨(R u93 Z1495 93),(R Z5271 u15 15),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 (R u106 Z2360 106) 109),(R Z5831 u103 103),(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,⟨Z3357,(R Z7243 u28 28),Z3357,Z3357⟩⟩,⟨⟨Z967,Z4532,Z967,Z967⟩,⟨(R Z1734 u42 42),(R Z5423 u103 103),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R Z2574 u116 116),Z6410,(R Z2574 u116 116),(R Z2574 u116 116)⟩,⟨Z3639,(R (R (R Z7556 u52 52) u64 64) u116 116),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3719,(R (R Z7612 u52 52) u116 116),(R u65 Z24 65)⟩,⟨(R (R Z1013 u28 28) u52 52),Z4588,(R (R Z1013 u28 28) u52 52),(R (R Z1013 u28 28) u52 52)⟩,⟨Z1789,Z5458,Z1789,Z1789⟩,⟨(R u113 Z2719 113),(R (R Z6502 u28 28) u104 104),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u1 Z195 1),Z4132,(R (R Z7776 u52 52) u116 116),(R u1 Z195 1)⟩,⟨(R Z1195 u88 88),Z5103,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2001,Z5576,Z2001,Z2001⟩,⟨Z2999,(R (R Z6800 u52 52) u116 116),Z2999,Z2999⟩⟩,⟨⟨(R u106 Z492 106),(R Z4242 u15 15),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1401,(R Z5211 u15 15),Z1401,Z1401⟩,⟨Z2240,Z5716,Z2240,Z2240⟩,⟨(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),(R Z7083 u88 88),(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u80 (R u72 Z817 72) 80),Z4422,(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨(R u93 Z1534 93),Z5317,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R (R (R Z2458 u16 16) u46 46) u64 64),Z6050,(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R (R Z2458 u16 16) u46 46) u64 64)⟩,⟨Z3491,(R Z7348 u28 28),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3765,(R Z7655 u88 88),(R u1 Z41 1)⟩,⟨(R u93 Z1077 93),(R Z4627 u103 103),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1829,(R Z5487 u103 103),Z1829,Z1829⟩,⟨(R u120 Z2776 120),Z6542,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R Z270 u8 8),(R Z4158 u103 103),(R (R Z7817 u64 64) u104 104),(R Z270 u8 8)⟩,⟨(R u93 Z1281 93),Z5124,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2121 109),Z5605,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3026,(R Z6847 u64 64),Z3026,Z3026⟩⟩,⟨⟨Z554,Z4290,Z554,Z554⟩,⟨Z1450,(R Z5232 u15 15),Z1450,Z1450⟩,⟨Z2274,(R Z5753 u103 103),Z2274,Z2274⟩,⟨Z3263,(R (R Z7131 u52 52) u116 116),Z3263,Z3263⟩⟩,⟨⟨Z906,Z4458,Z906,Z906⟩,⟨(R u93 Z1593 93),Z5367,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2506 113),(R Z6168 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3547,(R Z7490 u28 28),Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z88,Z3854,(R (R Z7689 u28 28) u104 104),Z88⟩,⟨Z1120,Z4707,Z1120,Z1120⟩,⟨(R u109 Z1906 109),Z5521,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2828,(R Z6600 u64 64),Z2828,Z2828⟩⟩,⟨⟨Z319,(R Z4194 u15 15),Z319,Z319⟩,⟨Z1342,Z5148,Z1342,Z1342⟩,⟨(R u106 Z2183 106),Z5638,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨Z3046,Z6950,Z3046,Z3046⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z4330,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z5253 u15 15),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2319 109),(R Z5793 u103 103),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3325,Z7206,Z3325,Z3325⟩⟩,⟨⟨Z933,Z4515,Z933,Z933⟩,⟨(R u80 Z1651 80),(R Z5394 u103 103),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u49 Z2527 49),(R Z6360 u28 28),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3596,(R (R Z7521 u28 28) u64 64),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3883,(R (R Z7732 u28 28) u64 64),(R u65 Z127 65)⟩,⟨Z1152,(R Z5080 u103 103),Z1152,Z1152⟩,⟨Z1967,(R Z5543 u103 103),Z1967,Z1967⟩,⟨(R u113 Z2933 113),(R (R Z6664 u52 52) u116 116),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),(R Z4215 u15 15),(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨Z1359,Z5182,Z1359,Z1359⟩,⟨Z2213,Z5675,Z2213,Z2213⟩,⟨Z3088,(R Z6987 u28 28),Z3088,Z3088⟩⟩,⟨⟨(R u80 Z709 80),Z4378,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨Z1500,(R (R Z5277 u15 15) u103 103),Z1500,Z1500⟩,⟨(R u45 Z2383 45),Z5861,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3375,(R (R (R Z7266 u52 52) u104 104) u116 116),Z3375,Z3375⟩⟩,⟨⟨Z971,Z4536,Z971,Z971⟩,⟨(R u106 Z1749 106),Z5430,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u49 Z2588 49),(R (R Z6428 u52 52) u116 116),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3649,(R Z7571 u88 88),Z3649,Z3649⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3680,(R (R Z7580 u28 28) u104 104),(R u1 Z4 1)⟩,⟨Z984,Z4551,Z984,Z984⟩,⟨(R u106 Z1755 106),Z5440,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u113 Z2612 113),(R Z6448 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z141,Z3919,(R Z7741 u104 104),Z141⟩,⟨Z1161,Z5089,Z1161,Z1161⟩,⟨(R Z1973 u104 104),(R Z5551 u103 103),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u62 Z2957 62),Z6694,(R u62 Z2957 62),(R u62 Z2957 62)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4222 u15 15) u103 103),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1381 u28 28),(R Z5194 u15 15),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2224,(R Z5686 u103 103),Z2224,Z2224⟩,⟨(R Z3099 u116 116),(R Z7009 u104 104),(R Z3099 u116 116),(R Z3099 u116 116)⟩⟩,⟨⟨Z722,(R Z4390 u103 103),Z722,Z722⟩,⟨(R u29 Z1505 29),(R (R Z5286 u15 15) u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2396 45),Z5976,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3433,(R (R Z7314 u52 52) u116 116),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3738,(R (R Z7634 u28 28) u88 88),(R u65 Z29 65)⟩,⟨(R Z1036 u88 88),Z4597,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R Z1813 u103 103),(R Z5465 u103 103),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u62 Z2742 62),(R Z6516 u28 28),(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨(R u65 Z232 65),Z4140,(R (R Z7784 u52 52) u116 116),(R u65 Z232 65)⟩,⟨Z1202,Z5109,Z1202,Z1202⟩,⟨Z2041,Z5588,Z2041,Z2041⟩,⟨Z3007,(R Z6822 u88 88),Z3007,Z3007⟩⟩,⟨⟨(R u106 Z505 106),(R Z4252 u15 15),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1408,(R Z5217 u15 15),Z1408,Z1408⟩,⟨(R u12 Z2249 12),Z5724,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7096 u28 28),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z830,Z4432,Z830,Z830⟩,⟨(R u29 Z1557 29),Z5331,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u80 Z2474 80),(R (R Z6078 u52 52) u116 116),(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3501,(R (R Z7364 u52 52) u116 116),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3774,(R (R Z7663 u88 88) u104 104),(R u65 Z62 65)⟩,⟨Z1095,(R Z4639 u103 103),Z1095,Z1095⟩,⟨Z1848,Z5502,Z1848,Z1848⟩,⟨Z2802,Z6554,Z2802,Z2802⟩⟩,⟨⟨(R u72 Z284 72),Z4168,(R (R (R Z7822 u52 52) u64 64) u116 116),(R u72 Z284 72)⟩,⟨(R u93 Z1299 93),Z5132,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u106 Z2166 106),Z5614,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z3032,(R (R Z6863 u52 52) u116 116),Z3032,Z3032⟩⟩,⟨⟨(R Z559 u76 76),Z4302,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R Z1462 u76 76),(R Z5238 u15 15),(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨Z2285,(R Z5763 u103 103),Z2285,Z2285⟩,⟨(R u120 Z3299 120),(R Z7150 u104 104),(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩,⟨⟨Z922,Z4475,Z922,Z922⟩,⟨(R (R Z1627 u16 16) u28 28),Z5376,(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,⟨(R u113 Z2511 113),(R Z6232 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3563,(R Z7505 u88 88),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3868,(R Z7703 u28 28),(R u1 Z99 1)⟩,⟨Z1140,(R Z5061 u15 15),Z1140,Z1140⟩,⟨Z1934,Z5527,Z1934,Z1934⟩,⟨(R u120 (R (R (R Z2889 u88 88) u104 104) u116 116) 120),(R Z6612 u104 104),(R u120 (R (R (R Z2889 u88 88) u104 104) u116 116) 120),(R u120 (R (R (R Z2889 u88 88) u104 104) u116 116) 120)⟩⟩,⟨⟨(R u72 Z328 72),(R Z4201 u15 15),(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z1347,(R Z5157 u103 103),Z1347,Z1347⟩,⟨(R u106 Z2188 106),Z5651,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨Z3051,(R Z6959 u88 88),Z3051,Z3051⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4349,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1488 93),(R (R Z5260 u15 15) u103 103),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2324 109),Z5808,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3335,(R (R (R Z7232 u52 52) u88 88) u116 116),Z3335,Z3335⟩⟩,⟨⟨Z946,(R Z4521 u103 103),Z946,Z946⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5409,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2532 49),Z6384,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3617,(R (R (R Z7540 u52 52) u104 104) u116 116),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3691,(R (R Z7587 u28 28) u64 64),(R u1 Z14 1)⟩,⟨Z989,(R Z4560 u103 103),Z989,Z989⟩,⟨Z1765,(R Z5446 u103 103),Z1765,Z1765⟩,⟨(R u113 Z2616 113),(R (R (R Z6470 u52 52) u88 88) u116 116),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u72 Z173 72),Z3963,(R Z7753 u64 64),(R u72 Z173 72)⟩,⟨Z1172,Z5093,Z1172,Z1172⟩,⟨Z1980,Z5558,Z1980,Z1980⟩,⟨Z2976,(R Z6752 u88 88),Z2976,Z2976⟩⟩,⟨⟨(R u65 Z447 65),(R Z4230 u15 15),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1385 u28 28),(R (R Z5200 u15 15) u103 103),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨Z2233,Z5699,Z2233,Z2233⟩,⟨(R Z3103 u116 116),(R (R Z7016 u52 52) u116 116),(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩,⟨⟨(R u80 Z758 80),Z4402,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u62 (R u29 Z1509 29) 62),(R Z5298 u15 15),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u109 Z2421 109),(R (R Z6006 u52 52) u116 116),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3452,(R Z7336 u88 88),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3758,(R (R Z7638 u28 28) u88 88),(R u65 Z34 65)⟩,⟨(R (R Z1040 u88 88) u116 116),Z4603,(R (R Z1040 u88 88) u116 116),(R (R Z1040 u88 88) u116 116)⟩,⟨Z1818,Z5475,Z1818,Z1818⟩,⟨(R u62 Z2754 62),(R (R Z6529 u28 28) u64 64),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z247,Z4146,(R Z7796 u64 64),Z247⟩,⟨(R (R Z1224 u8 8) u56 56),Z5115,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨Z2083,Z5595,Z2083,Z2083⟩,⟨Z3012,(R (R Z6831 u28 28) u104 104),Z3012,Z3012⟩⟩,⟨⟨(R u12 Z516 12),Z4266,(R u12 Z516 12),(R u12 Z516 12)⟩,⟨Z1412,(R Z5223 u15 15),Z1412,Z1412⟩,⟨(R u12 Z2260 12),(R Z5731 u103 103),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3242,(R Z7108 u88 88),Z3242,Z3242⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4438 u103 103),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1580 93),Z5351,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2490 49),(R Z6100 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3524,(R (R Z7377 u52 52) u116 116),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3820,(R Z7669 u88 88),(R u65 Z66 65)⟩,⟨Z1107,Z4675,Z1107,Z1107⟩,⟨(R Z1866 u104 104),Z5511,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2807,(R Z6570 u104 104),Z2807,Z2807⟩⟩,⟨⟨(R u72 Z288 72),Z4178,(R u72 Z288 72),(R u72 Z288 72)⟩,⟨Z1327,Z5138,Z1327,Z1327⟩,⟨(R u106 Z2174 106),Z5620,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨Z3037,(R (R (R Z6873 u52 52) u64 64) u116 116),Z3037,Z3037⟩⟩,⟨⟨(R Z563 u76 76),Z4314,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u29 Z1468 29),(R Z5244 u15 15),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R (R (R u45 Z2312 45) u46 46) u61 61),Z5776,(R (R (R u45 Z2312 45) u46 46) u61 61),(R (R (R u45 Z2312 45) u46 46) u61 61)⟩,⟨(R Z3313 u126 126),Z7156,(R Z3313 u126 126),(R Z3313 u126 126)⟩⟩,⟨⟨Z926,Z4490,Z926,Z926⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),(R Z5382 u103 103),(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2515 113),(R (R Z6270 u52 52) u116 116),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3574,(R Z7510 u88 88),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3876,(R (R (R Z7712 u28 28) u52 52) u116 116),(R u1 Z104 1)⟩,⟨(R Z1144 u88 88),(R (R Z5065 u15 15) u103 103),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1943,Z5533,Z1943,Z1943⟩,⟨Z2893,(R (R Z6632 u52 52) u116 116),Z2893,Z2893⟩⟩,⟨⟨(R u72 Z334 72),(R Z4205 u15 15),(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1352,Z5164,Z1352,Z1352⟩,⟨Z2199,Z5658,Z2199,Z2199⟩,⟨(R (R (R Z3077 u28 28) u52 52) u64 64),(R Z6975 u88 88),(R (R (R Z3077 u28 28) u52 52) u64 64),(R (R (R Z3077 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4358,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1492 93),(R Z5267 u15 15),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 (R u106 Z2356 106) 109),(R Z5825 u103 103),(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,⟨Z3351,(R Z7239 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z959,Z4529,Z959,Z959⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5419,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2556 113),(R Z6401 u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3632,(R (R Z7552 u52 52) u116 116),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3704,(R (R (R Z7606 u52 52) u104 104) u116 116),(R u65 Z21 65)⟩,⟨Z1001,Z4572,Z1001,Z1001⟩,⟨Z1785,Z5453,Z1785,Z1785⟩,⟨(R u113 Z2708 113),(R (R Z6489 u64 64) u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u72 Z186 72),Z4126,(R Z7769 u104 104),(R u72 Z186 72)⟩,⟨Z1191,Z5099,Z1191,Z1191⟩,⟨Z1996,(R Z5565 u103 103),Z1996,Z1996⟩,⟨(R u106 Z2988 106),(R Z6768 u28 28),(R u106 Z2988 106),(R u106 Z2988 106)⟩⟩,⟨⟨(R u12 Z470 12),(R Z4235 u15 15),(R u12 Z470 12),(R u12 Z470 12)⟩,⟨Z1395,(R Z5208 u15 15),Z1395,Z1395⟩,⟨Z2237,Z5711,Z2237,Z2237⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7042 u28 28),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u80 Z807 80),Z4417,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u93 Z1529 93),(R Z5306 u15 15),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨Z2440,Z6036,Z2440,Z2440⟩,⟨Z3458,(R (R Z7345 u28 28) u104 104),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3762,(R (R (R Z7646 u52 52) u88 88) u116 116),(R u1 Z38 1)⟩,⟨Z1065,Z4619,Z1065,Z1065⟩,⟨Z1823,(R Z5482 u103 103),Z1823,Z1823⟩,⟨Z2770,Z6536,Z2770,Z2770⟩⟩,⟨⟨Z265,Z4152,(R (R (R Z7805 u52 52) u104 104) u116 116),Z265⟩,⟨(R u29 Z1266 29),(R Z5119 u103 103),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u109 (R u106 Z2110 106) 109),(R Z5600 u103 103),(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨Z3019,(R Z6837 u28 28),Z3019,Z3019⟩⟩,⟨⟨Z528,Z4278,Z528,Z528⟩,⟨Z1444,(R (R Z5227 u15 15) u103 103),Z1444,Z1444⟩,⟨(R u106 Z2270 106),Z5744,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3259,(R Z7121 u28 28),Z3259,Z3259⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4450,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1590 93),Z5358,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2498 49),Z6136,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3540,(R Z7396 u64 64),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3845,(R (R (R (R Z7677 u52 52) u64 64) u88 88) u116 116),(R u65 Z70 65)⟩,⟨Z1116,Z4690,Z1116,Z1116⟩,⟨Z1871,Z5516,Z1871,Z1871⟩,⟨(R u120 Z2818 120),(R (R Z6578 u52 52) u116 116),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨Z293,Z4187,Z293,Z293⟩,⟨Z1335,Z5143,Z1335,Z1335⟩,⟨(R u106 Z2179 106),(R Z5627 u103 103),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨Z3043,(R Z6921 u28 28),Z3043,Z3043⟩⟩,⟨⟨(R u12 Z574 12),Z4325,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u29 Z1475 29),(R Z5249 u15 15),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2316 109),Z5787,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3320,(R Z7177 u28 28),Z3320,Z3320⟩⟩,⟨⟨Z930,Z4502,Z930,Z930⟩,⟨(R u80 Z1644 80),Z5389,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u113 Z2519 113),(R Z6354 u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3591,(R (R (R Z7516 u28 28) u52 52) u116 116),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3880,(R (R (R Z7720 u28 28) u52 52) u116 116),(R u65 Z118 65)⟩,⟨Z1148,(R Z5072 u15 15),Z1148,Z1148⟩,⟨Z1956,Z5539,Z1956,Z1956⟩,⟨(R u49 Z2907 49),(R (R Z6658 u52 52) u116 116),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R u72 Z380 72),(R Z4211 u15 15),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1356,(R Z5171 u103 103),Z1356,Z1356⟩,⟨Z2210,Z5667,Z2210,Z2210⟩,⟨Z3082,(R (R Z6981 u64 64) u88 88),Z3082,Z3082⟩⟩,⟨⟨(R (R Z694 u16 16) u46 46),Z4370,(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨(R u93 Z1496 93),(R Z5272 u15 15),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 (R u106 Z2362 106) 109),(R Z5836 u103 103),(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩,⟨Z3359,(R (R Z7247 u28 28) u64 64),Z3359,Z3359⟩⟩,⟨⟨Z968,Z4533,Z968,Z968⟩,⟨Z1735,Z5425,Z1735,Z1735⟩,⟨Z2575,Z6412,Z2575,Z2575⟩,⟨Z3641,(R Z7563 u64 64),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3722,Z7614,(R u65 Z25 65)⟩,⟨Z1017,(R Z4589 u103 103),Z1017,Z1017⟩,⟨Z1791,Z5459,Z1791,Z1791⟩,⟨(R u113 Z2720 113),(R (R Z6504 u28 28) u104 104),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u1 Z201 1),Z4134,Z7778,(R u1 Z201 1)⟩,⟨(R Z1196 u88 88),Z5104,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2003,Z5578,Z2003,Z2003⟩,⟨Z3000,(R Z6807 u28 28),Z3000,Z3000⟩⟩,⟨⟨(R u106 Z495 106),(R Z4243 u15 15),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1402,(R Z5212 u15 15),Z1402,Z1402⟩,⟨Z2241,(R Z5717 u103 103),Z2241,Z2241⟩,⟨(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R Z7084 u28 28),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u80 (R u72 Z818 72) 80),Z4425,(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨(R Z1552 u126 126),(R Z5319 u103 103),(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),(R Z6056 u88 88),(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,⟨Z3493,(R Z7351 u28 28),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3767,(R (R Z7659 u64 64) u88 88),(R u1 Z42 1)⟩,⟨(R u93 Z1082 93),(R Z4628 u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1831,Z5494,Z1831,Z1831⟩,⟨Z2779,Z6544,Z2779,Z2779⟩⟩,⟨⟨(R u72 Z275 72),(R Z4159 u103 103),(R (R Z7818 u52 52) u116 116),(R u72 Z275 72)⟩,⟨(R u93 Z1286 93),Z5126,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2122 109),Z5607,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3028,(R (R Z6850 u52 52) u116 116),Z3028,Z3028⟩⟩,⟨⟨Z555,Z4293,Z555,Z555⟩,⟨Z1452,(R Z5234 u15 15),Z1452,Z1452⟩,⟨Z2276,Z5755,Z2276,Z2276⟩,⟨(R u120 Z3295 120),Z7138,(R u120 Z3295 120),(R u120 Z3295 120)⟩⟩,⟨⟨Z907,Z4465,Z907,Z907⟩,⟨(R u93 Z1594 93),Z5368,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2507 113),(R Z6190 u28 28),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3553,Z7492,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3855,(R (R (R Z7691 u28 28) u52 52) u116 116),(R u1 Z89 1)⟩,⟨Z1127,Z4708,Z1127,Z1127⟩,⟨(R u109 Z1917 109),Z5522,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2831,(R Z6602 u104 104),Z2831,Z2831⟩⟩,⟨⟨(R (R Z321 u8 8) u15 15),(R Z4195 u15 15),(R (R Z321 u8 8) u15 15),(R (R Z321 u8 8) u15 15)⟩,⟨Z1343,(R Z5149 u103 103),Z1343,Z1343⟩,⟨(R u106 Z2184 106),Z5640,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨Z3047,Z6952,Z3047,Z3047⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),Z4332,(R (R (R u12 Z588 12) u16 16) u28 28),(R (R (R u12 Z588 12) u16 16) u28 28)⟩,⟨(R u93 Z1484 93),(R Z5255 u15 15),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2320 109),(R Z5795 u103 103),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3327,(R (R Z7209 u52 52) u116 116),Z3327,Z3327⟩⟩,⟨⟨Z934,Z4517,Z934,Z934⟩,⟨(R Z1654 u88 88),(R Z5396 u103 103),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2528 49),Z6362,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3613,(R (R Z7525 u52 52) u116 116),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3884,(R Z7733 u104 104),(R u65 Z128 65)⟩,⟨Z1154,Z5082,Z1154,Z1154⟩,⟨Z1968,Z5545,Z1968,Z1968⟩,⟨(R u113 Z2934 113),(R (R Z6666 u52 52) u116 116),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),(R Z4216 u15 15),(R (R (R u72 Z402 72) u88 88) u104 104),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨Z1360,Z5184,Z1360,Z1360⟩,⟨Z2214,Z5677,Z2214,Z2214⟩,⟨Z3090,(R (R Z6995 u52 52) u116 116),Z3090,Z3090⟩⟩,⟨⟨(R u80 Z710 80),Z4380,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u29 Z1501 29),(R Z5279 u15 15),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2384 45),Z5867,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3378,(R (R Z7271 u64 64) u104 104),Z3378,Z3378⟩⟩,⟨⟨Z979,Z4542,Z979,Z979⟩,⟨Z1750,Z5431,Z1750,Z1750⟩,⟨(R u49 Z2589 49),Z6434,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3651,(R (R (R Z7572 u52 52) u88 88) u116 116),Z3651,Z3651⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3684,(R Z7581 u28 28),(R u1 Z5 1)⟩,⟨Z985,Z4552,Z985,Z985⟩,⟨(R u106 Z1756 106),Z5442,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u113 Z2613 113),(R (R Z6449 u28 28) u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u12 Z149 12),Z3931,(R (R (R Z7742 u52 52) u104 104) u116 116),(R u12 Z149 12)⟩,⟨Z1167,Z5090,Z1167,Z1167⟩,⟨(R Z1974 u104 104),Z5553,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u62 Z2959 62),(R Z6708 u64 64),(R u62 Z2959 62),(R u62 Z2959 62)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4223 u15 15) u103 103),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1382 u28 28),(R Z5196 u15 15),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨Z2225,Z5693,Z2225,Z2225⟩,⟨(R Z3100 u116 116),(R (R (R Z7010 u52 52) u104 104) u116 116),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R u80 Z755 80),(R Z4392 u103 103),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u29 Z1506 29),(R (R Z5287 u15 15) u103 103),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2409 109),Z5978,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3434,(R Z7321 u28 28),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3739,(R (R (R Z7635 u28 28) u88 88) u104 104),(R u65 Z30 65)⟩,⟨(R (R Z1037 u88 88) u116 116),Z4600,(R (R Z1037 u88 88) u116 116),(R (R Z1037 u88 88) u116 116)⟩,⟨(R Z1814 u103 103),Z5468,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u62 Z2743 62),(R Z6522 u28 28),(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨(R u65 Z233 65),Z4142,(R (R Z7785 u52 52) u116 116),(R u65 Z233 65)⟩,⟨Z1203,Z5110,Z1203,Z1203⟩,⟨(R Z2052 u8 8),Z5589,(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨Z3008,(R (R (R Z6823 u52 52) u88 88) u116 116),Z3008,Z3008⟩⟩,⟨⟨(R Z506 u76 76),Z4254,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1409,(R Z5219 u15 15),Z1409,Z1409⟩,⟨(R u12 Z2251 12),(R Z5726 u103 103),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7099 u104 104),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4434,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1564 29),(R Z5332 u103 103),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u80 Z2477 80),(R (R Z6080 u52 52) u116 116),(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3505,(R Z7369 u64 64),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3784,(R (R (R Z7666 u64 64) u88 88) u104 104),(R u65 Z63 65)⟩,⟨Z1096,(R Z4640 u103 103),Z1096,Z1096⟩,⟨Z1853,Z5507,Z1853,Z1853⟩,⟨Z2804,Z6556,Z2804,Z2804⟩⟩,⟨⟨(R u72 Z285 72),Z4170,(R Z7829 u64 64),(R u72 Z285 72)⟩,⟨Z1304,Z5133,Z1304,Z1304⟩,⟨(R u106 Z2170 106),Z5616,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z3033,(R Z6868 u64 64),Z3033,Z3033⟩⟩,⟨⟨(R Z560 u76 76),Z4310,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R Z1463 u76 76),(R (R Z5239 u15 15) u103 103),(R Z1463 u76 76),(R Z1463 u76 76)⟩,⟨(R Z2293 u76 76),(R Z5765 u103 103),(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨(R u120 Z3307 120),(R (R Z7151 u64 64) u104 104),(R u120 Z3307 120),(R u120 Z3307 120)⟩⟩,⟨⟨Z923,Z4479,Z923,Z923⟩,⟨(R (R Z1628 u28 28) u64 64),Z5377,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u113 Z2512 113),(R Z6245 u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3564,(R (R (R Z7506 u52 52) u88 88) u116 116),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3873,(R (R Z7704 u28 28) u64 64),(R u1 Z100 1)⟩,⟨Z1141,(R Z5062 u15 15),Z1141,Z1141⟩,⟨Z1936,Z5529,Z1936,Z1936⟩,⟨(R u120 (R (R Z2890 u88 88) u104 104) 120),(R (R Z6626 u64 64) u104 104),(R u120 (R (R Z2890 u88 88) u104 104) 120),(R u120 (R (R Z2890 u88 88) u104 104) 120)⟩⟩,⟨⟨(R u72 Z329 72),(R Z4202 u15 15),(R u72 Z329 72),(R u72 Z329 72)⟩,⟨Z1348,Z5159,Z1348,Z1348⟩,⟨Z2189,Z5654,Z2189,Z2189⟩,⟨Z3052,(R (R Z6971 u28 28) u88 88),Z3052,Z3052⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4350,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1489 93),(R Z5262 u15 15),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2325 109),Z5810,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3337,(R Z7233 u88 88),Z3337,Z3337⟩⟩,⟨⟨Z953,(R Z4522 u103 103),Z953,Z953⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5411,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2553 113),Z6392,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3618,(R (R Z7546 u52 52) u116 116),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3696,(R (R Z7591 u52 52) u116 116),(R u1 Z18 1)⟩,⟨Z990,Z4567,Z990,Z990⟩,⟨Z1770,Z5448,Z1770,Z1770⟩,⟨(R u113 Z2617 113),(R (R (R Z6472 u52 52) u88 88) u116 116),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u72 Z174 72),(R Z4122 u15 15),(R (R Z7756 u52 52) u116 116),(R u72 Z174 72)⟩,⟨Z1186,(R Z5094 u103 103),Z1186,Z1186⟩,⟨Z1983,(R Z5560 u103 103),Z1983,Z1983⟩,⟨(R u106 Z2982 106),(R Z6753 u28 28),(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨Z455,(R Z4231 u15 15),Z455,Z455⟩,⟨Z1388,(R Z5202 u15 15),Z1388,Z1388⟩,⟨Z2234,Z5701,Z2234,Z2234⟩,⟨(R Z3104 u116 116),Z7017,(R Z3104 u116 116),(R Z3104 u116 116)⟩⟩,⟨⟨Z769,Z4403,Z769,Z769⟩,⟨(R u62 (R u29 Z1510 29) 62),(R Z5300 u15 15),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u109 Z2424 109),(R (R Z6008 u52 52) u116 116),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3454,(R (R Z7342 u64 64) u88 88),Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z35,Z3759,(R (R Z7639 u28 28) u88 88),Z35⟩,⟨(R (R Z1041 u88 88) u116 116),Z4604,(R (R Z1041 u88 88) u116 116),(R (R Z1041 u88 88) u116 116)⟩,⟨Z1819,Z5476,Z1819,Z1819⟩,⟨(R Z2757 u56 56),(R (R Z6530 u28 28) u64 64),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z255,Z4147,(R (R (R Z7797 u52 52) u104 104) u116 116),Z255⟩,⟨(R (R Z1227 u8 8) u56 56),Z5116,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u45 Z2095 45),Z5597,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z3016,(R Z6832 u28 28),Z3016,Z3016⟩⟩,⟨⟨(R u12 Z520 12),Z4270,(R u12 Z520 12),(R u12 Z520 12)⟩,⟨Z1440,(R Z5224 u15 15),Z1440,Z1440⟩,⟨(R u12 Z2261 12),Z5738,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3244,(R (R Z7110 u88 88) u104 104),Z3244,Z3244⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4445,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1581 93),Z5353,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2493 49),Z6114,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3528,(R Z7382 u64 64),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3823,(R (R Z7672 u64 64) u88 88),(R u65 Z67 65)⟩,⟨Z1108,Z4676,Z1108,Z1108⟩,⟨(R (R Z1867 u104 104) u116 116),Z5512,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R Z2810 u56 56),(R Z6572 u104 104),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R u72 Z289 72),Z4179,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R Z1328 u28 28),Z5139,(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R u106 Z2175 106),Z5622,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨Z3038,(R Z6883 u64 64),Z3038,Z3038⟩⟩,⟨⟨Z564,Z4318,Z564,Z564⟩,⟨(R u29 Z1469 29),(R Z5246 u15 15),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2313 109),Z5778,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3317,(R Z7157 u64 64),Z3317,Z3317⟩⟩,⟨⟨Z927,Z4494,Z927,Z927⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),Z5384,(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2516 113),(R (R Z6272 u52 52) u116 116),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3575,(R (R Z7511 u64 64) u88 88),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3877,(R Z7716 u28 28),(R u65 Z115 65)⟩,⟨(R Z1145 u88 88),(R Z5067 u15 15),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R Z1945 u46 46),(R Z5534 u103 103),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u49 Z2895 49),Z6636,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z340,(R Z4206 u15 15),Z340,Z340⟩,⟨Z1353,(R Z5166 u103 103),Z1353,Z1353⟩,⟨Z2203,Z5660,Z2203,Z2203⟩,⟨(R (R (R Z3078 u28 28) u52 52) u64 64),(R (R (R Z6976 u52 52) u88 88) u116 116),(R (R (R Z3078 u28 28) u52 52) u64 64),(R (R (R Z3078 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z671,Z4366,Z671,Z671⟩,⟨(R u93 Z1493 93),(R Z5268 u15 15),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2357 109),(R Z5827 u103 103),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3352,(R (R Z7240 u28 28) u104 104),Z3352,Z3352⟩⟩,⟨⟨Z960,Z4530,Z960,Z960⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5420,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2557 113),(R Z6402 u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3633,(R (R Z7553 u52 52) u116 116),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3716,(R Z7608 u104 104),(R u65 Z22 65)⟩,⟨(R Z1010 u28 28),Z4579,(R Z1010 u28 28),(R Z1010 u28 28)⟩,⟨Z1787,Z5455,Z1787,Z1787⟩,⟨(R u113 Z2713 113),(R (R Z6490 u64 64) u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z191 u76 76),Z4128,(R (R (R Z7770 u52 52) u104 104) u116 116),(R Z191 u76 76)⟩,⟨Z1192,Z5101,Z1192,Z1192⟩,⟨Z1998,Z5572,Z1998,Z1998⟩,⟨(R u106 Z2992 106),(R (R Z6773 u52 52) u116 116),(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨(R u12 Z471 12),(R Z4236 u15 15),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1396,(R Z5209 u15 15),Z1396,Z1396⟩,⟨Z2238,Z5712,Z2238,Z2238⟩,⟨(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64),(R Z7057 u28 28),(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z4418,(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R u93 Z1531 93),(R Z5311 u15 15),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R Z2456 u46 46) u64 64),Z6046,(R (R Z2456 u46 46) u64 64),(R (R Z2456 u46 46) u64 64)⟩,⟨Z3488,(R Z7346 u28 28),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3763,(R Z7653 u88 88),(R u1 Z39 1)⟩,⟨(R u93 Z1070 93),Z4620,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1825,(R Z5483 u103 103),Z1825,Z1825⟩,⟨(R u120 Z2772 120),(R Z6538 u104 104),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z267,Z4155,(R (R (R Z7806 u52 52) u104 104) u116 116),Z267⟩,⟨(R u29 Z1267 29),Z5121,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u109 (R u106 Z2115 106) 109),Z5602,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨Z3020,(R Z6840 u104 104),Z3020,Z3020⟩⟩,⟨⟨Z550,Z4280,Z550,Z550⟩,⟨Z1446,(R Z5229 u15 15),Z1446,Z1446⟩,⟨(R u106 Z2271 106),Z5746,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z3260,(R (R (R Z7122 u28 28) u52 52) u116 116),Z3260,Z3260⟩⟩,⟨⟨Z883,Z4451,Z883,Z883⟩,⟨(R u93 Z1591 93),Z5364,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2502 49),(R (R Z6146 u52 52) u116 116),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3545,(R Z7397 u64 64),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3847,(R (R Z7686 u64 64) u88 88),(R u65 Z71 65)⟩,⟨Z1117,Z4699,Z1117,Z1117⟩,⟨(R u45 Z1873 45),Z5518,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u120 Z2820 120),(R (R Z6580 u52 52) u116 116),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z298,Z4188,Z298,Z298⟩,⟨Z1336,Z5145,Z1336,Z1336⟩,⟨(R u106 Z2180 106),(R Z5629 u103 103),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z3044,(R Z6947 u88 88),Z3044,Z3044⟩⟩,⟨⟨(R u12 Z580 12),Z4326,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u29 Z1477 29),(R (R Z5250 u15 15) u103 103),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2317 109),(R Z5790 u103 103),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3321,(R Z7203 u88 88),Z3321,Z3321⟩⟩,⟨⟨Z931,Z4503,Z931,Z931⟩,⟨Z1645,(R Z5391 u103 103),Z1645,Z1645⟩,⟨(R u113 Z2521 113),(R Z6356 u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3593,(R Z7517 u28 28),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3881,(R (R (R Z7721 u28 28) u52 52) u116 116),(R u65 Z125 65)⟩,⟨Z1149,Z5075,Z1149,Z1149⟩,⟨Z1957,Z5541,Z1957,Z1957⟩,⟨(R u113 Z2921 113),(R (R Z6660 u52 52) u116 116),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),(R Z4212 u15 15),(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨Z1357,Z5178,Z1357,Z1357⟩,⟨Z2211,(R Z5672 u103 103),Z2211,Z2211⟩,⟨Z3084,(R Z6985 u28 28),Z3084,Z3084⟩⟩,⟨⟨(R (R Z695 u16 16) u46 46),Z4374,(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,⟨(R u93 Z1497 93),(R Z5274 u15 15),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2364 109),Z5854,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3372,(R (R Z7251 u52 52) u116 116),Z3372,Z3372⟩⟩,⟨⟨Z969,Z4534,Z969,Z969⟩,⟨(R Z1736 u42 42),Z5426,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u49 Z2586 49),Z6414,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3642,(R (R Z7567 u28 28) u88 88),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3733,(R Z7617 u64 64),(R u65 Z26 65)⟩,⟨Z1018,(R Z4590 u103 103),Z1018,Z1018⟩,⟨Z1799,Z5461,Z1799,Z1799⟩,⟨(R u113 Z2726 113),(R Z6508 u28 28),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4136,(R Z7781 u64 64),(R u65 Z221 65)⟩,⟨(R Z1197 u88 88),Z5105,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2031,Z5580,Z2031,Z2031⟩,⟨Z3004,Z6808,Z3004,Z3004⟩⟩,⟨⟨Z502,(R Z4244 u15 15),Z502,Z502⟩,⟨Z1404,(R Z5213 u15 15),Z1404,Z1404⟩,⟨Z2242,Z5719,Z2242,Z2242⟩,⟨(R u62 (R (R Z3183 u46 46) u61 61) 62),Z7086,(R u62 (R (R Z3183 u46 46) u61 61) 62),(R u62 (R (R Z3183 u46 46) u61 61) 62)⟩⟩,⟨⟨(R u80 Z819 80),Z4426,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨Z1553,Z5321,Z1553,Z1553⟩,⟨(R (R (R Z2461 u16 16) u46 46) u64 64),(R Z6058 u28 28),(R (R (R Z2461 u16 16) u46 46) u64 64),(R (R (R Z2461 u16 16) u46 46) u64 64)⟩,⟨Z3495,(R (R Z7352 u28 28) u64 64),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3769,(R (R Z7660 u88 88) u104 104),(R u1 Z43 1)⟩,⟨(R u93 Z1083 93),(R Z4629 u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1833,Z5496,Z1833,Z1833⟩,⟨(R Z2785 u126 126),(R (R Z6546 u52 52) u116 116),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u72 Z276 72),(R Z4160 u103 103),(R (R Z7819 u52 52) u116 116),(R u72 Z276 72)⟩,⟨(R u93 Z1287 93),Z5127,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2128 109),Z5608,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z3029,(R Z6855 u64 64),Z3029,Z3029⟩⟩,⟨⟨Z556,Z4294,Z556,Z556⟩,⟨Z1454,(R Z5235 u15 15),Z1454,Z1454⟩,⟨(R u106 Z2279 106),Z5756,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3296,(R (R Z7139 u52 52) u116 116),Z3296,Z3296⟩⟩,⟨⟨Z908,Z4466,Z908,Z908⟩,⟨(R u93 Z1595 93),Z5372,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2508 113),(R Z6192 u28 28),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3559,(R (R Z7495 u52 52) u116 116),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3860,(R (R Z7697 u28 28) u104 104),(R u1 Z90 1)⟩,⟨Z1128,(R Z5058 u15 15),Z1128,Z1128⟩,⟨(R Z1920 u103 103),Z5523,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R Z2839 u103 103),(R Z6604 u104 104),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R (R Z322 u8 8) u15 15),(R Z4196 u15 15),(R (R Z322 u8 8) u15 15),(R (R Z322 u8 8) u15 15)⟩,⟨Z1344,Z5152,Z1344,Z1344⟩,⟨(R u106 Z2185 106),Z5642,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨Z3048,(R (R Z6953 u52 52) u116 116),Z3048,Z3048⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),Z4334,(R (R (R u12 Z590 12) u16 16) u28 28),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,⟨(R u93 Z1485 93),(R Z5257 u15 15),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2321 109),Z5802,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3328,(R Z7216 u28 28),Z3328,Z3328⟩⟩,⟨⟨Z936,Z4518,Z936,Z936⟩,⟨Z1659,Z5403,Z1659,Z1659⟩,⟨(R u49 Z2529 49),Z6366,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3614,(R (R Z7533 u52 52) u116 116),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3885,(R (R Z7735 u52 52) u116 116),(R u65 Z129 65)⟩,⟨Z1155,Z5083,Z1155,Z1155⟩,⟨Z1969,Z5546,Z1969,Z1969⟩,⟨Z2942,(R (R Z6668 u52 52) u116 116),Z2942,Z2942⟩⟩,⟨⟨Z406,(R Z4218 u15 15),Z406,Z406⟩,⟨Z1374,Z5186,Z1374,Z1374⟩,⟨Z2215,Z5679,Z2215,Z2215⟩,⟨Z3091,(R (R Z7003 u52 52) u116 116),Z3091,Z3091⟩⟩,⟨⟨(R u80 Z711 80),Z4385,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u29 Z1502 29),(R Z5280 u15 15),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2385 45),Z5926,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3382,(R (R (R Z7282 u52 52) u64 64) u116 116),Z3382,Z3382⟩⟩,⟨⟨Z980,Z4543,Z980,Z980⟩,⟨Z1751,Z5432,Z1751,Z1751⟩,⟨(R u49 Z2590 49),Z6440,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3671,(R Z7576 u88 88),Z3671,Z3671⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3689,(R (R (R Z7582 u28 28) u52 52) u116 116),(R u1 Z8 1)⟩,⟨Z986,Z4556,Z986,Z986⟩,⟨(R u106 Z1758 106),Z5443,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u113 Z2614 113),(R Z6456 u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u12 Z161 12),Z3934,(R (R Z7747 u64 64) u104 104),(R u12 Z161 12)⟩,⟨Z1169,Z5091,Z1169,Z1169⟩,⟨Z1975,Z5554,Z1975,Z1975⟩,⟨(R Z2970 u42 42),(R Z6709 u64 64),(R Z2970 u42 42),(R Z2970 u42 42)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4224 u15 15) u103 103),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1383 u28 28),(R Z5197 u15 15),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2230,Z5695,Z2230,Z2230⟩,⟨Z3101,(R Z7011 u104 104),Z3101,Z3101⟩⟩,⟨⟨(R u80 Z756 80),Z4398,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u62 (R u29 Z1507 29) 62),(R (R Z5289 u15 15) u103 103),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u109 Z2411 109),(R Z5982 u88 88),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3437,(R Z7331 u64 64),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3741,(R (R Z7636 u28 28) u88 88),(R u65 Z31 65)⟩,⟨(R (R Z1038 u88 88) u116 116),Z4601,(R (R Z1038 u88 88) u116 116),(R (R Z1038 u88 88) u116 116)⟩,⟨Z1815,Z5472,Z1815,Z1815⟩,⟨(R u62 Z2751 62),(R Z6524 u28 28),(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨(R u65 Z239 65),Z4143,(R (R (R Z7786 u52 52) u64 64) u116 116),(R u65 Z239 65)⟩,⟨Z1206,Z5112,Z1206,Z1206⟩,⟨(R (R Z2053 u8 8) u56 56),Z5592,(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,⟨Z3009,(R (R Z6828 u64 64) u88 88),Z3009,Z3009⟩⟩,⟨⟨Z512,Z4258,Z512,Z512⟩,⟨Z1410,(R Z5221 u15 15),Z1410,Z1410⟩,⟨(R u12 Z2252 12),(R Z5727 u103 103),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨(R (R Z3235 u61 61) u64 64),Z7100,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4435,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1566 29),Z5335,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u80 Z2480 80),Z6084,(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨Z3506,(R (R (R Z7371 u52 52) u104 104) u116 116),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3811,(R (R (R Z7667 u52 52) u88 88) u116 116),(R u65 Z64 65)⟩,⟨Z1102,(R Z4647 u103 103),Z1102,Z1102⟩,⟨Z1859,Z5509,Z1859,Z1859⟩,⟨Z2805,(R Z6566 u64 64),Z2805,Z2805⟩⟩,⟨⟨(R u72 Z286 72),Z4171,(R Z7832 u64 64),(R u72 Z286 72)⟩,⟨Z1307,Z5135,Z1307,Z1307⟩,⟨(R u106 Z2171 106),(R Z5617 u103 103),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3034,(R (R Z6871 u52 52) u116 116),Z3034,Z3034⟩⟩,⟨⟨(R Z561 u76 76),Z4312,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R Z1464 u76 76),(R Z5241 u15 15),(R Z1464 u76 76),(R Z1464 u76 76)⟩,⟨(R u45 Z2302 45),(R Z5767 u103 103),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u120 Z3308 120),(R (R Z7152 u52 52) u116 116),(R u120 Z3308 120),(R u120 Z3308 120)⟩⟩,⟨⟨Z924,(R Z4482 u103 103),Z924,Z924⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z5379,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2513 113),(R Z6250 u28 28),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3566,(R Z7508 u88 88),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3874,(R (R (R (R Z7706 u28 28) u52 52) u104 104) u116 116),(R u1 Z101 1)⟩,⟨(R Z1142 u88 88),(R Z5063 u15 15),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1937,Z5531,Z1937,Z1937⟩,⟨(R u120 (R (R (R Z2891 u88 88) u104 104) u116 116) 120),(R (R Z6628 u64 64) u104 104),(R u120 (R (R (R Z2891 u88 88) u104 104) u116 116) 120),(R u120 (R (R (R Z2891 u88 88) u104 104) u116 116) 120)⟩⟩,⟨⟨(R u72 Z331 72),(R Z4203 u15 15),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1349,Z5160,Z1349,Z1349⟩,⟨Z2197,(R Z5655 u103 103),Z2197,Z2197⟩,⟨Z3055,(R Z6973 u88 88),Z3055,Z3055⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4351,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1490 93),(R Z5263 u15 15),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2326 109),Z5815,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3339,(R Z7235 u88 88),Z3339,Z3339⟩⟩,⟨⟨Z954,(R Z4523 u103 103),Z954,Z954⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5416,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2554 113),(R Z6397 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3619,Z7547,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3697,(R Z7596 u64 64),(R u65 Z19 65)⟩,⟨Z992,Z4568,Z992,Z992⟩,⟨Z1782,Z5449,Z1782,Z1782⟩,⟨(R Z2626 u116 116),(R Z6476 u88 88),(R Z2626 u116 116),(R Z2626 u116 116)⟩⟩,⟨⟨(R u72 Z179 72),(R Z4123 u15 15),(R (R Z7757 u52 52) u116 116),(R u72 Z179 72)⟩,⟨Z1187,Z5096,Z1187,Z1187⟩,⟨Z1984,(R Z5561 u103 103),Z1984,Z1984⟩,⟨(R u106 Z2986 106),(R (R Z6758 u52 52) u116 116),(R u106 Z2986 106),(R u106 Z2986 106)⟩⟩,⟨⟨Z459,(R Z4232 u15 15),Z459,Z459⟩,⟨Z1389,(R Z5203 u15 15),Z1389,Z1389⟩,⟨Z2235,Z5708,Z2235,Z2235⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7021 u64 64),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z776,Z4404,Z776,Z776⟩,⟨(R u93 Z1527 93),(R Z5302 u15 15),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R Z2433 u103 103),Z6030,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3455,(R Z7343 u28 28),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3760,(R (R Z7641 u28 28) u88 88),(R u1 Z36 1)⟩,⟨Z1042,Z4611,Z1042,Z1042⟩,⟨Z1820,Z5478,Z1820,Z1820⟩,⟨(R u120 Z2763 120),(R (R Z6532 u28 28) u64 64),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z256,Z4148,(R (R Z7802 u64 64) u104 104),Z256⟩,⟨Z1254,Z5117,Z1254,Z1254⟩,⟨(R u45 Z2096 45),Z5598,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z3017,(R (R (R Z6833 u28 28) u52 52) u116 116),Z3017,Z3017⟩⟩,⟨⟨(R u12 Z521 12),Z4274,(R u12 Z521 12),(R u12 Z521 12)⟩,⟨Z1441,(R Z5225 u15 15),Z1441,Z1441⟩,⟨(R u12 Z2262 12),Z5740,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3254,(R Z7111 u88 88),Z3254,Z3254⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4446,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1582 93),(R Z5355 u103 103),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2495 49),Z6130,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3531,(R (R Z7386 u52 52) u116 116),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3830,(R (R (R Z7673 u52 52) u88 88) u116 116),(R u65 Z68 65)⟩,⟨Z1111,Z4682,Z1111,Z1111⟩,⟨(R (R Z1869 u104 104) u116 116),(R Z5513 u103 103),(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R u120 Z2815 120),Z6574,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨Z290,Z4180,Z290,Z290⟩,⟨(R Z1330 u28 28),(R Z5140 u103 103),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u106 Z2176 106),Z5624,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨Z3041,(R Z6905 u88 88),Z3041,Z3041⟩⟩,⟨⟨(R u12 Z567 12),Z4321,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u29 Z1471 29),(R Z5247 u15 15),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2314 109),Z5780,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3318,(R (R (R Z7162 u52 52) u64 64) u116 116),Z3318,Z3318⟩⟩,⟨⟨Z928,Z4495,Z928,Z928⟩,⟨Z1639,Z5385,Z1639,Z1639⟩,⟨(R u113 Z2517 113),(R Z6289 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3578,(R Z7512 u28 28),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3878,(R (R Z7717 u28 28) u64 64),(R u65 Z116 65)⟩,⟨Z1146,(R Z5068 u15 15),Z1146,Z1146⟩,⟨(R Z1946 u46 46),Z5536,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u49 Z2901 49),(R (R Z6654 u52 52) u116 116),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z343,(R Z4207 u15 15),Z343,Z343⟩,⟨Z1354,(R Z5167 u103 103),Z1354,Z1354⟩,⟨Z2204,Z5662,Z2204,Z2204⟩,⟨Z3079,(R Z6977 u88 88),Z3079,Z3079⟩⟩,⟨⟨(R Z692 u16 16),Z4368,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1494 93),(R (R Z5269 u15 15) u103 103),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2359 109),(R Z5829 u103 103),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3353,(R Z7241 u28 28),Z3353,Z3353⟩⟩,⟨⟨Z962,Z4531,Z962,Z962⟩,⟨Z1712,Z5422,Z1712,Z1712⟩,⟨(R u113 Z2558 113),(R Z6406 u28 28),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3635,(R (R Z7555 u52 52) u116 116),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3718,(R (R Z7611 u64 64) u104 104),(R u65 Z23 65)⟩,⟨(R (R Z1011 u28 28) u52 52),Z4580,(R (R Z1011 u28 28) u52 52),(R (R Z1011 u28 28) u52 52)⟩,⟨Z1788,(R Z5456 u103 103),Z1788,Z1788⟩,⟨(R u113 Z2714 113),(R (R Z6492 u64 64) u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z194,Z4130,(R (R Z7775 u64 64) u104 104),Z194⟩,⟨Z1193,Z5102,Z1193,Z1193⟩,⟨Z1999,Z5574,Z1999,Z1999⟩,⟨(R Z2994 u126 126),(R Z6795 u28 28),(R Z2994 u126 126),(R Z2994 u126 126)⟩⟩,⟨⟨Z491,(R Z4241 u15 15),Z491,Z491⟩,⟨Z1400,(R Z5210 u15 15),Z1400,Z1400⟩,⟨Z2239,Z5714,Z2239,Z2239⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),Z7082,(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z4420,(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨(R u93 Z1532 93),Z5313,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R (R Z2457 u16 16) u46 46),Z6048,(R (R Z2457 u16 16) u46 46),(R (R Z2457 u16 16) u46 46)⟩,⟨Z3489,(R (R (R Z7347 u28 28) u52 52) u116 116),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3764,(R (R (R Z7654 u52 52) u88 88) u116 116),(R u1 Z40 1)⟩,⟨(R u93 Z1076 93),(R Z4626 u103 103),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1827,(R Z5485 u103 103),Z1827,Z1827⟩,⟨(R u120 Z2773 120),(R Z6540 u104 104),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R Z269 u8 8),Z4156,(R (R (R (R Z7807 u52 52) u64 64) u104 104) u116 116),(R Z269 u8 8)⟩,⟨Z1278,Z5122,Z1278,Z1278⟩,⟨(R u109 (R u106 Z2116 106) 109),Z5603,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨Z3023,(R (R Z6842 u52 52) u116 116),Z3023,Z3023⟩⟩,⟨⟨Z551,(R Z4282 u103 103),Z551,Z551⟩,⟨Z1448,(R Z5230 u15 15),Z1448,Z1448⟩,⟨Z2273,Z5751,Z2273,Z2273⟩,⟨Z3261,(R (R Z7127 u28 28) u64 64),Z3261,Z3261⟩⟩,⟨⟨Z894,Z4452,Z894,Z894⟩,⟨(R u93 Z1592 93),(R Z5365 u103 103),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2505 49),(R (R Z6148 u52 52) u116 116),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3546,(R Z7489 u88 88),Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z87,Z3850,(R (R Z7687 u64 64) u88 88),Z87⟩,⟨Z1119,Z4700,Z1119,Z1119⟩,⟨(R u109 Z1905 109),Z5520,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u120 Z2822 120),(R Z6598 u64 64),(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨Z300,(R Z4190 u15 15),Z300,Z300⟩,⟨Z1341,Z5147,Z1341,Z1341⟩,⟨(R u106 Z2182 106),(R Z5631 u103 103),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z3045,(R Z6948 u28 28),Z3045,Z3045⟩⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),Z4328,(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨(R u29 Z1478 29),(R Z5252 u15 15),(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u109 Z2318 109),(R Z5791 u103 103),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3323,(R Z7204 u28 28),Z3323,Z3323⟩⟩,⟨⟨Z932,Z4510,Z932,Z932⟩,⟨(R u80 Z1648 80),(R Z5392 u103 103),(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨Z2522,(R Z6358 u28 28),Z2522,Z2522⟩,⟨Z3595,(R Z7520 u28 28),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3882,(R (R (R (R Z7722 u28 28) u52 52) u64 64) u116 116),(R u65 Z126 65)⟩,⟨Z1151,Z5077,Z1151,Z1151⟩,⟨Z1960,Z5542,Z1960,Z1960⟩,⟨(R u113 Z2928 113),(R (R Z6662 u52 52) u116 116),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),(R Z4213 u15 15),(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨Z1358,Z5180,Z1358,Z1358⟩,⟨Z2212,Z5674,Z2212,Z2212⟩,⟨Z3085,(R (R (R Z6986 u28 28) u52 52) u116 116),Z3085,Z3085⟩⟩,⟨⟨(R u80 Z708 80),Z4377,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1499 93),(R Z5276 u15 15),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2382,Z5856,Z2382,Z2382⟩,⟨Z3373,(R (R Z7259 u52 52) u116 116),Z3373,Z3373⟩⟩,⟨⟨Z970,Z4535,Z970,Z970⟩,⟨(R Z1737 u42 42),Z5428,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u49 Z2587 49),(R (R Z6426 u52 52) u116 116),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3645,(R (R Z7570 u88 88) u104 104),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3735,(R (R Z7618 u52 52) u116 116),(R u65 Z27 65)⟩,⟨Z1023,(R Z4591 u103 103),Z1023,Z1023⟩,⟨Z1800,Z5463,Z1800,Z1800⟩,⟨Z2731,(R (R (R Z6510 u28 28) u52 52) u116 116),Z2731,Z2731⟩⟩,⟨⟨(R u65 Z226 65),Z4138,(R (R Z7782 u52 52) u116 116),(R u65 Z226 65)⟩,⟨(R Z1198 u88 88),Z5106,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2032,Z5585,Z2032,Z2032⟩,⟨Z3005,(R (R Z6812 u52 52) u116 116),Z3005,Z3005⟩⟩,⟨⟨(R u106 Z503 106),(R Z4250 u15 15),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1406,(R (R Z5214 u15 15) u103 103),Z1406,Z1406⟩,⟨Z2247,Z5720,Z2247,Z2247⟩,⟨Z3211,(R (R Z7089 u52 52) u116 116),Z3211,Z3211⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z4427,(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨(R u29 Z1554 29),Z5322,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u80 Z2468 80),(R Z6060 u28 28),(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3496,(R (R Z7356 u52 52) u116 116),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3771,(R (R (R (R Z7661 u52 52) u88 88) u104 104) u116 116),(R u1 Z44 1)⟩,⟨(R u93 Z1088 93),(R Z4631 u103 103),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1836,Z5498,Z1836,Z1836⟩,⟨Z2787,(R (R Z6548 u52 52) u116 116),Z2787,Z2787⟩⟩,⟨⟨(R u72 Z277 72),Z4166,(R (R Z7820 u52 52) u116 116),(R u72 Z277 72)⟩,⟨(R u93 Z1292 93),Z5129,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u106 Z2164 106),(R Z5609 u103 103),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z3030,(R (R (R Z6857 u52 52) u104 104) u116 116),Z3030,Z3030⟩⟩,⟨⟨Z557,Z4295,Z557,Z557⟩,⟨Z1457,(R Z5236 u15 15),Z1457,Z1457⟩,⟨(R u106 Z2280 106),Z5758,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3297,(R (R (R Z7146 u52 52) u104 104) u116 116),Z3297,Z3297⟩⟩,⟨⟨Z920,Z4470,Z920,Z920⟩,⟨Z1604,Z5373,Z1604,Z1604⟩,⟨(R u113 Z2509 113),(R (R Z6210 u52 52) u116 116),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3560,(R (R Z7501 u28 28) u88 88),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3861,(R Z7698 u28 28),(R u1 Z91 1)⟩,⟨Z1131,(R Z5059 u15 15),Z1131,Z1131⟩,⟨Z1924,(R Z5524 u103 103),Z1924,Z1924⟩,⟨(R u120 Z2868 120),(R (R (R Z6606 u52 52) u104 104) u116 116),(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨(R Z323 u8 8),(R Z4198 u15 15),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1345,Z5154,Z1345,Z1345⟩,⟨(R u106 Z2186 106),Z5644,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨Z3049,Z6956,Z3049,Z3049⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u28 28),Z4336,(R (R (R u12 Z591 12) u16 16) u28 28),(R (R (R u12 Z591 12) u16 16) u28 28)⟩,⟨(R u93 Z1486 93),(R Z5258 u15 15),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2322 109),Z5804,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3331,(R (R Z7227 u28 28) u88 88),Z3331,Z3331⟩⟩,⟨⟨Z941,Z4519,Z941,Z941⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5405,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2530 49),(R (R Z6378 u52 52) u116 116),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3615,Z7534,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3886,Z7739,(R u65 Z130 65)⟩,⟨Z1158,Z5087,Z1158,Z1158⟩,⟨(R Z1971 u104 104),Z5548,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2946,(R (R (R Z6672 u52 52) u64 64) u116 116),Z2946,Z2946⟩⟩,⟨⟨(R u1 Z408 1),(R Z4219 u15 15),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1375,Z5191,Z1375,Z1375⟩,⟨Z2222,(R Z5681 u103 103),Z2222,Z2222⟩,⟨Z3094,Z7004,Z3094,Z3094⟩⟩,⟨⟨(R u80 Z712 80),Z4386,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u29 Z1503 29),(R Z5282 u15 15),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2393 45),(R Z5950 u64 64),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3384,(R Z7308 u88 88),Z3384,Z3384⟩⟩,⟨⟨Z981,Z4549,Z981,Z981⟩,⟨(R u106 Z1752 106),(R Z5435 u103 103),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u49 Z2591 49),Z6442,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3672,(R (R Z7577 u64 64) u88 88),Z3672,Z3672⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39015 ok39015)
