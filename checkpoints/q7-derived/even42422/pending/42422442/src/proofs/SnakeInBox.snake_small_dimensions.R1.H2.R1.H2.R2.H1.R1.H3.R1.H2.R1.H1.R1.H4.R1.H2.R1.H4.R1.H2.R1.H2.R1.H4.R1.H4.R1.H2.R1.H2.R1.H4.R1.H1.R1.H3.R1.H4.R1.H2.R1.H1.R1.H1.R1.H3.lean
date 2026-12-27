import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s35879 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 89620667334684) (lf 9076590800270807924758) (lf 57349)) (node (lf 11745468587) (lf 100066832859166) (lf 11745468587) (lf 11745468587)) (node (lf 1062970472097464460) (lf 8265105211006091182126) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 68727329415253) (lf 1044920335634071572) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 13490266249) (lf 1144008874291871788) (lf 9076861030542101807152) (lf 13490266249)) (node (lf 16174686383) (lf 1144024264971190302) (lf 16174686383) (lf 16174686383)) (node (lf 16980386013) (lf 9298059833138968330294) (lf 16980386013) (lf 16980386013)) (node (lf 141304224719085) (lf 1107976778201088038) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1220629) (lf 117653516222531) (lf 1220629) (lf 1220629)) (node (lf 1548459) (lf 963875884648546368) (lf 1548459) (lf 1548459)) (node (lf 16443613413) (lf 1144046260170244168) (lf 16443613413) (lf 16443613413)) (node (lf 3490077) (lf 1071984265065775208) (lf 3490077) (lf 3490077))) (node (node (lf 352291) (lf 6715398554930970476572) (lf 352291) (lf 352291)) (node (lf 1613893) (lf 7527172396562072010796) (lf 1613893) (lf 1613893)) (node (lf 139104127639725) (lf 1107970729612066824) (lf 139104127639725) (lf 139104127639725)) (node (lf 3318163) (lf 972885281047347212) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1335443) (lf 98966985670686) (lf 1153051257046138902) (lf 1335443)) (node (lf 130304007577771) (lf 94563637493790) (lf 130304007577771) (lf 130304007577771)) (node (lf 14430134419) (lf 9297978767246163886132) (lf 14430134419) (lf 14430134419)) (node (lf 69826975162455) (lf 1130511268676403222) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 11610988683) (lf 819754099167117364) (lf 1153052359644790852) (lf 11610988683)) (node (lf 16308936883) (lf 1135030259721961502) (lf 16308936883) (lf 16308936883)) (node (lf 17114587351) (lf 1080987068085829686) (lf 17114587351) (lf 17114587351)) (node (lf 9445881521099197104318) (lf 1130538758212337712) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 2080563219) (lf 1135030262339436640) (lf 2080563219) (lf 2080563219)) (node (lf 4362575917) (lf 1144026466813460556) (lf 4362575917) (lf 4362575917)) (node (lf 1908967) (lf 1144031961552699476) (lf 1908967) (lf 1908967)) (node (lf 3260711) (lf 1130538762775740532) (lf 3260711) (lf 3260711))) (node (node (lf 125905424130181) (lf 1080962877084827676) (lf 125905424130181) (lf 125905424130181)) (node (lf 1892553) (lf 9298122878036193493036) (lf 1892553) (lf 1892553)) (node (lf 9298226494919463764140) (lf 137998105182220) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3260777) (lf 1153012773601722382) (lf 3260777) (lf 3260777)))) (node (node (node (lf 10000375941) (lf 94569274638371) (lf 1062968270321975332) (lf 10000375941)) (node (lf 26941189316623) (lf 1144009971319816222) (lf 26941189316623) (lf 26941189316623)) (node (lf 14564384919) (lf 7896125296833490157620) (lf 14564384919) (lf 14564384919)) (node (lf 140204310323383) (lf 747687708499165220) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 25840603750411) (lf 864791194952532022) (lf 9076861061328427384936) (lf 25840603750411)) (node (lf 1098977826827436180) (lf 1144008874627416108) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 843843) (lf 1080976073640476736) (lf 843843) (lf 843843)) (node (lf 141304224686273) (lf 1107993270875504708) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 1543675913) (lf 85767544356892) (lf 1543675913) (lf 1543675913)) (node (lf 12684992669) (lf 6715398563727063498796) (lf 12684992669) (lf 12684992669)) (node (lf 132506789404841) (lf 1144052859924365436) (lf 132506789404841) (lf 132506789404841)) (node (lf 3350935) (lf 738665111048454152) (lf 3350935) (lf 3350935))) (node (node (lf 96218610196615) (lf 1080969474154692636) (lf 96218610196615) (lf 96218610196615)) (node (lf 15638143177) (lf 9297969756748374245422) (lf 15638143177) (lf 15638143177)) (node (lf 140203773485231) (lf 1130494775464869902) (lf 140203773485231) (lf 140203773485231)) (node (lf 3211639) (lf 7231799298206673846292) (lf 3211639) (lf 3211639)))) (node (node (node (lf 11208302727) (lf 139649252048963) (lf 1071975469710950438) (lf 11208302727)) (node (lf 8781505959783715618958) (lf 131953609588766) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1827037) (lf 9371954894725486215220) (lf 1827037) (lf 1827037)) (node (lf 140753999134936) (lf 792724804284579878) (lf 140753999134936) (lf 140753999134936))) (node (node (lf 11879440521) (lf 1008911876090257472) (lf 11879440521) (lf 11879440521)) (node (lf 1107986125593821334) (lf 963869287578779700) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1089999768121016482) (lf 1144046259633373248) (lf 1089999768121016482) (lf 1089999768121016482)) (node (lf 3547567) (lf 135250333057104) (lf 3547567) (lf 3547567))) (node (node (lf 10537312397) (lf 131952670900252) (lf 10537312397) (lf 10537312397)) (node (lf 17114341567) (lf 9297969755648862617644) (lf 17114341567) (lf 17114341567)) (node (lf 15906726059) (lf 882780298318929928) (lf 15906726059) (lf 15906726059)) (node (lf 3293521) (lf 8707908112678497615880) (lf 3293521) (lf 3293521))) (node (node (lf 128104447402149) (lf 1008892084881096732) (lf 128104447402149) (lf 128104447402149)) (node (lf 42336231399437) (lf 9298023799943902789678) (lf 42336231399437) (lf 42336231399437)) (node (lf 141303419314353) (lf 140747891392526) (lf 141303419314353) (lf 141303419314353)) (node (lf 3408255) (lf 118757188567060) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 548871) (lf 1008895937198424092) (lf 8707745990788493377558) (lf 548871)) (node (lf 15772016811) (lf 11274977310) (lf 15772016811) (lf 15772016811)) (node (lf 1663119) (lf 1080987067548958766) (lf 1663119) (lf 1663119)) (node (lf 13724936101522781798452) (lf 1071941933398343700) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 9597722763) (lf 864786790262095907) (lf 1062957271447371844) (lf 9597722763)) (node (lf 132504104607917) (lf 1135019264605519902) (lf 132504104607917) (lf 132504104607917)) (node (lf 16980353181) (lf 8265060179407863906358) (lf 16980353181) (lf 16980353181)) (node (lf 9445872513900345000124) (lf 882802294390292528) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 5704687637) (lf 16106815555) (lf 5704687637) (lf 5704687637)) (node (lf 1564843) (lf 1144019869743693888) (lf 1564843) (lf 1564843)) (node (lf 16443547813) (lf 131955086229580) (lf 16443547813) (lf 16443547813)) (node (lf 3440927) (lf 140754334580840) (lf 3440927) (lf 3440927))) (node (node (lf 1400995) (lf 783712102706954268) (lf 1400995) (lf 1400995)) (node (lf 97926681079912863791333380) (lf 9298059827641410191404) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 132507057823917) (lf 698136016963354636) (lf 132507057823917) (lf 132507057823917)) (node (lf 3473761) (lf 1044953870201847820) (lf 3473761) (lf 3473761)))) (node (node (node (lf 1409359877) (lf 105564055535646) (lf 1153012775078117412) (lf 1409359877)) (node (lf 130304812916909) (lf 1135001672419213342) (lf 130304812916909) (lf 130304812916909)) (node (lf 64327135043605) (lf 864790090139303988) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577880279) (lf 118757323137046) (lf 16577880279) (lf 16577880279))) (node (node (lf 10537246853) (lf 98966985932852) (lf 17181638736) (lf 10537246853)) (node (lf 1482805) (lf 1144052852273938462) (lf 1482805) (lf 1482805)) (node (lf 193520556818512) (lf 1144046258962284598) (lf 193520556818512) (lf 193520556818512)) (node (lf 141304359002337) (lf 107762542051396) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 5838921751) (lf 138554572243011) (lf 5838921751) (lf 5838921751)) (node (lf 4094074909) (lf 138549740404820) (lf 4094074909) (lf 4094074909)) (node (lf 16040911015) (lf 138554572243028) (lf 16040911015) (lf 16040911015)) (node (lf 3391789) (lf 972855593964519432) (lf 3391789) (lf 3391789))) (node (node (lf 125906229436549) (lf 7379517370382741323804) (lf 125906229436549) (lf 125906229436549)) (node (lf 1761415) (lf 9371954890327439704108) (lf 1761415) (lf 1761415)) (node (lf 69826438291503) (lf 1130531059214909452) (lf 69826438291503) (lf 69826438291503)) (node (lf 3244397) (lf 882783597659455502) (lf 3244397) (lf 3244397)))) (node (node (node (lf 13221666949) (lf 100066833752118) (lf 1153052357497307172) (lf 13221666949)) (node (lf 61026049810447) (lf 918833285130780702) (lf 61026049810447) (lf 61026049810447)) (node (lf 14967038103) (lf 9371864822732938641460) (lf 14967038103) (lf 14967038103)) (node (lf 17249001717) (lf 882795697320525860) (lf 17249001717) (lf 17249001717))) (node (node (lf 1215997189164187654) (lf 1008906378532118582) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 3691405335) (lf 900815594260594734) (lf 3691405335) (lf 3691405335)) (node (lf 942115) (lf 1008911876090396736) (lf 942115) (lf 942115)) (node (lf 17248821441) (lf 140750642700356) (lf 17248821441) (lf 17248821441))) (node (node (lf 153933104447496) (lf 1134992876326076444) (lf 153933104447496) (lf 153933104447496)) (node (lf 4362592311) (lf 7895990184446622285868) (lf 4362592311) (lf 4362592311)) (node (lf 132506789388457) (lf 698134917183275016) (lf 132506789388457) (lf 132506789388457)) (node (lf 3506497) (lf 972874285662470152) (lf 3506497) (lf 3506497))) (node (node (lf 127004935774343) (lf 900805693018800156) (lf 127004935774343) (lf 127004935774343)) (node (lf 119310502109321) (lf 7527091332868290822190) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040911023) (lf 85221681266702) (lf 16040911023) (lf 16040911023)) (node (lf 3449251) (lf 738671708118220820) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1171591) (lf 810742495423397932) (lf 1153051258119880742) (lf 1171591)) (node (lf 167129056133164) (lf 918839882200645662) (lf 167129056133164) (lf 167129056133164)) (node (lf 1810587) (lf 7379562420672666271798) (lf 1810587) (lf 1810587)) (node (lf 2056315) (lf 91269867634726) (lf 2056315) (lf 2056315))) (node (node (lf 1450125) (lf 1135012667535679552) (lf 1450125) (lf 1450125)) (node (lf 450613) (lf 1144013272673927220) (lf 450613) (lf 450613)) (node (lf 7047258181) (lf 1080976074177347656) (lf 7047258181) (lf 7047258181)) (node (lf 3293449) (lf 127557845606504) (lf 3293449) (lf 3293449))) (node (node (lf 10551816850382935736334) (lf 6641602571436743295004) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1144019871287656622) (lf 7896026213243641315372) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 1941613) (lf 137997836746760) (lf 1941613) (lf 1941613)) (node (lf 3424597) (lf 1153052355618258952) (lf 3424597) (lf 3424597))) (node (node (lf 97318121808009) (lf 1080981568782778396) (lf 97318121808009) (lf 97318121808009)) (node (lf 59928820162573) (lf 8265042160611307880494) (lf 59928820162573) (lf 59928820162573)) (node (lf 1153054011731837104) (lf 1130493676355878932) (lf 1153054011731837104) (lf 1153054011731837104)) (node (lf 85766403506204) (lf 1062968269248233492) (lf 85766403506204) (lf 85766403506204))))) (node (node (node (node (lf 1138821) (lf 1134996726765027356) (lf 1044917583902015510) (lf 1138821)) (node (lf 59926403964965) (lf 138549740404766) (lf 59926403964965) (lf 59926403964965)) (node (lf 130856783528078) (lf 9372080992216517935150) (lf 130856783528078) (lf 130856783528078)) (node (lf 139104664576181) (lf 140754333892628) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1155085) (lf 918829986595848227) (lf 1062968272469459012) (lf 1155085)) (node (lf 16174686377) (lf 16106815518) (lf 16174686377) (lf 16174686377)) (node (lf 6510338079) (lf 1008906378532257846) (lf 6510338079) (lf 6510338079)) (node (lf 14093884496544902398014) (lf 118759068229680) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 99516339626117) (lf 1008923970718318659) (lf 99516339626117) (lf 99516339626117)) (node (lf 1466523) (lf 1008916278968844360) (lf 1466523) (lf 1466523)) (node (lf 7449944167) (lf 9298122895628379537484) (lf 7449944167) (lf 7449944167)) (node (lf 3195173) (lf 1130537662727225452) (lf 3195173) (lf 3195173))) (node (node (lf 10773348923200854310916) (lf 9297942725255005323292) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 112713432342661) (lf 9298077842039919706156) (lf 112713432342661) (lf 112713432342661)) (node (lf 139104127590605) (lf 1130493675819008012) (lf 139104127590605) (lf 139104127590605)) (node (lf 3162467) (lf 9076861010750892507148) (lf 3162467) (lf 3162467)))) (node (node (node (lf 4630618117) (lf 117653516083230) (lf 882795692287361060) (lf 4630618117)) (node (lf 8707655931444491223180) (lf 864786790262095902) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1531287650685190164) (lf 9298023803242437673012) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 17114783927) (lf 1062934734277804054) (lf 17114783927) (lf 17114783927))) (node (node (lf 13758603405) (lf 1008905283517022260) (lf 140753326932048) (lf 13758603405)) (node (lf 7852171285) (lf 864785697729937452) (lf 7852171285) (lf 7852171285)) (node (lf 17248821471) (lf 7896107289032050409536) (lf 17248821471) (lf 17248821471)) (node (lf 17249067201) (lf 138003206406212) (lf 17249067201) (lf 17249067201))) (node (node (lf 118209782145171) (lf 92369445961756) (lf 118209782145171) (lf 118209782145171)) (node (lf 8389107741) (lf 1144031964371599446) (lf 8389107741) (lf 8389107741)) (node (lf 1908841) (lf 9298167937122211463254) (lf 1908841) (lf 1908841)) (node (lf 3244337) (lf 8559955857719852957704) (lf 3244337) (lf 3244337))) (node (node (lf 8412526037914533249156) (lf 1080963976596471836) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 44535120437257) (lf 6715425586424339398702) (lf 44535120437257) (lf 44535120437257)) (node (lf 132507192090799) (lf 1130534357749841932) (lf 132507192090799) (lf 132507192090799)) (node (lf 3260783) (lf 1071934784022380558) (lf 3260783) (lf 3260783)))) (node (node (node (lf 1006706695) (lf 112161461657676) (lf 1153018272770555942) (lf 1006706695)) (node (lf 131403519221927) (lf 131953475354654) (lf 131403519221927) (lf 131403519221927)) (node (lf 14564384969) (lf 1135006070466052148) (lf 14564384969) (lf 14564384969)) (node (lf 17249001689) (lf 1130531060825522212) (lf 17249001689) (lf 17249001689))) (node (node (lf 1171591) (lf 1144014371850010678) (lf 1171591) (lf 1171591)) (node (lf 7986405399) (lf 131953073651758) (lf 7986405399) (lf 7986405399)) (node (lf 1990885) (lf 8265105220901695832128) (lf 1990885) (lf 1990885)) (node (lf 3195139) (lf 127553751547984) (lf 3195139) (lf 3195139))) (node (node (lf 1286299) (lf 810740302372831260) (lf 1286299) (lf 1286299)) (node (lf 4228309039) (lf 6715425585324827770924) (lf 4228309039) (lf 4228309039)) (node (lf 16175145129) (lf 698139315229851656) (lf 16175145129) (lf 16175145129)) (node (lf 3227973) (lf 118756383260680) (lf 3227973) (lf 3227973))) (node (node (lf 127005875298439) (lf 9298059818845317169180) (lf 127005875298439) (lf 127005875298439)) (node (lf 15772262603) (lf 1080963977804431406) (lf 15772262603) (lf 15772262603)) (node (lf 141303419363565) (lf 1044920335231418382) (lf 141303419363565) (lf 141303419363565)) (node (lf 3391869) (lf 7231916391796985692180) (lf 3391869) (lf 3391869)))) (node (node (node (lf 1122313) (lf 900814494413422636) (lf 1153029268558086192) (lf 1122313)) (node (lf 106114751783085) (lf 131954280759326) (lf 106114751783085) (lf 106114751783085)) (node (lf 1826971) (lf 8265006136212335362102) (lf 1826971) (lf 1826971)) (node (lf 2089211) (lf 1044926383417786406) (lf 2089211) (lf 2089211))) (node (node (lf 1543675923) (lf 131954818441288) (lf 1543675923) (lf 1543675923)) (node (lf 516157) (lf 963870387090407478) (lf 516157) (lf 516157)) (node (lf 7315693605) (lf 1135017065582329928) (lf 7315693605) (lf 7315693605)) (node (lf 3162383) (lf 130856380489838) (lf 3162383) (lf 3162383))) (node (node (lf 86441664369572064459407374) (lf 7527046286976412385308) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12953575601) (lf 9371765739143089799212) (lf 12953575601) (lf 12953575601)) (node (lf 68726792233005) (lf 1044920334828765192) (lf 68726792233005) (lf 68726792233005)) (node (lf 3408215) (lf 972859992279531532) (lf 3408215) (lf 3408215))) (node (node (lf 792726454291169416) (lf 9298167905236374257692) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 130305886871749) (lf 918829987132964910) (lf 130305886871749) (lf 130305886871749)) (node (lf 7986913395) (lf 882786895388696596) (lf 7986913395) (lf 7986913395)) (node (lf 810733698323603484) (lf 9076861015148939018260) (lf 810733698323603484) (lf 810733698323603484))))) (node (node (node (node (lf 1204359) (lf 11275624478) (lf 1062968269382451222) (lf 1204359)) (node (lf 59926672416781) (lf 819749693805658142) (lf 59926672416781) (lf 59926672416781)) (node (lf 1728595) (lf 819754093865517108) (lf 1728595) (lf 1728595)) (node (lf 139104664461493) (lf 792718756635082774) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 42334217805837) (lf 131953073610798) (lf 9076843027138708570180) (lf 42334217805837)) (node (lf 3691421747) (lf 131955757334558) (lf 3691421747) (lf 3691421747)) (node (lf 15101321431) (lf 8265105215404137693238) (lf 15101321431) (lf 15101321431)) (node (lf 141304358887615) (lf 1062946279485440048) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 98966046916740) (lf 1135024762163740739) (lf 98966046916740) (lf 98966046916740)) (node (lf 2056347) (lf 963882481718313036) (lf 2056347) (lf 2056347)) (node (lf 7449927719) (lf 1135039061183922252) (lf 7449927719) (lf 7449927719)) (node (lf 3326245) (lf 1130538762238869612) (lf 3326245) (lf 3326245))) (node (node (lf 95119098552453) (lf 7379508363183486566428) (lf 95119098552453) (lf 95119098552453)) (node (lf 1026932878649892996) (lf 1135001672419541036) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 9298240007368016167116) (lf 1130500272888872972) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3342691) (lf 6493929531958414721038) (lf 3342691) (lf 3342691)))) (node (node (node (lf 9463472261) (lf 16106676254) (lf 1098968476817162276) (lf 9463472261)) (node (lf 1433647) (lf 963865983540641822) (lf 1433647) (lf 1433647)) (node (lf 14564384979) (lf 1080973873811882036) (lf 14564384979) (lf 14564384979)) (node (lf 140204310421719) (lf 1130537656955863062) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 112711552835717) (lf 1135006070465912884) (lf 1108015265201700972) (lf 112711552835717)) (node (lf 134702322458773) (lf 963864889532268588) (lf 134702322458773) (lf 134702322458773)) (node (lf 1153045214564942040) (lf 9371846814931498893376) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 17249050865) (lf 1130533261996294212) (lf 17249050865) (lf 17249050865))) (node (node (lf 117659959222418) (lf 819740897712521244) (lf 117659959222418) (lf 117659959222418)) (node (lf 16980123837) (lf 138554572603516) (lf 16980123837) (lf 16980123837)) (node (lf 1621353597059760200) (lf 9372081014206750490710) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3359035) (lf 972859992011096072) (lf 3359035) (lf 3359035))) (node (node (lf 10847144912193109418018) (lf 7527136358968959959068) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1477224663142137864) (lf 810743596075876398) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 17114734831) (lf 698140415144149006) (lf 17114734831) (lf 17114734831)) (node (lf 3178869) (lf 1153051256509267982) (lf 3178869) (lf 3178869)))) (node (node (node (lf 2617368583) (lf 16107503651) (lf 118758396526630) (lf 2617368583)) (node (lf 7010555477762724118670) (lf 900819985864507422) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1007711) (lf 9298122882434240004148) (lf 1007711) (lf 1007711)) (node (lf 16443580633) (lf 1130537657895387172) (lf 16443580633) (lf 16443580633))) (node (node (lf 9597722761) (lf 105564055699520) (lf 9597722761) (lf 9597722761)) (node (lf 135801968320663) (lf 864790095776448564) (lf 135801968320663) (lf 135801968320663)) (node (lf 1892515) (lf 1080987068756918336) (lf 1892515) (lf 1892515)) (node (lf 3350935) (lf 130852286480464) (lf 3350935) (lf 3350935))) (node (node (lf 10478020865789331144716) (lf 918826693429919772) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 8523341871) (lf 810742496564248620) (lf 8523341871) (lf 8523341871)) (node (lf 1925227) (lf 747682759421771784) (lf 1925227) (lf 1925227)) (node (lf 3457353) (lf 1062968268442927112) (lf 3457353) (lf 3457353))) (node (node (lf 8486322021408760414342) (lf 1080976071224557596) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1679437) (lf 7527136368864564609070) (lf 1679437) (lf 1679437)) (node (lf 141303419363505) (lf 1071941932995690510) (lf 141303419363505) (lf 141303419363505)) (node (lf 3506557) (lf 882786896194338836) (lf 3506557) (lf 3506557)))) (node (node (node (lf 13490004103) (lf 1008900885470511148) (lf 1044953872617766960) (lf 13490004103)) (node (lf 11879702697) (lf 963880277192015902) (lf 11879702697) (lf 11879702697)) (node (lf 2056395) (lf 900819986669961270) (lf 2056395) (lf 2056395)) (node (lf 68727329366077) (lf 1071947981182058534) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 14161191059) (lf 1008918477656555596) (lf 14161191059) (lf 14161191059)) (node (lf 1007679) (lf 1144014372185554998) (lf 1007679) (lf 1007679)) (node (lf 15906709733) (lf 9371909869724328706120) (lf 15906709733) (lf 15906709733)) (node (lf 3375389) (lf 17181638779) (lf 3375389) (lf 3375389))) (node (node (lf 1843393) (lf 1080958479038251036) (lf 1843393) (lf 1843393)) (node (lf 1153027620231151792) (lf 8265006130714777223212) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 139104396091627) (lf 1071941932593037320) (lf 139104396091627) (lf 139104396091627)) (node (lf 3391835) (lf 972868788372684812) (lf 3391835) (lf 3391835))) (node (node (lf 1044931881915957384) (lf 9372080982320913285148) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 130305886822541) (lf 9371864819434403758126) (lf 130305886822541) (lf 130305886822541)) (node (lf 16577880275) (lf 137998642053140) (lf 16577880275) (lf 16577880275)) (node (lf 864780749122306076) (lf 6494001593950499291158) (lf 864780749122306076) (lf 864780749122306076)))))) (node (node (node (node (node (lf 286725) (lf 85767544659996) (lf 882787995705966614) (lf 286725)) (node (lf 11611234443) (lf 105564391079966) (lf 11611234443) (lf 11611234443)) (node (lf 8707854107422429315212) (lf 1080981569990737966) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 68727329415221) (lf 1130531059751780372) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 900812293645844612) (lf 810743601377476654) (lf 1153052358302613552) (lf 900812293645844612)) (node (lf 11879686313) (lf 112155823800350) (lf 11879686313) (lf 11879686313)) (node (lf 15101304989) (lf 9371846809433940754486) (lf 15101304989) (lf 15101304989)) (node (lf 141304224653501) (lf 1130538757541249062) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 29139004465171) (lf 123156241842260) (lf 29139004465171) (lf 29139004465171)) (node (lf 1548443) (lf 1008911880922333248) (lf 1548443) (lf 1548443)) (node (lf 15906676933) (lf 9372081006510169096264) (lf 15906676933) (lf 15906676933)) (node (lf 3522845) (lf 1130534363923857512) (lf 3522845) (lf 3522845))) (node (node (lf 417827) (lf 7084333436405832597532) (lf 417827) (lf 417827)) (node (lf 46734412161093) (lf 900814489111822380) (lf 46734412161093) (lf 46734412161093)) (node (lf 130307900154029) (lf 1130538755527983112) (lf 130307900154029) (lf 130307900154029)) (node (lf 3375457) (lf 1153029266142167052) (lf 3375457) (lf 3375457)))) (node (node (node (lf 729663413244969092) (lf 98960543219742) (lf 747687703466000420) (lf 729663413244969092)) (node (lf 103915728511141) (lf 963864884028997662) (lf 103915728511141) (lf 103915728511141)) (node (lf 16309182611) (lf 9371765743541136310324) (lf 16309182611) (lf 16309182611)) (node (lf 69826975031351) (lf 85222218137622) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 13758472331) (lf 864790095440904244) (lf 127557845188688) (lf 13758472331)) (node (lf 12282388627) (lf 1144037459110920222) (lf 12282388627) (lf 12282388627)) (node (lf 2089183) (lf 9298167919530025418806) (lf 2089183) (lf 2089183)) (node (lf 9408965512754617893054) (lf 140749300785200) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 2080563207) (lf 1135030259721961539) (lf 2080563207) (lf 2080563207)) (node (lf 4362575901) (lf 117659019165780) (lf 4362575901) (lf 4362575901)) (node (lf 15638257831) (lf 131956428505172) (lf 15638257831) (lf 15638257831)) (node (lf 3309863) (lf 140754334679156) (lf 3309863) (lf 3309863))) (node (node (lf 99517413499013) (lf 9297969746852769595420) (lf 99517413499013) (lf 99517413499013)) (node (lf 1646727) (lf 9371909854331165917228) (lf 1646727) (lf 1646727)) (node (lf 9298240007367613317292) (lf 118757658820620) (lf 9298240007367613317292) (lf 9298240007367613317292)) (node (lf 3309929) (lf 792711605111881742) (lf 3309929) (lf 3309929)))) (node (node (node (lf 11074117765) (lf 94569275613228) (lf 140751985213476) (lf 11074117765)) (node (lf 61026184060967) (lf 819754091852234782) (lf 61026184060967) (lf 61026184060967)) (node (lf 135804250415255) (lf 8265060178308352278580) (lf 135804250415255) (lf 135804250415255)) (node (lf 140204310192311) (lf 1130494776941264932) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 25840603750407) (lf 900819991971561526) (lf 9076870070726705397868) (lf 25840603750407)) (node (lf 9002857884217955877012) (lf 810743601713020974) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 942187) (lf 9298077853035035983936) (lf 942187) (lf 942187)) (node (lf 141304224555201) (lf 1130538759554515012) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 188437) (lf 963856087935860764) (lf 188437) (lf 188437)) (node (lf 16980091053) (lf 7084333445201925619756) (lf 16980091053) (lf 16980091053)) (node (lf 15638257865) (lf 16844980251) (lf 15638257865) (lf 15638257865)) (node (lf 3375425) (lf 972867688592605192) (lf 3375425) (lf 3375425))) (node (node (lf 127005338443943) (lf 9298023790048298139676) (lf 127005338443943) (lf 127005338443943)) (node (lf 14564270217) (lf 9371756733043346669614) (lf 14564270217) (lf 14564270217)) (node (lf 16040943791) (lf 792718756098211854) (lf 16040943791) (lf 16040943791)) (node (lf 3252619) (lf 675621313334919188) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1122439) (lf 783720896249823267) (lf 140751985229862) (lf 1122439)) (node (lf 8781505959233624260750) (lf 1135007169977434142) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1810643) (lf 1135039059573309492) (lf 1810643) (lf 1810643)) (node (lf 135256306680024) (lf 1130500274633703462) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 1450127) (lf 131954281570368) (lf 1450127) (lf 1450127)) (node (lf 1107989974220062870) (lf 1008905283852566580) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1876069) (lf 9372081002112122585152) (lf 1876069) (lf 1876069)) (node (lf 3383707) (lf 138005219033168) (lf 3383707) (lf 3383707))) (node (node (lf 14832345229) (lf 1134999475544096796) (lf 14832345229) (lf 14832345229)) (node (lf 12819292335) (lf 9371756731943835041836) (lf 12819292335) (lf 12819292335)) (node (lf 16040943819) (lf 882790748243132424) (lf 16040943819) (lf 16040943819)) (node (lf 3195219) (lf 9076842994153359736840) (lf 3195219) (lf 3195219))) (node (node (lf 97318121824393) (lf 131951865004060) (lf 97318121824393) (lf 97318121824393)) (node (lf 59928551710733) (lf 9371810776238875213870) (lf 59928551710733) (lf 59928551710733)) (node (lf 1153054011731837160) (lf 698140415546802196) (lf 1153054011731837160) (lf 1153054011731837160)) (node (lf 3506559) (lf 1044916484390387732) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 548883) (lf 1008892084880957468) (lf 9076680872263355498518) (lf 548883)) (node (lf 15771984011) (lf 117659019165726) (lf 15771984011) (lf 15771984011)) (node (lf 1958111) (lf 9298167915131978907694) (lf 1958111) (lf 1958111)) (node (lf 13724904574675183108148) (lf 1098963531162615828) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 11476770955) (lf 864786796906020910) (lf 1107993268392165444) (lf 11476770955)) (node (lf 16174686381) (lf 1144026463994478622) (lf 16174686381) (lf 16174686381)) (node (lf 1826911) (lf 1080976072969388086) (lf 1826911) (lf 1826911)) (node (lf 9445872513899808129212) (lf 1130511270421233712) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 29139004465157) (lf 138549404860500) (lf 29139004465157) (lf 29139004465157)) (node (lf 1564827) (lf 918844286421270600) (lf 1564827) (lf 1564827)) (node (lf 15369543845) (lf 1144026463994544204) (lf 15369543845) (lf 15369543845)) (node (lf 3490079) (lf 1071986464089030764) (lf 3490079) (lf 3490079))) (node (node (lf 1466531) (lf 7895990175650529263644) (lf 1466531) (lf 1466531)) (node (lf 97926681115941660810297348) (lf 9371846803936382615596) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 139104396091597) (lf 698139315498287116) (lf 139104396091597) (lf 139104396091597)) (node (lf 3490145) (lf 1062968268711362572) (lf 3490145) (lf 3490145)))) (node (node (node (lf 2483101701) (lf 105557613084702) (lf 792723699739787300) (lf 2483101701)) (node (lf 130303739076749) (lf 1144008871808172062) (lf 130303739076749) (lf 130303739076749)) (node (lf 1531287650685304900) (lf 7896071253637961613364) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 16577880247) (lf 138003206029334) (lf 16577880247) (lf 16577880247))) (node (node (lf 11610988677) (lf 963869282075574307) (lf 1062977062656868432) (lf 11610988677)) (node (lf 3557187605) (lf 783720904437121068) (lf 3557187605) (lf 3557187605)) (node (lf 23623114846) (lf 9372080996614564446262) (lf 23623114846) (lf 23623114846)) (node (lf 141304359002305) (lf 138001863278660) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 30238650327059) (lf 139654084190334) (lf 30238650327059) (lf 30238650327059)) (node (lf 8389107765) (lf 1008923975550238806) (lf 8389107765) (lf 8389107765)) (node (lf 2023655) (lf 139654083887188) (lf 2023655) (lf 2023655)) (node (lf 3457325) (lf 7231790284410349322248) (lf 3457325) (lf 3457325))) (node (node (lf 6641602578041397330052) (lf 7527091322972686172188) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 126458200129670) (lf 1135039059036438572) (lf 126458200129670) (lf 126458200129670)) (node (lf 1648378493627318318) (lf 1062934733606715404) (lf 1648378493627318318) (lf 1648378493627318318)) (node (lf 3309933) (lf 972885281181564942) (lf 3309933) (lf 3309933)))) (node (node (node (lf 13221798021) (lf 105564391891008) (lf 792724799251415078) (lf 13221798021)) (node (lf 34637770711055) (lf 98961684070430) (lf 34637770711055) (lf 34637770711055)) (node (lf 16577650839) (lf 963869282075836468) (lf 16577650839) (lf 16577650839)) (node (lf 16577896681) (lf 118758262923300) (lf 16577896681) (lf 16577896681))) (node (node (lf 11745222795) (lf 131953610481718) (lf 11745222795) (lf 11745222795)) (node (lf 7986405427) (lf 918829992770109486) (lf 7986405427) (lf 7986405427)) (node (lf 106994141370981130044981282) (lf 131954280923200) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 9482770506746634698944) (lf 140754334285892) (lf 9482770506746634698944) (lf 9482770506746634698944))) (node (node (lf 1269787) (lf 1144000075715035164) (lf 1269787) (lf 1269787)) (node (lf 4362592303) (lf 1080959579623637036) (lf 4362592303) (lf 4362592303)) (node (lf 15638241481) (lf 1130480481410842632) (lf 15638241481) (lf 15638241481)) (node (lf 3522881) (lf 972885280778911752) (lf 3522881) (lf 3522881))) (node (node (lf 100617059360903) (lf 7896107269240841109532) (lf 100617059360903) (lf 100617059360903)) (node (lf 1044953874296242312) (lf 819750795330633774) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 17114718383) (lf 137998239399950) (lf 17114718383) (lf 17114718383)) (node (lf 3187075) (lf 972867689397911572) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11208417415) (lf 819749701120606252) (lf 1153052357631524902) (lf 11208417415)) (node (lf 167130062790702) (lf 105558753935390) (lf 167130062790702) (lf 167130062790702)) (node (lf 1827027) (lf 7527136373262611120182) (lf 1827027) (lf 1827027)) (node (lf 1024123) (lf 137999850012710) (lf 1024123) (lf 1024123))) (node (node (lf 1450121) (lf 1144019869408149568) (lf 1450121) (lf 1450121)) (node (lf 532535) (lf 864791195288076342) (lf 532535) (lf 532535)) (node (lf 7047258149) (lf 9371864833728054919240) (lf 7047258149) (lf 7047258149)) (node (lf 3326217) (lf 138004280311912) (lf 3326217) (lf 3326217))) (node (node (lf 10551960965571011592206) (lf 6715389547731715719196) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1581121) (lf 8264961094718503436332) (lf 1581121) (lf 1581121)) (node (lf 68726792478797) (lf 118756382826504) (lf 68726792478797) (lf 68726792478797)) (node (lf 3473749) (lf 972855594232954892) (lf 3473749) (lf 3473749))) (node (node (lf 128104984289445) (lf 9298122869240100470812) (lf 128104984289445) (lf 128104984289445)) (node (lf 59928551661581) (lf 1080973873409228846) (lf 59928551661581) (lf 59928551661581)) (node (lf 1153054011731804336) (lf 747682760227078164) (lf 1153054011731804336) (lf 1153054011731804336)) (node (lf 92369916755996) (lf 140751985082388) (lf 92369916755996) (lf 92369916755996))))) (node (node (node (node (lf 1204357) (lf 1144003926019784732) (lf 1062931982679932950) (lf 1204357)) (node (lf 59926403964941) (lf 139649252048926) (lf 59926403964941) (lf 59926403964941)) (node (lf 53331750395977) (lf 7084369478396991160372) (lf 53331750395977) (lf 53331750395977)) (node (lf 16980549861) (lf 738675561106538518) (lf 16980549861) (lf 16980549861))) (node (node (lf 42333143932939) (lf 918829992434565166) (lf 1071975471724216388) (lf 42333143932939)) (node (lf 16174817457) (lf 138546787287070) (lf 16174817457) (lf 16174817457)) (node (lf 8523604055) (lf 131953609834550) (lf 8523604055) (lf 8523604055)) (node (lf 14093884496544365527102) (lf 138003206242352) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 810733704834072708) (lf 131955757965398) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 2056371) (lf 131954818482248) (lf 2056371) (lf 2056371)) (node (lf 7986815079) (lf 9371909871923351961676) (lf 7986815079) (lf 7986815079)) (node (lf 3227941) (lf 1108015258624950299) (lf 3227941) (lf 3227941))) (node (node (lf 10773348927598900822020) (lf 9371729701549977747484) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 125907840311429) (lf 9371864818334892130348) (lf 125907840311429) (lf 125907840311429)) (node (lf 139104127590573) (lf 747682759690207244) (lf 139104127590573) (lf 139104127590573)) (node (lf 3195235) (lf 1153051256375050252) (lf 3195235) (lf 3195235)))) (node (node (node (lf 2483200005) (lf 123156241842206) (lf 972885282657959972) (lf 2483200005)) (node (lf 8707709976289488486540) (lf 900815587817930782) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1761367) (lf 9371810779537410097204) (lf 1761367) (lf 1761367)) (node (lf 16577781975) (lf 1130533258909286422) (lf 16577781975) (lf 16577781975))) (node (node (lf 13758734477) (lf 1008905279020490804) (lf 140753461166160) (lf 13758734477)) (node (lf 64324987297813) (lf 900814494748966956) (lf 64324987297813) (lf 64324987297813)) (node (lf 15101305049) (lf 8265042170506912530496) (lf 15101305049) (lf 15101305049)) (node (lf 141304358904033) (lf 1044942876092203076) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 118209782145159) (lf 774704900767727644) (lf 118209782145159) (lf 118209782145159)) (node (lf 12953559221) (lf 131956429095008) (lf 12953559221) (lf 12953559221)) (node (lf 1621353597059760200) (lf 9371954913417183887446) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3195187) (lf 1153002877594271752) (lf 3195187) (lf 3195187))) (node (node (lf 8412526040113556504708) (lf 9297978754052024352796) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57729259970569) (lf 7084360467899201519662) (lf 57729259970569) (lf 57729259970569)) (node (lf 140203907735783) (lf 1098963530625744908) (lf 140203907735783) (lf 140203907735783)) (node (lf 3285391) (lf 140747018469390) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1543577607) (lf 117659019796566) (lf 882796791798988838) (lf 1543577607)) (node (lf 131404458762415) (lf 1135006070465789982) (lf 131404458762415) (lf 131404458762415)) (node (lf 15101272265) (lf 1144013269855010868) (lf 15101272265) (lf 15101272265)) (node (lf 16577798361) (lf 1062939682415673380) (lf 16577798361) (lf 16577798361))) (node (node (lf 1433743) (lf 1144014369366499382) (lf 1433743) (lf 1433743)) (node (lf 65424633258007) (lf 1135002774884286510) (lf 65424633258007) (lf 65424633258007)) (node (lf 1876131) (lf 1080981571198697536) (lf 1876131) (lf 1876131)) (node (lf 3219847) (lf 138004279394384) (lf 3219847) (lf 3219847))) (node (node (lf 1269907) (lf 819747501627588636) (lf 1269907) (lf 1269907)) (node (lf 4228309023) (lf 7084360466799689891884) (lf 4228309023) (lf 4228309023)) (node (lf 132506789159081) (lf 698140414741495816) (lf 132506789159081) (lf 132506789159081)) (node (lf 3293509) (lf 1062924286098538504) (lf 3293509) (lf 3293509))) (node (node (lf 6715398561535624495238) (lf 9371846795140289593372) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 13758980235) (lf 9297978763947629002798) (lf 13758980235) (lf 13758980235)) (node (lf 132507192107185) (lf 1130531059349127182) (lf 132507192107185) (lf 132507192107185)) (node (lf 3416479) (lf 972874286467776532) (lf 3416479) (lf 3416479)))) (node (node (node (lf 4899020805) (lf 918828892922937388) (lf 118759067615280) (lf 4899020805)) (node (lf 11879702701) (lf 1135012667535654942) (lf 11879702701) (lf 11879702701)) (node (lf 1728715) (lf 1080969475899523126) (lf 1728715) (lf 1728715)) (node (lf 2056435) (lf 1130531060959739942) (lf 2056435) (lf 2056435))) (node (node (lf 3422740499) (lf 1144024264971190339) (lf 3422740499) (lf 3422740499)) (node (lf 499739) (lf 1008906383364194358) (lf 499739) (lf 499739)) (node (lf 7852564549) (lf 1144024264971288648) (lf 7852564549) (lf 7852564549)) (node (lf 3244303) (lf 138004682965102) (lf 3244303) (lf 3244303))) (node (node (lf 1581213) (lf 774704903452196892) (lf 1581213) (lf 1581213)) (node (lf 17248559295) (lf 7379562415175108132908) (lf 17248559295) (lf 17248559295)) (node (lf 13429788191944845590604) (lf 1130531058946473992) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3424599) (lf 738667310071709708) (lf 3424599) (lf 3424599))) (node (node (lf 1044931881915957412) (lf 9371954881531346681884) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 112713566560397) (lf 7896125293534955274286) (lf 112713566560397) (lf 112713566560397)) (node (lf 7986896979) (lf 882790749048438804) (lf 7986896979) (lf 7986896979)) (node (lf 810737553593761820) (lf 1153055654958497812) (lf 810737553593761820) (lf 810737553593761820))))) (node (node (node (node (lf 1335431) (lf 94568939094046) (lf 140751985098774) (lf 1335431)) (node (lf 59926403915789) (lf 864785690750451742) (lf 59926403915789) (lf 59926403915789)) (node (lf 5839167571) (lf 7896026217641687826484) (lf 5839167571) (lf 5839167571)) (node (lf 1135041812513980596) (lf 1130500273559961622) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 9887797112474035109892) (lf 1135002774548742190) (lf 9003074065242245660740) (lf 9887797112474035109892)) (node (lf 92487031301390908245950482) (lf 1135024762163740702) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1843423) (lf 1080981570527608886) (lf 1843423) (lf 1843423)) (node (lf 9445881521099734106334) (lf 1130533260654116912) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 810733704834072708) (lf 1144031961552699459) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 9224227824150015983770) (lf 1008918477992099916) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 7986798631) (lf 1144046260438679628) (lf 7986798631) (lf 7986798631)) (node (lf 3162407) (lf 140754334613612) (lf 3162407) (lf 3162407))) (node (node (lf 125905692598437) (lf 7527082315773431414812) (lf 125905692598437) (lf 125905692598437)) (node (lf 125357748953220) (lf 1144008871808499756) (lf 125357748953220) (lf 125357748953220)) (node (lf 9298240007368016167084) (lf 882790748511567884) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3178857) (lf 8781325797102559870990) (lf 3178857) (lf 3178857)))) (node (node (node (lf 10000343173) (lf 138549404860446) (lf 1107975676206120996) (lf 10000343173)) (node (lf 26941189349415) (lf 1008901980485435422) (lf 26941189349415) (lf 26941189349415)) (node (lf 119311441748119) (lf 9298059832039456702516) (lf 119311441748119) (lf 119311441748119)) (node (lf 140204310421687) (lf 1130538756467507222) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 112711552966797) (lf 1144013272338382900) (lf 140753327816812) (lf 112711552966797)) (node (lf 846776247694688404) (lf 1008900885806055468) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 843877) (lf 918839882737614912) (lf 843877) (lf 843877)) (node (lf 17249050849) (lf 1071964473856475204) (lf 17249050849) (lf 17249050849))) (node (node (lf 963870385950048390) (lf 864776894657314844) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12685058221) (lf 139654084231294) (lf 12685058221) (lf 12685058221)) (node (lf 197919140266056) (lf 1135039062526099552) (lf 197919140266056) (lf 197919140266056)) (node (lf 3391803) (lf 8559964864919107715080) (lf 3391803) (lf 3391803))) (node (node (lf 10847144907794593103878) (lf 864776895999770652) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14564270277) (lf 7896017207143898185774) (lf 14564270277) (lf 14564270277)) (node (lf 140203907735727) (lf 1130485979371716622) (lf 140203907735727) (lf 140203907735727)) (node (lf 3195253) (lf 1153052356020912142) (lf 3195253) (lf 3195253)))) (node (node (node (lf 2617434119) (lf 16107503779) (lf 1071947978161913894) (lf 2617434119)) (node (lf 8781505959783715651750) (lf 918834384642424862) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 778267) (lf 9371909858729212428340) (lf 778267) (lf 778267)) (node (lf 17248887001) (lf 1130538757407031332) (lf 17248887001) (lf 17248887001))) (node (node (lf 1171597) (lf 105558753960000) (lf 1171597) (lf 1171597)) (node (lf 855784546461073558) (lf 900818892795478068) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1990891) (lf 9298167925027583557696) (lf 1990891) (lf 1990891)) (node (lf 3416479) (lf 138004682096720) (lf 3416479) (lf 3416479))) (node (node (lf 1279038238836817932) (lf 92369446404124) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 8523341855) (lf 7896017206044386557996) (lf 8523341855) (lf 8523341855)) (node (lf 7449976939) (lf 1130494775062216712) (lf 7449976939) (lf 7449976939)) (node (lf 3391821) (lf 1071975467697684488) (lf 3391821) (lf 3391821))) (node (node (lf 8486322024707295297670) (lf 9298077833243826683932) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535388921925) (lf 864786791604420654) (lf 44535388921925) (lf 44535388921925)) (node (lf 141303419347177) (lf 1130534357884059662) (lf 141303419347177) (lf 141303419347177)) (node (lf 3539325) (lf 972885281584218132) (lf 3539325) (lf 3539325)))) (node (node (node (lf 11342520453) (lf 1008900880973979692) (lf 1062968271127281712) (lf 11342520453)) (node (lf 132503030849705) (lf 1008916274136809502) (lf 132503030849705) (lf 132503030849705)) (node (lf 1663131) (lf 7896107283534492270646) (lf 1663131) (lf 1663131)) (node (lf 1711436586065756220) (lf 1130534359494672422) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 12013723795) (lf 131955086876748) (lf 12013723795) (lf 12013723795)) (node (lf 94905178124558540946620442) (lf 900825489865244736) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 16443580645) (lf 9298167929425630068808) (lf 16443580645) (lf 16443580645)) (node (lf 3391773) (lf 17181925592) (lf 3391773) (lf 3391773))) (node (node (lf 15033958556) (lf 9297933718055750565916) (lf 15033958556) (lf 15033958556)) (node (lf 565315) (lf 1080969475228434476) (lf 565315) (lf 565315)) (node (lf 132507057873101) (lf 1130534357481406472) (lf 132507057873101) (lf 132507057873101)) (node (lf 3440987) (lf 1153012773467504652) (lf 3440987) (lf 3440987))) (node (node (lf 1044931881915941000) (lf 94569274638366) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 1062970472097464516) (lf 131953072963630) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16309182643) (lf 118757658886164) (lf 16309182643) (lf 16309182643)) (node (lf 864776894858919964) (lf 7231871356900223533078) (lf 864776894858919964) (lf 864776894858919964)))))) (node (node (node (node (node (lf 548869) (lf 963859940924637212) (lf 972885281718435862) (lf 548869)) (node (lf 15772000427) (lf 109962437656606) (lf 15772000427) (lf 15772000427)) (node (lf 1062970472097415308) (lf 9298122879135705120814) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 68727329300565) (lf 1062934734143586324) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 1138699) (lf 819750793317302307) (lf 1153056756349190192) (lf 1138699)) (node (lf 132503030833321) (lf 963882476215304222) (lf 132503030833321) (lf 132503030833321)) (node (lf 16980353229) (lf 918834385179476022) (lf 16980353229) (lf 16980353229)) (node (lf 9445872513900345131228) (lf 140748629696550) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 3557007381) (lf 123151745450051) (lf 3557007381) (lf 3557007381)) (node (lf 2056381) (lf 131954281611328) (lf 2056381) (lf 2056381)) (node (lf 15906676901) (lf 963882476215369804) (lf 15906676901) (lf 15906676901)) (node (lf 3359007) (lf 1130537662458789992) (lf 3359007) (lf 3359007))) (node (node (lf 1351843) (lf 7379481341585722294300) (lf 1351843) (lf 1351843)) (node (lf 46734143692805) (lf 8265042159511796252716) (lf 46734143692805) (lf 46734143692805)) (node (lf 139104396091621) (lf 140747891343368) (lf 139104396091621) (lf 139104396091621)) (node (lf 3408225) (lf 118756651696140) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1089541) (lf 100066497314846) (lf 972868789983297572) (lf 1089541)) (node (lf 97318390243469) (lf 1008900880973791262) (lf 97318390243469) (lf 97318390243469)) (node (lf 133055269986450) (lf 7379562419573154644020) (lf 133055269986450) (lf 133055269986450)) (node (lf 13798700558169410289718) (lf 137998776270870) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 95118293049483) (lf 864790088998453300) (lf 129756868477008) (lf 95118293049483)) (node (lf 16308953267) (lf 138554572242974) (lf 16308953267) (lf 16308953267)) (node (lf 1843297) (lf 9371954895824997842998) (lf 1843297) (lf 1843297)) (node (lf 17249067261) (lf 140754334122032) (lf 17249067261) (lf 17249067261))) (node (node (lf 3691241495) (lf 1144037459110920259) (lf 3691241495) (lf 3691241495)) (node (lf 8389140541) (lf 123156577386580) (lf 8389140541) (lf 8389140541)) (node (lf 16577847527) (lf 1135030259721961556) (lf 16577847527) (lf 16577847527)) (node (lf 3326247) (lf 140754334695542) (lf 3326247) (lf 3326247))) (node (node (lf 125906229502117) (lf 9371756723147742019612) (lf 125906229502117) (lf 125906229502117)) (node (lf 15503909065) (lf 1080987067414741036) (lf 15503909065) (lf 15503909065)) (node (lf 1957999) (lf 138003205947404) (lf 1957999) (lf 1957999)) (node (lf 3342697) (lf 972874286065123342) (lf 3342697) (lf 3342697)))) (node (node (node (lf 13221601413) (lf 95668787241006) (lf 9076861023945032040484) (lf 13221601413)) (node (lf 61026184060943) (lf 864790088797028382) (lf 61026184060943) (lf 61026184060943)) (node (lf 16577650899) (lf 1080976072835170356) (lf 16577650899) (lf 16577650899)) (node (lf 135805189939383) (lf 792723704772952100) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 9961448981879698046982) (lf 100066497560630) (lf 9076897092324469669996) (lf 9961448981879698046982)) (node (lf 1098981675319459988) (lf 819750800967778350) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 876611) (lf 9371864829330008408128) (lf 876611) (lf 876611)) (node (lf 17248952545) (lf 140750642249755) (lf 17248952545) (lf 17248952545))) (node (node (lf 188425) (lf 1008892084880654364) (lf 188425) (lf 188425)) (node (lf 16980091037) (lf 7527055302971760164908) (lf 16980091037) (lf 16980091037)) (node (lf 15638257833) (lf 16846094363) (lf 15638257833) (lf 15638257833)) (node (lf 3408193) (lf 972868788104249352) (lf 3408193) (lf 3408193))) (node (node (lf 100616656707719) (lf 9371810766343270563868) (lf 100616656707719) (lf 100616656707719)) (node (lf 15638012041) (lf 7084369475098456277038) (lf 15638012041) (lf 15638012041)) (node (lf 17114718439) (lf 882790748645785614) (lf 17114718439) (lf 17114718439)) (node (lf 3277175) (lf 972859992816402452) (lf 3277175) (lf 3277175)))) (node (node (node (lf 10134610055) (lf 783720904101576748) (lf 1153049059096592422) (lf 10134610055)) (node (lf 1450033) (lf 1144014369366392862) (lf 1450033) (lf 1450033)) (node (lf 1810635) (lf 1144046258828066868) (lf 1810635) (lf 1810635)) (node (lf 140753999036632) (lf 882796796832153638) (lf 140753999036632) (lf 140753999036632))) (node (node (lf 1155209) (lf 131954280783936) (lf 1155209) (lf 1155209)) (node (lf 9076653868811560468630) (lf 131953476304948) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7315726437) (lf 918844280784126024) (lf 7315726437) (lf 7315726437)) (node (lf 3178761) (lf 17181139024) (lf 3178761) (lf 3178761))) (node (node (lf 103914386137229) (lf 1144006674798854172) (lf 103914386137229) (lf 103914386137229)) (node (lf 17114325175) (lf 7084369473998944649260) (lf 17114325175) (lf 17114325175)) (node (lf 16040943787) (lf 1130511267736879112) (lf 16040943787) (lf 16040943787)) (node (lf 3375445) (lf 9076861008551869251592) (lf 3375445) (lf 3375445))) (node (node (lf 128104984289447) (lf 1144000075715477532) (lf 128104984289447) (lf 128104984289447)) (node (lf 59928820162629) (lf 7527172397661583638574) (lf 59928820162629) (lf 59928820162629)) (node (lf 9445818464107210014896) (lf 1130485979774369812) (lf 9445818464107210014896) (lf 9445818464107210014896)) (node (lf 3539327) (lf 140747421122580) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 77978150488493595035746308) (lf 131952335355932) (lf 1153029266813255702) (lf 77978150488493595035746308)) (node (lf 8633859947400709554314) (lf 123156577386526) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1826959) (lf 9371954891426951331886) (lf 1826959) (lf 1826959)) (node (lf 16980549875) (lf 1130537656821645332) (lf 16980549875) (lf 16980549875))) (node (node (lf 11476787339) (lf 900815587817930787) (lf 140750642348100) (lf 11476787339)) (node (lf 12953460905) (lf 117653516222494) (lf 12953460905) (lf 12953460905)) (node (lf 6510338135) (lf 9371864823832450269238) (lf 6510338135) (lf 6510338135)) (node (lf 9335178535360133824700) (lf 96767425773616) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 46732801187861) (lf 138546787287107) (lf 46732801187861) (lf 46732801187861)) (node (lf 2056383) (lf 109962437754952) (lf 2056383) (lf 2056383)) (node (lf 9003074085041038983332) (lf 8265105227498765598796) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3522847) (lf 1130534364192292972) (lf 3522847) (lf 3522847))) (node (node (lf 1351717) (lf 8264925057125391384604) (lf 1351717) (lf 1351717)) (node (lf 97926681115943859833552900) (lf 918828887621337132) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 139104396091565) (lf 698140415009931276) (lf 139104396091565) (lf 139104396091565)) (node (lf 3514795) (lf 140751985016844) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4630585349) (lf 5637693470) (lf 972874287541518372) (lf 4630585349)) (node (lf 6936768500368374268044) (lf 810743593928343582) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1531270608053633044) (lf 8265006135112823734324) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 17114783975) (lf 1044920335768289302) (lf 17114783975) (lf 17114783975))) (node (node (lf 13758472325) (lf 963869287243235380) (lf 1108013059601662032) (lf 13758472325)) (node (lf 3557072917) (lf 810742502201393196) (lf 3557072917) (lf 3557072917)) (node (lf 193520556818512) (lf 7527172407557188288576) (lf 193520556818512) (lf 193520556818512)) (node (lf 17249067249) (lf 118760409694235) (lf 17249067249) (lf 17249067249))) (node (node (lf 47832447049751) (lf 139654083887171) (lf 47832447049751) (lf 47832447049751)) (node (lf 4094009373) (lf 131955758006358) (lf 4094009373) (lf 4094009373)) (node (lf 16577781927) (lf 1144052852273938516) (lf 16577781927) (lf 16577781927)) (node (lf 3178801) (lf 666607517010395144) (lf 3178801) (lf 3178801))) (node (node (lf 8412526040113757855906) (lf 7896026204447548293148) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1646665) (lf 1144046258291195948) (lf 1646665) (lf 1646665)) (node (lf 140203907735787) (lf 1130533258238197772) (lf 140203907735787) (lf 140203907735787)) (node (lf 3162479) (lf 1153029266276384782) (lf 3162479) (lf 3162479)))) (node (node (node (lf 7231862348606289805445) (lf 105564391104576) (lf 972874287675736102) (lf 7231862348606289805445)) (node (lf 61026049777679) (lf 963869282075574302) (lf 61026049777679) (lf 61026049777679)) (node (lf 9076798002144061571222) (lf 1008905279020630068) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577896665) (lf 138003206144036) (lf 16577896665) (lf 16577896665))) (node (node (lf 1171595) (lf 1135007172595253302) (lf 1171595) (lf 1171595)) (node (lf 3691307031) (lf 963865989043896366) (lf 3691307031) (lf 3691307031)) (node (lf 1892581) (lf 1135012667535818816) (lf 1892581) (lf 1892581)) (node (lf 3162371) (lf 14496784464) (lf 3162371) (lf 3162371))) (node (node (lf 237595) (lf 774711505353801756) (lf 237595) (lf 237595)) (node (lf 4362592287) (lf 9297942734051098345516) (lf 4362592287) (lf 4362592287)) (node (lf 15638241449) (lf 698136016694919176) (lf 15638241449) (lf 15638241449)) (node (lf 3547567) (lf 8707745983091911983112) (lf 3547567) (lf 3547567))) (node (node (lf 127005875364007) (lf 8265042150715703230492) (lf 127005875364007) (lf 127005875364007)) (node (lf 1663051) (lf 7896026214343152943150) (lf 1663051) (lf 1663051)) (node (lf 9372026984762366017710) (lf 118757658837006) (lf 9372026984762366017710) (lf 9372026984762366017710)) (node (lf 3219847) (lf 8707601874500905631764) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1237127) (lf 864785697394393132) (lf 882802289357127728) (lf 1237127)) (node (lf 167130062790700) (lf 963875879145439262) (lf 167130062790700) (lf 167130062790700)) (node (lf 1827019) (lf 864791189650931766) (lf 1827019) (lf 1827019)) (node (lf 1040507) (lf 118758397141030) (lf 1040507) (lf 1040507))) (node (node (lf 96766553849992) (lf 1144019866924638272) (lf 96766553849992) (lf 96766553849992)) (node (lf 532533) (lf 900819992307105846) (lf 532533) (lf 532533)) (node (lf 7852630117) (lf 1008916274136907848) (lf 7852630117) (lf 7852630117)) (node (lf 3195149) (lf 129756868862060) (lf 3195149) (lf 3195149))) (node (node (lf 10551960982613777399830) (lf 7084324429206577840156) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4362592305) (lf 1080963977670213676) (lf 4362592305) (lf 4362592305)) (node (lf 68726792478765) (lf 118757658787848) (lf 68726792478765) (lf 68726792478765)) (node (lf 3539285) (lf 5534689831825006821388) (lf 3539285) (lf 3539285))) (node (node (lf 128104447385737) (lf 9371909845535072895004) (lf 128104447385737) (lf 128104447385737)) (node (lf 12249124497688531386436) (lf 9298059828740921819182) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1153054011597586608) (lf 1130494775867523092) (lf 1153054011597586608) (lf 1153054011597586608)) (node (lf 774708756574732316) (lf 1153049057888632852) (lf 774708756574732316) (lf 774708756574732316))))) (node (node (node (node (lf 1335429) (lf 1144000075715338268) (lf 140747555340310) (lf 1335429)) (node (lf 26941055082509) (lf 783720896249823262) (lf 26941055082509) (lf 26941055082509)) (node (lf 184723389907016) (lf 7379517383576880857140) (lf 184723389907016) (lf 184723389907016)) (node (lf 16980549813) (lf 747682760361295894) (lf 16980549813) (lf 16980549813))) (node (node (lf 24740957888517) (lf 963865983540813870) (lf 140751985475652) (lf 24740957888517)) (node (lf 8855301943827497320616) (lf 139646433132574) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 6376054815) (lf 1135007169977679926) (lf 6376054815) (lf 6376054815)) (node (lf 115457101795695841518534718) (lf 1044931880975925296) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 85771907383428) (lf 131955757334595) (lf 85771907383428) (lf 85771907383428)) (node (lf 1400987) (lf 1135017068535447624) (lf 1400987) (lf 1400987)) (node (lf 7047274535) (lf 1080987069562224716) (lf 7047274535) (lf 7047274535)) (node (lf 3260709) (lf 1108015261108060268) (lf 3260709) (lf 3260709))) (node (node (lf 88255274414894044026257412) (lf 6715425576528734748700) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 125358017413317) (lf 1008900880974118956) (lf 125358017413317) (lf 125358017413317)) (node (lf 130307497500845) (lf 1130494775330652172) (lf 130307497500845) (lf 130307497500845)) (node (lf 3260771) (lf 1153052355886694412) (lf 3260771) (lf 3260771)))) (node (node (node (lf 4630683653) (lf 123151745310750) (lf 118758262308900) (lf 4630683653)) (node (lf 8707709974640019669132) (lf 918829986595848222) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1540282755446358038) (lf 900818887158333492) (lf 1540282755446358038) (lf 1540282755446358038)) (node (lf 16577781943) (lf 1071941933532561430) (lf 16577781943) (lf 16577781943))) (node (node (lf 95118293049477) (lf 131953476263988) (lf 1062977069904658536) (lf 95118293049477)) (node (lf 99517816152213) (lf 918828893258481708) (lf 99517816152213) (lf 99517816152213)) (node (lf 17248821469) (lf 1080973874617188416) (lf 17248821469) (lf 17248821469)) (node (lf 141304358904001) (lf 1130531062973005892) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 100065692762246) (lf 783712100156686364) (lf 100065692762246) (lf 100065692762246)) (node (lf 12953559213) (lf 1135030262674980960) (lf 12953559213) (lf 12953559213)) (node (lf 197919140266084) (lf 1135039061855010902) (lf 197919140266084) (lf 197919140266084)) (node (lf 3277107) (lf 7231799291609604079624) (lf 3277107) (lf 3277107))) (node (node (lf 1368103) (lf 9371765730346996776988) (lf 1368103) (lf 1368103)) (node (lf 57729796874249) (lf 7379508373079091216430) (lf 57729796874249) (lf 57729796874249)) (node (lf 16175194343) (lf 1107970729880502284) (lf 16175194343) (lf 16175194343)) (node (lf 3342703) (lf 140751985033230) (lf 3342703) (lf 3342703)))) (node (node (node (lf 2617319431) (lf 123156577935456) (lf 972885282792177702) (lf 2617319431)) (node (lf 131403384971431) (lf 1144013269854748702) (lf 131403384971431) (lf 131403384971431)) (node (lf 123159866687688) (lf 8265105214304626065460) (lf 123159866687688) (lf 123159866687688)) (node (lf 17248985321) (lf 1130533259848810532) (lf 17248985321) (lf 17248985321))) (node (node (lf 11745222795) (lf 918839888039215168) (lf 11745222795) (lf 11745222795)) (node (lf 65424633159703) (lf 1144009974139043886) (lf 65424633159703) (lf 65424633159703)) (node (lf 1925351) (lf 9298122889031309770816) (lf 1925351) (lf 1925351)) (node (lf 3227907) (lf 129752774836304) (lf 3227907) (lf 3227907))) (node (node (lf 1269899) (lf 864783497901375516) (lf 1269899) (lf 1269899)) (node (lf 8523341879) (lf 7379508371979579588652) (lf 8523341879) (lf 8523341879)) (node (lf 15638012073) (lf 1130485978969063432) (lf 15638012073) (lf 15638012073)) (node (lf 3342661) (lf 1107960283043332104) (lf 3342661) (lf 3342661))) (node (node (lf 8486322024707362447522) (lf 7896125283639350624284) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1925323) (lf 9371765740242601426990) (lf 1925323) (lf 1925323)) (node (lf 141303419363561) (lf 1062934733740933134) (lf 141303419363561) (lf 141303419363561)) (node (lf 3441021) (lf 9002803822876323872788) (lf 3441021) (lf 3441021)))) (node (node (node (lf 1188989884648439812) (lf 94568939421740) (lf 1071953475720052784) (lf 1188989884648439812)) (node (lf 132503030849709) (lf 1144019866924613662) (lf 132503030849709) (lf 132503030849709)) (node (lf 2056403) (lf 9298023804341949300790) (lf 2056403) (lf 2056403)) (node (lf 2056427) (lf 1062940781927301158) (lf 2056427) (lf 2056427))) (node (node (lf 10134659219) (lf 112155823800387) (lf 10134659219) (lf 10134659219)) (node (lf 1007677) (lf 131953610522678) (lf 1007677) (lf 1007677)) (node (lf 7852564517) (lf 8265105225299742343240) (lf 7852564517) (lf 7852564517)) (node (lf 3326231) (lf 138005085618292) (lf 3326231) (lf 3326231))) (node (node (lf 1843357) (lf 7895981168451274506268) (lf 1843357) (lf 1843357)) (node (lf 17248559293) (lf 864785692092792876) (lf 17248559293) (lf 17248559293)) (node (lf 13429788191944845590572) (lf 1062934733338279944) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3539287) (lf 972867688861040652) (lf 3539287) (lf 3539287))) (node (node (lf 8560081976655523119240) (lf 1135039057962696732) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 130306960629957) (lf 1080976072432517166) (lf 130306960629957) (lf 130306960629957)) (node (lf 16577896691) (lf 1130511268542185492) (lf 16577896691) (lf 16577896691)) (node (lf 819744752848519196) (lf 738672807629848598) (lf 819744752848519196) (lf 819744752848519196))))) (node (node (node (node (lf 1204363) (lf 95668450738206) (lf 1153049058022850582) (lf 1204363)) (node (lf 90673421238059478307651620) (lf 900814488306286622) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 102158438002440724053245970) (lf 8264961099116549947444) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 2023543) (lf 882787994900324374) (lf 2023543) (lf 2023543))) (node (node (lf 9887797121270128132100) (lf 1144009971319816227) (lf 9076861041537218084932) (lf 9887797121270128132100)) (node (lf 12282405043) (lf 1144031961552699422) (lf 12282405043) (lf 12282405043)) (node (lf 17114603743) (lf 9298122883533751631926) (lf 17114603743) (lf 17114603743)) (node (lf 9445881521099734106302) (lf 1071953478740197424) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 98966516703364) (lf 131956429054048) (lf 98966516703364) (lf 98966516703364)) (node (lf 1548349) (lf 131955086917708) (lf 1548349) (lf 1548349)) (node (lf 16040927463) (lf 9372081008709192351820) (lf 16040927463) (lf 16040927463)) (node (lf 3211559) (lf 1099009161364930670) (lf 3211559) (lf 3211559))) (node (node (lf 99517145063557) (lf 7896017197248293535772) (lf 99517145063557) (lf 99517145063557)) (node (lf 125358017388676) (lf 8265105209906579554348) (lf 125358017388676) (lf 125358017388676)) (node (lf 8855504637150434525356) (lf 1130511268005314572) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3211625) (lf 738668409583337486) (lf 3211625) (lf 3211625)))) (node (node (node (lf 11074084997) (lf 138546787147806) (lf 140748494864420) (lf 11074084997)) (node (lf 26941189349391) (lf 131953072652318) (lf 26941189349391) (lf 26941189349391)) (node (lf 14967054551) (lf 9371846808334429126708) (lf 14967054551) (lf 14967054551)) (node (lf 135805995245751) (lf 140747554906134) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 7527046286980775231620) (lf 1144013269854871604) (lf 140753462034542) (lf 7527046286980775231620)) (node (lf 1098981675319574692) (lf 131952939434028) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 876645) (lf 7896125303430559924288) (lf 876645) (lf 876645)) (node (lf 17249050817) (lf 1130534361507938372) (lf 17249050817) (lf 17249050817))) (node (node (lf 117659959222406) (lf 900805692213149724) (lf 117659959222406) (lf 117659959222406)) (node (lf 12685058205) (lf 1144052855092527228) (lf 12685058205) (lf 12685058205)) (node (lf 197919140249672) (lf 1144046261780856928) (lf 197919140249672) (lf 197919140249672)) (node (lf 3506491) (lf 8707538817509052563464) (lf 3506491) (lf 3506491))) (node (node (lf 10847144912192639614982) (lf 7896071240443822080028) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 15638012101) (lf 8264952088618760306734) (lf 15638012101) (lf 15638012101)) (node (lf 16175194287) (lf 738675560569667598) (lf 16175194287) (lf 16175194287)) (node (lf 3277173) (lf 6124994653782087483412) (lf 3277173) (lf 3277173)))) (node (node (node (lf 9597689991) (lf 138549740724348) (lf 140748629082150) (lf 9597689991)) (node (lf 8781442908838841073806) (lf 100061195714590) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 680011) (lf 1080987067951611956) (lf 680011) (lf 680011)) (node (lf 1153056760913527000) (lf 140748495478820) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 11879440525) (lf 963875879145463872) (lf 11879440525) (lf 11879440525)) (node (lf 1107989974220161190) (lf 918833291304992820) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1925283) (lf 9371954901322555981888) (lf 1925283) (lf 1925283)) (node (lf 3449251) (lf 134150821412944) (lf 3449251) (lf 3449251))) (node (node (lf 1279055281468424212) (lf 963862689703706652) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 12953575607) (lf 8264952087519248678956) (lf 12953575607) (lf 12953575607)) (node (lf 16040960235) (lf 792718755695558664) (lf 16040960235) (lf 16040960235)) (node (lf 3457357) (lf 1108004264716713992) (lf 3457357) (lf 3457357))) (node (node (lf 97318121824421) (lf 9371864809538799108124) (lf 97318121824421) (lf 97318121824421)) (node (lf 44535388921869) (lf 7896071250339426730030) (lf 44535388921869) (lf 44535388921869)) (node (lf 132507057856689) (lf 1107970730014720014) (lf 132507057856689) (lf 132507057856689)) (node (lf 3359103) (lf 8560172037099036901396) (lf 3359103) (lf 3359103)))) (node (node (node (lf 13490004101) (lf 131952939393068) (lf 1071975470382039088) (lf 13490004101)) (node (lf 12953460911) (lf 131954817695774) (lf 12953460911) (lf 12953460911)) (node (lf 9224371956932425629850) (lf 8265042165009354391606) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1711436586065690684) (lf 1098969578946330662) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 14161207443) (lf 1144026466477916236) (lf 14161207443) (lf 14161207443)) (node (lf 1564861) (lf 918839888374759488) (lf 1564861) (lf 1564861)) (node (lf 15638241477) (lf 9371954905720602493000) (lf 15638241477) (lf 15638241477)) (node (lf 3440925) (lf 1062977065811017832) (lf 3440925) (lf 3440925))) (node (node (lf 303139) (lf 9371720694350722990108) (lf 303139) (lf 303139)) (node (lf 614467) (lf 9298023798844391161900) (lf 614467) (lf 614467)) (node (lf 132507057873069) (lf 1098963530357309448) (lf 132507057873069) (lf 132507057873069)) (node (lf 3473755) (lf 972874285930905612) (lf 3473755) (lf 3473755))) (node (node (lf 1400875) (lf 95668786282526) (lf 1400875) (lf 1400875)) (node (lf 990904631520952460) (lf 1135002771931168814) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 9224480056519836713138) (lf 118757188919316) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 918823944650850332) (lf 8781397859094644441110) (lf 918823944650850332) (lf 918823944650850332)))))) (node (node (node (node (node (lf 90119) (lf 963856087936163868) (lf 8560172038198548529174) (lf 90119)) (node (lf 11745452171) (lf 112161460944926) (lf 11745452171) (lf 11745452171)) (node (lf 1958091) (lf 9371909855430677545006) (lf 1958091) (lf 1958091)) (node (lf 68727329169461) (lf 1130533258775068692) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1006739467) (lf 819750800632234030) (lf 118760409792580) (lf 1006739467)) (node (lf 12953460909) (lf 131955086163998) (lf 12953460909) (lf 12953460909)) (node (lf 14832738461) (lf 7896125297933001785398) (lf 14832738461) (lf 14832738461)) (node (lf 9445872513900345131196) (lf 140754334040102) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 5704491029) (lf 16107462740) (lf 5704491029) (lf 5704491029)) (node (lf 1564851) (lf 1135012670488936512) (lf 1564851) (lf 1564851)) (node (lf 16443547845) (lf 1008918473160163404) (lf 16443547845) (lf 16443547845)) (node (lf 3408159) (lf 1130538761970434152) (lf 3408159) (lf 3408159))) (node (node (lf 1368227) (lf 7527055294175667142684) (lf 1368227) (lf 1368227)) (node (lf 97926681115943860034904130) (lf 1080973873275011116) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 132507057823949) (lf 140754333794312) (lf 132507057823949) (lf 132507057823949)) (node (lf 3440993) (lf 140746884251660) (lf 3440993) (lf 3440993)))) (node (node (node (lf 872488965) (lf 100060054863902) (lf 8781397866791225835556) (lf 872488965)) (node (lf 130304007577765) (lf 131952938418206) (lf 130304007577765) (lf 130304007577765)) (node (lf 64327135158341) (lf 7527136372163099492404) (lf 64327135158341) (lf 64327135158341)) (node (lf 17114783987) (lf 118757658902550) (lf 17114783987) (lf 17114783987))) (node (node (lf 112710479093899) (lf 918833285130780707) (lf 130856380121168) (lf 112710479093899)) (node (lf 16308920467) (lf 139654083887134) (lf 16308920467) (lf 16308920467)) (node (lf 193520556818512) (lf 1135039059707527222) (lf 193520556818512) (lf 193520556818512)) (node (lf 141304359002353) (lf 107757508788251) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 5838725143) (lf 138554572562556) (lf 5838725143) (lf 5838725143)) (node (lf 4094074925) (lf 16107503700) (lf 4094074925) (lf 4094074925)) (node (lf 1958119) (lf 1144037459110920276) (lf 1958119) (lf 1958119)) (node (lf 3375405) (lf 972854494452875272) (lf 3375405) (lf 3375405))) (node (node (lf 125905692565637) (lf 7084369465202851627036) (lf 125905692565637) (lf 125905692565637)) (node (lf 1892567) (lf 9298167914032467279916) (lf 1892567) (lf 1892567)) (node (lf 69826438324271) (lf 1044920335097200652) (lf 69826438324271) (lf 69826438324271)) (node (lf 3195245) (lf 1153018271159943182) (lf 3195245) (lf 3195245)))) (node (node (node (lf 11074183301) (lf 98967322124340) (lf 1153051257985663012) (lf 11074183301)) (node (lf 25841409253391) (lf 900818886352863262) (lf 25841409253391) (lf 25841409253391)) (node (lf 14430134423) (lf 9298077846437966217268) (lf 14430134423) (lf 14430134423)) (node (lf 9372058511608756486326) (lf 1130500274499485732) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1215988393071165446) (lf 963870381587324982) (lf 1153056760375722092) (lf 1215988393071165446)) (node (lf 1499191) (lf 864786797241565230) (lf 1499191) (lf 1499191)) (node (lf 942147) (lf 963875879145603136) (lf 942147) (lf 942147)) (node (lf 17248952513) (lf 140750642962500) (lf 17248952513) (lf 17248952513))) (node (node (lf 172041) (lf 131951864561692) (lf 172041) (lf 172041)) (node (lf 1564735) (lf 783720898799976492) (lf 1564735) (lf 1564735)) (node (lf 16175145189) (lf 129752774959212) (lf 16175145189) (lf 16175145189)) (node (lf 3473729) (lf 1153012773199069192) (lf 3473729) (lf 3473729))) (node (node (lf 127005875314855) (lf 7527172387765978988572) (lf 127005875314855) (lf 127005875314855)) (node (lf 128107668906181) (lf 7379517380278345973806) (lf 128107668906181) (lf 128107668906181)) (node (lf 140203773452463) (lf 1130511268139532302) (lf 140203773452463) (lf 140203773452463)) (node (lf 3342711) (lf 1153003977911222292) (lf 3342711) (lf 3342711)))) (node (node (node (lf 11208351879) (lf 810742501865848876) (lf 9076861025044543668262) (lf 11208351879)) (node (lf 35737416622125) (lf 900825483422728222) (lf 35737416622125) (lf 35737416622125)) (node (lf 2056413) (lf 9372080995515052818484) (lf 2056413) (lf 2056413)) (node (lf 140753864818904) (lf 1130511269750145062) (lf 140753864818904) (lf 140753864818904))) (node (node (lf 11879424137) (lf 1135012670153392192) (lf 11879424137) (lf 11879424137)) (node (lf 4362526773) (lf 1135006073419169844) (lf 4362526773) (lf 4362526773)) (node (lf 7852597349) (lf 8265060189303468556360) (lf 7852597349) (lf 7852597349)) (node (lf 3211529) (lf 17181925456) (lf 3211529) (lf 3211529))) (node (node (lf 8117414155484147122316) (lf 6420241642551826022428) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 17114325167) (lf 819749695819005996) (lf 17114325167) (lf 17114325167)) (node (lf 9224444023324234301610) (lf 85221278613512) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3391829) (lf 1153051256106614792) (lf 3391829) (lf 3391829))) (node (node (lf 128104447402121) (lf 8265105201110486532124) (lf 128104447402121) (lf 128104447402121)) (node (lf 44535388872717) (lf 900815588623450158) (lf 44535388872717) (lf 44535388872717)) (node (lf 1085498367919587504) (lf 738675560972320788) (lf 1085498367919587504) (lf 1085498367919587504)) (node (lf 89620666892316) (lf 1044953870738718740) (lf 89620666892316) (lf 89620666892316))))) (node (node (node (node (lf 1106053) (lf 131951864864796) (lf 118757322784790) (lf 1106053)) (node (lf 1417261) (lf 16107503646) (lf 1417261) (lf 1417261)) (node (lf 1958031) (lf 1144046258425413678) (lf 1958031) (lf 1958031)) (node (lf 16443662517) (lf 1130538756333289492) (lf 16443662517) (lf 16443662517))) (node (node (lf 7453250302387237781643) (lf 900815593925050414) (lf 1044953873959944260) (lf 7453250302387237781643)) (node (lf 132504104607913) (lf 123151745450014) (lf 132504104607913) (lf 132504104607913)) (node (lf 8523620447) (lf 963870381587464246) (lf 8523620447) (lf 8523620447)) (node (lf 2089087) (lf 138000521101360) (lf 2089087) (lf 2089087))) (node (node (lf 99516339626131) (lf 139646433132611) (lf 99516339626131) (lf 99516339626131)) (node (lf 1466539) (lf 963880282695057480) (lf 1466539) (lf 1466539)) (node (lf 1892455) (lf 1080981572004003916) (lf 1892455) (lf 1892455)) (node (lf 3178789) (lf 1099008061853302892) (lf 3178789) (lf 3178789))) (node (node (lf 10773132750418740527108) (lf 1080959578549895196) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 125907840344261) (lf 1080976072298299436) (lf 125907840344261) (lf 125907840344261)) (node (lf 132507057627309) (lf 738675560435449868) (lf 132507057627309) (lf 132507057627309)) (node (lf 3539297) (lf 8707908114877520871436) (lf 3539297) (lf 3539297)))) (node (node (node (lf 2483134469) (lf 117658683621406) (lf 1153018272636338212) (lf 2483134469)) (node (lf 8707709976289488486564) (lf 819750793317302302) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1531287650685304852) (lf 1080969475765305396) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 17114783959) (lf 1130531059885998102) (lf 17114783959) (lf 17114783959))) (node (node (lf 11611119757) (lf 963869282075697204) (lf 1108015258624950352) (lf 11611119757)) (node (lf 7852171301) (lf 819749701456150572) (lf 7852171301) (lf 7852171301)) (node (lf 23623114832) (lf 900825484228100160) (lf 23623114832) (lf 23623114832)) (node (lf 17249067233) (lf 118760410406980) (lf 17249067233) (lf 17249067233))) (node (node (lf 84023517546408279781031942) (lf 1144052852273938499) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 8389107757) (lf 1135024765116842070) (lf 8389107757) (lf 8389107757)) (node (lf 1892519) (lf 1080987070233313366) (lf 1892519) (lf 1892519)) (node (lf 3211569) (lf 972858892499451912) (lf 3211569) (lf 3211569))) (node (node (lf 8412490009117514285188) (lf 8264961085922410414108) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 57729796874309) (lf 9372080991117006307372) (lf 57729796874309) (lf 57729796874309)) (node (lf 16175194347) (lf 1071941932861472780) (lf 16175194347) (lf 16175194347)) (node (lf 3244399) (lf 118756785913870) (lf 3244399) (lf 3244399)))) (node (node (node (lf 1105927) (lf 112161460944931) (lf 9076590809066900946982) (lf 1105927)) (node (lf 97318524477583) (lf 1008905279020367902) (lf 97318524477583) (lf 97318524477583)) (node (lf 15101272279) (lf 131953475616820) (lf 15101272279) (lf 15101272279)) (node (lf 17249001705) (lf 1044925283906158628) (lf 17249001705) (lf 17249001705))) (node (node (lf 11745222791) (lf 1135007169977540662) (lf 11745222791) (lf 11745222791)) (node (lf 7986405415) (lf 1008901985317683246) (lf 7986405415) (lf 7986405415)) (node (lf 1925349) (lf 1144019866924777536) (lf 1925349) (lf 1925349)) (node (lf 3187075) (lf 16846094416) (lf 3187075) (lf 3187075))) (node (node (lf 253979) (lf 783718704608559132) (lf 253979) (lf 253979)) (node (lf 8523358271) (lf 9371729710346070769708) (lf 8523358271) (lf 8523358271)) (node (lf 16175145161) (lf 1130481580922486792) (lf 16175145161) (lf 16175145161)) (node (lf 3195205) (lf 9076680864566774104072) (lf 3195205) (lf 3195205))) (node (node (lf 127005338427527) (lf 1080973872201269276) (lf 127005338427527) (lf 127005338427527)) (node (lf 1679563) (lf 8264961095818015064110) (lf 1679563) (lf 1679563)) (node (lf 132507192107241) (lf 138003205963790) (lf 132507192107241) (lf 132507192107241)) (node (lf 3375485) (lf 7231871355800711905300) (lf 3375485) (lf 3375485)))) (node (node (node (lf 1368199) (lf 864785690951942188) (lf 972885283463266352) (lf 1368199)) (node (lf 97318524526761) (lf 1008911876090232862) (lf 97318524526761) (lf 97318524526761)) (node (lf 2056415) (lf 7896071254737473241142) (lf 2056415) (lf 2056415)) (node (lf 2072827) (lf 138003206160422) (lf 2072827) (lf 2072827))) (node (node (lf 1204243) (lf 109956800512067) (lf 1204243) (lf 1204243)) (node (lf 171528109342772) (lf 918834390816620598) (lf 171528109342772) (lf 171528109342772)) (node (lf 7315693637) (lf 131954817794120) (lf 7315693637) (lf 7315693637)) (node (lf 3244301) (lf 138004548747372) (lf 3244301) (lf 3244301))) (node (node (lf 10551960982613777399822) (lf 7379472334386467536924) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1441187619047702576) (lf 9297978762848117375020) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 68726792429645) (lf 138003205914632) (lf 68726792429645) (lf 68726792429645)) (node (lf 3359063) (lf 972858892767887372) (lf 3359063) (lf 3359063))) (node (node (lf 128104984289417) (lf 1080987066340999196) (lf 128104984289417) (lf 128104984289417)) (node (lf 12248998395249496195084) (lf 9371846805035894243374) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1990771) (lf 792718756500865044) (lf 1990771) (lf 1990771)) (node (lf 783715955829489692) (lf 9003074038853966594068) (lf 783715955829489692) (lf 783715955829489692))))) (node (node (node (node (lf 1138823) (lf 11274575902) (lf 1044953870872936470) (lf 1138823)) (node (lf 59926672416805) (lf 810742494416699422) (lf 59926672416805) (lf 59926672416805)) (node (lf 184724396580940) (lf 7527091336166825705524) (lf 184724396580940) (lf 184724396580940)) (node (lf 16443547829) (lf 1130494776001740822) (lf 16443547829) (lf 16443547829))) (node (node (lf 42333143932933) (lf 1008901984982138926) (lf 8707908145663846449220) (lf 42333143932933)) (node (lf 1466419) (lf 1008923970718318622) (lf 1466419) (lf 1466419)) (node (lf 8523603999) (lf 1144014369366638646) (lf 8523603999) (lf 8523603999)) (node (lf 141304358953199) (lf 1130531061630828592) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 98966516703378) (lf 1135024764781297750) (lf 98966516703378) (lf 98966516703378)) (node (lf 2056363) (lf 1144024267790205000) (lf 2056363) (lf 2056363)) (node (lf 7986864231) (lf 9371954907919625748556) (lf 7986864231) (lf 7986864231)) (node (lf 3309861) (lf 1108015258960576620) (lf 3309861) (lf 3309861))) (node (node (lf 99517413531813) (lf 7084360458003596869660) (lf 99517413531813) (lf 99517413531813)) (node (lf 112163609419908) (lf 131952938745900) (lf 112163609419908) (lf 112163609419908)) (node (lf 139104127393965) (lf 792718755963994124) (lf 139104127393965) (lf 139104127393965)) (node (lf 3309923) (lf 6124994650483552600078) (lf 3309923) (lf 3309923)))) (node (node (node (lf 4630814725) (lf 16107462686) (lf 1044925280483409956) (lf 4630814725)) (node (lf 8707709976289488437388) (lf 95663149137950) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12618104422856248672278) (lf 8265042163909842763828) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16577650871) (lf 1130534358420930582) (lf 16577650871) (lf 16577650871))) (node (node (lf 112710479093893) (lf 1135006073083625524) (lf 140753059381352) (lf 112710479093893)) (node (lf 103915996881045) (lf 94569274966060) (lf 103915996881045) (lf 103915996881045)) (node (lf 17248821465) (lf 9298059838636526469184) (lf 17248821465) (lf 17248821465)) (node (lf 141304358772929) (lf 1062957274601717828) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 117657878806662) (lf 810733698323562524) (lf 117657878806662) (lf 117657878806662)) (node (lf 12953559197) (lf 1144037461929738336) (lf 12953559197) (lf 12953559197)) (node (lf 1621353597059760200) (lf 1144046261109768278) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3277113) (lf 675614716265152520) (lf 3277113) (lf 3277113))) (node (node (lf 10846928735012479320070) (lf 7379562406379015110684) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1477237857751474244) (lf 7527082325669036064814) (lf 1477237857751474244) (lf 1477237857751474244)) (node (lf 132507192058031) (lf 698139315632504846) (lf 132507192058031) (lf 132507192058031)) (node (lf 3482023) (lf 9076861011850404134926) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1543626759) (lf 123156577386563) (lf 1153029267886997542) (lf 1543626759)) (node (lf 131403384938639) (lf 864791188308672542) (lf 131403384938639) (lf 131403384938639)) (node (lf 778323) (lf 1080981570393391156) (lf 778323) (lf 778323)) (node (lf 17248985305) (lf 1071946881670430756) (lf 17248985305) (lf 17248985305))) (node (node (lf 11745222791) (lf 918839882200670272) (lf 11745222791) (lf 11745222791)) (node (lf 105015642742935) (lf 819754099502661684) (lf 105015642742935) (lf 105015642742935)) (node (lf 1990887) (lf 9371909865326282195008) (lf 1990887) (lf 1990887)) (node (lf 3293443) (lf 138004547862608) (lf 3293443) (lf 3293443))) (node (node (lf 1286173) (lf 900812294920405020) (lf 1286173) (lf 1286173)) (node (lf 4228243487) (lf 7527082324569524437036) (lf 4228243487) (lf 4228243487)) (node (lf 8855486620552901755048) (lf 738675560167014408) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3375433) (lf 1044953869933412360) (lf 3375433) (lf 3375433))) (node (node (lf 8486285992611741450374) (lf 8265060165114212745244) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1663115) (lf 7379562416274619760686) (lf 1663115) (lf 1663115)) (node (lf 132507192074417) (lf 1130533258372415502) (lf 132507192074417) (lf 132507192074417)) (node (lf 3473789) (lf 1153018271562596372) (lf 3473789) (lf 3473789)))) (node (node (node (lf 11342520455) (lf 94563637682220) (lf 140749300170800) (lf 11342520455)) (node (lf 106114751783081) (lf 109956800512030) (lf 106114751783081) (lf 106114751783081)) (node (lf 1728667) (lf 9371810780636921724982) (lf 1728667) (lf 1728667)) (node (lf 2072701) (lf 1130533259983028262) (lf 2072701) (lf 2072701))) (node (node (lf 12013707411) (lf 963882476215304259) (lf 12013707411) (lf 12013707411)) (node (lf 516123) (lf 1135007172930797622) (lf 516123) (lf 516123)) (node (lf 6778560549) (lf 9298122893429356281928) (lf 6778560549) (lf 6778560549)) (node (lf 3424537) (lf 138005219836022) (lf 3424537) (lf 3424537))) (node (node (lf 15101075613) (lf 8264916049926136627228) (lf 15101075613) (lf 15101075613)) (node (lf 17248559281) (lf 7896071249239915102252) (lf 17248559281) (lf 17248559281)) (node (lf 13429720636300764741676) (lf 1130533257969762312) (lf 13429720636300764741676) (lf 13429720636300764741676)) (node (lf 3359067) (lf 1153011673955860492) (lf 3359067) (lf 3359067))) (node (node (lf 1044928033423917192) (lf 1144046257217454108) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 121509793800333) (lf 9298077843139431333934) (lf 121509793800333) (lf 121509793800333)) (node (lf 16443662547) (lf 85222083919892) (lf 16443662547) (lf 16443662547)) (node (lf 819740898585133084) (lf 1153011674626949142) (lf 819740898585133084) (lf 819740898585133084))))) (node (node (node (node (lf 1335435) (lf 98959536447518) (lf 9076861016248450646038) (lf 1335435)) (node (lf 90673421238059478307651596) (lf 918828887084204062) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 16309215443) (lf 1080963978207084596) (lf 16309215443) (lf 16309215443)) (node (lf 69826975260759) (lf 882790749182656534) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 10537246859) (lf 1144009973803499566) (lf 1153051260133146692) (lf 10537246859)) (node (lf 12148170899) (lf 131956428505118) (lf 12148170899) (lf 12148170899)) (node (lf 1827031) (lf 9371909859828724056118) (lf 1827031) (lf 1827031)) (node (lf 9445881521099733975230) (lf 1107982275759226928) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1237015) (lf 131956428505155) (lf 1237015) (lf 1237015)) (node (lf 4362575925) (lf 1135019267558703180) (lf 4362575925) (lf 4362575925)) (node (lf 16577798375) (lf 131955757334612) (lf 16577798375) (lf 16577798375)) (node (lf 3227943) (lf 1130538762373087342) (lf 3227943) (lf 3227943))) (node (node (lf 125906229469349) (lf 8264952078723155656732) (lf 125906229469349) (lf 125906229469349)) (node (lf 1761481) (lf 1080981569856520236) (lf 1761481) (lf 1761481)) (node (lf 9298240007368015970476) (lf 85221547048972) (lf 9298240007368015970476) (lf 9298240007368015970476)) (node (lf 3228009) (lf 747675608838094862) (lf 3228009) (lf 3228009)))) (node (node (node (lf 13221568645) (lf 139646432993310) (lf 1044953871812460580) (lf 13221568645)) (node (lf 61026184060971) (lf 1135002771930857502) (lf 61026184060971) (lf 61026184060971)) (node (lf 16577667287) (lf 918833285667848244) (lf 16577667287) (lf 16577667287)) (node (lf 140204310323415) (lf 140754333909014) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1171471) (lf 864791188308672547) (lf 140753864687732) (lf 1171471)) (node (lf 1098981675319574676) (lf 1135001675372658732) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 827459) (lf 8265060184905422045248) (lf 827459) (lf 827459)) (node (lf 141304224686305) (lf 1098986071620747332) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 963870385950048390) (lf 918820090991067164) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 16980091061) (lf 6641611587432091074604) (lf 16980091061) (lf 16980091061)) (node (lf 16175145191) (lf 9372081019704308629600) (lf 16175145191) (lf 16175145191)) (node (lf 3522875) (lf 1153003977105915912) (lf 3522875) (lf 3522875))) (node (node (lf 100617059377319) (lf 8265006121918684200988) (lf 100617059377319) (lf 100617059377319)) (node (lf 13490495625) (lf 1080962878292787246) (lf 13490495625) (lf 13490495625)) (node (lf 17114718443) (lf 747682759824424974) (lf 17114718443) (lf 17114718443)) (node (lf 3162487) (lf 6493929535256949604372) (lf 3162487) (lf 3162487)))) (node (node (node (lf 10134560903) (lf 139649252352126) (lf 1044953871946678310) (lf 10134560903)) (node (lf 8781505959783715651726) (lf 1008906378532012062) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 12765696389844098957338) (lf 9298167918430513791028) (lf 12765696389844098957338) (lf 12765696389844098957338)) (node (lf 140753999134952) (lf 140754334023716) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 1171593) (lf 1008911880586788928) (lf 1171593) (lf 1171593)) (node (lf 1107989974220161174) (lf 98967321477172) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1990819) (lf 1135039060378615872) (lf 1990819) (lf 1990819)) (node (lf 3514795) (lf 138005084799056) (lf 3514795) (lf 3514795))) (node (node (lf 1279055281468424204) (lf 1008898685977493532) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 12953575599) (lf 1080962878158569516) (lf 12953575599) (lf 12953575599)) (node (lf 15906726091) (lf 1130500272620437512) (lf 15906726091) (lf 15906726091)) (node (lf 3244369) (lf 140751984984072) (lf 3244369) (lf 3244369))) (node (node (lf 92919941079177) (lf 963856087936303132) (lf 92919941079177) (lf 92919941079177)) (node (lf 59928551710789) (lf 1080969475362652206) (lf 59928551710789) (lf 59928551710789)) (node (lf 141303419347121) (lf 1130538755930636302) (lf 141303419347121) (lf 141303419347121)) (node (lf 3383707) (lf 1153029266679037972) (lf 3383707) (lf 3383707)))) (node (node (node (lf 110512261111941) (lf 1135001675037114412) (lf 140751985311792) (lf 110512261111941)) (node (lf 132504104607919) (lf 1135017065582231582) (lf 132504104607919) (lf 132504104607919)) (node (lf 15101305037) (lf 1080973873946099766) (lf 15101305037) (lf 15101305037)) (node (lf 14020088513050675347516) (lf 1130537658029604902) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 7748434236364146507923) (lf 1144026463994478659) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1548467) (lf 105564391243840) (lf 1548467) (lf 1548467)) (node (lf 15638241445) (lf 1135039060915486792) (lf 15638241445) (lf 15638241445)) (node (lf 3473693) (lf 1130533264412213352) (lf 3473693) (lf 3473693))) (node (node (lf 319523) (lf 6641611578635998052380) (lf 319523) (lf 319523)) (node (lf 680003) (lf 9371810775139363586092) (lf 680003) (lf 680003)) (node (lf 139104127639757) (lf 1130537656016338952) (lf 139104127639757) (lf 139104127639757)) (node (lf 3539291) (lf 1153018271025725452) (lf 3539291) (lf 3539291))) (node (node (lf 3154485291) (lf 98967321215006) (lf 3154485291) (lf 3154485291)) (node (lf 1062962225558880396) (lf 1144009971320127534) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2007157) (lf 138003206012948) (lf 2007157) (lf 2007157)) (node (lf 918820090991370268) (lf 8781442895090918227990) (lf 918820090991370268) (lf 918820090991370268)))))))
set_option maxRecDepth 524288 in
private def p35879 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1dcc3e4877aa43f14548ed521d89d240f62888536a07340e432b903ca3371bac8cd8536a437466c37552198b96450a3ccc47f24211c9639284cb0e821e628d8c06d23611036206847ca42f01b422583aaa42b01241cd51ed80aa47b23d8c7c50f661ec28a3c48f228d484e2eb85568f4f1f343d35211879e11f2907c1e70105483601f80828de31f2c37847af8f861eba905c21909de0fac8fb52098e3609a2135c17f04d53dce01d80828f6b1c943a087b48de709040dd871f0f861bcc06480871ee51ce63ef873905f540c62a684e09ee703947b943c9879240c2903c0e90469476e0bf91daa40b126c25c46f58e821bd2901c4f90aba173c2ce520188522b7a884c187221147fe8db80c8a3db146c8c685f10c4a47b439251fd8c6e0b828bcc335045909ae0dd826b0e3745e438d51fb859a06f28f9c04523e547e61e78410a31b05fc8c651f78ab615da8d8c521078246c28fac4f9008a0ef48f9c3f9073147c61fb83f308f944de28f83c1226d479e31384e0a06f479c81b51ef877a155a8f6c7410f8d1e4e3e68793099507660c381d8a3d718943dc91e98f961efa8f3d0350cb640f28eec4fd23b9479600e80bca3c705fc02a918d8a3646328f0c6fb0e0d460e104831a8e9f460c3a751df82ca046a8e9c44123a5477602483c70735476e12081baa3b305840209160a26b094489a47a58f4a1c928ebc00f0f21475600780190229474e0a28ff4a3a3003c00c91caa39f136c2e651cd89ca14e28e5c1610229472612181baa2e30efc8b851c58a0e0f22374c5130be21894219903500de14bc1d583ad077647141e190310f463d043c08053005a1ba403a51c785aa0b123d2c7410f4a14d28e2c3ad077614e42749030a3871e0437451c180be020a171c52b00c60eaa170c2e1060e0b8a8b1c17d22c546fe0318527087a0eaa162c17f058946f601e91bb80c6020a8dcc17f059e06f48bd853aa36f1c7c8dac7c30de546ce26b91b188820eaa8d7c013001e04d28d6c00f026d0b1628a805b03790b0616282ff058146ae0a7866d091e0d6c34890d502d944260379108a353128c2dc869aa22b0d9c88a51a7a34e30c41978b52a34f0c9418f832116c104f6233846106ca1a7a09cc13d003204e289cc631227106ae0c28043035546961a6849122a9168e07a81128b3f168c267859e8faf087c3eb872b8f6e1caa8d1c50b036546861b182daa33f03d409b519d899a133c2e6519b8e821e928ccc50321f906460be802f043606428cbc0f50231076e0c3852d03b545461af9150a32b11fc1ce51938fca1cfe17d874d0e7d4646285839c8f771f343dd518f8312080c011518d859e06f234cc01b09c1094e12986990b991ef63d987bca3170a7418d5189809204528c3c1870a5213828c2c74b0dc910ee07e843b08491c4603a871123071f3437351818f3e1cc63e18730a2ff14dc8bec1bb22f71d2c3cd47618f021d828bcc7cb0e5945de10082589c1b0ab47065175885645ce3ea87698f921da21e4c3c922e300fc1cd47d189c219cc2fc847c8db71f4436d916f8f0a12aa1c4c37b071145b6234847b07f945ae1678aeca2d305f40c845f78ce617da8b3c37b09d20ebc1c451658dde1c4a2fbc5f708f9458e15684eb0066064a8b0c0f5022945568aa84aaa2bf19c425086430d3d45760a78353024a05b28adc54f0bd944be1a5912ea2b30cbc2b8867ca2af12b48aac36f22a71e2c3c68748a2a30804138825ea29f0d843504437886e1b74384468b890a1a2a8a6c3d50cea128c2df86a10612159a08ec66f0d121a2c2fa850109c1045e08b80130239452e02483968da7003436986d0a29319c4313869f08d617f28a3c4ad0d2645163ee87828def1f2437b514386ce1a8a8a0c4fd072944fe27f81e10aad44f6288853aa27713ac0c8513986ca1a7289bc43f075544d60c3852303ca075a899c2a5063544c614e82dca25f0c941b7512d80920462882c151220944ae07a813a8d4719c435147378f661cda894c1850096008a6edc50307ea0e523d6c7cb0f5937666ed8dd908f9449e891879ca24b142c02583988ea71e043a951238f9a1c42890c0f706351c6615c81188db31b6438c408f82aa023a882c47d060a059a382d1050e09447e23f911d879e0ff288bd1170e09446e2d2825e8dc71c143718783095944660c381daa22f1f7c3c151158ce2128c2e586a0a227061c29781daa2231d44377c7c30ddd1ea63e187a8a21f11fc1fe510d8cde1a2a885c7cd0e9d442629781d88edf1f7c3b751078df61e12394c7d30e5144163ef87ce8dbb1b743b951038ea61e0438b5101866a43ba34ec6710d390006004800109d20e2429c90ff8e9e1f343ce50fd8aba166a87dc20104b543e636f87d8a1ef02442b490eea1eb1f743e750f385ca0c3c13150f18312062c18d50ef840208ca876c66f0686165c346467b8cd619ea875c7450df71f4c37d50e9832e0cec11650e7864a0c845c450e5883610da871c29d21bd4386192832313a1437e100833b063505760a6815ca1bb436c3a247918a0e0e6a3a5c7cb0e351b86370874a8d9f1b3c3c884caa1b71f4c3e850d98e86435e3ef8704a1ab1f8c385c78d0e151f763ef87dca1a7024411950d185fe0b72867c33b045d1c063ee87df0e851b7e36f8700a19b0534191815ca197053c248834d02d943262b3831508f9) (ReplayFast.packedGroup 6 0x46fe85c92b703be411495890c12566427495a84eb02fa018478c8f150066458c38791230f3a14d42608511218646fc8db840f072e10e42208fb7080e407c02b847d01e21b341fb9296a56f449c0308f731fe24adc15882ad218a411401e92b98a1206c295bc0612562430404192b5807e00f484e92b320894ac685c865b218d449e85c91272562196486052b1a172449c8e2909d05524acc9589044a56713a401b819322461e7429e83af215d449e1548061217243149599045058213d495a81e721824adc2979225087210f422090af2572427401b83af0326449c29e52b980c20b0401d90c5208a13d415480eb21023c6478a914b079e11f41fb84871f220454017821501ee064c15e871305fa1cc416f82690472446295bc3c321714ad685c83c31ee54ace85c92b183be00f403083c30a5e44248e081d7255f0a741b182dea55b08e48c0c269230214f2955c46108994aa626681aea54f0cec87752a581660ffa951c06101054a8627f81aea53f448c3ce8536a53b1e8c29e529b81ca3e4294cc7550db2064a94bc0871f214a5629184ff252707640eb81b121c606ba948c50b03614a3e1848232a51b142c0d7528b844a06ba944c49f23f145ee20790c2880b14548bd43ff87fe119420252878a5e034c0eb528584ae14a488c528384ae1f1290bd21723654a061548116a4ff1834270527d8f0612aa93dc35d06f149e625587350f0912f625e926aa4ef140c93ac3f9073949ce14e82baa4e314b40eb526f84121382936c46b08e61042935c2450b5549a626a8598a4cf1594045c08b041949968d983e7243d444627780870062086404e91110711498e252817aa4c30f948b3525f879e0fea92ec3650635496e2408684a4b31bec86651fb80b647ea92bc73b0df145ee8bd920ca4ab17e4212525389ce14e28d9c031236549461bc82ff05b529e6279838a8193032453c812518f50326094812714b1003600680c8a49f021c926c2410f9947fe8ff81b6a497061c011524988523392923c4bb071100368da800ca48b078c03087ca8a7b14f425d853aa487140c919524180c61f0a91fc3d3011d43ce1b190f2a47b1b5c391523187ce0e22917c4f90b9e155a90fc75124331d7c20a5217a1fe46e28bdd17b2371483602c921ea3db14540dd51b989d214da8dbc527075543468688378a3670f9c8b351918cce17d4332517f85d630728bec4e70a7945662818398a277153432986590bfa1382864c3d700451f7e27e839a8fa7027c01147cd819246dc0dd47cb84a21f1629481d68f8714841d547b78a2a46e23d9c51522fd1e5e28a917c8f2b1454917478d878e48323c5c04b23211e0633a90c88eff014490f477d859e47b2129c5d904a51dee0be913a8e9b19ac8ac4169829e05a20b7c14f02dd19fe335867e832b05f40ca418f82fa063a0c9c17d0325057e0a6815e82b305340ac415b829a056a1c3c37b070d0e361bd838c82e3053c0b8416d829e05b20b5c14f02d506de0bf81b6837705fc0dd41b982fe06e234ac66d0d291a4633686908cfb19ac33e46938cda1a4a386c74d0e191c0e3a687028e831e343c546eb8e821baa36bc7810dad1d763db875c8eb31edc3ac47358fa61cd2399c7d30e651d6e3e9875a8e771f7c39d46d58f661b523bcc7b30f891d7e3e1875e883b1f3420e429b8f9a0a6a376c7cd0dd91b363e586cc89971e5c26547778f2a132a22fc77f08bd1d8e3bd845e8e7b1df422f473b8eee117a39ac77908bd10763b1841c85f71cf417d47338e760bea14dc73305351b5639a829a801b1b5400646cd8d9a003236bc6d7001946a626d859aa34701b48d9515f830a468a0c8c4f10321453e33891a88d1719bc345513f8ce2453a889c523227d03fe0a980fe8bfb19cc2fe420d8312083234dc6710d351a7e338869e8d4319c435041d7830e075a0eac18703a9059e0a88166836706140d941b1830a06c20d6c185035906be0c281ae83a7061c0e945678cea159a344c66f0d111a1e33786868d0b19bc342468d8cde1a32876c3310cf540ee2519218a06f14ac90b503586ca457a811c06f22253e7624290ec8dd30c3c18482dc87933d041e48f9d1e821ba4297805f247a0eaa7fac5f10c150f267a083c91f3b0f0c81a43c9a0463d04374805f206e14c491f82e3207640d41e48ff51f3a48c40098136a47f1ba491ec441206948c604180e103e53fd681b851500b21e948c646f3897a16aa0dec51502fe48b40de46e99e8240dc7fa86f3206a48ec81d82d10dd23d0481a9037247640ec28983c90f8a1ecc3d08534846f0aa40ab8116846308c41808236a057119420847bf8b7a179a379cff51e82408c075902b24623e7481b8f4100b614540bf86f28da303ac0f944c98f3a1e6c3e687cb0da21efc00684c90c4940e604380c88dd31ba481c523b878610fc17152398aba16628f9c50323e5438e1b190e2a46f1e7429a523582ea045a1e4cf41206e138c27483c8a2fb05fc89e824322f948ce1e78400a463037c7a0517f82fe090c8bf51438942450a917d18d245b45ec29c40c78242031a915c4410f9148a63c287678fa61d9a913c17f049a06ea1c5c37b0715489629783aaa44705fc0de51fb82fe14548fd51d382c2044a8e4c0d500453f260bf91c89e8340d47a091d31e8205140a38ff51f924886036919e8f9301b41d5477388be)) (q (ReplayFast.packedGroup 6 0x45643a6533983fe087a99bc1bf05c14cc635985bb26614cd60df93338dd2096a998c3670d414cbe21080fea65b0ce48865311a06e489416e47d5a6221f52995c35b092e1a4a994c3d7011d4c9e28281aea483040492051cf89ae473a88dc0bf223506b628281aca64b18c434f53238cda19ac6815321868a443298fc6ad263b16ec89c531b8b7a034c20853198aa207ea98bc6bb262b185434453138b4a1a4a988c769085d4c3e1eb80cd011d4c360e591a0a61718ec32093098b1215f42705307869e1a42982c32b0c0e19ea8f6c34323d94c060559300a607080413980d30b960d9c12f53018142008a97fc283032e07c297ec29d057d4be62368400a5e70ff4971c50307354b6630e811f05c14b2e86e867ca5930d0c35d84810d1147b624091eca57f1f7434952bd83964aee0678258a53f1c0c3b651ed8d7e47b294dc22d0a0a06c294bc331250b15a433e5283832e0af2940c3a709c149062ff82bea3df019c01151ed8b1a44328acc7d9226b1d0425351278b1e02cc11950c786b20d6c51950c586b61a44860d0d502dd42e6082815ca15f0c3c117509d861208ba84dcbfb07062faa840c57113e9419e311869083ab148c0ea5045845a08142cc501f809245627f8c11f0c3a0b7a7dbc1bf04b13e4627b92969ecb13fc01e81ae9e2f0f149204f1389fa47ba53cc4fb09fa426a393c4bb03751c6689a831a8ddb019c942443d80561c4495b409b8a2a13ac29b40298052103c04d424b885229e211bc0672505026e21e824b224e3d947db8051046e427401680750dce1bb4965815702c23e44043809b07ce42ba21ec24b224e3d947db8051046e427401680750dce448c965843d008e411427b9281032510f68938f65259605148b0901e849708dc84e9127257e3d9211bd2cb087a419c8938f651f6e01447898f17046e42e48ee90c10e3241140158ff1048f13ac015851500a21b9c37291230e961dec0c9877f23da488c14c8327048e092c39c8727043d1c66965804925e508de94d90c12596012438c8791218a139c8938f651f6e021c013805107360e5c28583d9208a08dc3738ff1a5c601d211bd1271eca009c3769123013608dc0c94719887a419c8938f652536430428a8fb7075a14ec372874b00a2488c8e187a3087a419c28a92cb00920b3480f853901ea13ac27390450e32431278cc043035d10f68938f65257a449c7b290c721023c64822802b087a43047db805125b21b9c891814721723fc48ee909d23b213dc94b8f909e33449c7b2843d21823c6478a81e1253e4aec02392c8a3bf01048ef52938a16012c94952f7808e142415c81b0887b10f48938f651f6e014497b909d005a4be297bd1271eca3edc02892f6a5f701141cb52f7887a449c7b292f725f301d494ed1c325394bde8938f65004a00ac82292f38a1642e4978c3bb07354b9e283839ca56f13ac94b52b18e6209a28cdc4eb233544d62b2820ca18f00a486390c1226a01ac94fd2b7203d431e7db91271eca431c97191271eca014494f9045005601d294fc02904a214a48938f6503ba075c03592bca18f00a41288529218e41140ee929ea18f449c7b2802b0dce448c96990c52172195c863529f80de075a861c4eb0a224a7c94b453b804e014403a40298a764bc480f92e700523e4486192b1218214448938f6525e6013c02a9067215e485c84e90b925eb11041dd9224a5e74b9c8938f6500524bb47c852f1a5ce449c7b280291f22009c02980750a774b9c86192b1218214448e187a30a754bbe285804b07354bb60138074a5d7470c03a52e9804e14448cdd19b00e94b9e95890c1087b449c9718f64887310f421c847c80534ac486091271eca00a4971c3b5215d12f61ec838880534ac486084bd208a13ac861851125c6466c01452e3a24e3d9402880db1f6d00a6014912700ea3d9225ec029224e3d9406d8fb700a201d406d8fb721864ac486085110dca470c97187ad0f46420425e8536a5c7449c7b2805100864ac486090c30dca470c3a587a325c6419c972c24d23d900a685792b1218200948938f6500564114016909d00523fc497290c509ce430c28885370f3e1d7c20a83d9224a0eec85c52e58a160ae41ce80b303654b8e86192b12182144411281dd035e138c29c52e1855a063a96fc0490f214b763ae873ca5b70854134529583c24a52206c40908193f2628c8fc8a5a70abc96952d9a24e3d9403a90af0762427494dd0b923ba46c494d52d787b24b5627b8388a587146401392c2a5a713d40c952d189ee48c2967c3d10acd4b3614e82dea5973fc489381471ec94b260a38ff0a58f01143ef52c58a320154961c24d258301d48c281baa57f0ec485752bd828a407a95dc06b25294ade89381451ec94ad61de8398a56714bc0eb529ba03e050c7f8524f80b2493a94bc02f042a45a2893d127256243028dfc035055a064a8bdc05b059a488a893c0eb2102449c83390b90a2a46fc29a879b0e9648348bd8fb700b6103c80f90c30882090c0dc82c7027146fe85c84e909ce42748e290c4a2f7145490681bb1f6e090c8bd5127a1720f0c89347638ed21d8a893d2b703be411489390b9055e43148e2909d2562430485783af0a7a1e7488591b32535449e95890c1256e077c822912700c242e478c8f15256642748df8ff1225a045c8a580f9244a121c1e7843d08f9) (q (ReplayFast.packedGroup 6 0x13c62e7855d2276155a1e3c65b0d1106561678ad6800f492c2788e991b2e06547448e910096391410d803f1aba00940c887130e2e1bbc8e183c71d2a3a341f483b5013a001c03a43c7878e11ec234840122813a8e32d8ea2832b13c46cb8e992496065410d93711c890656278924b032a4dc601e80471aba482e0a38dee832b11a423d8381080613c46cb8e9907d613bc925802506060c5411981951aba39141f584ef03221c5c3a9838922230ec474641959c8a05444b88025007637bc0828151032a1c5c3a99111071913c6278924b270e35d401e8303062a08cc9be8eb71b564dc401d8e051daa11a423d840307ce482a9c3c4f124964df475b80251b564e1c729804726f54e1e7c887170ea64e1c9688ed4a70f0ec476a537d807e01246ba937b828e3812888c10712e11c6e043809c89e30c0c18a8233249613c48888db50e3611ec234803f08064dec01f803b1be608649be920aa6f711a423d803f080608649bd537f82a24de64b881071719482e0a88971007600f418183110576482a38dc0251a9200fc01e803b1b364dc46c793791b4e1c6c32c8da28e37362c6c78d9b06060c4438d53798ef61c5c3a992611b3d487e90f8388a2234444278536f828e37ea888c0711b6b103c0764db387122cfe3a7807490d30fac88844f1862a0c2c27887ab81a6097a38dcdb3058610a41598b588bdf17bc025803f1aad17be6b1803d1c9115de02481471bcd13c69258303062a08cc3d5937126de4e1c2788d570aee1c6c72045778f564e1c2788d5706060c5411993710aee17bc0fd47a989224d522f7c1451c9646c47094577a6fe2af2278c4f10bde4e1c18183150466492c3d5936f0ab64dc40c887130f5215dc1f48d670bde0c0c18a823324961eac9b7855b26e213c40c887130f5215dc1f4937d249601243c0c1471bed17be9c38303062a08cc92587ab26de4dc4234847108f611dc3c080251b1e352427891690e1e1d2c9bc85ef1b2601547e445ef8ab6363c278802522d2448c3ce870f02fa00541818311271a369c291911910d2366c1bd8b3f0d9e17bc27084fb0a9236cc15e82af16bd2cfe28b8db5226e368a434cd8f02fa00541818311009213f46c582bb09c20ab42f78869167e1b3c28b85a91b6a18ec5b1538d8a2214dc1d98d9b1b46012497a938b9b1605046c6537986060c541199379157a4dfc6c9538786060c54119924b0f564dbc9b893871b1e13c401f855b004a4e2c8b4538788d211ec925803f08060c0c18a82330f564dbc2ad9371270e13c40c8938b8e261ea49be8576a70f00fc724937b87d601ec55a536fa6e2395c2788daf03221c5c3a9936f007e01246bc9375828e38229b7cdaf004a11ec0a8846908063aec1f5897107120e349b78d790076041c704536f87623b623d5d24b06060c54119847b02a6054423481552252011c20187ab1d7636bc70483eb043225c455a819d241704145ab4b458a46075a3d5c46908f605540a991290806492c01e802506060c54119937526de08649bd83eb09de482c5a28b8f0f56090c3a9838926fe35641d88e68a6ff075c29185e6a6f708649bc92b31cc94de61218aaaa6eb011c01e815502a644a4012819d26de4dd46b181471be51c6e121851900aa09a438d81baa6ef10fc16f5375843205441f584ef24162d144b88b570f56090c3a98389071a04346f58d5103c20ecc700524ba70a492a90dc075243646e2925d37506060c541198153061605549bb937b26f2492c12d5379a6e2054c0aa937326f24dfc7858243249639d29bfd37326fe054c0aa83e91db2090c9258e68a6f34dcc0a981551b5e090c9258d92a6e34de49b88daaa6f3085410c8e529bb3376412282411cf1376623d847108d211dc6df82431bb14dde1818315046611ec2348e9926ee365a9bac303062a08cc23d846926ea3a646cb938526ef1004722821b26fe0fa47465375a70a0c2c181831504664ddc207825926ea054c0aa938726f2008a9c4ce65048237129c3cd931b12363c120821726e54de69ba821906060c54119937526ee210c269847b08d210049bf937926f94e160a9815527014e0e8c28074a7030614011537f82a605544398022a6fb4df41f483e51b354df66cf83eb1d514dd6181831504664ddc0a981551b56008c0c284d31ca60854421937526f23ada9bdc47b08d210029bcc47b08d24de42008398a6f30efc1de81f4a6eb0c0c18a8233030a394c6d5821508f611a41c0840326ea21ca9bbc15302aa492a9bac3e71da94dce0a9815510ca008a9b8c2171b1d4dbe01e80471a92051c6c5536d824e05aa949c52f00de4a4a9b5c09902bd15ee2bd858709c14c8635c9320a6d31ae41a2848926964434306935e8ac719d42b1847ca6cf06240c38258a6cb123c336814d0e694d8e15c9344a6c3081c12f535f8b0a15e427046198c221864270535d891a123c66b535ba20e12aa9acc16725be0ffa9abc50725be0e6c05bc0b702cd11ce239846d08994d560b79353a22e12aa9a7c27b269d4d46247849114e94d3e0df825ca69b181c33f917326914d2e1a28688a693106c217534789124c8299cc32104ce4ce295dc30105fa070495d53458a1206ca1edc45d07b610b29a1c5cb04b9098631784a10d3d0976130830904b94d0606985bd0502097a99fc6ad0c5e453a99ec62f20754cee03483aaa2b3) (ReplayFast.packedGroup 6 0x97a2acc5590de61eb432d872d1ad91eb62ac86f31b0a3b1c1d88ee48e5b3abc1d88ecc8de71bcc13580ed0aaa4a1a379c47b08d215641fe80070de635246b38d6307ce105c67446f388e211ec208826b0de6078494346f380fe11ec135922508d215641fe8315060608b437991b11b46392c10a8b811d5e0f9c76646f388e211ec20886f30e5a05146c6472d842a4e6a379c0bf06160c4450e80d320460b7c321861d171617be24b90c48aef14bc2bb80d32231156603f800704d60c0c18a815502a644a4116855908e211ec208815502a6061c011804901a6408c9b7857786160c4489b91b105bd15660aa8153030e008c0249129070235242f782151aa20c0c18882bb055a2d7c20bc5db1b0909ae03f831502a60c2c0aa8edd04d635246ac8db504b635e41218519082e44a46ab802f042a09a4397872d22461eb43799168882f35646b38d4908f60c2c234831107fa358c1f38d6d226e46c46c082e51aa60b545e4426b80fe3b74290847b08d209ac6c98055082e15641fe8e5d00ea1b943a58fc91b5e3c041e08da28ab3105c1358d9300aa01fc0a98155225236d471a8daf00ea46147e4441784d6367c76e83b11b36368c8ee91b1271509ae76e8521170e15641358e6d23ba46c46f581411c2909ae5c38edd0a4215646da800709f209ac77891dd236215da135c05506060c540aa8153225208b41d6802700fe054418585a5048614647e4825b0e3a1c7c891875f0f5e09ac1b5817b094a339420b47af82aa054c8948151079208540c7896726e604140248df68ab30eb403f800708f611a41fe8f011e3a485c02a82431f921c7438f91230e6215643d783b11f220f223d7d2db1c91156602a8fc90e3e1ebc28c824302a605540c28023008e15642ed878107623b1a2acc3ad09f2155c0cc859d0ab216aa90bce690762399278eced907623aea780c00709f20c540a9830302aa15742e7859d0aae3826116819927012e1e03f8edd0a42001c27c847b062a0c0c234831108ee2e1c1fe8e090aba173c2ce8599045a0614270860d0bfa193c3444e09804e054c0aa8f01030a008c023921700aa01d437386e522161d2c7e48ebb1c12092c78e86591de1485e780815502a606140118047220737ac0a08e15236239b2780c0271e0239a47328e4121873e4488192d09e03009c02a80750dce1b94891874b1f92395c7c88eba970f01fc76e8007062a054c181815522520ef41168db51e0201545c34f0182aa054c8948f01170f390410a8b870bb63a12780c02700ea1b943a5815502a644a47e48e57042a07c45594edd887a01fc6d38d711da239c476e8db51e013b7602a802702a605541218fc90e3e1c8c39891c304d201d410a83b11c9e44a47594ea3828e380272ec027005a366a04ed16501390f1e1818469078d38d601580271b1d388e023936299cb0f641ca443d9b6a10f40a9815519ca44a46e6cdcd07660ed47544dcd9ace0ebc6b14ce5887a01fc0a88ce51a92355c10a92b70e2635b4398826d06d605ec25b8d8499cb054c0aa83b3076a3aa47668d9f1db20f2410a92b70e261cc413482431cd2061c97a80231c4601240a08df68aef38240a08e34887b3a8c21e8da32722363c275802b271e470c3d185370a2236d46d7443d9b6a11ec234815502a610f489483fd1d46339429885771b9a3abc1e583e719d137367519399087915de0aa815322523b3476e8ea8887b01fc7518577272e10f22bbcea319ca054c0aa8e4b079236d472b8511242e39241dd88f10aee008a672cea300fe4a74298847b02a6054423481551cba3b3421e8e4b030a44a40118eaf07fa0f2c02383e719ca37ea21ec43d21860144778840f1b99397603f8ea3253a4e5c72e86d9273705147094e5d800e01fc751929d1cba4e660a98155030a44a401180471dba37cc9cac6d90282387a770c4db0b413b7676e879d22164e648d981410db2388a76ed21d24ca3b6272ed397004e054c0aa855d0ba2149c9ca86e72386442c3d18e5d030a1414894939909c23b1c8d991b90496144c76e85f51dc14e660a98155030a44a401180471bee46cc6f95395804e14ec03a80530db24e529cbc43d2186014402986d91c6a4e562078db8a53b368c9c88d8f00564a749c7c07500a64e3a9c8c15302aa061401180471b1605049c7c6d91b193a8e6da8d790a223a8c6b18d49242e359a751cd4900fe001c18a815306060554894822d1aae08548618d790aba3a8c9c6c5d11b093a8e281815302aa16745c3887d0722008a6f7c79d0a79271e2ae918692b3144c29c407f9d463a549c6807f12b235741da8e8c92b300fc74483af1d191b660a98441026d01fe7518e95271a4e540128d9708f60544234938f007e00f401d8e891c8a37bc74683fd23660f9c3aa86d9032604144ac807f138d4e3e7518e95271a00947488d971aba4e3c9c88074a72b13a42758e89009639129c9c1a304594e46373912322164e4474491b31d194e4602580491c8a458c6f7538f82a601540298e611c324bd4220813f05b23a247468e9f07ce144c000538d9d223a8c74a800702a6055401181871cc214549c683bb25c54e367468d971d124e1e1d79216a6fb46cc3a8875f07ce0ebc20a43c78cb20f1a9b8c2cf114133964e3810719c946fe26a85a0871b0e343aa86d9237d3a8e7518e90a497005427c831108ee)))) (q (q (ReplayFast.packedGroup 6 0x14ec6da800707f20f6437391c322161e8c8b3809b1cc91dee29d8893058a05440aa80bd041e36ac3bd8717238636d603a805500a2036c6df4dab800e05540a880bd0456083c29d8e451c82015428a886500ea395c37291c30e961e8c3bf91b91b55224e1628071000e0094016802b0a7649dc4494dab881e29e2449c8931c91369e08481929b3f0f641fc8e8d22ce3a226a3c15102aa351a6cdc20f017935d61fc8ea894f305440aa8dc514f236f26a3c025005a00ac7448e4514f30fe411580bc912707e40a546978f9a1a5c08e47cd88e20c2c18884770bfa1a0434f46978aba1a5c2e885cc8e2314647e481bb049a370a369ce711cf2487473242c580e22e0403f414b8086052a123c47b08e21042070c04b01c1052e282822b035d046e072807e81c3089c993402780760452003ced5004e001c0728daa804f001c6d582c5008a009c6ea811b1ca6351c0a58d750056014429d8e7501c201d437386e5048e448c3a58efd25a64634787864b1e2914ee0a98155030e01bc01142c58236394c75b846908f60fec0138dd5000e36ac0a88155058a35d41d880510256083c05e804126f50b1618a830302a2055401c80e7045e02f2095c4f7006e1c448b4411b800e36ac0a98155030a010c011806d00c6224c6ba40e19aea0ed41d88d9b1dfa3adc7768e3123ba050470240c580864e12013c00701b636aa003c0c51aea009c6ea8091000e0194449400781c6001a062c0271baa024407040278122009c6ba806301d6001a013c091018a009c037807e804f02fc23d847108220314013809102a6054409582c503ba079429d8e531dfa1b9c275910b2246064c968916305523adc702804902350b163e5806b11250316048812b0a764614062412b88f611a420083ad076a0ec477e91411d6d031604380511cea04ac78587cd1c6205fc013847b08d20244200830b062214ec37386e52216448c06282411d32149c1669223058a130477e86d30bae03c470282db14f2394c0f58f1315de0f9c75b4a7988f611a4048840125a24b4c75b8a7900924ad23e6ce75004e01446cd853b0dce1b948858d9f0e96488c16387cc9b3f12ec28a851b1dfa3c5481b83bd24623ada6cdc3b51dfa46c477647cd82a601b409a412b849a14643e640c582fe1bc43a581bb036e0314260812b0d99364e1da85152335363e24b816e81c3017407080069b1b011c9c24d8b8a560eaa6c4cdcd24363aa26c2ce8d1db23f247344d67866219f26a4c06f256533961da84eb25d11d1e3958746970303440764893828a38c220bcd591aba0c541858d7904b6090c20b8bd08f5b01fc3d680d11a99219612192091f9113c627c801b062211dc28e84f08f5b357403f806f1ab201b46a48087009e09046a982cd23fd1bce1f0873a873313e42ab426b80b2493203fc26b0732061c0a9815519ca1bcc03f83991b0a09ac0c38e2d1d5211ec23483fd062a0c0c116889317022ad403e8ab307062ada379c26b0732061c0a981551ace01fc3d6839904d6061c71686f30a52075c6c4831502a60c0c0aa8023007a08b46c59265007a219403e8ab29b170ebc2de886515791eb6003839908f611a413581871c5a0ff437987ad00fe362418a81530606055475983e7004600f401d822d1c9e380410a937e9b130e6437980071b0a36243d68da69b130e646c2826b030e054c0aa8ce5030e38b46cd83af02a60554011803b1b16363c181831105760ab403e8ada9b0b09ac6c283988de709ac1cc86f31b0b061c0a981551acf01ec0114b87a56e4ac438946f387320c5418586f29127367c10a83c890cb36346cd475382124d321cccd8506060c546b3822d170e09ac03f80071b1221946ec8893155600bc10a8d93256e1c4c38b86ef0ea60e648d993888733140c01f8b8101020e641ec871b1c5a21f42e88de09b2737441208e70955739041208dbc912713e46c9920290cb3624185831504b20c0c6b3822d04d6054455584d310ca1fbc04c88931b2745c48b64aab970e01fc6c4830b062a09641818d67045a09ac003847b02a611a40aa8e2d07fa364c0118db51556085472483af1c9d2aae03d8aaa9b6b11ec2388db49c5b054c0aa803f0045364e185831504b209ac0a981551b26008a6dad2030821364e03e807b1591362618a83031ace08b45c3826b00fe001c23d815308e211a40aa8d931b1210447168023007e0ff46cd8db5240610146d34e2d800e11c423d826b170e0c2c18a82591ace01fc6c98d8904821044181822d09a62114040888f22e236d26fbc6a50d1136d623d846907fa366c90183af1b4d36be2de825a9b1b08547244d6784d6054c0aa8d669b0b037c1354b8784d6054c0aa8b871acf0614672c03d00452e1e7348d9f04d601fc18a8303061608b41e4821501be09646e48241155601ec9b94b8182a6055442180228ab3034c076443d83e2155a1e3c4f90aba173c1e3859a84d710f413585591ae22e040aa8153030e008c0248e01028238b497a8ee8970301fc21e85591ae209ac759815502a6061c01180251b4e3b445c08e4f008e3a8a5c0c3b1218515660aa815304d6061c0118007062a0c0c188847709f215642ae85cf230e1eb40f0822d0b3a166c8b68391244a18a43d7c60d0bf91eb627c855d230e173c297847b08d20c4423b91091e2618ac1fe85fd0c1a1662379d2b3250e) (ReplayFast.packedGroup 6 0xfc41fa847c848f14044e34165808205948f291de837701241ce413f89fa45c2095c06d0db102e691681ba809f0b340de4007809e001c05c8d6c800f001c05cc063023500960598598800f013c09583ad0776358c1e08d71027e14ec3d680411aa2010c6ab80071af229e490e4007809e1eb4095813f0a7602b40a9806f030e4c0400383ad0776358c1e08d7109d200940208d510086355c05c8d7d0a0215749c6859c827f0eec6b183c11ae213a46ae83ad1ab2145420291b91a9a1e6c3a5840f00d2356428a83ad1aba054c6bc87b30486016c0dc839f1aa60b1c09f412b809e1eb4003830b062204ac6b891b11aa6091c6ab8723045635641e382db059a105a123c04f0f5a036c0278007025635c46ae87ad08f611c46a68247078e1042123d1b11aa6015c00391f31ac600dc27b820f015645a429d870f1ab21d2c8ed8fc90a3635e46c084f1226d04ae02787ad000e47cc6e6804f0f5a001c0958d7101b611ec2388247097a1042123cd4d1aba11ec18a815308e20c2c0aa853b1ab20964120888f004613c4208412b809e001c3d691f31ac63574095853b1ab2036c2028d4c825713a4007812b0f3a487429b8d790a2646dc21f8d808257448c88584e9004a0104021838b1aa2369c6ab40b984960acc94c409b81ca07c2027c0b90136001c23d831508e20c2c29d804f00fe01a412c84770821013e06d804f075a001c8f980b90a76026c290831508e20c2c12c82470aba173c23b85cd0e5a196c89b869e809f0b1406d80b90a76013c02a80511b7d013e18580b90a760c5412c871102aa054c0278023030a0b1404d800723ea1d542e7812b1b8a3994120877f111d04ae0c2809b000e47d405c853b0e2200b403a86e70dca442c3a584f302560f6496a838915561c9a095c0b90a76026c003818506160c5412c85210e2213e4038815102aa02f4107843d02562aac3bfc555108913ce0a881551c82224c3bf812a809f0b1404d800723ea02e429d8711062a05441858155009e01b4034825908ee37643aa822b017a0f64461802d00ea1b9c372910b0e960e2427984bb0caa06ec74248c3828a387a279c02d071212ec27981bb1cf911de00d852109f215742e785cd08ee13823aac8c30eaa3aa46c2802d2705230e0a881551cae3aec015812b00ea083c37380bd22164b5a3aac15102aa1d5410780bd07b2224c7e492190e3d224e7208e6500562cfc96a475590ca39040958e648e4707840a5447788e20c2c18884770c4e1a7c32a85fc8e233a4439183ad0eaa01a46e180b90a76398402a809b000e13c474e8711049a1c7c8da88932072365a449d1f522223a22391c75500d2370c05c853b1cc2015404d80071d220f042788e9d25861c446cb87231a8e4baa3aac0b90a76026c003815302aa01fc01191f51d1244443aa8e908eff0f646cd47559cc20c2c188913723620f0474f82e51c320b5446140b9801e01fc02080b924151a5e06d807e8aef034c12c44bd8a3a492a05cc00f00fe026c003847b08e214842bb80b90782492c3aa40b98a420104022800f097a011439680550086009400380750dce1b94885874b1f9202e41c48e4b1de20f64095820f240502e60218007097613dc0dd8e570472005427c830308d215742e784e10b9a1a5c2cc80b90b3515de0a3809b001e01fc3bf8007008237ec290800f08f611c41e0924b0aee10423bfc09b001e01fc02091028eab036c20844bd9be64e54757409b80e2001c162809b075a47cc6e6809b058a001c1d691f31d660ec4768409b81361dfc7388055058a3a543aa8eb3005a001c0a881551126003c03484bd1ba201d472786e70dca08ac885874b017a476c1ec92469127026c162815302aa224c72781850086008a449c2c50efe026c738805511251dfe04d82c50efe14ea449c4bd0eff010475144bd8eaa3acc27b802d02a2055403a812b0dce083c88584bd01791d5600386d38a06011493a409b858a01c4003815102aa026c3698025005a00ac6ba80bd04563d02369c09b058a1b4c3aa8d890a7601147544755858a1b4c3aa853b008a01040218d928eab026c3bf815302aa1d5489483c91db23a3473484eb0f011dfe027806f00d23a343bf8e688da71b4c04d88931b1339a402a8e8d081e1dfe6e493830efd224e369838101361d523c0c0550f651d560388ed90a2239a402a8d888da70b1429d80410f02026e16288930136011402080430da61d542078d931b3e48749ba4d9f801e1e8c8e1807500a6051c6f186d91bf5364e7248df309d63aec288853714f31e7489191628eab01140218041000e1d547248df31b8a13ac02880750dce470c89187a3032614dc15985130a223afc7608a791d751d5602180411b261d5488586eb0f3a01d48dc805100a6144c6dc8ddd05b246ba6c9cdef09d20e2c891853d0f46470c03a80511b7a369c6db4a798aba17d428091868da7026c00788930da601d402a80531c2a1b6473646d3858a026c0218041008a005444991c30f4629e436980551b251b4e8e187a30dce442c0038e650da637ac2ae8527049646e473e85130a023a042fa84e094f3392472084e90ef7145429b409b91260b14003815302aa14ec3bd83d907f2026c6d580750dce1b94885874b1b3e459c7248e65030a1dfc011806914f136ae0a98155009e015401181851c81026e16288930ef6)) (q (ReplayFast.packedGroup 6 0x125c6ae82d302d939e63398e78a71b010402182c0a717097c12c852903b137de19f86151bed4e2630a86a51b0902de243833d016d1086210847ca2db0cf4088916c8e031c049c1538585a205229c1c32106dd4e060c2818b05794dfe2ff810126914a0620883d525013c669bd8f1905753fc624b835b21ae1f747f8532586ca4c929bdc2bb0a120afa9bac65f0cce18dc22a413b80da04ea975c3cf082216bc97553738e160bea9b7c2bd0a0a3a7a9b6c1f303f6018488c536b81f204529b1c4850b161a32395c7e30e161c8a10fc72b043d4d6628290fca6af0d3c1b7534d8c620b7a9a5c54f0ccd4ce62a892a0a1bb43741b753278c2e183c70c532186c21ad41bc52f98aa217b297ac35706b22a8a972c36125c94bae20885b509c215ec28383faa5d316cc34e52e58d6a3d0221bc41b092a10da970c20104de08ba96dc32325af041c0ae509da13a0de296ac10726913a2619d81a31d1148b619d81a324594b4625186a10d3e16fc73252c3892e0d6c14e82dd251644de30e811f226d4aee2d2932aa56f17fc15e52b58a7e1992958c52303f54a7620f86290c1e3a8a94cd3091d2b3a54270528d8b96098a86ac35b092e435499550d986624362945c29d05b54a1e86b920888ef0cc423b52838a82138293bc30f045949d608a82baa4df14b403381d6a4cb128c23d84050d41493624a835b1a8e04b486a42b5856a0c6a925c7d90dbe355a923c6911ab21f82921c33b0346044415d5241853a18c416e52318caa07da916c0390459076e0fd81f300c2076a2e3c3670b8d48961c0842c9d1302d411640bb81763a2290dc5b91e39485e24f83650c86477a905c3651e81482624b915ca4070fa433e51ff817647d62439232a3430a7485c90e30ce646828f7c2eb15e5479e192867aa3cb190c35151df8b721a8a8eec61523b71ae46c251c98b1a1ae436c51438b4a450a8d0c29d21c60d8c33a8e489d13065c14282308b8f171c2e08e88a3371a94318813d0d11461e30b819f058146162c78230a2db067415d515f8ad21a0410e818d0579452630e914e9e8316e47a05147894647e28a2c58b0d15450e05f91f889e70c1c18784f2a26f357486ad0d502d93fc66ae8ff102d944a62a885e4a24f1d141b7511b83163a42888c1cd21f5440e995911b1b1d436686d86fb1b4e19f40488569254d431623092f8a18719d4102831aa1730cec0d290af8c2e0af2833c5a5017e4a2281dc5a50bcd3ede3188eb29d0b02ec7424f919d8205727b2c60f057d3d0625186a09e3b1ab489c4f158ad217fc2784f13a1b205b2787c551050a065c0f94f0ba1b619f2780c0d723913bf60a9829f21bd3bc61988ef102b902de08880b69de343e48764eeda6721cae39586fe9dcb0cec2c481a504693b766ac87069db301ac0eb4ed5821e04440114ed186ca0a742a786ad1d3a44e43188e8d0b5a461c16e4ec788c2059a760d0eb06dd3afe19d830f056a08b275dc42508f93ade2aa92a09d67128c34f4e81861e0c0418a8e809d5f0c3c18082bc9d5332640938a5e9d470a842fe4e9f857a0afc02381ae90f321e42704e9d8542183c8a44e998c5e450a74ac3d50acd3a4614f80229d1b185c32f4e898676437c87882a109c13a1624381669ccb19047324e7d84b639f412f4e81a1e249bc18d4e7d80ce076273cc2a1063539d671a82c29ce3069411845f9808a0e72106c5f909c10236046820c9cdb068c1184e698b8e1382732c63b09c1398635691149cbb18c481d4e5780864a2a729c12d092a05b2727c19f03f5392e14284bc9c93138470f81cd05b9391614e8dc29c6b0c3c11a4e318c021e4a716c5610635387e315863509c138662d785b509c138560cb81fa9c0b127c20845b18b6216dc2704e01890e4d626f9c66d228d378624d87269bbb14548e64dd980b24b0a53cc50714f1223e1e7888e9bab12348724dd18a2247324acc4e712b11d4e19587529b9b12549b64dc9865242e26e2c28b224d370e19d9282806700cc9704dbf80aa4b926dec02f25a136e602c91da883b0dfc20e46d583061b5214dc183053536de196936a9abb125c6ae4d4786aa351a6dac49b23f136ae24d872c8db30cfc36c4da78662057a23dc4a308f5369623f92329b4712249904d9f84f24aea6cdc5211e25092e01a824a9b2f017c8cf4d9380924bc20ddc50703753626025928c9b0b12249a54d8183da3d926bec06f244935e6025915e9aeb0d6c86b87dd092e35740b6861d023e11326b8d12523e608b26b1c4970f9e1f6c86b87dd0dc205bc9958245225d35761ad86909ab30cc437d90db02ba49048764d57820e354e198815c9a9b06fc8d04d478926419a59fc62b0c6a15ea555c49d06ca1a7a53cc395090e4d5a461c49721ae1f740b682d10d21111629584450755224e24784aa911f490c1fe44f3853e13ca162c28b0aa20b123d6c12521951dfe24684aa8eab36946d1847c8e5b11fc25c4437886e05b2393c41108ca12e2391c495024e05b2388c3cf090a165c20046e789561b968a286908dc70d8c7db46d98c2a1a1a279c25b04be02248f744f1867642bc15e44bd8676065c857928288f71714316869a88ef057c38187db0cf910f602492e2882f165c34544058b7e13821f8c6e302dd0f1e1b385bb0d390e2e31691e6858b02bc1a0819721d207ec187807700f60aec087918e8567) (q (ReplayFast.packedGroup 6 0xcf40b1829f276153061508e18a0fb123c1a791569f4b097483e8f4920de41e47d2904d0766093456454ab830a52aaa5fc4890d1952f61a78df2a9770cc45be54b9a04607e2a5bc34f21d552d61d99086a967045416054b19ab21e12a57c32302bd52b67a8900f02823f82a55c189045d52a63a68a3ea6af0c949ab54a78a0a1682a52d2ef07fd515e19e8ed52236515aa51c1f90bce46fc88c54a1a24a0e548a585070581527ea3885e6a93b0514807549b89f613fc15e5499869e437273ac04b1ce9525e56a94591425525619f86190d192abe5578ac1157249344fd46e7891e1b9aa49c85f10a6206492688489d7712141fd429f853e3aea770c4d11dc13aee18982a11d75524619e911b057e0af40c28ed4a91f0d5ca35548d830a061c0fb5477830a51daa45c5690bcd522650d8db71275521e0568022a90b0d5c5634459a8de27ec501845913f9520e26984dd0b4146fe26691be82d712449a9816aa9030d341b75453a8c2514c83c90731e920ed4502547f85fa1a8aa3ecc751ca63352a3dc13901fd51e62708021026951de0c381f0a8eb1bec6db54738aa60f2c3c581faa8e3140c1ca45f98a0617e2a29d46128a551bea288a02a8db0c8c190832512f5445e88b816ca8d712449a9816ca4bb19c414e925c9ceb0cec02280491ce951a61d584d70849519e41490dd10755196190832510fd518e20991589d2343c4748831aa0c309141209060a3ff163c8ff50dd864a43748f354618f52513ca2fc35706a62f12a29d453140540b61758a2e9efb3df410d902ca8bb12441a683f0811b0cf40a884db011a39e2a2dc49122b111661a5832103fe4e0c22c9154a8b30d5c3d4445ba8a6513222cc74308b2116c39c5355869644bc9c18a2896032bac5808a03092a0d4c9aa545782ce008c23180fea8ab0d5c9aa5453a89e51464fe826713f5513e248834d26a951367a481471fa5512e1928abea2071f7486b820104e60d8c8815449a7964fc68f08e52a1d736dc8759382a29b11ec25193f10afe4532a23c34f069a2a8a9f8c68b27e20bf434f544586ae1c8aa21c5010b3906b66c481ad03560ffa734cb331cd244540b9944318b9504e2a69412a88727bc54f8c0905d20d5ca218ca0a80f0cc437d90db1b4e19f40489406a88740d4697943f8e4647846e44e69a87e05cc4f78a9f18ba328473487070df64f2c691543f851a49ec1ae82ff066e50faa20c1bf0aed43d687a867ca87f34f44f78a9f18ba37247f886f8a87b0a64a0b543ba33e0b82a1cc1c703f13aa69d08ea8a86f122408e50fd89f243f2a1ac1bf0dd21b8a0d9c50503651c6600e82a30e310836106847ca867062c010801b026e0b92a18c593285f184c343542d855a40ba742c3411d0950ae0b392f704594aee1aa92baa7a304149e853d586c64f52a14c637026d509e19c835d27f150961269050a25b03e48965423808e08b2392c17f0e4a06e2a10c3250cf95076314941ca83f18a43199308a83b18cc2bd47d18a561f42a0dc109269150661a9835b1949505e0ff83270e655056195867ea8271334282936ca1e702fc879513786c606fc1ad84971a9a44dc16e53f5a1fa15749fa44178686105aa08c3430c1a1a22a07c343063550360cd8230a5071524941540b8a0a1662a02c365094650142df86a2a81318c435154078ad208c2a02c4a309c239942e286a2a7a709c41af833527a540ae230902a8847108c2fe5403a1ae1f7488152bb89264aeaa00c38308614ffe9e590f926094ff61c1906ca7f706140c381f2a7f31af41bc53f78d8e0de29fac4cd0b994fce2c58684a327435c3ee8d8f265602fc8c953f1871649fe242927ea7bb07cc9ee81f8a7df125469950f3823e18742d290f2a327169413142118422464a93fc5910c261a128f2c36523c91a2e242868b0d1215fc2c8927ea7db148427053eb890a162c91953e985fe0b7a9f3c41b08594f962a681f8a7c715540fc533386c606fc13b93e30e161f8c6ae932b0c3a169499953e384ee0d6c24b8d8f02da02fc08f93dfa7be1b8a9f0c3650c621ac434f50d186ba1ac431890d09f6f0d947db53df861e3532759c3650c621ac4759534f8b7a4d3a9eec03d26894f6e3589114a7b317fc32f53d7845a141401e81b0a7ab435c3ee8ff1061e440a9e9c20121ee1f843839102a7a304244f053cf89fe08c29e6c5ff0cc14f2e194810d02b943de19886fb21b643da881c35b2205394e1a98e52a1ef369c87b867ca7931bec0ae529180964a429e3c27f06be0de29e2c2490e714f0e3ec86df1b914ae6119822f00864ae29e0c49702d94efe0218041057539a69048d3c843b0c8410e45c18b8239a29dec55303f54eee19f936f0d194ee68b09394a76f0cfc30c93b5857e011c15e53b382c2052c16053b182c23c629d7d36f0d0d4eb615e819f0b394eae24b835b02d9363e1ad8d8ea75300fc1ff51efa3de2c0a9d3c5bd23f14e9612891388b970f3c2e58410814f081c053923ea74713fc27d82c0a74304a40928a96a73f169405f825ca73b442412e539b8a02166a0d4c11103520b029ccc20726514e5e0e5930d00ca0972860d32b06b6125c860539585764dec0d753918a0a166a95dc6230d29460e14e86170c1e39222e4c6752305170e2e185c909c107f63ee92bb0cda0d4c0a790d70fba363c9c780bf0e7207f412f538f86aa) (ReplayFast.packedGroup 6 0xeb4a2a81ed03de079c81b9063212a42fc821907f203600dc166805b25a61c3c3a58fc9036e42f4120840f1f690e16188830b05b504fe1d681650ca6193c09f921518310bbe3278653070a0bbc024803f18333d7c0a38fea85df0e1432586530c9e515401d803d1e2e18dc1609095075a42fc7f5904305de0abc2148c18a8ab3d7c84a83b121510e16327865328aa0eb41c2546181620ffaa2ac3ad23750b9e424884b05ce211aa25c2251b111cae1ad872b1ab950c61928f90a7334e6431b863119f14e6663d862f1905059632786530a9605941c2c3851ebd0bbe81b910920360b3483141658a9a151c1778b050c9613fc0b2829f0582152c01d82eb15ea020c02f806125154cb637d8d5282cb151c2a6816515c944d62479135260d059632786530c96152c2a384f909fa15340b2932d164e181c85f4165a68e1b642ef868724fe2c4c4b08ae5164e2af458e810d01320e0c7ed81651f014e0617e82ff206e35f416d532d8a9a151c59c5329972e15c4684531188d612e285dc333053e0de2372c48f0dc913c603081d685df153427c854709fe192c329864f262213c46d582eea13b0cd484e473782e604521c2c145206e406a177c64f0ca6192c2a584ff0a8e13f42a6931106d62c4c5999095164e0e1482190bf0c0e4b4c38a873705de4afc50744f1963a42ec82190bf0ae20abc55e8ae5050e13c2988c54d0c9613e4327854726214c9e0ad910709514c4659c83390d0d4afe092835328d5499e35d8d848d871b0c34451e19aa647840b644f38542170c279514d8d7a4cb289dc61529894326352914c9f4b0ce436091449d2b0d9c34e4e4f8afe4b3a3ead3050c0e1f52716c32902b937660338b4482e30d6c0b84d6386b21b9a563c7c10c491bb619194ba8bbf0d0ca18442381aa4e62153c2a70845175618a80070ad20c0c119445b80ca467a16bc5452275058e0369310813f027c19d828b02c61744a55845b015e03b406880cd1daa53020b1c163013e0a2c22d80af01da03442ed82310346033432a949082c7027c145845b0bce027c2c680af0ad20a2c70a80ed01a602fc0b986ad29d2525c25581630f0a1ea486d8a032842284204fc2d70bb2175404f948d03f2393c0fd819d0bbe034406686ed053a16bc9938e1f1c32108c01145df85ae17542ec809f1c9e523407685df067a05849938e1905420afa557c34b1ac5177e16b85d901da027c2ea81fb033a393c0fc948d094a05ec2de926706660dcc29d94ce82c70d3c1ac8ac6813f0b5c20782d70bb203b4a75840b080e116c0a8833d013e4ec488d83a902c5116e25284598d8e05ea1d1c48f257e12aa16bc2d705020a442f085df0526099435680e301d21ae46a4902b2466498c19e81670222043c22d839f07420e8c09b94d129c2194425582e10f061e3c86b87dd0dc211642fc9383155d1166a72915d08b25114637445ba0560cf40b3810f022205442528d4924da38b46ec8e9506120d1c994845b093e0ea431b844d2192524408f85ff28d6519a22dd4e109561e3c370845b22aa4e0ca254e95a26240dc9454dd9a9423524a6a836921e24324a7084ab1bb21e3c370845b0bf245549c1832521ce104c5c84e2d8cae11549c090c896031fac4288843109652dc42f45f9869e0d2c1a48bd488b72c245838ab115f62bf4247946285af1ae416b4459a2ba2f14a6e8bcc85af1b1c35684a51d2a0b5c0bd833d016202dc24380ed223a059c06880cd25c6043ca488ed5073e04dc324818728ee0b84a4942d7894a1b1c3568e950bb615a422c948302f60cf422d82d7073e0f2ca7085f9017e034c0668ed528e61e2c15d829d160117e6281833d205617e222dc33d01a20ea403780ed04ba07e49d8829d1f490b5e25286c71d2a05eca4191bf0756127c94e82d701b6027c05492810c2e524216bc6c70d5a116419e94830bb603b405f80d3019a3b540b3846708b607e40fd94a31c5a067416b945688b753a422d8ac728aa280a74ac5e70aa2151c32a853f1d2a3a7c19e817aa7673d2c1d78f569c5b46fc2b4800703ae4464727829d1c5a16829c6c32f0cf51166252938d01a203349d985db08b207ec0ce86c70cae52440bd4459a7664e3406980bf0d8e195c252817b067a4dbc14b829d28c211629d9c65b0bcd4e3632d80ed094a179c3638657271a05ec9d9809f03f201bca4854ed865a057aa75c015264e4e32a74c48f0922284aa73c2fd05bd5346a6883caa9770cb4a5d54e594da538e52b8d4714e9535e8978a40960312aca308b010f0a2844785c3251e15514e2958646a0c3005c00780bc9f4b442436983cb28a63e9483094d728dd53862478491091a2a72a6fd0f90e9953761a68722a9b701ac8cf54d98df6369c048833b04660c3c6ac50d39ab2369c18790d2a9af2b3456a924d1589432670283a92191535623784790821530619d94ab264e5302a68c78b29a1445e88b84aca9a714bc2704e9583163a52a68c39d0376134433182bd053a191aa67ce791c31533670283aa9d2b0c3c1508e94a9830ceca5584f1057e0694a6054c98c2e5322a65ce75072d53260d2850ca533138410292988bf317e41ce804902cd531e26683aaa14f0cb40ae4dd9a14e428c8438f851f5e3d4482c83b31bb1531619f868ca26b44d43f146e58dca12b295fd2bf0f05530e2479306853f0c1c17e82bc82c7))))) (q (q (q (ReplayFast.packedGroup 6 0x14b602781e10006143c8be8185070e19d433985130976130e28284e0897700a40a28eef088638ca1c3c3871d6a144c76181451c42112c29643878976066e01683e5243d000e02781dd03c206dc33a84790ce6119c0c28d730a5e45f42708d6509c61414284819b033e0dec6bb8d7f0a7a1e7488587bb1ade35a41fd926107ca000c1c384c30ae6144c6c386511b05130e182830d0cde130c3cf86091a324fdc1768cc28f3f181c2b68b568ae71e9c71885728887110c296c6730ce214b416c8646837b48643cf413ba2fa149c781820f00aa219474b404f836e0c34189804f037a353c1c481f91ce6372c16e813b25de0eec775413b9b963c1c167847908ce3ad409d8285044e089477f84031b520fac645413b9aaa03d47118663088204ea6e5ceeb0ca23c226aac1471c050e260c283889a9f06f40db81851ae60e2627f82b98cea19cc9f641bd809e06dc29881f9071206f46ad8d65057201646a78515036e35a40db938701ba352a15cc1b70a2a19cc33882b90f361d2c8c692231b060b1ca6242b989d2145429a41bd8712013c0c282b91cce01540de87b7178f0ed475541bd8ce619c47618dcb089614ac81b84e30c8e0eb416381bc85730ecc15c8539a21637ba15cc04f057214e41d98d551c1e2f1c73f824b1bd92f1e1d984e90ce619c402a81bd058e2f1c22194529aab13a41d9804f057214e40c2804701ea355402a81bd058e04640cf867508f20c64237846702761f442208ef69aab03d4023867508f20c642378467030a3a0c3e8819f023114e61d984e9061a0c4c30e851305ba14e43ce879b22161d2c8f18e7f00da092c7378ded088244aa15cc3b309d219cc337850922f6144c29c879b0e96478c30d82b91aa945ee284867508f219cc18c846f08ce19bc0c287d11c1e0ae430d4e0f828e383a6e5c67508f20c6423784670fa23b0a6aac1471bd92f1e0a38dfe871306dc5e383891add2f1e5e381b70a6207e41c48eef052235525e3c38922fa11bc285818508ce19d423c83190fa213942878ef71cde1e963d291e287130eec977405b87d60e22027cbc703d6013c02d8fc9178e013c02d8dcb0a7a40e61d683b507664bbc7554dcb8f361d2c8f18dca9c7739ec2ec8e869c4b05147124e37828a38ca6aac6750cde38da02dc1eb036e35cc6ad8d55238e1d2c3cd805b0a2a06dc3db8535075a13a46dc4e37844e4e426ddc3af1ad1013e5e381eb06260c3416d81b70ce619c40278d830a56191c21f8d6e809f372c027852b1b75013e02a86750ce619c40c2917d09c2138c71b8fc9009e191c21f9038809f013c71d503980aa013c7154fc9828a38ba71bc6730ce238dc7838647087e3baa71bc6730ce20ecc7618eb11c3710fc3234dcb828a385a6ddc1451c7536e69778d649b27139429a4bc7836e07e42a28185036e07e427f86750ce6138238fc6231d060b3471d41b7836e1c7c5e3923b0a5645f43904bc7a94606dc1d6846f08ea018c5e3844d236e037ca6a4bc7a9461c7c0db81e903be018c01e831708f20c4c23a818501ca037c047802301de03fc5e38d931d86399c7458d9d1b8e144c9274d9386f60ebc7128e6b1b42372c02d91fb02fe00c4043923c978f142c6c947219d620ebc767471f83d207b474b81df1ce61c7c5e380df1ce638bc1668313061a0b6c18b825929aa19d43398467030a149c8be84e11da63ad4282925f1dfe0f945e4471f83da077c73987210e3e46d46dc80df1ba6016407290391b5136e60f481ed1d2e077c7398bc7848636ea390c1ed03be39cc0db83ad206e3c1c167851b03d23a5c6dc81b91ba6090c2078f02836f07a40ef81ed061a0c4c390874b178e39cc74b81b71c5e386c91d83c31e0e0b74a49922a9c3707b45e38eea836f016c1668fc9036e36eea4b8f02978f1c843a581e903be386ca518bc70a2a36ec8bd8e2a9b77483428a91fb1b7648ec71d82cf0372090c2078e36978f528c0ef8e1706260c3416d81e90e42386c8f48317298214ac2938e8304b639ec1688e6f07862f1c12294baa983533c03186750ce6061427085091cfe530474182d10be2189421983ab078639baa67c51329823a0aa62c52b0896191aa60d23b1cdd528ea518081206d52ee06f8dc0a9470c4c18681df05ba52dc0f686750ce60614331850909c20e9c09c4e1b8e960c341898e6323f6386ca5182dd1d2652de2208138a94748ec749472183d207b43cd87210a7a3a5a390c79b0a7a1c828bec6750ce6061428584e08e4307b43908f070e4b48ec775472183da077c0f4917d1d6a0dec73986750ce60c3418981850c3a146c16782dd2926138427185050a123bfc78285f10e4a3c0c39094978482103c6e947219ce60b3c28d806303721c843bc86250866520c8db47258486156c39254939ce60b3c18b830d0a4e096c7818243178e520e1e18eeaa2fb39cc33a831708f219cc18c846f061a119c18981850a160efc3e884e11e0e0b7429382cf04b63c0c1218bc6a27b19d4339818522fa13842878527237244f475e517d8a0a1424a39851522fa39faa39d1cd24a63c42361c3390d85519e02c824101713dd610b8f74a8c71b1c9e340b98a2a02e2a2ac34d0922455a2e3c6710b8d147e0b2851f0aad4c5e19f8481262d42fe3a490bd8e8212aa60cc1071aa60bbe883877e83df017c7b9413f8c9e194c32582ef027e) (ReplayFast.packedGroup 6 0xf9c6d683891dfe13a402d802d036e015496287b31bae037474d403180520e2402d80010a6e06dc0018673030a052c2828db91b76109c984852d0a4e00c41f38da91b6236646ca84e90f0100c60c285050a5a14dc6dc838900b606dc75a81af1d16399c02a8796805314dc0018317061a06140148eb9035e14146dc85a50a5a3a2c12d8e6704862b2a014c38900b614dc0db8673030a00b40148eff0a0a36e46dd8427261214b474b850f0a4e39cc7818243006100a602d802d00e20e2400080d9079606dc274916722161e74014903d037100a627481b700521dec73b402980b606dc0c2852d0a123c444ac8029088638da06cc537036e000c585405b8712000400180d901ce016c6bb8d65029606e46a58511270d016e02d81af02fe3bbc0dcc001000619d4339818502961414270850f0a4e4e1c6d841af8cea19cc0c28eb91d7a14140d3c52709c1016e29b81b7030a016c75c85051b72109c2968e8b041e399c121918080b7144400081b709d205fc299879d221646cc001847908de119c23a805a82ff018c01e8003035d039e06c80010a6e06dc0018675062e19cc18681851dfe3ad46b9814b0a0a36e46d4852d09c23a5c1f38e730a4e3c0c12d824329062f9206cc1b701b205fc0738eb501be374c07580e51d2e21a46d440e781ce3af40db81a71cce06e40758e8a83731394a33840f1b8d069e0018d49248a08e474581b7230208640728d9c81cf018c01e800301ce35240dc81a7044b1f2c0dec24f29a9069e0738ef3036e000c23c846f08ce11d411b8e931b9e21a4072875481cf00041f285690a6e06dc00186750ce6061407580e70a4e138428481a71cde39fc03183c31ee649246f641a78a2a0f940d341b980c606be1e1808282ff03642b480010a6e06dc0018d731af635941f2817f034f06f48e6417f9ae614542898d5b1b0601bc3e58b0b163a35fc1e540d9800206dc06c8d731aca05fc6af81a71a9646cc3a8875f0829069e2d280dd29a905fe00080d91aca0f942d285690a6e000c13280e78bce2c7206cc0010b4a15a429b81b70006039c0bf82650bce355413284e50b4a0c5c18681a701b2097c6e38d4928ce399a0d3c2650ad20c5c18282331b3a0fa410c8b8e82ff06dc000853701d616942b48e8b0bce0f9467483c31d25039e2b480011d6a0f940bf8e9700c600f40018317062611d40c28eeb07861d8401180e7261d05fe2d28537036e09942f3948319d102e602a80b8806301549604001836e000c33a831708f219cc18c846f061a119c3378671030a14dc75583891da606bc0008ed70a0a16646dc93090a5a1f44747850f0a4e39ac12d8ee31db6090c90e8ad515921e6c1d2874b159a188c0dc4001835e083c75583891da613a41bd81b7000619d423c831908de119c0c285690ee63b7c0008edb0ab614446e8879d0f361e9c88585750062368411285e710b21b3c2f886031dc62b940d287d0800306bc0c286730cea149c27081a7034a0e247698773041e3aac27481b7000614f43ce879b221600c46d082251d1e000428a8e6b255a3522000cedf1d56442c1258df90002372c76740019da63b7c75584e906f619bc77185f1109e4424735817f0f2a0b3c36780010ad62bda427c30d0626465c16f477387123b4c75581b7000619d423c8673063211bc23381850a1214b43e884e10a1e3b8c73584e9061a0c4c16e82cf0f4a2bb46b483c31d9d06be75583891da613a429b81b7000606140d78da1084e3b5c018910b0f3a1dcc76f85090a5a377473547739d5613a41f5837b0ee6213c76747738cde2c7a213c6750cde529a0d7c3891da6000c02181af0a123b7c0a58ed71d5613a41bd8d430a6e06dc334866f0ce23b3c4278b15167a2c7c1e1845307be11446b48b3516522cbc2478145084e1dcc21a484f9dce213c3288ee2909f25642f885130f36213c55a88410ad61b3a427c56d0ae2213c3674dcb8ca23b9a6ddc6750cde502a20ac3e9082936e633a866f0a0a089c2d04d7f8ca217b26aac3e51639016e777814b0ea900c6018805a9a9f2c54586860715b52f1e1bb86ca8a6f000c23c846707fa052c1fd44c38a6e44920dbc3ad036e18242614761a3823dcc07f4609800646f20dbc1b707120eb481c92ef1d6904ee1c481850a1614b473980030276362229bc00308f2119c070944b0801130e0db83ad1b7106866bd8d5b062e0c3412d81a11abd06de0db83af07660eb400191bd1ad1078616d8052836f000c1c483871ae60eb48de41a184862b12029c6730ce214ac70d404fa2124ddc6be4003836e013c0f080030a5e45f402981a11ae60e1e1d88ed283430ecc6dd40539aca2f1c75a4003830a013c296819f034214241c38053000607847128ed31dbe465c6fc853d21fe092a1c3c38700a63aaa1c3c04f030a1822029c04f030a014c284852c80a7000c02781e1030a0e1c261852f0a5a45f427181a1033e1d8402985370f3a442c3cf81451c41014e75a8e2f005a0f940298db28ec3465c6a787610f4647346aa4d4f882a0f940a38df48f3f00b493044c3809e061426186098a1614b2261c4c3070e000c30485050342067c75c8f1128e61e74885824b028a381c8cb8e328c13013c0c2852d8cea19cca6944c3809e078433a8673030a3bfc29784c2870f000c02781e10cea19cc0c2850f22fa0e1c29684c31dfd)) (q (ReplayFast.packedGroup 6 0x364216bc03f238107663c68d8703b240dc75241d99c7e0764792865f1e12000472f878d1b0e3a1c0fb91e31e061c741d991231d96458c96f8e1083b33bec0ec86531e4907667888f0d0002397c3c68d87005619d418984750cb23c8c969870f0e96478c74381870a460b5c0ec4f119e2238fe297878d1b0e051471f922b1df53c46186831305ba40dc16d4f0d80da1e346c38ea5828a38fa3c6c06300020c14186846706263bec7528f0d0f1a194c32c82dd05be0af40f391c11ee600e4708816700b53c360008e5f055e1964791478d9d4a3bec00083050626196479182bd1e1a3dcc3c68e1124023b2a786c6531e4a19d4189847503ce0b5c9b88e869d4b3bec91d8f091df603ac182830d06f20c4c792865f1e1a3a9416f852f24553a968e28ecb0a26000472f8ea5062e19cc182866f1e32384401d8f110552186c08c850101ea3c6c1178e3f042e0b441768b649e23000472f803709d63c440c94f198002397c27591631e23448c91b4f0d9e4a000472f80eb060a0c341898e8703e60b741678f731c220aec1568ad69e070c34189861d05ba45aa779c10702b5019610086e306c60c6c6a6800700ca15a476d822e9dcf0c3c18082ba970f08545c347d38146521a05cc0a90fa5016e05c805a9dbf14144e34edb818a01fa76bc01323590fae76b83eb1f0a0f947c043eb87d20fac8434ed7a14a3e2c1f390909d8709949ea4ebd8d72197a75cc29d1fe13aae30e8dd49d1f1ae48a24d43869e123c6a14e8ba4b21e12741c325234939eea2791a51cef09141d14e67893a1a6a72bc35d2599357e1b08d5e9c773e9ca1290829c6f0d7c13890fa9c6702bc1164e318aa217aa712c6ab227d388e19692d69c431af436c4e1b86b61c8a707c28f2631381e363854f0cc937e619c93f89bbb034c12e4dd78a9e17aa6e8c6c70bd1373e247832f1b971b6c33e4d7f862e35fa6e3c41b02121f526dfc6530bd936ee1f38f8e87b7106c08383db0e7536e60a682fa9b673db41f38fc08f3b12243ce4db1866649ea6d0c2171eed36762ba8dc89b2b02fc8604d89a1ea4caa34bc0e30d2d360e059911e9aff00041174d7b86b60e8a6bbc1010122056a6b4c33f26293596196821902bd357e19c86ab06f13556242859a9a97051c7e24d43864a4552674c4a5271205ea5f2c33306f12c86191945496170c94a2a4adf86d605ea565c12728d51e5e1b3879695931a9c9054959864612a488392d690d31bec96b486586024c8242cc4a9220e3722427c3650c624fa493d47d186ae50fa3e5c58d1b451ede2c58da28f670d0c2c686868f470bf47a0479fa7964a7c217479d8232059a3cdc29d0ebd1e5e2dd825e8f2b03ac1bc4781890e02c40b3477b868a059a3b9c33325f91d862428df68ebf185419f82be8eab0a741b2934c8ea316e42f446c3a11a0fac7c3460986ba0b6a2bad107095d14f62a8865e8a730d641d14537869e1b9a299c365248114260839326836307b40d844ef8902127435484b889d309c488044e58c36199a271c35f22ed130e24084bb893212e222dc2151f15109e914842c882b128423e438d86664c821c4c27901a650d218cc4850d11093e2488353222d092e9258d66846f03947c0413b8276354a112d4df1b6d06e60c081830e6506de3c286fb1aad06be199946283570a746ac41a18506065c118419b8dfa1da4216419186621bec86d817fa406369a09dd0f91acd039e2ff81011de1038607580e501bb3e141e4821520e500d601a84f70719036626684d50b3902e6084810512b5016e56f810712a1014e0a38fe880a31b4c0dd8166805b085401783e90322459438d4029a21a4d1c240817a800712043614001800600041df8608800700048be850b000619d423c831908de0c342338313030a00a4016852d0fa2149c6ad803185ba360c16781a0805b00048be852f0052000409d8029000245f40018d89041e142c0db867508f20c642378467030a1f44293802d1cc639ec8c082451b8205140a38e171bda39bc220845a805b01543db8ea110ca3c7a014c0290002000c26180e107763bba014c003000236243c5847908ce15a405984008003000c0168d4900de08940c2802d0a5a138c014838900b600040db803103363ad2018c02900b600040db80310a721e7a018c029005a000c6a4823900b606dc18283131d16460410782191b3a051402181ab1e3205849dc8e20805b00a41c4805b000206dc018802d09ca01447458e6728ce01546e387b3081e3af2028c001005206dc02d8389005a1e7c885879d227900c6014838900b600040db8031005b3ad4739802d09de0f9402a8db2806300a402d8001036e000c33a867109ca00c4733851500aa377405c879b04721d2c911805107d2367472b80dd099a371c6df8ebd0b9a17647654051858e0e2402d80710a6e06dc001867116162c841e580531d86188c2288b18806306dc02d802900021e7c885879d1bba0f9429b8003163a46e42888e3a80530e2402d81b70cea19cc0c280311d723bfc01680291e1a149c27085091e22014473b851500aa01d48e187a324a5014601881850ce619d40148f0d0a4e13842848f1100b63ae401683891dfe06dc00182371bae014403a91c30f46256425d40298062000c18b830d0b4a00a473b8d490f5600c40148e77000635242d281bc805300c400080291d72) (q (ReplayFast.packedGroup 6 0x1a82298c10d0f3d14b609384368a471da438444058b8a10120f1c3b103c5145616882cd209d144e80082cf1ff11436344846108d21a7c878838a89eb0cfc30a93ae89d7135414e84d7099a3922273c3432822177c886858109c10476292910d0aba047223cc631155511d628e922e834f15740d3446f88a6153c32e44678d8a38c2221c497070d10a637c87cf0807369c6b380910ad236921c3c35b21ae1f746c78693017e16946da436d8836123421a42d78922445a164c4a307aa16fc2084251808a1b4c1ce82178a0e1a320f7c4a10c5e1a6a0eec28104b907660ee92928363144c2738534809f00f40d84031859e0e1a016c0011cb60abc790402b805a00ac32881d88057085c0f7802b009e038c12880df0a2a00042078031076a0f2477184eb0f4900c6000853103e60c4c186803084a339ac1da80df1ab5085e015804f005a14c40ec8001062e0c3418986510cae0b7410b81f304b20b2416b800106260c1415e825115ae0bb457542d7862e0c3412c800106260c1415e86711c86398c73f8dc1055e12dc56c8ae915862b8c1a78e7685930c5c1868259000214c40f98313060a0af416e86c715ea0b247218e7f055e2b92164c00106260c1415e825180020b3c7508e5b1e42377c15782411585085e23c846f0cde19c40de85d9082107be027802b0a6200040f786d103ed07be01681d9042e19c458b866f162a00b40ec8001060a0c4c24784ab0f0a436c32b82bd03dd085e25b8b108423123c6e541bd896e2f1a027c02b005a07640c3853100020c5c182830d08ce19bc189852f0a5a35f4915843f009e0b7c8118657037a16f412881fb01ca223c116859f0a1a074e01f8396837b14bc6be8313061a48ac027843f05be408c18b830d0cde19c422787ab04ee09ec3654193a4e20b7c0e940f581ea474a016c02b000239346a28193037a00b40c38531060a19a43378671062614b46be85030a0e3bbc15e8ef5085230f456d8c3b0cf2198c31b861d206e408c60a8e2b25c20d541648a4716aa08446ae4193837a00b40c3802b1d6214b46f780011c9a00dc275910b2246064c21485011dde498476741ef95b64c1458641bd80561c840ec802b005a07bc2ff800106260c1415e81870a620c343388e4d085214b42818eef1b2206f4749878d042e2d8c5af866327ee1b1430e8b5316ba0db437341ef9dea1c840c385070a5900b6015802d1b2200ac2988001005a07dc182866f062607bc15e8d4f1de907be0158531000200b40fb81d9061a0c4c32482dd15da0b5c36381ee85af00ac2988001005a07dc58941ef85d62bea016c02b01d600b401f80010a6207cc8dd4195899a0e6a016c1d9005603ac01680010a6207cc0ca86490e4219c458b830d06260b6c576846f08ea113438f8b0e832b0c34189802b01d600b416d80010a6207cc182866f057a06545768d4f1cfe0b3471c41958e4200aa016c0010a6207cc0f7802d00aa40dc0ca402d83de11d423382d700020c4c18282bb062e11e4339846f0cde186c280822f238200e401a8403220a2ab455b8ab5156625341c1810d1be900ae01680eb00550e1e1688e16832b0c4c0008305057a0c4c18682dd1cde065477b403398c62d7c2b88c44805700ac0ec80330cb635ba019c02b03b2196c015802d03b2148432a803303ca19d4339864f0a9a1a643e184331dea3bdc3be8e6e8067178432d803316260ec46cd8eb08067196c767402d80560764019865b005903bea3b9282805b19cc0ec80ef0caa000433a8317060a00b41c384f9045e3a4c0008e4d1b0e2ab4214c2af1de90e1e3398675005a193c077830d06260ae40c384d905ba155c36382e6805b51dc01640ef80020c1418986550579015600080551cb20ac46f44055855e383201ac0010e96391c6cc821b1d3500ce01581d9000219d433980e50066196c02a81870a46079c27081ef09f613f427c8e4d1d6237fc77a83eb085200d202fcaa50e9a289a02ac1d900660c3418980550c9e0b7202ac6750ce646bc02f80830a8a1534a3c403383b2196c0ec864f08de11d42268f16805b1514818402b83b200041828313005601541c381f30e3a00b415d80e51c0600047288e97062e11e4182846f08ce19bc33884751b5208b4882821500662d845b189690e2a050c08387bd1dd638bc25b844316ba3c1c24784ab0f0a436c87684f51fe900b638e805500020e1c0f9806127f63a5c01d80011ca205f418b847901be03946e9808f1b523b4c0168087004600bc10a8eff01de03d40c78e2f0e1e1c4c02b86ef0d9a1c6c1bd83d9203e3ad238ec05500020e1c0f993fb1ca23a5c1578f0501be03946e98da91da600b429685011dfd0e1e02a80011ca2018c38e8387055a3dcc701471d80c6000418283131ee60aea1c3c055070e1c94739830d06263c1c16e8194870f0c341898d7d1dd6110402740558002394418283131ae607ec3a782bd1e0a0abc56d83871d2e0004728878d155a085c10a8dac8057000472881d901d635cc0158dbd1ce601547088f07231a1c7489192d30e9e3c121c3c3871d69384681b8fc89b7b35cc7e48d7d08823baa3a7c6571dd5078e6de874f25d906f60f19245037936b66d491f31dfd36466b783b51d9d06f60de8d489b0f085c777474b8002361c3a58e549b0f085c10a8dac8f1b000418b8305045a47cc6bf474b8432) (ReplayFast.packedGroup 6 0x6c010818b02ea0c1417e833d04b20b7407a8135006a11a645082ed11810c16182802d116a0bb4471430589ba134c30a859b1c0221f4493891d11e223ec209945b106d03d644c887d04ce238a01ac5150a2500b601a802d05fa11a201ac02d006a20841ae82e9104900d601a802d06c222ec1ae82e911a100d6016803506be0c1201ac5670df600b41ae85d902e61bec336814f005a0d1c01a80f5287a22a207ac0f51c461fca2ecc8a1118a4f2c0b987f48acf125c0168347030e1f84383816f017e0d1c349837302350c16441835d06be0ba4443411b8b4a38ec12282431f4103d614c814f0cda505c3839208806b00b41ae83611102219c40d886b10ea1fb49e58031a50e1be2016c56702360c141bc86c7005a4fec42d402d89ba134c337859b0056061c00a818b0caa193c2aa82dd108600d4423884900aa00b407a80308acf046c1828469802a00840c581850e6e0aea08dc1890316046c19c831b08d2001c2b4914c8237159c08d85d910fe0cdc3f6833310ce4ffc43a45d98ace176408d4805924e15c447d411b8312006c0c5811b063517661ba8567100a03940c285d91b423dfc2ecc1850436086481745678bb251dc2b345d986f206240c583750bb20c6a402c00721e2159c19b8333063a4fec40285ff0aa222d440693fb0aa2249c9e1867e90b34f0c6b34805a7f6201426e84d30aa2166c45a80150042061408981051fde0abc7e648058aa220322b3c3370fd60ccc4238179103221546e484910df2435c8ae856710911e9600d8021026d1e3643e874d11f5182624d878c8acf061c00d802103160d742b3860888071d1437d90db08051e5699f88048c13061c0c586088f1b1b1425c475f8aaa198a236c17508da1e7c3ca461b90020414454446d82ea05e4236878d115111b63d581870c361abc3d2846d1146208445b88bb069a125c8f08371023e049c45091fd115911b69ff846c8c37134c26f87ab0c36008400a81130ebe1fcc40886071fe51d7e42c88a310424b6c37c90d729ba22b43af837111411d7e1a6875e90b31eac42c860708d9216626984df0f56186c7f947ab8a9a113c229801b09b20eaa3d2c7f305da1fe23cfc10702121fca3cac8a902f21e3617688d88a9b1aec2a6477d8aa24fea3afc18708f247f445d811f27811d3e4348706859b008400d813505990dc617482eb11450b36010801504de044c2ec81870312062c3a782cd06360d1c17482eb11460d7c1b08883104222ec092849724123ef438582cf06e21f8c7df82430d290b366f682cd1bc91d3e174826f0efa1fca2ecc015003600840a8826f0226176409a874f0ebe20843f981251bc61df608388a88ebf008400d85d9026a061c0c2875f055a384c1668e408ebf37ac1668de28e9f008400d85d9026a00540a8826f02260c2c0c287f5114204146f38de305da0abc0a288c11c1637ec6a886570f2917661858187003600840c585d884df0054010818b030a49d2032c26f00c918fe0a8866f068a43c22ecc2db0acf50a416e446d916e0bb4473426386c6098a188c57906221a84230846d221a0c042b3431185fa0c2488684650acd08ae31f85d882ab16ec35140d5837e44c2062c15302aa008c34b936680cf0d7c19982010ebe019c18885d505761df406240678e9e0d7c100833321e2437c033822b01a913ce2798f37028e3f0a279c143028a3cb2115c35f06661d7c033822b0582080473c850101b6097e12f89c704b1035686781a5008613ca033c74f21c60d7c86f8201066643a411681a300ce446c06a938a80cf0ccc100822d06be1d3c95385051cf243c42e1915100ce38da3afc2010e9e0ccc1af875f1d7e175418d477d80d201bc12c475f86be1d3c0208efd23951d3e1af833306f205cc3a7831300020af433a83170cde518c32b86550c921d7c6bf802504591d7e189800105760af433a83170cde4e6c3af8035277e476407280db022a4b340fd801927151d7e01583ad04723a4c8c08eea8e9f0c4c00090ae8e970a74986472589222162390c66b0e691bfe0838ef307061bfc37e875d0ed20fbc22e842c8e3f0d2c13390ea8e3b1c1c104c6fb25b504461048e4e81532bd40b98c730e3e2f441a580a902ea32843908c1f067a298424884ab0f1e1b843928ca70912059c088938316da0a0c75f86151b8504463908c1f01520cf43928ca70912059c087811102e631cc0ba8ca114c21c7c5e8834b0f5202fc132826716da43a438e918e8e4b05cc6398175194202a43908c1f14c21244255878f0dc21e1486d871f17a25084897856904ce06845b6471f95ea05cc6398175194229841a680a90846232c38f801300321c8460f9457023e51aa390c17305da31ca38fc2790152108c06988cb0e3e008c03d80ec8e3f09e406980a90e3b01dc07640a9815205cc6398a6102ea32840578b6d06424692054c26502ea3284530849102e631cc0578b6d04ce2f4457a80a90162322c255817318e60584465878521b61d341768ca7183e461c279875e8e3715c4366471587060ee208ec11d0d3d1bbe00e8019292118e631f863909c11b4e24d86d1889a118c25c46cd864a4b2c1b74523a692148c39146798c5e183420285d8885f48a421746698706324a328c101265917861c183ec8bb3128434d45c589124d1c6c284e72885153624092048a6b1274240869f023a)))) (q (q (ReplayFast.packedGroup 6 0x147427f81eb242517560a993010ba921c65748965166e2cc4177c2ef1b9121ae94883fe90d30bb456e485986464552237c6c508dd076600081d8909f1ac442745118a22364a39bc3630e6d211e000929480cb0a2c032480186862002188c6a7062120ee2e790fc82ab0d9c0aa46ef80261bba414c35d226105c624b8170862f0c2418b4813815226c223cc6af08f1013e27f804e8e33054c38c47f5868250aa3f9c33d27611f9e1b191828f3f127c940479da8e2532a3bece1925311cde13c94408acf00549db4535851e4fda289c36525a10c5e18b8e8089c70ce41b0811c88db0a942fe411d8d5604747124373893e4e9a1b8c6a722890b361b086b104c10aae1a6948484df061ca19423f8d5214d211dc343102501960599184804b1e7c26e84d9030e06240c5818504ca019411d8335295608b42b4800704de00942c682ad0b9a0d741b9823f01b6099408d8fbb048241aa11fc33504ca06240c28887106e0b32012c33504ca06240c2822d015e08fc012426f8312062c3388361063508fe19a826e804b0aac1328335047e0092155c2650312061419a822d012252ac2b484770fe60cac012867d0f9e435c19a86c708da49ec40487f50c361f9a11dc79f03120614132823b2956433c1a183410ca20b6c47383710ff108ee032879f0312061413284e304760bf411682ab01ca51dc42d42ab84ca06240c2822d012215a42c68189030a099441b873708ee08fa11dc2650ad2001c0c4818b055a08ec15542ad8cde503a155c265030a062441b802506760bb4328423b8ad206240c282650b1a20dc39b823b113611dc6b380910fb208b436f833b0a26194211dc58d04ca06140c48837047608fe3be885c84770d2c2c68737064605342b48187030a19ac6b387cf0fb21b7c2b38d530ca20aac1568739047608fc81485d1204d138e2b4879f09c602443ce88e708ee02bc3fc479d8b1a238a271c5690f3e06240c28265045a0d0c1a0833b11ce1fe442c88a280cb01943cf818703120614132879d066a20ec271479d830a062441b87f91052211c3ce88e6908f1eac0bd479d830e0614a0387e10e0e1764475813f11c50dc69ff88d880cb1e7c1328185031220dc4238185031220dc1b5818b28ee0204015879d06e201941a182da908f0bb43ce884690cf0d9c18d483b81b608b241bc3411c651e7e3cf88429043061c0c4825b04b216946ca481b9b1e091499547058e0a4eaa04ec64d0d35009626e84d3031206141168025295500be017809d22d11fb619083230fd9204e2c694aa900306240c2880090230c8c7c84805869e0d2c44f4263830e062413148018b2e08d23d1c28310b51a4607a86ca8ca3228c16dc73705b60bb418290cd0df61e14255849110410b6e07a8737124222c49ff890281eb0b6c227873708da09bc19d80f510220c8c328869106dd1946132801f10b903d639b846d04de0cec17e82a905b6061407a8261100222043288265003e1e8a400c73705b611b413782fd0676201407ac36b08da1b1435780f510012016112846d0932061413088050ca2099400f872d10a12016396880490230d3441d480591fa08944404801830a194449547ef84ca0dba3d1c8471086159e19d880085b70b6c357849d264a1e8c3f7869f0c3a159c41b89130a5a241a3f7c2fd0fdd1e8e16d86af0f461fbe137846c8f4b19341604701883614c2348c7450df64b6c48542db88da09bc19d82db0fde245c43f849305d6217446687a50c3a0d3c00f869104ca1c023f7c2db08da09bc19d8737030a1944132801f05d620643f7884881eb061c0c482650aee03d2328d49926ae17fc3a2865105810b6e236826f05fa061c00d802103160bac16d88d09003062c0c287fd857a039c15d47ef892e0d3c191818703164b0c3f782fd0c3a491a3f7c1870316061417082dd023e0bf40b682bb0e0e04049e442db826e0b6a3d2c1870f4a0b823cfc265003d1e5624e93308e6f20444068adf0d8a1e7c3f3834d0e6e1e5440947378fce0d3423f832509a6005424b8609070e114c3a1839b06de447c05987368f3f11b40c481850ffa1f9c3cf881310021fbc557874d28421fb42b4828b219d20060c382eb0fea0d8c961479f830e14cc17587f48f2b20048a787950c3a14b23cec33b04dd1dee362872c8e6f099400f87ea8c9f19549fd461b892245722eccd8f273e4caa2b3c34d0692209228ac24d048a412a289cdc90fdd11a62a885e6860b1e7c30d413f86ce061c0c48dae806b12243bd401fa7f61544016801f11960bac471401fa7f6007c32785510caa51dc072802d030e0054010818b030a0b7417e829f06ca11b4365879d02f5007e9fd85550aa251dc01681870312061406f8035003e03d412c86e3053e0dc200fd3fb28ee15442aa8035005a137426981870316007c2cd859d090a1a246b482fd06e20b7431b9380803f4feca3b85510aaa00d40168015003600840c2801f027e0c141b8949129650dc61b88468860b4fec329818723620b8209fd3fb28ee15442aa803501ca00b43308305027e21c2182d3fb0aaa134c00a839b27f615441ff907b100a153409acd8502f500d606f80e5005a13742698187002a06240c586590c9600d409a826f0c2a0bf42cd839b04b20b741ff80f5060a201483d430590da0bac4354135805a11b40bd403581be039401681870312) (ReplayFast.packedGroup 6 0x25c49ff8b9084ef0d8c13b93348d173b040af45758aea355a08ec3610672121408e46838d5e399a33cc679020a04244e446799332041c61a465183be21fa327c5010abe00b200ac0151151175600a85d4823b005408e44e3802a138a0d3c015034d101600a84048c73005431c44e7802a139a2e2c0150b8918fe00a8678847f005411f44eb802a13aa05cc0150171186600a87d28573005415c45d9802a1df22e1c0152929170600a9456841b005410645b1802a3b522bdc015286d144e00a90c889eb0054a0e44e1802a507a26fc0152809137600a868a89b300543f344d3802a170a23bc0150b8111c600a92ea877b00543cf438b802a3862182c01524c90b9e00a851285b7005478042d5802a468214ac0151cc909be00a930a84c700541c5423b802a2cfa10dc0152611062e00a85b08313005470f4187802a4da20c2c01526bd04fe00a857a81eb005430c409b802a4c02016c01509c1008e00a8022804b15a481d40218a9e0e6a00fc48527e5006e2418608802b04fc012801b005a007c00a81890042061404d80f521d208b408983430ca2061c00d8185285a3f5a0c3c02d0312006c00f80f521d204fc04d8185045a0d0c32880150042044c012864f060a0b6c7ea88e70c0e236207ac01b01ea00b204dc02d0036061c0c2809b04c504fe00d802d003e06240c2883681eb061c0c2809a804b006c016801f041e0092016c01b01ea04fc425802d0476216a09fc0f51032006c0c5836b027e217c10d802504ce083c422885b10420d8c17386b909e9086e40c813f10be125c07a826f069a006c0c3836f0e86435c3ee8d8f0bb21a4c05f884502361ae442d413f81ea09bc40c834d0036061c09f836f0e86435c3d586a504362154828884921960b5472990850c5e214a09fc01b004a099c422813f10b509be00d8189030a0c841918843106e1faa10dc365043503d607a817510ba206414a884b069a006c137884310b60ef41338845027e217c4288820877b206442e829510963a0c42a40f5852a212c07a817a852b217400d8189030a00b41318335012208bc2b4817308ee1faa137c3250036061410780250d9a0dbc2b487452956501c1a087ea84c7006c0c4818522f200b210dd0350c6209ba0f1c0991dda36da00dc4dd09a61fbc00d80eb01d2038c1318283077a078c14a859c83c706141ff821b11f60ffc0c28825103a078c1f483e51f05078e7dc8f671f26427c02c81e2877b098c26980eb002a1f5a14acd55223900be043802e84373e1c1e48fb3211a42c404384f704361b0c01742638fde216a00dc37701d2137c3488485079e1fbc9198263109609e414a826310961a4426f8485223a03ac07184d909ba094c1e7801b0779098e26f8691090a44741e780eb09ba136400d826308e2094c07183bda99a0ef4a46447184c609e434884df090a48cc1e787ef052b038c337868321e211c431f84dd09b210442e686a902f5098e34884df0f1a1fbc132818703120a5442180d3116e0c8442f834f06de1d0c13191931031098e06988b710be0d3c26f86910f1a210c190826506de1d0c3ee84dd09b2094c1b182632512212492688528f1b02cc40046918fde1e8c3c684df0fde1374269859b0ff21fb413c80d3116e1a4442547ed8f1a1fbc14a84df09a613743f7859b01d603a43f647f9816247d23f6c4d3002a0ffc3ebc39b0aaa52323c6c7ef051a216a26fc3770fde1e8c3f787ed09be1f5c402878d11c51f5e0ba86ca8f1b1fb4a3287ef04ca20241b7874521b61e3449344df8fde1e8c3f687ef101a1f5c07a86cb100a137a3ebc26510961fe413c87d6901b1fb43f78265094a1b2c40288fb11c6202440690eb10f91fb635287ec900b034c45b47ed8fde20cc41780eb0fda220431f880510960a54428c36305d62122402c187030a48c23f6c7ef10662144132886d11c61fb4402836e90db21f447d87450df636dc406485184ca09e45804833905e06240c28343240d20be26e84d30f46167240ec187105d20261a5834d10391fe643687f9013223523ebc88b10da239c46a81ff065e15c43eb874c89bf137426c84d309be237c43c88f9112e1c7c40447ef85220a2c42180e310661fbc3a1874510e6436c42f86a7116a21743a688508fdf0a44149884b0516210c1908281108a0d2c3f7487385220a04422828b108607fc149884b069619b41908819029e1ce43ee90d7030e4e3c456884890670a4440c829310960a04422834b0516210c0718265030e061407580e927061d0c86b87dd106621cc42f8d8f018609347a3902920ba3dec10d8ce520d21774832487390323d041b288491ca64cfc42948339066134c0c38015030a41ac82490b31f2a3eec7b4932b00b2078c42f90a1116a0e72419c5a50b724cac42f482fa0d241747bd821b07d221ca412c3c91eee0fa48234263879e36d41318e05106620944178623298522de0c3818906ce4a3245ac5b9228d22b63ee90d7092e22b40b648b1a1ae1f749d588ada5b2357206bc1c101ae0972454c6bd06721a2a451c4850d1922862f5855d0bd912ee36284ba913f1aec92d489b83f200f40f94899830a008c103918f2552075a006c057010e00321e2c2a3265d013e0278d8109fe061478b8521078a155c94e877c908f01bc42348878c560a9416f488384ea43ba440c345297d21fe01e92a290eb)) (q (ReplayFast.packedGroup 6 0x1fa41f784c50036247c00d91dd11660bb411f44c58036248c0b9801b11c220d4192834f0eea1d0c1b78497029e19b426384c1098a1e7c22f87e10e0e4c1c3498d8f05a249ac3d8c7b10c491dd624b814f0cda0dfc1be873a8ebb03a42f386810bd5138e24484e280a31fa41f780510eba1dd448c933f12511dd600d87750ff71fec48847ff80361fea3bac77510624cfc41c47fba67e247a3aec3ef0fd201443ae892e8ed70dfc1be814f092249e23aec01b124a1dd441f405180a21d7435288ff107e0d14487801b124a12441bd837f09561e143b3842d02021e023aec051268e1d7447f858b12591d761a280510eba23dc1b889148ebb36143b5934680a31d7402886a5125901463ae83d9068a122400d93471b0a0144496876b1062244424887268ed7140431f475d80360dec1bf837d1b46476c0c386b90ad217fc3ff842b0ed61d741f687fb12221fb449247ff92021fb448747fb88261fec23d891a8ff71fb41d288f28fdb16cc0f747e98036202c3fd848f0fda1fa23fdc81507de201c99f880e8eeb12443ba47ed8cda1d923f3c50725e11dd60a7877386fa0dfc33592788ecb0dfc1be814f24f11c9e1bd837f06fa3b24762927887df0fbc393812710591c9e3b283ef105a0dfc24684350eea1c340a7816d05f21c9a08ec4a30239138e25184e284a30d142448251006a01240dd839d0a0622021f7c3ef0ecb006c3f3883487df0fbc249843300360dec3b287731d5a11541e187ed1ac11dce1f78765092610cc00d877308aa1db43f68d6a8ee70fbc3b284930ee61fb6255837b06fe1e0c3c2876f0ece10d40a0842c8ee70eec1df8d6a8edb018ca6391708ecb124c336837f06fa49e239ed2e510710fbe3f387e907de1cf441f801b06fe20d424687f70efe208c3c1876f086a047c0948755104d1cf600d837b06fe248c497848d09561e0c3c2876f0ece10d4216811f02520424467875511710fbe1f7883f091a0dec1bf86a51b0a4d1c2ff850108561d943b7843502520b9c41343ef803620d211fc17311c1006e0bc801a82ff047c9f4401b87de05fc00d88dd06f60dfc11f87fb020e10b43b2876d21ae1c0c0ae82f10e4620aa11fc17f003623744158773100a23b411f88e887df006c0bc88da82ff113c0bf438786fe0df492b8e2282ff006c0bc817f02ea1fea0bfc01b02f205fc47688db00360dec1bf8107085a1db43818d5709de23a20bfc01b02f20dfc1be866d070e235c0bf817900360e1c46b866d06f60dfc1be81750ff620ac0a684970e7a1cec3ae86f907da0fbc6db8dc90ad2024443788a5034221320bfc8e502ea1fec3ff882b092e1cec37c87cf1b6e21bc8f688e9066205fa1c3c01b02f20dec1bf81750ff620ac24b838711b61d943f648099aa211f23ffc14d029e1fa2393c37f103910a62218428803705d400d88090e4e1ffa404c17508fe20bc40484bb1065202640489011042212a096c4950259200e2f4860d03151d7e78587e08c1312043044727904223d200dc1751066006c99f801b10921d7c359849d0b72453c393852b26751fde1bd837f260a181c8ba47578df24b5a00dc84510a2006c4168803092e053c3af88ef0cda0dec1bf837d06461cec39a86f90eae1f3c38394af1b6e363c0488877017e47b4145890d01da01c490183b88037214400d837f06f619b41be8825029e125c39d8765085617fc39a87070df21b141a7884908be0dac4108125101a1fdc31b86608037212400d4851921e2144410881490a3120c49688490c11212e4048806909305d4227884912022084403484982ea2024412484582ea20ca401c175100520ce419880e90870e5c1ca800f298d1d8e3b1842c90672084484481b867a4bf2404c49510111d7e40d875f105f05d4412c82d0fd220861bd837f0337041c0cd92da84134d5c1048744903b1e7c3b8c7710869206e0bc882b0ebf1d7c35d875f0902206622992048ee7125c1ad87730e45203639188dd25b6201a3f5d2dd07dd1d7e1cf880d0ebe114c3f58819100a246c4808807093a355c25c86f908ca435c88a889508f20d5c463812502d202fc20885b91229201624a814f06fe0df43908804903319ac24181770972122c24e891b11da049c1a6845e901b0e7c3af84530fd619ac0a7837f06fa125c406812712021cec37c8d57100e120c902480d892e0d6c3f5866b08bf053c1bf837d08be1c340b647eb8fce0e7c48c47e7892a1f9c3f587708ebf1d7c357892f092e0e7c48c86c911d22026a6e87738e121b743f3475f8d921abc3b98497092a246c0ba881508a623b4487810705d63bc446988610bfe18dc3af47738d5e1dcc0ba86c5101d1dce335814f06fe0df4198873b0e6a1be43e787071aa6372433d915d0bfe1dcc0a193ab02da0d3447647738202050c9d588bd0ee6234a402c7710fcd200624e86af09711fbe1bf812d825a10d43ba870d1ca51fb6083842c847f12543f387750e1a0d1411f83470e451fae24a87e70eea1c340a7879f05f21c8a3f3c37f024e10d23ebc33323151f5619f861523351f4e0b0942302311eae25191de84b70d8c0df825b061e44da25dc44f09751e8e86b87dd103509d61008275031644a495c41db850a065c0ed479f86fa0dfc39a478d86c64cd23bed3050faa1f6422b90bc8d870d0405788828d5301a43e1468d89021a32348cb8d16ae) (q (ReplayFast.packedGroup 6 0x230621082da917b185c2a3866691770a1497c48b9a35e458245bc82f0db11e761ca85070f3922ce1a7834914c922be2ca8e708b8712142e148a989421a9499248a5a5ae314a0aac4a102a9225e6338d2d279627e244accaf136e4f2c612488b874e1762441cc331b3a271243fca4514d61df4539487d952a29543be8aa890f7435c3ee88799b1e450c995442182a61082102c2050465219e338820110cd1a663c5839d0582058434c4877846608c4023918e87e312441f84873826604c4011486f9d5e08b2436c34f11861e0a430c46325551a660d28eaf1dc90b9614e82e48b2b16542c1802c8c8b191431e869890bf18547ce485d87fa10f42004649868229e43ce45c1875217022a5c649057d0ad600082b48a87150c2a5802c90b70bac1768c228efb04243be4833a60a332a11ac205046917f620f85fc814b02944194857a53a0e9c42ac21b0bb2151ca644853998632ec9828c268f63145ca1091e705d615ac30087b090a30c9483e484d95521f2c553484b8b763a62340c19721d208c43408eae909316d42f541198032003c08c48458a3a0972156c15104021f4c07b82ac907f0f5c2d842758d720d0c2c687b30bbe183413a483d879e17dc23843118b723d048a7847b06220bf43138263030a50ba345c3230d1520e60e385d8906b04946434833816a008a316c323063e267223bc6a50bbe139ca0884770c5a3a52418c6a509cd20be2c98581005920b630a8e4482bf0ca40af482b89a246a2413c6610a3e199a3d8c7b10b55132e36b84ca904b1bec86948238d8a4be2410c2eb16d12076276860b0f7b1ef43bb481b8ce644ca40ac34f069a2a72260c6250ef21dda212c4c1236d0036212839a800b00140064573800a15ca265c00509951e4e00287928eef00143bb46cf800a1b3a36bc0050dad132600284c8901f0d341a58a38901b0bac64d47278bda15a411d872690173694971911e900f114c9a542f9866a0be2402c105020e312a3ffc60728291ff6015840c8ff7183c30b838a8fef0d4c09287ef820e47823f4c6b31e811f1e1768ae080cf09c403347af98ae37244f4479f93d21dd68b786fb1aae347a3b9c6c705122f9234dc6ad0d351dae9ea87828ecb395ca6d882883b715440ed86648e7b15c40f14727a7b219fa182c4a306091a7e35285df060910960098424860b1a7c31383048deb0cec0cb829d0ff90096108802507451bae14e94b08d6f153c3e1469ba29e16e4313847b043617642a385e28d0f1adc88a464f86b619b40a790d70fba4e3c39c450d86660a746ac841689bb0a7489b44c78df21f3c6b28d66898b0eac260c019084912fe180927a894f187472b447386123fc222fc2fd1fe1105e38387e11aba4eac1bec61d023e395a17cc28905e71b1c93d401b86ba3ae2004c6f90f061f3c6d39203095900160028009003504be179802c801304bc004873c825f00241be883e8013001409784910012117c3b584ab0cd60be43c1878528d6435c37d811f082e23a40938dc922ba246445c88cf0c86395a22fc009025e12441be8005029a1dcc497401b82ae006c0bd4009801204bc248837d000a055c00d876b09560bd43c286fb02f60b3496b890e882f00140ab801b15bd0dfe1a18417072a51c42838686801304bc3b5849105f22b2c1be812f123600243528df70db21c9c77c83bb1bb50df6097800506fe0df4336814d091e49e2213c6371cad0fbe32f854708da00b21c3c2a50f5d00264808009115d0dee3378df70db20cfc30a846308c216142bc850d04c60c1c2fe869b0b660612004c0052796043437e876900110bde3198629005904be00d8905025e23844108004847f02449f5412f80362414002801b025e2494336814d047e1be441a849706b60e1c6ab845f10f6248c0928287284e232211fc01b025e24943ba8834825f006c11f89230d4a04bc00d87ff122220d424a87ee85e7107c75142b18b5a0c420aac64302a908fe00d8835047e12543fd423f800a006c11f88e106fa0dfc335814d0e761be46a9834d0f9e1d0c19891e70cfa0dbc2ff82b10ad209946b288b310f612f442b423f800a19ac0a6801b06fe0df41668911106a125439a870700360b3448886b11f6e394c46441bb868202bc0b3412f9f6e232203ac4731c0901461a286a503de13740c3855d0b89002e25184890cde054435285131b0a4d1c23d82510c1a184c32784050c7e11f434d84250c96006407c803501b603941e594cc800b0fbc3f48051047e00140b9800b0cda1dac415837f06f6123c25587850ece10ac2ff866d084e04043fb876b05d6208c40d88268017236c1bf837d0cda123c93c82f309561e1486d867b05ee1b9c26384c1097e0bb417591eb0c150016028823f0cda0fbc002876b106100163f4817300a208fc002848f0cda1d9441e400580a208fc24787e907de1314080879f000a109c05893eb121100261bd837f08590016080848f0cda0dec1bf837d000a002425387830f0a1cec3ad83ed0ad222040dd8ea6800b040424780050013109c47a40058826123c3368765098e002c0048005098212ac29b878705d61bdc31287c70dd61bd403a812f02911e7e262810100a208fc247842711b513163f484c500a208fc3f4848f0cda0dec1bf837d04a249e47568df10882050c70e44c5868a1e02213c37b06fe109c255423f80a2) (ReplayFast.packedGroup 6 0x1d424784ad0f0a1e3c37d86e112360bb406080c31496285c96d87cb126d030e8e491dd14424b6c49940c1944e283c5288283032e18545488eaf25b620dc4a340758cee2a5425787850f1e1bec37092db1236252c4268a2a80e708ac9a88433095a1e0c3c2878921ae1d6c86d875904a219b41ac8df30dca16942d48833029e0fc49d5915d017e04840398075073e38141e6873510a623ec2f986250f821de420e87a107060edc28883ec814b15bc30184c080eb08ac9a8883300e6029412884ad0f06435c9d5811f06b237cc1f8824d017e1e8c372861d0b4a4a741cf83a70752093c7028075077a195c1eb94a110aa14240d49490814b01cc128822b26a212b43c190d710664eac08f835922ba1b9430e878521b612946608cdf18e645641d48b7b0e4a0a748fe92cd02f602946a48309121d01ce419825104564d44256878321ae4eac090811f06b237cc1f8824d22ba1e8c3c487590f0a1d9c03986b9049d01ce1ac83f10182030c05f86e51be616a42d28433198231cc1cf8cb5110630bc665838302120ee41db843100e613240d84883a53a0cfc30a829d23fa0af46a4819f077920ce12883591be616941159351095a1e143b386fb14d229c41cf8a670e7e29cc43f822b26a229a48ac8a1b07520a2c252929d118a027c0bd82c511ee020a39fca6b07061cfc52289c70212476c2ff84308e7f47248ee948884a308ac9a884ad0f0a436c53a8cc506ae0fc405f825119c645645bf8ce10f3a30cc9828cce84a30e7c65c8cc519c21ae44858ccf11060e0c128908c849f417483b82911a9108ae127883309220d34115873f095a1e0c3c290d721b605b408f87ad05da2ad45858325284219ec13285690bfe24a45e48755176d24a61768ab522b224a481a87550d5a2efa494c929168212f45624ab597a61d545e04923971e2c7425e8c448e7f08ac1278833267e1244256878f069a0bb43c190d70f5a05b408f862f28ba053c49183650eaa318c3358b0b064a08f439f8959852e0b7a491c4ad0f1e1b843c289591026248c60f46ed817e1bb2419c833267e2a1a523c2eb14b520ce419933f147920ce127822b267e20ca480c3250f0a436ca10867b05da0bac2b485ff1486392c500471b86961c6a419c34b10662a9438d8a26906720cc55284af22a644ba419c265154a283c19284af0f0a436ca10867b05da15a42ff84bd14a108ae41984a5045520ce25286a5148e11ec2df85c502f515ee1758a60849f12841278a31092212b43c190d722ba2f148f285b917bd117608f8754849f15ec127921712020d5c24884ad0f061e1486b90db02da047c3aa885308ba337c8ac8b7a88bb047c1cf8755092212b43c290db0ece1d6c90b88fb08ba1c964198c2e88bb1d541b286431862333439281090706270c2168341015e11741f6856923fa0b7c6a4830f050608ca480d21714e1093e2bd8ab5120202fc56e824f0b720a2c376c6ed2046145256ec491095a1e0c86b8ab70f0a436c8ae8adb98ea1d345b24ab7a2ba31aa55ad33f14e12ace07680af02f529e624884ad0f0a1bec3c190d71de64b5c04b82f107e205b409080048af722a42528a79045716e435382b11e82453c11582fd0af605ea53cca71049f31cc092824e948f1a940f749c7927637245224959923625623ced29d073e0e9c3ce46ed9f6241d4120902320b515d61758c1e85870b0c2b48e348a1314244e3848f095a1e1437d857512da45644dc45758aea1bb465d45099986338c4e18ccd16fa123c28449c99f6641741209076938f27142ba8cce8f3b1e7442a49b185d62f2a4b8c2eb136925661758b6c925f1634145892d8d7217a2495c309106d1c6e133871a92530bb41758bb0924f0cec412492585d6204a491c33b06960c8c8ab82eb04ca2094653492184ca209248fc2eb130112a648f828b0f6616348e4915b0bfe12a43c286fb0ece2484452c323114924864f289a513a60424a0048a59b92229248fc9f712b234aa48dc34b123524766db92db168d246e133938292331c7c96d8b9a922f4b6c6e48bb8922b4b6c69546ed8dda36dc96b8b7492272ecc8e48b428a1302642844911820e30a2487c28321d1243606685b092171b6494e8d690b0a24261c5902a920f026c1194905853e240e94e8617005924061f8945d28bd23fe2d8803491fb067c1c541a7a33a069a47dccaf196e1df461248f984864172412d0db10491f5e6a488ac8c8b0cd414e87d72186463c0998645259923de01e803b1dce48b2412d297104902960528161265d08be8928d71045d23d62a4802c8b9b157428e85cf0b991056338841491e713e49e748f189424792477ca8b257e3232476c41f056523ae59e8d5912c923a624f844d074e18f42ec48e7883e239a1e1c3c1078652e2472c8e51a150f1609883c491cf18f423648e598921df468e48e38aba0ef2274c32b134109c61388201066a4a6c27448e1899a49a227fc4ff0aad237e0a9912091bb411411848db8abe381246cc1971d5e43a2465c4af0f06435c465849122ba2ec45e5877d17a5232e4658a3691af291c53b877d14fd13968c884e491ab4b8c88e48d3823e109a468c2330a0a08b2102d1cf0b9a165410248cf839604cc8fe48cd873e00aa465ca3f0efa28b2464c79d10ad231e3c286fb1382332c6ab8cde836f06dc25548c58bd617a4461c53f0435)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x99c17687851726312486d84a88d331d04449445d824601cc22e933f150e04d4176946b023e1d54622465782863a2a115c55107ad01d61158074856f0bac1768c1683bf1ae40ef407387b201ca0d3d1cf034d0ad615b82b48c93128c34f463f8d8a201a2e2c34d116509d68e4827486231a9c18843bf877e1db21bdc6a506f515ce35687ec870f18ac1c344eb8a76211a06ac36301a907b61b184ea809f07b4027451189da15ca062c30b018913260c385c480eb01cc09180750a122fd468d8a87257e0e8c73d944f28d6322c2d2831f017e047c4418c44826b0bac6454075894a1a9403a813488bb0d2c1a68a3480e701cc091839f08ba18fc3248413267e180c21984c914662fb45f385c121b60e8c3d885368993104c449878f0dc2246c2648a1d21ce39ea264c89305da1e1486d83a30b4e16a429b84330992144473d832518760b1458a451191ae0b1428844c991261e141d185a521c239ec26488d68c934cfc2098d0317de1c6c5c5933f1192181231fc12300e60e7c22e933f0c06104c35c81df0c0a0bb45da83a3112616943c786e105da246c4978b548c0b0bb461e445d8826180453e8beb0c0a33fc192845d1cf6340222ec41305d631fc176946b08ba30e2302cbeb0c0a3404a2792bf28d639ec1d180bf18fe047c18f85a5110630e2302c8a905d631fa301c34b069e0d34520460186960d3451e45f3864a0c8c4ed450986960d3c5fc43d7864a17cc6a141238246127c3008bd9198629a41ab8cc1267e33141d185c10f524afc2d286fb21b602fc63583a908220e9c28483d507ae26e4429833d0b62240c97e460180e60e7c0918413196e32d453385c121b606443a689b716e623ec32488568b8312448b745099aae32ea265c0cd00450ee6539829ba57e31d2128c10523c1048e091822b84a2498a0efd29d0db20e9c0c241a1817e242a091c0731982104c1cf8cb4814b36dc5bf40758c2618fa039c22b00e601d405281230342077c89a94bd0a2e1244256878321ae45743c290db08660a6c5fb889117e250848f3855b0c0a17c42b98ac6853744d4a5e85170cda0d3424884ad0f06435c0b6812105da45743c290db029e10cc1dc83252842479c2b5856f0be218943e0829b0f26060439c43b9869a1244256878321ae05b43c4875917fa05141cf871517d90ede98785c083bf124425682ed0f06435c8ae878521b62fe45ea8bc318220a748ac91e7169e17fc6e18ad4834328d45208a3f091e12b48ac8785142a436c057942105da15a451681a113f9048e0918491069a12b43c1878521ae1bec86d816d05da030c4c8898712fe247c8ac91e7053a259c2ff8dc3129d048e51a8a41147e24d4247915910a20bb42568a1504ca28b41f68784814b01d4039822b014a498c1768123176e0d3424884ad05da1e0c86b816d0f121d641cf8bb9176a0e0c0a283b882470d3424884ad0f06435c0b6945d023e457405f91dd181e52f42d2888317a1029603a8073045628d4520848f095a1e1437d82ed145a029449a91dd147902961768a2d123a0bac517882d13f901d6039822b08662f8c9a88bd9111228c41ad8df30dca12b428b87830f0a435c37d90db22ba05b45e28123024201d45f080931306077c5d9832b0cfa19ec2b580a483bf2f648ac8b43053a42e4921839d10ae2f7a049d0ed0be2369c6b38097012615ac2b784ca80eb01cc115935117b212b43c286fb17be2f6c03a8251130501d66db93cb122501ce039834b00ea077c24794bd226a12b42d385a90c3a1e0c3c4878f21ae1d64370891b05da0edc3d1915d02da2144590811f028a14243008c47073e314438a8c3a8c03123c256878f0dc2214448d879d17222afc148839f17322e24a5093fc8a13204c5d589f51672318c9668197050624aa1dbc48f095a0bb43c290db297a16941db850914a627fc50b94210aa20a2ca454509891e12b43c290db226a10cc28485110aa20b14514832510a217ce13280248a23281c5088a09102e50848f382eb0c0215bc2604509891e12b43c290db297a1694264946d145227ec83e94210aa20994a4544c9a1b60a2c1f6893112921544a45942087db0cec37d92db104a2a4a1dbcaa514a2289c507942123ce065c1418f1483bf01d4039834b04560edc1f6849128ba12b405f87830f0a1e3c86b86fb21b61b848ae816d12360bb408f80c3083a13246338ae916c6308ca108285015e47f42b480ed03be08c2264d29d09522dc45d78ac10c6e0a44a1091e70aa24b342b485ff0bce23f414f44a9858a2cf4a1091e710ae15a42ff8e750d3110764fc896512fa26d44d291e7032e0a7419d92b687db2aa4545871b1456498c43e82c514250ede1a58aa7092212b43c187850f1e435c37d90db0dc205b448d80c313ee2eb41768c65015e350459d9421036315a40d040c38286433203ac073069608ac25280750922517425680bf0f061e2486b875922ba05b4176811f01861e8c5908145036205ec128c3a7030d06c640981b1188a0e7c6278715187106c60d894bc818701cc1158075092212b43c786e105da246c3c286fb01861ae41288c4916c61f2c2544251923647248ee8b93123225f2061c073045601d424884ad0f06435c3c786e105da246c8ae87850df6245463280c101862eb20d8c5a51105030e30a8881253a0e9c41740c192ca25f441689b480eb) (ReplayFast.packedGroup 6 0x1cc03a851500e61b1c27445158d8e0d6414983a30b4a17ac2a88a0689d30a4c08dc359091e51641d184ab017e1e0c08d80f320450fc61f892bf17910fc6363829301e636c40b986f901272edc6e4898680eb13a403983f10126104c03a851525ca0e7c5408d0309221b6c3a645a9892212aa28ac07307e2024c209807509520e7c53f851528ea170228ac17313a112a6197857104210fc6049841309520fc41cf8bea87e312a4049841300e60fc4972839f17dd0fc62548093082601d428a83f1073e2fb228ac39f14650fc6039835b07e112a625484e98126104c03a807309d20e7c67f44e9882613a41cf8a7c89d3104c2e0819102e60e7c4e744a98126104c03a8073059a12a4274839f1a0513a60b982cd09d228ac4be8491036e2e6a274c2cd08260be41cf86a6895301cc03a809308260a4c254851502e613a228ac39f171113a636382f9073e32044e88a7f024a170486a86fb0b4a3724462929d187512a61ac807307e305cc039809306fb123c3638293082612ac1d187830f0a169486b81911bae25bc49e82f9241226a2169caa90e9a28aa124cc110e9a2d3a049c39f00e601d40498249059a303c0398075012609240b9837c849309243c284ae8493092414981730df624d451f8db709522854199882484930b3424884ad0f061e1486b90db049230443a6915d169e0be45ea42498d8e0a4c24884ad0f0603cc86b8785108e232c1998be5060e35640b99209130103ce1ae927b05fe3fc2049c0730c8a024c07982cd154d03ce03980f30126191425782cd00ea05cc3c286fb04920a1c28a424986662a943b68825128d03ce049864500ea2142049c64509d201cc1668075012605cc19984af0f0a1bec07988171b6e20cc3c98287175903ce19980f3050e1e82079c4af0f0a4afc3d08ca7104a204a049c1730126205c95f878881270d5c1f8948f00ae053c257878521b61bec6b183a3049216a40c182d301e6329c04988128c8b13a4257878500e60b3403a86c705261914372833317ca0c1c1a381730d3e2aa46ac894a8dcb05cc166879d05261b1c372464586ae0fc405f807305261b1c2749023139113a625787850df601cc166807506ba18dc392864509d221445f2828702e61452274c073291e13a408f828d1a9247f2322c07300ea18dc39284af0f0a1bec01587c110a20ddc31b835d259a04c4099829d06660b340b985152172175404d88dd03461912428caa514a21df454847c180e60ddc274c07306ba18dca47811f05be0a5c8fe8e5706ae0fc4257814f00ea1c943c286fb059a05cc124889705be0a8c18782ff095e1e1486d874d175a3524037809b261e3822124c4af0f0619b41d182490e7213a46318d9d13e913a619884e88e4b0d74257878521b61b1c14982f91b6205cc1bc82ff05be047ca4787c10e9a1c92426c293066a4c82423d2bf17a520ce95f8caa8f27205c37d8825257e1e4a40bd2bf1369201e16f82e1061e0a8c15281c7038a086c48345158eda1de2284c5090a2a3e8c1218f9e8fdb14a476c47d7955a1d3457347c194a636744a44725942e367449946ffa95228522a0c9811b6e2d020efc6c10672185436c91c917ca0c1c9b741238c2a198203ac07300ea0e7c09181df08261b0419c829324f61504353ca81257e320a2a0c2930d820ce486386e7074618742d285eb0bd214fc0c2860d0bfa0c1c1bc41df80e601d409181730a82077a2d7c779239229522a0c6ff02e60ce4360829324f6150485986a70b5e16d42ef87b30c1a00b237fc3390d820a4c93d86e586b21a7e1d185418a8241dc1d48243223241720efc2930d821a7c19c86c1052649ec257878321ae077c08b8fe50dca041c084897e8a8316942f583a920ee15045a288f8895324d46ce8a2c80eb01cc1cf812300ea104c2548cef17d605cc24784ab1ac60d6453e89cf0f0a187495f946b020e1bec63f811f1c5a395c61c407580e60e7c09183390d7a05cc03a87250d4e0a1c553927b257e32a2353c4af0f0a1bec3c190d70ef212441ab92bf02da047c3c98637284e0a34334cd4905c101d60b986a706b212bc3c18075050e0a343b687d70f4101d635e833924f61e841bf807506721af493d84af0f0619a454889471b3a1bfc5288091141e185446c46698f464afc33490708f4312bc3c286fb0eda4afc3d346a782e612bc3c187a1050e0a343b686a70f630d6c3eb47a18f4212bc3c190d70d7a0ce493d86e50d4e0dfc1c1908c8f431e8451946a7895e1e1437d878321ae1db49d58d8f257e048435389808f4f204c6db8b6c8d4f36dc3538863012e00123d0cbe7130a223453c479d9296367452a4793936a36dc5b847899b3a308a254c4131a010df625787830fba435c4c78a3d095236749d58d5d06fa2efa3bcca2b1b6e252a3b6c48f095a1e1437d8759944e36dc4a34725948222744c98a7917fd1c5683f824504863ed46ec90628dcb28dc9048bca8d4f259c7798b468d3f18944c98db11b3a2f0a312cbd5257e2902284d07520b609047d844a9947a117695f8bd082470b34039407598fe4afc53e4073a4c601d4091807308ba1424254843311260e8c37387850f1e145c86d86e105da1a7c6a191e728420bac27685f10ab618943e087a70f2647dc13388908d3f2fdc623891b1a322e441628b1e895334745fc8d1b15160c9424891a50956)) (q (ReplayFast.packedGroup 6 0x12441a684ab0cae51aa46bd2bf18d5232e3c286fb25b60bac64244ad823e4aba061c0c3095923260c89262916f1af46b4419180e605541668191151605cc16689dd092209f425584910f061e1486b86fb22ba37246468c49284e0ccc14e8d591a3906460aa8191150e123c039827d0322055493e835f21ae500c8ae830f1fe2322a459ca1f1c462a0a25fc6c704fe0d7c9a084bf0385064603986c703861b1c039827f284e0be40c8489d982e37244d54897927e3724524465d8896110432e427b84f644a2165c2cb0e651cee20c873a833b06740fd4891a6b636da446cb6725b625aa0e1c2810385215e04080ec876f0bac4b542d586c6462a0e1c5bd1c620ab20c8c281093e16f498d85eb0bd20f542a385a082ab01cc1db8155267a0b520aac19102aa215c0e1883291130d04057827321de12bc2cc4847832e2842419c2eb015112be1a08201015e23421d2c201106d070e3c290db032205541db885700e60a0442582ed01a616f4156839f03ba15440e187bf030e15a4a108aa914a629fc24782c508260bac50c915914c506461db819114e20e940c8807310964d4425543a582aa06441db885700e629c452b83a514e647741748a44874b212c53a93510f061f7452b83550d261694140878521b61d3450d8341015e43bc2b4867d0656291416282ad8502034c9ce4155876e01cc1568155267a211c255415582aa0b562578413112620ca156c3a50f0a436c1db885700e618dc16a8489055a16dc1768a510c2a0a74441c0d5277516de14085b685ab18dc16a874d05da294c428c0d514210b5631b81511106289c16a885091071cfc43ec2ed142e218e06a89fa8e7f0a041b181510682080405790ef11a2206c10d818b22210e961db8857032201cc3c290db0ece1bec538875b030e0e9439f8a668eb70544539874d14360b5443f43b7892212ac3ad83b70922215c3c190d722ba02a23adc49109561d6c1db80730f06435c86582ed023e18dc99b92af15c91d6e0398191076e18dc1c48b048bc309e40df808127c50ab61a2866f06c60544057827321c60ab401a43b790ae06440398281076e16dc43184910956212c24887830f0a435c86d915d0bc232ac3a6942111062dc22f0c78321ae12448ae87850eb61f7499585a509220d3486b816f017e0a041cf939d1c0a15441e687bf07ae15a46408c9508261782431c4910c6e12ac1a684910f061e1486b90db219605bc176811f017e4cdc95788630fad0ede14083b70b6f061c35c85b70a7e17aa1dbc4910956212c14084910f061e1486b90db22ba21f463b8adb18ea4eac10080af0d86047c2b4867d0656304c74483b690fb1e1486d878310960a040a8887d05aa4f54671874d16fd21f63c290db109621f46718c330e9a0cac5bf867d110715a4361487d8f060a049ea486386c60a040a88341040202bc361881b11a2097a42bc19124c512b613a8785095a0bac4808a62895b1bec539893b21b2271a061c49104021e0c3c290d70df6436c8ae885721960bb40618995095a26cc18383250cf617fc6e1895290af080463b8c75134e500c17e90f68e4b1bec4e28ce31b9243dc19d8c32814b02944e246e581a64d3a0c8c173032114566e48db716c10646166819100e609f41af85150dca215c55486bd284e2f94392485784fa1b941af8863091e09f41af8aa50d7a2f9425587850df61e266e48a508dcb0b343c4835f1a821af4a138be50dc91e261af87891bf227d23c4c35f1bf212441af878921ae500c8ae830f1fe2329a3c4c6f91b9236dc631806717551456166819100e609f4363878910fa215c2478aa901a616f428a9427273921f61af88639bf2252242bc1af04fa0d7c6fc8a5310ab4d6c6e4478980e6064413e835f0f1237e43c992bf13651e2624886c7035e0b3413e8855040212ac3c294750f1121561af934090a709f43b54833873e2a023cecdc91b6e285a0c8c19100e609f43ce8947059a1244419885321ae457440993d513ed214e3e7874d12f120ce166835f040227dc248940324f91e7613e879d059a20cc423c48f154d20ce13e879d0f8306dc548479d86620894166835f09221e745d68009280607f41878ff116d9002619880088f3b12440db82cd27a634aa3b6c12506a609420c8c073035e09f40c8876d0f3a24dc3d0c77d12811e7636382cd092212ac3c1878521ae436c8ae874d12d603cc4be44ada1ae500c8ae89b4832306bc112876d0322285c3be8a208323089436381af059a09f42488789095a06442e0479384fa0d7c179830126811e263c1878521ae1bec8ae8dc916c603cc5a8476d86be08049a045418f061e1486b86fb22ba1502319d29d0c2a22dc31985210cbd1c9652a82e914c91b9663282e919511a9e1c585e8843f36dc04c821e80eb114403a469f820a047c8f0464593360ba44d5417f86ba18dc0bf42d788260b5a091c123022e3faa28ac2930aa217b42f588a10b0a0bdc1c5860d0cbd13a630a929d1c42077c0c285510c66197a0bfd3e905e501d631b8e0680e701d4039817f17e901ce03982cd09d205fc03a8d1a89d305fc03a8a8702fe01d40398359091e05cc4ec84ab0dce4afca4787850c3a322c08f86fb1cae0fc66e48c4482ff01d403992e502fe2fe41f88a3482ff01cc972829300ea13a454583570d8e2a2c477946b06ba49ec31b817e89d3) (q (ReplayFast.packedGroup 6 0x436c19291e70cfa17fc2b48dc329b224c22f2c5e50e2a0bac1628af08e2b123c1758c9d135a06dc64745e58bca0a2c38a846988d21cfe3c288928e2b1cfc1628acc8c5b183c41c45e591261e141458469058a0d3c59783251cf6282a234d0db0df60a7419d8469032e0af415d85ff0202479c86689ea88d30cec597882512b909d6061807308d20bb43168275098e294213ac8930f0a1bec1a783a3098e129435c82750bca061c29f86f30642285a379c34f0746169429b861d091e12948aa82650cca1b3e6eb84548bcb224c3c286fb098e17946db89368bcb25a43768b5884eb1ae42d2858d051609d43e5915b0bca11542a88715122e25fa316c2ed18ae224c3c2878f0df61b8431687cb16b6246c2db8bba8c5b18b44ce92d7189511a6061836b00e6129417684690d96318c44982ed0f0a436c29b861d094a0c9433d85ff0cc2197c572855508a911a606180730de6224c176878521b6131c23487d714a615442b5c34f07ad11a606180730de60bb4263846914a602bc145834f0746169419282110ad208c43c585e70bd2196c1f5446991260bb43c2846913461bb462844698516224c176878521b60d3c1d185a50e8214dc310861f091e19b419282110cf615a42b5856f0f5e1b3c3dc860b036e11a44a847af8302060c6dc87f08de71bcc3adc2ed18ad1bce1a787c705da15441eb8c5885eb10b417a86f28e4b0fa479346ed8ece1bec20d81071de64d941f0842c849f2d246db898a8187030c12786ed02e63382376c6ed018601cc53884c719a51bb60b9824e8d871d34602437d8e9a2e7a127c0c3049e0df467044a9832e23646bb82c086fb01cc4fb94e109561e1437d8dc91b6e12a41be462584fa509a254cc6500ce2eb21becd37154e0644607424f818601cc252817b091e093c26384ab0f061f746a38a61098e251c24784ab0f0a1bec2638dc90df61d645288335050e2094a138aa4849f048c127848f1532214c255424f9532093c60142f1a6560a5c9e2424f891e12aca478d630f0a047c30e86fb1cae1eba004cc9b22ba435c69a800913d1048e64d92bf1531030e03980c3024605cc9ae824f09561e0c3c287dd21b605cc178837d16fe1d342db8ce286fb05cc2638d4714ae16dc3ad42f182e61cfc13a86c3077215a433e82f11596538a127c17319ae29b40b9824f16ee05cc2db84a919a9093e39f92bf18dd048e061807302e64d741be8123098e12ac518878506b2358c3b390db0746187431185a514ae093c50d874d14e6476c8ee85ff0b5f2914a0d8a6a849f0a2c1a080af049e0b1414e92430b5e034406680df2922027c30788c48b5f40ac0768d4902ce365c170424f8f9621fa091ca6d02462ddc5ee835b09560e8ca2c8785049a091486d874d19aa1ae40c3824f0742104c6584123a57e048c637451181a20e2603c80ec82471f2c66a80af05160d6c5ee84ab28b21e0c05f80ed00c63c5c012832b185622b416292b282371d3450c40c380e6046c06184bf0a21030e25f80c302461dfc3c1878521ae1beca448e1b0149048e9ae889116ed030e140827502461dfc3c1878501861bb4881872482474d7466b8a6d19aa002486b9103241231ba08dc07302465384288811b071220fc25587830fba205c2638d47127114464e289bd098e24ea1c4d4e1023612ac3c187850fba436c1c48d47098e252449c874d05f224ca263c35b1595046e3638293128627b408d898a824701cc0914249836e331a091d4e10492048c1be883f0ed61dfc3c286250df606446e485ae86fb29d45f1819119ad048e1be81230efe1e0c3c290d70fba1bec70d8d471b9236dc52191c91431048e1be84a502f61ae42528293098e28e45468359020e0e8c37385a50c3a375c22a8122898f12ac3c1878521ae1bec9048dc91b6e306c8e48b6886fb129441f817a849353841be8249098e1dfc3c286250df6436c0c88dc915520b4c53a88c914a9131ea708c9f1a72144454e4249898e1dfc3c286fb21b61bb46e48acb03220d1c5f18bc30ee60922263ccd705f2131a1bec37d0efe1e0c3c290d70fba1bec70d8d471b9236dc3768a631486286452b88c986761dcc3cec3071ab11bb637d8db70dda29cc50d88cf138d1bb614986c705f236c43ce437d91920df45368cd518de4a1c004437d852612ac3c286fb1b9236dc1be86ed14450df6255878321ae45741be8bcc8ddb0cd454d882514990df61ac83a30b4a12ac3c190d705264574a2c8c9d06fa1bb2464c8c90955239633282df05ba154429f8ed891931e0c3c286fb1b9236dc4648cd516ee30ac467c28b124d232614986c705f203cc511483f85261b0419c927a902f205c4a5476b993e4afc54e4511a2ba435c00444c79a7208945d14389932606444a541a9904a1e120c8c357159505563a184c7270501ce039933d02aa23240c88073035220cc0988637071221a20d4c1a900e605540c888c9056e4a74069849f0b7a0ef420882ad075220fc8c342b58be2144456341a980e60a040aa8191119216dc09888e505da1daa098c63706c6054419e81ed053a4a7495788cf0b9200b409884d926f606a401182bd040e0ad23b5c48f149212b63b584aa863f0c8418f8b56832306440aa8a6900e605540c888c9092212b49a98ab6895b330431b884b0b6e3314661835b19761df4a3584ad184d23be46584aa8caf) (ReplayFast.packedGroup 6 0xaee15d92bf14e112a609e926305af0a1c012836106760de43588024834b4b94012413d81860094039813d034a4c0c20e82e905772f140c88a56834b31bc95f8a6c827b04f40b980c300e600940d292e503a209d624684ab0f0a1bec13a41d1832211720d2c173034a0d8432441a5a5ca002654c84910011030e0128671094a030c0d2806721c605440bd41a581860b5c134802506ca19c419d829d02a20c6c10181a50eaa14cc15d8ed903a216c20d2c269015e0d94338833b053a054418d82032186069414a92cd22623b640e885290b623b1c35142d78952030c012807305ae00943ea921b091a231c25545a7832229c2155cbe1032229ca061c0c3027b4c0c01240c3804a01cc06181730b4e18c4057813d0d4a1224418803522720464294943a827b02bc318834106ca0bd414586ad027a059c43f811915960aac8cf88068b4f05cc16b40c3818612a424684ab0f0a1bec4e3841d032237244c144a981820092061c02500e6030a20eca4503222eca17aca7103222f7a16bc63106ca1eac66942d3829a106c96b8ef3020e0bd213ac789128d030e060869b19a5030619a82870d6249ea012c025018601cc06085c50ed62b2c127c2eb14c903060608025018601cc13a824f083a0b5c24684ab0f061e1486b90db29ba0a740a88363067a1724169848909b216dc89d93ad27750b5e14e8815153a2cc46a685e1023e0b5c67c441d84ea107424684ab0f061e3c86b86e129ba11a220ecba3180e1c6c69c91dd1a6d093e03980c3004a107412744699456246c520427584ea1234255878321ae537425484688adf0a740cb82bb26fe370a254c269142511a613a841d891a12ac3c190d729ba0bb452a427585da316c5988269815e0a0c0cb90e91dce080c2d88077038a4bfa060c073018600940608275091a12ac3c1878521ae1beca6e87788183030442d8269091a25c425587850df60c8c96b841d08d20d2464b4469864612ac3c286fb22aa0bac132861509522be220ec32309561e1419d841d069217e4655827321ed1076255878522aa0bac13287af195509a61758c9e818309a413a848d053a0b1c107841d018212ac3c286fb0e291076255878521b60aa4107841d09561e1437d833b219a040415d819711d509d64f68657153909a6127848d09561e1437d82ed114a2692127c2ed18b50096061824f11261e1486d85370c46131c234827500e609a4012856f0e9a02a48ee8a628adf14dc31184c71431009613a8073018611a41278269067a0544449878f0dc21e1486d85370c3a131c14e802512361d342b7848923ba28f41b180d50b9213649dd456f90a228fa012c27500e6030c234824f04d214dc30e84c70ade00945a580d51579009629b861d10fa224c3c786e1004915be449878f0dc208e45138025a3ba28a41a7832526ae0994a288551004909a6449878521b61bec29b86230c3a09a42b78db70e9a1e9c4a989b30aa2185475e456f91261e1437d888c84d3224c3c786e10f0a1bec29b861d04d215bc48d8db7131e03544b0456f91261e144bc86ed172d09a6449878f0dc21e1486d86fb069e0e8c2d285370c3a1294134891b270636dc3a682650ade185435c86cf0cc115be4c880d512c509a614e85370c3a12942d3862d11261e3c370834f0a6e187426382a928da0dbc134872f0f7621f4a3688930f0a436c29b861f169a259c8f3867d0dda15bc30545a7853a14dc30e84a50b4e18b619f86150d724ed415e86610cbe3adc22a45a791261e1429b86210c3e0aa4a3685a712f61bb45cc45a7869e0e8c2d3848f07ae18b42a881b7129918b6449878521b60d3c8f3867d07ae15bc2a8860b10821ef22f2c6d50eed093e2348275018601cc127880d0bca18b4247882112360bac57891dd179a32748ac841318f6020404f81c28bcb208417589ad1b6e1bec39f424f84ea030c039824f0f7218b413a80c300e60a7434c8c030a6e179430e848901aa18549dd47b98c5a093c3dc91dd0bcb224c3c290db0a6e18742f286c38d862d223dcc24f1236288c1a78e7b064a47745d0469992362e7a127c6990a6e224c30e87850df6093c06a895d1b6e2ae234cc48f217e1a6238ad0cd02021e6a34cc91b12ea195c51145e581aa2cbc3a68ab888d309d4061807308d2179434c85370c46224c3c291c90df62bd440982830c2a12a234cd1c910191796234827500e6179426391c9105a283a2f2d1c9105a2cb2234c275018601cc2f28469101a14dc44986230f1e1b8434c80a90f711a66132828326ae2bda234c275053a030c2f2833b00e611a426388930f0a1e3c3b386e10e2a02bc34c90b9108e237415e82bb050617fc080934916511c5638a84c715491c56449878f0dc21e1486d832526ae08448f382650ad217fca6c84bd12c111a63168469015e34d434cc8930f0a436c29b861d26ae099438a462d8d321d22234c46904ca0a0c9ab8b2e8bcb09d406180730bca18b429b8623098e0a2c3dc88930f0a436c3e382c515ed1f1e057828b23ce17fc46c8a008f73224c3c285370c461ebc4d986ed19291ebe86d832523ce19f42ff8569097a53644a9462d8bca224c3c290db0a6e1874263828b0c5a02bc38a82c514211c5619d832523ce19f42ff856925fa1bbc119887706121ba403592cc8c5b0a7438a90b914223c3c3168dc28e2b0a2c14e88930f0a)))) (q (q (ReplayFast.packedGroup 6 0x14cc0358137233e1bbc9bd860f09bd09fe00484e3066e01cc00480f3012616a427185af04fe1dfc3c287670f06435c24494dd07e211dc20e45af959203ca271c5a90126138c07945a980e6002404985a902e61dfc3c190d70b5e171c5248dc71505171e3bf878321ae03cc0048e5d07e116a60b9827f8b5232f20c3c105020e30fa049c093030e1f540794187812603cc0048073030e275449f899b05da26e43558191222a261a0c3c00900e6171c0c3877f0f061e1486b86fb1b9209fa0c3c1871979171e75980f28b6f4b9407940938126498a0efc6ad03bd16be54494dd19850fc6a6e819117b109fe61394dd112d061e32b8a84812701cc00480f3030e024c14e83330efe1e1413f8d5913b224fc35a93c70322261a13fcd1915121ad49e3819117ed024e039800901e6061c3bf87850df61e0c86b88970322373404980bf03a20fc42d741d184fe07422d7c9d90d6a4c720c3cd1113aa2a1424885b681e700240c380f31a350fb61aa86230dcd0c7e18f8cbc866f16bc534431f85d6321a0c3c00901e6061c00480f300e6343a0c3c4c7150d03ce0398009030e344c3bf878321ae03cc2f08cc481e705cc079418781e60cdc8ee83ed00121ae40c387cb0a7e0c7c03986f2866f002403983370b8e344c3bf878321ae1786a6e8a8a8b8f0cdc1a7800900e6171c2638a890456281a2e3c34f091e3444542832505d6321c25591a51cf61e0c13293d517e516be1768a488b530bb46204337801216a466286c701e60cdc03980091a262a2c0c893c717f116a61f680f286db1dfc3c1876f1ac61874966811f06d90fb6004807307da131c0b98a6887db05cc65e40f381e6002403983ed0b5227544ee85370c4626ac17686b91336472405a45a980e6002407983ed0b521dfc3c286fb219a04046e492db187e1e6c46545a99a26123c1768c410d72472405a88ee87db0fb42d489d487db195c2e38a8b0be61dfc3c286fb1b924b6c86d848d069e14dc8aa83a30c3e188413285e10cae2a241f685af143d17864538c47042219ec2ad881c8b8f344c688848f0b6f06dc68245af869e123c8aa889304221e1437d8d648a83150437c40f381e600242e3877f0b521e0c3c290d70df637242d791c90b6e22ca2e3c77f0b521e0c3c290d70fba1bec6e485af0b6e29a45458a89066606ac6a38a5a8b6f1dfc3c190d71c36064466281af17f116be44b8e1b189116a64ee84c7127d03ce03994e10012344c4ea8cbd00e6002454280f31a2220fc95f8c8681e71b1c14980f3188200941998be5190e0c1c76e861a81e70d6c6e481050df2478407988348237046c77983e707ba1d8a2a0c76f21c9046e37c811b0df914561748c6e882744545f043dba27214cc3f68754878709f45f243b986c20a1c5f2421f8ae20cbc10f437d8b62059a17ac129024e295a16bc4910ed9077e14e83650c623b441e3845511c907464328796834b04a431190e4829b188c296411b8ed2046a091c551052217ac2f688a10b0a062432f860d048e4f7208dc14d07b502d619f86150db20a742c2857926de062429e405f907e0a4c0d7861503be154433383c308a900961498db0801301cc012800903a2046c02f87450e92436c3a0877f06fa1d243a0877f016a1a947db8122816b1dfc2d48a9a80bf01cc0128009016a074408d82d70efe1e0c3c290d721b6537402f938903490b5e0ab86991806397449241a585da294208dc6ad1e820c447308fb7068e046c3a187450e92435c86d87410efe1b0c16b871b03490b5e51187ad16d1046e17a877f15961e1486d82d705d6046a17ac275064a0bac1b78b6904ce2f3216bca2912361bfa13acba1123630120e8c0b500120094039869b04ea1a6c17682eb03a109d624684ab0f06435ca6e815705da24945288269141d07460ab881318ae09a459641a595364afc64e40b5816a0022061c2ed18b102d61b592628067195c4f540118022003c05a88fe8013009406180332712002493140c3801200cc06180250ce201cc931833d034a1234255878521b60ee41b2829d0eaa18c42998ed700d6467c09b939501aa0aac38c874d1e3a2dea0d2ca6d16ee3354248874d22b21f3c2098cd321ae32c48ae8ed118dd002601980c3001205cc01281a5091a12ac3c286fb06c21ac45f2827d0eb23edc0e8400980660094004807325ca1f540914009804a01cc0b992e51d660022019c025018600cc0b98275091a12ac3c2876705ae0bd420ec0730d4a36149a385ff0c2616742ae9139027216bc5658127068e406c326869c85eb0b5c13a848d09561e1486d80c3006605cc01282f51cba0ee61dc8adb0e9a4afc50d42d7804a0c4413a848d09561e1486d80c3006605cc01285b91cc23c7420e82e915b509d6061803302e600940398a6d16ee09d466a831119a50aee0698279037e4d0a13ac4910e9a1f3c66990d722ba486c6374033894a05ec061802500e64b9415d848d095600cc3558275222a3edc16b84af8322251a254c28d1abd0b5e2a0893485a70a3493d4275891a12ac3c287670df61e0c6db82d31b922d62019c073004a4b9415d848d09561e1486d86fb04ea064401993db131d00ce28a8dc90066359a15dc4a327c2048a09ec805133a04244ef40c3818604f416b84a900e602bc0a880250d36334c9c482bb04020d9c13984af111243a42e384d51cf9) (ReplayFast.packedGroup 6 0xa7a2efc41b2449171e37d85c31a5a388c5d745c3836e34aa1ebc3d70aa22b0a032c0b30b1e529403245bf869e06844c883d70aa2253a2d9c19700c9080e101923e8b5f22bc01645258522067c9b644e98f0a24848aa44df879a100205dc58f017511ce059858f10d601921bbc48701621fe441584de80a30ddc0288cd905da014462e4461890e0f8a1bfc4870be50146148805086f7431420e437785260dda0e4d3b31ea10716036813680fb01f403c802280a3187c581401180a2017c008414d815639b2008c05100220a1c1bd81c506fe07248e4863307722f941a38ca1141a2cdc592814d165507261438343032e0de485d909d0612184487481c9105d0dfe35e80108393039495892fe80230dec00891ee81eb1494016401180a207141bf817b0506065c057803500224d1c6c2810f106e160407a918f00ee07221bfc37f02f507260e492fe86ff01440e28283015e1a021bdc051038a20b48e48b32838b01440e282870d7a177c31d858d0b65044e00781128623034c269825c838b01440e2858d05161ae43e5915b022e0dfc1888c2d197e332465993d107063f7a188c1c500a21ae43d985ff0b1a0a2c8ad87cb05da267c6218c4d186e4b6c08383830b5e1bf20e2c5c719b103be01680ef2871017e059871080a30144188805f034312142c5913a8307435c23988ad1b1e071405f8619247e008a0b4cfa502f5017e188805102d21b0402f416982d20c440288b79016a16fa0b4c31100a21ae40b4805f852613a402f416980a20c4405a81690b8632fa0b4c169030606841bd82eb19910dee04c832d0306041c0ac86f90ede069402886b906221b642c285790c2a0dec94e82f7030a14fc32f437b85d633420d2c493034906860c180510622477417589be8307014435c83111ad2119423086d90ad2477405a8c71135e078c98d8bce82d30144188837b23ba345c69389f301320cb408381590df2435c1bd91dd13e602d465286b91546506409281831a6606840b446a1850216f46ee469d867e457a010c58b0d721214342860d24fe4fac92f838b015a00842f142b185224be2131c4850d72162c342860d228a0bf493f82b104c64ba4016469981964d82320c49f082f108430c43e1893e21ea188c41706222d741748b6a862301441f08fa505260c4434c8d5f0d3a267c5278c610062190234ec2e9062301441f08fa5082e322452f8c1d0d820a4c64881090d3226bc08b8db70df2435c1888ca51c36326425f90d71b1e32446448bcf073e31f419b83831fa209048118fce8d3305cc1f0c4170d320bb420b83e08d3345fc616441780a220fc20b46458d720a04242858b24fe200c34244178c8a105c581464984ce2b3a322c4170c3f0bb457144a9893e21e220bc05102471ae40914051895234f45d2805119b2105c650817313de2a7c904861f0e0d105e32284a91a7a014466c8ba502e627bc54f861f082d1916028863b19b112a659980510952336231cc0d3093e18e21bbc3771cd119067118db71a0d18ee35e8e688bc3049c86a43e38be61e021f0c2e918e101462f08a9f0c7634f41f080511a2a12141f185c68c3f1bec7118d2287c32a7c5d28c0907c2014468a863b1a7a30241a584850cde0f3c9c1874321ae363c70d80bf0c3e34ba31dc0510a26345231cc3cf251211f420f84d28bf30f3c2fc462d8c2a0a740c488828c43125c9f7461f893e17e62109289034e0ea42fc4387805a49b41c344158942121433783cf23f2108416483a90c32100444784050c72107c3e684148c17128c2e5c0d30b9517e630c92328be702c41e7839f10b9170e1758c8889bf223c26f44778b22170a028c051174a27bc6db86f921ae0dac54f834d0e4634bc2f98d3d08ee48249d58ca1023e18dc99b8b328be722a42f04051953e01442f0c2eb194101461a680511a7a0d142448ba50b8e185489d829d07c615a415e8c09031a0f8410ec1ff12361d1c10e45c785da3172028c3d90d4a4e249a38d8518ba348c06c80510bfe04242918d2e8b7f0bac5b543e3853a185426e93ba87c3099c5d243dd87c60f741f090888b671ecc30686a68b5f1da421845a9860e097e18782a104bd02d635c80b488e70c3c2394477974a11dc4f744c986ca5022005c6a508f6002c2df84c889c7080c9874183954632945d493f11b6d06060c081830e7111de604871f19b111ae2d28d88883b1ab499244118d5210421f8c497029e19b439d8d7484df0d9455586a104de18ec32085ad11ea17b2073c19721d223640738ee687df0d3c37c86fb0f46449a19bd471228217b204ec27321dd002e6c284a3013a002a14ac2950d450c7e357844f0c5e1b4a16bc1510682219a15bc62f0d0503061468df881274c942358631018244e41b082930b6616ec2d6884f05e643441f78ed705fe3b649a288e51c1e020422a4009856e09fc04980090efe1e0c86b833707e2432c52342b784fe024c0048073063d09fe0c3809301e6002403983610d622f941468b190efe1e0c86b8a070c362bba0c3c27f0126002415b809300e604e407980090d4a0b5c1f881171f8e061c322427f84fe024c00482b782e60adc19b43f18252049c52d433791ae29a216bcc8705d2310213fc093001201cc13f877f0f0a1bec44b92bf113909fe6888c8713aa2a1416b8c40812709fc14e8093067a03cc03986310eaa)) (q (ReplayFast.packedGroup 6 0x177c95243b9831a087448d84a505d628640ef8468843b06440048a730efe1e143b3821d14d6163c24681b7083624ec7428101244a4a9210eca1b0efe1e1486d832f0cfa15a49c685ff0ece002424684a514d606dc20d893b067a121c10e807325fa0404912925e843b121c20d843303be1ab409c82f51c7a1c8405884de831b068400440658066006c0c6821d00c90dde2aa81fa80cb169c1bb81910efe1e3c370845d128e2a94132806486ef064419d877f0f0a1d9c5488a0f05d615bc054421d88e20636019801b031a06441bb877f0f1e1b849aa8a70831b12940bd801b031a0644019418d891233a430a913b0ad20cfc019801b06ee0ee414e82bd031a29c410e8a26877320cc039ca5707da29d2019c033077201cc14486c717ca13a4004438d90f61e0a039c01b006601cc1dc847b071a0d5c248818705260ccc97284a90d8e2f9418384a71ab245ba253d46b023e34e495f86e7094e3272254c01b006601cc1dc818708f60e349728357029e0a4c199897513d627b40ff866b065e0bcc4d6861b024a1c1c16591aa871b250c0c38a9b05260e34a7081b7151911ee0b9803288e3017c00443b9806601cc54c800907721a9424887751a690ee60b989e884eb1ac41dc4205a1b61702039c2750066081400d835700e50a3e1c583e280e701cc3d480bf0d8e0a3a102c2050035109e0b6915d023e109c6534205840a01cc166817306ae5164a3580bf023e4a242d2853909224afc21389b5036e325a102c333059a01cc0b9849128b202fc1eb92890b4a0e9c25585390f0a27e42e3828701660812230c49109561e1437d92bf192a2dbc71189b2851f4a749448471071509d6019801b04ea1b1c1668293051e01cc94e83e30b4a14e21f1c5e90bd614fc09f428f80e64a7450985510562212409f4275859a01cc3528aa502e60926553848f0f82251a0d4c333051d03462dc85ea806700cc0044065867606a2019c4a9003601942308249013e00cc0d0849101a20f8a04fc6ad013d03463fc85690db65082019c1a1092200cc8ff90bf04e9027e45a85b9229e11ec06886270d6e027a124c56d137a068466a8491049115b60d08cd5094a4afc63781df19ae47fc3fc8b770ad2373a1f1c32506ae12441f18e7b04ce27b413f8ba288e3151c746843f1179027e09f85e28113121c3fc80b111a901761e7849f0cde0cfc355858b090a4fac75d9363013e1084022861108e20174044802289d30c2417e8dc480cb12a400d806514da068454d834b0ada1b342b487f909d10196254801b0ae64cfc1cf841500ca068423487450e921bec3a0889312964b6c54a44698696246c9aa8469145208aca374573834229cc535933f26a210540db893a8adb099c50585b314450dc619f83708953006c2548cd3153200242b68d35064a0d2c95f946b1cf6326c08f87551a6d15b60a7834b067e1854242885f0ec2228c3448b9f1a6e099c0ff8321123619b43a187450e721ca414b869c89d3250c4088107151912a60398461882a498a22ec34b06de44bc19189f4882b0cf423043e38922216474189ea87af127c3378485082a17e21bbca7104ce289a13fc325067613a425542038ad20ac20c3cfa50b6d006e101801b145a061c5dd84c7257e2f0c7598bb0830f006c0c38203145a0b345e1835b0d81080e00d8bb30406006c0c38a2d0cae25fc3db8bc1069a2b2c5dd82eb1762485c1eb8bc28407006c5df4183890e0d141f1407d8be63a1200dc07d030609fc0d0820306ee11740b9801b092212ac95f87830ae6435c5e68e1b17a9006e608801b180a1e0c3bf445d8406060c13f81a102e615b424884ab0ae6124425592bf0f06435c3ee84a917a90dde03e92e50305080e13f8183034228fc1bb8a41091e080a1bbc33306c214d44fe418384fe1a940c1837702e615b424884ab08ba15ce3c2878306660d7414e81ab1fe2264a2b6c491182249f400dd0d70c36006c5e9437783062904247827f0d4a28fc101c173126a06dc51b418386660d843588379147a0a341ed845c816b472405a407d894a00241bb807d0c06060c32b82eb1302077c2df89928307124400481a10d462f8203ec0090c0615cc2d6944f017e060c0578e8504060a2c087806500fa03b20c1c603092200240d084ab0f0a436c19e85730b5a513c05f8487016e0f642b6829d03060c94a1091e7234a15a42ff82650dde0af40589461080203b4285839b07a601f20c1c783069a02dc19e8c110f022b4c08781828adb1244255878521b64afc1a68acb17aa26c45e98885168214dc1d1942123ce145c15ac56d056916b65f1835b098e1b3a2b9c4a50012180c05b86ad03be16b42b986c28b5b163c145915b00c915ce1a686ad15964afc5e6862f04c215cc0f785ad1206187a361d2bf1789180e0048a310d8629043018a31034228fc11589fc8d87129481681df8d5a40d40ef4377a4c600241bb8a3d067a1e0408780b70d851b562b487f88d9f1b045ee46c3892212ac3c192bf17a2303c568835b03050dde0048377092212ac3c190d708ba1d5408f90cb17bd0dde19e8781021e1d8405b815114620bac517875524ba14cc318806b231e0dda360cd7b20ce1ea2147c28f26411aae19f91448d4b121445b46a3930606dc5ed4681828e05147e3463b83e6226c0d946339e7e050c79945418a824b5a30fc65f2672) (q (ReplayFast.packedGroup 6 0x335a0dcc0d30c720ea418a938a8357117c0d541218642124425591a502420686761878282431244255886d1025043e24580cf879e4c6a065c5bb0d5a17a2053d3a50a6502962e2836e800b4eac0028d8e80cf0294662405d80ba019c33882a900660d9c77e800901960b5c19d820104e602cc047836d0466234412f802280cf002402e833b055200cc1008dc500ba0024154803304e60cec10080b30466160c46890e9011e1294033885f0d96032c2438e850fea029c2d8882708aa033c94e82f70b5e197c0e7884481970aa4019805d094a019c0bd405d80ba0022054c3a30dce1ea4879946a814f023c10e80b10b62033c1c440658b7a0ab202ec065055200cc065814f0922017432b834d015219ac1928e8309564afca278acb28d609943c280bf023e436c0dc942123ce15a405d810f043a029c2d8874b024216ec74c86ad04f62bc2090caf90aa20704238410f821e0a7498f8d4d12c9043e4da884b135902ee27685370746145c2f8855b098102a6065805d0cae01941548033015202ec10e865701760d3495f944f159651ac05f811f014e16c40d0874b1956212c64e40bb85d606844d9931f13f102a6154803300ca032c02e80a9043a0d3495f8537289e51ac1d1861d017e047c2d280a70b6208ac0d081dd03822bda054c34d0a6e51ac30e811f255e0684230405d819612440548065055200cc95f84ab0f061dbc02e8249043a398419e815118ee333c09881ed06c60b5466b8207024e16c46ea81cb0c3a44c202ec0cb09220174255878521b61e0c86b92bf029e02a41ec82a900660d6c26383a30dce4eac6c7861d0a2e047c09080bf0176087405385b104562d9445f8c6d065e4e3415a82108177187415492af0175017606580a900ca129402e810f06e2077c14d410f8342338a02ec0cb257e017205dd0db0df62d944d380bb1b4e084c6b3405d819602a40328249043a043c05b835b0d1e0aa4019946b0f521b9c08f80bf0c3a029c011822b099e017463a422b86c6072c17240cb80ca0aa40198e61055200cc03280a904560ee4124821d021e02dc24380cb152a093c3bf8a9d0b7a4a2446684a8849f28ac19e8151055200cc3c187850ede436c9c6824f0bfe0d8c14e813105aa2a7410383d100450ee653a86ad06ce16ec1dc422b819602a403282a9006609241158a1b0a6e0bac30e8863143108ae10e810f016e0cf40a8848f09561e1486d82a900664e342ff83c3069e350c29b82eb0746099430e85a504560d8c14e82d501aa44c415e9397113108ae1a7822b14010f0e10e833d02a2123c25587830ede0aa40198a6b0786295c1b1829d02620b5453682070b620f460e5930d2262047c75543c3843a040424784ab0f0e1bdc154803306aa1b9c9c28071011e02c414083c301d9092605492628197092405480cb00ca0aa401991dd14e614dc30e82eb10a2298a1e1c0cf0b610ee674e828107c5032e065824980ca09240d08aa8849301941548e610065032e032848f09561e1437d81a1077102ee28b90db21da17c486d866b0662359c87681b90e7213b42ad85e48153019415481af00650196032800880e70f442a1406580e608740878065016e0cf40a88157055200cc95f881306c60a742e484d905aa0af4103802303964c342999131023e18740c491ab033e2cea032c073067a05441548033019608740808a711522092405d8a9909560bac3c280a90ece0d8c14e93490bfe0b5410385b103964c34898811f0c3a0192124c2a9006604c42bd40cb82e601ce252807302f502ee30594e080e70aa401980cb066601cc12494e101760f0c1e989f71a6e1dfc95f8785035632a21e9c4c70f3d0f0e69a84c71a8102ee552894715321dfc37580ba84930aa401980cb00e6092424883c31a82170c4fb43c380e60aa401980cb04920d6c1e183d3257e51ac469881287a70aa401980cb0492143424881b7257e324a1e1c49113ea2eac21387070df6388c694424984922a92065c35f0d620f0a039c009090a11dc1548033067e1854451857f0c5a1a943b080cb00e60f4c41984cfa57e31bc2638c7687a74a741d3802c80e71054419807281971a94931407380e629b2051d35b02b5023e10380cb07a6028c047425f819e097a23bc4cd099e11da254c49f079e230216ac29d05aa000415e41ed83da185c30784d9062e04fc0c592ce894f4f243c244898b92136223dc659058111c60fc81f301ca0204a52419d80f60672234c6810c651176a4d8e9e8597039497980ad05950db6139820106764e4a165c03f07f909d626884cd0c8d06366a58f3880cb12343c1876f21ca2a42019c03300360644032801b0066063413a86c7004909d6759835d15220db4553418d8012019400d80330d4a09d422e80bb0d8e06341998773061237120c6c77f0f0a436c2198139094a0b2c50c8a65271a358c2ff861d03190b2e3bf87830ede1e14335848d06a20fb40948a951456439471e81ff065e0b2a22eca6307da2aa213ad2e500121a943bf87850df605cc13a83b9152230644a343b992922a4c7118a2884ff19c42519210817729841f68aa680cb019401980bb0035087619e8780831b197c330854f08a902ee0c8818d043a0d2c004848d0efe1e143c786fb0ece1b841dc80bb08ba2a4c13f894088bb0cec96d893105d615bc49c40bb8b1e02ec7428a090202) (ReplayFast.packedGroup 6 0x860198021018604f40048491036e131c0b482ef189505a6198823c827b030c010803302d2131c2488009027a0814177899c840b131c248877d05de277a09ec0090cee05cc3fc91ff0ad204f48d38210827b0cac09e4169804200cc10289a102e605a41928c2e840b1df419589e302d300243fc8569027b081433e40c3804200cc0618491036e0cc4005823d18a5030e09e802106ae00cc00581690012002c0b991ff0ff215a40618c3316c6099c366413d804204f424881b7001634aa09ec0210066002c09e8169934a1df44f2413d82e6030c086c00b18c9030e005877d06d900860618021021a04f40198093001212440b4819105de31620c8c329047904f60198191027a170437d8dc918c504f6004803306fe04f462b8329049d043601080330712024c0058373021a0abc004438980660644005837307120436633810d1a590dce0058c5b021a3482010c0c306e600841dc4169801212940b440218012024c248802105de27aa010c02100110ee61b980c3098e27a44fa838980120dfe1eb80bf28b10dce061800b13f200cc00589a506ae00240c887a905da27b405f89c5030e0f5a061c37306fe00cc1c480c300120abc8ff849f10f61d0c48d82ed16c1030e0498009016200cc9f580c28713024c00480b102e60e241c6c49105de00221c4d3eb19a90dfe0198009098e0dfc3ad82ed0306318a1bfc173098e0024669818319bd0dce0198191001202c4005837f05da316c1b98c6686ff002405881730016338c66b837386fe00d21b3c033001629541768a74863b061c4a442fb95521df454a42ef8956127c1c6424998221df45ff423d820a093a08ed2bf1825002e005809f0011002e177800b00662944019800b003604741a5814f0922092432b8c630cd60c940c882eb18ae204c317836509563a0ca27946b0e8208f408f895905f509262898008823b002c00d811d001200cc52284910a2630c40c88c2b094618bc61481b7132e0dfc742824884f7270c3be89ba8017002c1b341bb868206ec139820111be09ea005c2ed001501f63bf841b085d002e004809f001618bc250800905520e2403e8249890e02c40a887f906e644743c0919928fd01f60058009090e01f2005c11d0016092400482a909561e0c3c290d721b6121c05881510946027c3fc8373223a15a4742878123320c74264867d28fa29ca1c4c009090a05441a280b10f0200241548373a23a44b413f4367a4c6047608e82ef8c16002208ec2ef023a0022177c03302e60bbc00d8367126e0644166899c86cf0b341b38373149a12440db8c4a86e7064460c8a4a86cf294c0c88c5885df05cc1778367059a1ac47db82e913590d9e16686b106ce372437c90d727fe0bbc7db8a8d0c36323a1b3c2ef02e60d9c16689ea86cf372437c90d70d620b347db8a9b0c363272177d2e502e60bbc257898e82bf1bec0af40f1829e03c2157c4850cde4fac1e783a90c810aae069837284c70ba463a423b85fe539a101c23b1b7d07760c0891083a335f43504181820a04244dd416b8166165c1a1809c81270024049805d055607440b9816b148a06440c0801a82d700240e880b1012612340b584ab0f0a436c3c190d70556017417594dd03ba290a0e8c093091a05ac255878521b60aac02e80090d5a060400d8191126e359c10189fe82d70aac131809300ba0024529816b134605cc61894dd21ae1d0c356818106ce006c48d8b6082d7049c02e8657032205ac618801b017e0742155c09300ba123415584ab0f06435c1c48173055e291470d8c32855f1234255878321ae0174a6e8a55055e15aa1c4c093091a0aac02e8389134a0e960db8c528713024c246805d098e0dde49b8371836e292a157c55113fd0aae155809300ba00243db82ae8557024c02e82ab030e0abe52984c718cd0aae049805d055629142638c328557024c02e80090556195c0108a52855724dc26389a481270024246843305520aac1958377012602c40b984ab0f0a436c33e867b0ad2518486286ad06ce10746bc813905da0bd41578ff681270ddc155832b0552123421984a505de12ac3c1878521ae436c33e856906e21ad404982b112a64574498437785560cac004848d09561e1486d867d0ad21fe4155832b091a12ac3c290db0cfa15a41778dc7055210cc25283770d8e0ac443884c712810dde177837705de131c1bdc2ed12750dc615582ef1b8e0bb44dd42ab86e20024305837104c60dec0b982ed05550dee1b8826305de0bb497289c284c7098c004437180120dec0b987b706e200241bd87b702e60bb42638a7286f70bbc00482ed06f6061c4fc84c712910dee4e1858b0d720ac44aa437785da27121b8c2ed19c50db61768cce86cf163c45d8472862b1b5436642e58a8e17b216bc0392751077e23c81de839f0d340e742b581560db2156c4910c41002e289800a853709cc1d2428d80362ef2019c2a90065028605084e284f71f4c08b410d86520434127421984f63df410c8f7484f7410422d907a84bf0a341bb424f8922129c2554249891a1244536422b8ae2337a103c54f0f7d07b6303930522e610c20eed4210ad20dea0e7c35b06ae2f8a04fd33f013d060635682810b760f1c31383e281e30a649b98e52812b1e0c86b93ab0f0a1bec19690a729da025407890d7029e0016336835b030200120e0cccf27ce))))) (q (q (q (ReplayFast.packedGroup 6 0x40c65b80a914e602440728ef300421be437e8769022211fc056810f08324dac2168fe107623cba087c00519b612646ba810e822333344e180911de61bf43b486f921ae041c66183831fb610b466f91d90082106422b8b07022a45742a4801d18ea23a405e40a9999a001466d8175138612640818cb7020e4bbc054802b023201246fd8f6f1f96046c7e98111042a51c41598b7d083e0e9c2ca411b800a336c0ba89c3020e040c65b8499015200ac08c80491fc203ac0718f2f076a2c1c7f3829104f20a0c8a088011b4a4fd49444049a2960124405411981ca4bec02283f30736108427e91891fce3f841da8f2e822308641188b7c821f2004671410d820e106c24a814f0235042e8ea919e8207337c0028cdb0936040c232931b17c2333407989c314e60d5c083810b073e3352085c00519b6333429685230c3a17fc2374103800a336c40c80050d8a336a079c00502ea336a061c41319c502a60028cdb08fe1e2c1c084831386330c1d6839725f64504a38803f01862df404c8f891e4e0ed405440c384620a0c58340bb89f248e2054d08725f63e12051c4810d7612e204ec6730cea00b204ad3cd23cd024e1758aee80131204004407d85fa4a3a02ec409087100d63d88742806702cc6d240218392008485183b1211d00861da94b48037001450640158c5611b2005c49b08f9002635d84e6800b017400d8009002a0aac00280210016123c01981b7002a024c62540338036002400a807d1f4a024c00282ab18b1005601080050016123c01a801506e2294a00ac0350066025400483a7002902560108005003600240b58a17065a29343bf87850df64b5c52540358016123c0108005006a06dc627403580160e34010800b098e123c0048005003608e462c816b16b60254255400b804200140058a5509220e94010800b000a006c0048c6702d62d8c196824f020e314a019c005004200cc52880210012001432b835b098e1b046154033801630cc32b8a5480430014010801b006a00cc0044035804200144d0403381260aac4ce4005806a123c42a8035000a0274010801b014600cc13e80a906aa25241958211074615a42d28dd1128d02a601089388067027401a80050066028e051801b004224e41f6800904fa0d7c242866f12861af4060927f0371028e010837a800b0274051800500424afc263838d13590016248814f003608e4194824f0956042c08187830f0a00140af40a3813a0644010800b05d226d204ec035091e215404e4005a1ae001204ec09d014600843d08948814700d4051801b04fa123c25640a3813a00d4019c48f006612aa04ec01b0c4a01f60109262806b027403e8329020a093c01a409d80fa002400d83291b92041437d824f0f0a12ac04e810f074e0bb400a8a70813b002ca70407d80fa0084005801b001219144fb4033804200ca03ec021001627943be89f8804302a400580f3016205cc010848700ba006c061807d234e02741408093021a0d3c44983a30f061e142d282eb21b6028c108856b23ce15a405d8401218a17a440f88ab079a196c1f840a38152017401080c302e601f48d3801b013a0a0408682eb091e294c0518c20821b017401080a90036002c52a834d289e51ac08880bf023e4f7c574409d82e6017401080c300fa469c054801b013a123c1a785370746455430e85a505d60994572878d183d0276010805d021901f602e80c3001603cc0588487003601f404e83630ad20444054802100ba224c3c290db2842294c95f8c20822302a402e800b10b5030e00580f30f6e008402e810d018602a4010805d02ae006c0908a508187002c079801b02d6008402e8a17098e060c5ad40a982e6008402e80a91862002c61980f30036030c8d3813c818705cc00580f3090e01f45228363023902a602e81730042002c0798a451866131c0c18c2a8147006c25581a1234900d600582fa80430bb40b98021065600d4108856900161fe4079409d86820272010c0a30036002c079802101260aac66a40a38042002c3db80f28043028c010800b01e614540c182628147008400580f3018600d400580f306b6028c3608cd48147002c07980b1006a0d6c243801b01520e8c3d481cd0b4a02fc08880a2818729cc0c18a6c804300d41748021098e295a010cccb086600d402e800b01e6006c01084c70bfe29cc44083450b2215fc3c081890232280c8cf9336806b05cc01a877d0016333a01ac00b01e6121c0b980b119c600d40809351030644741c084ab24520702051c88f070d01f614d8001037500ce3c286fb1b920bb413d4021821201f200dc021091e006c01980a301860ddc247877d10aa2502061c00902e6030c5228325027b1b5410840c382e61df41768a6a81470084247801b00660024061813d02d2294c5258107014608fc5284169891e215209ec93705da24ec18e89468187006c01980090186294c3db8a50818700240b980c303060bb453940c381860bb453640c381260bb45384021803600cc0058a5505f6006c0058367030e2a9a00dc0210186002400d877d0656170437d90db1b9219f436a89888187008400d81910042030c1ad8acb001204f4360898a827b006c0048173027a060c1768be0827b006c1768bdc8187008400d800b04920084005801b0012017c5a78327018608f44c940c38016006c0b982ed17c5) (ReplayFast.packedGroup 6 0x2cec060912e844303ac0718a71138208a401480970442094c3839445089e334a110c2530e0e51146f08cd3073e1e2c1108cb4845329c425b82290e0e145c129c6fb1aae332a114d44519a60e9c1cf9125196a13fc010420d995e2f5c4db8a67020e0d5c1064221875a21d4010420d996226dc24a812723c1069e19d82a10c1e0af2019c0b708fe038c074828b050609cc6da911f0066223c11082290b06069c2028d9b079e126c106830b0d5e0c12106c527013a11fc159820d0bee17ec18d82530cbd02de14582830375022605b8088852b0d9414a45539dae470221fc43f0776362a2a4cf2b1e5a0ebc798409381262bf22a1c34d286114e65ed835714d508d61a185810469063e0c7813502f2330209ac135031e2a1c29c818f089e343c684871d29b904d609a8d1b031e126c0ba89d91a12041c96d86fb0e061d143ed80a31a320bb4778935705d6359c05485ff04ca322c2b48923163a2a1c48d84dd17e904d60c78479026914e60ba89d88a6f040409d4533a9ba1c2436e8127092a14c620d843489f702a408489e28923004424842b7889e4a7415b862f0cca198427d84048a2f145c1e186bd0921145e36486bb19bd145604d88f283570bb41e340c1853a1d0c0d58744814f2e7c28a8263014e2deca6e87070df64b6c5cb40a786ce1b2428a80c101520ccc28b834706b60d4c1ab8379175a2db40538b4a8a2f0d9c28a80c101524c5c5d58b9f04c6133c5cb446b973e2e5c513846b04c614560ba836688d70d9c0ab80c101524c5c5d584cf069a0d6c1ab8b7b175a1a1c5a540c184c611ac2278b9f172e1c04303943f05da2af45d5834701822dea235c263172e4f2c37c90d708d62e7ca248e1b16da11e45d6446b88d64ffc5d5446b89324f2c37c846b023e04945b68637089a106435d86610bfe14c2235d0d727562eb423c82e916d90ede1ad943e84c724cc4bc83b704c61b1423543b792e6145c28a896d04c61b1425d8463090225ec299897d242e0eda299c263093235d417587cf12d6479c31b93cc8a2f14544b6834d04c625d4a6e852d0e0e187486d86c50a2e4c5c17689688a2f25eca3693cd0cf511ae4b98263096614544b6834d0a2e25d4296861d229e25f41768969129a35a414882b112f651b4233856908d5145e22782628a2b05e413144ed86be0ccc14e8489057913a623f925e89cf25e484089d889c7049c0948a6089bf006c2f7820489b3154c14881f88993049c00d412f833e04ba1c3c2ff24ed030e0588487223902a652880a90992030c1c344cf892a049c3f74387815226842648c2f069a0e1c62b87230e0e1bec96d8c4e870f0e1c2278387099230bc05489a1189e4b6c37c90d729ba315c24c84cf18ca4eac904811f183e18dc36844cf899230bc05489a1189e4b6c37c90d729ba315c81a8574899305e41c34005800a4f42263c0050c91014600280508023001400844c1800a4e82257c0051d5112b60028e6889570014a2344a9800a5062253c00523dd129600292f48947001451d449f800a302a248c0051a75123e00289f0891b00145e7448b800a26ba242c005183911de0028c7c88e700146384471800a328a237c005194911b60028cec88cb00145474461800a324222fc0051991116e0028d2488af00145ce4431800a33d2217c005152d10b600289e6884f00146864421800a334220fc0051a5d10760028d30882700146994409800a29ea200c00512890fb60028a5e87c7001452743d9800a29ba1ebc005153d0f4e0028cda87a3001465f43c7800a32ca1e1c00519b10ee60028b5c874b001462143a3800a31321c6c00518a90e260028c2c870f001462e437f800a317a1bdc00518c10dde0028b6a86e700145d34371800a28921b6c00516f10d9e0028ba4863b00145ca42fb800a2caa177c00515c50abe0028ace8553001455d429b800a2bca13dc005160509b60028b3484c700144bb424f800a26fa124c00513e508fe00289cc847b00144eb4231800a267a108c00513c108160028b36839b001459241c9800a257a0e0c005163506ee0028b328373001458841b7800a26320d0c005180106460028c08831f001468a4187800a27ba0c1c0051a4505ae0028ca082d30014550415f800a33ea09ec00519b904860028aa2823b001469e411b800a34fa08cc005181904460028ba8821f001467e410d800a339a085c005186d040e0028be881e700145c240c3800a317461786bb0d5e318c6328c4f13420c8c1758d57183e1be41f788b1177e06fc57240a9800a05d462e40998b12503204bc00519b6025c04c844f19a902665398005024e125404b8cdb096e026438486dd086a106c66640999c3651140614097812e02646664097812e33540938a72813303cc4e181070152001404b8cdb020603cc4e18107013229cc24d8cd50216389c7148fc51c560434661847f079e217423e80f90c31042e002810714e6336c24d8cd5233e04dc6ff8dfb1bfa03f40868799198502a68ea806d1f890266807810b1fc1025e0028cdb0932040c65b817514e6270c0548ccd020e043c0888cc307063e047ed8099012e045c5be811922c24dac802844d024a14ac63a863d07d6086c66f411985522df40818cb7199a330c1c180472066063c583871305061cc4136906e822300140878cdb0152447a087c00519b605d44e18ccd020e)) (q (ReplayFast.packedGroup 6 0x8848f686b9035a007c933889f0ba646dc0319061170106b630686130715064617580c8831708fc0c5809513a208fc98b82ed1331025611f8095031705e44db40958316274c04a89cb09260d3c11f89cf0d8a255c1488467056216942b4875f0d2502564e7823f089e0bac0648637127a12640c589d30d8a12ec2318d750f9e02520c5c23f03070bac23c80c998fe11dc0c5818318d203243629399229e320a0c5c47702ea26a40c18c6914b20d340c58c81099e31e20c5c477030631a498b82ed1829060e0bc84768193296423b834f05da3054576931719020c940c180c92756435486b85a50321060e23b82ed182a4c5c640832515da0d3c0c18d5d265618742d2818b023e4eac86b81918e860dbc132846718fd060e23b82ed182a4c5c64087e10fc61bec38593ab0286354c0c1418b88ee1264227886109721b1463f418782ae19e46a98c3a830705d44d4416f85f2026a0b5c197034d05369e590f90ffd0526172828e826b1afc261412f864a0cbc1b6409b813600440b4409b808e026c08e801108e204bc174837e825f00441368333002211c414981a906f205cc08d8309091e482438386fb0022154409783731c2a0394874412f80220f7208ec011044e025a04dc01108e201341758096809b1b1c023c04d008e0ba40b5404d8152026c1998491008e05ac1eb835302e6061c198804d0e0e4824391811d059a107a026c49121b619f437d8da7008e05ac1a9814f0cd6356414b8733042601341b3409b8786011c139404d8052249a023c09b015205241eb812f023a125c023819106ae026c0b98187092202a434f804c825f026c0b98187008e06441eb80a9059a1f4420f40d585da02a204dc3d702de05ec0b783c3069a060c04d841f29ba14b486b861d0e8606ec13480d506ce246c0c8409b892205bc1e183250136047431b813103222abc097867d06ce15a40578029029a028403e8873259904be0b783c3092204c40c8871b073e022409a409b867a054414e836524ba190c47886e905be14a404d856500d6075c481812f057905be0b786b102de0ccc06282d307b505be08e849102e6061c28683d6809b124433580a900a20cac1eb814f03160d740b980c5030e06446e48357109e1be408e804d21ae1f7424b863702de0bc416f418b8152052617683c2826f3f7c7f283af1fd903160bc804680e30ee43a683a4809b061c08e83d701520edc20f4047808e01c400d804d0c3a18c431b80c5071a1cac1bd40c582e6072410283b705f501c61af8071018a0c0439b40c58a6a0f5a038c2bb037e0d7c13e8173009a011c999824906f604146e486f90dfa18ac31a863721ae1bdc2098dcd024e02fc0a4825900e24f9418b405589020042026c79302f2013413b81ba809b013402385bd00a9023e2fe82a7026d01560bc84ac809b09f404d805506ea0132005c47f079e002a02ac363257901360bc8011013605cc02380550026023c02680c5031606fc16a418b86c609f42bb809b84aa1ba2026c27d00aa004c30c807f06c6206c026827d0dc605e404d82d70ba206ea04dc27d01d9013602a80130c32023c0bc801104fa05cc02380df04ae026c0f8804d07fe0e4c0c581ba809b07c42b485d12332013413685370391026e0d68d7903f220ec1ff408f86c609f410085d50136206c877822d11a23b7c188405584fa05cc0238055061e0a8c01182db011e1b8c18d809b04e10c6e0bc8011018a0b5618d801105a90c6e1b9826327fe0c7216ac26d039208940e040c586fe0ee411882250749015613e80c502f200442d2836302e6011c16e82df037e095408f85a3063619c416a80550bfe0724082842285ab0f8c86a837a808f0ccc0b98179002211cc08083f110520354023825505aa17fc211404787e220a40e584730eca395c13e829d06660d8c34c8873277e011c03f84ec87e309f46d8848905b20fc216ac1cb053a0af46c682d4891311cc1b1928b0c6e4882239c33304fa36c414e854b06660a7415f927304fa0d8c41481cb1db61222211c26d1de207221f8c3f10d8e05e41eb817902e61ac408e850d030d0fc672b8179002205a41f886b102350fc630e835b1aba1f8c31b870b0e4610721eece2308b50eb68a0949e874f146491341dd83ba06044cb43a38152041427d4217872a51c410b430b87120ba423941ab8356042a182c3a7027d0b0e08383a285170bb41bf428785da0bac242428385d2122a139c2eb02d505860b084230b61094e1c4824f08be4ffc1e942299aae117a113c2eb08e1088e29c8a6b185250fc66342218936113c05140b7a62e21a2014c0b702ea0a2c141896100520d0c14580b704e60a1c1108a7117be1aec24086890bfe332c1ab81070a46334c24c844f097108861458029016e0bb4019d317015100a61458283141e0a0c14580b702ea2584143828305162c14145826504e60a0c568835705da02a4191802901d20dbc3a286fb25b643340808d290676437436685ff058500a6145828304e62b44019828b0446089c05b8175050609cc14382650442180401484b7096208a42778a0f12c2063c191868b06de1d0c3a290d70df61e2ca2292db07ba347c1f88d2a845302dc1438283051605d40198227044608840148265141e0bb417580a91672258457a86af045100a60148b3904ca0bb417580a9141e258457a84790453) (q (ReplayFast.packedGroup 6 0x63202fc0fd0819017603d80770045004e009801901050156a4e8f50804300841e5800280130044014810b00aa066403d80090a8a07ea02ac12300be004402a834300ba085c35d88188247004424d92c90cb2028a055d31700210176014810b0156048c076805f0022003c03f817500aa04dc0d1805d070e08d41d08566826f045c02d86bb0442206404741238686042c09b805f00520044055800f093605e40ba803d007600fc47b822d070e0c2496482210146193476b819305c2048a02ec3430cde085c001800f00260084206805d28d104de0558029056a43bc10093d70ab1042e008849b014600442298011093601541a1810b021a12e432c86888217004424d80a3002212dc001810b02ea47b498b8117074604da09fca7519ae30cc0e7943e825329c40938cd2821f050c0a28f2e821b1aec008408f80061f0c047410b80be042c2c9839c82170d0c008805f25ce1a32081c1c90fee0732079c105020e2d62067ca931282089451040c98936033a060c8ed027d029e35f9144812b0e0c0014033867a0df2001c00300660f1c0538cb9012a32c435781ef0b7232d204ac0030066029c65c83c7012a0d943f48cb4812b03cc21980330006030465b80a7197202540c580c914ce394c38386fb1b6e2dcc981820c81e700cc0018cad000600cc04a818b018232dc1988caf25ae1be486b80330006299c1e380a719721274a2285cb17ad030600180330251029e0018033014e03241aa80c11962188c533852d195d0306001803314ce00cc0018caf092e029c0648095031603043fb8cb6818300cc0018221078d029e019800314ce0f1c04a80a7196e1aec98b88950df2435c9d5811f1c3632c431b844f0da5029e019800314ce0d6c24b83c7012a062c65a86c5014e32c431b844f0da6047c3f78cae814f02540c580030066133c657403382f2013402380c10e0e029c01280c90812482401940a7809a011c04a818b0216040c6e487030fb6029c112810d01e6032402880950316040c08583290372154439340f385d2042a053c0f305f2029a081c01102bd030604a818b0df603046e4810a81830134023809503160ccc012829301361e745f2409582ea000c0b983c680674b940874003812a00cc08180031a0210cc22786c505d62c5c9cc85510cc902d6359849d04dd029e17480c8812b060c0814033806601ac04a80b5064a040c053849900660d3c17580c90182062c176844f0d8a18dc049844d1aea047c37c874302aa4eac96b818726ae1c1c5c18265124d03060ba8102816b029c081803302ea43840c581030932113c36280931aea1d5c67840a7812a040c01981750d8a43840538cf7024e435458a85a5052238c2053c18b092e040c019834f05d60324053815d027650c437c856904ca1f7405a40a7831605b42ff82eb019200cc08181010cf2041c0a182c101822c3486a819705221694053416d9de2479c0a18704812b040c0198175031629fc53b81030d8a041c09d856905622812019c09519fe00cc0814095820629f417580c916260bb405484dd012a2faa081c103021e0644176810b03be011a081c01102be0d3c20482eb019205b421881b905da1c8c08590d709ba1d0c081891b008e03cc16286f5031505b6008815f064a102417580c906d606ac14e929d037244dc0818aaf07de011c148855108da4b5c8f39421031617fc2b4833d057a23f42f3412980d632d2019c2ed00d600ca053c25b08ce029c48d8bea800705b465c860519f2000c0c58cf30252340c0b68cb9064a4c8c20d810f09060cf40c8829d1502053c24a94dd1a021c1c3b390db0e6a0f340bb810124e60afc97785ff0cfe10ac2b483df07f633aa0bbc10f0d8a0d3409384370c3a148c2ff853d162d05b6001818b02ee043a094c10f262e30f41768128800733e4087816d1a064c5c61e8cf30e0217fc00182ed197105b6087816d02f232e20b6ccf902da359c3e790d729ba2a020b6c10f0ad2340436282b1162d04a60bb8cb8812b0c941f7812902ea0252094c497069a0c946ab86f502ba050c0b690d702aa2e0a05ac4790d8a208c2f49313162d024e2319310811f15240478fd9076a3f72047c3b307623f8a035c67700d6026c24086b9240a19dc035809b08a6088498b8481035a1ae405a8e8f0d12085c32c808f0cee01ac04d93172469023e33b809b0bd60a44149813902ea024c3ae808e816b19dc035809b08a6088409c9317035a1ae41a28339022e02d42f185eb0b1651c414880e9024502d633b806b01364c5c1a281170672114c110813923da1ae42a385510cb2007c1ca80b520c2048e049808f80b6023c05b8a010252282a05bc127024a2bc205ac67700d6026c11086b6811f36cc7e1406b8d7206fc2c28579031200442408213016a14fc32c81850d120a9417e82dd05be01ac04740b5837e00442c580b50b1a048c110883f0ad22b240d686b90bd60a04113811f02ea078c05b8afc83c708fc4fd8a0313fa078c498423f80b608fc4aa895d0a66256a11fc1d727561c1c37d90a7219a2ac2113c1bf0b1a02d409186b9035a17ac14085850af2062433442138c1200420ebcae905da2c220dfc1d7035a1ae4140801100aa227c88681bf0bc5075e49681ad835a00420dfc6590c960bfc17e88e4837709ec17682ee800b00141618230835b1ae4240920508a6) (ReplayFast.packedGroup 6 0x4c431b929d0022017c19e829d057a4bf49da86ef009a03c41cf8651075235242d880b9033e03bc105930e81e31b2c330865f08a2444a01ec04700a205cc30b8131253a0cf414e87fb07520ef406685b1078a49cc011924322da00f46a491fd0882513407c827a809b18dc8fe86e9026621cc05c930e806700cc22b826905f500ce1928051041e00cc0d08aaf0e36109c94287f880670a741b180d30dca1a842de9361039640ac3f98032809705ec02681b70802072424580f1046204941af8011091e012c0cc826300a22f94358824903fa493486a87cf085a16943a680d3251208f2078c1c90505013602682310022123c025819904c619ac0e4848b08020a640ff8351029e03c4a0b842d0e0e017c9048248809b01440a4804d17c905261b082490802012c13181ff0022123c0cc80510392122c926864f085a1f3c94e874d008e08f436383050291012e0258031008d012e02581c9808e0d7414986c717ca08c40e48075085a01ac24782b10ad2073a03ac55105260bcc17f86c706ba01d431b82b105be0b74332865f0bd6468c12341cf8ea608420e0c47f01d2038c6d2888f0592166a0dfc4530ef501f624d80e901c601f2056cdab08fe369492f8685015a1f9a0dcc2870615022e26d808b1cf106c6150860f08b9069e57582e915b105be6cd847524bd055e6be81f8829748ec0a54093812612641599470829735f417040f582ea0142073c17900a1032632f82751d3d029e05380c9048a09047fe40c99f2e090c7cd40a79ff23ffc1268f98813f249c383407da3f2174c6d240318d8e06bc17c8179014e076c00d81af0d8e0be405381db05122f940b98307217200c42be807d0a9e033a03ec1af05121b1c5f28173066a0c246e280a705f2076c018817902de0d1c183884d045e0324237848b092e039c04f807d020208b48f092f7095e138433040e785121b1c17c81af014e076c07340c9835e0a243638be502e60cd418480a705f2076c018817902de0c1c1a3884d0192039e47b91ba819f199c33280f50bd503266e28125045e076c04f810100fa08b497b866109c20ab48f081c880fb052c0d388c3004100c60bc816f109a0be4144807d01220a6c0e482050062369a053c6c7066a0a245f2817902de05cc18390b9068e213417c81af014e456c22a80b5a53a1a9a053c0a70bd6029c2d287fb057e197c080861d09c212bc05a8d530df2435c3ee81210d2a4eac249842e816b084420084370859029e32c86530a7e0afc9da821b26d63a8a04fc2bf0216183c09c84e1256a086a00fca9108ca027c54a801f144205d44a080e70169007e04f8a9508ca05e453580a7003e2a0a05ac17914d5027e232817914d6282404f8a2108ca02d41758a5c813f11943ca8a3702ea25040358a930e7a027c54140a788ca01ac0ba8a93044a250200fc465093611fc0648a370362288413380cf014e1afc00f93eb0606036c41e40cf88ca033c0ba894081cf00240dc80cf04ca2a4c07387db21da359c2ff8569097a2822073c7031b4e02440738a08819f2a4c0ab8a21019e2a0c1a7846508064e0a0d8c47f0166163c919415794122a4c1a782ed0d161b3452580910361033e0ab80ce83730bb452541ab954a27d41a690ea826f1d0ca40405180a206e40d5801100a2127c0df813702d2246c3a190d729ba107402f811b008e0a4401ac035123501460238281052201440df81ab055e1c6c0e041bf8052011c14882a88357011c149829104f504de09b80468347149c3e4413783460a4425340518052004409b837300a209940d18097064206ac0b4834d29021d0c86b8723082a10720dcc01104f209b20d5c011012e00a41b981ab091e4b6c37d826d0e8a09e448d849e826f06ac0238293037204dc38181bf1aae093a0dfc1370e1a011c14981b905220a0415783d901c651141e787f90842174c70241378052011c149812f0fb619f42b487f9035600a40238293025e1f6c33e856903721f94148836d05020abc07490c5049e041c1ec90a706ae133c37c842121ae04dc43c813c837306e413280290356011c149829105020abc1a5812f06de1d1437d92db008e0a440e441b984ca011c1488281055e0d2c18a41ad8f220b020d5c1cd0522011a0d1c293008d0666198832f04c504862098121288a04620cbc5d32331064e8ca880081eb17d407a40038766000a0c8c3b1000506361d7800283170ed400140f186a603c20c3c33b10dd02d614280b4830b0a4442b4183805214520bbc08109b1016602c83a68177173c05d4099850a02620b6c08104bd057e17682eb15ad044e00c811280bf04dc25086af089e017c24184b880bf04dc22784790d5e017c166831f02be22e40ee8fea82bf4cfc02f80d482bb0bb41f14137a67e011a087d30508bd03f6176828c81f3131c154405f80be03e4356804681f34a7431781ef04c20c1c17e840529363a3202fc6af056d012e24582e904610006025850b073a0004025853b25de076402f850b22e203b41dd806f09d618641fc810f01f2102c8f840f981f203f4085405f8002142c02584eb0a760764977878b00be04dc1dd917100de1034066802301f2042a09bc47f07ea103c0aa405f8f160004025853b03b213ac09b80fd081e017c00583f502ab179c0234137809601bc2654123888e1124159410f8bce36d4023410b821e)))) (q (q (ReplayFast.packedGroup 6 0x2432052c0f5014a05ec8ff8046814b05ec07a804703860da405280290ff202c42c3830b051e02240468856814b03d4175801f025e04fc1f6846f06ee125c08d848d04ce246c052874307c212ba08dc1c3008d03d602380f5002200a40e18551056217ac4248ee1071614940dc40f5837205ec1628046803f004407a8011023a046c0b4849702f600f420e845b003e049c20d81d682b3041c22f412d827604141c440ad89560d341a5834909464c7c1f6401fa9ba386c09e400788be007c24d800701b606048fc8ccf0b72332a003c45f02ea26ec00f81a1198e001c6678429199a0564056400788be007c0d08cc7005211fc9198569000e223c0cd82e704fe31b420c812c834300a422f847f246615a400383cf034219c40cd84391b55068622f81751376007c6678429044233320c0c45f02ea26ec2148ccd0cde0f3c23f849b01b647e42d290d5024e331c1d4841682b31aec22f40ad88be36ac1e7800916ea12040d08bdb1c361c1c37d8453015630a40148175015a0c9c0c089bb0596056404885588343332c014845f089e331c1ac806b199a05d44dd87d10e4610a461487071976436c3a6892716e9066e357845e832f106c0cd415f84320fac34840d581aa35b20a0c4970ed9033e45080ce827f12a425583d8826f1154272413585da0dea07ac28b07a503ae1ad84ce81d31a6c07480290d5a453c7a080d10ea20c1c17e85510c964dba074d21b01d205cc0dc40e9a5ca05ea068c02901a1039e14682670771038e0af81a680fb425c6dd90aa80e70fdc20b4059a0ae41c47d690a100e61ed402c40738ab6090c28c85aa80a729b40928c6e80a300a404093bc805301440ba802904f2039c0398053165900a603e807300a6203c073802904ca038c68f40e780a601cc148895d00d6014403e807300a60a4401481a104ca2c8c96b80e90df62cbc23c874526ae2cc203ec05300e6039c4de8cd300a600a403980e716ee0994140806b17ba025c0ff807d043e32f2074c2eb15e1038e0d0836f0e8a1bec96b89e880e7014403980f5026a03a41cf80eb00e6014407a813701c604fc2eb8de0827f01cc09b8021072a141c32e8021229652b47af80f9831603e209bc0f50d8a0142074c051005211fc1e780e301d2065c1fe40f99fce050480b40f580be039c07c8ce100522dec5388137012e014407a89c1044a10a40c740f980a205d407c413780e6014424c80a281f303e401481a100be01441328137031e088409f801f154e0824552413fa9021d1437d92db1a5610a4694413785da02a405581ab044a289c5cb81070a8503e601481a100e601441328263128e52043a1874521b603e40c7874d0a9a06aa07cc05f088627da06acecd03163ba2039c44f00a1019e8088191200d014e0338053052200a4028826500fa03d409b801f083601cc96d819b0dfa1da496a85ff0c7e02545034073826e24c2033c05300fa035403980530502039c014805102ea049c24a813f06ae511438386fb00ce1acc8a7861d086e03e209fc98316862f8c5ed832d0a821acc8a440f993762dd46db8cba81ab03d4029829101ce01ac04b895500e6049c9d587070df60d6c02980e70052133c5ba8db700fa32ea039c05301ce0a44501405380a2014c0ba81b680a703ac028805308a600a409f80ab00e6167c06a8127086603d40e781391dae45841cb80f900da023c0a38f4d03923d8207cc6530cb211ec07c92a080a703ac219813f01aa049c055807300a203a40ba81bd0052167c036919f036e014c7ac41b780e604fc05580d5086600a40db84e729ba11ac38386fb039506f6014859f1ee2403c80c83e9031d06b61f5818e80e7014409f8175038202ac06a81270052038c07580e9035a01cc0cbcda5032e36d2039c45307fe443c010882b00e506b6219911f25de06f476b9161035906f621981bd0fbe003c3e141bd8156076480781bd2029076605581d9202e06f480e41d983163ce40de8f3e838304fc055802900a20704219805108f204e435780d5024e00a409f80ab0b3e07640db9020839f210c0e741d9805204fc055859f01ea10cc02884790272035409381db2032114c0ec41dba9ba1c1c37d84e725b60bac9948c9483b352840e7d00901d6404c0c88f3c839736dc0c7413f827e072c21980f501aa076c13c81d9039d076e0738aff03b3106c09384951c36075e38486dd0869073e0738223137504fe06a8495086603d40e581cf01ce07640eb89c504f204fa0ecc2e901ce014423c81a7134e09e43e88bc4839f039c0148051132e2d4c619832d08f2304c614874f22b9072e07a80d50052099409bd4dd034204da06ac0d501ea251a06ac0d50156073c17581cb04f2283a0e5c05104ca072c37d8745154a4d5c530847929ad035606a81cf81ce29c20e5d2db003d04de86b813680fb01f402841c9831a000c7a941ab83562eaa052cf13014906de073802916f608ac0c741a186460c8413140f381e6098a0cfcf89216a0fa485141999ea21c947ac4131a12a42a40c88f5e81df04c407784b50966053e8549095032206347af90b701d6037c072804f20fe3ed47c6904302930f9c27b8215005d04c6077847f294103e614e81eb03ca0a7c16e40f1a0de41cc0c88f4881df03bc0788459008d03c602880ef1b6205ea077c4830079013622f809507a100f601e805102e6) (q (ReplayFast.packedGroup 6 0x1de229800480eb1b1400240718d5e0012032c4b90009014625a8004809b12cc002404b89620012023c47f000900f606c800911c100d6002847f0052034c6da851d078205bc32c865b089e0eac78b8d7d001e367c2ac81f10fbe0c64059935909d100ce0bc8004806300c40198f55031a3d8a019c003032242b2018d0991e9e062c8454025800a126c0df847f0b9e497c9638da4804705d4002401f800a114c015401b89f214043314017896e001200ac00508a60eaa008d11f000b011c00280151a92006c00280170046004434d8077017e1ba430e84de803700a40028015002e008c06d801102f60d0434d801f046615a413d801b055e01ec10240238046005c00880291565008e00880050376004403a8017005223dc012803100f200cc00b829d21720284011803507161fec31582a6806b153c00b829d21720cec01481550afa062417083a1233e3d9401640338062005400283a109e100c60128017005223dc14e90b9002e00142a9808300c20b8431a862b0bb1009694e8017053a42e44454017802200540748077000a09ec00d82af055200d41024011a5ca005c00280290036004408f812502fe0a6a008c005040a006c24b835b002209b4012829b02e6040a012c0050036004413686c70049005e3638005002200c400b8033094a09b400d829b09920ab4012c02502e60bbc128804a8067005400282ae802f005400282af0d8e00a400b85eb002a001416381d50272130401880a7017e006c10281710e121b740d281cc8063001417d40178066005c3638005005200f4018833317ca0c1c02685470b9e06c4353404d800a1fec064403d82e6012c002801700a2026a00bc0330d8e0054002802906ba00940b9804b002e494408f8005002200f4082801b040a0d6c15691e104d900f600282ee802f0d7401482f3007a18d40b986c7004a0be43e284f124de0b6400b800f022603b40858203017900f617f823b0fda0b72019c015000a00a4019835d05e618dc17f823b05ba04cc3e240338d8e00f42e7804d09ea00cc3fd865e809b00f42ae86c700520044019803117ca16848df8505120900f601986c7005217b42a380b4806705cc025809b000a014200ac04d005200cc06584bf00ee01942a385bd01a649b401e80150779019601480330f7d014600d829b040a0504177404d806600a410381d0807b00a42f4865502a900ce0028065018a4c7c00f8033011615a400294210f9e006c01493d48067031413d8005809a1b94002836b01d2007c045804d015a01c42b485510052004401981c7007a46fc31d805111621f3c6b38089009501460468050807b013401981c7000a0dac074801f011601c42b48f0f007900ce002836b01d2007c04580710ad200cc10d816b007b03f403d815c806700141b580e9003e02b403885690d9a0264002836b01d2007c04580710ad2050c09d804b05da0134073808d024e00f40194099800a0dac074801f011602b4038856900a202349d58f0b0e0d02361b88267094501461b586cd003d0136002836b00a10016026800500eb03a403b4005800a013404d80710aa200a40b981a9066606bc3638be50096504c2f588a1060e16943fd865f057e0bdc0808d530df61f8438384af02424eac1f692bb085d0016026807501d205cc025809b00e215a40028d530df2435c04682e9029a1182046c37b090a48241f14075809a01462a880770d5a0342026c0710ad20044026804b011a01d404e80710aa200a417c86c70c7617ac76f824700a24dd203ac08d009a01c42b485510022134404c80a506ba0be403a8887026e3b5c0d9816c814b012c008809d825a025a04cc0110d8e094a046c08d009a0ccc0bd408d809a012c01480710ad20044179809702b204ea026c01102e6025c026845f07b2077c09e8497058a04bc0388569007a108433e81270836436c3b8404d82e6004404b80710ad20e2402684210ea6117a026c1730712004404b845f02120e7c0f6838101860132038c55100520ac40aa86c70d5a169400f807107b204f499587e121b602340878388811b154415886c70d5a007c03b808d00e200a40aa85a5027a0f6499587e10df600f4114804a80e301c404682b10d8e1ab403b8459007a0572038c2b10d8e05ec2a8802902aa0ac436386ad0b4a01dc046808b26561f8486d801f23ce17fc473838b007a1fe41768071015e0262046c2b10d5a1b1c2a8802902aa1694046808b00ee007c2de809d085e124c05682b10d5a1b1c0458551005205542d286930fca1b84251891b02ba0dc4162817a813b4cac3f1870b02f653741768033071902361ec813d0bc21082045c20500ee022c08c808d0242435c3a18135123605ec1348110811b01dc09a803d02f5022e372804680f72abca104077894e029400886cb02f601dc16281b880ef05ec0a88011014a1b2c2a8802900f606e419e80b106d201dc2f385b50a4a4db41c5878b011602340c2929d095e04e422a900f202e3dc49be900480ef00a40ce80110ba246fca09809d204616840bb81f907aa158403b94cd019a3a42058c33d0aa200a400880d30b7a1efc06b926d20563b840b0918702ce0ef42d4947b017101ee0bd8011014a1b2c2a887f9090e02c488e80891af2014403d82ab03a101ee6bc802901ea01ec97140f5a04607d2044c0b10052022410e88570a22) (ReplayFast.packedGroup 6 0xc442848bfb181e300c0c7841b012a19b424980511f523a9c829924f0fd5005e01c8077236200bc03d8d7d005207cc00b8077236200bc03d81a303d20294915803d1afa002c072818f007601f41f280588077063402c909e807301dc8d8802f00f6006a015c5e3050a033a006c07700f60034007c7c31e2e196c01191d508d100360068077002e40540c6901c801b01dc03d8d7d001600cc7fd800d000648ec0a5900b059e403403a8c9318e6326c0cb8812801b196c806400b807201ec03b8843001a003c971802b0015003603d80771086011c1d591b709ae133404c800d0ff900e603d8077108600e48db8697013100e603b8039001e475c3ef80170cbd00e603d8077108635f41df92ef0066194c81b843f03ee003c97180ad23a21e9401c800b070a038a01cc313061a078201bc4f31e560634798403180060b8401880b705a22802017c02d088200e2016c02d08821f240d1806d296e467c0e28ed7011e03ec26a84cd00f20a5400b80290046212402d80c51672283c5938b3b12c203ac596402d80f6154a00ec1c502720a8c0b140038096019c001818b2005004e0318012803700a40ab401380523c5c8db85ea8017022400580450736134426684c48013004c004803f03a603940564013801200a400980ed0056011497d839b0fbe026426880d5001610941f98079075201ca009c02900263d2406d8009081e3d6c00d8d7d0d52007200dc01301b60024016801b0112002406d8013005a006c6b78d6d087a048c79781431e71006e6b78d6d031e066400d8092805b103c00980db001200a41d6808300523d247ad8d6f1ada002401b85e7018214bc00ecf4525de090c02e4013803a00bc06d80090316004c01680db005e062c0098029081e00241d680370bce10f407c4037808e02349194013805201a403f840f001200dc041844700760234009403b801200a42f585e71dd60acc00d403780720022017c009003a062c017803700731f2476b8194806f036c014806900fe0024223803709fa0ae40059140806f036c014806900fe0024775840d0016376c0cf818e805f036c0048049021500b603486a9075603e42669214803b036c00480490039004e044914080130024032801301ca037c7b58fab1f5e0f9c008818e802700240098fab1f5e0644794401380ca036c008802d0261002600980090141004e0098009801201940728011005b006c0d6401380ca002478b80b5017e026c04580e5017606b2004c0bf002600247a8801d828e3f82009c0650052008401180ed008247640098083022a4dac0a9844d003a059433a82f68027008429080230025009e41d80988013042c03280210a4202fc01480ed01e2002481b87c9088e00b40c88026805b02fc014802301da06d46b68d6f1e5e3d7400583a30a364e8c1358557010a07c497f80430179004e8ea83aa801302fc014800920b2004c0768f51028e032c02a4013804614bc03780650052194401681e700c2155c1cc8013007200ec0c193a3043203cc7f0402d8ca235f47668ecf005a403c223800b01ca0f24014908709ee3e1406e802f07d6006c050402d8792421c27b803702fa015c07280e11f0a45a4043870f0e2e1b5c37880c6801302fc004818d032200b4027905f01a2194481f814901ca3e22027c0bf0012064401680230a420194061804f0052034c0f380610aae0e6401c803b0199034e014904d204a05240728f78819b23cc9d183ff02bd00b60328029004203b47a2852f1ade35b40118d7d00f2007422391d91e5e0e8c94e93a3077a00b4269856301de408a00ec10b0082045407b811726d60074005844d017a147c3258dc2801302fc0149055001203b47a58027828a051c80291d91fb500262978d7d005241bc03286512066009c84780cd204603940088f81031e2e1c1f5824500360024849903523390336014906f211e19448198239170e08da013c6510046019401481e700c2155c1cc8013004e00e447983ff07d608649bc8fda80c30184907406580ca03940694065819a008c29080650f861f248ea810a81a700a406680d301da019478b40d3819a019435440d1805241e40c6906e819b01d4050d0b7212a0634854406580ea02842a3808300ca1984314813101be2422050c655029d01767938f43170e3d5a028c25d0a12426c836404b9e6e3cd40c68f3a8037012c00b80510036140403a80088037005c02580cd0a06008403a84cd00c60eac282810d0b3e028400d8029002e00840728387004600cc031844b088a18dc0c3811701c603fc02e40cd80ea0332067d1bf0b42157ca6640cd8096005c0048051a8e20082004c06301be00f41d580510012167426d88e280a3166491c88da8097012c02880170056148427c85db0caa0e64086859f0b3202ec2af8411019a037c70240cd882238141d4869708fa111c08580db0052008c46c8116819747647f040c98a02033a046c0830bb617740468336800307e400081fa818b002419f9394800b13a400240c38a9a0012049c093000902e60c980048017002c00240b584420012059cd830009028e05180048093012400240b188520012057c63f000902b64058004814f1a0c00240a588ce001204ec4790009026e6f08004813336d4002408d8e5a0012045cdab000902266d2800481071264002407b889e001203cc49b0009))) (q (ReplayFast.packedGroup 4 0xe3c1c88013004602e400c849727561c2436e853113d1006601189f6802f011c9198013000a006400e8107002e02440ad86f921ae00440198a7119c2386c1cf8cd2802f005c008401d803200cc00340198032006e0098001141d006600c82ed002602a400080ab167202c459d40198022001400bc38f072202e2004c003203500060018009010215540148000802b000c061401380060034004401180060022007c2f500a500060008020801b00a403a915b0a9e000c06480ae8017028c001c00d001601dc03d8003000a0044012800f0a2600d42e6400f80060034005800e80230f3c03c8410801f001400880b301b6009a001c07700f6002c007801b005a000c6be8143028a00dc01191d51b160072007c0e500160044006c04d001e00340118014801b01dc03d8d7d002e0b84009800d09c6326c0928a98802b005c006800b00ee01ec171852b002a47540a28143006d004e03a800f003e005c006807700f6002c00982e30a560eac0a281430032495403c8029004617ac8ea84071011004e6be8013003b006c018400f80ee01ec007801780ee01ec0268017061a007200bc07700f2468c21d922b099a46c4017807b034604ac036840d08fa0f3400b803900ea01ac01580a4807301dc81b807b0346029c8d1922b1afa002c266850f0052) (q (ReplayFast.packedGroup 3 0xe001818f00f2001400d803300520d6c00c812919a64eaca1f870701521bec0058db7012e249c5bd40078066017c04e8071001e04e400440058032000c0c7801b069a00a400294dd287e1c1c05486fb015600046db846b013e2ce2002c0011659000e0028033002a025c00980030ad2359c3ec86df1aae001a009c0050066008c0008954800b004400680050046251c00185690022004c1cf89e88027537417687070152436c055942113e9001600a8001000615a40098b2704962ce2001c003002e008c002801313c500160028019873e0042002c0170026008c4a380170026008c002812713d1001600b8011000a) (ReplayFast.packedGroup 0 0x440068003004600044b04003800a00cc001800719c1)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35879 : (runProg 6 (evenMask 217) (s35879,get4 s35879 0) p35879).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4189 := (m.poolC true [14, 19] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4433 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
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
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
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
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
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
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5922 := (m.poolC false [39] [12, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [43] [12, 60] 0 1 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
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
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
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
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [12] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6207 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6253 := (m.poolC false [10, 33] [12] 0 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6267 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6289 := (m.poolC false [10, 63] [12] 0 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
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
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h12 h20 h28 h44 h46 h56 h64 h72 h76 h79 h80 h99 h103 h104 h106 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u92 := (R u28 Z1413 28)
  have u29 := Z1466
  have u93 := Z1467
  have u35 := (R u99 Z1765 99)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s35879 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4162 u106 106),Z7341,(R u1 Z3 1)⟩,⟨(R u93 Z1070 93),(R (R Z5196 u20 20) u79 79),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1974 u104 104),Z5572,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2952,Z6210,Z2952,Z2952⟩⟩,⟨⟨(R u72 Z186 72),Z4366,Z7680,(R u72 Z186 72)⟩,⟨(R u72 Z1237 72),(R Z5276 u79 79),(R u72 Z1237 72),(R u72 Z1237 72)⟩,⟨(R u109 Z2358 109),Z5670,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3195,Z6442,Z3195,Z3195⟩⟩,⟨⟨Z459,(R Z4651 u106 106),Z459,Z459⟩,⟨(R u93 Z1486 93),(R Z5367 u20 20),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2553 113),(R Z5785 u56 56),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3456,Z6658,Z3456,Z3456⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5103,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1712,Z5464,Z1712,Z1712⟩,⟨Z2769,Z6022,Z2769,Z2769⟩,⟨Z3756,(R Z6994 u44 44),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4202 u79 79),(R Z7391 u64 64),(R u65 Z31 65)⟩,⟨Z1125,(R (R Z5215 u79 79) u106 106),Z1125,Z1125⟩,⟨(R u109 Z2122 109),Z5596,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3016,Z6256,Z3016,Z3016⟩⟩,⟨⟨(R u72 Z276 72),Z4422,(R Z7765 u64 64),(R u72 Z276 72)⟩,⟨(R u93 Z1287 93),(R Z5305 u79 79),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2420 109),(R Z5698 u56 56),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3261,Z6488,Z3261,Z3261⟩⟩,⟨⟨(R u12 Z513 12),Z4702,(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u29 Z1502 29),(R Z5389 u20 20),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 (R u99 Z2604 99) 113),(R Z5842 u106 106),(R u113 (R u99 Z2604 99) 113),(R u113 (R u99 Z2604 99) 113)⟩,⟨Z3503,Z6704,Z3503,Z3503⟩⟩,⟨⟨Z925,(R Z5123 u56 56),Z925,Z925⟩,⟨(R u103 (R u99 Z1797 99) 103),Z5497,(R u103 (R u99 Z1797 99) 103),(R u103 (R u99 Z1797 99) 103)⟩,⟨Z2785,(R Z6072 u104 104),Z2785,Z2785⟩,⟨Z3797,(R Z7106 u64 64),Z3797,Z3797⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4253 u20 20),(R Z7547 u44 44),(R u65 Z66 65)⟩,⟨Z1154,(R Z5234 u79 79),Z1154,Z1154⟩,⟨(R u99 Z2224 99),Z5619,(R u99 Z2224 99),(R u99 Z2224 99)⟩,⟨Z3043,Z6350,Z3043,Z3043⟩⟩,⟨⟨Z314,Z4470,Z7835,Z314⟩,⟨(R Z1357 u92 92),(R Z5326 u20 20),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u49 Z2497 49),(R Z5721 u56 56),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3305,Z6562,Z3305,Z3305⟩⟩,⟨⟨(R u12 Z567 12),(R (R Z5066 u79 79) u106 106),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u93 Z1534 93),Z5419,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2661,(R Z5871 u56 56),Z2661,Z2661⟩,⟨Z3613,(R Z6798 u104 104),Z3613,Z3613⟩⟩,⟨⟨Z968,(R Z5144 u56 56),Z968,Z968⟩,⟨(R u99 Z1852 99),Z5519,(R u99 Z1852 99),(R u99 Z1852 99)⟩,⟨Z2828,Z6120,Z2828,Z2828⟩,⟨Z3852,Z7178,Z3852,Z3852⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4311 u20 20),(R Z7614 u44 44),(R u65 Z117 65)⟩,⟨Z1199,(R (R Z5254 u56 56) u79 79),Z1199,Z1199⟩,⟨(R u109 Z2313 109),Z5646,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u124 (R Z3101 u92 92) 124),Z6402,(R u124 (R Z3101 u92 92) 124),(R u124 (R Z3101 u92 92) 124)⟩⟩,⟨⟨(R u72 Z385 72),Z4535,(R u72 Z385 72),(R u72 Z385 72)⟩,⟨(R Z1410 u92 92),(R Z5346 u20 20),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u113 (R Z2521 u97 97) 113),(R Z5749 u56 56),(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩,⟨Z3339,(R Z6622 u104 104),Z3339,Z3339⟩⟩,⟨⟨(R u80 Z708 80),(R (R Z5084 u20 20) u56 56),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1583 93),Z5441,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2714 113),Z5989,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3694,Z6869,Z3694,Z3694⟩⟩,⟨⟨Z1019,(R Z5173 u106 106),Z1019,Z1019⟩,⟨Z1931,Z5540,Z1931,Z1931⟩,⟨Z2884,(R Z6166 u64 64),Z2884,Z2884⟩,⟨Z3882,(R (R Z7265 u44 44) u104 104),Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4170,Z7357,(R u1 Z11 1)⟩,⟨(R u93 Z1083 93),(R (R (R Z5201 u20 20) u79 79) u106 106),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u103 (R u99 Z2016 99) 103),(R Z5577 u56 56),(R u103 (R u99 Z2016 99) 103),(R u103 (R u99 Z2016 99) 103)⟩,⟨(R Z2968 u60 60),Z6218,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R u65 Z221 65),Z4377,(R Z7743 u104 104),(R u65 Z221 65)⟩,⟨Z1242,(R Z5283 u79 79),Z1242,Z1242⟩,⟨(R u109 Z2365 109),Z5675,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3207,Z6454,Z3207,Z3207⟩⟩,⟨⟨(R u12 Z475 12),(R (R Z4659 u56 56) u106 106),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u93 Z1490 93),(R Z5372 u20 20),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2557 113),(R (R Z5798 u56 56) u106 106),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3463,(R Z6672 u64 64),Z3463,Z3463⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5108 u106 106),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1735,Z5471,Z1735,Z1735⟩,⟨Z2773,Z6030,Z2773,Z2773⟩,⟨Z3761,(R Z7016 u44 44),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4210 u79 79),(R Z7500 u64 64),(R u1 Z37 1)⟩,⟨Z1136,(R Z5220 u79 79),Z1136,Z1136⟩,⟨Z2156,(R Z5601 u106 106),Z2156,Z2156⟩,⟨(R u124 Z3028 124),(R Z6267 u44 44),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R u72 Z284 72),(R Z4442 u106 106),(R (R (R Z7802 u44 44) u64 64) u104 104),(R u72 Z284 72)⟩,⟨Z1307,(R Z5312 u79 79),Z1307,Z1307⟩,⟨(R (R (R Z2457 u16 16) u44 44) u46 46),(R Z5704 u56 56),(R (R (R Z2457 u16 16) u44 44) u46 46),(R (R (R Z2457 u16 16) u44 44) u46 46)⟩,⟨Z3293,(R Z6538 u104 104),Z3293,Z3293⟩⟩,⟨⟨(R u12 Z522 12),(R Z4715 u56 56),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u29 Z1506 29),(R (R Z5401 u20 20) u106 106),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2614 113),(R (R Z5848 u56 56) u106 106),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3528,(R Z6741 u44 44),Z3528,Z3528⟩⟩,⟨⟨Z929,Z5128,Z929,Z929⟩,⟨(R u103 (R u99 Z1809 99) 103),Z5502,(R u103 (R u99 Z1809 99) 103),(R u103 (R u99 Z1809 99) 103)⟩,⟨Z2805,Z6080,Z2805,Z2805⟩,⟨Z3813,(R Z7129 u104 104),Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4266 u20 20),(R Z7563 u64 64),(R u65 Z70 65)⟩,⟨Z1164,(R Z5238 u79 79),Z1164,Z1164⟩,⟨(R u99 Z2233 99),Z5624,(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨(R u124 Z3079 124),Z6362,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z4495,(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨(R u28 Z1363 28),(R Z5330 u20 20),(R u28 Z1363 28),(R u28 Z1363 28)⟩,⟨(R u49 Z2503 49),(R Z5733 u106 106),(R u49 Z2503 49),(R u49 Z2503 49)⟩,⟨(R u124 Z3309 124),(R Z6567 u64 64),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),(R Z5071 u79 79),(R (R (R u12 Z587 12) u16 16) u44 44),(R (R (R u12 Z587 12) u16 16) u44 44)⟩,⟨(R u29 Z1554 29),Z5425,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2667,Z5954,Z2667,Z2667⟩,⟨Z3618,(R Z6822 u44 44),Z3618,Z3618⟩⟩,⟨⟨Z972,(R Z5150 u106 106),Z972,Z972⟩,⟨Z1859,Z5523,Z1859,Z1859⟩,⟨(R u103 Z2832 103),(R Z6138 u104 104),(R u103 Z2832 103),(R u103 Z2832 103)⟩,⟨Z3861,(R Z7207 u104 104),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),Z4319,(R Z7626 u64 64),(R u99 (R u65 Z127 65) 99)⟩,⟨(R (R (R Z1224 u8 8) u20 20) u56 56),(R Z5259 u79 79),(R (R (R Z1224 u8 8) u20 20) u56 56),(R (R (R Z1224 u8 8) u20 20) u56 56)⟩,⟨(R u109 Z2317 109),Z5653,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3105,(R Z6418 u104 104),Z3105,Z3105⟩⟩,⟨⟨(R u80 (R u72 Z393 72) 80),Z4547,(R u80 (R u72 Z393 72) 80),(R u80 (R u72 Z393 72) 80)⟩,⟨(R u28 (R u12 Z1416 12) 28),(R Z5351 u20 20),(R u28 (R u12 Z1416 12) 28),(R u28 (R u12 Z1416 12) 28)⟩,⟨(R u49 Z2525 49),(R Z5757 u56 56),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3357,(R Z6630 u44 44),Z3357,Z3357⟩⟩,⟨⟨(R Z745 u16 16),Z5089,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R Z1604 u79 79),Z5448,(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨Z2734,(R Z6000 u104 104),Z2734,Z2734⟩,⟨Z3710,(R Z6880 u64 64),Z3710,Z3710⟩⟩,⟨⟨Z1027,(R Z5179 u56 56),Z1027,Z1027⟩,⟨Z1940,Z5546,Z1940,Z1940⟩,⟨(R Z2890 u104 104),Z6180,(R Z2890 u104 104),(R Z2890 u104 104)⟩,⟨(R Z4123 u79 79),(R Z7273 u44 44),(R Z4123 u79 79),(R Z4123 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4182,(R Z7371 u104 104),(R u65 Z20 65)⟩,⟨Z1102,(R (R Z5206 u20 20) u79 79),Z1102,Z1102⟩,⟨(R (R u103 Z2027 103) u104 104),Z5586,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨Z2979,(R Z6232 u64 64),Z2979,Z2979⟩⟩,⟨⟨Z247,Z4385,(R Z7749 u44 44),Z247⟩,⟨(R u72 Z1246 72),(R (R (R Z5294 u56 56) u79 79) u106 106),(R u72 Z1246 72),(R u72 Z1246 72)⟩,⟨(R u45 Z2386 45),(R Z5688 u106 106),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R Z3234 u64 64),(R Z6466 u44 44),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z502,Z4675,Z502,Z502⟩,⟨(R u93 Z1494 93),(R Z5377 u20 20),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2576 49),Z5805,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3489,Z6680,Z3489,Z3489⟩⟩,⟨⟨(R Z906 u20 20),Z5113,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1751,Z5479,Z1751,Z1751⟩,⟨Z2777,Z6048,Z2777,Z2777⟩,⟨Z3765,Z7029,Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4231 u79 79),(R Z7523 u104 104),(R u1 Z42 1)⟩,⟨Z1144,(R Z5224 u79 79),Z1144,Z1144⟩,⟨(R (R Z2162 u44 44) u46 46),Z5606,(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨(R u124 Z3032 124),Z6274,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R u72 Z288 72),Z4450,(R (R Z7811 u64 64) u104 104),(R u72 Z288 72)⟩,⟨(R u28 Z1323 28),(R Z5316 u20 20),(R u28 Z1323 28),(R u28 Z1323 28)⟩,⟨(R u80 Z2471 80),Z5711,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨(R u124 Z3297 124),(R Z6544 u44 44),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨Z554,(R (R Z5057 u20 20) u79 79),Z554,Z554⟩,⟨(R u29 Z1510 29),(R Z5407 u20 20),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨Z2628,Z5855,Z2628,Z2628⟩,⟨Z3547,Z6758,Z3547,Z3547⟩⟩,⟨⟨Z933,(R Z5134 u56 56),Z933,Z933⟩,⟨Z1831,Z5509,Z1831,Z1831⟩,⟨Z2817,Z6088,Z2817,Z2817⟩,⟨Z3822,(R Z7148 u104 104),Z3822,Z3822⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4278 u20 20),(R Z7577 u64 64),(R u1 Z89 1)⟩,⟨Z1181,(R (R Z5243 u56 56) u79 79),Z1181,Z1181⟩,⟨(R u124 Z2276 124),(R Z5636 u106 106),(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u124 Z3084 124),Z6380,(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨(R u103 (R u72 Z333 72) 103),Z4510,(R u103 (R u72 Z333 72) 103),(R u103 (R u72 Z333 72) 103)⟩,⟨(R u28 Z1370 28),(R (R Z5336 u20 20) u56 56),(R u28 Z1370 28),(R u28 Z1370 28)⟩,⟨(R u113 Z2508 113),Z5738,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3319,(R Z6606 u104 104),Z3319,Z3319⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z5075 u20 20),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1564 29),Z5431,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u124 Z2672 124),Z5962,(R u124 Z2672 124),(R u124 Z2672 124)⟩,⟨Z3635,(R (R Z6856 u44 44) u104 104),Z3635,Z3635⟩⟩,⟨⟨Z982,Z5155,Z982,Z982⟩,⟨(R u109 Z1905 109),(R Z5528 u56 56),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2868,Z6146,Z2868,Z2868⟩,⟨Z3874,Z7228,Z3874,Z3874⟩⟩⟩,⟨⟨⟨Z141,Z4330,(R Z7651 u64 64),Z141⟩,⟨Z1229,(R (R Z5264 u56 56) u79 79),Z1229,Z1229⟩,⟨(R u109 Z2321 109),Z5658,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6426,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4574 u56 56),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1468 29),(R Z5357 u20 20),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u49 Z2529 49),(R Z5772 u106 106),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3382,(R Z6638 u44 44),Z3382,Z3382⟩⟩,⟨⟨Z750,Z5093,Z750,Z750⟩,⟨(R u80 Z1640 80),Z5453,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2754,Z6006,Z2754,Z2754⟩,⟨Z3718,(R Z6925 u44 44),Z3718,Z3718⟩⟩,⟨⟨(R Z1036 u92 92),Z5185,(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1956,(R Z5552 u106 106),Z1956,Z1956⟩,⟨(R u49 Z2895 49),Z6193,(R u49 Z2895 49),(R u49 Z2895 49)⟩,⟨Z4137,Z7285,Z4137,Z4137⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4190 u20 20) u79 79),(R Z7378 u44 44),(R u65 Z25 65)⟩,⟨Z1111,(R Z5210 u79 79),Z1111,Z1111⟩,⟨Z2083,(R Z5591 u106 106),Z2083,Z2083⟩,⟨Z2990,Z6246,Z2990,Z2990⟩⟩,⟨⟨Z267,(R Z4406 u56 56),Z7757,Z267⟩,⟨(R u29 Z1255 29),(R (R Z5299 u56 56) u79 79),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2409 109),Z5693,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3246,Z6474,Z3246,Z3246⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4687,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R u93 Z1498 93),(R Z5384 u20 20),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2588 49),(R Z5812 u56 56),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3496,Z6684,Z3496,Z3496⟩⟩,⟨⟨Z921,Z5117,Z921,Z921⟩,⟨(R Z1761 u97 97),(R Z5492 u106 106),(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨Z2781,Z6056,Z2781,Z2781⟩,⟨Z3774,Z7056,Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4239 u56 56) u79 79),(R Z7543 u104 104),(R u65 Z62 65)⟩,⟨Z1148,(R Z5229 u79 79),Z1148,Z1148⟩,⟨(R u99 Z2217 99),(R Z5613 u56 56),(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨Z3037,Z6284,Z3037,Z3037⟩⟩,⟨⟨Z292,Z4463,(R Z7825 u44 44),Z292⟩,⟨Z1353,(R Z5321 u20 20),Z1353,Z1353⟩,⟨(R Z2482 u104 104),Z5716,(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨(R u124 Z3301 124),Z6552,(R u124 Z3301 124),(R u124 Z3301 124)⟩⟩,⟨⟨(R (R Z561 u76 76) u79 79),(R Z5061 u79 79),(R (R Z561 u76 76) u79 79),(R (R Z561 u76 76) u79 79)⟩,⟨(R u93 Z1530 93),(R (R Z5413 u20 20) u56 56),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R (R Z2652 u20 20) u60 60),Z5862,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩,⟨Z3589,(R Z6772 u44 44),Z3589,Z3589⟩⟩,⟨⟨(R Z958 u20 20),Z5139,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R (R Z1840 u35 35) u44 44),(R Z5514 u106 106),(R (R Z1840 u35 35) u44 44),(R (R Z1840 u35 35) u44 44)⟩,⟨(R u103 Z2821 103),Z6106,(R u103 Z2821 103),(R u103 Z2821 103)⟩,⟨Z3842,(R Z7166 u64 64),Z3842,Z3842⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4297 u20 20) u56 56),(R (R Z7605 u44 44) u104 104),(R u1 Z100 1)⟩,⟨Z1195,(R Z5248 u79 79),Z1195,Z1195⟩,⟨(R u45 Z2304 45),Z5641,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R u124 Z3092 124),Z6392,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R u72 Z380 72),(R Z4526 u106 106),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1406,(R Z5341 u20 20),Z1406,Z1406⟩,⟨(R u113 Z2514 113),(R Z5743 u56 56),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3328,(R Z6614 u104 104),Z3328,Z3328⟩⟩,⟨⟨(R Z692 u16 16),(R Z5079 u20 20),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1568 29),(R Z5436 u106 106),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2681,Z5978,Z2681,Z2681⟩,⟨Z3656,(R Z6864 u44 44),Z3656,Z3656⟩⟩,⟨⟨Z986,(R Z5161 u56 56),Z986,Z986⟩,⟨Z1924,Z5533,Z1924,Z1924⟩,⟨Z2875,Z6154,Z2875,Z2875⟩,⟨Z3878,(R Z7249 u104 104),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u72 Z174 72),Z4350,(R Z7667 u44 44),(R u72 Z174 72)⟩,⟨(R u72 Z1233 72),(R Z5271 u79 79),(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨(R u109 Z2325 109),(R Z5665 u106 106),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3176,Z6434,Z3176,Z3176⟩⟩,⟨⟨(R u65 Z441 65),Z4602,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1476 29),(R Z5362 u20 20),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u113 Z2549 113),Z5778,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3451,(R (R Z6651 u44 44) u64 64),Z3451,Z3451⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),(R Z5098 u56 56),(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨(R Z1654 u92 92),Z5459,(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨Z2762,Z6014,Z2762,Z2762⟩,⟨Z3735,(R Z6964 u44 44),Z3735,Z3735⟩⟩,⟨⟨(R Z1040 u92 92),Z5192,(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1969,Z5558,Z1969,Z1969⟩,⟨(R u113 Z2933 113),(R Z6204 u104 104),(R u113 Z2933 113),(R u113 Z2933 113)⟩,⟨Z4146,Z7320,Z4146,Z4146⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4163 u106 106),(R Z7354 u104 104),(R u1 Z6 1)⟩,⟨(R u93 Z1076 93),(R (R Z5197 u20 20) u79 79),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1975,(R Z5573 u56 56),Z1975,Z1975⟩,⟨Z2953,Z6212,Z2953,Z2953⟩⟩,⟨⟨(R Z191 u76 76),Z4370,(R Z7684 u64 64),(R Z191 u76 76)⟩,⟨(R u72 Z1239 72),(R (R Z5278 u79 79) u106 106),(R u72 Z1239 72),(R u72 Z1239 72)⟩,⟨(R u109 Z2359 109),Z5671,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3199,Z6444,Z3199,Z3199⟩⟩,⟨⟨Z465,(R Z4654 u106 106),Z465,Z465⟩,⟨(R u93 Z1487 93),(R Z5368 u20 20),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2554 113),Z5788,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3458,Z6660,Z3458,Z3458⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5104,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1723,(R Z5466 u106 106),Z1723,Z1723⟩,⟨Z2770,Z6024,Z2770,Z2770⟩,⟨Z3758,(R Z7000 u64 64),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),(R Z4203 u79 79),(R Z7493 u104 104),(R (R u65 Z34 65) u97 97)⟩,⟨Z1132,(R Z5216 u79 79),Z1132,Z1132⟩,⟨(R u109 Z2128 109),Z5597,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z3018,(R Z6262 u104 104),Z3018,Z3018⟩⟩,⟨⟨(R u72 Z277 72),Z4426,(R (R Z7797 u44 44) u104 104),(R u72 Z277 72)⟩,⟨(R u93 Z1292 93),(R Z5306 u79 79),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z5700,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3263,(R Z6490 u64 64),Z3263,Z3263⟩⟩,⟨⟨(R u12 Z517 12),Z4703,(R u12 Z517 12),(R u12 Z517 12)⟩,⟨(R u29 Z1503 29),(R (R Z5397 u20 20) u106 106),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2605 113),(R (R Z5843 u56 56) u106 106),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3505,(R Z6708 u64 64),Z3505,Z3505⟩⟩,⟨⟨Z926,Z5125,Z926,Z926⟩,⟨(R u103 (R u99 Z1798 99) 103),Z5498,(R u103 (R u99 Z1798 99) 103),(R u103 (R u99 Z1798 99) 103)⟩,⟨Z2786,(R Z6074 u44 44),Z2786,Z2786⟩,⟨Z3799,(R Z7110 u104 104),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4254 u20 20),(R (R Z7551 u44 44) u64 64),(R u65 Z67 65)⟩,⟨Z1155,(R Z5235 u79 79),Z1155,Z1155⟩,⟨Z2225,Z5620,Z2225,Z2225⟩,⟨Z3044,Z6352,Z3044,Z3044⟩⟩,⟨⟨Z317,Z4474,Z7844,Z317⟩,⟨Z1358,(R Z5327 u20 20),Z1358,Z1358⟩,⟨(R u49 Z2499 49),Z5723,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3306,Z6564,Z3306,Z3306⟩⟩,⟨⟨(R u28 (R u12 Z568 12) 28),(R Z5067 u79 79),(R u28 (R u12 Z568 12) 28),(R u28 (R u12 Z568 12) 28)⟩,⟨(R u93 Z1535 93),Z5420,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u124 Z2662 124),(R Z5922 u104 104),(R u124 Z2662 124),(R u124 Z2662 124)⟩,⟨Z3614,(R Z6799 u44 44),Z3614,Z3614⟩⟩,⟨⟨Z969,Z5146,Z969,Z969⟩,⟨(R u99 Z1853 99),Z5520,(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨(R u103 Z2829 103),Z6122,(R u103 Z2829 103),(R u103 Z2829 103)⟩,⟨Z3854,(R Z7180 u104 104),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z4313,(R (R Z7617 u44 44) u64 64),(R u99 (R u65 Z118 65) 99)⟩,⟨Z1200,(R Z5256 u79 79),Z1200,Z1200⟩,⟨(R u109 Z2314 109),(R Z5648 u56 56),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u124 (R Z3102 u92 92) 124),Z6404,(R u124 (R Z3102 u92 92) 124),(R u124 (R Z3102 u92 92) 124)⟩⟩,⟨⟨(R u80 (R u72 Z387 72) 80),(R Z4538 u56 56),(R u80 (R u72 Z387 72) 80),(R u80 (R u72 Z387 72) 80)⟩,⟨(R Z1411 u92 92),(R Z5347 u20 20),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨Z2522,Z5752,Z2522,Z2522⟩,⟨Z3341,(R Z6624 u104 104),Z3341,Z3341⟩⟩,⟨⟨(R u80 Z712 80),(R Z5086 u20 20),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u93 Z1590 93),Z5442,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2719 113),Z5990,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3699,Z6872,Z3699,Z3699⟩⟩,⟨⟨Z1021,(R (R Z5174 u56 56) u106 106),Z1021,Z1021⟩,⟨Z1934,Z5541,Z1934,Z1934⟩,⟨(R Z2887 u104 104),Z6170,(R Z2887 u104 104),(R Z2887 u104 104)⟩,⟨Z3885,(R Z7266 u104 104),Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4171,Z7360,(R u1 Z16 1)⟩,⟨(R u93 Z1088 93),(R (R Z5202 u20 20) u79 79),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u103 (R u99 Z2020 99) 103),Z5579,(R u103 (R u99 Z2020 99) 103),(R u103 (R u99 Z2020 99) 103)⟩,⟨(R Z2970 u60 60),Z6222,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u65 Z226 65),Z4378,(R Z7746 u104 104),(R u65 Z226 65)⟩,⟨(R u72 Z1243 72),(R Z5284 u79 79),(R u72 Z1243 72),(R u72 Z1243 72)⟩,⟨Z2382,(R Z5676 u56 56),Z2382,Z2382⟩,⟨Z3208,Z6456,Z3208,Z3208⟩⟩,⟨⟨Z476,(R Z4666 u106 106),Z476,Z476⟩,⟨(R u93 Z1491 93),(R Z5373 u20 20),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2558 113),(R Z5801 u106 106),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3465,Z6674,Z3465,Z3465⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5109,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1736,Z5472,Z1736,Z1736⟩,⟨Z2774,Z6034,Z2774,Z2774⟩,⟨Z3762,(R Z7017 u44 44),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4211 u79 79),(R Z7504 u104 104),(R u1 Z38 1)⟩,⟨Z1140,(R Z5221 u79 79),Z1140,Z1140⟩,⟨(R (R Z2157 u44 44) u46 46),Z5602,(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨(R u124 Z3029 124),(R Z6268 u44 44),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R u72 Z285 72),Z4445,(R Z7803 u104 104),(R u72 Z285 72)⟩,⟨(R u28 Z1310 28),(R Z5313 u20 20),(R u28 Z1310 28),(R u28 Z1310 28)⟩,⟨(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),Z5707,(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64)⟩,⟨Z3294,(R Z6540 u104 104),Z3294,Z3294⟩⟩,⟨⟨Z524,(R Z4718 u56 56),Z524,Z524⟩,⟨(R u29 Z1507 29),(R Z5403 u20 20),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 (R u99 Z2615 99) 113),(R (R Z5849 u56 56) u106 106),(R u113 (R u99 Z2615 99) 113),(R u113 (R u99 Z2615 99) 113)⟩,⟨Z3531,Z6754,Z3531,Z3531⟩⟩,⟨⟨Z930,Z5129,Z930,Z930⟩,⟨(R u99 (R Z1815 u97 97) 99),(R Z5504 u56 56),(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,⟨(R (R Z2810 u39 39) u56 56),Z6082,(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩,⟨Z3816,(R Z7130 u44 44),Z3816,Z3816⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4270 u20 20),(R Z7570 u104 104),(R u65 Z71 65)⟩,⟨Z1165,(R (R Z5240 u79 79) u106 106),Z1165,Z1165⟩,⟨(R u99 Z2235 99),(R Z5632 u106 106),(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨(R u124 Z3080 124),(R Z6374 u44 44),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u72 Z329 72),(R Z4498 u56 56),(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R u28 Z1364 28),(R Z5331 u20 20),(R u28 Z1364 28),(R u28 Z1364 28)⟩,⟨(R u49 Z2505 49),(R (R Z5734 u56 56) u106 106),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3314,(R Z6568 u64 64),Z3314,Z3314⟩⟩,⟨⟨Z618,(R Z5072 u79 79),Z618,Z618⟩,⟨(R u29 Z1555 29),(R Z5427 u56 56),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u124 Z2668 124),Z5956,(R u124 Z2668 124),(R u124 Z2668 124)⟩,⟨Z3619,(R Z6841 u44 44),Z3619,Z3619⟩⟩,⟨⟨Z979,Z5151,Z979,Z979⟩,⟨(R Z1870 u104 104),(R Z5525 u106 106),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u103 Z2833 103),(R Z6140 u104 104),(R u103 Z2833 103),(R u103 Z2833 103)⟩,⟨Z3866,(R Z7208 u44 44),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4322,(R Z7629 u64 64),(R u65 Z128 65)⟩,⟨(R (R (R Z1226 u8 8) u20 20) u56 56),(R (R Z5261 u79 79) u106 106),(R (R (R Z1226 u8 8) u20 20) u56 56),(R (R (R Z1226 u8 8) u20 20) u56 56)⟩,⟨(R u109 Z2318 109),Z5654,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z6420 u104 104),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u80 (R u72 Z396 72) 80),Z4550,(R u80 (R u72 Z396 72) 80),(R u80 (R u72 Z396 72) 80)⟩,⟨(R u28 (R u12 Z1419 12) 28),(R Z5352 u20 20),(R u28 (R u12 Z1419 12) 28),(R u28 (R u12 Z1419 12) 28)⟩,⟨(R u49 Z2526 49),Z5760,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3359,(R Z6632 u44 44),Z3359,Z3359⟩⟩,⟨⟨(R Z746 u16 16),Z5090,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1606,Z5449,Z1606,Z1606⟩,⟨Z2742,(R Z6001 u44 44),Z2742,Z2742⟩,⟨Z3712,(R Z6894 u44 44),Z3712,Z3712⟩⟩,⟨⟨Z1028,Z5181,Z1028,Z1028⟩,⟨Z1943,(R Z5547 u56 56),Z1943,Z1943⟩,⟨(R Z2891 u104 104),Z6182,(R Z2891 u104 104),(R Z2891 u104 104)⟩,⟨(R Z4126 u20 20),(R (R Z7277 u44 44) u64 64),(R Z4126 u20 20),(R Z4126 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4186,(R Z7372 u104 104),(R u65 Z21 65)⟩,⟨Z1105,(R (R Z5207 u20 20) u79 79),Z1105,Z1105⟩,⟨Z2041,Z5587,Z2041,Z2041⟩,⟨(R u124 Z2983 124),Z6238,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨Z256,Z4386,(R Z7750 u44 44),Z256⟩,⟨(R u72 Z1247 72),(R (R Z5296 u79 79) u106 106),(R u72 Z1247 72),(R u72 Z1247 72)⟩,⟨(R u45 Z2394 45),(R (R Z5689 u56 56) u106 106),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R Z3235 u64 64),(R Z6468 u44 44),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R Z506 u76 76),(R Z4678 u56 56),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u93 Z1495 93),(R (R Z5378 u20 20) u56 56),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2577 49),Z5806,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3491,Z6681,Z3491,Z3491⟩⟩,⟨⟨(R Z907 u20 20),Z5114,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1757,Z5480,Z1757,Z1757⟩,⟨Z2778,Z6050,Z2778,Z2778⟩,⟨Z3767,(R Z7030 u64 64),Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4234 u79 79),(R Z7524 u44 44),(R u1 Z43 1)⟩,⟨Z1145,(R Z5225 u79 79),Z1145,Z1145⟩,⟨Z2189,Z5607,Z2189,Z2189⟩,⟨(R u124 Z3033 124),Z6276,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R u72 Z289 72),Z4451,(R (R Z7814 u64 64) u104 104),(R u72 Z289 72)⟩,⟨Z1327,(R Z5317 u20 20),Z1327,Z1327⟩,⟨(R u80 Z2474 80),Z5712,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3298,Z6546,Z3298,Z3298⟩⟩,⟨⟨Z558,(R Z5058 u79 79),Z558,Z558⟩,⟨(R u93 Z1527 93),(R (R Z5408 u20 20) u56 56),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R Z2649 u56 56) u60 60),Z5856,(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩,⟨Z3555,(R Z6763 u64 64),Z3555,Z3555⟩⟩,⟨⟨Z934,Z5136,Z934,Z934⟩,⟨Z1834,Z5510,Z1834,Z1834⟩,⟨Z2818,Z6090,Z2818,Z2818⟩,⟨Z3823,(R (R Z7151 u64 64) u104 104),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4290 u20 20),(R Z7589 u104 104),(R u1 Z90 1)⟩,⟨Z1183,(R Z5245 u79 79),Z1183,Z1183⟩,⟨(R u124 Z2285 124),(R Z5637 u106 106),(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R u124 Z3086 124),Z6382,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R u103 (R u72 Z336 72) 103),Z4511,(R u103 (R u72 Z336 72) 103),(R u103 (R u72 Z336 72) 103)⟩,⟨Z1376,(R Z5338 u20 20),Z1376,Z1376⟩,⟨(R u113 Z2510 113),(R Z5739 u56 56),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3320,(R Z6608 u104 104),Z3320,Z3320⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5076 u20 20),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1565 29),Z5432,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2673,Z5966,Z2673,Z2673⟩,⟨Z3639,(R Z6858 u104 104),Z3639,Z3639⟩⟩,⟨⟨Z983,Z5156,Z983,Z983⟩,⟨(R u109 Z1906 109),Z5530,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2870,Z6148,Z2870,Z2870⟩,⟨Z3875,(R Z7231 u44 44),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),Z4334,(R (R Z7660 u44 44) u104 104),(R u12 Z156 12)⟩,⟨(R u72 Z1230 72),(R Z5266 u79 79),(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨(R u109 Z2322 109),(R Z5659 u56 56),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6428,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u1 Z420 1),Z4587,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u29 Z1471 29),(R Z5358 u20 20),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u49 Z2530 49),(R Z5773 u106 106),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3385,(R Z6640 u44 44),Z3385,Z3385⟩⟩,⟨⟨(R u80 (R u72 Z817 72) 80),(R Z5095 u106 106),(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨(R u80 Z1642 80),Z5454,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R Z2755 u56 56),Z6008,(R Z2755 u56 56),(R Z2755 u56 56)⟩,⟨Z3719,(R Z6951 u104 104),Z3719,Z3719⟩⟩,⟨⟨(R Z1037 u92 92),Z5186,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1957,Z5553,Z1957,Z1957⟩,⟨(R u49 Z2907 49),Z6194,(R u49 Z2907 49),(R u49 Z2907 49)⟩,⟨Z4138,(R Z7291 u64 64),Z4138,Z4138⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4194 u79 79),(R (R Z7382 u44 44) u64 64),(R u65 Z26 65)⟩,⟨Z1114,(R Z5211 u79 79),Z1114,Z1114⟩,⟨(R u45 Z2084 45),Z5592,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2997 u106 106),Z6248,(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨(R Z269 u8 8),Z4414,Z7760,(R Z269 u8 8)⟩,⟨Z1278,(R Z5301 u79 79),Z1278,Z1278⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z5694 u56 56),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3258,Z6476,Z3258,Z3258⟩⟩,⟨⟨(R Z510 u106 106),Z4691,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u93 Z1499 93),(R Z5385 u20 20),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2590 49),(R Z5813 u56 56),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3498,(R Z6688 u64 64),Z3498,Z3498⟩⟩,⟨⟨Z922,Z5118,Z922,Z922⟩,⟨(R (R Z1762 u97 97) u106 106),(R Z5493 u106 106),(R (R Z1762 u97 97) u106 106),(R (R Z1762 u97 97) u106 106)⟩,⟨Z2782,Z6062,Z2782,Z2782⟩,⟨Z3793,Z7064,Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4246 u79 79),(R Z7544 u104 104),(R u65 Z63 65)⟩,⟨Z1149,(R Z5230 u79 79),Z1149,Z1149⟩,⟨Z2219,Z5615,Z2219,Z2219⟩,⟨Z3038,Z6288,Z3038,Z3038⟩⟩,⟨⟨Z293,Z4466,(R (R Z7826 u44 44) u64 64),Z293⟩,⟨(R Z1354 u92 92),(R Z5322 u20 20),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u49 Z2490 49),(R Z5718 u106 106),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u124 Z3302 124),Z6554,(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩,⟨⟨(R Z562 u76 76),(R Z5062 u79 79),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1531 93),(R (R Z5414 u20 20) u56 56),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R (R Z2653 u20 20) u56 56) u60 60),(R Z5864 u56 56),(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R (R Z2653 u20 20) u56 56) u60 60)⟩,⟨Z3591,Z6773,Z3591,Z3591⟩⟩,⟨⟨(R Z959 u20 20),(R Z5141 u106 106),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u99 Z1846 99),Z5515,(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨Z2822,Z6108,Z2822,Z2822⟩,⟨Z3843,(R Z7169 u64 64),Z3843,Z3843⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4298 u20 20) u56 56),(R Z7608 u104 104),(R u1 Z102 1)⟩,⟨Z1196,(R Z5249 u79 79),Z1196,Z1196⟩,⟨(R u45 Z2305 45),Z5642,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u124 Z3095 124),Z6396,(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),(R Z4527 u106 106),(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R Z1407 u92 92),(R Z5342 u20 20),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u113 Z2515 113),Z5745,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3331,(R Z6616 u104 104),Z3331,Z3331⟩⟩,⟨⟨(R (R Z693 u16 16) u46 46),(R (R Z5081 u20 20) u106 106),(R (R Z693 u16 16) u46 46),(R (R Z693 u16 16) u46 46)⟩,⟨(R u29 Z1569 29),Z5437,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2682 49),Z5980,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3672,(R Z6865 u44 44),Z3672,Z3672⟩⟩,⟨⟨Z988,Z5163,Z988,Z988⟩,⟨Z1925,(R Z5535 u106 106),Z1925,Z1925⟩,⟨Z2877,Z6156,Z2877,Z2877⟩,⟨Z3879,(R Z7250 u44 44),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u72 Z179 72),Z4351,(R Z7668 u44 44),(R u72 Z179 72)⟩,⟨Z1234,(R Z5272 u79 79),Z1234,Z1234⟩,⟨(R u109 Z2326 109),Z5666,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R (R Z3181 u46 46) u64 64),Z6436,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4606 u56 56),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1483 29),(R Z5363 u20 20),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u113 Z2550 113),Z5781,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3452,(R (R Z6652 u44 44) u64 64),Z3452,Z3452⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u79 79) 80),Z5100,(R u80 (R (R Z826 u76 76) u79 79) 80),(R u80 (R (R Z826 u76 76) u79 79) 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5460 u56 56),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2763,Z6016,Z2763,Z2763⟩,⟨Z3737,(R Z6970 u64 64),Z3737,Z3737⟩⟩,⟨⟨(R Z1041 u92 92),(R (R Z5193 u20 20) u79 79),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨(R Z1971 u104 104),(R (R Z5568 u56 56) u106 106),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u113 Z2939 113),(R Z6206 u44 44),(R u113 Z2939 113),(R u113 Z2939 113)⟩,⟨Z4147,Z7322,Z4147,Z4147⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4166,(R Z7355 u44 44),(R u1 Z7 1)⟩,⟨(R u93 Z1077 93),(R (R Z5198 u20 20) u79 79),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1976 u104 104),Z5575,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2963,Z6214,Z2963,Z2963⟩⟩,⟨⟨Z194,Z4373,(R Z7687 u64 64),Z194⟩,⟨Z1240,(R Z5279 u79 79),Z1240,Z1240⟩,⟨(R u109 Z2363 109),(R Z5673 u106 106),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3205,(R Z6446 u64 64),Z3205,Z3205⟩⟩,⟨⟨(R u12 Z471 12),(R Z4655 u106 106),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u93 Z1488 93),(R (R Z5369 u20 20) u56 56),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2555 113),(R Z5796 u106 106),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3460,Z6664,Z3460,Z3460⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5105,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1727,Z5468,Z1727,Z1727⟩,⟨Z2771,(R Z6026 u64 64),Z2771,Z2771⟩,⟨Z3759,(R (R Z7009 u44 44) u104 104),Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z35,(R Z4206 u79 79),(R Z7494 u44 44),Z35⟩,⟨Z1133,(R Z5217 u79 79),Z1133,Z1133⟩,⟨(R (R Z2133 u97 97) u106 106),Z5598,(R (R Z2133 u97 97) u106 106),(R (R Z2133 u97 97) u106 106)⟩,⟨(R Z3023 u60 60),(R Z6264 u104 104),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z281,Z4427,(R (R Z7798 u44 44) u104 104),Z281⟩,⟨(R u93 Z1293 93),(R (R Z5308 u56 56) u79 79),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2435,Z5701,Z2435,Z2435⟩,⟨(R u124 Z3291 124),(R Z6492 u64 64),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨(R u12 Z518 12),Z4707,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u29 Z1504 29),(R (R Z5398 u20 20) u106 106),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2612 113),(R Z5845 u106 106),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3506,(R Z6712 u64 64),Z3506,Z3506⟩⟩,⟨⟨Z927,Z5126,Z927,Z927⟩,⟨(R u99 Z1799 99),(R Z5499 u56 56),(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨Z2787,(R Z6076 u44 44),Z2787,Z2787⟩,⟨Z3800,(R Z7111 u44 44),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4258 u20 20),Z7559,(R u65 Z68 65)⟩,⟨Z1158,(R Z5236 u79 79),Z1158,Z1158⟩,⟨(R u99 Z2229 99),(R Z5621 u56 56),(R u99 Z2229 99),(R u99 Z2229 99)⟩,⟨Z3045,Z6354,Z3045,Z3045⟩⟩,⟨⟨(R Z321 u8 8),(R Z4486 u106 106),Z7846,(R Z321 u8 8)⟩,⟨(R Z1359 u92 92),(R Z5328 u20 20),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u49 Z2500 49),Z5724,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨(R u124 Z3307 124),(R Z6565 u64 64),(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩,⟨⟨(R u28 (R u12 Z573 12) 28),(R Z5068 u79 79),(R u28 (R u12 Z573 12) 28),(R u28 (R u12 Z573 12) 28)⟩,⟨(R u93 Z1536 93),Z5422,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u124 Z2663 124),(R Z5926 u44 44),(R u124 Z2663 124),(R u124 Z2663 124)⟩,⟨Z3615,(R Z6811 u44 44),Z3615,Z3615⟩⟩,⟨⟨Z970,Z5147,Z970,Z970⟩,⟨(R u99 Z1854 99),Z5521,(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨(R u103 Z2830 103),Z6130,(R u103 Z2830 103),(R u103 Z2830 103)⟩,⟨Z3855,(R Z7181 u44 44),Z3855,Z3855⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4314,(R Z7622 u64 64),(R u65 Z125 65)⟩,⟨Z1201,(R Z5257 u79 79),Z1201,Z1201⟩,⟨(R u109 Z2315 109),(R Z5649 u56 56),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u124 (R Z3103 u92 92) 124),Z6410,(R u124 (R Z3103 u92 92) 124),(R u124 (R Z3103 u92 92) 124)⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),(R Z4539 u56 56),(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨Z1412,(R (R Z5348 u20 20) u56 56),Z1412,Z1412⟩,⟨(R u49 Z2523 49),(R Z5754 u106 106),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3351,(R (R Z6626 u64 64) u104 104),Z3351,Z3351⟩⟩,⟨⟨Z714,(R Z5087 u20 20),Z714,Z714⟩,⟨(R u93 Z1592 93),Z5443,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2720 113),Z5992,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3707,Z6876,Z3707,Z3707⟩⟩,⟨⟨Z1022,(R Z5177 u106 106),Z1022,Z1022⟩,⟨Z1936,Z5542,Z1936,Z1936⟩,⟨Z2888,Z6172,Z2888,Z2888⟩,⟨Z3886,(R (R Z7271 u64 64) u104 104),Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4174 u56 56),(R Z7361 u64 64),(R u1 Z18 1)⟩,⟨Z1091,(R (R Z5203 u20 20) u79 79),Z1091,Z1091⟩,⟨(R u103 (R u99 Z2021 99) 103),Z5580,(R u103 (R u99 Z2021 99) 103),(R u103 (R u99 Z2021 99) 103)⟩,⟨(R u124 Z2973 124),Z6224,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R u65 Z232 65),Z4381,(R (R Z7747 u64 64) u104 104),(R u65 Z232 65)⟩,⟨(R u72 Z1244 72),(R (R Z5292 u79 79) u106 106),(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨(R u45 Z2383 45),Z5679,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3209,(R Z6462 u104 104),Z3209,Z3209⟩⟩,⟨⟨Z478,(R Z4667 u106 106),Z478,Z478⟩,⟨(R u93 Z1492 93),(R (R Z5375 u20 20) u106 106),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2574,Z5802,Z2574,Z2574⟩,⟨Z3467,Z6676,Z3467,Z3467⟩⟩,⟨⟨Z883,Z5110,Z883,Z883⟩,⟨Z1737,(R Z5474 u106 106),Z1737,Z1737⟩,⟨Z2775,Z6038,Z2775,Z2775⟩,⟨Z3763,(R (R Z7021 u44 44) u64 64),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4227 u79 79) u106 106),(R Z7505 u44 44),(R u1 Z39 1)⟩,⟨Z1142,(R Z5222 u79 79),Z1142,Z1142⟩,⟨(R (R Z2158 u44 44) u46 46),Z5603,(R (R Z2158 u44 44) u46 46),(R (R Z2158 u44 44) u46 46)⟩,⟨(R u124 Z3030 124),Z6270,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R u72 Z286 72),Z4446,(R Z7806 u104 104),(R u72 Z286 72)⟩,⟨(R u28 Z1321 28),(R Z5314 u20 20),(R u28 Z1321 28),(R u28 Z1321 28)⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),Z5708,(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,⟨(R u124 Z3295 124),(R Z6541 u44 44),(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩,⟨⟨Z531,(R Z4719 u56 56),Z531,Z531⟩,⟨(R u29 Z1508 29),(R (R Z5404 u20 20) u56 56),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2616 113),(R Z5852 u106 106),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3545,(R Z6756 u104 104),Z3545,Z3545⟩⟩,⟨⟨Z931,Z5132,Z931,Z931⟩,⟨Z1818,(R Z5505 u56 56),Z1818,Z1818⟩,⟨Z2815,Z6084,Z2815,Z2815⟩,⟨Z3818,(R Z7136 u64 64),Z3818,Z3818⟩⟩⟩,⟨⟨⟨Z87,(R Z4271 u20 20),(R Z7571 u44 44),Z87⟩,⟨Z1167,(R Z5241 u79 79),Z1167,Z1167⟩,⟨Z2238,(R Z5633 u106 106),Z2238,Z2238⟩,⟨(R u124 Z3081 124),(R Z6376 u44 44),(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨(R u103 (R u72 Z330 72) 103),Z4506,(R u103 (R u72 Z330 72) 103),(R u103 (R u72 Z330 72) 103)⟩,⟨(R u28 Z1368 28),(R Z5334 u20 20),(R u28 Z1368 28),(R u28 Z1368 28)⟩,⟨(R u113 Z2506 113),(R Z5736 u106 106),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3317,(R (R Z6602 u44 44) u104 104),Z3317,Z3317⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z5073 u20 20),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1556 29),Z5429,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u124 Z2669 124),Z5958,(R u124 Z2669 124),(R u124 Z2669 124)⟩,⟨Z3620,Z6843,Z3620,Z3620⟩⟩,⟨⟨Z980,Z5152,Z980,Z980⟩,⟨Z1871,Z5526,Z1871,Z1871⟩,⟨Z2835,(R Z6142 u44 44),Z2835,Z2835⟩,⟨Z3868,Z7210,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z4326,(R Z7644 u104 104),(R u99 (R u65 Z129 65) 99)⟩,⟨(R (R (R Z1227 u8 8) u20 20) u56 56),(R Z5262 u79 79),(R (R (R Z1227 u8 8) u20 20) u56 56),(R (R (R Z1227 u8 8) u20 20) u56 56)⟩,⟨(R u109 Z2319 109),(R Z5656 u106 106),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z6422 u44 44),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R (R u72 Z402 72) u104 104),Z4551,(R (R u72 Z402 72) u104 104),(R (R u72 Z402 72) u104 104)⟩,⟨(R u28 (R u12 Z1425 12) 28),(R Z5353 u20 20),(R u28 (R u12 Z1425 12) 28),(R u28 (R u12 Z1425 12) 28)⟩,⟨(R u49 Z2527 49),(R Z5769 u106 106),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3373,(R Z6634 u44 44),Z3373,Z3373⟩⟩,⟨⟨(R Z747 u16 16),Z5091,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u28 Z1611 28),(R Z5450 u56 56),(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨Z2743,(R Z6002 u44 44),Z2743,Z2743⟩,⟨Z3715,Z6901,Z3715,Z3715⟩⟩,⟨⟨Z1031,Z5182,Z1031,Z1031⟩,⟨(R Z1945 u46 46),Z5549,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R Z2892 u104 104),Z6184,(R Z2892 u104 104),(R Z2892 u104 104)⟩,⟨Z4130,(R Z7282 u64 64),Z4130,Z4130⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4187,(R (R Z7376 u64 64) u104 104),(R u65 Z22 65)⟩,⟨Z1107,(R Z5208 u79 79),Z1107,Z1107⟩,⟨(R (R (R Z2053 u8 8) u39 39) u56 56),Z5588,(R (R (R Z2053 u8 8) u39 39) u56 56),(R (R (R Z2053 u8 8) u39 39) u56 56)⟩,⟨(R u124 Z2985 124),Z6242,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨Z264,Z4399,(R (R Z7753 u44 44) u64 64),Z264⟩,⟨Z1249,(R (R Z5297 u79 79) u106 106),Z1249,Z1249⟩,⟨(R u45 Z2395 45),(R Z5691 u106 106),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3237,Z6470,Z3237,Z3237⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z4679 u56 56),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R u93 Z1496 93),(R Z5380 u20 20),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2579 49),(R Z5807 u56 56),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3493,Z6682,Z3493,Z3493⟩⟩,⟨⟨Z908,Z5115,Z908,Z908⟩,⟨(R (R Z1759 u97 97) u106 106),(R Z5489 u106 106),(R (R Z1759 u97 97) u106 106),(R (R Z1759 u97 97) u106 106)⟩,⟨Z2779,Z6052,Z2779,Z2779⟩,⟨Z3771,(R Z7033 u64 64),Z3771,Z3771⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4235 u79 79),(R (R Z7539 u44 44) u104 104),(R u1 Z44 1)⟩,⟨Z1146,(R Z5226 u79 79),Z1146,Z1146⟩,⟨(R (R Z2211 u35 35) u44 44),(R Z5610 u106 106),(R (R Z2211 u35 35) u44 44),(R (R Z2211 u35 35) u44 44)⟩,⟨(R u124 Z3034 124),Z6278,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z290,(R Z4454 u56 56),(R Z7818 u44 44),Z290⟩,⟨Z1341,(R Z5318 u20 20),Z1341,Z1341⟩,⟨(R u80 Z2477 80),(R Z5713 u56 56),(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3299,Z6548,Z3299,Z3299⟩⟩,⟨⟨(R (R Z559 u76 76) u79 79),(R Z5059 u79 79),(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,⟨(R u93 Z1528 93),(R Z5410 u20 20),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),(R Z5858 u56 56),(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩,⟨Z3559,Z6769,Z3559,Z3559⟩⟩,⟨⟨Z936,Z5137,Z936,Z936⟩,⟨Z1837,Z5511,Z1837,Z1837⟩,⟨(R u103 Z2819 103),Z6094,(R u103 Z2819 103),(R u103 Z2819 103)⟩,⟨Z3825,(R (R Z7157 u44 44) u64 64),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4294 u20 20),(R Z7590 u44 44),(R u1 Z91 1)⟩,⟨Z1187,(R Z5246 u79 79),Z1187,Z1187⟩,⟨(R (R Z2290 u76 76) u106 106),Z5638,(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨(R u124 Z3089 124),Z6384,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R u103 Z342 103),Z4518,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1380,(R Z5339 u20 20),Z1380,Z1380⟩,⟨(R u113 Z2511 113),Z5741,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3321,(R Z6610 u104 104),Z3321,Z3321⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z5077 u20 20),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1566 29),Z5433,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u124 Z2674 124),Z5968,(R u124 Z2674 124),(R u124 Z2674 124)⟩,⟨Z3641,(R Z6861 u104 104),Z3641,Z3641⟩⟩,⟨⟨Z984,Z5159,Z984,Z984⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5531,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2871,Z6150,Z2871,Z2871⟩,⟨Z3876,Z7235,Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),(R Z4342 u106 106),(R Z7663 u104 104),(R (R Z164 u8 8) u20 20)⟩,⟨Z1231,(R Z5267 u79 79),Z1231,Z1231⟩,⟨(R u109 Z2323 109),Z5661,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6430,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4595 u106 106),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1472 29),(R (R Z5359 u20 20) u56 56),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u49 Z2531 49),Z5774,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3430,(R Z6644 u44 44),Z3430,Z3430⟩⟩,⟨⟨(R u80 (R u72 Z818 72) 80),Z5096,(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨(R u80 Z1648 80),(R Z5457 u106 106),(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R Z2756 u56 56),Z6010,(R Z2756 u56 56),(R Z2756 u56 56)⟩,⟨Z3724,(R Z6952 u44 44),Z3724,Z3724⟩⟩,⟨⟨Z1038,(R Z5188 u56 56),Z1038,Z1038⟩,⟨Z1967,(R Z5555 u56 56),Z1967,Z1967⟩,⟨(R u113 Z2921 113),Z6196,(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨Z4142,(R Z7312 u104 104),Z4142,Z4142⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4198 u79 79),(R Z7387 u64 64),(R u65 Z28 65)⟩,⟨Z1117,(R Z5212 u79 79),Z1117,Z1117⟩,⟨Z2107,Z5593,Z2107,Z2107⟩,⟨Z2999,Z6253,Z2999,Z2999⟩⟩,⟨⟨(R Z270 u8 8),Z4417,Z7761,(R Z270 u8 8)⟩,⟨(R u93 Z1281 93),(R Z5302 u79 79),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2411 109),Z5696,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3259,Z6478,Z3259,Z3259⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z4694 u56 56),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨Z1500,(R (R Z5386 u20 20) u56 56),Z1500,Z1500⟩,⟨(R u113 Z2602 113),Z5816,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3500,Z6690,Z3500,Z3500⟩⟩,⟨⟨Z923,Z5121,Z923,Z923⟩,⟨(R (R Z1763 u97 97) u106 106),Z5494,(R (R Z1763 u97 97) u106 106),(R (R Z1763 u97 97) u106 106)⟩,⟨Z2783,Z6064,Z2783,Z2783⟩,⟨Z3794,(R Z7087 u104 104),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4247 u79 79),(R (R Z7545 u64 64) u104 104),(R u65 Z64 65)⟩,⟨Z1151,(R (R Z5231 u56 56) u79 79),Z1151,Z1151⟩,⟨(R u99 Z2220 99),Z5616,(R u99 Z2220 99),(R u99 Z2220 99)⟩,⟨Z3041,(R Z6289 u64 64),Z3041,Z3041⟩⟩,⟨⟨Z298,Z4467,(R (R Z7829 u44 44) u64 64),Z298⟩,⟨(R Z1355 u92 92),(R (R Z5323 u20 20) u56 56),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u49 Z2491 49),Z5719,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R u124 Z3303 124),Z6556,(R u124 Z3303 124),(R u124 Z3303 124)⟩⟩,⟨⟨(R (R Z563 u76 76) u79 79),(R Z5063 u79 79),(R (R Z563 u76 76) u79 79),(R (R Z563 u76 76) u79 79)⟩,⟨(R u93 Z1532 93),(R Z5417 u20 20),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R (R (R Z2654 u20 20) u56 56) u60 60),(R Z5865 u56 56),(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R (R Z2654 u20 20) u56 56) u60 60)⟩,⟨Z3595,Z6774,Z3595,Z3595⟩⟩,⟨⟨(R Z960 u20 20),Z5142,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u99 Z1847 99),Z5516,(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨(R u103 Z2823 103),Z6114,(R u103 Z2823 103),(R u103 Z2823 103)⟩,⟨Z3847,Z7175,Z3847,Z3847⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4306 u20 20),(R (R Z7611 u64 64) u104 104),(R u65 Z115 65)⟩,⟨Z1197,(R (R Z5251 u79 79) u106 106),Z1197,Z1197⟩,⟨(R u45 Z2306 45),(R Z5643 u56 56),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u124 Z3099 124),(R Z6398 u64 64),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨(R u72 Z382 72),Z4531,(R u72 Z382 72),(R u72 Z382 72)⟩,⟨(R Z1408 u92 92),(R Z5343 u20 20),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u113 Z2517 113),Z5746,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3333,(R Z6618 u104 104),Z3333,Z3333⟩⟩,⟨⟨(R (R Z694 u16 16) u46 46),(R Z5082 u20 20),(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨(R u93 Z1580 93),Z5438,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2708 113),Z5982,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3675,(R Z6867 u44 44),Z3675,Z3675⟩⟩,⟨⟨Z1016,Z5164,Z1016,Z1016⟩,⟨Z1928,Z5536,Z1928,Z1928⟩,⟨Z2879,Z6162,Z2879,Z2879⟩,⟨Z3880,Z7251,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u72 Z180 72),(R Z4354 u56 56),(R Z7669 u44 44),(R u72 Z180 72)⟩,⟨(R u72 Z1235 72),(R (R Z5273 u56 56) u79 79),(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨(R u109 Z2328 109),Z5667,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R (R Z3182 u46 46) u64 64),Z6438,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u65 Z447 65),Z4618,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1484 93),(R Z5364 u20 20),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2551 113),Z5782,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3454,Z6654,Z3454,Z3454⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5101,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5462,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2764,Z6018,Z2764,Z2764⟩,⟨Z3738,(R Z6975 u44 44),Z3738,Z3738⟩⟩,⟨⟨Z1042,(R (R Z5194 u20 20) u79 79),Z1042,Z1042⟩,⟨(R Z1972 u104 104),(R Z5570 u106 106),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2942,(R Z6207 u44 44),Z2942,Z2942⟩,⟨Z4154,Z7328,Z4154,Z4154⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4167,Z7356,(R u1 Z8 1)⟩,⟨(R u93 Z1082 93),(R (R Z5199 u20 20) u79 79),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u103 (R u99 Z2015 99) 103),Z5576,(R u103 (R u99 Z2015 99) 103),(R u103 (R u99 Z2015 99) 103)⟩,⟨Z2965,Z6216,Z2965,Z2965⟩⟩,⟨⟨(R u1 Z195 1),Z4374,(R (R Z7741 u44 44) u104 104),(R u1 Z195 1)⟩,⟨(R u72 Z1241 72),(R (R Z5281 u56 56) u79 79),(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨(R u109 Z2364 109),Z5674,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3206,(R Z6448 u64 64),Z3206,Z3206⟩⟩,⟨⟨(R u12 Z472 12),(R (R Z4658 u56 56) u106 106),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R u93 Z1489 93),(R Z5371 u20 20),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2556 113),(R Z5797 u106 106),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3462,Z6668,Z3462,Z3462⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5106,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1733,(R Z5469 u56 56),Z1733,Z1733⟩,⟨Z2772,(R Z6028 u64 64),Z2772,Z2772⟩,⟨Z3760,(R (R Z7015 u64 64) u104 104),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4207 u79 79),Z7497,(R u1 Z36 1)⟩,⟨Z1134,(R (R Z5218 u56 56) u79 79),Z1134,Z1134⟩,⟨Z2144,Z5599,Z2144,Z2144⟩,⟨(R u124 Z3026 124),(R Z6266 u44 44),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z282,Z4433,(R (R Z7799 u44 44) u104 104),Z282⟩,⟨(R u93 Z1299 93),(R (R Z5309 u56 56) u79 79),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R (R (R Z2456 u44 44) u46 46) u64 64),(R Z5703 u56 56),(R (R (R Z2456 u44 44) u46 46) u64 64),(R (R (R Z2456 u44 44) u46 46) u64 64)⟩,⟨Z3292,(R Z6537 u104 104),Z3292,Z3292⟩⟩,⟨⟨(R u12 Z519 12),(R Z4714 u56 56),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u29 Z1505 29),(R (R (R Z5399 u20 20) u56 56) u106 106),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 (R u99 Z2613 99) 113),(R Z5846 u106 106),(R u113 (R u99 Z2613 99) 113),(R u113 (R u99 Z2613 99) 113)⟩,⟨Z3527,(R Z6724 u44 44),Z3527,Z3527⟩⟩,⟨⟨Z928,Z5127,Z928,Z928⟩,⟨(R u103 (R u99 Z1808 99) 103),Z5501,(R u103 (R u99 Z1808 99) 103),(R u103 (R u99 Z1808 99) 103)⟩,⟨Z2802,Z6078,Z2802,Z2802⟩,⟨Z3811,(R Z7117 u64 64),Z3811,Z3811⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4262 u20 20),(R Z7560 u64 64),(R u65 Z69 65)⟩,⟨Z1160,(R Z5237 u79 79),Z1160,Z1160⟩,⟨(R u99 Z2230 99),Z5623,(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨Z3051,Z6356,Z3051,Z3051⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z4491,(R Z7848 u64 64),(R (R Z322 u8 8) u39 39)⟩,⟨Z1360,(R Z5329 u20 20),Z1360,Z1360⟩,⟨(R u49 Z2502 49),(R Z5732 u106 106),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨(R u124 Z3308 124),(R Z6566 u64 64),(R u124 Z3308 124),(R u124 Z3308 124)⟩⟩,⟨⟨(R u28 (R u12 Z579 12) 28),(R (R Z5069 u56 56) u79 79),(R u28 (R u12 Z579 12) 28),(R u28 (R u12 Z579 12) 28)⟩,⟨Z1553,(R Z5424 u106 106),Z1553,Z1553⟩,⟨(R u124 Z2665 124),Z5935,(R u124 Z2665 124),(R u124 Z2665 124)⟩,⟨Z3617,(R Z6817 u64 64),Z3617,Z3617⟩⟩,⟨⟨Z971,Z5148,Z971,Z971⟩,⟨Z1858,Z5522,Z1858,Z1858⟩,⟨Z2831,Z6132,Z2831,Z2831⟩,⟨Z3857,(R Z7187 u64 64),Z3857,Z3857⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4318,Z7625,(R u65 Z126 65)⟩,⟨Z1203,(R Z5258 u79 79),Z1203,Z1203⟩,⟨(R u109 Z2316 109),Z5652,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u124 (R Z3104 u92 92) 124),Z6412,(R u124 (R Z3104 u92 92) 124),(R u124 (R Z3104 u92 92) 124)⟩⟩,⟨⟨(R u72 Z391 72),Z4546,(R u72 Z391 72),(R u72 Z391 72)⟩,⟨(R u28 Z1414 28),(R Z5350 u20 20),(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R u49 Z2524 49),Z5756,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3352,(R (R Z6628 u64 64) u104 104),Z3352,Z3352⟩⟩,⟨⟨Z722,Z5088,Z722,Z722⟩,⟨(R u93 Z1594 93),(R Z5447 u106 106),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2731,(R Z5998 u104 104),Z2731,Z2731⟩,⟨Z3708,(R Z6877 u64 64),Z3708,Z3708⟩⟩,⟨⟨Z1025,Z5178,Z1025,Z1025⟩,⟨Z1937,(R Z5544 u106 106),Z1937,Z1937⟩,⟨(R Z2889 u104 104),Z6178,(R Z2889 u104 104),(R Z2889 u104 104)⟩,⟨(R Z4122 u79 79),(R Z7272 u44 44),(R Z4122 u79 79),(R Z4122 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4175 u56 56),(R (R Z7370 u44 44) u104 104),(R u65 Z19 65)⟩,⟨Z1095,(R (R (R Z5204 u20 20) u56 56) u79 79),Z1095,Z1095⟩,⟨(R u103 (R u99 Z2022 99) 103),(R Z5583 u56 56),(R u103 (R u99 Z2022 99) 103),(R u103 (R u99 Z2022 99) 103)⟩,⟨(R u124 Z2976 124),Z6228,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z244,Z4382,(R Z7748 u44 44),Z244⟩,⟨Z1245,(R (R Z5293 u79 79) u106 106),Z1245,Z1245⟩,⟨(R u45 Z2385 45),(R Z5687 u106 106),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3211,(R Z6464 u104 104),Z3211,Z3211⟩⟩,⟨⟨Z491,(R Z4671 u106 106),Z491,Z491⟩,⟨(R u93 Z1493 93),(R Z5376 u20 20),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2575,(R Z5803 u56 56),Z2575,Z2575⟩,⟨Z3488,Z6678,Z3488,Z3488⟩⟩,⟨⟨(R Z904 u20 20),(R Z5111 u56 56),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1750,(R Z5477 u56 56),Z1750,Z1750⟩,⟨Z2776,Z6046,Z2776,Z2776⟩,⟨Z3764,Z7022,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4230 u79 79),(R Z7511 u64 64),(R u1 Z41 1)⟩,⟨Z1143,(R Z5223 u79 79),Z1143,Z1143⟩,⟨(R (R Z2159 u44 44) u46 46),(R Z5604 u56 56),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨(R u124 Z3031 124),Z6272,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R u72 Z287 72),Z4447,(R Z7810 u104 104),(R u72 Z287 72)⟩,⟨(R u28 Z1322 28),(R Z5315 u20 20),(R u28 Z1322 28),(R u28 Z1322 28)⟩,⟨(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),(R Z5710 u106 106),(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64)⟩,⟨(R u124 Z3296 124),(R Z6542 u44 44),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨Z538,Z4731,Z538,Z538⟩,⟨(R u29 Z1509 29),(R Z5406 u20 20),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 (R u99 Z2617 99) 113),(R Z5853 u56 56),(R u113 (R u99 Z2617 99) 113),(R u113 (R u99 Z2617 99) 113)⟩,⟨Z3546,(R Z6757 u44 44),Z3546,Z3546⟩⟩,⟨⟨Z932,Z5133,Z932,Z932⟩,⟨Z1830,Z5508,Z1830,Z1830⟩,⟨(R u103 Z2816 103),Z6086,(R u103 Z2816 103),(R u103 Z2816 103)⟩,⟨Z3821,(R (R Z7145 u44 44) u104 104),Z3821,Z3821⟩⟩⟩,⟨⟨⟨Z88,(R Z4277 u20 20),Z7576,Z88⟩,⟨Z1180,(R Z5242 u79 79),Z1180,Z1180⟩,⟨(R u124 Z2274 124),(R (R Z5634 u56 56) u106 106),(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u124 Z3083 124),Z6378,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R u72 Z332 72),Z4507,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u28 Z1369 28),(R Z5335 u20 20),(R u28 Z1369 28),(R u28 Z1369 28)⟩,⟨(R u113 Z2507 113),(R Z5737 u106 106),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3318,(R (R Z6604 u44 44) u104 104),Z3318,Z3318⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z5074 u20 20),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1557 29),Z5430,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u124 Z2671 124),Z5960,(R u124 Z2671 124),(R u124 Z2671 124)⟩,⟨Z3633,Z6846,Z3633,Z3633⟩⟩,⟨⟨Z981,(R Z5153 u56 56),Z981,Z981⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5527,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2867,(R Z6144 u44 44),Z2867,Z2867⟩,⟨Z3873,Z7217,Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z4327,(R Z7645 u44 44),(R u99 (R u65 Z130 65) 99)⟩,⟨Z1228,(R Z5263 u79 79),Z1228,Z1228⟩,⟨(R u109 Z2320 109),Z5657,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6424 u44 44),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z406,(R Z4563 u106 106),Z406,Z406⟩,⟨(R (R u28 (R Z1435 u20 20) 28) u60 60),(R Z5354 u20 20),(R (R u28 (R Z1435 u20 20) 28) u60 60),(R (R u28 (R Z1435 u20 20) 28) u60 60)⟩,⟨(R u49 Z2528 49),(R (R Z5770 u56 56) u106 106),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3375,(R Z6636 u44 44),Z3375,Z3375⟩⟩,⟨⟨(R Z748 u16 16),Z5092,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R Z1630 u16 16) u64 64),Z5452,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨Z2751,(R Z6004 u44 44),Z2751,Z2751⟩,⟨Z3716,(R Z6910 u44 44),Z3716,Z3716⟩⟩,⟨⟨Z1034,(R Z5183 u56 56),Z1034,Z1034⟩,⟨(R Z1946 u46 46),Z5550,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2893,Z6186,Z2893,Z2893⟩,⟨Z4134,Z7284,Z4134,Z4134⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4189 u20 20) u79 79),(R Z7377 u44 44),(R u65 Z24 65)⟩,⟨Z1108,(R Z5209 u79 79),Z1108,Z1108⟩,⟨(R (R (R Z2054 u8 8) u39 39) u56 56),Z5589,(R (R (R Z2054 u8 8) u39 39) u56 56),(R (R (R Z2054 u8 8) u39 39) u56 56)⟩,⟨(R u124 Z2987 124),Z6244,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z265,Z4402,Z7754,Z265⟩,⟨Z1254,(R Z5298 u79 79),Z1254,Z1254⟩,⟨(R u45 Z2398 45),(R Z5692 u106 106),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3242,Z6472,Z3242,Z3242⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z4686,(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨(R u93 Z1497 93),(R Z5381 u20 20),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2586 49),Z5810,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3495,Z6683,Z3495,Z3495⟩⟩,⟨⟨Z920,Z5116,Z920,Z920⟩,⟨(R (R Z1760 u97 97) u106 106),(R (R Z5490 u56 56) u106 106),(R (R Z1760 u97 97) u106 106),(R (R Z1760 u97 97) u106 106)⟩,⟨Z2780,Z6054,Z2780,Z2780⟩,⟨Z3773,Z7055,Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4238 u56 56) u79 79),(R Z7540 u104 104),(R u1 Z45 1)⟩,⟨Z1147,(R (R Z5228 u79 79) u106 106),Z1147,Z1147⟩,⟨(R Z2212 u44 44),Z5612,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u124 Z3035 124),Z6280,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z291,Z4462,(R (R Z7822 u44 44) u64 64),Z291⟩,⟨Z1350,(R (R Z5320 u20 20) u106 106),Z1350,Z1350⟩,⟨(R u80 Z2480 80),Z5715,(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨Z3300,Z6550,Z3300,Z3300⟩⟩,⟨⟨(R (R Z560 u76 76) u79 79),(R Z5060 u79 79),(R (R Z560 u76 76) u79 79),(R (R Z560 u76 76) u79 79)⟩,⟨(R u93 Z1529 93),(R Z5411 u20 20),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R (R Z2651 u20 20) u56 56),(R Z5859 u56 56),(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩,⟨Z3585,(R Z6771 u104 104),Z3585,Z3585⟩⟩,⟨⟨(R Z957 u20 20),Z5138,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R (R Z1839 u35 35) u44 44),Z5512,(R (R Z1839 u35 35) u44 44),(R (R Z1839 u35 35) u44 44)⟩,⟨Z2820,Z6102,Z2820,Z2820⟩,⟨Z3830,Z7165,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4295 u20 20),(R Z7596 u64 64),(R u1 Z99 1)⟩,⟨Z1193,(R Z5247 u79 79),Z1193,Z1193⟩,⟨(R u45 Z2302 45),(R Z5639 u56 56),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u124 Z3090 124),Z6386,(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨(R u103 Z345 103),Z4519,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1403,(R Z5340 u20 20),Z1403,Z1403⟩,⟨(R u113 Z2512 113),Z5742,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3325,(R Z6612 u104 104),Z3325,Z3325⟩⟩,⟨⟨Z671,(R Z5078 u20 20),Z671,Z671⟩,⟨(R u29 Z1567 29),Z5434,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2677,Z5974,Z2677,Z2677⟩,⟨Z3652,(R Z6863 u44 44),Z3652,Z3652⟩⟩,⟨⟨Z985,Z5160,Z985,Z985⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5532,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2873,Z6152,Z2873,Z2873⟩,⟨Z3877,(R Z7237 u64 64),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),(R Z4343 u106 106),(R (R Z7666 u64 64) u104 104),(R u72 Z173 72)⟩,⟨Z1232,(R (R Z5270 u79 79) u106 106),Z1232,Z1232⟩,⟨(R u109 Z2324 109),Z5662,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3158,Z6432,Z3158,Z3158⟩⟩,⟨⟨(R u65 Z440 65),Z4599,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1475 29),(R Z5361 u20 20),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u49 Z2532 49),Z5777,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3434,(R Z6648 u44 44),Z3434,Z3434⟩⟩,⟨⟨(R u80 Z819 80),Z5097,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u80 Z1652 80),Z5458,(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R Z2757 u56 56),Z6012,(R Z2757 u56 56),(R Z2757 u56 56)⟩,⟨Z3733,(R Z6958 u64 64),Z3733,Z3733⟩⟩,⟨⟨(R Z1039 u92 92),(R Z5189 u56 56),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1968,Z5557,Z1968,Z1968⟩,⟨(R u113 Z2927 113),(R Z6202 u104 104),(R u113 Z2927 113),(R u113 Z2927 113)⟩,⟨Z4143,(R Z7319 u64 64),Z4143,Z4143⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4201 u79 79),Z7390,(R u65 Z29 65)⟩,⟨Z1119,(R Z5213 u79 79),Z1119,Z1119⟩,⟨(R u109 Z2121 109),(R Z5594 u56 56),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3011,Z6254,Z3011,Z3011⟩⟩,⟨⟨(R u72 Z275 72),Z4418,(R Z7762 u64 64),(R u72 Z275 72)⟩,⟨(R u93 Z1286 93),(R (R Z5303 u56 56) u79 79),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z5697,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3260,Z6486,Z3260,Z3260⟩⟩,⟨⟨Z512,(R Z4695 u56 56),Z512,Z512⟩,⟨(R u29 Z1501 29),(R Z5388 u20 20),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2603 113),(R (R Z5839 u56 56) u106 106),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3501,Z6696,Z3501,Z3501⟩⟩,⟨⟨Z924,Z5122,Z924,Z924⟩,⟨(R u103 (R u99 Z1796 99) 103),(R Z5495 u56 56),(R u103 (R u99 Z1796 99) 103),(R u103 (R u99 Z1796 99) 103)⟩,⟨Z2784,(R Z6070 u104 104),Z2784,Z2784⟩,⟨Z3795,(R Z7099 u104 104),Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4251 u79 79),(R Z7546 u44 44),(R u65 Z65 65)⟩,⟨Z1152,(R Z5233 u79 79),Z1152,Z1152⟩,⟨(R u99 Z2223 99),(R Z5618 u106 106),(R u99 Z2223 99),(R u99 Z2223 99)⟩,⟨Z3042,(R Z6292 u64 64),Z3042,Z3042⟩⟩,⟨⟨Z300,Z4469,(R (R Z7831 u44 44) u64 64),Z300⟩,⟨(R Z1356 u92 92),(R Z5325 u20 20),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u49 Z2493 49),Z5720,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3304,Z6558,Z3304,Z3304⟩⟩,⟨⟨(R Z564 u79 79),(R Z5064 u79 79),(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u93 Z1533 93),Z5418,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u124 Z2659 124),Z5868,(R u124 Z2659 124),(R u124 Z2659 124)⟩,⟨Z3596,(R Z6778 u64 64),Z3596,Z3596⟩⟩,⟨⟨Z967,Z5143,Z967,Z967⟩,⟨(R u99 Z1848 99),(R Z5517 u56 56),(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R u103 Z2827 103),Z6118,(R u103 Z2827 103),(R u103 Z2827 103)⟩,⟨Z3850,Z7176,Z3850,Z3850⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4310 u20 20),(R Z7612 u44 44),(R u65 Z116 65)⟩,⟨Z1198,(R Z5253 u79 79),Z1198,Z1198⟩,⟨(R (R u45 Z2312 45) u46 46),Z5645,(R (R u45 Z2312 45) u46 46),(R (R u45 Z2312 45) u46 46)⟩,⟨(R u124 (R Z3100 u92 92) 124),(R Z6400 u64 64),(R u124 (R Z3100 u92 92) 124),(R u124 (R Z3100 u92 92) 124)⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z4534,(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R Z1409 u92 92),(R (R Z5345 u20 20) u106 106),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u113 Z2519 113),(R Z5748 u56 56),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3337,(R Z6620 u104 104),Z3337,Z3337⟩⟩,⟨⟨(R (R Z695 u16 16) u46 46),(R Z5083 u20 20),(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,⟨(R u93 Z1581 93),(R Z5439 u56 56),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2713 113),Z5984,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3691,(R (R Z6868 u44 44) u64 64),Z3691,Z3691⟩⟩,⟨⟨Z1018,(R Z5172 u106 106),Z1018,Z1018⟩,⟨Z1930,(R Z5538 u56 56),Z1930,Z1930⟩,⟨Z2881,Z6164,Z2881,Z2881⟩,⟨Z3881,(R Z7256 u64 64),Z3881,Z3881⟩⟩⟩,⟨⟨⟨Z183,Z4362,(R (R Z7672 u44 44) u64 64),Z183⟩,⟨Z1236,(R Z5275 u79 79),Z1236,Z1236⟩,⟨(R u109 Z2357 109),(R Z5668 u56 56),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R Z3183 u46 46),Z6440,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨Z455,Z4619,Z455,Z455⟩,⟨(R u93 Z1485 93),(R (R Z5366 u20 20) u106 106),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2552 113),(R Z5784 u56 56),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3455,Z6656,Z3455,Z3455⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5102,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5463,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2768,Z6020,Z2768,Z2768⟩,⟨Z3741,(R Z6981 u64 64),Z3741,Z3741⟩⟩,⟨⟨(R u29 Z1044 29),(R (R Z5195 u20 20) u79 79),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1973 u104 104),(R Z5571 u106 106),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2946,(R Z6208 u44 44),Z2946,Z2946⟩,⟨Z4155,Z7339,Z4155,Z4155⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35879 ok35879)
