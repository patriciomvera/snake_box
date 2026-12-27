import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1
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
private def s37553 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522833) (lf 13960085552) (lf 57349)) (node (lf 10847144912192639614982) (lf 900827140743299136) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 4362592311) (lf 8265105214304626065460) (lf 4362592311) (lf 4362592311)) (node (lf 14832803997) (lf 138004682899566) (lf 14832803997) (lf 14832803997))) (node (node (lf 1677795335) (lf 3293509) (lf 1153012775078117412) (lf 1677795335)) (node (lf 103915728511141) (lf 7527046284777389129752) (lf 103915728511141) (lf 103915728511141)) (node (lf 5839069255) (lf 1130531058946473992) (lf 5839069255) (lf 5839069255)) (node (lf 1892455) (lf 936856483759947784) (lf 1892455) (lf 1892455))) (node (node (lf 7748434236364146507923) (lf 3277175) (lf 140751448604740) (lf 7748434236364146507923)) (node (lf 31339638579237) (lf 7379508363183486566428) (lf 31339638579237) (lf 31339638579237)) (node (lf 121510062301381) (lf 738675561106538518) (lf 121510062301381) (lf 121510062301381)) (node (lf 140203773452463) (lf 12349194296) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 48932092846103) (lf 1144000075715338268) (lf 48932092846103) (lf 48932092846103)) (node (lf 1405154423445291032) (lf 7896125292435443646508) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 12618104419557713788998) (lf 138002669289510) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 17249001657) (lf 127553416003606) (lf 17249001657) (lf 17249001657)))) (node (node (node (lf 1335431) (lf 3408159) (lf 135252279214136) (lf 1335431)) (node (lf 15637815463) (lf 1144021520621748288) (lf 15637815463) (lf 15637815463)) (node (lf 1144019871287656622) (lf 8265096208204882935862) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 140752589668572) (lf 1130534364192292972) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 13624254603) (lf 3539279) (lf 8707755006783841157158) (lf 13624254603)) (node (lf 61026184060967) (lf 8264952076524132401176) (lf 61026184060967) (lf 61026184060967)) (node (lf 40136939708425) (lf 1130533258238197772) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040911047) (lf 1153051256106614792) (lf 16040911047) (lf 16040911047))) (node (node (lf 99516339626131) (lf 3473791) (lf 1153049061244076102) (lf 99516339626131)) (node (lf 134702322573461) (lf 8265006121918684200988) (lf 134702322573461) (lf 134702322573461)) (node (lf 22415261770) (lf 11007123492) (lf 22415261770) (lf 22415261770)) (node (lf 7986913395) (lf 114361558483000) (lf 7986913395) (lf 7986913395))) (node (node (lf 1286299) (lf 1008913530458210348) (lf 1286299) (lf 1286299)) (node (lf 12416622745) (lf 7084369475098456277038) (lf 12416622745) (lf 12416622745)) (node (lf 53332287348821) (lf 1130531061630828592) (lf 53332287348821) (lf 53332287348821)) (node (lf 208914994790460) (lf 792716003695263766) (lf 208914994790460) (lf 208914994790460)))) (node (node (node (lf 2483200005) (lf 3195179) (lf 134153707094086) (lf 2483200005)) (node (lf 1044931881714614408) (lf 1144026468625399884) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 1153027620231151800) (lf 9371900858127027437632) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1925351) (lf 1153002877594271752) (lf 1925351) (lf 1925351))) (node (node (lf 112710479093899) (lf 3490139) (lf 8707755012281399296048) (lf 112710479093899)) (node (lf 8781442908838841073806) (lf 7896107267041817853976) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 114912455598217) (lf 138001998004294) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040960235) (lf 96766418878476) (lf 16040960235) (lf 16040960235))) (node (node (lf 7822230218758660702340) (lf 900827138058944536) (lf 140753058463832) (lf 7822230218758660702340)) (node (lf 31339772796951) (lf 6715398563727063498796) (lf 31339772796951) (lf 31339772796951)) (node (lf 14430134419) (lf 15838961772) (lf 14430134419) (lf 14430134419)) (node (lf 16443662549) (lf 90169885884436) (lf 16443662549) (lf 16443662549))) (node (node (lf 2342974) (lf 864790088797028387) (lf 2342974) (lf 2342974)) (node (lf 1548443) (lf 9371846805035894243374) (lf 1548443) (lf 1548443)) (node (lf 680011) (lf 1130538758749208632) (lf 680011) (lf 680011)) (node (lf 9445881521099197104318) (lf 140751448227862) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 4764803079) (lf 3211577) (lf 129757942218856) (lf 4764803079)) (node (lf 1417261) (lf 6346382606463792283672) (lf 1417261) (lf 1417261)) (node (lf 97926090784102505085681668) (lf 9371954913417183887446) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7315693637) (lf 129751499767816) (lf 7315693637) (lf 7315693637))) (node (node (lf 11678113926) (lf 3260777) (lf 8560181064089500958776) (lf 11678113926)) (node (lf 106114751783085) (lf 7379472334386467536924) (lf 106114751783085) (lf 106114751783085)) (node (lf 1679437) (lf 1130494775867523092) (lf 1679437) (lf 1679437)) (node (lf 130307833233612) (lf 1153022669072302092) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 118207768879239) (lf 864780749122306076) (lf 118207768879239) (lf 118207768879239)) (node (lf 101717107859607) (lf 7527091331768779194412) (lf 101717107859607) (lf 101717107859607)) (node (lf 134704470319253) (lf 891802896575283236) (lf 134704470319253) (lf 134704470319253)) (node (lf 17114783987) (lf 9076626827968315326484) (lf 17114783987) (lf 17114783987))) (node (node (lf 88255274414894044026257412) (lf 1144013272338382900) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4362575901) (lf 7379562419573154644020) (lf 4362575901) (lf 4362575901)) (node (lf 9224371956932425629850) (lf 114362498113606) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3416479) (lf 135250937036836) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 548871) (lf 3195157) (lf 130853695766576) (lf 548871)) (node (lf 12282290311) (lf 954868679756505152) (lf 12282290311) (lf 12282290311)) (node (lf 4228309039) (lf 7822284278442500816950) (lf 4228309039) (lf 4228309039)) (node (lf 17114603743) (lf 138004279394392) (lf 17114603743) (lf 17114603743))) (node (node (lf 9740205143286557491204) (lf 3260743) (lf 1153029267752779812) (lf 9740205143286557491204)) (node (lf 130304812916909) (lf 9371720692151699734552) (lf 130304812916909) (lf 130304812916909)) (node (lf 98531217821732469624815622) (lf 1130538755527983112) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7047274535) (lf 891787498916200456) (lf 7047274535) (lf 7047274535))) (node (node (lf 46732801122323) (lf 3219847) (lf 140750642413636) (lf 46732801122323)) (node (lf 64324987412501) (lf 8264952078723155656732) (lf 64324987412501) (lf 64324987412501)) (node (lf 130306960629957) (lf 828747553654112278) (lf 130306960629957) (lf 130306960629957)) (node (lf 139654017663150) (lf 1163352) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 48932092846089) (lf 810742501865848876) (lf 48932092846089) (lf 48932092846089)) (node (lf 12416639157) (lf 8265096202707324796972) (lf 12416639157) (lf 12416639157)) (node (lf 135804116164807) (lf 1130534359494672422) (lf 135804116164807) (lf 135804116164807)) (node (lf 16443580601) (lf 135249997512726) (lf 16443580601) (lf 16443580601)))) (node (node (node (lf 1597579) (lf 3522847) (lf 13154058308) (lf 1597579)) (node (lf 12416589989) (lf 963880284506996808) (lf 12416589989) (lf 12416589989)) (node (lf 11806208975238779568176) (lf 9371954895824997842998) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 843877) (lf 140754334629998) (lf 843877) (lf 843877))) (node (node (lf 7453250302387237781643) (lf 3359063) (lf 140748629147686) (lf 7453250302387237781643)) (node (lf 11142328842871013457958) (lf 7527091320773662916632) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 57730333745221) (lf 85222084427796) (lf 57730333745221) (lf 57730333745221)) (node (lf 15503777959) (lf 666610819571810316) (lf 15503777959) (lf 15503777959))) (node (node (lf 99516339658901) (lf 116561319460899) (lf 127557308317784) (lf 99516339658901)) (node (lf 134702591025301) (lf 7896107269240841109532) (lf 134702591025301) (lf 134702591025301)) (node (lf 14027423944) (lf 16845766704) (lf 14027423944) (lf 14027423944)) (node (lf 16443662547) (lf 127557308629096) (lf 16443662547) (lf 16443662547))) (node (node (lf 1279072875734867988) (lf 819750800632234030) (lf 1279072875734867988) (lf 1279072875734867988)) (node (lf 1581241) (lf 7896026214343152943150) (lf 1581241) (lf 1581241)) (node (lf 53332287348761) (lf 1130537658700693552) (lf 53332287348761) (lf 53332287348761)) (node (lf 2089087) (lf 828744800714293270) (lf 2089087) (lf 2089087)))) (node (node (node (lf 10000343173) (lf 3457325) (lf 15570960488) (lf 10000343173)) (node (lf 1400875) (lf 1008922871206674499) (lf 1400875) (lf 1400875)) (node (lf 1597507) (lf 8265060189303468556360) (lf 1597507) (lf 1597507)) (node (lf 1990891) (lf 7305586267904576503816) (lf 1990891) (lf 1990891))) (node (node (lf 112711552835717) (lf 3408225) (lf 1062963873080770608) (lf 112711552835717)) (node (lf 1450033) (lf 7896125281440327368728) (lf 1450033) (lf 1450033)) (node (lf 936859236700815496) (lf 138004279705704) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 15772246187) (lf 9395961868) (lf 15772246187) (lf 15772246187))) (node (node (lf 3691192343) (lf 954870333587488792) (lf 1153055660595642472) (lf 3691192343)) (node (lf 65424767508519) (lf 8264925065921484406828) (lf 65424767508519) (lf 65424767508519)) (node (lf 46734814781461) (lf 16846323828) (lf 46734814781461) (lf 46734814781461)) (node (lf 16443416757) (lf 13959856148) (lf 16443416757) (lf 16443416757))) (node (node (lf 352291) (lf 900818892459933748) (lf 352291) (lf 352291)) (node (lf 1564827) (lf 7896161322331974303790) (lf 1564827) (lf 1564827)) (node (lf 1810635) (lf 1130512371275055172) (lf 1810635) (lf 1810635)) (node (lf 141304358772929) (lf 140747555405846) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 9597689991) (lf 3473723) (lf 17181769832) (lf 9597689991)) (node (lf 33538393350181) (lf 7084252369413516525592) (lf 33538393350181) (lf 33538393350181)) (node (lf 117111747322053) (lf 1130485978969063432) (lf 117111747322053) (lf 117111747322053)) (node (lf 6778560549) (lf 6789140484234552836104) (lf 6778560549) (lf 6778560549))) (node (node (lf 18253709320) (lf 3375473) (lf 140751448506424) (lf 18253709320)) (node (lf 1466419) (lf 8264916049926136627228) (lf 1466419) (lf 1466419)) (node (lf 59928551661581) (lf 1130504671472320532) (lf 59928551661581) (lf 59928551661581)) (node (lf 1067481769849749676) (lf 1062963870664851468) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 819738705199775878) (lf 900805692213452828) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 105015642742935) (lf 9371765739143089799212) (lf 105015642742935) (lf 105015642742935)) (node (lf 1098999269653364932) (lf 1130533259848810532) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 17114783959) (lf 140747421188116) (lf 17114783959) (lf 17114783959))) (node (node (lf 12148056197) (lf 900819985864613942) (lf 12148056197) (lf 12148056197)) (node (lf 499765) (lf 8265006135112823734324) (lf 499765) (lf 499765)) (node (lf 794717) (lf 1130531063107223622) (lf 794717) (lf 794717)) (node (lf 3547567) (lf 107763280150566) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424537) (lf 107764488110136) (lf 77978150488493595035746308)) (node (lf 127005875364007) (lf 963877535526600768) (lf 127005875364007) (lf 127005875364007)) (node (lf 8523341871) (lf 7896107283534492270646) (lf 8523341871) (lf 8523341871)) (node (lf 193520556802136) (lf 138005219033176) (lf 193520556802136) (lf 193520556802136))) (node (node (lf 10268778629) (lf 3375437) (lf 6789194543922755797030) (lf 10268778629)) (node (lf 6936768500368374268044) (lf 7527055291976643887128) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1035945575462789314) (lf 16845471756) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7986798663) (lf 1062963870396416008) (lf 7986798663) (lf 7986798663))) (node (node (lf 29139004465157) (lf 3441021) (lf 1153051260133146692) (lf 29139004465157)) (node (lf 64325255864341) (lf 7822239228152575868956) (lf 64325255864341) (lf 64325255864341)) (node (lf 8117504253868195217548) (lf 138002669158422) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7449976881) (lf 16375726196) (lf 7449976881) (lf 7449976881))) (node (node (lf 101715094462613) (lf 864785697394393132) (lf 101715094462613) (lf 101715094462613)) (node (lf 106115288719513) (lf 9371954890327439704108) (lf 106115288719513) (lf 106115288719513)) (node (lf 122609976533143) (lf 882802294390292528) (lf 122609976533143) (lf 122609976533143)) (node (lf 140753999134904) (lf 9002749780780306956310) (lf 140753999134904) (lf 140753999134904)))) (node (node (node (lf 1089541) (lf 3309861) (lf 134153572876356) (lf 1089541)) (node (lf 15637880997) (lf 1144024264971190339) (lf 15637880997) (lf 15637880997)) (node (lf 1441187618913452080) (lf 8265042170506912530496) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 942187) (lf 1152998479547695112) (lf 942187) (lf 942187))) (node (node (lf 1946263557) (lf 3539287) (lf 1153055656166457382) (lf 1946263557)) (node (lf 97318524510351) (lf 9371765728147973521432) (lf 97318524510351) (lf 97318524510351)) (node (lf 12101460469257547055112) (lf 1269902) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 1621353597059760200) (lf 78074721533964) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 117110136316053) (lf 810737553325326360) (lf 1062977069367787624) (lf 117110136316053)) (node (lf 6936804533563976614036) (lf 7896125283639350624284) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1728595) (lf 13288824902) (lf 1728595) (lf 1728595)) (node (lf 9224480056519836713138) (lf 130851414065240) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 846763051944411276) (lf 954858789453594670) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 499755) (lf 7527136368864564609070) (lf 499755) (lf 499755)) (node (lf 48933972287513) (lf 138002669436984) (lf 48933972287513) (lf 48933972287513)) (node (lf 1720444884563640382) (lf 936857584211116054) (lf 1720444884563640382) (lf 1720444884563640382)))) (node (node (node (lf 11074117765) (lf 3506479) (lf 16510484598) (lf 11074117765)) (node (lf 7181033515) (lf 1144030866671910996) (lf 7181033515) (lf 7181033515)) (node (lf 680003) (lf 9371954905720602493000) (lf 680003) (lf 680003)) (node (lf 1990819) (lf 1153003977105915912) (lf 1990819) (lf 1990819))) (node (node (lf 918828891447050372) (lf 3514795) (lf 1153049059767681072) (lf 918828891447050372)) (node (lf 4362477615) (lf 9371900836136794882072) (lf 4362477615) (lf 4362477615)) (node (lf 1663051) (lf 17181139086) (lf 1663051) (lf 1663051)) (node (lf 7315742765) (lf 135249326424076) (lf 7315742765) (lf 7315742765))) (node (node (lf 47832446984211) (lf 1143997876692082712) (lf 47832446984211) (lf 47832446984211)) (node (lf 65424633159703) (lf 7379508371979579588652) (lf 65424633159703) (lf 65424633159703)) (node (lf 64327403610133) (lf 747687708499165220) (lf 64327403610133) (lf 64327403610133)) (node (lf 65428660084791) (lf 130851816718356) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 1400995) (lf 918841538447507508) (lf 1400995) (lf 1400995)) (node (lf 2056371) (lf 9371909855430677545006) (lf 2056371) (lf 2056371)) (node (lf 1827019) (lf 138001863344196) (lf 1827019) (lf 1827019)) (node (lf 3187075) (lf 101166076067876) (lf 3187075) (lf 3187075)))) (node (node (node (lf 10134610055) (lf 3375425) (lf 134156391448686) (lf 10134610055)) (node (lf 59926403915789) (lf 7895909108658213191704) (lf 59926403915789) (lf 59926403915789)) (node (lf 125908377247941) (lf 1130494775062216712) (lf 125908377247941) (lf 125908377247941)) (node (lf 15638241445) (lf 1153011673687425032) (lf 15638241445) (lf 15638241445))) (node (node (lf 149536802701320) (lf 3424627) (lf 891820484265033796) (lf 149536802701320)) (node (lf 12282405043) (lf 7084333436405832597532) (lf 12282405043) (lf 12282405043)) (node (lf 12249124504285601153036) (lf 137998642118676) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 909415) (lf 1153055654421626892) (lf 909415) (lf 909415))) (node (node (lf 963870386017198214) (lf 954852741669879836) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 9076653869361651925142) (lf 7896071249239915102252) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9003002017000365523092) (lf 792724804284579878) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577650871) (lf 90170020102166) (lf 16577650871) (lf 16577650871))) (node (node (lf 125906229436549) (lf 954863187500105782) (lf 125906229436549) (lf 125906229436549)) (node (lf 12953559221) (lf 8265042163909842763828) (lf 12953559221) (lf 12953559221)) (node (lf 6241820701) (lf 1130538759688732742) (lf 6241820701) (lf 6241820701)) (node (lf 3260681) (lf 127554489745446) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 1335429) (lf 3473693) (lf 127555697705016) (lf 1335429)) (node (lf 11208532105) (lf 1008913531800387648) (lf 11208532105) (lf 11208532105)) (node (lf 17114341567) (lf 7896125297933001785398) (lf 17114341567) (lf 17114341567)) (node (lf 141302345490641) (lf 1130534363923857512) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 900803497552822404) (lf 3490125) (lf 936856485773213734) (lf 900803497552822404)) (node (lf 8707709974640019669132) (lf 9371729699350954491928) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1035945575395639430) (lf 1130504670935449612) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16577798375) (lf 140746615881736) (lf 16577798375) (lf 16577798375))) (node (node (lf 83418980840614172431630340) (lf 3359103) (lf 140751448621126) (lf 83418980840614172431630340)) (node (lf 93091568025198314593337364) (lf 7379562406379015110684) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8707854109071898083468) (lf 1130534358420930582) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1657385143260479536) (lf 140748629590054) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 101165338640532) (lf 954870334929666092) (lf 101165338640532) (lf 101165338640532)) (node (lf 12416639129) (lf 7822230230848925761582) (lf 12416639129) (lf 12416639129)) (node (lf 1108007568553951382) (lf 114361021718576) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2089211) (lf 7231871356900223533078) (lf 2089211) (lf 2089211)))) (node (node (node (lf 4630585349) (lf 3260711) (lf 13288276038) (lf 4630585349)) (node (lf 15637815433) (lf 1008918477656555596) (lf 15637815433) (lf 15637815433)) (node (lf 141300197728433) (lf 8265060184905422045248) (lf 141300197728433) (lf 141300197728433)) (node (lf 1925349) (lf 5534689829625983565832) (lf 1925349) (lf 1925349))) (node (node (lf 5167751181) (lf 3359067) (lf 9076626843361478115376) (lf 5167751181)) (node (lf 131403519221903) (lf 7896071238244798824472) (lf 131403519221903) (lf 131403519221903)) (node (lf 128107132035271) (lf 137999850520614) (lf 128107132035271) (lf 128107132035271)) (node (lf 15638241481) (lf 82472767504396) (lf 15638241481) (lf 15638241481))) (node (node (lf 117110136283269) (lf 864774695835664408) (lf 140753327751276) (lf 117110136283269)) (node (lf 9002857884217955877012) (lf 8265105201110486532124) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14430150867) (lf 1269848) (lf 14430150867) (lf 14430150867)) (node (lf 7852564565) (lf 82473304375316) (lf 7852564565) (lf 7852564565))) (node (node (lf 8117414155484147122316) (lf 1008901980485607470) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1414164371881738282) (lf 9371810776238875213870) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 12691760790363645214744) (lf 1130534360702631992) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 141304358887615) (lf 8781541974282720559126) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 13221798021) (lf 3359031) (lf 15972810840) (lf 13221798021)) (node (lf 15772000427) (lf 1144031966183538774) (lf 15772000427) (lf 15772000427)) (node (lf 1728707) (lf 8265105227498765598796) (lf 1728707) (lf 1728707)) (node (lf 7852597349) (lf 108860778528776) (lf 7852597349) (lf 7852597349))) (node (node (lf 95667109314694) (lf 3309923) (lf 1153056756349190192) (lf 95667109314694)) (node (lf 4362477613) (lf 6420241642551826022428) (lf 4362477613) (lf 4362477613)) (node (lf 15772262603) (lf 10403086356) (lf 15772262603) (lf 15772262603)) (node (lf 7315497005) (lf 1153012773467504652) (lf 7315497005) (lf 7315497005))) (node (node (lf 84023517546404981246148614) (lf 783715955829489692) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 93696104730988573316399126) (lf 8264952087519248678956) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 102762974726248130400632852) (lf 828752501791981604) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 13798732086116386390102) (lf 1153011674492731412) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 55528894341157) (lf 1008905283517022260) (lf 55528894341157) (lf 55528894341157)) (node (lf 9224227824150015983770) (lf 7527091336166825705524) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 2056403) (lf 1130534361507938372) (lf 2056403) (lf 2056403)) (node (lf 3293443) (lf 127554355527716) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13355901063) (lf 3522881) (lf 17181868148) (lf 13355901063)) (node (lf 90673421238059478307651596) (lf 6641602569237720039448) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8412634141899923931268) (lf 1130512367248523272) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16443547845) (lf 1153018270757289992) (lf 16443547845) (lf 16443547845))) (node (node (lf 14161191059) (lf 3277173) (lf 1062963874422947908) (lf 14161191059)) (node (lf 16308953267) (lf 7895990175650529263644) (lf 16308953267) (lf 16308953267)) (node (lf 114912724082829) (lf 1130538756333289492) (lf 114912724082829) (lf 114912724082829)) (node (lf 8523735147) (lf 140747555848214) (lf 8523735147) (lf 8523735147))) (node (node (lf 31337759301653) (lf 1008895937198424092) (lf 31337759301653) (lf 31337759301653)) (node (lf 35737953558581) (lf 7896107278036934131756) (lf 35737953558581) (lf 35737953558581)) (node (lf 48934106488855) (lf 1130511269750145062) (lf 48934106488855) (lf 48934106488855)) (node (lf 17249001717) (lf 107762206408726) (lf 17249001717) (lf 17249001717))) (node (node (lf 56628540203047) (lf 1144014371850010678) (lf 56628540203047) (lf 56628540203047)) (node (lf 12685058205) (lf 8265060178308352278580) (lf 12685058205) (lf 12685058205)) (node (lf 15101305045) (lf 127557308735592) (lf 15101305045) (lf 15101305045)) (node (lf 3293453) (lf 17181229094) (lf 3293453) (lf 3293453)))))) (node (node (node (node (node (lf 155653) (lf 3358995) (lf 11811881008) (lf 155653)) (node (lf 12282355879) (lf 918839888039215168) (lf 12282355879) (lf 12282355879)) (node (lf 4362592303) (lf 9371954894725486215220) (lf 4362592303) (lf 4362592303)) (node (lf 14832738461) (lf 138005085552756) (lf 14832738461) (lf 14832738461))) (node (node (lf 4899020807) (lf 3342661) (lf 6789194542823244169252) (lf 4899020807)) (node (lf 97318390243469) (lf 7822194189957278826520) (lf 97318390243469) (lf 97318390243469)) (node (lf 6912925767) (lf 1130533257969762312) (lf 6912925767) (lf 6912925767)) (node (lf 7449944167) (lf 8707745983091911983112) (lf 7449944167) (lf 7449944167))) (node (node (lf 1220629) (lf 3342711) (lf 1062957271447437380) (lf 1220629)) (node (lf 31339638579221) (lf 7527082315773431414812) (lf 31339638579221) (lf 31339638579221)) (node (lf 130306155323589) (lf 1130493676490096662) (lf 130306155323589) (lf 130306155323589)) (node (lf 139654017663206) (lf 13154500676) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 31337759285257) (lf 1144021518205829148) (lf 31337759285257) (lf 31337759285257)) (node (lf 1405158271937331224) (lf 8265060173910305767468) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 12617969311018801217558) (lf 137999850078246) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 16577798329) (lf 129752439291926) (lf 16577798329) (lf 16577798329)))) (node (node (node (lf 1597575) (lf 3440927) (lf 17181376568) (lf 1597575)) (node (lf 12416508041) (lf 918844288233209928) (lf 12416508041) (lf 12416508041)) (node (lf 1581121) (lf 9371900852629469298742) (lf 1581121) (lf 1581121)) (node (lf 1153045214564942032) (lf 1130537662727225452) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 11476787339) (lf 3375445) (lf 8781541983078813581350) (lf 11476787339)) (node (lf 61026049810471) (lf 9371756720948718764056) (lf 61026049810471) (lf 61026049810471)) (node (lf 57730333745223) (lf 1130534357749841932) (lf 57730333745223) (lf 57730333745223)) (node (lf 16040911015) (lf 1153052355618258952) (lf 16040911015) (lf 16040911015))) (node (node (lf 117108525670547) (lf 3506559) (lf 8781713137456840015942) (lf 117108525670547)) (node (lf 103916265447573) (lf 9371810766343270563868) (lf 103916265447573) (lf 103916265447573)) (node (lf 22415261766) (lf 16845668388) (lf 22415261766) (lf 22415261766)) (node (lf 7852679219) (lf 1071957875914293304) (lf 7852679219) (lf 7852679219))) (node (node (lf 1269907) (lf 1144008874291871788) (lf 1269907) (lf 1269907)) (node (lf 1515701) (lf 7379517380278345973806) (lf 1515701) (lf 1515701)) (node (lf 48934106603593) (lf 1130533260654116912) (lf 48934106603593) (lf 48934106603593)) (node (lf 208914994659388) (lf 9076590800270807924758) (lf 208914994659388) (lf 208914994659388)))) (node (node (node (lf 4630683653) (lf 3326251) (lf 135253218738246) (lf 4630683653)) (node (lf 1044936279761125512) (lf 963886879429279828) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 1153027620231151792) (lf 8265105220901695832128) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1990887) (lf 82472499068936) (lf 1990887) (lf 1990887))) (node (node (lf 112711552835723) (lf 3539291) (lf 8781541988576371720240) (lf 112711552835723)) (node (lf 8781505959783715651726) (lf 8265042148516679974936) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 128106595131529) (lf 13959913614) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906726091) (lf 101164465455116) (lf 15906726091) (lf 15906726091))) (node (node (lf 7822230220957683957892) (lf 918823944382414872) (lf 140753863868504) (lf 7822230220957683957892)) (node (lf 34638441930791) (lf 7084333445201925619756) (lf 34638441930791) (lf 34638441930791)) (node (lf 8929188018558074372242) (lf 16846258284) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16443662517) (lf 96766955749396) (lf 16443662517) (lf 16443662517))) (node (node (lf 19193643030) (lf 864790095440904244) (lf 19193643030) (lf 19193643030)) (node (lf 2056381) (lf 7896125293534955274286) (lf 2056381) (lf 2056381)) (node (lf 190221686292554) (lf 140749837656120) (lf 190221686292554) (lf 190221686292554)) (node (lf 9408965512754617893054) (lf 1044917583902081046) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 2617434119) (lf 3277113) (lf 130857453863016) (lf 2617434119)) (node (lf 26941055131685) (lf 6420169582758764707864) (lf 26941055131685) (lf 26941055131685)) (node (lf 97926681079912863791333380) (lf 1130480481410842632) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315693605) (lf 130851011411976) (lf 7315693605) (lf 7315693605))) (node (node (lf 95667109314694) (lf 3309929) (lf 8707755016679445807160) (lf 95667109314694)) (node (lf 12953460911) (lf 7527046286976412385308) (lf 12953460911) (lf 12953460911)) (node (lf 59928551710789) (lf 792718756500865044) (lf 59928551710789) (lf 59928551710789)) (node (lf 130307833233580) (lf 1153030365653811212) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 118209782161559) (lf 864776894858919964) (lf 118209782161559) (lf 118209782161559)) (node (lf 135802102669463) (lf 7822239236948668891180) (lf 135802102669463) (lf 135802102669463)) (node (lf 134705007206597) (lf 1130512369127571492) (lf 134705007206597) (lf 134705007206597)) (node (lf 16577880279) (lf 1153022669609173012) (lf 16577880279) (lf 16577880279))) (node (node (lf 12148121765) (lf 1144013269854871604) (lf 12148121765) (lf 12148121765)) (node (lf 532541) (lf 7527136372163099492404) (lf 532541) (lf 532541)) (node (lf 1810525) (lf 138002669551686) (lf 1810525) (lf 1810525)) (node (lf 3449251) (lf 17181212708) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 155659) (lf 3277077) (lf 134152230699056) (lf 155659)) (node (lf 15503646887) (lf 954870336271843392) (lf 15503646887) (lf 15503646887)) (node (lf 516151) (lf 7896071254737473241142) (lf 516151) (lf 516151)) (node (lf 17114587351) (lf 138004547862616) (lf 17114587351) (lf 17114587351))) (node (node (lf 10268778631) (lf 3293511) (lf 1153030367264423972) (lf 10268778631)) (node (lf 130304007577741) (lf 6641611576436974796824) (lf 130304007577741) (lf 130304007577741)) (node (lf 127008023060679) (lf 140747891343368) (lf 127008023060679) (lf 127008023060679)) (node (lf 7986864231) (lf 1153030365385375752) (lf 7986864231) (lf 7986864231))) (node (node (lf 29139004497941) (lf 3375485) (lf 8707908145663846449220) (lf 29139004497941)) (node (lf 33538930286629) (lf 9371756723147742019612) (lf 33538930286629) (lf 33538930286629)) (node (lf 121509793800333) (lf 1130504671606538262) (lf 121509793800333) (lf 121509793800333)) (node (lf 139654017630382) (lf 15570419816) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 10330573028832560988180) (lf 878300894926897196) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 101717107974297) (lf 9371900847131911159852) (lf 101717107974297) (lf 101717107974297)) (node (lf 118211661586583) (lf 1130537658029604902) (lf 118211661586583) (lf 118211661586583)) (node (lf 17248886969) (lf 17181098006) (lf 17248886969) (lf 17248886969)))) (node (node (node (lf 1335443) (lf 3178789) (lf 127556503011396) (lf 1335443)) (node (lf 11879620745) (lf 1008916274136809539) (lf 11879620745) (lf 11879620745)) (node (lf 1441187619047702584) (lf 7527172407557188288576) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 942181) (lf 1130538762775740532) (lf 942181) (lf 942181))) (node (node (lf 1155085) (lf 3408215) (lf 8707908129171172032550) (lf 1155085)) (node (lf 11142328850567662002218) (lf 7822239225953552613400) (lf 11142328850567662002218) (lf 11142328850567662002218)) (node (lf 48933166948361) (lf 137998642561044) (lf 48933166948361) (lf 48933166948361)) (node (lf 9076870068535266164902) (lf 9530605580) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 117108525703317) (lf 734172511369134104) (lf 129756331606104) (lf 117108525703317)) (node (lf 103915996881045) (lf 8265042150715703230492) (lf 103915996881045) (lf 103915996881045)) (node (lf 15034097868) (lf 16845832248) (lf 15034097868) (lf 15034097868)) (node (lf 16577880275) (lf 135253890023542) (lf 16577880275) (lf 16577880275))) (node (node (lf 1279072875734867980) (lf 864786796906020910) (lf 1279072875734867980) (lf 1279072875734867980)) (node (lf 12953526425) (lf 8264961095818015064110) (lf 12953526425) (lf 12953526425)) (node (lf 48934106505241) (lf 1130538758212337712) (lf 48934106505241) (lf 48934106505241)) (node (lf 210015244697710) (lf 1153022669743390742) (lf 210015244697710) (lf 210015244697710)))) (node (node (node (lf 11074084997) (lf 3359023) (lf 15839395948) (lf 11074084997)) (node (lf 3154485291) (lf 1008922877850550356) (lf 3154485291) (lf 3154485291)) (node (lf 565315) (lf 9371864833728054919240) (lf 565315) (lf 565315)) (node (lf 1925315) (lf 936831194992132104) (lf 1925315) (lf 1925315))) (node (node (lf 112711552966797) (lf 3440993) (lf 1071971072335527984) (lf 112711552966797)) (node (lf 35737416622125) (lf 8265060162915189489688) (lf 35737416622125) (lf 35737416622125)) (node (lf 1044945627757707400) (lf 130852286742638) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 9224444023324234301610) (lf 127552744914956) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 5838675991) (lf 963859940656201752) (lf 1153056760107286632) (lf 5838675991)) (node (lf 65424767508503) (lf 9371729710346070769708) (lf 65424767508503) (lf 65424767508503)) (node (lf 64327135158293) (lf 16846340214) (lf 64327135158293) (lf 64327135158293)) (node (lf 1103514964915290292) (lf 9932832788) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 417827) (lf 900818886352986164) (lf 417827) (lf 417827)) (node (lf 2056383) (lf 8265096203806836424750) (lf 2056383) (lf 2056383)) (node (lf 2056413) (lf 114362363895876) (lf 2056413) (lf 2056413)) (node (lf 17248821441) (lf 8707908120375079010326) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 10134560903) (lf 3506491) (lf 134156257230956) (lf 10134560903)) (node (lf 26941055082509) (lf 7379400274593406222360) (lf 26941055082509) (lf 26941055082509)) (node (lf 125907840344261) (lf 10402988040) (lf 125907840344261) (lf 125907840344261)) (node (lf 15906709733) (lf 738665111585325064) (lf 15906709733) (lf 15906709733))) (node (node (lf 149536802701320) (lf 3408241) (lf 140749837107256) (lf 149536802701320)) (node (lf 3691421747) (lf 9371720694350722990108) (lf 3691421747) (lf 3691421747)) (node (lf 12249124504285601153092) (lf 882790749048438804) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 130307430383788) (lf 140746884317196) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 963853893275631750) (lf 900827138327379996) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 135801968320663) (lf 7379562415175108132908) (lf 135801968320663) (lf 135801968320663)) (node (lf 990909030104334484) (lf 1130534359360454692) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 17114783927) (lf 8707908119275567382548) (lf 17114783927) (lf 17114783927))) (node (node (lf 15369412773) (lf 900827140072210486) (lf 15369412773) (lf 15369412773)) (node (lf 4094009373) (lf 9371810779537410097204) (lf 4094009373) (lf 4094009373)) (node (lf 6510321693) (lf 1130533262130511942) (lf 6510321693) (lf 6510321693)) (node (lf 3383707) (lf 108862791794726) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1106053) (lf 3375389) (lf 108863999754296) (lf 1106053)) (node (lf 8486322024707295297670) (lf 1008911876090232867) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1040447) (lf 8265042165009354391606) (lf 1040447) (lf 1040447)) (node (lf 193520556802136) (lf 17181139032) (lf 193520556802136) (lf 193520556802136))) (node (node (lf 110511187370117) (lf 3391821) (lf 9076590809066900946982) (lf 110511187370117)) (node (lf 8707709976289488486564) (lf 7822203197156533583896) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 963880284776317062) (lf 1130493675819008012) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7986798631) (lf 140751448113160) (lf 7986798631) (lf 7986798631))) (node (node (lf 46731190509573) (lf 3473789) (lf 114362497564742) (lf 46731190509573)) (node (lf 64325524299813) (lf 7896026204447548293148) (lf 64325524299813) (lf 64325524299813)) (node (lf 8707800064226900869260) (lf 137998776336406) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7449944113) (lf 16509943926) (lf 7449944113) (lf 7449944113))) (node (node (lf 101715094462601) (lf 878307491996762156) (lf 101715094462601) (lf 101715094462601)) (node (lf 12953526455) (lf 6715425586424339398702) (lf 12953526455) (lf 12953526455)) (node (lf 135804116066455) (lf 1130511270421233712) (lf 135804116066455) (lf 135804116066455)) (node (lf 135256306679992) (lf 9076536757075279380502) (lf 135256306679992) (lf 135256306679992)))) (node (node (node (lf 872488965) (lf 3326245) (lf 135253084520516) (lf 872488965)) (node (lf 15637717129) (lf 1144024269602144328) (lf 15637717129) (lf 15637717129)) (node (lf 106115691389105) (lf 9371846814931498893376) (lf 106115691389105) (lf 106115691389105)) (node (lf 876611) (lf 9530572808) (lf 876611) (lf 876611))) (node (node (lf 3020005381) (lf 3178841) (lf 7231952435987167510576) (lf 3020005381)) (node (lf 97318524477583) (lf 7379562404179991855128) (lf 97318524477583) (lf 97318524477583)) (node (lf 114912455614661) (lf 2056334) (lf 114912455614661) (lf 114912455614661)) (node (lf 15638257865) (lf 1044913188271620108) (lf 15638257865) (lf 15638257865))) (node (node (lf 99516339626117) (lf 819744752580083736) (lf 1071984268622545000) (lf 99516339626117)) (node (lf 9002857885867424759972) (lf 9371864809538799108124) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5839167571) (lf 16845946950) (lf 5839167571) (lf 5839167571)) (node (lf 2007157) (lf 17181032536) (lf 2007157) (lf 2007157))) (node (node (lf 990878240020267148) (lf 963865988708352046) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 516147) (lf 7822284274044454305838) (lf 516147) (lf 516147)) (node (lf 53332287234073) (lf 138001058037816) (lf 53332287234073) (lf 53332287234073)) (node (lf 141304358953199) (lf 891795195497594902) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 13221601413) (lf 3522863) (lf 2097360) (lf 13221601413)) (node (lf 90068884478223274941366282) (lf 1008923970718318659) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1614019) (lf 7896161338824648720460) (lf 1614019) (lf 1614019)) (node (lf 8929278100447367282850) (lf 91268592222216) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 918828892453707914) (lf 3539297) (lf 8781713125362212110384) (lf 918828892453707914)) (node (lf 4362477615) (lf 8265105198911463276568) (lf 4362477615) (lf 4362477615)) (node (lf 630859) (lf 17181925518) (lf 630859) (lf 630859)) (node (lf 893029) (lf 17181016076) (lf 893029) (lf 893029))) (node (node (lf 5838659591) (lf 1144021517937393688) (lf 5838659591) (lf 5838659591)) (node (lf 93694038668630720082395158) (lf 7527082324569524437036) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 64327135043605) (lf 1130494776941264932) (lf 64327135043605) (lf 64327135043605)) (node (lf 69826975162455) (lf 134150351650836) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 1466531) (lf 954862087988478004) (lf 1466531) (lf 1466531)) (node (lf 1400987) (lf 9371954891426951331886) (lf 1400987) (lf 1400987)) (node (lf 2056415) (lf 1044942876092203076) (lf 2056415) (lf 2056415)) (node (lf 3195139) (lf 108862657576996) (lf 3195139) (lf 3195139)))) (node (node (node (lf 11208351879) (lf 3408193) (lf 135255903092846) (lf 11208351879)) (node (lf 90671650296583557193433100) (lf 8264843990133075312664) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 117111747289221) (lf 1130500272620437512) (lf 117111747289221) (lf 117111747289221)) (node (lf 16443613413) (lf 7305658325498614562824) (lf 16443613413) (lf 16443613413))) (node (node (lf 1543675923) (lf 3506547) (lf 1153030369411907652) (lf 1543675923)) (node (lf 12148170899) (lf 7379481341585722294300) (lf 12148170899) (lf 12148170899)) (node (lf 12249124504285601103884) (lf 1130531059751780372) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 1040495) (lf 1071938084704993300) (lf 1040495) (lf 1040495))) (node (node (lf 963870385950048390) (lf 954848888547205148) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 9076626847213796245654) (lf 8265006130714777223212) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1098999269653250196) (lf 1130500274633703462) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 140204310421687) (lf 91269531746326) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 8412526040113556504708) (lf 963870386754863158) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12953559213) (lf 9371846808334429126708) (lf 12953559213) (lf 12953559213)) (node (lf 761933) (lf 140754334302278) (lf 761933) (lf 761933)) (node (lf 3293449) (lf 129753513033766) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1597573) (lf 3490077) (lf 129754720993336) (lf 1597573)) (node (lf 15637733541) (lf 1144019866924613667) (lf 15637733541) (lf 15637733541)) (node (lf 12819292335) (lf 8265060179407863906358) (lf 12819292335) (lf 12819292335)) (node (lf 141302345474257) (lf 1130537662458789992) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 1138699) (lf 3359055) (lf 882796792335859750) (lf 1138699)) (node (lf 8707709976289488437388) (lf 7084360455804573614104) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1646665) (lf 1130512367516958732) (lf 1646665) (lf 1646665)) (node (lf 15638257863) (lf 8707908112678497615880) (lf 15638257863) (lf 15638257863))) (node (node (lf 86321931657363) (lf 3383707) (lf 140750776631366) (lf 86321931657363)) (node (lf 93091568025196665124454420) (lf 7527136358968959959068) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 7449698375) (lf 1130537656955863062) (lf 7449698375) (lf 7449698375)) (node (lf 202317522370608) (lf 828759097989333040) (lf 202317522370608) (lf 202317522370608))) (node (node (lf 828746454143238280) (lf 1008900880973791267) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12953526453) (lf 7896017207143898185774) (lf 12953526453) (lf 12953526453)) (node (lf 1108003719927611542) (lf 138002669371440) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2056435) (lf 7305658333195195957270) (lf 2056435) (lf 2056435)))) (node (node (node (lf 1409392645) (lf 3309863) (lf 127556637229126) (lf 1409392645)) (node (lf 15637880969) (lf 1008918473160097859) (lf 15637880969) (lf 15637880969)) (node (lf 141300197695665) (lf 9371864829330008408128) (lf 141300197695665) (lf 141300197695665)) (node (lf 1990885) (lf 81372987424776) (lf 1990885) (lf 1990885))) (node (node (lf 42334217805837) (lf 3391835) (lf 1153022671488221232) (lf 42334217805837)) (node (lf 131403384938639) (lf 8265006119719660945432) (lf 131403384938639) (lf 131403384938639)) (node (lf 114912455614601) (lf 138001058480184) (lf 114912455614601) (lf 114912455614601)) (node (lf 1908965) (lf 675616915825278988) (lf 1908965) (lf 1908965))) (node (node (lf 6641530511650192507012) (lf 878307490654584856) (lf 140753461969006) (lf 6641530511650192507012)) (node (lf 9002857885867424645268) (lf 9371909845535072895004) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16309199059) (lf 2056280) (lf 16309199059) (lf 16309199059)) (node (lf 7852564533) (lf 6789077440436839301140) (lf 7852564533) (lf 7852564533))) (node (node (lf 19193643030) (lf 1144009973803499566) (lf 19193643030) (lf 19193643030)) (node (lf 1564861) (lf 7822320302841473335342) (lf 1564861) (lf 1564861)) (node (lf 12691792317210438467608) (lf 1098979474550980664) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 9445881521099734106334) (lf 1153030366324899862) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1105927) (lf 3408183) (lf 16375513176) (lf 1105927)) (node (lf 11745452171) (lf 1144037459110920227) (lf 11745452171) (lf 11745452171)) (node (lf 1613893) (lf 9371909871923351961676) (lf 1613893) (lf 1613893)) (node (lf 7047258181) (lf 13959757832) (lf 7047258181) (lf 7047258181))) (node (node (lf 9597698182) (lf 3342691) (lf 936856486981173304) (lf 9597698182)) (node (lf 401453) (lf 6641602571436743295004) (lf 401453) (lf 401453)) (node (lf 13758980235) (lf 16845537300) (lf 13758980235) (lf 13758980235)) (node (lf 7315497005) (lf 936845488911941644) (lf 7315497005) (lf 7315497005))) (node (node (lf 100615582834835) (lf 810737553593761820) (lf 100615582834835) (lf 100615582834835)) (node (lf 101717107957911) (lf 9371756731943835041836) (lf 101717107957911) (lf 101717107957911)) (node (lf 102762974726246480931749908) (lf 1130504672546062372) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 13798732086116386258998) (lf 6789149498030877360148) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 10773348927599370608674) (lf 1008905279020490804) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 1548349) (lf 7896026217641687826484) (lf 1548349) (lf 1548349)) (node (lf 1728667) (lf 1130537660042870852) (lf 1728667) (lf 1728667)) (node (lf 3318163) (lf 129753378816036) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13356032135) (lf 3547567) (lf 17181884534) (lf 13356032135)) (node (lf 90673421238059478307602444) (lf 6715389545532692463640) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 8412670170696942895236) (lf 114359612276744) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443547813) (lf 7305739390291907379208) (lf 16443547813) (lf 16443547813))) (node (node (lf 12013723795) (lf 3309941) (lf 1071971073677705284) (lf 12013723795)) (node (lf 16308920467) (lf 8264925057125391384604) (lf 16308920467) (lf 16308920467)) (node (lf 130305886871749) (lf 140754333892628) (lf 130305886871749) (lf 130305886871749)) (node (lf 7449960495) (lf 11007016996) (lf 7449960495) (lf 7449960495))) (node (node (lf 48929945346069) (lf 1008892084880957468) (lf 48929945346069) (lf 48929945346069)) (node (lf 31339772813337) (lf 8265042159511796252716) (lf 31339772813337) (lf 31339772813337)) (node (lf 65426915254295) (lf 891803996086911014) (lf 65426915254295) (lf 65426915254295)) (node (lf 16577896681) (lf 108861718052886) (lf 16577896681) (lf 16577896681))) (node (node (lf 10846928735012479320070) (lf 1144014369366499382) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12684992669) (lf 9371864822732938641460) (lf 12684992669) (lf 12684992669)) (node (lf 15101305037) (lf 138004280246376) (lf 15101305037) (lf 15101305037)) (node (lf 3375377) (lf 101166881374256) (lf 3375377) (lf 3375377)))))) (node (node (node (node (node (lf 155655) (lf 3522835) (lf 127555160834096) (lf 155655)) (node (lf 11745419399) (lf 918839882200670272) (lf 11745419399) (lf 11745419399)) (node (lf 532543) (lf 7379562420672666271798) (lf 532543) (lf 532543)) (node (lf 1008927826794610844) (lf 138005219770486) (lf 1008927826794610844) (lf 1008927826794610844))) (node (node (lf 1677795333) (lf 3162439) (lf 1153018272636338212) (lf 1677795333)) (node (lf 130304007577765) (lf 7895981166252251250712) (lf 130304007577765) (lf 130304007577765)) (node (lf 5839052807) (lf 1130534357481406472) (lf 5839052807) (lf 5839052807)) (node (lf 7986815079) (lf 1153029265873731592) (lf 7986815079) (lf 7986815079))) (node (node (lf 29139004465171) (lf 3449251) (lf 1071964470836396100) (lf 29139004465171)) (node (lf 64325255864371) (lf 7822230220953321111580) (lf 64325255864371) (lf 64325255864371)) (node (lf 114912724033677) (lf 1130494776001740822) (lf 114912724033677) (lf 114912724033677)) (node (lf 1144045712696983726) (lf 13288718406) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 48929945329673) (lf 783720904101576748) (lf 48929945329673) (lf 48929945329673)) (node (lf 1405158271937314840) (lf 9371864818334892130348) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 12618104419557713788950) (lf 1130531060959739942) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 17248985321) (lf 130851950936086) (lf 17248985321) (lf 17248985321)))) (node (node (node (lf 1204363) (lf 3473695) (lf 108864805060676) (lf 1204363)) (node (lf 15637880999) (lf 954873083104755784) (lf 15637880999) (lf 15637880999)) (node (lf 35738222010417) (lf 8265105215404137693238) (lf 35738222010417) (lf 35738222010417)) (node (lf 140752589668560) (lf 1130537662861443182) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 13624270987) (lf 3391829) (lf 140751448358950) (lf 13624270987)) (node (lf 11142112670088899674150) (lf 7084369463003828371480) (lf 11142112670088899674150) (lf 11142112670088899674150)) (node (lf 48933166964745) (lf 1130537656284774412) (lf 48933166964745) (lf 48933166964745)) (node (lf 16577781959) (lf 1153055654153191432) (lf 16577781959) (lf 16577781959))) (node (node (lf 117110136283283) (lf 3539327) (lf 1153055658313941062) (lf 117110136283283)) (node (lf 101716973625493) (lf 7527172387765978988572) (lf 101716973625493) (lf 101716973625493)) (node (lf 123709085556937) (lf 16845684774) (lf 123709085556937) (lf 123709085556937)) (node (lf 13651122103080490516530) (lf 140750642856004) (lf 13651122103080490516530) (lf 13651122103080490516530))) (node (node (lf 1269899) (lf 1144021519279570988) (lf 1269899) (lf 1269899)) (node (lf 12416622745) (lf 7527091332868290822190) (lf 12416622745) (lf 12416622745)) (node (lf 48934106603545) (lf 1071953478740197424) (lf 48934106603545) (lf 48934106603545)) (node (lf 208914457788476) (lf 7305739397988488773654) (lf 208914457788476) (lf 208914457788476)))) (node (node (node (lf 4630814725) (lf 3375405) (lf 17181491270) (lf 4630814725)) (node (lf 1044936280432230536) (lf 963886881576763476) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 1153027620231119024) (lf 9371909865326282195008) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1892547) (lf 6124994647185017716744) (lf 1892547) (lf 1892547))) (node (node (lf 95118293049477) (lf 3318163) (lf 1153030368069730352) (lf 95118293049477)) (node (lf 8781505959783715618958) (lf 9371846792941266337816) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 128107132035209) (lf 10403037272) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040943819) (lf 108861046964236) (lf 16040943819) (lf 16040943819))) (node (node (lf 7822230220957885309060) (lf 918817891968114712) (lf 140753998102616) (lf 7822230220957885309060)) (node (lf 34638441930775) (lf 7822203208151649861676) (lf 34638441930775) (lf 34638441930775)) (node (lf 1744981) (lf 16846274670) (lf 1744981) (lf 1744981)) (node (lf 16443547861) (lf 101165002326036) (lf 16443547861) (lf 16443547861))) (node (node (lf 303139) (lf 878307492533633076) (lf 303139) (lf 303139)) (node (lf 1564851) (lf 8265060175009817395246) (lf 1564851) (lf 1564851)) (node (lf 1827037) (lf 140754334187576) (lf 1827037) (lf 1827037)) (node (lf 17249067233) (lf 1062931982679998486) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 4764917767) (lf 3359035) (lf 134155988795496) (lf 4764917767)) (node (lf 24741897609229) (lf 6641530511643681980440) (lf 24741897609229) (lf 24741897609229)) (node (lf 97926681115941660810297348) (lf 137998239858696) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852564549) (lf 135249057988616) (lf 7852564549) (lf 7852564549))) (node (node (lf 3288440841) (lf 3342697) (lf 8781541992974418231352) (lf 3288440841)) (node (lf 12953460909) (lf 7822194192156302082076) (lf 12953460909) (lf 12953460909)) (node (lf 42336231399437) (lf 1130500273425743892) (lf 42336231399437) (lf 42336231399437)) (node (lf 1067481769849749676) (lf 114358605250572) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 118209782145171) (lf 878307490923020316) (lf 118209782145171) (lf 118209782145171)) (node (lf 100617327796375) (lf 7896026213243641315372) (lf 100617327796375) (lf 100617327796375)) (node (lf 121510330671253) (lf 137999715860516) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577880247) (lf 1153030366190682132) (lf 16577880247) (lf 16577880247))) (node (node (lf 11611185285) (lf 864791194952532022) (lf 11611185285) (lf 11611185285)) (node (lf 4094074925) (lf 7822284277342989189172) (lf 4094074925) (lf 4094074925)) (node (lf 6510321749) (lf 108862053744710) (lf 6510321749) (lf 6510321749)) (node (lf 3482023) (lf 96768163708966) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 548875) (lf 3162391) (lf 135251742343216) (lf 548875)) (node (lf 15503515783) (lf 963875884313002048) (lf 15503515783) (lf 15503515783)) (node (lf 8523341879) (lf 8265006136212335362102) (lf 8523341879) (lf 8523341879)) (node (lf 1843297) (lf 138004682096728) (lf 1843297) (lf 1843297))) (node (node (lf 110511187370119) (lf 3342663) (lf 140748494929956) (lf 110511187370119)) (node (lf 103915460010125) (lf 7084333434206809341976) (lf 103915460010125) (lf 103915460010125)) (node (lf 118210990497927) (lf 1130484879725854732) (lf 118210990497927) (lf 118210990497927)) (node (lf 7449927751) (lf 114358336815112) (lf 7449927751) (lf 7449927751))) (node (node (lf 46731190542357) (lf 3391869) (lf 1153049061109858372) (lf 46731190542357)) (node (lf 31339638464533) (lf 7084369465202851627036) (lf 31339638464533) (lf 31339638464533)) (node (lf 130305886822541) (lf 1130511268676403222) (lf 130305886822541) (lf 130305886822541)) (node (lf 1144045712696983726) (lf 15838855276) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 10330573028832560988168) (lf 819749701120606252) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 12416639157) (lf 8265105209906579554348) (lf 12416639157) (lf 12416639157)) (node (lf 135804116164759) (lf 1130538757541249062) (lf 135804116164759) (lf 135804116164759)) (node (lf 140753999134952) (lf 6125057705276382412822) (lf 140753999134952) (lf 140753999134952)))) (node (node (node (lf 1597587) (lf 3195173) (lf 129755526299716) (lf 1597587)) (node (lf 15637815461) (lf 1008916280780783688) (lf 15637815461) (lf 15637815461)) (node (lf 1441187619047702576) (lf 7822320312737077985344) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 827427) (lf 140754334679156) (lf 827427) (lf 827427))) (node (node (lf 1946263563) (lf 3424599) (lf 1153049059096592422) (lf 1946263563)) (node (lf 11142328850567662002214) (lf 7896026202248525037592) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 57729259970569) (lf 85222218645526) (lf 57729259970569) (lf 57729259970569)) (node (lf 1908841) (lf 882783601685987340) (lf 1908841) (lf 1908841))) (node (node (lf 99516071190661) (lf 774708756306296856) (lf 135253889826904) (lf 99516071190661)) (node (lf 134702859460757) (lf 9371846795140289593372) (lf 134702859460757) (lf 134702859460757)) (node (lf 15034097864) (lf 13154607172) (lf 15034097864) (lf 15034097864)) (node (lf 16577880243) (lf 17181573262) (lf 16577880243) (lf 16577880243))) (node (node (lf 10478164998020038557708) (lf 900827139535339566) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 1515673) (lf 9371765740242601426990) (lf 1515673) (lf 1515673)) (node (lf 53332287332425) (lf 1130511270958104632) (lf 53332287332425) (lf 53332287332425)) (node (lf 210015244697662) (lf 882787996242837526) (lf 210015244697662) (lf 210015244697662)))) (node (node (node (lf 13221568645) (lf 3408175) (lf 15973613678) (lf 13221568645)) (node (lf 3020251147) (lf 1144030864524427348) (lf 3020251147) (lf 3020251147)) (node (lf 581699) (lf 9371900862525073948744) (lf 581699) (lf 581699)) (node (lf 1925283) (lf 675614716802023432) (lf 1925283) (lf 1925283))) (node (node (lf 774704907278172292) (lf 3473761) (lf 1044931877553242160) (lf 774704907278172292)) (node (lf 3288719405) (lf 9371864807339775852568) (lf 3288719405) (lf 3288719405)) (node (lf 1044949476249747592) (lf 138004682358894) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1941613) (lf 129751768203276) (lf 1941613) (lf 1941613))) (node (node (lf 47832447000599) (lf 1008889885857701912) (lf 47832447000599) (lf 47832447000599)) (node (lf 30239992635415) (lf 6715425585324827770924) (lf 30239992635415) (lf 30239992635415)) (node (lf 64327403610181) (lf 2097307) (lf 64327403610181) (lf 64327403610181)) (node (lf 2023543) (lf 127553281785876) (lf 2023543) (lf 2023543))) (node (node (lf 1351843) (lf 900827139937992756) (lf 1351843) (lf 1351843)) (node (lf 1466539) (lf 9371900848231422787630) (lf 1466539) (lf 1466539)) (node (lf 1810587) (lf 138002669535300) (lf 1810587) (lf 1810587)) (node (lf 141304291655872) (lf 91270471270436) (lf 141304291655872) (lf 141304291655872)))) (node (node (node (lf 11208302727) (lf 3522875) (lf 135255768875116) (lf 11208302727)) (node (lf 59926672416805) (lf 7526974227183351070744) (lf 59926672416805) (lf 59926672416805)) (node (lf 112713432342661) (lf 16845438984) (lf 112713432342661) (lf 112713432342661)) (node (lf 16443580645) (lf 8707601867903835865096) (lf 16443580645) (lf 16443580645))) (node (node (lf 18254004236) (lf 3457393) (lf 1153051259327840312) (lf 18254004236)) (node (lf 3691405331) (lf 6641611578635998052380) (lf 3691405331) (lf 3691405331)) (node (lf 12249052438445024641036) (lf 1130512368053829652) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 1957999) (lf 1153049057351761932) (lf 1957999) (lf 1957999))) (node (node (lf 963870386017198226) (lf 918820090991370268) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 7010591510958326464662) (lf 7527136367765052981292) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1098999269653364884) (lf 1130537657895387172) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16577781975) (lf 1153052356423565332) (lf 16577781975) (lf 16577781975))) (node (node (lf 99517413499013) (lf 918834390481076278) (lf 99517413499013) (lf 99517413499013)) (node (lf 499757) (lf 7822320306140008218676) (lf 499757) (lf 499757)) (node (lf 6241820749) (lf 1130534361642156102) (lf 6241820749) (lf 6241820749)) (node (lf 3178761) (lf 13960003622) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1138821) (lf 3391773) (lf 13960151096) (lf 1138821)) (node (lf 11879637157) (lf 1008911880586788928) (lf 11879637157) (lf 11879637157)) (node (lf 12953575607) (lf 9371846809433940754486) (lf 12953575607) (lf 12953575607)) (node (lf 23623114844) (lf 17181925464) (lf 23623114844) (lf 23623114844))) (node (node (lf 13490004101) (lf 3440973) (lf 1153018272770555942) (lf 13490004101)) (node (lf 8707655931444491223180) (lf 7895990173451506008088) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1035937878814244998) (lf 1130494775330652172) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 6912794663) (lf 1062924286098604040) (lf 6912794663) (lf 6912794663))) (node (node (lf 46732801187861) (lf 3506557) (lf 1044949476047650886) (lf 46732801187861)) (node (lf 64324987297813) (lf 8264961085922410414108) (lf 64324987297813) (lf 64324987297813)) (node (lf 8707854109071898132620) (lf 1130531059885998102) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7315726385) (lf 2097294) (lf 7315726385) (lf 7315726385))) (node (node (lf 101715094446217) (lf 954857689941966892) (lf 101715094446217) (lf 101715094446217)) (node (lf 12416639129) (lf 7084360467899201519662) (lf 12416639129) (lf 12416639129)) (node (lf 1108007568553951430) (lf 891809493645049904) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 140753999036600) (lf 6494001593950499291158) (lf 140753999036600) (lf 140753999036600)))) (node (node (node (lf 1409359877) (lf 3162407) (lf 17181474884) (lf 1409359877)) (node (lf 12416589961) (lf 954875276826345539) (lf 12416589961) (lf 12416589961)) (node (lf 141300197744817) (lf 7822338327135587500096) (lf 141300197744817) (lf 141300197744817)) (node (lf 106994141370981130044981282) (lf 114358739861512) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 3020136461) (lf 3211609) (lf 7305739412282139934768) (lf 3020136461)) (node (lf 131403519221927) (lf 7527136356769936703512) (lf 131403519221927) (lf 131403519221927)) (node (lf 128106595147973) (lf 90170356514852) (lf 128106595147973) (lf 128106595147973)) (node (lf 1908967) (lf 81373255860236) (lf 1908967) (lf 1908967))) (node (node (lf 117108525670533) (lf 864774695634100248) (lf 140753059315816) (lf 117108525670533)) (node (lf 9002857885867424759956) (lf 8265096193911231774748) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 5704933395) (lf 1704091) (lf 5704933395) (lf 5704933395)) (node (lf 7852679253) (lf 140753327210604) (lf 7852679253) (lf 7852679253))) (node (node (lf 990895282651873428) (lf 1008901980485435427) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 516139) (lf 7896071250339426730030) (lf 516139) (lf 516139)) (node (lf 12691792317210438565960) (lf 1130531062167699512) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 141304358953151) (lf 8560181045397803286550) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 11074183301) (lf 3391797) (lf 15570108504) (lf 11074183301)) (node (lf 11745468587) (lf 1144031964036055126) (lf 11745468587) (lf 11745468587)) (node (lf 1630403) (lf 8265096220299510841420) (lf 1630403) (lf 1630403)) (node (lf 1876069) (lf 101164197019656) (lf 1876069) (lf 1876069))) (node (node (lf 7527046286980775231620) (lf 3162467) (lf 1153051258790969392) (lf 7527046286980775231620)) (node (lf 401455) (lf 9371909843336049639448) (lf 401455) (lf 401455)) (node (lf 876619) (lf 698140415546802196) (lf 876619) (lf 876619)) (node (lf 893005) (lf 8707601870102859120652) (lf 893005) (lf 893005))) (node (node (lf 5838921751) (lf 774708756574732316) (lf 5838921751) (lf 5838921751)) (node (lf 93696104730989123407855654) (lf 7822230229749414133804) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 102762974726248130400632900) (lf 792723704772952100) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 69826975031351) (lf 135249863294996) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1351717) (lf 954870335466537012) (lf 1351717) (lf 1351717)) (node (lf 2056363) (lf 7084369478396991160372) (lf 2056363) (lf 2056363)) (node (lf 1826971) (lf 1130531062973005892) (lf 1826971) (lf 1826971)) (node (lf 3219847) (lf 13959987236) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13355835527) (lf 3473729) (lf 17181818990) (lf 13355835527)) (node (lf 90673421238059478307651620) (lf 9371648634557661675544) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8412670172896167502018) (lf 1130504670667014152) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15906676933) (lf 8707610875103090622472) (lf 15906676933) (lf 15906676933))) (node (node (lf 10109185075051545919507) (lf 3539315) (lf 114362363347012) (lf 10109185075051545919507)) (node (lf 16308936883) (lf 7527055294175667142684) (lf 16308936883) (lf 16308936883)) (node (lf 114912724082885) (lf 1130533258775068692) (lf 114912724082885) (lf 114912724082885)) (node (lf 8523735087) (lf 10067492886) (lf 8523735087) (lf 8523735087))) (node (node (lf 1253401) (lf 963859940924637212) (lf 1253401) (lf 1253401)) (node (lf 9076653869361651826838) (lf 9371810775139363586092) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1761367) (lf 828753601303609382) (lf 1761367) (lf 1761367)) (node (lf 140204310192311) (lf 96767089967126) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1368103) (lf 1008906383028650038) (lf 1368103) (lf 1368103)) (node (lf 12953559197) (lf 7822338320538517733428) (lf 12953559197) (lf 12953559197)) (node (lf 6241755165) (lf 13959913560) (lf 6241755165) (lf 6241755165)) (node (lf 3326217) (lf 130853024677926) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1138823) (lf 3522845) (lf 130854232637496) (lf 1138823)) (node (lf 12416589991) (lf 1144019869408149568) (lf 12416589991) (lf 12416589991)) (node (lf 17114325175) (lf 9371864823832450269238) (lf 17114325175) (lf 17114325175)) (node (lf 1153045214564942032) (lf 1130538761970434152) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 1197998185629450251) (lf 3408207) (lf 8707745999584586399782) (lf 1197998185629450251)) (node (lf 1433647) (lf 7379508360984463310872) (lf 1433647) (lf 1433647)) (node (lf 48933166964805) (lf 85221547114508) (lf 48933166964805) (lf 48933166964805)) (node (lf 15638257831) (lf 1153049057083326472) (lf 15638257831) (lf 15638257831))) (node (node (lf 99516071190675) (lf 3408255) (lf 8707908146763358076998) (lf 99516071190675)) (node (lf 101716973740181) (lf 7822284264148849655836) (lf 101716973740181) (lf 101716973740181)) (node (lf 183625824419910) (lf 1130538756467507222) (lf 183625824419910) (lf 183625824419910)) (node (lf 202317522337840) (lf 1071953477867782192) (lf 202317522337840) (lf 202317522337840))) (node (node (lf 101165338640520) (lf 1008900885470511148) (lf 101165338640520) (lf 101165338640520)) (node (lf 106115288703129) (lf 8264952088618760306734) (lf 106115288703129) (lf 106115288703129)) (node (lf 1108007568553853078) (lf 96767425839152) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2056427) (lf 747680007421476886) (lf 2056427) (lf 2056427)))) (node (node (node (lf 2483134469) (lf 3326247) (lf 129755660517446) (lf 2483134469)) (node (lf 828759099600830600) (lf 1008918479804039244) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 869299194305118384) (lf 7896161332227578953792) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1876163) (lf 666607517547266056) (lf 1876163) (lf 1876163))) (node (node (lf 81000834017453136196747268) (lf 3440987) (lf 1153029268558086192) (lf 81000834017453136196747268)) (node (lf 7010555477762724118670) (lf 9371810764144247308312) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 128106595147913) (lf 107762542559300) (lf 128106595147913) (lf 128106595147913)) (node (lf 1908937) (lf 90169349013516) (lf 1908937) (lf 1908937))) (node (node (lf 7822122132367603810436) (lf 900809545872900120) (lf 140753864622196) (lf 7822122132367603810436)) (node (lf 1499191) (lf 9371954881531346681884) (lf 1499191) (lf 1499191)) (node (lf 14295916691) (lf 15570526312) (lf 14295916691) (lf 14295916691)) (node (lf 7852433461) (lf 675621313871790100) (lf 7852433461) (lf 7852433461))) (node (node (lf 2342934) (lf 1144021519413788718) (lf 2342934) (lf 2342934)) (node (lf 1548467) (lf 7896107279136445759534) (lf 1548467) (lf 1548467)) (node (lf 12691792317210304249880) (lf 1130537659237564472) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 9445881521099734106302) (lf 114359276339222) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 1543577607) (lf 3424567) (lf 16509747288) (lf 1543577607)) (node (lf 15772016811) (lf 1144037461594194016) (lf 15772016811) (lf 15772016811)) (node (lf 46734412161093) (lf 9371954907919625748556) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047258149) (lf 9127526408) (lf 7047258149) (lf 7047258149))) (node (node (lf 95667109314694) (lf 3178857) (lf 936857586492817464) (lf 95667109314694)) (node (lf 532529) (lf 6715389547731715719196) (lf 532529) (lf 532529)) (node (lf 15772246155) (lf 1130493676355878932) (lf 15772246155) (lf 15772246155)) (node (lf 130307900154029) (lf 1153018271025725452) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 118207768879251) (lf 878300893853155356) (lf 118207768879251) (lf 118207768879251)) (node (lf 105015777091735) (lf 7084369473998944649260) (lf 105015777091735) (lf 105015777091735)) (node (lf 134704470319301) (lf 882795697320525860) (lf 134704470319301) (lf 134704470319301)) (node (lf 13798700558169410289718) (lf 1153018271562596372) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 10773348923200854310916) (lf 1008913530995081268) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 4362575925) (lf 8264961099116549947444) (lf 4362575925) (lf 4362575925)) (node (lf 2056395) (lf 1130538759554515012) (lf 2056395) (lf 2056395)) (node (lf 3326211) (lf 130852890460196) (lf 3326211) (lf 3326211)))) (node (node (node (lf 7305658333200028598407) (lf 3178821) (lf 9002758795676143108132) (lf 7305658333200028598407)) (node (lf 97318390292645) (lf 7084324427007554584600) (lf 97318390292645) (lf 97318390292645)) (node (lf 8412670172895966150788) (lf 138002669043720) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15369543845) (lf 936849886690082824) (lf 15369543845) (lf 15369543845))) (node (node (lf 14161207443) (lf 3162487) (lf 1098992671441977412) (lf 14161207443)) (node (lf 8929043885775664726162) (lf 9371729701549977747484) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 112713566560397) (lf 10403102742) (lf 112713566560397) (lf 112713566560397)) (node (lf 8523735087) (lf 11141234726) (lf 8523735087) (lf 8523735087))) (node (node (lf 31337759301641) (lf 1008913529384468508) (lf 31337759301641) (lf 31337759301641)) (node (lf 35737953558553) (lf 9371846803936382615596) (lf 35737953558553) (lf 35737953558553)) (node (lf 47834326425623) (lf 1130512369261789222) (lf 47834326425623) (lf 47834326425623)) (node (lf 16577896633) (lf 13959872534) (lf 16577896633) (lf 16577896633))) (node (node (lf 10847144912193109418018) (lf 1144021519950659638) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 864795044384964764) (lf 8265096207105371308084) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 15101304989) (lf 138004548681836) (lf 15101304989) (lf 15101304989)) (node (lf 3408145) (lf 107763951239216) (lf 3408145) (lf 3408145)))))) (node (node (node (node (node (lf 286727) (lf 3178773) (lf 129754184122416) (lf 286727)) (node (lf 15503581351) (lf 954868685058244672) (lf 15503581351) (lf 15503581351)) (node (lf 8523358271) (lf 7527136373262611120182) (lf 8523358271) (lf 8523358271)) (node (lf 15101321431) (lf 127553751547992) (lf 15101321431) (lf 15101321431))) (node (node (lf 4899151881) (lf 3211591) (lf 1153022670682914852) (lf 4899151881)) (node (lf 103915728511117) (lf 8264916047727113371672) (lf 103915728511117) (lf 103915728511117)) (node (lf 6912794631) (lf 1130537656016338952) (lf 6912794631) (lf 6912794631)) (node (lf 7047274567) (lf 936857583271591944) (lf 7047274567) (lf 7047274567))) (node (node (lf 46731190509587) (lf 3187075) (lf 1107993268392230980) (lf 46731190509587)) (node (lf 64324987412517) (lf 7896017197248293535772) (lf 64324987412517) (lf 64324987412517)) (node (lf 130306155323533) (lf 1130500273559961622) (lf 130306155323533) (lf 130306155323533)) (node (lf 131407344877742) (lf 1704078) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 48932092846101) (lf 878297596391964716) (lf 48932092846101) (lf 48932092846101)) (node (lf 106115288719541) (lf 7896161321232462676012) (lf 106115288719541) (lf 106115288719541)) (node (lf 12618104419007622332438) (lf 1130533259983028262) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 17248985273) (lf 134150485868566) (lf 17248985273) (lf 17248985273)))) (node (node (node (lf 1335435) (lf 3490079) (lf 13960249412) (lf 1335435)) (node (lf 15637733513) (lf 954873085252239432) (lf 15637733513) (lf 15637733513)) (node (lf 11806208975238779568176) (lf 9371909859828724056118) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 140752589652176) (lf 1130538762373087342) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 13624500363) (lf 3424597) (lf 1062940778773020710) (lf 13624500363)) (node (lf 91277957943850287122169894) (lf 7379517368183718068248) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 57729259986953) (lf 1130538755796418572) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577781927) (lf 1153056753664835592) (lf 16577781927) (lf 16577781927))) (node (node (lf 86321931657349) (lf 95668450910254) (lf 1153056757825585222) (lf 86321931657349)) (node (lf 134702591025317) (lf 7822320292945868685340) (lf 134702591025317) (lf 134702591025317)) (node (lf 123159329734856) (lf 11812429872) (lf 123159329734856) (lf 123159329734856)) (node (lf 16577896691) (lf 13959807064) (lf 16577896691) (lf 16577896691))) (node (node (lf 1286173) (lf 810743601377476654) (lf 1286173) (lf 1286173)) (node (lf 12953526425) (lf 7822239238048180518958) (lf 12953526425) (lf 12953526425)) (node (lf 53332287348809) (lf 1130534360165761072) (lf 53332287348809) (lf 53332287348809)) (node (lf 1711431637323710524) (lf 936849887629606934) (lf 1711431637323710524) (lf 1711431637323710524)))) (node (node (node (lf 9463472261) (lf 3391789) (lf 1704024) (lf 9463472261)) (node (lf 1044936280432214152) (lf 1008922875703066708) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 1153027620096901296) (lf 9371954901322555981888) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1892515) (lf 6789077433839769534472) (lf 1892515) (lf 1892515))) (node (node (lf 112710479093893) (lf 3375457) (lf 1044949474571255856) (lf 112710479093893)) (node (lf 8781505959233624260750) (lf 7822338305145354944536) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1044949476249747652) (lf 16845488216) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16040943787) (lf 13959790604) (lf 16040943787) (lf 16040943787))) (node (node (lf 1237015) (lf 954852741401444376) (lf 9003074085033454960744) (lf 1237015)) (node (lf 31339772698647) (lf 7895990184446622285868) (lf 31339772698647) (lf 31339772698647)) (node (lf 64327135158341) (lf 16375832692) (lf 64327135158341) (lf 64327135158341)) (node (lf 16443547829) (lf 107762072190996) (lf 16443547829) (lf 16443547829))) (node (node (lf 319523) (lf 900818886352863267) (lf 319523) (lf 319523)) (node (lf 1564843) (lf 9371864819434403758126) (lf 1564843) (lf 1564843)) (node (lf 1810643) (lf 891820488761327684) (lf 1810643) (lf 1810643)) (node (lf 17249067201) (lf 1098960780235833366) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 4765048839) (lf 3391803) (lf 135255500439656) (lf 4765048839)) (node (lf 59926403964965) (lf 6715317487938654404632) (lf 59926403964965) (lf 59926403964965)) (node (lf 97926681115943859833552900) (lf 1130484879457419272) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7852564517) (lf 17180983304) (lf 7852564517) (lf 7852564517))) (node (node (lf 149536802701320) (lf 3285391) (lf 114361558040632) (lf 149536802701320)) (node (lf 105564995961004) (lf 7895981168451274506268) (lf 105564995961004) (lf 105564995961004)) (node (lf 51132458639373) (lf 828747553519894548) (lf 51132458639373) (lf 51132458639373)) (node (lf 130307833036972) (lf 1044949472155336716) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 118209782145159) (lf 900809546141335580) (lf 118209782145159) (lf 118209782145159)) (node (lf 135801968418967) (lf 8264961094718503436332) (lf 135801968418967) (lf 135801968418967)) (node (lf 134704470204565) (lf 1044925283906158628) (lf 134704470204565) (lf 134704470204565)) (node (lf 17114783975) (lf 1062930883168370708) (lf 17114783975) (lf 17114783975))) (node (node (lf 15369347237) (lf 900819991971561526) (lf 15369347237) (lf 15369347237)) (node (lf 4094074909) (lf 7896071253637961613364) (lf 4094074909) (lf 4094074909)) (node (lf 6510321741) (lf 138001997561926) (lf 6510321741) (lf 6510321741)) (node (lf 3514795) (lf 101166210285606) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 548883) (lf 3277079) (lf 17181311024) (lf 548883)) (node (lf 100617059360903) (lf 963875879145463872) (lf 100617059360903) (lf 100617059360903)) (node (lf 516143) (lf 9371810780636921724982) (lf 516143) (lf 516143)) (node (lf 193520556802136) (lf 138005084799064) (lf 193520556802136) (lf 193520556802136))) (node (node (lf 13490004103) (lf 3457353) (lf 1153049058962374692) (lf 13490004103)) (node (lf 130303739076749) (lf 7379481339386699038744) (lf 130303739076749) (lf 130303739076749)) (node (lf 127008023044231) (lf 10403020812) (lf 127008023044231) (lf 127008023044231)) (node (lf 7449927719) (lf 1044949471886901256) (lf 7449927719) (lf 7449927719))) (node (node (lf 46732801155093) (lf 3416479) (lf 9003074065242245660740) (lf 46732801155093)) (node (lf 64325255864357) (lf 7379517370382741323804) (lf 64325255864357) (lf 64325255864357)) (node (lf 8707854109071898132676) (lf 1130512368188047382) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7449976937) (lf 15973073006) (lf 7449976937) (lf 7449976937))) (node (node (lf 84122774184073) (lf 864785690750451747) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953526455) (lf 9371909854331165917228) (lf 12953526455) (lf 12953526455)) (node (lf 135804653068487) (lf 1130504673351368752) (lf 135804653068487) (lf 135804653068487)) (node (lf 1153056760913526968) (lf 738672808166719510) (lf 1153056760913526968) (lf 1153056760913526968)))) (node (node (node (lf 7158066364012550996100) (lf 3260709) (lf 130855037943876) (lf 7158066364012550996100)) (node (lf 12416491657) (lf 1144024267454660680) (lf 12416491657) (lf 12416491657)) (node (lf 1441187619047669808) (lf 7896107289032050409536) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 942183) (lf 76974940848136) (lf 942183) (lf 942183))) (node (node (lf 3020005387) (lf 3473751) (lf 1153051258119880742) (lf 3020005387)) (node (lf 97318524510375) (lf 8264961083723387158552) (lf 97318524510375) (lf 97318524510375)) (node (lf 57730333745161) (lf 137998776778774) (lf 57730333745161) (lf 57730333745161)) (node (lf 7047274569) (lf 891790800940744716) (lf 7047274569) (lf 7047274569))) (node (node (lf 117108257235077) (lf 783715955561054232) (lf 17181573208) (lf 117108257235077)) (node (lf 134702322458773) (lf 7822338307344378200092) (lf 134702322458773) (lf 134702322458773)) (node (lf 123159329734856) (lf 16845930564) (lf 123159329734856) (lf 123159329734856)) (node (lf 16309182643) (lf 129751902421080) (lf 16309182643) (lf 16309182643))) (node (node (lf 103914386137229) (lf 918829992434565166) (lf 103914386137229) (lf 103914386137229)) (node (lf 516157) (lf 7379562416274619760686) (lf 516157) (lf 516157)) (node (lf 53332287332377) (lf 1130512370469748792) (lf 53332287332377) (lf 53332287332377)) (node (lf 210015244632126) (lf 8707745990788493377558) (lf 210015244632126) (lf 210015244632126)))) (node (node (node (lf 10000375941) (lf 3457327) (lf 16376266868) (lf 10000375941)) (node (lf 3154468875) (lf 1144030862041055299) (lf 3154468875) (lf 3154468875)) (node (lf 614467) (lf 9371909869724328706120) (lf 614467) (lf 614467)) (node (lf 1990851) (lf 8707538817509052563464) (lf 1990851) (lf 1990851))) (node (node (lf 918820095354028164) (lf 3490145) (lf 140749300236336) (lf 918820095354028164)) (node (lf 3288719405) (lf 8265096191712208519192) (lf 3288719405) (lf 3288719405)) (node (lf 1044949476249731208) (lf 138005219229814) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 893035) (lf 134149814779916) (lf 893035) (lf 893035))) (node (node (lf 5838659603) (lf 1144003925751349272) (lf 5838659603) (lf 5838659603)) (node (lf 34638307581975) (lf 7084360466799689891884) (lf 34638307581975) (lf 34638307581975)) (node (lf 48933972254741) (lf 2097403) (lf 48933972254741) (lf 48933972254741)) (node (lf 69826975260759) (lf 129752305074196) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 1368227) (lf 918833285130903604) (lf 1368227) (lf 1368227)) (node (lf 1466523) (lf 8265105211006091182126) (lf 1466523) (lf 1466523)) (node (lf 1827027) (lf 107762542116932) (lf 1827027) (lf 1827027)) (node (lf 3162371) (lf 96768029491236) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13355786375) (lf 3350935) (lf 17181802604) (lf 13355786375)) (node (lf 59926672416781) (lf 7822122132363240767512) (lf 59926672416781) (lf 59926672416781)) (node (lf 125908377215173) (lf 1130493675550572552) (lf 125908377215173) (lf 125908377215173)) (node (lf 15638241477) (lf 9002749773083725561864) (lf 15638241477) (lf 15638241477))) (node (node (lf 18254004232) (lf 3482023) (lf 936857587298123844) (lf 18254004232)) (node (lf 7717969971) (lf 6715398554930970476572) (lf 7717969971) (lf 7717969971)) (node (lf 12249124496039062568972) (lf 138002669142036) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 8523735147) (lf 1153051256375050252) (lf 8523735147) (lf 8523735147))) (node (node (lf 7896026202252887867526) (lf 918841536836894748) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9076653869361651925158) (lf 7822284272944942678060) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1098995421161226388) (lf 1130538757407031332) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16577781943) (lf 1153055654958497812) (lf 16577781943) (lf 16577781943))) (node (node (lf 125906229502117) (lf 918834384642531382) (lf 125906229502117) (lf 125906229502117)) (node (lf 499741) (lf 7896107282434980642868) (lf 499741) (lf 499741)) (node (lf 761941) (lf 1130537660177088582) (lf 761941) (lf 761941)) (node (lf 3211529) (lf 11140792358) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1204357) (lf 3440925) (lf 12348751928) (lf 1204357)) (node (lf 12416508069) (lf 1008911876090257472) (lf 12416508069) (lf 12416508069)) (node (lf 12953575599) (lf 7822338321638029361206) (lf 12953575599) (lf 12953575599)) (node (lf 23623114840) (lf 1130533264412213352) (lf 23623114840) (lf 23623114840))) (node (node (lf 13490135177) (lf 3457357) (lf 1153022670817132582) (lf 13490135177)) (node (lf 8707709976289488486540) (lf 8264925054926368129048) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8486466154191170060422) (lf 1130500272888872972) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040927463) (lf 1107960283043397640) (lf 16040927463) (lf 16040927463))) (node (node (lf 83418980732527781374738436) (lf 3539325) (lf 1107999870830952518) (lf 83418980732527781374738436)) (node (lf 93089501971846011145191444) (lf 9371765730346996776988) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 8707854107422429315212) (lf 1130533258909286422) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 202317522370664) (lf 114360350523430) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 84122707067016) (lf 954857684640227372) (lf 84122707067016) (lf 84122707067016)) (node (lf 1515703) (lf 7527082325669036064814) (lf 1515703) (lf 1515703)) (node (lf 999917328870719638) (lf 1130512369932877872) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 140753864818872) (lf 6789149499130388987926) (lf 140753864818872) (lf 140753864818872)))) (node (node (node (lf 2483101701) (lf 3211559) (lf 13960265798) (lf 2483101701)) (node (lf 15637881009) (lf 954875284275494988) (lf 15637881009) (lf 15637881009)) (node (lf 106115557171377) (lf 7896125303430559924288) (lf 106115557171377) (lf 106115557171377)) (node (lf 1892581) (lf 140747018928136) (lf 1892581) (lf 1892581))) (node (node (lf 5167620109) (lf 3277145) (lf 828759094365454384) (lf 5167620109)) (node (lf 131404458762415) (lf 7822284261949826400280) (lf 131404458762415) (lf 131404458762415)) (node (lf 110514274869385) (lf 137999716302884) (lf 110514274869385) (lf 110514274869385)) (node (lf 15638257865) (lf 8707529812508821061644) (lf 15638257865) (lf 15638257865))) (node (node (lf 117110136348821) (lf 864780748853870616) (lf 1071986467645800556) (lf 117110136348821)) (node (lf 9002839869819446395028) (lf 9371900838335818137628) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 7718232147) (lf 2056400) (lf 7718232147) (lf 7718232147)) (node (lf 7852679221) (lf 140753461428334) (lf 7852679221) (lf 7852679221))) (node (node (lf 990895282651873420) (lf 1008901984982138926) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 417835) (lf 8265006131814288850990) (lf 417835) (lf 417835)) (node (lf 12691792317210438565912) (lf 1130533261190987832) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 141304358887647) (lf 8707754997987748134934) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 13221666949) (lf 3424565) (lf 15838576728) (lf 13221666949)) (node (lf 11611234443) (lf 1144031961552699459) (lf 11611234443) (lf 11611234443)) (node (lf 1663171) (lf 9371900864724097204300) (lf 1663171) (lf 1663171)) (node (lf 7315726437) (lf 107761266884616) (lf 7315726437) (lf 7315726437))) (node (node (lf 918828892453707908) (lf 3195235) (lf 1153055656837546032) (lf 918828892453707908)) (node (lf 4362477613) (lf 9371954879332323426328) (lf 4362477613) (lf 4362477613)) (node (lf 614411) (lf 1130485979774369812) (lf 614411) (lf 614411)) (node (lf 892973) (lf 1153011673955860492) (lf 892973) (lf 892973))) (node (node (lf 47832446984199) (lf 878296495806578716) (lf 47832446984199) (lf 47832446984199)) (node (lf 93696104730989123407855638) (lf 7896017206044386557996) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 102762089264516544363790356) (lf 1130500274499485732) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 65427854778423) (lf 17181081620) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 29140078338053) (lf 963869287243235380) (lf 29140078338053) (lf 29140078338053)) (node (lf 2056347) (lf 7379517383576880857140) (lf 2056347) (lf 2056347)) (node (lf 1728715) (lf 1130533261996294212) (lf 1728715) (lf 1728715)) (node (lf 3285391) (lf 11006574628) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11208417415) (lf 3506497) (lf 135256305746036) (lf 11208417415)) (node (lf 90673421184014633310388236) (lf 6420241640352802766872) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 7822338331541218279556) (lf 1130511267736879112) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15906676901) (lf 1153012773199069192) (lf 15906676901) (lf 15906676901))) (node (node (lf 10134659219) (lf 3195253) (lf 1044949475913433156) (lf 10134659219)) (node (lf 12282388627) (lf 7822203199355556839452) (lf 12282388627) (lf 12282388627)) (node (lf 130306155323595) (lf 1130537656821645332) (lf 130306155323595) (lf 130306155323595)) (node (lf 909359) (lf 82472902262806) (lf 909359) (lf 909359))) (node (node (lf 13745439023113) (lf 963856087936163868) (lf 13745439023113) (lf 13745439023113)) (node (lf 1515577) (lf 7822320301741961707564) (lf 1515577) (lf 1515577)) (node (lf 65426915254343) (lf 1130504672680280102) (lf 65426915254343) (lf 65426915254343)) (node (lf 9372058511608756486326) (lf 101165136543766) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 30239724199943) (lf 1008906378532118582) (lf 30239724199943) (lf 30239724199943)) (node (lf 12685058221) (lf 7896125296833490157620) (lf 12685058221) (lf 12685058221)) (node (lf 761885) (lf 16846028888) (lf 761885) (lf 761885)) (node (lf 3457291) (lf 135251071254566) (lf 3457291) (lf 3457291))))) (node (node (node (node (lf 1204359) (lf 3359007) (lf 134152767569976) (lf 1204359)) (node (lf 11879637129) (lf 1144019866924638272) (lf 11879637129) (lf 11879637129)) (node (lf 17114325167) (lf 7896161326730020814902) (lf 17114325167) (lf 17114325167)) (node (lf 123709958095056) (lf 140753058881640) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 9597722763) (lf 3457359) (lf 8560181054193896308774) (lf 9597722763)) (node (lf 26941189349415) (lf 7822230218754297856024) (lf 26941189349415) (lf 26941189349415)) (node (lf 57729259987013) (lf 137998105247756) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577847527) (lf 9003074032256896827400) (lf 16577847527) (lf 16577847527))) (node (node (lf 117108257235091) (lf 3441023) (lf 8781695123058330501190) (lf 117108257235091)) (node (lf 99517816152213) (lf 7896071240443822080028) (lf 99517816152213) (lf 99517816152213)) (node (lf 22414966854) (lf 140754333909014) (lf 22414966854) (lf 22414966854)) (node (lf 202317388120112) (lf 140749300678704) (lf 202317388120112) (lf 202317388120112))) (node (node (lf 101165338624136) (lf 1008900880973979692) (lf 101165338624136) (lf 101165338624136)) (node (lf 12953526453) (lf 9371756733043346669614) (lf 12953526453) (lf 12953526453)) (node (lf 9076798001593970114710) (lf 138000521166896) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 208914994790492) (lf 6789194535126662774806) (lf 208914994790492) (lf 208914994790492)))) (node (node (node (lf 4630618117) (lf 3162411) (lf 130855172161606) (lf 4630618117)) (node (lf 1044936280432230564) (lf 1144026463994478659) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 9445602264933595545776) (lf 8265096213702441074752) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1876131) (lf 8707529810309797806088) (lf 1876131) (lf 1876131))) (node (node (lf 95118293049483) (lf 3473755) (lf 8560181059691454447664) (lf 95118293049483)) (node (lf 8781505959783715651750) (lf 7822320290746845429784) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 128107132035269) (lf 108862054187078) (lf 128107132035269) (lf 128107132035269)) (node (lf 7449976939) (lf 91268860657676) (lf 7449976939) (lf 7449976939))) (node (node (lf 7822230220957885309074) (lf 900803493190197272) (lf 1062977062656868440) (lf 7822230220957885309074)) (node (lf 31339772796967) (lf 6641611587432091074604) (lf 31339772796967) (lf 31339772796967)) (node (lf 16309215443) (lf 16846225512) (lf 16309215443) (lf 16309215443)) (node (lf 13724904574675183108148) (lf 1153003977911222292) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 19193643030) (lf 819754099167117364) (lf 19193643030) (lf 19193643030)) (node (lf 1548459) (lf 8265042160611307880494) (lf 1548459) (lf 1548459)) (node (lf 761931) (lf 1107986673805738040) (lf 761931) (lf 761931)) (node (lf 9445881521099733975230) (lf 1107999867609726998) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 2617319431) (lf 3178809) (lf 2097240) (lf 2617319431)) (node (lf 15771984011) (lf 1144037459110920259) (lf 15771984011) (lf 15771984011)) (node (lf 55531042086981) (lf 9371954912317672259668) (lf 55531042086981) (lf 55531042086981)) (node (lf 7852630117) (lf 127552476479496) (lf 7852630117) (lf 7852630117))) (node (node (lf 11678113930) (lf 3211625) (lf 891813887195267128) (lf 11678113930)) (node (lf 11879702701) (lf 7084324429206577840156) (lf 11879702701) (lf 11879702701)) (node (lf 1053954476615417994) (lf 747682760227078164) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 130307497500845) (lf 8707691942095406694412) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 100615582834823) (lf 819744752848519196) (lf 100615582834823) (lf 100615582834823)) (node (lf 135802505339063) (lf 7379517379178834346028) (lf 135802505339063) (lf 135802505339063)) (node (lf 117112149942421) (lf 1130511269615927332) (lf 117112149942421) (lf 117112149942421)) (node (lf 13798732086115580952630) (lf 936849887495389204) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 10773348927598900822020) (lf 1144013269854748707) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 4362575917) (lf 9371765743541136310324) (lf 4362575917) (lf 4362575917)) (node (lf 1663131) (lf 140754334285892) (lf 1663131) (lf 1663131)) (node (lf 3350935) (lf 134151425392676) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1122313) (lf 3195205) (lf 9076545771971115532324) (lf 1122313)) (node (lf 97318390292621) (lf 7379472332187444281368) (lf 97318390292621) (lf 97318390292621)) (node (lf 1630279) (lf 137997836812296) (lf 1630279) (lf 1630279)) (node (lf 9003074085041038983332) (lf 1153022668803866632) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 14161436819) (lf 3211639) (lf 1107999870696734788) (lf 14161436819)) (node (lf 1482805) (lf 7084360458003596869660) (lf 1482805) (lf 1482805)) (node (lf 130305886871693) (lf 16845553686) (lf 130305886871693) (lf 130305886871693)) (node (lf 140203773485231) (lf 11812323376) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 48929945346057) (lf 1144003926019784732) (lf 48929945346057) (lf 48929945346057)) (node (lf 35737953542169) (lf 7822338316140471222316) (lf 35737953542169) (lf 35737953542169)) (node (lf 65426780905495) (lf 114360350629926) (lf 65426780905495) (lf 65426780905495)) (node (lf 17249001705) (lf 10067050518) (lf 17249001705) (lf 17249001705))) (node (node (lf 10847144907794593103878) (lf 900825489529700416) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1564735) (lf 9371900851529957670964) (lf 1564735) (lf 1564735)) (node (lf 14832804045) (lf 130855843618926) (lf 14832804045) (lf 14832804045)) (node (lf 3457297) (lf 108863462883376) (lf 3457297) (lf 3457297)))))))
set_option maxRecDepth 524288 in
private def p37553 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xacc110921320920d8410a8683202a3f5432e86b111be23843ea87d7105a218c0ee838304c2108c173400580be016c00288091fe23fcc11080e11e153fc69288ff09fe70acc1108f0a90130014041805f00b63fcc40480e11df9202602d86a901c220227f9c00501ca0204041805f24421b947f9522185661aa402d8809a48e12cc7818809042a3bea002c45501ca0204041805f00c2016c7f286a924a212649239005200615d425986831ffa202423080051f9e15142a68f43201603dc02a832f028249ac0b19220a4f710743de45638aba158c2f044618012000423052798e921e4a93bc2f106dd49d602b8140a4e70f8c2165271a4aa2182936c02502d5498e48388dc916f1f5c45b85b8a4a70984173523d81ee05ba3e1c7990f8548ee4738862a46b039402e805f00b60cf491a923b1dea3dcc7ba82b3242548d619e80e50106017c030805b000e000481b8f051ffe3fac15981cf042618dc32086810d461a7410a903f20763f4c32e88090d6248d446f87d5105a0774130827124c640f291dc05f00b649b477e923b01c11b9602d8fef24a23fc422a86e51fea1a8424c859324a61a147fb523ba4da017c02d8fed1dfa3fbc9288ff101ca3f94040808305723fd43728ff3a47612cc92e870f1fe51b9602d92511fe21a0c22a9253093218dc32086a51fee48f427084e910123fcc7e682850dc9494e02d92511fe2196c2ba859324a63fda936c33d01ca016c909926d20020acc783526d80b60cf490986a901ca017c936923b24df12cc923526d867a016c909808324d60ad41598221042a3c3c78588091df549ae354845501ca0204041805b1dfe0aec9288499201240142ba85930cb61a0c801900d24a748f427092530d6149a6306852aa4cf114c0e68059005d499629c85e0a4c7140c3725261896a493a92fc6750a1211f292ec5030a5123ee92d86b08fb71f6c47d4ccb999a332c2f0525ba4aa237a92cc67d00b211e208bc8c5110100162a780050002045a92bc8b524ab2424416525391c21f5c29588b70c1a16ea928c4b9249f1a6c923520f8a9e2afa419c055065e0502404c6830cb6001c000920f0d6202e447281dd0fbf1f7c41940a9834a02a2230c65b0d6247c423241178b72118445a8909016e202408b524d89d247ca925c8e7116d22b605280da903f22b440f524988aa124a923c455092948de22a9236a48b079401747e9905218543f488d2a44f489c40f52438a3e49063f28824a333231c30a489fa332227a91fc6c10e0548f634291f2a4773c0c7fe82b31fd148e61598242a46f1aa424a5235a04a484c7f45233839e084a918c0f702d148be292861ea2af17f48ab522d84aa0b7c161522b87f606d2914c5eb0a3e185444dc89b244f246c4635225826a048c0175223823e04bc01752219ffe484c7f241b58c0206d290fc5ff0ad54876352921b88aa126290cd2050c29485e1d383f305ca10f290ac4550d521262901c1a12405484e0e786a9042548461f98440a41f1a0c8f9520183424802906c91b1135202e473880aa41717ec2885209921221fa454c91b1151481e40a88c88fcb1f9444f4847921e211a902d189119122b648d890a8fc71f8c45652038c0648061fa81b6a3ff0b8c21f51fd9102231441851fb87e64752230c009000211842dc91f990fe242445a51598c0645628fbc3a923eb1af43ca47bd8f321ef28f9c0090002196c23186b123e321fc48488dea3df069406d51db8d821b8a474c2e323b51c6e474871aa3db215c4828910a3d71a7c38151e984aa0afa8f3c2550dbe079c14951e58c86192438151e38c6e18e438151e18fce245248cc0ab0d9a4752474c919123623a209cc13908e615ca476c7e511d946d61f591b4a3bf45bc48547ab8de61eaa8eec3f30879476e1d3843ca3b30e748b151d783a2074c1ec51d3a3a610aa8eac255052d474e8ad87aea2bf1bcc8af51d1906a241c43e51cf89b617828e6d1670855472e3f287ff01d947264398815921e20528e3d167085120fe1fb825505be078c8e2850705251f463e8883f04a547160f191c387ee0a4242ac90f10a9470622b84590bc146fe2998584a37b03240f68298a3770b7421651b982061ccc2b651b78dae09e28dac5f723671b5c3d251b185e246be12a83f707b146b62fb81a8a2cf462443947eb87da1b5c38d88e911d61fac3f0889b121a459a8d5c3f9025210c28d4c1b703660fe40a051a785d60d5a8d2c5f70f45468e33c847aa34320ac385c90710691c2638486410e15467e37b8f0ea33b3c3c06fc0df003a03828cdc925085221e63f4887890a71fa442948d58fa2235431a5191a3221eba8ccc8ef1241465e1ca91958116464e0af819ca3232484427c8ef109d212e48d884aa31f03dc017518d8a7215b28c5c71b0f4a23ac8c4c90f1219461e03480daa30b0b748c1c405230310b48bfc1c122fb21c48bdc91b103d45e63799177882645d63d79173838245c6491882791a2209a8b7c91b123145b60558296a2d70ef41b75169923224843f587e51216227c8b3c7a50b7e14828b2c39b22c70fc421e516187ee0a4a8afc4070f5e4576216915b9232246c43851598342032c8abc3fb036d1f9e3f3881aa2ab02d40d5915381da205448787fc836b068409581b4886306840da442f88620ebc21751518bd60f840d4514f880a06fa8a6c097033d) (ReplayFast.packedGroup 6 0x196c996539980be1ac44729394a72711349c9521580f64852977c0f90bc115962b292ee88cb112c2325397838e0802285c1c70d12142a109c077039e0dac1095395806a061404453938af21222999c1c726654e4632c92f8a71f1b0c2f0538da3e24be29c5c6c10dc1239647287f4a7131d7c044538781e605ec0ac45898b1e16229c2c83d0c6a21bc46d538388aa01e42c98496a637018c98d53818bfe15b224ac45500de12529b4c05f0d264da29bfc41506e14df633285530e7d4dee1a4928725754de601280e290cb246c43283b8a6ef1aec3295375867a05b29b1c57926c54dce3248706a6c7113434a936326e30d1c9a2536f809202629b6c6bd01314dae22a869b097a12529b4d2bb0e42235e3ae88d7107915ce3b883728adf15bc2e38572a6b7019c9ad536787e60a429b2c7710b3511ee229847aa6c74cec24453618c0206ca9afc6390e0d4d762eb85d10b2920361df82bc8c5b241c40646298c5a18a4285c34704010c8e22980530a150c76191831d07b14d6e9a0933b2577071c95d535981e605629abc6450c8e00ba936d26d01b54d56226835126524d1499dd33b1115142e286847889fb142c27e85e08b1316242f053538ec2194a9a8c0612681235e43789029103242446b86348fb71f6c44048fd920e23f29a7c1c700be4aee34992baa69b112c01c8464a6971b04383523d832248f2955c815104121fe12e83d88ebf4aac43f475b8ebe18bc3ad534980724a8a9a3c1c70d260d441005345838e1a541005343853a038a9a0c44d0d2215dc244533f80ae066a99ec2b901bd4c9e47186b0850f4a1c993427f850e09fc1ec533b918a20ea99cc6570d614cde34f87770c921c3299ad29b11b94cce15081fea547112c332854d08c9167622a84b72545166e2cd85cf0b3948de03d9236a66314e42cc532f8e4e19e4329532d8a9e11928d1c4532345000e02e815900060222995c351264d4ca6348857f09111fce97c806111c602241bac8c50fe50dce1b983c506e94a360e2928ca64f071c98e5325853a1c22991c017002605a2990c01302d54c7e0e381ff255a022298ec68900c60802248c45509214c6e0e380f302f20d1c1008159263320e4407c8e7101d4c5e03a849486771da43b5816c866f0cec1de8336a62b104c989c7ad22e345c40df53118bf24c3e303861ea61b04ac300856ca6171494375530987c60fb45a753078b96171420e87be82e305c47a28185202d05c60c181891e9505b60b8801f02d949ee3b5927aa60b10149265303a6063d2c80b81791efd4c0e9818f4503023ce2981c18702f63dda980c0f702751bae2fc861e8dcf1bac31c86e6a5ff17cc05c927d0db609e497ec913109323bc42452fb836603dc8d452f98d0e1ac297bc7790ad94bd612582aaa5e719f40f952f184e22d52977c55f0bc11fae16d87eaa5db027c06652eb88360db2974c0f702d54b9e3cc8708a323464415548e590de23920eec1c5007a09c40ee52e581ee0502971c13706694b8604f80d8a197027c06850c7a192432c38790c6921b0ee4486890aa5bf048c96752dd839e084e3538212a5b71f2c31252d981ba095c04f8298a5af1bf41f49234a5ab114c2fc85fb08f94b4e172862787521112312c6270b8a1892436c3b910f621b248fc91f10bb241442e52d188a619e423e86010ace10c2967c6010861499e229867d24ce048c23e52cd85260a6c12b80ce836f06840db52cb875210f2964c7b9258f105c38252c5813e033a961c1a50342033a960c53b0e6123de48488f6a57f027c06d52bd83a2095c01752bb8692080295cc41708794ade0108652a56b11340338488a56720bc47cc8e711f14ac617883d8a55f073c3518652a55b1c2c3f6482d905a4aae48487eea5531c2c46e52a7910a241c3f652a59b7a0c3467b48a7920a229a951c04d08f54a86329879b0e561782486c91b10c91f8648687e1253f2324309529d8bd21e7a231c44b08c54a6e4838884a53307140ee529780d6026294ac2bd0e0d4a4e1f487a0a51f1e6c94752918e0e09541ec528f8e521782946c30d0cba01040ef528b8cb612a43585289838e018c1a381ff250f0e0441a890710bd028e12a80a301b1035e07b813c81a7034c00a80d6a49b493430952858f32182c3ba87bea507102c0a481bea503103c0e0527f88321e643b087c70f7d49ce2019272a4fb0fb436d87a4a4d71854926c42d2443233c468887689e7182491044ef89de16fc27952358be61b548c552218f321f2420c87c0a3bb16143f18822888f184c0a2c551035104fe09f80170289111622383bb08893fce02b84768fab009400f80da8fa700443ea87d29fe31b1426f4f73814213e406840e180f20382431c61510231ebc404d16f118d1f5e17091dc8dcb232c24cc9051021038622a85930d4a1262041c41f0f85001e3378474800b017c03080e5000a3c147ff8feb00b6001a040c65d03b90016072805d00be016c0028ef51ee63dd4003c2b301c10016072805f00b6001400390011e0e1f5c0704007800a0394040808300be016c00387d710123fd435086e5248e12cc7f4480980b61aa4110921301c20dac7858f0f1e261a14923870709661b04781924d1e191f5e3eb8efd05723fd23ebc2b505663c3a003ceff1fca402415d80e0800b48d407280810106017c02d8007000200148008f071fda)) (q (ReplayFast.packedGroup 6 0x20143e984d7013952162ba947ea31f01c48c754838d2a07fa9fcc07327f1520614e947f80e24de40b940e38576038aa3ec005011151ee14e80dea72b18243df538980ea498a996c03903124e24951475f806a4e543af932ca793154c9e4547980721fcaa3bc7e510d151d61ba88e328e71a243585325a64a07faa38c689251551be2ba8490a8db21944228278a6e7190c9b9546b895a4f5aa2cc67d28b151a641681dea74b19a49d2546791561602a32c05308ed16462c8921aa8c71974a1954618cfa016423e4ff181423fc2a2fc0390111517607c8542a8b7129c97c545980b211eaa04d40903bd515e15992e0a64f0dd499354558966236aa29c1770111513e32d944ea8a319bc25f88daa76b015c9da48db80a6236aa27c46508c617b4299944d89e2225c434544b8cce50caa1bc66f286d4cce3479332a89301ec9305443861e510aa23c079249d51163348462a8731a6ca1c54438cce077aa20c4d90d9550fe1788370a87b077c938d27107015026a048118a877153c45b543989724c5aa1bc4b508f14e6e9cd8098a86b01a404f9342a86700f41359298a863010c18681dea85f018c1a39396a85b229c435541f808a127ca0f81dea857502c46f542985e2106c1b854278b8a1662a12c637248d508e1fb91d4a8430574080541fa4aa237c97c541d8b9e187aa0dc0450cd2505c18688830fbe077aa0cd23b0709505e2a78464a82b12a445b5413861a4a349388384a823012c14a48b78cd24a648fe846491134e4c2bc88b71111503e344940da51a197447d540ba4aa077a9b5c06f26d55026405882ea80f0d1c9e854058252500e1fc94018c0610c29ffc069257d4ff615c92e0a74b011423281df0a8a4e929fdc80310b60d5a28cc05f2729144e28985c90a314f363859343268a00949e653438d2a019c385934303fd4fe615d86a324654e4e0329392a7ef0e4421e53f5882a10fa9f9c613108223229f8c2f106614fbe12e8652a7db040401753eb8af61d729f4c56708f94f9e32086e0a7cb1a5c9a553e38ad205029f0c41d07b147968f28776a7bf20548a8450b80c6142a9eec6a124354f6e2fc856aa7b30e5c0b64aad83020d2c2bd8aaca7af196c35853d5867a08022ded24b0b794f4e46e92f8a7a3196c10053cfa412237c94553cd867a05ba9e5c6590d614f263328464a78f052c0a48c10a78b053424453c38cde11e29e0c3f508614efe30181b2a77b15ac2eb8510a777174430f53b988f211dc33c856ca76f0b648af53b58ace468a9d8c06f24914e76037891aa6f7136c0544d619ac2358c2f04f93868e0d247c953718fb220ea9b4c06b02d54d8e8bd81bea6ab1a240ff533ba6764d12997d16b087d4ca633a8478a63f1a1c19052ff88360dba97dd1892369499e3e58444a3cf1f1431251b78bfa06ca8d4c5cf0ad945563c2844492371a6c24b44478bd6111a487c05f263d1fce25387f29213068497d4907834246a2482c3eb22a92406344939c91eb017c9bd48f380ce4d8a478c3ed25fd23be02c926691cf0fb48db48db88a64ec246cc4a3272123461a493688c53018c31448cf88a64cba462c06726a9230e22693289183019c9b84081838a020209cc5ff0271076e0e281da83c307140f041df838a077a233c44b08cd07ee0e381fa8913113424441ff838e07fa0fec1c703f921ee16f91e68f9f21ec3e7482990f620a240ec87b1039200643d880090872344421489991a2233a437c8d111311fde43787f68fbb21bc3ee47f590de1fd23ecc8c50fb1222e462888a8ff323143fc409d91de027244bc8ef112d223e477888e8fff23bc3ff48bb920a22ea42bc90510ad210648788409007243c4014893921e224a433c91b10cd03d648d80f490b3246c42c48bf91ce2402129c90904a5004648380108e4b23d439248bd91e61c9245dc8f10e4918d646d86349173236431a45c39186170a435c8bd0b8521a645f85c290cf22e42e148439182170a420c8bb0b850ee643583b8900b21a41dc480390ce0ee2129c84104a51fde421825281eb200c07a47cf900a03d204ec7f7013900463e780108fb31f6400847dd8fba00429b0c1a126c14ece3508490a68b019c9a25351894a4d4298bc455262d4bce0e692f2a5831e6c96041dd8cc607727f8c4571fe13fce2298ff28faf105c3eb525f88a6497a003c453000d455e0d091568203068c08047318f361cc23ddc7990f751efe3cc87be8f831e643e044df88ae137a0d8c1a1036106ce0d081b2837306840dc41f3839a07ca23bc45308ed11f6229847c8d971e74365449788aa125a17ec1d305f9150e22c8542a34b0fbc8d2447988a611e223ac45308e94e0e3529382a50b1074942521380f6484a92cc45324b14ec62828478a75f0f341e3836ea73f14e42ca432189524e7a100c689038e4aa4100429b86420f6214ac295077e0a6a9d4c4b7248d4e1e037921aa63b170c1dc93a911814c6603181c7270e4c6498e532d89524cb29d6c6a5248d124e22a857509254eae03792638d42491a41ac687106a498c97c43238cea0c8a8d8c41b2361206e40d83b92753234443553a78d461c0a9d2c2ff028120f6437883c910b171c2ca4835838e113441a88850402122419e857502dd4e8e3058082a743108c1c2539f80864a2c8f8932ca73b4aec954d2a90d614e6e00a80dc914b243c452532d8896) (q (ReplayFast.packedGroup 6 0x58a632086e2abe3159caf85627830a1fcaa04c667062a5022b12d1a12531588e1e983c10342069406780d300a20a4ab10c1a3034a073c03d802eac3f17dc1f787a4ac3b45f4215534b8d424d2ab0dd2590a060a5ab0cc4a511e5585e0bf857909ad584eb0a8d27191e0394658806918d50d3e02286692c260d3ab0ad1ef196157a633a804d098257a2aeed5dd1a59584e8fe8462ac2319ac370560f83460694229804d005d5836335938aac1747bc665560985221b8ab03c2910dcd381e2558e06ac0b10acb01d2210c29580628186e6abff0e3419a55fda34207faaddc66b0dc5379602a95ba9b9f15d4af94dc79b8e12842558de49b8f371c2528dceabf712bc2568dceabf30dd447193d6abef1c4c69355f580ae4c0292dd25b2bd557ce0308488abe30cbc0a155ef8d824abaaf6c6752bd157ae34286b0abd3140c23c55e780c257960c48088abc70c3c1a489bea6af068c0d29356ab9f1d84ae78730abc3190437455df8fbe18d26bdcd7b03b95776698849f1a79576e27484ad08c535ee418837528f932fe65f80e31af537866f084a51be957660d280e2abaf1384294535980ba05dc9ac529587a60f2494a55d5880a10aaae9c7690b2957468f782bcab9f1e143df55cd896e12d412055cb829606f205dc0bb0355572610183950489571e22c84550b2d571633a86730ad1570e0e881cf0579570630080a5013e17841e181b6ab7f17aca5c55bd8a7215aaaddc32f2b2d56e622984570a1d56ce12595b2ab6f147cadac7e5115d56ce1668411232156c62f595a3240e184aad7c5eb2b4656b69038614ab57070491386169003200446955a98cf24ed423d95a7818e06e22e8c5d70ba21662ad2c1c104f7489c309427784f60ec413b55a387d602d40d555a18bfa1882acfc5330b4a1562869c2cf0dea434aacec7c50f81566e0948336ab3319243a555978cf607caacac2050479564e20f82c58ed2182c3df42c1858a0f1c160559182564d82429c3f910a549f62f387e124f9563e42189152a455636a9b8c32ab1714cc433558984060dcaa88d5110f49558e3ba9562ab0f04ac2b55585a75e0afaa96c6d705b254b2ac1c1610339560620f87c0aaff17f48d55519880a54628add15b0f5955f68ad951caaf710643e49566aaf3092c16688f0aaef150408051918dea4642474c41711d15526207824b2a7221144259548aaeb0fb4ab9c6d722d3104c8b45571882e0fd4ab7c3ab0f961102a9ec3ab2a7955b6171843caad7104c8c8555388261d54aa955698bfa1f24aaf556787e20e74220552baa562442ab2c6f52ac1558e0b18370aac3104c3d7555f8c1218828b4c6f322d1214e09481b085570aac4298520a9c3040ca70555d8be61e92aadc24b28d9556607c95578e56150aaaac36100ee48c2aa9c15522e21ec2aa8c865108a09d2aa7c851055555361cf8440aa971dac3df55498dee0aaa428c82710a106b68f081acaa8f17e4a4f52cf87ea4b3aaa2c90b22de550e20694eeaa831f1c222553f877e0eec1de8203057e1ecc1b7553d87ea1102a9dc2e3088554e612582cf04f154de30487c50c4154d62f9927caa6719ec3c9553189a613c2a97c6070c4554b6203871aaa57229c2ac5529841e4baaa93c7d91171549620387aca7ef10549fb52678756499aa91c3e90e7a1e8a451c53311455486485951fa2de5472451c5591146134c433551d882653baa8dc1e306615466214887122de53baa8bc2f1066954562e88514aa2719d423d5511908624528e3d1c70f4554061759500aa1f459c3d2471b8de61c6aa86c6d50f41542e2eb8514aa131e94275c86f09d5541e3aa950586ae247e48f87acaa07134c27555018e7a47b2a7fc1310ad953ee2fe94faa9fb1b5427554fba2ae10c402780bf023600ba8f6c3e923da1e8aa7cc85d104553de33c8478a9eb17f421854f3a2de1ebaa78c53d020153be37987aea9db0e9c045819ca9d70fbc2fb86cd0f4953a60948334a9cf078c19954e591da1c72a53c3f305c2529aa71c5390b2d53863998334a9bf134c29054dd82060cdaa6dc13106695366039802ea9af1bd438d54d58116091aa69c3ab088953462948624a2d345a43d754cf883253363e38442a99701e4918471b8e361eba8f2c69f23c9532620a94c7872610f2a62c6d7236a4bf413a54c3882a0e4c2205173882645cc3d654c18d4a124244fc89f0a3952fe26994b6a97b1bf43d754bb82aa120492181c2a973042c0d451eda3da0c62a5bc7af113e1482a5ac3cd052552ce29c8568a96302ac14a54ad8f9652b2a57c137086152b61cf8444a957229c2aa54a988ba168c88354a7882e110aa52c5fd2781528e3aa87aca9431f2ca4e549f8c0e1882a4dd49b09d952762fc86208c4f1f2c313485390a62282a4dc89710315266352849490df21bc48a549789be1782a4ac0572651458e20a838722c5524e1c98444a9230e4c933548f828e1d341b8548d84060af2a45c6db1ddd52263f2851ea90f17f4900539d8bfa06da7cdc079249139ce20a8391088139163ff8824900b2014739806700ca3912739c8051ce6018c724480580ba017c0308f9a89af017c252869501124a9c244434f8cd250ca1a6c18f25d109a625e939c84c7510c187927082a30114a2191fd254502760e2844d0fde1fb492a870b25364a649a2848904d2098c1a7834d02a2) (ReplayFast.packedGroup 6 0x32f62558cbcab830684ae055e580be5792af3c4a52bcd35ee01e8d7aa82b0114a0a541f8cd2507a9e8c4a927a157fe3a495feab5319e4ad455d18c025742b21c6592bd535763338d5caac71074ab154e98a72561aa73c3f929d152e61f394b8a8fb00cca3e541787ee539a28cc4af0a3122de02288b68087010ca0b47f783921fda3e8c1c90fa1094e0e48252aaab0b7cb2140bb87d602eaa51c40d29454a561f79294a8af01cca2b5445808a5112a41c0672905548e2f79522a69312ac9a453c980864f222c8c6a10b2106460c89554869b01ac1a654af8c0252ba461c0651185591e1fa81b48a1319dc2844d998cf23662979c05925e55916a8e88090c29590e20f8701040e47a22fac5e70c2902ee2fa80baac6f49641918290ac5f10c40db809f244904d609a81b8abff0bc409b95feac43523448554e187de17dc40a9189035253848d256158bde04341f781a8ac17080c97555fb8c1210743df55f787be0b5c21355ed91be57aaad4c4750c0656a2aeec5f12b4557668bd916f037e0d2c3d6520f8bea483aae8c1370e9215b2a7dc3fb29f5573e0a4914eab6f1dac1b84c9f8bd6184a64ecc9f193a17828eed1dd037d53fe0e08e4501dd53660a581be920b0b6c48254b58c2a231ca46d17b0381513e30988090f5950ee20d948ca863134c2f685c2a7d317142e793a58e9253fa9abc3cd077a078c1495355857e0b0c04f94d8a6a70fdc1d181e3296a539a94ac5f70355467e20c841f175e4d4c6189281104220548cf85e30bfa17ec94a519f8832107c06f8baf26aa1ee48cf535588324d4caaf8c30a6a7107c95bc60d01be14b47835295963230ac1f7920f816e06aa8e8c76726a5381e19f82a48dfb1bf45de450980a20a3c0f944fb89f614242f04dff8072196c3f986870cb64be401c88df11ba482494d84650b4a57ca6f0d2430379374e29995b70b05372e01b865d0fe5371e2a883150231369602f93549b3b482492a93a49b33015c9f44d95808a19a42324d9180d603dc0c7816e9aff1b046b3c6a10e05357618a81de9a7b004c9234d218c1a1f32675c469099d32b61a3820098d701c40b940d581aa32b46354ccb9a5a34e424e8d30995b58540479613195a3504b178d210646332c9ab806f00da01a477d8ceb2bba1a5c69e4ceb834a06840668261258613846628dca9997350465683231a4258bc6658d5d013233ac22a9621075a08fa675d2c31a8206940d080cd04c2138469095dd19d6359c6e98cc58cd233126aeccad258635040d281a1019a1b74b17806d00d23572665ccad1a8258bc1138d7f199634f26bfcd41195a348419181a1092a08ec11381a3078217541e485cd079e176c04c8d4d0f0a1dfc2b483330b2a0dbc0a18d7182e606626aed2951a7933f60a48cfc9a4306840d2828f019933ae0d081a5019e138406682611b96196c7ea8cc5808a33123afc0450cd24a6206acd41195a33ac06a875f1b8e32fc6f040d5ac2634d4675849b1a820c8c22a8cad2c421d7c03f81a1034a141c06a828f047a1e2c69684ab1c2533ae6568d4119d658bcb094cebac6e34c4b098ceb006e34846a08cad19d600e40d081a5051e590c06a4ceb995a3504b09962f19d6584c69e8cc31aab01cc95f4d3d87a60f2415f80df198533aeb098d410ebe19ac36086e10dc6141c1478fd51a82141c34b86c10e0e0a7467582bb198533ae6a0850709c201846bf964329064744a224ce380464ada665c021004619ac36086970ca61c0c2ea83c9079e176cae74cc588c647f494c4cbf897e57b265ec185241d32d63349430995b004cb0a4ca982d216623afcd412c261d7c24d83232bf61d7cb098d4109360c8c703475f9a7a584c03f8d410342069465684550ebe00c401c8037006a5884b218cbf01aa332cb22475f995a584c3af8ca9196a331465484552c4257640298cbc996b584c656875f1952350465a8ccb1bfe1c4c6cc4cb5996a3642665c67528a932a66a0964300264b0a3afccad2c2635043af801300ea58bc661475f995232b43af8cc59a820f4c1e495d126951d7e6549613196a35c46cc805f198a013c3af8ce2998b58bc6a04cb58e26332a654ccad2c2632a403d8cea99531154b108051009e01ecaec8ca9198635040d0850701a6098465a475f8ebe367265accb528763312675d5f71997177c2ea85cd0bb6582a65fcd5d19d619dc14781f3064a0912656d613199632b401880392c8e3502656cd410342069465680cf2c5e033465f8261051e220c6aa8fd4997f13846d24cad9a82004c0278cbf1b2a138465692091b4b58f4b214cbf80a2013c0098261195a49540408d20995b32fc0d187ef110e02240ba8d310d0e12242ba91ef02d632a40bb8cac997f0694030805f197d36560d080d29aab1f7c0404ccbac2635046658d951b4a0184a2780311aa9513eb178d989aab1a1c0558d410342014c0288d911aaa366428380d304c2020441588312536045c244851b289d332e6a085df0baa17342ed8713199637fcb17801323dd591eb2192c2ac8b0a3c7ea56438a0e14346e556418d8258fe28186e0ac7b196c231563b896657b2b1cc4b32c65381e7038dd2ac6f585403a8cc2ac6b48643d256338a064962b18c38d074a05b2159c07305654df627086e68fb71f6c9be42b3834a0acc06c562f8a0e4b0ab16c5d50b9a187ab15c69f0e0d)))) (q (q (ReplayFast.packedGroup 6 0x5dd61fb843d2eea2edabbbc04701315dd60f1823f0d7a0b547fd8fe520020d24297900d0ef64d4cb65850723890ace1d182b2acc71804b315767aece2eaaba8d75115ad5dce3e38440aee3150c2f0576f8e9a1e42bb6c7ab06a23f9abb5cbab179e2f4cbb4c413294605548b8576798525d962079750aec7415c82c870f20a95d8618f83d8aebf216440956f18206066ab77c7ad29c22472159c2e52ce65bbc50a8a192de25bfc1598cb0aebb43ac7e4817d1d311c6638c8c0caddf59cc1728bb7081e5d4462396ef181a5d6e178876b06dd5bbeb3996eeae6b2edc37a87cd2e695d6635e82428ffb1ff4077575788321102b11d1b12de6069406a9613005e1b340649622a2eb47a43769174a2cb105c1729164aeab0b94222574f89361ac2b7fc2f1282e0fdcb7f87432e9d5d4e03692dcaea31bd48ba574f84b2194c3b2820b06dd5ac620f96b0ae9b15443d1574b818a0a428dfc5a5237d5d260a48356ad0f1804b4354bd885a21c48b794bcae670bc4b7f91b10f365ccaba3c40106fa10aaba2d2b30e7d5d0eb85842eae830bcc07b8330ae7f10bc21683e12e7b29cc1be8b14ae770f8c3d157398eea1f0ab9bc0df1e292e0e90795a317055cd6384907485470a8c3d8573385e246c420d879d04215cc63a48131066d5cbe16e915eae5b1dacb6356b18e021bfcb58559b83c6566ab95d1cb03815ca64109280ae4f4aac9075725816a3b02b91d2ab03815c860ea8332ae3f04b4198571d8b8e165ab8dcd4f23ad57f603195fcae3331ac216571788024602b8ad65916295c4e0b0848d0b35523e8bd916f0f56523c0df57118b8e175c28b570f83a65ad2b86cd4d1a9e46c2b85c8712e1345ecb52570781561e94b82d1e1252954562e29514ae070f8c8af57018bc646aa12cc79d04b20f62b7fc3f703de1d1c19956fd9692596457d56ab81965aaab7bc1ef0e8e0cda8e5d1cb1049330e36687a68b83330c24085c10b0d330e240851e98d745f40df48f18a724c321aac5f70f490a8e1db82a306a91dbeb3996750ede5abc6358cc316e60b6c36b88f1176e1074916c76b2d9131ae6618b7318d61bb436b83ed05b65ab491a922c98d73034b7b8cc316e61b5c1f68c6b0106102c9f481c1187e5bee41096f98bde5bd68c487a498d73034b7b841f19862dcc36b82db0f321d3420593a3188605540df882110462054b7a885d2cba09241db8b2106b206841fc812903ea0f6416382f3012e31ac0cd56f799862dcc16d86d7176e23c612588f0adeb0fb440a88472cba09e4b268b21015630e41fc81292d5523c6b5688f1245b2c84a028c3899871e6466182f1083a48b48d885d50ed6020c1b782bb196148b6178841d176e0b5420781c1104a213c3b5836f03ea1bdc1564cc387ee28643cc8c0d08165bc420f922d0dda1c0437f81c1104a1f9429084d31872025c16f81e310f620fc11e96b127f2330a916d22d2de15bce0d182f3235d48b612a841f245a0b7c8f491c5040a4afab78cc0d2ddf1c645db56e98bee0fbcb7481a8addb0a941db83588e330b5420583f70dee4a04a7f954f104a01fc12487ff109e23b407682ad015607d40f1829904861b343568718add71ae43a38792ad0354d4437c86f2d01569e09995a6add347848d256e790922062b72c0df1e015b8e13e8332adc31ccc3d156df824204cc01756dda39210b2971c3f925c55a062f986db2d015b6e2999430adb300a406d56d7812e051c0cd56d5a2f64a029afc63726bd5aa6aae8b8323665aa2235c6df08d55b4e0f18336ada341d4834870f20dd5b3e5b3966517195b360aa8ad2ad970f341df8332984b2abc0a58c24ad7f1ccc3a496bead930bc4b63c20306dd5b162f787a4ad8705347bb56c18bde1e9a398c2f50e615afe3d087a30dae17bc5c447db8fb64f22b5ecb6706fa2a1ab5dc6d717055ae616e9180a7471da49d14c59aaba3162b5bc3e323055ad6179802ead670b7480756b187ee46bc8eb82f50ca55abe1d19674aa9f4a04207954ead5b0fb42fb965d23c21e92b55c60303715aa662a953517115a8621896a1036d4fbe8eb93ef07b15a9e16882d716915a9620281c0ad4701d426556a1809e0342b4fc1b70862013c865569da39210ba051c0a325c24712b4dcce30ca600a406e5655acaa0ce2b4cc3d923ae0964329569781be3bfab4ad61d25055a4e8be8426ad23014c23e568f804a05bab46c60320a6141c0db568b8daa41ba9c3c4cf270e131ab44c6ed0f8546ce2f791b2ad0f04dc0dc568587c65572b41c7010ca549ce1689272ac5f1804b175681817254c2b26c6db2c9959fe12c9440acfb040c399965aacf721e42155679a34a040c399856eacef46849cb567597d259ce1f19184ace30fec0658296acdf1bfca20566d85be403a3b7c76f180559aeb2c8b3cacd321e42165667828e0662a57c3f9295d59960aa81beacc70fdc09b80cb0371557636a955cacc304c42b7565f826e596ab2ec5f72b4511ae235867eacb711a42b7476f988e1f3416e83a30edd59668da85f723c2568a108c6530eca08441b756578dae41bab2ac3cd0531594e18f82988edf1dbcb28c6bd0f2d1dbe62383e30ede593e48b88792c971014216476f8e661d24b2587a28ecb1d943b78652ac9b02e413c564b8bde317ab24c3f9086152ee20594baa98b0fbca624dff893e37fa6e3c0411b8d) (ReplayFast.packedGroup 6 0x46cc61f573dad7a5cf4b3557e7a46210c2b9ec40b2bb2204cb2e973d16415f8e40c978587e255b620b956ca3b3028c8ec94052f0a59cc5b98c390db61f34373906eaf0b47641fc88e91031476605197852fce028c8ec82c92fc55f9e40c80a3082e5e16b398b73181a5e1459057e5afba5e7a3d6cb670dae0f8c1d182c9080e5c84438887322de4624b5f87a50bde1eb4610874d026e1e3c1168336a9bb1ccca6e57e3af265e52bf0c6710cda0cdabc9d7b12aea5e4cbdf57df8a0e1b9ab35d66b17215f7616e82db16e55f6e72281baad4f1b5cb5357d98a725f5e234921eafab134428b57d3ad0230e20f8c6730dc504ce09981f1066d5f4603b82c0af9f07440e782beaf9b0fb416d86d711ce4bf697e87a0af9753e41a957c981b6570abe3c6770dc55f1610382c0af870bc43a38743042121fe3ce887eaf8314e42ff84690ad15efe8e597b8af0b5e14b2e57bda2f65ee2bddc34d04795ee620581c0af6f17fc8c657b583822084413918912461e943889560af67013c0288336af6345e45c852658bfe499240cc3a31031569e30183f92b4d5ebe2a085e0ad7b5af45b957a787be10b2bb5d17b109606ec15281471c0f07d41b64819814620641738e0705aa5a5ababc8230932062a703c8192ce62eda40cc8190f8e381ab7dc7330206567a51cca39147a00ba8c8c7490c025bea40cc0a32f2e5d4440c840f07f20fb48c8948d0dae211448595390f4a02ac2f7968718bd464612582cd23215d468bc8bd2a91f104ca475535aa6a4bf4bd44e078146381cab382e72d2d552e20e954aadfb0cc433d8334ad4f0fb413c92fd0f4d09ce42382731005559eb5396fd176d4dfe8bf9720a5c7092caa74e0790320fe4bab881907f24dfcbd392e3081e5d440518e072f2d4b8e051881907f25e5c1f6937f2f4e2a5c5e986d725c610fcab38bab2ed64a0c41091890f4a178c2f78bcb2df704dc8c6556785e2588c10a8332a5c70f1420a92e317562f2cb7d9282a6ff20641fc97572ace028c40c83f92f2e1ccc9bf8e078882103c20a81c104960b340ba83ed2ece05247038f011eee01c4970923103614dfe5e983ed08261b5c3d0890b22f645bc94181bf0f562eac0a3874d26fd559e2229567152e103cba8556790320fe40949567078a0cc4115819eaf2f5e5c5a457ad904e0ee2bd5c0ab24055ea605c86db04ed5e9ea7383c52acd01b611f824700da48cabd2ce4501cd5e8e024813cadfb0b441668b72adcf5b9c13c481990325bf4bccd67316412066b398818ae43101c216481981465bf440c552783f207dca93485980e205a2151c40922de2164151886484e70ba4b908272adfb028cb7e83f12f465e62b7ec0a32df95e8e20c977290332edc40c8b72af43459c216579f8f9a403abced1672349206605a824b05aa2062bcdc409082230a2aa7c6f72a9d4dfe178937eaf335e5c16a97992eca2cf2bccc24b016a2066b2e88191092239abcbd7651721381e41088251006213c7035795ae2a2d9a393c81d0e4d5e4e59e80b517215e462ec85cb0ad55e3e1d19416af1b4724215578b84aa0b7c149578985aa535e20894d6af0f411c827854d204d5e162059722aeff17c4bbf57838206067abc0c5f107c25dfe08681a8aefb01a403682bcaeeb057ca945751aea22a5ab9ac3f703da5d2ab7fc6450c961c0ab57c6a30e09588e20982f106de4d5c989c74d028e4c4a051c3a3014509668ac8c388147028c12c84172ce6106c60683c7078a0fdc0f182df282e0cc414987330d9a588c55d9283104246243a48c3f0bde1e7a38cc3ef241d09661d196730146096420c8bb7083a1c62b11c1310252588c61f8b21103a17bc1f789170f450966b3982592e6a311ab11c10302522c848f7c3ef235909661cf80a3082a0f1c1e283f705ca47bc0f19417052619cc222878504b2091c03692330c821b848ac8b3d2eca2bea398c53f0ec61d0c39851ef85ca028c1e281e3282e455411f40a385fe5bfcb57977523de59ccb7f8a151432028cbbe87992efe083cb11577fadfe59cc05191ef2efa1e6450c8c0d08165dfc37682bb0382208441288150fca14842698c3922b22c841f791ad1962040cb7b96b0aeff028c8f7977504aa0b0c03992bf2389477629991dcaefb5bfcbbdd6732e0f45e462351ef874647bab09c40b29fd47beb3996ff1432028c12a977523d20af4376977b0f3247bc0389357181a102c0e08821104a20543f2852109a630e48ac8b212e0e4a54b5880ab2c255dee8ba8c46a2e3104c8b89560aef31bcc83a577585be028ab7fc39f2dfd5c1e009801d07ee07bc14982910dbe033a8f7c25507ee1e6406d91ef257e00a414881ef2d6145d62099174adff1f5c051535785e20db2051c3a301454b360bd8e408e4f245c3d3469d87ee04cc06281b085671b84966425983c60fdc1f78259282e0cc43998103234a47848d642598bee0fbc1e69357238a1b34b83420980d605a2051d67305660fdc34e8259041210f450a8a19014632c4b7f469d83c609641fb843d176e1c9c123869d246601cc16a8efe8e4f0fdc21e8c0d03c6096403687271576028c0a48ef52e8205a2393c25900da089c90983f7087a025c61880a31e0a3c2c2518f0884b30fdc21e8a151432078c11e823f2eea3034178836f06da505c19886992e8201ac393866d009200bc32981a504b1)) (q (ReplayFast.packedGroup 6 0x611e5db96d5adaa204ac22c4690a59610e1f9983eb0830fcc17094ce86af0dec1ab583f8f8e530ac1ec303055260ee1f982e5299d60e63668294b06f1dd499857e987de5fa2c1ac04f0275531e0648290860745e41818b3d188e10140518c0307ce531cc19d7f92a9d531e62384053065205e397854105f90c0e8bc83030552028c60183f305be2cf412a88e915ae042ca638c2905d60dec40b57ff85c20fccbff5833a2fe10aac18c2f906dd45d616f8203083645d2c17c2df0406106c8f451d3880e474ac16c4bb013160862b5856d0e8a11e2c0ec52d20a54db69b6823ca9531d54a5442fb8f360bec1ec58158c8e19343815795804a005c0675723804a033aa63c3f3082e0b7ca6351ed8e7a17bc08791eca97b0f9c90798151595266e1f3899b23594b2e1f39815155d3c6e20b83f305be4b2a181c303080a3c6c5e9937fa2fe49ca78dc303080a028c78d8afb173a0f842fb978d152e0eb41f0842301462e743e69821303a408a78dc303080a028c1688f1b16120f849bf4f1b860610141ee82d129790c0e1549179188e2cf45e9840f05aa5c8c17280a318060ea41f98bd3081e070441083031e35330ebca8b9c860746241f385f7235a0c0c1888cc2b0571bd4aa948bda35a469408188bcb0530f748af4b35821e2cd2c13c10f1ead60961f4955cb0475fbc8f09522b043101c8dd581f8d7a493a492c3ef12495e361bf978d2971249648e89252cf75fe4b3d57fd839a073c11f430387d2205494a91ad01560c0cbfe581daff221cac0dc6f30dee2f4ac0cc047019d1c1631b8704aa0f0534a83581785ee0dc2c0ac10b2359205e1f385f7102e46b2151c2a31215604e1a887aab02310042038c28b01f0e5c1b7580d894a1a5448758098a563b1abdac23f30120912bd8cc4706fe2b5abc9d15f17d154ee20b953aae731074b9c56cf882a10fe1c7843eacd71a6c329554f90420702971c3ad1ff547661de8370a34f109c8d38c0c962b45bcab2499b82160454567431faf362eac2068bd285530aa457482db25c60c7c58a899b2d6e47624cdc2a925c6553c171899aab0b1af4122554fa5c60c7c58a8ae905b65e4a18fcae905b60c7cb5b8b20863f0c7c59e820305c60e3caa7431f85b6104caa0831f22f645bc0df87ab072e051c3a69588aa83106c10182e3071e1eb441389230f5655843a686ed2b094b8e57482db25c62bea5c1c41d0ed61dbe3e387be85531dbc15482e32cb25ec44cdc3a92a8122f6399918c855359645c18b492f2e1dbc16a841901462d645b382eb0816267c4cd83ef0bee1f1c37b82c52d9e2e344108825104e20548c48803109e4a548d6824f04a20aa4058810503f207dc3ec87510e761cdc45c47518f4e1b4c45c87510a6e22f25c1d67317054dc61cb9022970759649b88b7305c6080c1c78b832a9f10543e3876b265d2e0e5b9838f01462d641f785f72cd62e4420997b517054dc6b2c8b4905aa103c19e899f1336028c5ac83ef0dee4a0441088252a9e53fc40a884f0fca093c94a91ad0552148c0588005020a4dc49a2566baa3e59aabfcc3ef2ff1602e17b960ab013012cacb58078496239ac02c22d0f2d600e36b82db0e35541e2069506b0030b8c22247dd820a04443ee53af90da245c3d05083841e0af25c1c90b2a46204c1f480a30bee5964c0091ad252a2e0c8d287a51712040c0558733062a1b3413992f321050abe15793aeb0030fbc0518813121659748d691a506222d62bffc919055b20843d642a9855a0ed415457fd852e092440157fb87de17dc410882723121e948d286cd06120a5c12483b89e37037c78d57f9902a46248d6831123495fde238867eafeb1d143a09682afe719b43a557f1862a4692bf7c3e70be204540d457ed880210aa48cc3ef0bee20548c48918afd7012409d4817902e207442b8917062e1e940ea86cd05255fa638c91e12ab95996205966492334a5448c87a4afcb1a643bb57e3902a06a2a7cc15506ae53e40df57bf882e0b8421f579581465d9460157738e8a194a393c5f707de1c9c94a573d8976165ab8fc0270032033ab8ac45908a615a2028c051009e0cc2b7cc50520215b1655d814918195afe20394eead7b0f7c13a56838dfe5a0ab54c3df04f148b6009813c9aab0b0c6aa82bea367007400980d0984307a4b8f4819882606fa3d6c413038109ce2ff85170bae15c2051c0a307122064051841b245a09ca3b7d7dd2d6e2c84b2c8b7284e709cc40c80a30836080cb399623188d0c7e1f6881310e25974b908b2084e7028c40c82e322c5028e1d180a323665f741398b67181a0fb420286d72f2a10b4a5788732df23082139d6bd295e0fe40d0971507da028c8d997dd0ede20643d6841f0f32102cb9e842d10e221cc8bd91892d7e5aa430181b7086202ac139824907b20c7cb628fd104ce1e942f79283159d5b161f6837d0dae5b14567573d87da30fc36b85ef0f4a5ef448556bdae2a46cc3b796bca3b347645905715a366028cb398b72ad7b102cbdc882122f62054438965d14e62c841be95f68edf46cc3d687a901460bfcb39876f16e63034bee86d723b22c84a0286e70a5e412a8ecc0b52f7d46ce40c87ad083e0fc4bb947adafc6476405187cd2fca408cb5e91b318525c543d68c0ca367028cb5e97dd2e7a52bc8d98c4706fa2b5a8d9c40b07da5764438890b2e42) (q (ReplayFast.packedGroup 6 0xa7407d830303761d843b388591e4205d479682b1250a0c0c07d80bd05f2107c162829d05be06ec05187610ece21647908175075a3cb415880972ca24dc478a959724713cb605e87670d7a08841168239092214b48528fd522323a4c8978f2b806e6032158c0a3017a12442969119226a3cb4158840b2db20f6c8c294ff094e30c2790c16d2d9a3e2a3a8cf2b0ea23c82942c3ad2ca2025c8a6819d023636640b9807909953c5e1a38f8a90b359cc606475186923c5a17cc30305ce0be40dd45918ea2216217cc0df1c0d03ee05e876b072e5cfcac4927b2a9606ec9429307083a0ad4bad980f01f6074c1de82f92e92057c2c88431036a0d343ca87910d7a1aecad4852d2d06409c81b8e5b094228b2ba4c7010dfe05ac21880230026338c0a086bb2fea1e3ab9fc0bd24f64cf418181bb05ce45642958f2c9c0f45647034303837602f41fa841906055b360a496ccae4f0794ba54ed5818a049c0d8436786ce3b52b83c04725895b9600a801301b55b6620f8799057256042ea83d90faa0bf2b55c02701b53b5607d872d8e5a0bf20d6ced5061e0c340d687a6ac9f0baca7cc40b29f1577e1d6819ca97f0e9cbaa4ee188263b829d7c6730e954dc630181272dc9466e0ad980a9eb3466ca514ee18de652fa59ac6d70e35296e36a978890cb1d24a6d47b387f65aaa18cd15917f104d630083fb018a04d218bc1491f150aa620881c084f30fcca61425182162cd2127d24129bd09361f28265061e0c049d741f98ee205aa057c24d015e09e205ec2a903765b6405e842305ba5e7c21180a318065ec41ee81f907f60b7c5e9927310e64624aae952318ba1ecc62f41f98846028c60197b105ba0f745c886d72c9e07e211bc3bd036d07e61bb95230f42317c3998311061e04acc028f58817b0aa416e900f01465b64601937118520aa4c08842305ba10bc43991892a46317c1ee955d18ba2154438917b037602f416f8b910dae1e8439992832cca2b5c4788c60817b0bac52f8a5b17a60b9c13083fb01965aac08183170632199c39b8865049e094405e8ee1046a087411b8e311db23bb401b81f92bbe0202b72c0c703655b66154842301460b74b6c83e32f255b6615496d585ba60a29c2c1c7270a07f2b5dc87122de5afa3fcc3e30f4902f601e83fb04c2069c27096ab017a040c3fc83191062199c94c56b98ec614fc2ca5313a3665dda950c6a525412176411885d26255ace2058413185151b612583e510054c4e175837b2e911e9e1f487a6a5a70e5cb054cc3802a00940a042a985525c1a3d9c12b2d550c7e20d82030826582c989836e85534b4c0dd83f52a7606ecbcb82db0dae51b418f976705521c6c5e942a999860bacbcb82db07da1b5c12587b3055151b60dd83f52985330e0518cc2a583211c401830704e91ecebd5946c86a7478c9c5430387521102154c6e720de1b54b5d41f787c246120ddd83d03ee0aa418181bb2ce6469c16f80a317d22c8450c8a152fd23034c118c39187e0d4c3d997f52d665ee4b41882125820ef448c435388160bac20f93a323d2310c0fa966502aa208441197f910ba0d4aa63c1e5298d5ace0f386bb0dbe5fda0ddc1f705520c0cc1e81baa97b5c9c0e0537f86f25a4a965c02700425f228d3c2df083e0954101943b305e1dac1cb980f06e6074c03896d9234d06ee16f96b3037546b68be97ec83772c840518be907ce285450c841f03761efc3de85cf0b8a469c60697b910422054bf791ad187e040cbfa856ca34f0b7c20f8255040650ec1cb980f06e60ef417c80712d064afc2e0c1e7052106ee3a685f701462fa41f382c50ed6310c60681bb2cca05541d68821104a208c40a87e50fc646b42e08103229a30c20fbd83d03ee5e62052c0a525c507dec1e80a303ee2e744cdcbe90493103c9bf41f7849207dc20283db2d7107dec1e8249176e103c181899b259607dc8d352cbb07a09245db840f1336611c8d3d833234d266e1ed96d52dca101416e973f10e221cc8bd8815231252f44cd92cb0bee17fcbc688bd2cca2b4ab72d6d5080a0b741cb842d10e65fe4b7256d5976e2aec2fb96d529715fc6bf891acad2f0b7416a8bb6a5c717fc28b98450a290926c1e824925c62bec59082d12d2d5fee0f3823ea5c74b8c12482dd2d2d5bb614886c10cee1b82971d83d04924b8c15456c5821604ec7a152e3976e103c0518be907ce5b5494a91ad01565fec0e051a785aa4b8a703c52b1e0d0366013802101b10ba61db82e91c0e0a923a8c025003e0372124d83d04925e62184c76926610926c1e80a307de612c1f78309307a0aa41648303049207de2fb83ef05922edc5098a17181a0bac20598232fd230fc61c85ff03ee06ec1d681c11042208c40a91892ff2200c42e9295235a22f41aa91a52042405c12782510162041462186d30e6e15eca9383528377303420596c5157606ec95594b883ef303420582eb142e284c2fb83ef0e9a1da4621928102aa2084412882322f6209c40a91891006213c42e8871252a46b412782512dda469c0588105062207e40fb87d90ea10c26c1e80a307de0c24c25d18517d10c261f782a90592611c124c405085a21c4439881523125fe494a91ad06aa469405586cd06122194124829904525b92c24c76b0f85611e2fb83ef307a0b245db840f072e611c8d694b902062aec0cf807f29fd) (ReplayFast.packedGroup 6 0x1aec3bd869908f611e428084f50aca628a176c58f2981002ea28989f0ef61dfc00582ed046608e4af483851de23b8c76b8edd1dde3b64187866704da076c415870b05aa520a1c2c49b05da0134af4823304721dfc3bd989f001610948589095210242bc18781dd105e48ec78c8069013205d416e8384884b0bb4026849b313e1dfc318842490173ccc0c08ef88c6305d482f8181252e3e2a212c2ed04661dfc212803d1fc5109617682390efe1decc4f842520f2403c1879443105e48ec415870b208a0e141689482884b08cc3bf8fe285db0bb43bf905f094a4112176c77f1ccd00ee943934480175144113821b044262b4c58800b00ae32fc01d8e670312417a01dc03b218a1294176403b9cf238c4750803d04c60cf471b93f90e223a8a005d8af1ede0d642128e411c6200ec6ae8263105e002ca0c4425806e62cca2143599d320bb686780e51dd5002e200882f11f2202c415866703ea1d34c598e791c8238c421285511b8e09ac39f800b01e60bb43188e5106b2084c42d829d0fa2200ac59c83106ea579c862d0c501ca3b8ac58d1431d4a129489258afb15e3a640c38e40b15f06240c18f68b15b39c484684a521156276c4e91189edf0c341878f6ea1e743cc255911a9e4b3ccc2558f24b1573a4c89784ab220162a601b8262b14f629c74c84a12211629e24e84a51d096276897847f31394226844908cb14b468446058a3a31a1242c50c77102d1520619e9480a56b1a5495a589f8efe1e0c811589da202127488c462f8e7e18bca1752b3a566077a8fec04523f93d7e18a8f5eb13701140f0589980de4942c4bd7e312395b76b6e9150b12b56b48a858938b42327a8adc40722b65c82c48c5fb293d623e2fd9536b11b17e42b450e98a5a43a2404c61510121eaac45c60729c562262e7861ca45b007c91651fda3fa119a220c3f130961102c43c5f9296562162fc85690b9e1882844d08b093a4222c41c14908165d22c40c5fd037159562fc918cab8b0fdc0f19654a40b17dc307920523494e3eae286e10f3a4e3ac3fd1ef255606fac3ed4b925565362a83c2eb2a0d5e9e16c97a6b0f70f8c2038615118e2324469916f231221e4a9287a308561d34399987986ee1e4aa6dc2f10716536ac3bc2e507e64fdac3ac3e305b21b5ca8797a6b0e71a6c2485871aa461cf4a9557cf87ce06a2badc879085d59be1c6975aacbf0eb4b2855878c02561aaffc7492cbd579e01b95e6a3370e548cd425d84ba59baadfc3f92bfd35760208d5c87a70f9cadf43c187a6035436683c1052d0276033809c906b019c41a53cd80e24f329aad7cf26a953ce20694f2aa230f8ca8856358bd258d2c37d86f185a16bc559586f8b6616b455b42fb83460beac36c7710b295886201962090232044309586b87961782c34d3b50661619e1f687a2b0cb0fac0d5586382c64d92c30d8611452168451356f587c65bd2b98c3a52e6161862d385ad1489508608e9420b0bf19e423e585d880a5362c2dc07725d145b6a709295079a45b2c2cc8c90c29615e03c8496ae975d2c30a58558d52194ac29ceff1c6603947555851951216cc5be405380a611e2b48c50d2d21613e12f86caadb35b6423b584d89d23ff2c25c3c507760ccac23c617244210bac22c025002e0342763c4e91d8d60f607c813cb0230734c0852b987e24ae2b43c3f92d0d60e62748a22831b021c0c65833895a43d2b6fd6df086160a61f081aab0230744149580d8bce179461a580ba7061e4ab90c3e32e415ecebd990cab00b1b3406a54218a825082774c26d04d63ba2bfbc68f251119b6336867106655f76337847a923f247c1ac57c9964602dc61d57b1966e16bc53a57abaf562adc2d48c3caf5716bc2d08ab8af43101ca7456d980b25b62b66d6cd20015dc617983d105ea5dc2b87c3f92e1e0cd419981cd2dbd5e7e1f195d4af3307340e78242aee70734bb957978fd206f2bc9c2d705a22612a10c2f32841578631b95e0af1309ec0de569987ee5a62bb9c1cf04795d9e8899129094e3a32baac67508e95a4633a96908ee710743b99830a7db06540c993ecae97489c0df574984f606fa9f0c79905e24f82b9fc06319595b661fb805300ae5952b66cec701ca396ab5ac07100e64d5ab4dc0b715bd5a5e8bd9282ad1f0fe40d091d72d6a0f62ad4d167085d566639994e987c65e84b9d546d880a52d29cdc8990c2d4d8e00e968ea60f5fbc9559664a50b007c0098142a473103c9b147418e825dca8fac40f29b10d561f7881523124a541aa80ab30712136ab287b1a3be5572153c6f505d61034167946d04962474410884d0f6206fc1a882a68f7b477c3d2472d8dee3c7221fd5990dc10c0e1ee91848377057c107837281f745fcafb40bd814602f407d83032d2e107c0dd97dd087e1cb43df87bd0c161bb416e8c0d1886102c0aa81c3104a1f94a6f82588e5b1e64b4b841f03425f741fd825507b21cb43ea8e06a34f052477c443f81f60b240dd80bd083a10fcb4b91a72fb910fe1fa843ea14b04ac0dc4c25ad9a309242ec40b10b93cb630094e89e430224416929890b318040db476181b25a6a3a8c0692735143e038816a81f703ec80742f987ea533a158d2f303e619dc28740fb817a0be420f82c501f60c0c15887bd056a0ae442c8761075a47d429687508ec305b4b668ef4856302f417c841f058a))))) (q (q (q (ReplayFast.packedGroup 6 0x3c94af488db052e3892792cd9b1c531c4c7004e25a4f207ca6b9c22b00ca35cc5564db18eda1652657ccaf1a6536866f1849f1b9935ce6668d331a23128c7928d9e999b333424f84a31ba133366f384a91b9132be2518d3a98231c4c7144aad846634fa032c23300ca2ab46088de8955b01941198d730e1608bc6da82191b0a08ac6d08aad1a2a4a6c3cc806729064d1495a9333053a0cf491c8575266e3862608c233043208ac11780651b4211546b9870b1b6a36145568d150f3a17741eb85d30b9607346088e190d1e0a840fe8caf06924a8470e4caf9c32368433b87111c2d30460708e24955b1e743cc8063285e0d1c999868103f63c6470c40659ae61c2c117822b04321e741e5879907a234a4666836d00ca1a24556879b0ba61e642ec8d0b195e01a46088d1d1a22343c2cb80670eee4ccc34f8d189a231a9468884bb262d304668985d30bb21d341a4935b0b3207f468782a127ba3462556c063285e4cac0ff93331b72370414e90b080cb08641e883cb045e33341b6822b1ae64a6c1ea879b0f32341455690891afa019446184891b1a15d43bb869f057e037c65c4aad999a0864682822f1aee0f441e5836d045635cc6948db111c2492c47e85d30bb243143528d8d1b0616642bd834b155a025c60850c5a3d611543ce879b039a42bc3298d790cf6362c8628d8d06961c843ae857b1b0543163cd8799218a1dda8f5c4550f3a1e6c3cc81cd0d021a1485786531b1a35e433d87771b1643162ba8d830a9a06042dc4ccd843208ac1178d291b62237c9048ccd0d021a248629088999b08ac6b98d290e161e6c3cc8ccd23d607fc9cb829d067a48e494393638d4a164c3bb5287a5361c2c9999397067a07fc14e879b0f324a1c3bb869f1a894a1e3ce87990aea12249b15239867a35cc3859333253608bc91c8dc11b7238946d793411b6548e66b9870b26664a6c95d8ccf1c4e38946f89485256947ae6668219045635cc694929b250e35f491c93f90f3a1e648f553f99b1a4d046c15287843208bc6bb822b1a5236c4470924b11be48241e583d1250e0dbc862863727f23384a0c8d79096e16742a28f9b0aea360c0c385b8a8330c846c153f980d64f8e0c79230a18b086422a804b0f3a1e6c2e585d9039a42bc3298d790cf607ac6c593c9218a3382943d38309763602666cccd01c24a1a9b1d0b11bd94a1e10c913c999b0864666913d9a66019c6924ccd843208ac6668e25227948e63898d88a27b0f2c1ea82bf01bd3896117845504661e743cd81cd0d4254cc3294ccd999a08641178d25199e0d2465d4ccd879608641158d731a521c2c3ce83d50f32389415e913d19720a848798ccca27b07f465c4e25843235cc3858e2503fa3492712c219045634a43ce8799053a38946c682a11c4e43ce350870c9c4b08646928219045608bc6b98d2905420a741e883cb06de01ac47e90f3012e11543ce879b0f32073406e93630aea122c3ae86530e1a1c8433d8e24a1e70864115822f1a520a841e883cb06de11fc3cc8c152aca24843f285229ae708ac10c823311ba43cc6d08d730d121ac499c865b1b46364caf48d9aa1e708cc10c822f11ba36c469f50c5831e03dc9f150b18d3e1c32857c79d0f360734229867d0ca53c6614e870c9b63012c3ce879b039a36c422a8f190cfa194c35087150e263884b1d8e009e3311543ce879b039a3c6432986810d424f5c7b7c7131bb13c6633b867b1e321a2438a8d869e331c549e58e229b633c646d890af1ede42c46e494711bcd42c671b879d0f321c0c34f8ddd26b63742857cdaf1c6e36b2844c6870d1235f27b7cd7d1c6e35e26d8c79d0f360734229867d0ca61a7c6d887151b0e57a46c04db19e4a36c438a8f6f26b637acaf48de29edf41b4af48e049b633704af586571b613c9638a8ef09e333c64790c7131bd93c6638987151c4238dc6ec95e91c0136c66db95e91b613bc670595e91bed3b8e6f48dd50942320276ec65b0cb2376a76cd4590a4a518276bc26d253139e633c96549ce31b54b1a4e378cb6127c97c4e3187ea06c26e3c54d0cca1cfa669c5770d221d72213c40507ba109c91c887091ef184c91097ec90c31014935485f87da1b5cb1a485b8f325ac2405c5e929691dbe1f98918888f21cc43b88152312226422391a48c6304348f79207312518be20c876e8c530524941837b2ead119e01c866108c90786020866703c110961368f2080171dfc212800b044e3fe2005c77f0016119cc5390f31d15119e3bf800b315650e47928e66884b1dfc00590350efe1decc4f800b0c52126c255849d084a4e0cc4e8e8b224a08cc332854d21120114a218831022e575c23344258efe1decc4f800b0c5212ac31784250466399a317c77f0ef6627c0058629093a12ac892913d31323a92212c77f0ef6627c0058629093a153431790891f760c3c212462f8efe1decc4f800b0c521534255862f061e10947e094391df118be3bf849b0d3212547384629893644248a1912f0c52629c74c911b28723c92314c233211a0114a21882b0e1618a49c1911b29060a7406f8f328c53510c415870b1f9223041a3911b04c650e4405400b8016163e3bf9052884b06041c2c3470702217c1c2870b0c510e16430885f11ee1c2c317400b8efe002ca1c8cd3001650e43bf8cd10936002c1c2800b09361a6469e438585da) (ReplayFast.packedGroup 6 0x35dc02f86ad094e091434087991a2236dc3878db92672237438593248b3b16746d786b71b6a019463a8dff1b651ade0328c750b3a36bc2508d7707aa0f2c3cc81cd045a19c46c789bd0d6e1a5c15f8db9054233263798bc0937b363c6bb879d07aa1e6c1e587990ca62ab415f8db905421bcc4de4aad8f325bfa402c3d507961bb415082bf0d7a26b22cec79d0f36073422a859d1b6a19c4b35459d9aee0734001806518ea017c2ce8dc108aa1ab412288050d4223466dc870f1a2236da402c65b0d26019463a844b00be071c3ce879b0f32073432986770cf636dc6de946b0e42237c46e88810e161afc0ff8f191b71167622a879d0bba1e6c1eb85d30b961e649c185930d4a4a8424d87770caa1aec19e82011b69000e032859d045a000c63a8d771b6a342c02f8689100a37044688aad1b5a4f5c47183751a1a05fc6d94aad80ca31d41168db511a21a243ce85dd07ae174c2e581cd08a619f49508daf155a237494d93931b652ab62e981cd08a6172c3ce85dd07ae19f49508daf00ca31d41168db511a21a246648dbd155a0a1499c8db6999323646d94aad8ba6073422985cb0f3a17741eb867d254236bc6f28ce9006a585c6d948d1895a129c6d68daf0d4a42ba402c065000631d46bb805f1a1616741168db5265620ec385837511ba201446884af1b652346b218dbd1bca33a401a9452900b167411680031b6a019463a82851b6e234425388051b5d23463a68aad100b31a43878db8892700cc32b95da806313a423140038b3a08b40328003100a00c46c28d1500be1a4c9a7817d10760dd468c8dd50072022424d8ee311ea0bfc2498cc92b2e07cc70d863728de2342249c01300aa33cc249931a9a3308b46c2817d19924bcc17f88f4999308b416f80df199100c62ce80310e1e34446a14d059b0235e46be96391b0d00c6001859d100a1a1468880311b0e34146c486571ace1ac446e929b118634626b3c4a71a3331a46be40319a221a1402f92bb0e1623740188d191a2e4ce42538c691a1d34463ce8d108063017c95d870b11ba20ec1ba868502fa23d417f8d6712020224a3e93390caa00c40f98285050632826b3c17d00be4aec41d83751a1a12bc25388c498d31e743cc8d66918b379c6e88e0d0d4242ba402c22d00ca32046388c69100a382464286a118f2231470cc4a318fd38263ce870f1906344614297c6900b4cac38588dd00ca1e743cd8799039a42bc63b8e3718f21154329867719061c3c1c1c7031909000e2ce822d00ca000c1c18c8118e231a464486890a161a9438590af11ba31dc9458c7e870711543ce85dd07ae174c2e581cd070636146828d8d00ba05f435292a1215e19ec6bc8d8b1a1a360c40287ee8707017c1c186810d4a387468e850b02fa20ec385837511ba34442578e109a1b12b4a2f438380be11543ce879b039a42bc32986550cf60e0c704868900be32b43588d0d1a36344c40288de9c130e0c68a8dd51c3605f401c80890fde3824402d20926910e0e1c18dd5095638221c1c4af095a3742001c59d045a0f441e5836d00ca0e0c8578699100a3c940018c8118e2501c63b40039e4a000c70c4f258f361e6468a8d1d1a1e343484487770aea122499a8e3680070d1c0be80031182142c6f440038f361e6441c883b101e0dd400180890aea00e43bb8ddc9c3336146828d7d1af205f468fc65b28f10e0e03288050b3a08b434083831b0a31c46828d7d094e386468f87ec9c3305f4253947d0112325401a828319c237946c593cb11ba347e94d93931b050e0e3408065100a167411683830d3e38746448d1d1be2129c285817d10761c2c1ba88dd1a2351f404493cb194e00d471582831bca33e21c1c68100ca20142ce822d07a20f2c1b686ab07060d1c6878d191a22237438586f729050e0e2e985d90b2e1a049cb870b11ba20e491d8637045a01943ce8f251a220e0c14e82df0dc6347c70c8c81190a1c3c6414d1f8d02019468f8c812672320a68fc6370d0205f44878d1f07013c9634080651bd23c949e58df30ef237ba792cc791c4b12bc6f343838d024e5c38588dd107248ec11682c900ca0e0c6884e1980ca05f425383811dc60bfc9794d1f85fe00c40f94d1198d2345425393cb1a3e1de468d43838f320e0c24d88f31a222eb43798e0c9a231bdc70643838f3238946888c851c3205f4253838322b63052688c7990dea309c6888c149c4b2e8c5d48d118af2167e70484a718fd167603282450d6a07341e883cb06da019412286710b3a1e743cd90af0b3e194a556cd771a1636bc4628dc08b3f115434c86bd0ba6176422a859f07a20f2c1b6879913d628a451987551b8236341a38d1c8d331a6463f8de70942374234cc69918ee12946e44699893a12ac63c459d8f3a1e6c2e987990d321ddcae3865280cb0864115822f00ca126c556859d1a2252641e883cb06da1e6c2e987990bb2165c3bb869f1c4a3c846cb4e2589463892688c59d155a0194117822b043208cc7929089093633346888de728b236bc6be8d0f1be215ec98d8ced0ace1e4a792c59d00ca126c2e985d90b324ec26b9c7131a8916762ce8065093635cc9c18455155a08bc11582330f3a1e6c0e687930cf6194c3508f2509523892792cf6f1b2538966cf87131c1916761ea822b1ae642bc35080650936012c33e859d045e4e0c55682330786)) (q (ReplayFast.packedGroup 6 0x1942498c77000608a4639838309361c5463e96331905124e032800304520c9c63983830d12196c71b86b118f2126c389849319090c9e1c180030d3e20dc90483270dd20e0c1938edd07061a7c38588dd28b61672193c3830b3a129c34f870b11ba20ec1ba800304520c9c28693911b51143600183830d3e20ec1ba870b11ba1674253832701ca1c5437d88d9194a14342848e228df70e0c97c86591c1d0c9e33e879b064e1d2c2b38787100a38522cec69f0e16237441d8375106e48241c18003045216743f886fa900b146467d47f18fe242ba2cec59d0df71ba437d8d931b3e4d246d446fb9dba51cc25784ad0e262312374c79b064e19ec3a585450f0e377c34cc65b095a4d322cec59d0d321ba22cec59d0d331a643c386fa8b3b1a2445d859d100a12cc6cb48bbae9e58ca402c59d09661fce38a8dea8b3b19f41ea83c30b961764a2c88db0ada0a5c2ce47f19b36378c3508e288df730446348df28dd3195c32c8e231c0658e46f746b78f3a1e64879469f800608a41c18d2905aa369234cc67d0f360c9c3a5856719ca14646cf450d8cfa1e7419381e31c46329428686e88ce30a74973459d864a4bca249c79d07aa0f2c3cc86a127120af43864383800608c469f40038706000c69f43838d6a07343388285045a0e0c2ce80650f3a1e6c85786530926372401c86990d3e1dfc6f9469f9afa37c49a7883b06ea57946f344938ba60f2c3cc83d10bb2124c250869f06de1adc35e8a3313d61d542ca8a288d6f36346d583d507961af455682bf1c4e0a844d6469f892612842e585d90efe1dec35e8569144e38542a68e2c8a6f4cec95a4493892637743bf8dde892735e49a7883b11164d446e84383800601940e68c81045a19c435a90af18ee0a143ce879b0ca631cc638879d0f32124c40283828927116c34c42858f3a1e6c22a966a8007167400180650d5a0914142849318e231dc32d853718f21a7c0008c6501c232241a486b728e6126c704938919091ade0328c890cb61a243cd88df11ba482447e86b70aea1d7463f872109520c84643846518ce19ec46846b780f20194682921a8d3f019429b8c790d121e6c3cc869f11ba1c2c95d939719120cf49b1469f80ca51c463f453780ca38dc32d849f00ce2404644844b0d12071c0a3879911be237447192090e164a6c0ff939709120a7419e833f0aea4cdc642851b0df63194440807125c24d0c29b8c63013600fc3ec846508c617b4a18886b0f9e4f2445d4493850a1674001814709261a1c03084a71a5e00e432d8dff1c6e237c46e92090e164a6c9a68463091217b429984d310d61f8c2c2934f1a49124e14280650d5a09142ce8003039a124c6bc805f0d3e4d3c38588dd0d6e12bc6e846b78d124ce46888dd68d3f37243cd87991bba1a7c2c986a5270619543bb849b27a9124e2ce80030cb612b424987f30d6e482446f86b128e642240708d8c8d6f167424984ad0cb61adc1ba88e328e61fc235bc59d092612b435b890f1b164f24670490f80be361468646b78cb600e4256934d0a8a000c2ce84930fe6073402a80f70fe2017c35b8d0d02ea05040f58d330f3a17741eb85d30b9611549508e108fe712b432d86850d62237c46e92090e164d3c3f8cd8b2692360a249c4ad0cb600e43ce879b0cf61fc434286b111be2374904870b269a118c9a7854509c21d2c0f481e30dd2361c2498c95219632e23f8c67b095a196c3ce85dd0f360f5c2e985cb039a1fcc22a865325421a0435888df11c648241ba934d0fe223462a2832f0e951fce256865b007235f4a3988e306ea1adc6f347f19b1a33e402f81831a191a7e3ce85dd07ae174c2e58ddd1b92115495042858b3a0194356824511a226f434f8003121e03dc64682850fe2195c32c8d111c451fc601984a70fe605d40c4883500e2331a34fc90f0ace1fc2142c59d00ca1ab412289bd0d3e0a14651c1891a751a7e85786570cb2329471182830a1a5782142c59d00ca1ab412288d1137a243c64684a700c211fc857868100062404a3988dd0e1607fc14e8ca70d3e32ac142828319421c3c6514caba8e6238491d92f305fe359a653c6ab194e333c03893fc991b32340198c9505064bcc6f28cb91b021414bd94c8d9b06062468c87f3050a19646f28d8a921f243c67080351a223462487cd85094e42bc3408799191a243c01a8cee991b3614857868100b2362401a8c8d050614148658caa9b13129c3cc890f8fe6243c32b86f7053a1c246888e208fe3129c030847f215e1a0433e80590d5a01943cd847d28b21d2c26682ff03c60cbc2828503191a34643f88d858312060c67847f18112243c3f8829d2476359e9d082e69a33360c6c381890cae1fca646c033006a32324dec8d100ca1ab4122859d18e201948578c7f09464d6c644869f1379345602c95f091a342bc03286ad048a234463c8d058d4226f67048c8491a3167403286ad048a42bc22d8d1111a235f46f5805f0cae1c3c6f6869f137a37c2468d0af0cfa114c3ce85dd07ae174c2e581cd25421a844688cf39c4e1c3c83648d1a15e1a8422d88d11c42362432b805f137b240425788c491a319f422d870f1a0a37f49a79455107632841ba80331c161ade25795e48b3b01942ce8dad215e1adc6d7869b0d4209144688db48d6f16746d690af0d6e1ad46da46b78b3a36b4857806518ea) (q (ReplayFast.packedGroup 6 0x411424e905e806300c422a84530cca1a44812902b094640a2348c0310cca1a4424e849f20a91a4601884550cca40ec25490388ccb11543328691208a1e14005878b2082410c81c90130e4212ac72c82331fa60c3c60846918cca1274348905e8fb74684a2146918cca1274250800b0f0a1e2c72e905b20ba405c3488233044e3f5c7f7804500ce0d24b3b94428ccb11542299035204a1e14005878b206240cc81490110e421a442528e57044e3fa40338349272e20e445f8cd28ae333bc8f7454b85e20fdca8d44eb881e202a243c5f709d6587a018c031090e152c52598231919152e2b88c81090e152c33287dd18ce1f6a3eed0470c36417a332c01b034e00a42b88c81019e152c3ee8ce518ce208433289291a72329c3d68a409253152c2fb84e909ca587c48589150fce47bc2a488668fbb15c464084870fb75fa451b466588ae116464e8ee50c323baa243ccab090e00c44a4448788a6116490f8cb91a3d112622a84592ba500c62fb861518c628e42a5844908a6231c464920d102a462467291ef252a4694b0f8103015600c439986cd10fa220c13989292cb21b3c0568999090e1cdcae289d4890f19943ed88d50fba1bc42438522994b0b7438e4c638a962914464881523124a54274961e948b17dc30a4a398bee18542a58453119233946318a36929300b4011801b00525fa451c454b98ca0fbc2fb802d0046006c22980290a96252463188c90c2a28e4269920f016e526a4a4c54b197631946888a4a8a9732ec63285710bee11642a591a5122a1f9c44c91ef02065f5c30a8a4a8a97114c81a8c6519761ccc68f8a4b0a9617dc30a88c9102a47bc652845508a611644a481870b52291480887810b29252665d87331a3e15c468c89489a3f17fcb8a4d1988aa114c35e8097099532ee63285f73046323430a88c9102a46248f791a50aa232922a5c5f70b8a32ec30a88c7119220548c491ef234a34642a5855110ce192c322845508a64424878851b220a1edc3814d1988ae114c2fb85c51976185446491892c3e1b3440a92950156145c6318d1199f628da65dcc6508a611646469823149632ecb8a4cfb87de39c2632ccfb18ca114c30c861b1a5e34b48e04d05820647ba67dc453204d32062928c8088870fc42214cf5880e10aa64cc6bd098d32062fd8c80991b028c4ee4c63902a4624b3c91ee8ae3318c51685f71932289c646857099df4784b0f457188a640a467788c9102a46242b892952c3e17fcc1c4cef98c6327c5164c9998c628b42fb8453193240a494f8ce5902a46248f78553234932666318c991459318e63185fb144632ac513864b0c7a114c37086d520ae319c8164c638c9619146729537123a28cc3818c630de64162672d5372a3a28ca655c45308b217e46558cbb8ad632e639981032dd132ae22984593119329e3cc8609238115c62298459102a46248f791a502061ccc2b84ca588a640a264cc5e9191b318cc2c4c8188ae114cadc85110d9a02ac639d7052c3d319e2a6854f2dd13196229903498c7462440a8453234a47bc39981030aa215bc51344258cc61092608c667008a4acc6e34a5980ba2962556c70b25364f149cb4a59806e05f40444a2987da1b5c2f487a48edf0b843b740318cc200c2480c901208d26f64de8f7b0af6410a4dec5790aee3e224d6c9ad1e8e15347a949ad8aa2153c818490f8cc63b5a480d049094640da382c6090a591b0636087050dc123460228464918b1a9c3c948bb87de4734b0f48a3896e4ec2444c38d24f1201630f87cc8fe3365c6d585771b3d1bee3878dec8dd30a746d246b7a79e4a8a34bc79d0d2e07a234fc79d07aa0f2c3cc87030e121a8c15e4031807e00c234cccf50e2a339233dc181111119de19e85751b2119c60308035030602222cec79d0f320ad4b57450d8de62962249c4a51a750c9e70c8c7880cb129c71240038006086c03284931bd208546cb83271e41124e00182150436073435484610cee34fc286879d0f32124a286cda30f3a1e6438787031b4d13c638a8dfc89271c5438987031c4111863ce879b08aa61520f4c7990e05019603281e90006086c640821518e61e743cc8713274e32120f4c1e90006086c69f43278f3a1e649d341e9800608543ce879b0d0e129c0f484530cfa4abc193879d267211843898e012c7e3882230c79d1b4658fc6cd4327800607a485786a711ba4a6c69d93511a9507a62538003042e085419384611b1e36b46de849303d2078c71b803911be4824b1e84e101ca32648658cba88c30c9c253868708c200e46ff8d1f030638dc46f88dd24124a6c34c963d2be617b445144938cf61e6c3a585451c6e47c434c4461864e376c33d8003042a364c3cd87990e2a375c3898dd92dfe57ba1c1c79b0f321a9c1b58776864f34bc19384a700721a64b1e85470006085469480e509a617b443388910e2a13c2193c659094e4e32001cd25064e019424988dd0e16000c1148c73070631e40339333190a19c4a414383864e01941c1849311ba1c2c344879d0f36073422a850d18fe167435086b7215e194c14e8c770cf607fc230854d190d16761938065190a000c1148c730e260e0a286c32700ca000c1148383074631fc24d83d5078612a463b8c7d0cfa5154b0d92f289270c9c032849318ee19f41c186890f3a143499c8c830dc2140c63e450d864e) (ReplayFast.packedGroup 6 0x11c1e885d9013e4fb404c4e2d80d21a7a288c5112c0d37f67138dfd0e2a37ea713c78b1a9d324e1378c929c4b1bdc3798bd099931bdc6644d81808a482492a88d10e7a077a671cce3248d289e0248a1180d6282e0c78098938b0dfc68c4983a4e645f415443c185ba49aa14bc01b052e0a4c04f924480a3006c20d825505e246c4b7981a50782014401796b5210525ae1e683bf066125967bb8e5502ee3d124a9d84d1d811996bd586649277005c990477380361dccb414929a2563b9427490f48ccb30fc62185a5157500b6094951a803700b400d4031871650a2011d51f118d006e51380310cca006c011896b125225944c140239276360401149418d5a61e2011c01b004624a44a9894112cb17a435e987a92771ccc00d85e924325cea00dc0230062006c49d89650b5216bc5088a0b232236044e2873307d217a4528d2190f45288616e98468047294400d89291442185c463916f1c4a008c3d74e25803624a42098a2094a317a41f182dd2609254e4a985af14a138869ef88c89c3b0f741bf842a9c3718243dd4cf58bce59124abc5e92c8918f639982c90d9a4d4a2a7c3e119e9008e00d86f31441006e011801b0c7a24a42f4854e805317acb22402392ae00a401180db0036381a6f9c4151be538661c392769c2b105c17091e89c130fcc4744987829219124abc031003618f44c3885f12ad38061f5977e928319944a04df3870e50fa6f6c2e31acd37a61cf9784934b104ca6c498787ea0ea4ab6801b0c7a24a442f89a52eca261a2a7d6450a9d377e3f08a289bb71f843d24dd987ea4fda6eac27104d643226e4c41723fd36261ea8d889b7317bc299810f30e1289e00d863c9283289c2d789409b6b0e443eb4dadad2661724f5c3f113d51ef63de95609b4f1014bd34d938dc25e2a6c8d0271d8e412a6c4c0030525361e1d7955c9b0b40dc82385791ef9360630097149acf0fd421e4d2d880a0f848dd418383063cf268fd1ad2cc93466c2e917d2ba934460a58f8a99df0e5cac44a398bd2620a4a4c1551f1524a6669860d19de14ac4a487c710be24a451c4cef8052008c672c0db1e0d334e16e8cab8bd20f8c4304a4b88321f1ca9e427b8b5209ecc2e489b8b52052cba4460f9136183a519d221085528b620e83930ed64764b6749a1881e61f24bec40f29fd1f760b4859a8c971d24b30463d8fba268431e864b0dc61b5c011802901b63c323eec03112fa192c31e91590dc21f74295904a9447052479c4a19935a3d2a500d1df2ac127f612582cf298927ae1c393f488b30fc422c49ddaaba1b54489889709dd2746178841d2b6d27362508e5e93170f8c8e3495da39206a222cc2f1070e0cd222bc3e32e8d114e20a836c88930e8cb69402d805a006c2248a190bd2115c229845900622594ac38a0b2a46245444c86151431112668c84488c9f537c90688128a9f00c44c144558bd24662224c3ab08ae0bfc00d86650c7a11543278a2d0a9e591c513874b0e7a407c82d98610892618c51989eb0826576448595228a9f199452544578cca34645258665005a346450089cd2c8e04a4a028a270cca288c325863d08a61b8436a902d0a9e415a016c02d07c6006c22b845313fa27742f4803112ba185446491890f4a1b3473886d713a2262c30180cb0a2d27f668c801b0cca114c22c8a2d006227f44b595870bd232ac5138ccb919232ee8c49522991b17a430a402d805a00c43328d1912d500b61d289fd005a008c22c95d10252323465d873329ce0bc46b84c8d85fe006c6464cbb93fa17a4b9d891511323464655d8610c25329e20e966e93fb199422a986313fa34644f549fd8892199465389fd1955329e00d86651a3228b24fec66513fa329c1bc8d191399329e2f483e31903580cbf649fd8bd211241f1842300360e944fe973b0e663204bf6887122de54943a687cd0f2132062f484012bb246624fec45530c61124332890b122e21e464089fd194e32ae68c8a32994f1004aec49fda2de45ec22a9863089227f4a92874d0b36051c8a74c81afda10ac20389fc98cf17543104c658e0e3c3a631c2e123f5304605c8ecc949700c44b54949804600a44a44a4188261c6a51ec6070b2d28e6018896493330e7495c4665933228f42518a3908a619948154a3d88a628e422a90249473266424e84a908aa199481d4a3784da1d7a4eac7cd20bd2666014802301b63c224c9c037288525be30585e08fbb1b5451e44498c161122348d0292072128472e464588165d2a2a7c54f1e9d006e018864b0c7a1f7400d85fb0bfa1b844b7850d8daa412a00dc7dd00621894348801b1326329c325864508aa114c82390370c3e131c3818607209a1dfc82885770a19264e348864b0c8a25ac2fe8ca714661c0c379904c925345644c947dd92521a44018801b12d617f46538a330c9619144cc87dd0e065de24ccc9290d2200c400d896b0bfa329c519864b0c8a2752494c0310d22006c32586450a4a24a44b785fd194e266452089d58e061bcc6a2492980621a4400d85250c9618f437086d51251266601180290fba252606d8f14925341bc6a187dc8037192c31e801b08a600a40d08d2d12d658b429280cf12de1b8464784e91a811a4622a845318ca24a4665869092531154699849f0cca34fa348c6910fba115433289008fbb115c22c86190c361782348cc6508aa)))) (q (q (ReplayFast.packedGroup 6 0xd2425187791be238146ee95e918d233ca2a6cd3b1a4a36846958cff0cba174c2ec834700c6142c9e88cad106e128c92a928d0ef2166469793b5276233b2278c5751f350a1e0308065000617742e985cb0bb220142788d5b1aca354c14388c3144e340c1a3806327a232b46af84a31faa358463495e91ad61c3c6b442878006356c6a98d650a9a340c0c08347050d15360018d6d1aca0f441e183330d5a17742e985cb0bb2289c2b68cdd0aa22fb4251879327063582278c06500c21ab42a68697144e230c278879327061be46c5855119c113c62e585d907a2289c2b688c300060f0c19986ad17da602c27846f980c21a24032854d0d2e201400183d107860ccc3cc84f128e62fcc46f88dd24aa1c2c0ef81db007a0fb436b800103fe0804a9c86f529e62112278c00307a20f0c19983d50b96176466684a3009a378c6f792972bd2063c6f5856d09e233b4282855119360a6497846978d5a172c3cc85d91b66360c28886890f264e0c6f38067283e37440269297031e15b46789513251a382c415870b03fe1c3c14e87091c19153603280610a9a01bc35693ad0f2515360328061195e34cc6958d3b1a4a23cc67f45119b660c3c70742699bde0c3c6d740619a7e09a411c806089271b5c36a8b5280c334fc6a7826900ca018411084930f0a321a249cc71000631bc63a879d0f360f0c1e583d10e660c3c19984930efe3222249c01b0e9a0d241b789bf0df1018669f82691a9e0194110800300c235942a68511092635b22a6c003094a3f546b19439196d124e0018d5300be356c2ee85d30b9617649968d5f0cde124c6b0935b0efe35ba249c0031aa6356c1e583d10efe0a141b78d6f0692279a030cd3f04d2353c0328221006e124c288877f105a01847088dc10a9a3632030c03700c21dfc41683d107960dbc00183c306661a5c6d98d83061e0d245eb469780060f441e183331a56062434b830f11e920b66de8e0f1b1638acaf292ad269d1a5e6c5830f02a227246bc866f0509018669d8d2b006e01846f78d7d0a9b510c41695e480c300dc03095e70fde1fb492a929b28864d043bf8e2a8a2334fc3c28d4e8927124c69f86bb0f361a6c3ce8ce28927124c69942699a7e09a43cd80650f3a006cbb986f884d334fc0328d4f00060f0c1e882690f0a0cca134cd4f00ca34fc134806b0f0a172c2ec85110cde013423d8a0b0ad914460358785142217642e585691a5e352469d854d17da12749278d3284d3353c3c2806514220f2c1e1843d0ba6172c3cc83d10bb21dfc1b885990f9a187c288856917b609a45f58bd517c22f9c5f287550b463842134c269169a1a5a5edc5d90ba616641e883cb06e2363c6838d9f17b636aa34bc00307aa0f0c34b82d90fe60a4c5ab4b4d8bb21e142e5856900060f541e187990fe21a5c3f9829305b22d345a88b5b16aa52a45a947f38f3a584234bc0030f3a0f541e186970fe619ac28396088fe7000c1ea85dd07860f2c2e582930a2e0b4c6aa82d7167d144613494510a2257a43f98b57169e0b743f84a118f0a230c024877f14221e1411383cb18ee0f0c21e8003192631f46914c938bb2174c2cc83d107960dc46d98d0b1aee37041a8857b05ba302a63ec30f1a9131de0018d8f1aae0c3c6d44bdb869615ec5ed48c38006230c6ad8d6d06223372461d2a5061e0c5467447f3800631f46ab8c9704e2368a37cc6b526ed1a7e0018d6f061a33e226ad8a5288507c63798bfe80cb32840328c770592000c71381f100fe09020f8cc7703e231a46b9432780de0eb4bbb41f198ee07c426a8327199a57a43f984a30e2a3bc466644d598ee01947138d4f2112174c2ec87870f0220142ca869f11ba1c2c94d84d51b1a38446f89483268a4e4c667829d067a51fc68e44d589aa17642e9859500061a7c46f88dd24aa1c2c37c8d631afa518c9958c9b1982343c02380690326026237cd29b11861be46c18cc71a26064c9e646f9800615dc9a092b500b60eb46a9977728c6325226ac2c9192501966a780030f02088c91b806518de322463c81c50cba1a1422683270f0e4be46438c7f11be2374390857711fa22043ae8759081a1be426a94b680cb48dc0328d4f0f02000c6918d4b1a6634ec32e9351266a57aa642c685064131de6948d4f03e236846cd843b0f0237346fb8c85046a31da642c68900060f0c257805f094e00dc2568e111bce37446348e0d190a07fc9958cc7053a344c03882e724ba4b62642c83724aa4a6438782612c02382a63bc79d18fe128c2548c7918ee31a4642870f190619d4b1f4df78d121ac446f88dd24aa1c2c6fb823518d937de01b8da501020a749294dcd843a34926d0c0031a45366e3c388049943389c69f4c9380060902402c0030cba19646b6469fa8e61ac43428d8c83e307c46cd8d4f0ba6172c3cc843b100913c62e585d9277107c671381f11bf61a7c2784c7d800631f46498d6898fb09b41358ca08d3f0b24288879d0cea1b8a288c00307aa0f0c14883231b1107c67138d3f1bfa0b246a78e291b9a000c7ea879d0a2231f4256869f04c21b9c0f884e11c06511490488df2c861e04702469f895a000c7ea80450f3a331404084e110621b8408b86731c064d246fb45118a221e741e592e70d3e18fcae191db0dc24e2413084e11b423312288c00307aa17741e185cb0a211a7e716869f0036) (q (ReplayFast.packedGroup 6 0x73c20d836f0ed60c7c4d14d6b86da07e60fc836e9aa707346a5898501b23bec6588cb32502208440a8d53132210548eb83f507e225544c4830d23dd354e21197931aa535a604b97589acb390c6b1c1811cb935861bb80210056074c35e87712ffa0b9c0b5960a9abf09bc7ed826b200d09be138826f1f9d355e326863f0dc5354e1738efe9a97352c138864d0c7e354c3718f0c9aa70084b554d4b8042073401380db1df5347620a83f523ad346e49580b512590d5e17583569a2f02e405b8aea9a27007400980ce9a1f58740df464b8c964964b984d0b85e20e2c19a4d07a9421d2a681c5ef1081193e327920e99f312042914cf781ee10c2679c7c5192533c62f29644900320040774ced8b52184a671c3a91bd933762d48c9e999f0f8ca87842c8fc317943f095229913567c64494d8999b0e940cc4cc78c121f2420c87be92bb0f844ae854e917b20548c488bc9983040c40a91ee996f15b4afa8568995f0b5cb904cada2f6453a650c40707ba17dcbc64c9d880a326ebab81be992f17f4a4f47518ea23bda64ac815231247bc8dc87a2992717f4aaf4c89914e208a643c03700be58949cb48fda8861c8441588fd0eb931fe304870898fb0d2c1a3909281273e8c1a48f94811b024c046802e98f3196c02f94751a19038e03980e298ef027c027801a98e319041c682f10c8618dc1084c6f85ae5a74ad14bef8ed657ea5edc07524912f5e28992f31fa92ef640583af2c692d362f28612962b0f441e1800306621d2a508c607273d282e30385391b61279e8d4949c91cb0224472964281431b0c05084de8037006c8c749c980365b7a4e3c01b2e1d247e00d969891eb006cb47474180361d02468c01b2f85233e00d9682918b006cbfa485b8036216a422c01b27dd20b600d9732900b006cb17476580364d5237ec01b23a11bee00d94fa8423006c10846f980361d92368c01b24451a9e00d92248d3f006c95e469980364aba329c01b0ca500be00d802e8d2f1a2402f865d006e1a5c9cb869901120deca1594728d33197499346978d121974954459da48e190426f454d8c161da43dd451180de4ea2278c38d24ed0a1e1438e59093a395a143c4ab094a4092134c5e91bb5082e2f7987083eb013423b406585c61f3202dc287246e016a030c03700ba022202dc01b0a221a5c2788287039e0184356806500061e742ee879b0ba6172c2ec820b1ac21a1c13481f50a9a1a9c32988cf0caa230c97c88dd25364e4caf984891a0631bc02d836b27c5153600d85d90bba000c2e985cb1ac209a40e7879d0f361e642ca8c4f0f2619e495786531ad6081c37e41f5850e144410585d90bba000c2e985cb1ac209a403280610d2e13c435683c307a207d43a6859517de61a43c941f580360a1c288820b0bb2177400185d30b96358413480610d0e1134032869709e2073c0fa879d0f360f0c3cc83d11ade1a9c32988cf0caa19d419992f91ad2271c5f98bef11ba165c3b8814704262f5cbc5840d16a2247c36882ef11a909a600185750aee15e46b783831a05082e00d806500c20a1c34b84f1039e000c3ce879b0786174c3cc83d10bb219741348679276a194c19886810d4e1ac42ca88df24aa15345f98bef03be082c0208bd70eaa33e22a6c01b00c21974032828709e21e6c3ce81cf0d2e09a433c86530d021ac4470924b11ba4a6c46f925500060f441e193b506621d2c2a285d90ba61a9c2ca87330a221e642a6859d268215dc0008c4f0b6a020410385e930ce2ef458a890a8b3b36bc1868cec8a9b1a7c6e042698036018403282870d2e073c356879d0f3609a433a88c50ca509a603280610cba0a1c28884f10d5a09a46db8deb1c461a1c97c830f11be237492a929b0f26077c9c980011a2e12242ba838284d30194030865d050e144434b84f10a9a09a4461868725f2015c46e88e325360dd49c98d2b061e579c68d8c8700ee282a2a6c00307a20f0c032833300c2197414384f10dae076c5a892551b12237c2ce92f90df5144634b84f1050e018403280030bba174c2e585d91aca36cc32e854d1bce4be446f9255251a33c49da8e0f0a22510c0ed8037007a31fc64e821f0646367c1368e0a8d2f13c4143806100ca1a5c6e892370006359432e879b1bce507c97c82ff0a22237c904925511a251143af85450e9619cc36c8e0a8d2f13c4143806100ca353c2a68da11a5e34ac32e81510d2e1be46ff8def0d32011432e879b2412495446894450ebe077c2a282ff0e9619cc36c8dea8df319743cd8c79190e507c97c82ff11be482492a88d1288a1d7c2a2874b0ce61b6c64146978d2e34ca34cc8df2bd61de46f84697a836054432e879b0d0e507c97c82ff11be2374904929b11a24e4c2a2869719ee1d2c10f86730d311a5e67f859f81ee063c0248d9c8a9b48dc14344f1850e01842788061050e153491b86ad1bce167c778870f0e2a38342ce8d9e8a9b12bc251923718f2378caf48deb0df6167438a8d9689e348dc666428780c21ab40328003050e090a1c0c3792fd90c86a4c8596850f01840328d4f0f320a1c6d0865d0a9a289c69d8779070236346bb8ce10d0a4a340c38321105e4954a098d792496237c211804d0cf21ac43e6847b094618342a28d7d09e216da1c0cd2b0a9a289c6d08d3b19b61a2432e928d030e0c34190882f24aa48ec46f838128e6) (ReplayFast.packedGroup 6 0x45ec4e287ad14a927161ee89c493af05d4015802102d6073c0e989c313ae27841f18d1913065da44d389bf06ee4baa673c41f2595338604c824099bf0e5c66cc6bd0f2532a62038ca899af10146544cd5883e1c1a654d52322ce387263ac30f2dd131ae2fc861c962b24c4c11892a945f0434087895a85a30b4477f4a2385ba5caa4c9c5250c39262e4de903920ba15fc7bf494b82c615ca461c5ed084f134ca2643c9904e248ca7742a384d6352a14fc8db053e24c44c9802b004205a40a48f76853f0a7c4c99022853f0a7c4c9802b0032236c09d83c903a2074c15183d9084e042c7a247dd87ce5e32213c42712fe0bac3ee91ed12e11f76a83897507fe0bac323863f003214e43ee918d0ade4e042e28479118612d42889798918716542cb874d028e54123eec5390c8e008401587790f0a5e643ee85110ad6171465447dd804200ac3ee42a38c7e19442ec87990ba633a4461805b02162c543bc897f1b665e44a83818512ea31d425b8594853f264c015801911b604ec1e481cd12560a8c49b8401053e475c6748d5b11860c542fb8dc513161e14492c2c92ff90a7e1518993053e109c4a78937080224ac1f381cf2baa343c438916f2ed9109e0e7802100561ed40b48f771fce0d44810429f854624dc200892b07ce0bac4c9802b0032236c09d81cf004224944a7841f02d224bc51189470612252c0aa9665084e2084401829f1f2d0c2630583089447073c08a93071eb63cec4a583510ed23d82492c2a3126e24ac4c981cf08020f9c4928d0f3026425a151c92b132600ac00c88db027600845118417083205a4497894f145e0f9c17581cf039a3d8c84b90871f560c541a882a3234928be20c894f082e24bc326864725921bd480e4a238056006446d813b079218fc32891d70bb2172c2e988c3162a016cbeb938f12861b546db4993805600840b4899293fb27f41bd8379126d27f6498837d1385264e015801911b604ec1e481cf03a2074c4c989fd07b228bc5118930945f00ac00c813b1e720dec1bc8937082e0d1c6b649fd99c20d1c66b499391b6073c0e68993068e0d2c0bc893106220c3483e907f0ef242024c9c8db039e07344c98f8d061a24c40c38f9c9327236c0e6899306f60de4188830d125624dc7c88f930ef61de4bfe953b05ca24bc4fe8d4a9327236c49881871efd0f2600c80210056068446d813b079205a44c98a2f19fa24c2517c02b00420f240b481cf039a28bc6ba8d591a12339c1a883151b7e36ec3bc8dc2945f073c0e68a2f061a34041a38d50945f337c1a38cd4932700ac1e480190342236c09d893312be26fc0858cd887930f2407348db803200ac0e981cd06660cc43a4813c8ff70b8c4f241fb8a4a1892073c1cf004200ac0e98d6a807719740fd9472800b073c00c802103a607340138005072e28bc399803b13260dbc1b680e70666271c19b83f1019a063c7618d61013107ee10088df0002502a073c3971326236c01d807f000a26240e781d306da051c07381fb2f4a06f2073c1d3134e092c20782cd01ce5dac3fd499391b600ec03f8a2f0e660e5c00281cd082a107420d984b138627844d3898905ae5e9415448db8042009c06d839703a6073c517899311b6106c1b781470ed607440e7841b057a0b8c1cb81d3063e268c50e89ff880a31ac6d348db839a236a4c9c397039e074c51781cd25d6236e06c8f01061e3bea01dca2f072e00140e681cf047a0b2412181d3067a1af401d82e7053a106cb05836f27061d343b58d2313fe264c46d8e531fde12947f54993a02e404c2528e5491b7073446d8e591fa640e40c498a891b718fc0e69345106e495446d8fd71326397246dc287094a236c72d4d23839e073475e8ebf1d863b247178ec503123caa01dc1cf0032074c0e68027067a10541b7836d0efe4e0ca6183f5019a3af475f8ec31d9238bc762830f031200ea517c397039e073451784150836348c1cb8d47145e105420d81cf1aa60dcc3bd8d249aa7354c00c8021013205d419e8005072e28bc20d83bb0c8e07340c78163092e35b46b78ec31d6a3b1475e830d007535be00c8027019a50040684d6d81b2073c77e4d53945e105420d83970d7a349617397fc9a470b9c11e4c8f839a3bea517cd47072e00140e7801903a2074c013833d06de0db451780cd1922323c1ec8ec3039a3af400c877b1d925e647658d1d1d6a0cb40c793009a3b0c34946818724e128be0e7839703a60db41b78005067a1dac3bd97fd2f320b246918d1d00fe073c0e9836d028e03c43fd917b229e206450e49ff945e456c4ff4d23839e006401081cd004e172c1e18d231a4a34fc21896a10cba1a240c784e10132126c10091f3227a12dc6974d47872e001400c81d10042074c0e680271d9e351c80f8d491fbe033468e89c71aa6402c6b683d9035e3d4c186898905ae270a6b6c41b01b23c426a9c02700320e5c01080051d9e03344e38d491a3a407c17381cd1fbe35246a3864d0c7e07440e9841b07b21b8c0d7906b1ea60c3436b89889a972624496810b12a934760d08d1c897b036477f40fb880a03ea002c397000907ee16492ca800b352c00280d91e0100160e68d4b1fa2073c7f3864d0c7e074c19e829d0836582c1b78005106e49540ee86e3203500169a281fd03f6404c34480052706406425e8e549a97352c6a9837703a6))) (q (ReplayFast.packedGroup 6 0x3e8a153c445082e105420c83ff054e1c9c4f089a313f226ec1f4824b05d6200c41094d32506253a393c2a7088a5d94a698415082e26a4010802b02d20c5c497470d8b66620a153c445082e106415389a32eca2612153c64d0c7e1b8c323844525920a9c20b84190e1a27844d386d721a51c362228417082a10641ff870d07da27e44dd82eb1452092c486470d8c9a18fc3718647088a4b2420b84150e1a1b5c86989a88e1b551451442a7835a111420b84150832267452e89f5136e0a9c4ec4445875211141e1843c8c4f0e6cbfe444587521112311c0190056065409d4445887a0f6c1f883f50c4626242228955039a1f2c4ce85f71ab26162311c6d701aa475c1fa83f10752006401397fd019a1934add81cd1d9a406c2228fdb1abe1e144c4830f20d510ce0e881d307e66044c0283d8861b073c00c8021039a1e241d68ce0853f24c408a892a83f30e4c0b441ad81ce06b414f839303f10a7e2198019004e039c14f83f5019a00ac0d6813b004207340b48623086e4c0c4988d1b1d7a3ad41868ec28c47189c073429f81ce1f2c0d68019004200aca618623027605a41d49303053d188e07387cb0c4a530c21981ad0c8e00640e88021005619440e98027034217f4a4386231926527cb5085050ba61ddc0b781fb07b2036c90d98150132105c4a182871f0a4f1c49e443381ce1f2c0d681d1004200ac0e983f329861c9c0d085fd293e188c0b785d30c120f64010864724361934a53870d01b219443bb9159039e354ca6884330936250c7fa90591f0a40fc479901c9287389445bc9bd1e111c9e07387cb07e607440e686250e4e0b94c08850705211c9e326863f03a20734b8f86e105311a46085897086bf0084015816a850f0a1c34840e785a21f140d6863f0032335407392d506be3544393930f0a4a33f4680847c86bf0b440d680e70f8a3354323863f0032008423d92471a021c9c6a840e785a21f146a881ad05a21f1466a835f0c8e0064010802b080a1c9c07385fb261e14949238d0102822c54218915907b6001416e8a4d0859039e30381ad0c9a0064010802b004e033c06892c30bfa0fec2188141296614e43c387790b3248c407383cb292d1c9e67489d686bf0b443e298150042009c06d81cf03a20d7c3939157273a0b9c1dd82c68e4f008401380db116e3c1c0d6802b003204ec16887c50042186c58a85250ade56f43c3816b260624c44958727128522de0d6802b003204ec010802701b60b443e280991e0e2c542b787870f0a5e621afc021004e036c16887c5035a193431f8019039a3c1c30c835f1aa60a5458a86e130a64c2c04c435f839e008401380db05a21f14c0a82c106bd0b460e781d10042009c4a986230c12036cc0a82d122ae4e741dd82c705ce0d7e4d78d4685a30b4431289530c4618242e985cf0bfa527c0d08647003219440e98027136203446a983fb04fe22dca2892d10f2e1e341af8776916f254c00c80270c46173c2e9860905a226c406882610c4a14a424d85450042036c64788b71e0526c60558625302a008401380db0342073c0e881d322b2141490f81af000a0f641ff842105820b24b9542d192a6188c3049815004217f401380db035a18fc0e7801903a200ac328874b0282241c21883bb07f60b1c06882e70c4a351c010802701b6141478482d1135a26c2311c5fd293e06840d6801900561944a4e86230282241c2a1843107860fec650cf730bc1254e0d689531942335649889372daa253a650c953035a189458a949d302a00842fc802b003204ec2e7856b2a8e05ac4f3863f26061e2465084790a065b42650d8150c9a18fc0fd86e12da12c5601581ad003204ec31f86510e962c546508cd508fa149423d4ca1940e32844e9495392a6189266aca2f14312c560d68b15128d254e010802701b6623c4a947bb8c9a191c3dd49538c12527431f86510e961e6432686470032074401081d3039a009c37080cf08fa14a4a9b85cd2ca21af43c687692436132c11a829507fa0f6420f8d472f263c3416889528f771efc66a87ba98eb3f8c811830d18e935862bb90449ab320548c497f92fe23f420d6c1ad1ab2356e1f1840523753566b8581ac9aa7193431f915907f61b84c084d23839e0734002900f1ff63f947e787850efe402caf1900c935f5e4c25e495392a626ba683c1cf03a64bfa0d6cd0713860eb469181ad0bf654dc6a8d179143906b6326863f039a1b8450186d5035a17f41fd95372f16604450e89ab0592535a0d6c9610bee0fa4326863f0032073401386e11406033c05b81ad1dbd351e4d582d50979348e4e183e90c9a18fc37189910dae348c2fe953722d22872691c9910032009c4b080cd016a3b32683c3ad0c8e18fc32887cb24ce52fc69182390f2e1e543a58d072a8e182400287769a4b1b5c4aa4d23875a1f2ca5f8021005606740cf8d23293e00140b94d23803200ac2fc85fd02852936438887322de462452695231a4529364f895431499348eb5f89e088a717e4a9b41f9839e008401581d3082a07e4229429f853e24ca68cd189102a0fa468c47278c9a18fc00c802709c21b5405b80cf0dc23b7c75b83110e4d3466bfc97f1210d34260e78019004207349b697fc88a7073c0e98452994325c46508a4c9a03181c010802b29c662845084cfd8c8e00849374ce987ba0dfc202842b10e2) (q (ReplayFast.packedGroup 6 0xac00c814330460ce42f58947088b10143ee4339b046073c1d683392ff20de441088c913e2252c5218c9f0b4e453cb6b8a2486730f84aea83e1039a3564439426b81ce05444ec9823148d039e0a8842301ce09ac39188db07ee0eec19c81cd088a0b1439f89a305ba249239fd65902a1111621180e70f8a1114202873e8f7f1ccc49e426b884609aa3ddd1b505b256a2391c3390846039c1d281510846039c3038723080a108c2ac83bb07ee111439fc1cd124a1cfa391c7c50ed21eea2e6c7c50589115e1fb855886bf1014c3a433986be18240a88423003200ac0e981cd01ce1f14aa584570f7e173439183770efa527409e833907ee10142fb83e1126624aa391c15106be1f1430485cd080a17dc391492bb0ea24b2391c42301ce236c1fb801900560734479949d027a566419b45cd86be1f14304815108ae108c073802b0042552c0b987990b9a0fdc479842301ce0fdc1d281cf033a0664196879704723fec7ba8fe5068e1c8a2e6d1d70b9a319a22bc42301ce0eec22b83a50ab1115e1dd842301ce1f1430480190056074c0e688db08ae1df419c949d0279115e3e286090f750db61c496c886bf0db421180e706be0ddc22b88db07ee0eec0a881cd124a11160e781d105921114c0a82be924b17dcbd097210e6621cc660833686db108c073835f06ee115c46d83bb039e008401581d3129e0df41b689f888af0d7c1bb842301ce054422b84050e7f17dcc3a873f0ab1115e0a8835f06ee108c07380210056115c0b98199020647bca8f88128ab3074c0e6833319720cc222bc4070bee0f840e781d32c46115c1dd874d2ddd115e0e781d3039a15621afc15108ae0d7a39fc3f71345115e1f0840508ae1cfc40dc1471a1d115e21180e7074a115a39fc1cd0846039c1d283e1039e4d5cc25873312a515661b9836f028e0eec0df83311042040cbf144578c8e19443bb9021202e108c0738021039a115c52a85772436404a1afc42301ce191c0e78021005619440e9835f0eee0e3446d83bb06db05ac1b64457880e0f842fb855886bf108c07383a30056008421180e706be05bc0a883e1039a236c1fb845713e629542fb84010ab3254ca6e895c88af115c4fc96c3129d115e20383e1085621c48b794a3131a1b5c45d435f839e0e341af837288530df4b4a415182a224ac0e782dd085225e464688d310f2115c217972112be0dfc4bf8ca712b510a60a8842905ba24ac1f184230c9a18fc0e780e711b60fdc3718d2522be25fc65387c512be0df4876442985ba108c1bb842f10ee2264646897904d70e8c073415182a2257c1358423039a5cc4073897907c60b74200895b06f210a41fec87711323232165c0e70f9909ae4b885ef02a2257c20081d3039a09ac399873d12b60e9419983f730ea2552135c9710bde0f8c3d1891704cf21e46ad415187c6108c0e781cd0732252c4ba840504d625e407382672e6205444b8426b839e0e644a58975080a0f8c2f4826b028e5d2416585a712cd09ae2f481cf03a60db497583bb12b209acb1086cd0ff10b2e20281bf22f621c421686bd124909ae0e781d306da4bac1b9841d12b21d344bf915b05920b2cc08895484cf073c1cc894b12ea074c0e680e707ee329cb988331066625fc4b881030e6617bc29987a3121624448bd916f114e1eac2ac857b0385054620285ef07c605444bc85a105ba49320a8c1cf0732108c0738ca712fe0544485916f0f561d34683956512b1054669287f881270a9c31f81cf003200840e981cd004e099c0ba83ad2ffa5dcc35e88f304d60bfcb98847b07fa271cc258337031e0db439180930efe627c005908521ae42f40a890ce8e47006401380cd12be5c944c643fd839e07343c2877b212a421485d90d9217a0d24334804528790a8e3c2900e84d70a9c13383ad2ffa23cc6914267839e0064010802b039a009c1358d09019a0e8c09d82a3053e1e043c582670482026424d83fd1ea63d347a08f551d6a199c92d944a87fb0b5c6a542a38056006409d81cd1fc6403c7ab82a31da5099e133900a853f1e143c397fc84cf09ac153802b003204ec7a1829f0a8a352c69381cd1f9e34a44988667062a35744ad882f11f21cfc6ab872307fa401c6af91d704ce4a541ff881a935f3f3c805900d20063d0c33387210aa20c54ba28d5c84df357c1378ecc84d709ac1d18d0884d7073c00c8021005607341358d09135e403c7f2900b1f9e1e043c58667201a090480280990936590c46f88dd1b021c2c7fe932b2b9a3dd441a8ffe84df09bc75e826d1d81243617591ec861b073c0e9841d301d09ae153826b2ffa1e143bd900f20461114683872684d718fc328874b0a8a00640e680270f0e1df43c4830d121a0344135490d8936006401581cd08d226bc48690d9217a421486886691b3a57b24d7c2a711e509ae9b085671fc63b4c834900f20be40d41359414934f17a4b9d4953af3a10aa4a1ce991f9205dc7b4493d82065952499d5d510e221cc8bd88152f024a0c4f8493187ba0f7c4c4490d9eba433c86890d9190a42f2348c5af16990a7e348829f128d1a46517869113a523ce16e82db13211c9e4fe89bf13ca0dfc499462787da39c2222c445130a0b644d54445859e0b4c4c842a783a6073422283bb054e0e7c19991550c4d024e39388f301263e7a479c35118fa4242393d0b918fa) (ReplayFast.packedGroup 6 0x1c4c82888c328c620ac41887152536045c83692b52bd240cc1a78d9509ce1394a6f853328ed037606e90669187419c04e80dd8946417204eced10cba1a5403388c31cca00dc511870b1b4a3c4c14e809f01ba01c47c48aad013a0222511c0370cba20ac16d9298918719749e98887a86a3c4a33bc6771eaa506c82e46778d2a019c2cf8837110e4e5c33b92b48a6f410c11d8f890cd240844608347106e14dc90492550afa3654a228a372866230a50ec70f20e5281e9c98f8893fb196c11a822b043e40847f08ff72e7e506ca388f891eaa167c46f49f9830a05fc7aa8c771f1127ce2f984d30b8527c636a842680171e44005879682df005c009816e93db0fb416c95a90f4927961e9920719b91a668f186989367182c4d949e187c221c4439917b102a453c0bd81a893a7375476d48d1871a23424e8c41719c50c9e25d832693931f1c51649c386f6541a4d9c163306d0c363b5830c935317e4a97494b8732252a4b8c3f32f7d257e20a8e1892b30e344e849558cd2626a4a7c3e1241d078618a81e089ff1f145f740a189fe028249bc3c31b1111860e78460925f1b74b3f492789764eaa475c3e525810936138824c8767071ca9342e987660ba2108c41b042123961f397f091a3106c46848bbaeaa5b62450c3f913910f3e1e79770905b0e344164865874a2192445c3a11841207e0558717880a288a315c3df2309148609587b2858b10643e382c4891314f42b542ab880616fc29082ab11420ec4b3441e99466184a067c489019e07a4326863f05920fccc0881d1039a0a4431587168f7307440e9879908320f6238bc2c903a207341f98291015660443668c7305aa25620f4c971019f122416e80cf03d207440e682c90e2e60448b083fb12c20d542fb88c9035a185450a47178d9a193431f81cf03a2073416486e10f6a0a441dd83fb057e2584376835511d61c5c35683ad2ff91ed605580cb18e625820f4c7b50911033e16e84890032074401581cd004e0b240f481a70f6a24dc1aa88c90f72207448b961f234a1b34399829522c2033c4e1813b3046281c2ff81ad231a285466e8a0c8f7317dc0e881cd252a52e405591c313851ed60e78e1512fe1e64c0a41e98912193432381cf0f6a38540f4897e8f6b0b74244864d0c7e07440e682c912c20fecc0882910c57032c3704623adea21ca2acc41f07b1122616482a713a509b614e864d0c8e076e38386f720e903660e78ff9091241ec06c814706a215641cb837281b33e2c06c902306ba008401587b881b3122483d803b0dda03640e78ff90d1e07347f183ff06ee0d240fe88371072495445f8559083626ac4dd881904da45ec2ba894b10e21d7449797a71c3a18ac0ed4559891241ec01d86ed01b226a42ac89e4891300ec37680d9039e3fe434786470ca21ed419e87770c46122478b462380761bb406c864d0c7e627c31190692da2253c389966d0dc51ed601d86ed01b21ed44aa894e8f6b09b43da877113511ed601d81cf1ff21a3c14e841f0836156483d84891f16188c1a3917313f1188e01d86ed07fe0eec326863f313e41a4b68870f0dc25a3445d8150891315d42c9905f208a019ca41883b1116122400584a320d115661f181cf1ff20ffc2ac834906a2343a2acc41b00761bcc4fc426d839e00ec37680d91ff2191c010802b0ca209b420d81730eee3e2c83d835113e615ec82f426d87c600ec0e786ed01b23fe434781cd1fc626ec4d986ef04da0b748ad426d924e073c3a687550e9e26a49c2839706e6198c33381470f42207c40c40d9883e10742a689a9004200ac0b98949136500ee136907504da00ec20b80d91e1d00ee13681cf1fea0eec010802b0076107c20e87b520e61564311834906a240747c287b9875a05a2311c26d07fe27944d482d307c610b48048873231255744f6915905cd156613683bb00761ed4839841d083e07347ee81cf1fea0ffc311901d069227944af89a901ce156416989f5124a1cfa311c78b0f0e418c8389059074607347ee81cf1fea0064015873f062a3d44311813b1cc605d402f8037095e239201dc7cd035a00ec07389610746156201dc1ad0bfa10c41d182ff039a3f740e78ff503a6407419987850ef2418c82c9073069200ec24d84a9276a40ba136c26d0f7260524ebc64d0c8e106496342b7874606b2136c2b7039a0eec326863f03a209b414898110dc2141c829426d839a3f8c807864d0c7e1b8c153906f04da274e0498990856f193432382b70e0d26fe4b089c3003200acb628936886710cc15349b7880a4dfcb3249678bd6259c200926a93631fa4940497f882e0b84219497987ba0f024bac2d5126525c616e82d51355259e4af80b51319257640a88c90be9256e1f3920e92ab106c4f249538c121f024a7c9ab0dea28724a3c71b143924f627589aa9267472c940493187c210b4438887322f620540d585eb250226da496c9590dea25fa495c5a12e9124961f785e92dba0c54a74473f8e7e270a46dc2c924d518d639d87370c69206e1f0840506ee10ac439881523125fc41bb8405039e008401581cd1fc63f347eb87811fc2206c0b98f7106a215ec4f9481b87c210ac43988bd0b8a206c99847dd880a343a39fc0e702a22764223ca452e12231a19cc5a7193d09ae0a8826b0672111c4e94723902a2324348444787c2101422391ba8673)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3f8202ec0351cca144402e4061a5f2410a01ac06120ce02247c48035208601e49304035806a018483380811fc208c481080891f12086c7fb80f720ba06240e684a51e2601c463b8ed1006651f426b87ed0aea1c2c9a2833d02e50226030906720ba02047f0823120420224821961904363fda044c03500c2419c0408fe1046201fc0a3819d20ba40840c4866f00ae12d49309449286e4ed423d801f1fee41dc2a2838505fe4bcc8ac813a810301848338081208612d4a248ff71e2628949274081813a3fdc01a806120ce41741129021010241dc04493b4813b00d4030906720ba129401b80572c2e1a547c4905128a232fc768906d0cc607741388d7b1056321c0ba870b067a520c789829d0b21022625f90508103199c01b95e7061e51a2030c03500ba126c0408ff7013a410c34380891b3241dc82e80611fc2372c46c818902fe23748108f89253601dc1b08dcf24790226828805d093600d4282850320ba3b4483680611fc235ec0ba817f06263e22030c08100c23fda040c05d060e11a404487ed0e16369414e81ff006a015c0408fe1064a4bcc8ac8143250a4de4789408181121fb43858da5053a1fbc92a81ff00ce00dc040900d04c241ec21d82e6860f02241ba88e300ba126c01a8d9920ee1964a39408980be017424d8035060e3f8432e8037011205d482884b320ba410c0bf8f8901ee20d40388f12862703dc02b84690a0a140448380d6860f07fc114900d01ca3b4401a81ff064a142483682290e2a40320ffc05d093640840ff8697201a3f8418983071da20a0c97990510a0a5184a5780d286271a2402e849b006a1fb41ba870b11c6142c9e58f8920ee03dc6cc8de522b23452183c03309360806af2905c83ff07fc16486ad00fe09120c8c1911f1107fe03082c90d5a01fc123406180c2403404e81cf042e408427290430d0e01fc02e849b0d5a07fc7c4905d099a141433d854528c107fe01a819198ee3c4a030c09d20861a1c02e849b20ba07fc81082171fc206447c4817f27264a9c0304191832200d20ffc1891b9608547f0409d9186017602e83770d5a00d49da879280bb00d49da90770cb2408402e8fe1039a51642a28229045e085c82e900d1cca3fdc25794730e262384839924b01ca3c4c768938918ee27e44de85b880bb40840ff8ff70446399401b821d201a027401a905d03223e2402e817f01ca109443e41ffa042027401a93b520ee19643448067201a08d4732803700be4174a39820111be237447192550e160dd404081df03fe022418383130812092c0bf93fa813b02747fb8067201a08d473284af20b902761118e65094e28ba01ac035201a14648108677013a419c01a900d0a3240842de905d0aba39942578f550cba28749cc8ff6943b00d48068519043a40822dec689043a3fda28cc5bd20860274833905d0aba39942578035201a3d5428c8fe10d2e503468e8ff70d060cf483982b52425146604e906720ba157473285bd208612bc01a900d1eaa08547fb86890a320dd4471933920da58e482845bd9eaa41742ae8e65013a419c2578035201a11fc34385bd2042067c338940d0fda3f84385929b2be615d44de82151fee4dd49a245bd813a419c7aa905d0aba399401a900d0b7a19de1148fe08b7b06146e5455da0ba15747f085bd006a403404e90671eaa087c11a8ff7281e408232bd2371fed16f604e90670946410c82895e9124e2874836455d806a038e115900c806b00d4071851189824142071c51120860274833905d006a038c7f081cd1e263d54a2c92590bfe15742b6822f2042061c10c8ff70e2641cc32b92f30f2a037c2a284a3053a1f5c46294830f9a20e430685bc8caf49e4a2c455d81c63f84a2c809d006a157411787928a23144401acf13013a00d4821906720a219dc51940359cca414432b8f55006a0274833962720b9195e04e906701c63f8438990730cfa195cb20906c946712cc98b40e39e2602745198e6500ce3fdc83380e50e263b44839809f01c528ce8338a232bd24142517d2372085288e38a906c8a23027483385110cef1a8433b409d9e263d5404e807100d201d40398f891cca410c7fb80351445027682e9261208602747f082331cca086c7fb8f55030a00d402f961709ae12947c4857501121fb4385948329024d12516c7490f2102767aa809d1fee0884806905128a23b4407282271cc9027629b8067201a08e4732804120a251447688a2d013a017c0448d7b0fda41b49a18015197d28b60c2905c944b019c80682391cca00dc03880751f12410c511d61720b90d3e079940880cf4144789834f1cca019c8219439124e419c33bc71320e50d3e1a7867720cd139e82184e71e250d3e03390430e2a0d3c389906d053a4d2c83948c38966414243eced1064641b233bcf1300ce14de82184e7a87241421a7cda50e16288a06ec4ab20b9019e1a780671cca0276252905c80cf0d3c0339033093a4172033d051013a1a5403395e928a241b476881dd01ba20aa1a7c09d0d2a019c1a78e6520a2139c81995e928a241b476881dd10561c2c16a81fe89cf02741a78e6508fe14dc33b823b20410d3e828834f09cb0394768434f806e0274a2890330cd20d3c415887d121e4a64a22906d04c24df21a7c69500ce037638581ff053a037c789409da0ce03741a78e6501ca02721a7d06701ba) (ReplayFast.packedGroup 6 0x31ca032c065013a258403281ad056e115c0104065800a073403280e3142a17acb2c89910c2a0d5446440e3800a073c0e683ad047e074c04982dd1f9e3fec151900b282e0c3c39f40dd85b2033a06cc00503a207349b382a6819b1bdc155946c813b06b4abf80e681130f744db406582a22582030c3e30bd2009e36b918a8043039c044400580c20014010802700ca1f340d680e712c2019e1d1845680cb001416f8027000a0184032830d02a217dc07383e3059207440e68405199e10b449886cd10e602ac14c83f70e7e09ac40d8d5880cb018432686470c7e1944032876118c9019637b89aa804f0014030864d0c8e18fc32881a107f64564370967314061b546a191d707fe009c20f87611e19009e1648946804300140308021004e039c326864705be076c4d54027817a009c16f893c804f07347f18d4f1a9a073c7fc82c90c8e18fc32881d302a209b406c91d704fe247c1448ed30e7e41bc0ee8c75124a20ac1bb84010e1610bc0fe88750d121a3ca72402180c200140d083fb04da0364b8d400580c20b9c0338065000a0a7400c81d10042009c16880d91a9e23d2040c41f12a5001603280610c7e1934371808107c6001483786d701390206b2b899080cb019c0d0806105ce18fc32686e3059202040328799083e0c348eb83db019a264450a87fb0dae17a4514918b12161bb48bd93a32cca2832066c7990342107c8eb83db061a027436b80cd080258d44fa40cd8dae1e640d0841f23ae07440138021003223d416483db039a3f6c2168ccf10e617a48c489d90f4223ac18a82651e9e06bc766409d933a26342f484010781020603382c9003200840138081013a06b43e283a3138e52bc4d18733132a101c2f794e8813b020403386d707c600640108027035a0e8c1fc89c7273a1ccc05587a12f9a245c1da88792f4d0206033806105920064010802713221b5c3e281ad07460fe44e3939d0e6602acbe683b5128d019e03082e70592006401380cd00ce0204073899112c21b5c05a91b51226212447383b50f8a251a040c065061a0204044c9912cb22582040c3e302a217dcb2c899d131a100446d4067859202041f180e700cd020631f864d0dc626444b086d7016a3bba033c63f0c9a1b8c05e800520de3b4c36b8d2512ce2642030c06107e60fd41f88439086e18fc32686e3039a41bc36b8d2518ea2622030c2e300c21934323863f0ca21d846588cb323ad0186328863f0c9a191c20b87610832275c21a82e50dc601844dd95751309018679b8f350dea1b5c4d1405f8dea3cda02ec18102fa3972025c6d12461010e30086a7231900e6122804b047d00d61b4836507b1006e00d9067006a40cc01c84a920b900e6021805d006a006c265803880bb0174806801b20ce017c3419073267a3c4a02fc0352066006c833865b2552417400d90670086399402e900d1e2601d402f80611da251f40c49021043a3fdca3d8da480c3017480680431cca006c833945725c21ba47fb405f806a40cc00d95f920cd017600d90670e2641cc511801b006a010c01c84cb00ba3fdc9a582bb1e25017601a90330036419c32d94730086399401a90330036419c82e80671fc2073402f88e306ea34340728f1313f23b42021c01b20ce00d4819805d1fee4174a38803920a212ec821801b20ce01747fb8689006a40cc46e8043110e00fc768405d8072006c833805d0d0e410c25d905080bb017480680352066006c833865b01021c4c8399051124e0184021c0352066006c833865b11be4824232854511ba4a6c01c84bb20ba410c35b8043272641dc7aa8f89031e167c07b88331fc1020601a9033008a08647f040398112414400d9067006a40cc0408e650072237c90495d72c79022601a90330036419c32d92f90d62410c00d90670d12195a040c01b20ce0224821868701023fdc01a903320ba08641118fe12042506c71b8f5511be23742cf929b140d022632b8081810241b400d9067006a40cc828852909c2141c768803f2c7a482446f947120b902060408fe10036419c38a80e280bb00d4819801b00ba419a040c01b20ce019c8068035206601764fe905c8037006c732808901023fda00dc05d01123fdc01a90330072027400d883b06ea080200dc0891fee00d4819803900360374441401b89ce02247fb8035206600e400d888d01bb1fd4100401b81123fdc9a2833f29060a7446080dd1fc24ad400d906d27ca1bdc839401b80be00d48198039038e198423384630a6617b4269801b10d61fbc3f195e50b09006e2698f89039a00d4819844b0a66117c2f6886b0fc616140218f55032201543e9809b00363c4a06ec0891fee00d481980390cd2027406e87ef0fda482492a870b253651146ca875f03be17b4180830b20a23c4ca1c904329064d1495a824b068614cc269931c83ff21b439241918a6a1f3ca1840dd81123fdc01a9033013a00e4100409d806a03748194089806a40cc1138e6501ba02247aa821b1fc2089c73282252042088480681cf01ca3b440c887ef24aa0274828419194b2064204ec0352066086c7f08221201a089c73280e51da200e4487875f20da0984bef4089806a40cc1138e65044a408410d8fe1196a20c41ba8f130a6e1284338405da0421e2c83d4035806a399402e90670112089c7fb408980ba419c01a8e65010308e4119900d00ce)) (q (ReplayFast.packedGroup 6 0x1472168c15908a612f41a782d102962542168c00f02b2114c25e834f02aa27ec20a8147070a17c421b83911ce60ef41688370869f0e142f8834e897b0e142f8800f05a2331a229c00f070a00242d185a5146224fcabd84ff13964c1c4f4442589e6109466344378f96003a168c74d05a1003e231800f02b2287a212c6ed0e9a12f21c2c38508c6056450f845314110e160ac8437084a14644c08451089a113c2fb83848a331824a5044bd88a21134227851d2b6a1602168c451089a0b42212c159149e1f2430486210bf6109221bc159097a10dcab48a4e886f1f2cb2380091926254451885ab064a22bc4478436897b05641b4956914ad1026204814909790da61b48159882605621b4c46306d2287c1b4800f88c6112c228844f2a6e178c2fd800f14090da630383690a171f2cad043698896002428584e106d21f2c82f90352a8e001c23b9069009a12bc73343698a1600241b489688a230d4498c450b8f96181c004844b20be40d431095470c4a140423a8ff3146a19e47ab855120f10d3e228844d069d14268c4881523de1efc8d244e78c0e4cc2049c093005e11cc2b544e58af61eaa26bc05b0bc112f6bed80ee896312449248637002611e2243c479310d119e03c924688c710141a1443988ee11d4009942485a30b44a3344378896113404384b088670134037809882b31134227815929dd0da6225844f06d10d961f185f30896113c36a950886c30bc41c59562869f0b44455858286970b4444e844d089e1bcc28e4343889a113c92181c082b31bcc44f400986861494004917902b100261a185250012324c21b415982b228fa1a1c0090c490ab6379917080131f2c00487c5069e0ab41a1898106c217cc2f7896d069625ca1b0c40506c90d2e225852508d2409a1a1c2ad06960b442f9844f08a2340c2028343149e28d48ac81c1132e45ec4388cae86870ab41a582d10be60d0c20283e306c206048bf979e86c310142198d0f22f6209c1be837f10e2248c21c846308590d2e202882110e606fcbcf818102fa112c226834a855b0d3c4b18a1f08260ab416885f3140a119c50794d9104e0d82233c5250055118eab0844b08c6273c35e87130a4a11a487b4463ab7e57fc4f7443993c656fc4fd434f88a2113c2fb83ef10ce21044098871121620848f7977f29721e8c94181030e660d3c219814b02f257545049655141d10ce40c81bf080a287a1a7c103069e20644f1845913f50d3e225844d02f605dc1a5d029207212dc72e434185ba17cc36a8cce84cf1b3463142538bf6264a004c00904a6149496d800904a6003430484e108a2113c49c8a1f082653bc48e8d0305a228242fb834e84a711442278159140a251421c8433084a340c44e41598896114422785f3001f219c44894fc80130024312844b089a41142599034801b17ec9174009880a0f8c1a1849b0c1a1f1413385750b7622d4459862d0012553c228844f2312340c168955d0bee0d2a004c3e32eca1014007800d001218cc37996bf276e474c8b8891d04a605641a0880284cf1f141a1846304ce17cc2f79179069725444c08a3f0696293a231c40507c6114422785f708c6219c420881310e2247441091ef2baa06fc0818377028e15ec0cc952512a1118e202836514ad117e3e281fa84cf114422782670b85115e37693a28873591c21bc4350bee17cc4b6443588a2113c43487e508671134227851e884b1144226844f146a17cc1c2d48910d10dd636a961e86d31b54243436588a2113c2e188432a2221e449197210e221eba1b0c9232a390d5e04b819c869f0d3c4b6964714090d3e292930b08d24b6c2e7958712c50d2e095930b0b9e5f5a1a1c44b089a40e481484b3208d0cfea55886a864b1144226814b0b050c4e1a88c86861b13d49779274861717d4183d20712b50b66a5c975f06ad0b46227845110810b2e1f79634856f548c48a82ab91321a42153d01706963dfa151cee913a50a7e16f943a852f140cbaa4289a9624a52142c0a317e109fe017813b028202fc42c426da2b214ba135c3fb036d0996169915e84631f1470d421b843608c45358115157d08c6085810f164d086e5808a9d021a2fb2025c3150095084639093ea80975d140ef4005800a012a021c005008508060028c76811b001404641db800a31c2028c00500a1074e002829683a300143b941cf800a0a120e6c0051141071e0028740835b00144684191800a233a0a8c0051189039e002882c81c7001440240dd800a1bf206cc0050421033e00286f8813b0014b074093800a1b42033c0050d4d019600286fa80770014329402f800a00ba010c063268d00662a88041069d001600c803b004200140328d5311e5019600284bd000a339a01dc019004200140e981cd00760b2c1fc83a3053e0cca01dc63f0c9a001400c8d530dc6008404989910dae23cc86a402b8bfa4c3a010c0051aa60a9a00cc00500320a9c06c83f304c202acc0886cd01aa1ee40678d29086625fc01d8c731259006603380050032027400281d3053e5e3c049401980ce01940108005003200ac0e6813b01ba0a7c3e68093061a098439380cf1ff61e044d740dd800a027606e900e80cf258403280050c9a18fc0e6809d12c2001413080cf00ce26fa010c0e7035a258400281d1039a0084bf491c522c2280c36687b4813b264437186d71abe) (q (ReplayFast.packedGroup 6 0xc5c154465188160524086987e862f0c5c326d17918890c5e3e284ff181605b418b4647a2a64a52127c24f055255a41fa87cb298605b47c5814922f2309a31fc17f1f1518b6172838e8c1f25d45e840e99c8a03a2127c2a90c1e18b41274633898e1a949c3462da2f2311420f860909fe1f140b68c0b2b024e540a486ed0dfe1d3477c87eb01ba113499e8b710dbe2f9c0659422849f30dc154860f22f2311430484ff0f8a302cac092830dda093a311d4651fe646da204c2d5010e1022307cbb52eca311427f87c502da302c06f91a68be31bdc3f544458bee111222ac5f729710ed6939972117a102ce2008ba880c30b5c2f4987508aa018451486d7076a0dfc4898915109223b444c96a92d7a1c7c30b80b30cba077c34185b311f50d2e16e834a8bbf100c5e845c39192234cbfc975a8b7b481c64645bb919232322dcd65d0e322e022aec0ab25c514de8ac8a8485530aa429b8ad31886028c2028c0122fe387229bc5e928da0aa429b855d0f3217a455c885f16e2185446388c922f620549418c0b03822ef41d786cd0daa30dc8ac8b1f07a606acbbf8be7015630f48d885df25c5157666982a912ae311229bc5e928da0be21c2c3e307810be62758bb485530aa417c8385014630041f48c610a325ffca8f8b391216456462c4519971a59644e88b3885f32f3cbb2838518c10aa615485370a320b8c17c4519b082146417185e910be2b9c30a88c7119245ec40a928329722d948b18b568a6f14dc4ab8ad48a6f0aa429b87d7072617a44ab8987184d14de4ab885f171d0da648c88c885530aa42f4855d06d206841fa84eb0b0a18548ac88c711922f0c8bd91890daa39c4941929d07d22ea43998b9b22c60e1c17896e327c10da62ae85e909d62be41f78615118e23248bd881523124a0c0d494b9234a2ea408183691735147620c87c72a9913b617894e0855314742ab84ed22b2157464688c722f645bc15488190a6e1eac5e181470e9a39c46f983e9173514762ab85550bd25d9457c88090c2a1d3446388c922f6205440c85372972051c28e459f856a0dca2c2c4eb10be2d1a2aec4eb1529155e2758bd08aab5d9454a4537855214d69418ba88a3b37cc5cd451990be2a12276c85f2eca2d1a25ecdf330b6257a231c40708c50e3e20a838f1acd114637b844f849e4a02226c85d2505112e9cd8914886f1f2ca5342d3b05e1bb4a6f40cd85a6033221ac5e930e90d961788389063d0d2e1fe97208687208448e87ab10321d340a38df285a31f2ca6141af828e0c220afc67908e905663a497c080130b4400441378e921162071c76d0ec600ea004c0e30bee002409b834b14bd04de004813701c617dc0048451089a113c16287c714a621a442087e5104259944fb927b0dda1472071c00905a2038c52485ef08a2113c0ac958f13b5056600482d1014503ee0af80c681c70b4400480fb1476038c4bd860127820d9207dc2d1001225ec07d894d2c8e04deb398a1681f70b4400480e312f61ecc4cf80a313b603ec50b84bd068503ee1bf80fa81c70b44004897b02b2112c226812b0246253409b80e31e0a3c0c0d780c708d201bc51580871c6506be21b843481c706bc10080e300ea01a47bd817f1cb104de00482d112f6180409b9201142d12f6004841314be0e163e380bc826f10141688009097a28ec4bd813713b604ac4a68e1d138a21c4529917b22de4a044dc83852a3a297a1c2c5390c0206843cc87690612182c9d1859500f2178437f8701070912f600482d112f6180425e86db04d6267a25ec2d1001217cc4bd813713b604ac4a686231c39118eb5d95f6818f0304063802e88ab1b5c4f6445391922334469918911da21e4b9d871d085e1ccc4a044258bd20d7a1b8c3ad22990c961f48e7085a317a4228844f10ce11520acc159064a17a416843698e66116219fc4132b550c960ac832500121ea41b4894d06e2292419f845286e30024b2389d486d300241b4837113b60dfc1bd8a1713ee5d94aa089b886e30024051436980120da450b957d2f3d0da60048369129a591c212839d202d0da6004837114920da408784538146276a1b8d2cf0012040c1b48a49026e276c31489f7071e405a1b4c451089e17bca16844b08a217bc2ab415982b200241b4846306e2294c1628a16870b071c26d804286d300241b88a5e864b0da4209832486d305644bb898106d20b144b14369880a0c9600495ab12f505660ac800912f60c940ac80090bd225ea0acc15906d2114c1c2800914760d961b28a16870b0e1421b80090896113c71880ab08a628ec27680092c8e29242258451112222548b788a70aaa1ccc39e8a4b13b6297c22c94a313ed0e16094812b00120e14229c325086f00242f485f314751096004838594920cfc4ed436982b20da41b8c44f08a217a49f9436980120da4524833f280a276a1b4c0092c8e148450b862b133d0cfe2258451089e17bc39e833e82b300240ac894d0bd20024192894c869f0fd4c1f432588a2113c9f942d1889a113c379860f0a3905660a58325116220a40de400f80ce4d82004c34f06d20b440ac8437001e0e14004844d089e0dc4518898107ea52ec6e989fb029639cc4a8437186d21094007436985a2056421b838500120d3c2d18a31192625a2168c2d1069f0da4007815914ae13cc376838508a211342278d03113a) (ReplayFast.packedGroup 6 0x6d48ac8beb301a310433bcccb0c29198666984130a860fec0da9159038220848bd9189118e17d432fcc352a462f8a32cc5e718ad193e0b094ec8c9b14e42ff93a48c6b00bcb8987810aad183e037859a8bc7057401745df82ba046c0cc45438d3a150a2abc02f011a560a2a1c1292842214c05f802f02c2333229ac0bf01521724135445f86f62432227c0bf039910b6376844e805b0fec016440381be3c1a18bc01f00260502155c5af170d0a2637994b683b3031401741d783ae07643294287855621da0e4c72b01fa150a0a2c38d285102ce37b94de810302cc16481c90806020493382db062d020620180b3059207249338145080602cc0e482dd05920a1c58f864d07de107c27f87c5181602049ca97b90dda1bfc327882101ba30dc40a86df03ce0a22143c3ad059245649158065040a022c122819d0d7a001c03c828705ba30ba0a2c1450165100e20180b3085a0b6c5c6440388060724059842d08be0b2420b83a71ace19842f482c90a6a533c1de880b2f2e102c0a392d30bbd14d64ab82db171d117e16a82db168d10b620180b3039210b420181c90da2100c05983f30592255ca678556885b0b547048bce880702cc201842d08be0b6c5b8445f85ae2b9c2238b8c885b100c05982c9028a0b746218b1f0bd23234bcb88c71192051c8bd89192f720ef49698c0a880702cc16e80b305b60c5c0e48c430bd2185446483ad2312456461b86d51ce21e7c1f487332b362f9a18bc2dd16e1051616a82dd176903c61f381aa816702cc0a2831701e10ed62fd86190a4a135a18bc1c905c6499a127cd13257d072e3669710828b051407885fb2a6e1c2406f8e251e1d051605980f1028a072c12797650ced093e5e8824f18b5072e0e481a7083255bc1f980d30d2e1b9c3478ecc828b03c40e480b3028a072c2fd841707561f2cab7953712e254f41ed8b3b2ae62b9a0e5c0f10166051420b81c907561f2c4b8953d15ce034c34b86e729162cc20a2c0f1016605142fd87cb2a6e197a0a2c0f1039202cc0a280df0e121f2c29a4145883255a457c8b312ade0fcc18b40b381e202cc0a296b70c9905166799673083e1f149ca80810dfe037435d86ed09fe302c58f85f707de102ca5e96130382241461b882516e2117c3f28c2f0a46129c25282df219902ce0598145076a21c4201948c828b02cc5da9765188902ce30780f10c6a13fc05987c50c1254dca4e85e30bf60f8c21681cb20be53a432c887318a620540a2463581e2183c58f95370bf65fa461b460f8df203c40e4860f05ce18d2307d57f22b21bec2fe826b01565c0c30746fb976a2f9c62292d7186d1be667980f1ad6e03c22efd5af16c9100e20385de8167100c05946a787f63b522dcc0c72405167e1d382e51acd0be68ef952281e30be407886a68a330b844cc40f1839203c405e87c718c214641d5841705c2359cbff8b3881e307241d586d101e216e42f4859f0c2a231c464917b102a1be4b2e87ad171d194e1dc85548b3f17a43e386150df2231cbcb95af22f6051cbdc8b650ed649ec2cf89c88b731b44b2394050bd2185446491890df503c60e480f103921b442f48615119220542dc8b310daa194a078c6d10756591c2f48615119223348c487ff01e21bee5148b872a462d5a078c12910a602ac078807f033d1be642f8ae68da317a41d5841707e60b844b88d670f8e1b44374c91930b11b46b228b3a8d63185491397b88d4f1a9c62182f90392217c5b89159163e1b441cc86b08da317a430a88c916e21b445f397f905be3fea368c5e90c2a23248c491a50e6620548f7810316e20fdca8b86b19816102c40546a7988630dc36a8bbc8b0b20548b642f985f207242c2855708261a9c2f48e2510c51a9ebb28bce8b0b0eac20c87c7017a48442c242f985f2310a140c27d05020f6234bc697017202dc5734697970202d45984695825206622abc55718c11a3e36a86d717011a2e09380c51c611a2643882dd2e4119660e58b308c6b1c247129008839359cc0e44009801218d21d9c0090765004600480108aab002445c4537801223521dcc0090fb10c5eabc8ae683970b741f185f30daa48d466786ed07fe1f020e4c2a903922ae40e589d114e210dcb2c8a84839707241548ab9152a072c53885f70aaa2b54482983b1509093e05b8932839755a456a82d50dea113cab58ac9049614da0e4c24f062e0aa40e486590772072a33dc3f12a750ee63e5988f0772596433d43b987e625c417097ff12320e4c41083b88cf745e45c741cb8392196415487cb0396197e06f87090a6b389479b41cb8c122e0c22f8535252a204c8bd81ca8a6b2e0c05a983b168e2d942048b7887735ee461342d98daa54c20e5d2810a69072632c82a90cf617dc0e486890c1213cc6638b830dda1d340e58c192cb2102c0a482d9170245945fb41cb87de193a0e4c00907de5ffc20985b9102620743f3917b22de245c94187ab2ac24694b0f868b0d7e197c390875d11fe22040e481cb077119ee32c86772eca196433d82a88d135fa462d467b8f9619ec663833b0c122e0c06f8ef902925fa460c467b8c1e02dc62d4677afd22f0a338c5ef0e7a1e9a330c2db15cd196615491791676182427987c9198e1bb43a687eb15ce19645c1916516261134583465995f2195e06f82d505ca3c7a329cb3115ce1b9c0698c10862f)))) (q (q (ReplayFast.packedGroup 6 0x62472d46c38d86431a368c00507521f5c95b46c38d8644c438991368d871c4438a91328d731b0c370468fa4264b742cd45738efe132a29ac5c70f72532c2ca4527a51e5fca235c5390d1d0c768ac800513a207820b3c20f02ce15ca10dcaa3064a2b320f7c5d9102e0f620f0c60d0a56100a054c02f03b202a209cc2570a69031625784a91d01018e10d9068800b0014062813900c620fc8294139800a5cda062c1b1000b04e4062860d000a1f3209ccd21018a107c3cc87a904aa018c13085750e624e8c3b4819103de1d1c09c86b92dd6006c235860d0a563f5469a904f20920c7439086851e921d640f087df120504e603180c527461cc40c8874703de0fdc306852d1faa21ec3b482ff04c204e400d904f204e1c844aa882f11f2371c82344fb8d22481cb0a40c99812301c22e8c04818b183403192b7018a1f342f4860b0f321c7439880df10060322062ccd3018a17a430a88c722f64a0457897e9176111b61fb91bc849f1834c0e40c98f7217442cd85990eb6123424585590dba03242369710836318340d8413988ea19e445d41258a72165403c9330800b183403181250e621d2429c860b06121da49d185950a56064403c80051a6a07bc23780e72e6248c42b7412580c61d2429c83f70c1a1934be093810272093c02d81250e3a1f3430583090b2a01e434f802f2462069401a8ca6849f018c3a4860d2f8260720d7c4d30a3d018e03180c519a613ec12781af0bd6185446388c922f620544ad97cf07a6040cbec8ab52c8a5ee461d89b3180d06be64688c722f61eb40de81af1645093e27d8cd3018a149c2f58615118e23248bd920d102a5fbcb2297b918825e5c604860b028e093a293cb1d0bca591430a94b52f2e2c8c463840b028e182c906824f161913ee66980c515fe17ac30a88c9102a018c27d84530e322f8a27dccd3018a2bfc2f5861511922054463920d22f65ee40de87ad17aa051c400860b049f1dd4b9c824f0b35114ebe08cb92fb1093e376847f0a45018e031860d000b14e402d852d20a634d43e6860b0ed20c242ca944700f24124931924727465ce482687c30c6e190406f83c70e1e1c4c82590010dc20a2c2ff937b09f600149de421b893e4112031c0630c1a031429690530f9a1da4305821b256e020c380852f0da2171c2eb853f0a82058436e8515257e03242ac421b8c1a14b482390530f9a1da409f84531e921bb410d93a30a4d018e30680c50a5a414c3e687690c16018c04186ed08a614bc29f8191049e1b462cd9263250a1b42127cf07049e4cf415d96cd03261aecbfd452f8b3216540b0926288a7183429685e90ff6185416e845280c7183429690530f9a1da43d485e90a5e200c306852d00c61f3c2cd4803828e5e5a400cc4117d65fbc59147fbb0de411a3fac52d208d1fbe02693288fb344d438791388f7f1efc3ec849f13991f6681d84ad1cb11efe812902b094e395a3adc1a32f5d1c763b487cc80c73df42ba801b0b36484c7f680630d260d443ad8903107a4e5a2acc71d018600ba297c13f0c1a14bc7a490470a4e086a2a1d4592a260a62293c5ad0b6613ac549444f8f3209542ac427f8c6e18ec31c82fd252109b60389230818b150c1fd80c50c0204d4184826d0256178c05f81b884db0c243b4860b0a72165403c8601232204d41fd8201024609fa100c3fb086106c62959052818b150c3b483fb0c1a03141008161036108062a18769018a166c1008075089e18341368f06889f150c3b483fb0c1a5c4c10081b182ba07640d8815d03b2182c093818f0bc61a7c8ac853501be020c29582b92d9908063b4860b0f7216642a087be818b150c3b4860b07f618348ac844f0a4e411c3ec8201036210c47a480c528ca171c8138595197a01e404c8e5a8403182c100807924c65ce491842018b2a171c13582011e0d1f6682387690036456430587b90b32166c7be826b0a821a3c91b946503b225647f6902700de0d4472d817f09562a9a227c5430ed2182c1fd844f0fde1f640d884310b8e165403c92bf1e0d1f663058769089e456407b87f524ea015c3ec847d24621ae4246806b09991fd63058769089e03dc64c807902d21f640a0801519c91f661c687d88fdf4564934444f8b32113c34747ed8486518426547d9883a1dd41fd81a10d3a4f84a1f825702ce059401747d3b0c61f3e91b894a889f166c3dc848d089e09aa3e0c60d13a91efe0ec826a8dbf1b7c79647b98b8e509a36fd4f711e10f361e696528dbb1b7c36e803a8e3b1c7401747b584aa0b7c14846179002185a19ac7790f020cd23d9c78d06521e523d3c0032ec11e863958ab106f22a8a3b9d12f1d2605fc7e0476da4ea012426547618d661ae401d4741a1d63eac0bf8e7e8e7f14fc2cc472b86fa0dfc5ef47278b3a178238ec69f26f51aae12a82df0e390836247820d0d551c961cb823c8e3b0fecb93469784aa0b7c8e286fb2e6a1a5a37ec16300611bee1d082df03c6022caca438187ba0e022f1c1610bc5076605f81d88df305842cb86d180de065a32cc5e50cb11a5e05f802e8a87150c8bc8cd322b20fec0d08abd1876179c30a88c7119245ec906918925024a0c5dc8c0f0ee2039c34b860125be04d4218827f02ce134c28f847f0b351a5e5f5952318811a3e1fd85c70a8209ac21880c502811986037982c8a87334c330854307f6) (q (ReplayFast.packedGroup 6 0x21e43f39273152e369c1698a868fcf2abc20083408f630dd43fc84ff0f620f8c16e9717155115260d083fb089d151e3e2959286eb1fe455d854714d22ad42f983ef06ea24543f381a91226225c48586d50206134ca81886708b614c42a493db156d151e55a84ff0a8d1e7e3b482308a8f2a9420597bd0daa17cc448890b304a1e7c54d84d3038254c4a81882101562104b438547156d1fe68bc8abd159a1ec620283408d8f1ec4a8e462bad0a2aea0b2c6d715c5033646885e9070e03340b28061183230dc1f1837d19010e1e1c384b702cd0ff60b68d108097199c0254387819a01840b6816702ca0ff42d4862b02960e1c4e288a68c5728e45ec43fd98322fdc1f4814906f61f7461b83878f8e3e2a1a7c5e90ff103361c3834f019a059c0b280612b7e25642f4814710c230dc62985af11050e1e0b3834f019a0fe40d093e1055f0e1c3e3876b07fa49ec15786c70c5522c6c2291b302d50d3e2f4806102ca059c0668861069d12168bd95ca869f0d3c61b8bf704cf17a420296031c39043e1338b03021e2cba133c10b021a2fd2066c16500c217a4066826719da231c8bd88b130ba2c6a241c483090a194a458c5e900c20594066826719da232440a94b92312231c8bd88b12c3e1b5c27683f730ba2db2458d85d17c5099e61b81e9166103362f4806102ca059c4708ced1192462413388b11452033457188b315e922c6178838707e233b4a7088c884cf17a4030816502ce238467688c92312205444d80cd075e22d447381ab015628a43d282671161239e0b381651452610c57148e18bd22cc427d8c5310ea2fdc1c387c70ed628b20b3c06102ca059c62d88d18bd221862d4814b2f11059e2f4814502cd1cae1fb84ed871a13b2383c16d1efd1a8e3a487968c5758ac38386a312bd05960b28166885f59945ae427d84fa25aa1fec7c72d9d0b5e39583fd085e5fb416b8b688a1b096c46043fd87be0f745ad432b85e20e240f183312df6505a0b2c5e70b520594308416780c202020b2c8c92312361c44d41458826226a066c40f113501862f4850d11a2018455a800515020f7c16b886080a3039c1eb805080c31434470800507c60334030837d07fa5fb2030c06116c10336066800511c218ac2868133080a17a41f1814506fe58120a2d87516a504ce3b8841b03420fe41c681db05e21cc40a2816710fe00ec0b281ad2dfa04cc017833304b60caa471c40508512386468850d000a236a453c5e93106301a315c8a70a1a2384002862b15c523860f488a791a2183400280d30a1a2c6c5b680b5301121d6ad683d283d30f842f5840510ea184c0f488a72e91236e42f8b6c91ab462451448d18bd2143446882c52c8a2b32468c0cd0a1a255c4e882c5166617a430a88c7119245ec40a928307a630745fd88cf87260fc427648b191622b8a466ca812b5e29b2462d54316b91436002860d0a561b9c28648c38406090a460c41b256122f61928b4e80a30e34028487587c222f443a95d51026060465648bda2a20f8443a81872ba921f643e8b22917759145b448b988162202459c3871129112e2258a28916352e45a940cd916203344ab84eb116522d65cb94b915e922ce1628bc6906b20d430948b18c4e22c400280cd058a33d45a548b18bce26c241ac5b310691b2626f86c907b122be37986f7153122aeb228a98914f05e471040a98d3e02a2450c2db2c9921d62f589e0902f0b7443a47a787f6205a195c32b0f4d1a561ce8694879b0fdc1e6402d874200b244fc5a1169922762d28db88a3b001404044b787e21472219c4b708650a7e12a829e86db106c1b6489585c24ae20edc41b03b5223e1f78d58911b0fbc45e48878bf2279a441c4052e9101461fb80508d6f12a435b4881821661fa43ec0bb16e9033666980cd10fa2ec467a8bb8819b033443e89b10bce5d9461d487d90fa101444085e90c2a231c46488d322f6462443c81bf028e220cae78e1d2d0a2e944ac8b96910717a430a88c923125a145484881819a21f62f484eb17622a3430a88c722f64a0c5d08e71064a0ebc5ca81bf10ef051c4ac458587ee16123d8c3ef0f6121d616a82db168521ae16d8b6c90d31e1cbda48638e621d1c01d44dd89ba613a42ec3e9261121661f781aa90871e042cd483b895a31e2372c7810b3107be0f788328b0b46242c2447d809a11f22c2d4eb0b091a0e92c963705250c4e34983128543518c34182a12bf90636372818c861f0c3c7af42fb84aa531c12a887b040a064417d8558906b4a0c60a48338f3225ba416c17d1f7920762e385c50b2d206e3059738902f4b7c0ec48098a72202c404809890170134024856a901301ac03794e290074c8c6898802900b0c742cc4803ae4605a23e7c79b0dba24da3bac19f1b32132a368c4c7099a1a3e026985e863b511c2ca42b380e601a41224005800a3c6c159417182e238ec72a81871cb90ace06f86d10d7a001417283a9063a0fcc30694c90eea023c04a87cf2ea60864919868f0f26190c31b864105661564ba080f72fb21d2a3e7c005058a1c24368860d0eea0b9435e83a9047e079c3e787df0a5624bc071859b028e1fee2f497968fbf4134800871320911f3e25d8f068f8718dc9f3477587e60b94a6486bd0752091490986bd05ca132c266852b0a0a614a3acc5db03dd154e50c905b0aa640a238ed015208e) (ReplayFast.packedGroup 6 0x453c43b8adc82b307a427d885f16ea05645b7434387e2217c5428a612ed20d0c53d4137896e04dc2f4885f2c8a2a2209bc3f1106a217c3188137171e2bac2d48cdd0bd2620c46484ed16d104de3a485e9028a2b9c2cf8103026e596c5b2870d16f118c62f48899028a18c4575489995ce13ec5c34835906a255c57585e909f62e2c3a485ff2f8214e43f39851253d167e2f483ef0b3d20d617f82a912ae20d43b8836c906b22643a497c1127a18f408185eb1136204c40a917b119220d244cca29121624548bd889925061a4461143df99e22a0a155c405029210a41be8c9d07be16a4155464b819a01843258ac892cf10142058aa487d70facb7398648feb18343fa450f8faa143a419c60b0b321654419814708fe13446f049619b3a20da4aac2f11182000c1994951afc623224a2c0cd151203343138acc92831f1c33d4845a25e3f042bc91188e871d0c42249399d2e39342bf8e88926721fc0d648ab9f7a15fc889489b87d617ac0d44889a20e15fc7d647fb84b64dea3d8c7b112651ef631d86370eed1cbe566894924fa2a220c1c1831c9900d61f8879900691c8e35e8246886b10d4541470590be29f2336caa92ed22b32326c0cd0bea2b1a325c627150918f642f8aea8b3f56b40d4439d8bfe223494f4385acce453a195d87515cd0abe3368792855313ac14041598c161da418481590a7224f409285952462493c44442878dae0fb43de428185020abc1438cd3172a0aa41958b970bea231c8bd96651726105467d859f15d90cae14082af0552456457685eb0c2a232419588410a6214cc5cc85ff0fcd0cae14082a9050e334c5ca915915da17ac30a88c9231246943998815252a02ac16586cd055e231c8bd966517260eac268832b2c8a2e7a195c7c717061dac2e295150f1e145c25f8704855f0a046698b9506562e6a154c28110be2cfa140c28705520abc2f4964505010d0e2768342850317a41c282810bd2147430a88c70c7a45ecb328bac85030a0428e896317590e164ab8952855f12dc154403592b22e0c65382af0baa00d2154c2a919a60e12154c2a919a614743fd814702aa25645d0438782620e94326914d0c950e164ab8bb885530aa440b8caa8553217c5a14281a356172c09481a1073a0fc420a82f11bb20a049f84287850e2a2c15488d117350aa614382a906570b144ab8b9e85530a1c6698b94850f0a1c15485e9096e22aa154c4b706560e142d785b30b520e1c19583f10c1a147415489530e4624e41a184ed0e5d1c8e2d785b3250620844a287490bfe2234be08af2870b17a430998830c7a2eb41c281450a3918f646488c7073e0fc420a82f109da523c57e432b870e183419585a90b5e0aa428e919112890cae2f483f10c26620c46488a50c7a1474b318145179a0cac5d6463d8bd2184c463917b12a6104ca2788190e9a051c6f9885f16810e162f498830c2625845a092fb11910a1e1438cd315190d3e2f48384850f259c14383f70a3a16a40a5834f080a17a4ba4434f95e217a41a7863d193d0a1e4b38287019a205c17390030b5216cc040893d02b2040c2f48baf312a2bca143c2870bd200141fb851d128233b444d9883119210145d084ed15e118f627688c8850f1c8c0f48955050e2bda1a7c61311a621e4464918931062e844a8840507c60d3c4d3863d2499259e0669159295e205c17390030b5e25124b1c1550c89258651c8aee92a7217c5a54723951a2ecc391895292ab369c56c4953951a2d0c5d98e0115e125466d38b408e5f217c56c42fd8e5e0bf24a6ce711501072e94a961f0156072a302c44b15b90f3e30283ce8c6318c45c549498b521684568494790be29da4a2c85f168925064a085a90b5e2f224a0ca930b422a5249fc3a30f25095e12b937a90cb17ac1f083c085eb0e943a4886529b61e5c3c882f52fc924f63a497b692732e9c0ac8ba284eb0f94207827491d710146d641518c164e8c3b4815111d524ce20781c29263067c6f28796812717fc049492d82aa5f2cb324305883a1dac1cc830182b6605a167c3e90e7a17bc18285330b4654aa13ac24b0dae09d4180824d059d0c1639e96c084eb554418292fd04e9249674680c5818a1b0248fd0571cc206147a7490d9e963ce40bf8e3a920b3a3cbb384a31d0d23fe02b847891f701e40b548f9a6e64d7c3a5416f82de4c0209dc013027523d617b811f29e10b3e167955a91e714e465b45138a26145423984db005d23aebe0852e90a31bdcb32885125e9239e809921506e523862038f58916b4904b324897912e070a459c41d3091229ebc191ee912f051c0ce412d823a04b401748918c0e142a441c15514cd109e2f986d50a66109a0f6c1ed005d1ef637a87bc8ff3106c1018397019e60c23fbc5f90ad91f9e1f78c948f6320a44f946c7877e096cb50442d885a1242004c7f700111b0687b912909563a3a216cbdb0859195e5348ab7022a2a6a216c6a1246e0b02169c42d15960b4c56b80a3154218aea90982485a70b4c3e380bd085b0b4c21686e70c561f2cb2b8a808c570b4c21686e70f965a2a279c0b9016e2982216c42d09e61f248bc8acc89e7529c32b8a90885b1f2c36a8437085a55a4a4380ab09e641bc360977889e725d454c442d885a1b1cbb28a62885b5fa453a8a63085a13ca1bac16d12910b4e1ba87b1159618ac4858917241a))) (q (ReplayFast.packedGroup 6 0x2544309436187560672028ccd300a2217c5b6803111790546095853900a64d82028c0510102217cb398031169e0e1c64684eb11922d0c8c4952302a2167a028d67310be00c45a781af16de014409583e90bd20e1c301860d06c213acb1a8399060a1dac5a186cd0376031c28984ed09ea4b8a1c3d67310be0d0a0f5c395118506be665889e8357107cb9641a98a0a15aa079cc4130462faa05dc413081e2ee2028c5730bd6109401880f3296a1854bcb84130816231c4648051241a205428681a90176236a0d4cb6d16ba134c0d789b3108215f45b840f38ae617ac212860500621834313885d2dca10a497695af0c2a263c0f597972c6a23241c386cd0d9e1b4c40a91890b3e4b8c0d581a90f4626cc26880b1015a03cc39b8081090648a2313c4250ae617ac42f94b508262dd2274d13121ee13a4773415b82b623d230bd5231621181630284250c2e17ac30a88c9102a568c214895b16d9185e0698adf163602e47554429806210a2302c60d006210942b985eb2b5e2d3c0f589b10c2a0f9c5a188c91e0e5e5c40a852d028e5fbc0d581a916de02ac08188f50ff602340cb45738ae610962238031084a0c0c56d405180a2257461d44bd834a12f22d6c76b09f5054629c815089cb45ec8b784e51031167e42f8b6e8ae7217c56f452386f2347a286c50d16de5fbc5a7450d8176226c61a811517c5068e0a181a325dd13ee1cc81bb08360c0401744edae22487a25ec5ff0bc2136c049405382561804986856b0e8a014a25bc5eb00622e145ad8307860e1852239c27325e6223a22cc0e10ae510d67df912d0af2445a097c12f08e615ba1c2c3dd070910bead78b8a885356bc5a743dfafde57745ad43c19646528c5864387afde205446485e50c290e161bc88e086bf23145ba42a7a80a214c8d9984502520e940ed820f1ae1009e1f6802680630bfc01882a882630d7c6044031991a00d401883a50262231c8bd83851192462401a80310e9204c4153836d06ca11645148b74854f00d401883870102231c8bd96651192235415389412a3e2da21afc40b2ed205544958c4083b704a41fc81a105e2106c4998d0a8063334c01a80312e0204a41af8a4b041e02040ed885f06c3258c5ae41db883e1e641d2812907f2068417881db1a165bf43a1435f90be0d7a0cdc5e303350d7e6f48342869f1b545c24343a2f22dd20cdc08b03350cb6bb48c0885571bc429142a7885e2dc213dc3ef102a4624ba681a8841f0e94398876927461c0437f819110c65f843c94031865a17a41078613118e45ec01a83a5055609ec5758413289e20643a6814700620a9c56e427b8c26231c8bd827b010259943028959028e5e22155c32d0bd2083c30988c9118e00d41d2844706860aac040834f05e2233c20d948f16e90d3e30988c722f659940118b6885570d0c19685e9041e00d41558613118e45ec1a787ad16d10d3e20595a48687111c19685e9041e184c4649189102a231c454917b06860204b32834f131e2dbc5ae8859234a587c8f7853312b202c405687390e6a1b3c08381470906160a1a7c613083e232440a8035074a0fc4a6682c92b560ebcbc486170352051c03f96f0865b083c225427b806a0e9413d420f8bd200d41d2885f065a2b942d085ad15ce2b84107964515d50cb6223832d068602042d08b6f07e21854a5a88c9081613b45b14343806a0b141b081ea865b185446388c922f620548c491ef234a15443d68b8a85571dc437e429b880e2192107c7310ed2083c9d1427b8e621da49d187f5041f5bac0c841eb8d622d72096c2f12eea051409641e980e25f420a2c1a50a1904de4299405308a46cc0b94133865a0a6a073cc3b2946301a028c87d187500d601a82ff055218348b2813301ce01442ea8d4d0f9a329c15a88b282670bfc154803522ca147406785e912ce0d3c4b18aa4819f00d417f82a9019e14742d48799026634e48d84133806a00140b6851d0b52052c7bf40cf806a0bfc15491650c1a1f34b86860d05fe0aa401a91650f9a033c2ba83fc819f147401a40238046184a01ac035019e03342f48705080a0f8cc3a894c819f12dc06794af006a192c17f82a9082e0e7c066872f2ed204cc178948f118e227c32641338cda189c53d40cf806a033425b80610686251201ac0cf026e00d438283e3295e101421a85e50781033e01a8137295e500c08181330bd2051409095a707f2068417f82a9019e17a40f48ced0d22307a0f4c8c7119245ec8c48a2916ca61745ae41458c1a0aac3329882819f106c178838d10fe06b44aa833304b600bc10784f103d6033a099c2ff055204dc01a81330bd2051442f946d16b905162f48986806b04dc0a281e90102569c13d82ff0552105c1cf83f903420bc401a887f035a11644aa84bd04b61d344e39529028e4c54195c85f151109ee2f4827b10be191453d427b82aa217c53d41e9828a04dc16291910bd2217c30a8a891192462451483de828b05140acc8d10101051609b82ff05520b1409985e9130e217c45d4137828a17a409b815914d20d7c530415990be111c53e4145826e05642f4814503d2217c56f827b15cd07a62f482ff055207a442f8b7116ea16a4c41836d16b905162f48413028a10a41958b1e885317a40a281e910be2dc21b6c76b06d9056609b85e912ae056442f8adf15d60f8c20284290fd2) (q (ReplayFast.packedGroup 6 0x29d2195c51d055617ac30988c9102a0f4cbf795b115050b5e067801111ee2c5a097c01113ca04ba10dc0cf00222c8cad88b74825f04bc56841b981aa36d402840cf8bd2086c0dc80cf2c8a00440b3885f22b22d6a133c0cf00220b5a10dc1b904ce086a187c30f1fa9086e8bc821b00220cac28e885f16e90cae00885e90372059c2d48ddf22b22dd210dc9d101a906e68bc8011070e00d455185e903720e1c008832b00220e1c01a8aa307d2086c06a825505c259c43669634843700441c38035043506e60dc8abc870f1ac48bc83870bce01441fd80110cb2591c325881f18750e1eb22838687170d045fd4387a8da0aac02880d5002252d430a840b2f2e231c1c384d3187630741708dd8870f48342be8866860f168401142fbadd21ccc65b42ab8a3a0142154c40712f10a062de83d283db00442178b3683c31e1c65b41b1a01210ec80e415982b2004453a83071599056600885eb0bce2cca096c01116465f242f595ad01e1046600885eb0bca2cda06ad17909d6004406a851d12a50356275801103c204645e685e901aa218454c40d580220a042f4861507d2232440a96350d9a17fc30680d515fa4a5427e87e68233143414040d58a420142052c3fb03b24752008c0a5002200d4018800504aa0fdc3cc841f2de618340f186fb0d2e0b7c8e2978b02325cc495f8d550d9a028415e87b701aa0bec1e791ae8233004401a80a5006209541fb841f0df60b7c8e28d55257e06c417d82bc80cf0fdc1c58145025a0bc49f8977503d90046669806702b217a44e0885f0c2a2d3c46388c90a3a45ec9068815231252d443083af037a2ef473887a302a6053c36986cf17c6456457f929523de02c405683b90022201c08c87350aaa120c15540a58552019e66980a50bd221d40338159014a17a442f8adf10c2147215ac4010c4d055e3ab81570ca504be2d08386814b334c05240c38bd20b742e18614814b0564052851d00a21c12052c15900ce0ad420183e90bd2019c0ac860d09da1854b1a88c711921b3436986cf22f620548c496650f461cdc0528a69126a5f3c0788111020a02ac056848325c6134491440a587d217a48c487a30e6620542ff806702b21834028812f014a16b42958b0c814b030c04f80a48a571f9c07884fd8bae1572276c1af0bd215d40338159156e2c7427e876b0732323400d88c92f2e15fcbfc814711cd0ad630685e90a560ad430a8677064a0e644648b1b2ff24052201c15900ce1a442f4864d0c1a0fa420184eb0c2a58d429688c90d9a126c40a84ec89fb258c60442b58bd20c944b18c0680cf019c2f481b9880a25e2033c1a10f32167c0dc860b0ed20ad429c9265024a136c033800f09fa487a0dcc159010206e433b91590bd2217c4308a7c837305642cf860105fe0144095852107f617a409a81b9017e193430a8549119246242d680ff261a0fa4b704677819a0c9455a464d864a26c45d8459f82b2193400285e90cee167a326c1590c9a02048ac81af0b3d1a460ac86908d63456402846918bd206bc4d88bb28c9b056417f85e90c2a23248c483250cbd15f62be851e89db2bc45d785eb2f9e03c42348103015613b215ac061000a01420acc15905690ff61fe8080856b0ad41fa864d0f8e54ea15ac64d30821a4432687c7058a0ad4040816d1f16220c0aa95af14f51a46326984100a119b6c17820303a119363268159858a0562326d83b09d601444a34611ad362db2074c0e92f7106362d4818d0b4e1842325c601214903b60768e4503790ad620c839324f61daca4994c3056a45aa322c3a91eed014e02995908c771b2c06e462787ce2324b3d88d28a9b1da4297854c8beb22d467c45738f32182c29c830902ba058425ec4bd012504b61c5812c84f717dc13d4535881624b2280c5ef2a0106ae1cb81aa885318ec3fc40bb880a02ea17ec5e905a5095e1408b9c819f05d406740ff81fe0bf2061c0c304ad059e0ba8166819b05d406642fb85760bea186c50106190f7e3b681408097171429a40418082012a19cc6f715f9014642f805107be591c01883390bea232440a87190c4d0ce642f805107be591c19c857300622b8c5a98615118e232440a91892f9e469408187330ade547c1d592f308521f1c68c4627864a2b6a2b9c5eb0bce2b8a19cc3df0ae618c431383390ae617ac028885f006218345a8861511925fe41d587c721d1181623486050c29189e19c85730bd60f7c42f86270c6311a42f586150bfe1816464881523121812313d64516f90ce61ef85730bd617fc19c80810c2a2234464433987be15cc19c88c9102a126c2f585ff0c1a14b41f79635252a1f9c36680ab2a1515ce2f483df00a20eacb23885f00622b6c1f49645191a52d457588c908161f1c8c48add0ae61e8a302c1cb0fcd15ce399876b0f210a8e1518fd48a2702348c9802e896f478c0f943df90be0f7c0188b5500a218342f4861507d239c4b1a88c711922dfc36684b715ca292c8bc8b8a896f2d548c483e90f461ccc40a929511ca02ac5eb951f17161f1cb2f852c885312dc57543df90be0f7c214850d8bca19da214c05114961794018964516b50f7e42f80510a1a10a467883de8a1b00c456d85e500a21854464827b2c8a2d6c3e3905e870f0f9c1c343df8bca00c457595ad07bd10a616281af01010e1e2f28115070d1096272890a870f) (ReplayFast.packedGroup 6 0x214461140af8e7a17bc0578b690dee59942fa80b310410236a52811b290e02acab49647081e456405f94d1011a06740a381c31042209c4499189124602c2059c2eb2312229442a83e90a661cf42f78d030ce2156c18d84e3198902c6ab2952318ae17cc16c40af84965a9a018c02319e602bc1738817006102be8ac922b05fe02bc030c061188102be52d956523be197a030c5ef0a66455c055915913e230ea028c6d70daa2db2011c00500462edc4da964714960eac5e58bd32a46104c485891322f645bc42494a30f5655845d5874d0ea61d3c37784151bb20c04164862d1692465c2dc8bc500a2054c0e140518dae0fa4057853311425ea41db81d7029e042407a4023800a008cb23922b00c1008e00283e9004602c452583ab00a2548c485917b22de59940599565185102ce20a8dd9059202ca028c00500a2317a059c005081e242c48b917b22de212c0e1814705d221b41259565172102c600280618be22dca011c00507d2008c525915900c2548c485917b2cca18b4614884d183501860028c5f109a3152011d1590045014600295b3171100d68ac881705ce1ea406f87090de63c72018c0df0e121cb2014c0050179008e0028c39176e30fc26985330bda51dc05940118ee25b1a002c60d0022008c018803501aa14643e680510bd200a4155800507ee0d2c17a83070261014606a80230062095401a851907ee004430687cd1a9a353c4604029804600c401a80d50a32183400887cd1a9a353c8d880290bd2111c0118035055600c406a85190022258c60740298bd2008c01a80d500621464067801128da2c8a011c95700a2008c01480cf00222c2c551965916b614742d482b680a3255c01180d500a20b841f985e90052033c00886e91615008e2f480610052004430687cd0046033407883ef016256bc061851d02b2184c13488c90d9a20548c491ef252a469408180ab0e6609cc234824e804703340788cfb055617a40308029053618545f188c9102a46248f791a502061cccb2d8be10b4e008a078c029019e0d2c57f40cd8052033c0088b0b088e2faa061c29b169d02c6066829b1535018601480d500c217a406180b1023203c442f816716a9046601485af0b420aac28e95af14f103c614d8be4818700a40678b05016216bc2d082ab14c902c619f80618052033c008860d13be2ffc58581192cb22d6c28e85a1193e14cc16582b7240a231c46486d30d9e2fac3e687330e6a22a440a8a21305247bc1bb80b1015a041c241976f0b0100a6030802901e204b4061814d010204bc2ff888d0b7504be0a6851d30460a04097414d8b4e16a40ac814d0c62596453f41598b4e16a42f580d502b218c414d8167156505662ba85eb01aa183414d81670cc9030e09680f1005201841f481590a3a0204067818b0b5e063406185b310be2b82061c5e90185063606783688317033c42f8a6082b316a42f480cf10be0aa4530861514d2231c1dc916f2946299a096c0f1005204b418580cd05fa033c06a88cd0c2a0a6c464876f0ced04b606680cf064a29b2078c02900c2033c00880f1025a608c0ac851d010207b422995af30a105662f580110b52169c4a48ac50bfe1812096c0f1019e0044bd88a750b5216cc2f483e901022cb4061d7c10e662942014c159005205642f5805101aa059c096815900c20aac2d38011031618c40618c328317056403082ab0b4200440618c40825b05642f58051019e0354061812d02cf0b841f986e882b3018402880d502b23824008860d0f9a0fa42f482a90bd20aac06780110c2a231c464916f23120f043d183990e665dbc3d541598556169c06a8051019e00445968e0900220fa42f4860d0f9a185446491890f461cccb2f414d8b521684097d5af150503c606780cd02b1018619f812f01e206e403081af0372033c0088a75162e0dec1f483af0bd200440b380cf19da053446488cb031a462424c8b2d0f4659f40c54061825e03c40dc801105ae17ac15a851d0102086c03085390f4217fc3f38c6f10e6099c54442b58022279464f8ab1056a2af216bc0cf07d2004453a8b2306fe17a416b41b98372327c46497f9075a405a0dcc33f0556014406780d500222c5c2f48613118e234c8b78879070238241e040f1825e033c19581b9070e17ac1f383930c26232440a918907a603c4be780ab02060adc13491a509e61b3439995b108e62a020d7c5eb056e06bc040839d00c10ade15b80d4870f0cac1c3954101a90ee61c987d701a90ebe28e844b15d50e1e1c980cf002203543eb863c837306e4195c0110f8106be00889e52b622a22097c0d50bd206bc0978613118e2324469916f102a21e41c383e706560f4c07897ef294602ac555805104d25fe4366854f18c630221c3c0cf0bd204bc30988c92312231c8b781af0c2e528c1c341af819e17a406a812f0c262324469881510f206bc1f383d301e25f3cbf780ab075e09a4bfc965d0d9a153c5418c630cad0ebe0dc85e90c2623240d797f90732004430687cd21d506be06781af070f14743f08368835f033c2f4812f035e184c463917b0fc22694537436990be2b920d7c5e901aa01440d7840710221bb4c1741af80a2033c06a87e11b6a2c72097c011035e04bc1b480c301e504be0d7812f06550da60d780d500a20ade17083f306d2327a0d7c0cf00222cdc15b81af0556))))) (q (q (q (ReplayFast.packedGroup 6 0x46c054400b8046002c01a851903b615d409b8694806b001401a800b2afe008c153977a806b001400583a5004655fc09481a12dee214c8d5869d0b8a17242e5977b04aa107c42d96f30eca020c145863a8017008c02f95710016017c01a915919e659cc029cbeb2aea2d3a01ac00b006a014c02f8cf309261b9c202838b20ae1394344405380be207c8ab40358016017c5f18cf31dc22faa005c05f004655c402f8cf300160184ad086250b9e00d402985fd025606a4ac840618016017c679803522b202240da959107b602ac046972f00be33cc005803522b202240da83db2b2202ac2fe812b016202343bc80610eaa006a046d673011902c69c0856f0b9e141430f408d82ea303c5ba82db0dae59944108825108e46243ff87e511da09dc3d280eb0e3e16fc6e5851e8113017c0058cf300a7014cb6a805f19e6002c01a915900a60184a51840d123a4624a91980316dd0186aba8b5c80a759cc6078c410162548a01ac3ad00be002c679857500a602340678623017a018401a808880c31b9c030890b22de528c07380c9180a302436a85a32205033e09595912366035205ec05f011a014c0058cf3017a033a06ad1b7033261140b940cf986631045ba8c3b07d2117405c89dc811b002c2ba80cf011902f61ee852301130b74044408d86e2025c35e811b033a05cc03b80790fd9014e02f80650116014a044c40507ba592c1a088731976305a029c05f00ca067403b8071004609540058cf305be091415e81e90d5a0ffc376805301121ebc49088ed194902261ee82dd246a022460e405380be48ac67980530f5e24748c48061b04a197a029d22b00c100c616f9584801700c402f805303f64dc48ac83990046106c67985752336080c8ca808d005e46dc9ce825b077a0f6c969836f028e0d343a680bd059203540f5877b01ba002c203915d2a49002e00589ff16f90376005831f186503561168930817b0afc25b823c80a7017c01883990046534406a83990406025c6b486bd126100c602f80bd0062014c067c12b06e102f602f80230aea02f49b89159073217f40d0919b232a023401791b7273a136c1de80fa817b017c06e8623019e0e64011841b19e617f42ba8203232a019437386c701e20b2407a80bd2d3e036c15c83bd09ba0dbc21480d90ef21dfc33f40bd858e1bb405e8a4081eb0e64115822d033e06746f2879306ce0c7a078c5fd0d8e080c20d943b057e5b94b4f92bf23c60ef48db81f32f764b4a06ec05f0732008c06a80dd273a0ef407840bd817a2804a9140d580ca455c35380bf003e144a067c05f0046033c018922b036a0ef407880538a52014c2e786ea819f0e6402f85fd004615d40d080d5019e46dc9ce812702360ef4bba802f01ea136c07dc41b04064b4c1b7834d0efe555c12183b5056103d602f80cf273a0ef48db80d50732008c20d8cf30aea080c96980f106de0d347cd86230efe090cae487bf03aa0b245be9535189503c61cc841b040635a404b92d306de4bcc22c40cf8732008c067808da3360232067c05f01aa33cc2fe80230d8e46cc95f841b040650ec16382c90dda0fa48c180ce81bb017c06a91b3257e17f401186c70aea0e6420d8203012e1af416393dd0fd903568cb8064819f48d461d40a396ea5a0461d405f8046028c02f80052ce9017e011805f01470fd4474405f8606001402f8b7300465dec01486d7019e303406a80a31216548c9498c3f0e6604ac986856f0b9e14ec97984710322020c3c080dd04ba140c18740d5800a5f4c5b940cf80be008c002977b16e60c141cc876b03765a0461c80c70c06033611b81aa80bf001401183e92ef6017c12c8005181a5574058c90b014745ecb32405f800a0fec1cc83050ed606ec0ec864b187e17bca91890b2b16134c12c403585ba0e12011c023014655fc01a805f07ea591cab48b99173e14ccab78415172605543aa88190162554a02fc0a32afe008c01a8b9519e62e7cabf976917260e64067952d167d00d60518cf3006a1f2c38480df00be028c01a926705920fd4ab78415290e02acb238cf32afe008c5ff8bdf0a660554b3287b110422fec4239159300e2d6a01ac0cd014655fc011803501aa260cc158bd4806b03340518023130655fc5a79579006a2f8a06ac3990146033e8ca8064819b028c679957f004659cc5f540a38046028c06182568147008c06680a3000a292c0ba80d5280a214c05580cf14b61bd4aa98c1a819f0014bcd8c2918ba59944108825112646243ff884f11da033a06ac00517ba60ac60140cf85aa1b54aae80eb09de1c7c1d8883b05490336011839901460fd452594c3082a3764066812905e24fc419a8215301d0336002964718062ff42f78a5b050e0332051c0050046028c002899a819b0c645ac40c3800a028a05ec6d70daa2dfa059d1590a5100c609591b7073200c2011c3e9230a008a057c3e905d65eb4b32408da32a031a018c15b01f60662011c031004602bc04640b19042208c68187e30a36161a057c0b1294a040ca4380ab2ad2591c1f487cb015e02ccab98b44816714cca918425041502be5e680af169607ec36b82cf178102c61729266815f2f342138bc6811b00c401183e919e62ee401a8bb10daa45a2018c02300620fd4b239487294a55a4055810324ce142c3e583ab059231fc73980df011a103c02f80af1716) (ReplayFast.packedGroup 6 0xb3e82c8e6302fe3e12165cf8520b2060480e42bf8b8e5072049c09300ba390c0bdc1891efd05de486817b02ee06147bf417b9cba05ec72142bb8de61bdc5e342b9975e114461542b78de61bdc5dc42b58b924eea159c7b9261d0ac63a4888684631244a6086a1046103661cb80d885570fd416842a98a7215040a042a786f6056209cc18b01ea07ac0d789c302710a961d18794853f448c38a911e853713fc5624289880e0a22132d28112fa208403f8815114d04c6098967315bd04c61328a61026209dc93340ff81fe1782132c1310536099456f87cb293e17ec57186e72d150a6e573814b05360ab4575429b84ca2b7c162829b15cd0996098829f15ce099457587c5054a0aa4572426584ca0a9c56d429f853e2714575826515b50aa6aa38130854f0dfc1ee84050262271470e87dd15ce21c40a3916f0f561d342738ca915c90a960ba8545054e2bac152826587c609944718ad906ca2b72153c131053e2b9c2a3824915b10a9656d813f304d0a7e09886090f8a552c56e985d06fa45ec438979e853704c430487c52a962b7494188230fc6055431784190e9a46fc2268ae515b60e7c2218749050e59442048ae085231f1c0ac428d8f8e00a2143c2e305ca09dc143428b842a1eba143c0290f8e03ecaba81e8850b002c140c891010109de3e582e32e6d09ce31b9628830709cc0c18189030e38e2139ce471f52061479d42699a2e02d459942678dae0d3a12dc3d100060cc212cc2d512f909469408118849f1314294424d8986013423d423da4ae079211bc3490e4223f43ae8001120620f495d421ba0aa15e481d4005800a094210ac0053035082e00282d283e7001414241ef800a30920f6c0052d6507ae0028a8683d300145a441e7800a2a5a0f2c0050b6d076e00285b483af00145d541d5800a2f720e9c005182507460028c0c8387001461441bb800a2b3a0dcc005187d06d60028bca835f00145c641ab800a310a0d4c0051575066e0028a128323001461c418d800a30c20c5c00516b1059e0028bf882c700145504161800a2ff20adc00517d105660028c0282a700145574151800a2b5a0a7c00514e505360028ac2827300145b34137800a2dca098c00515d104be0028b20825b001459e412b800a2caa093c005161104760028afa823700145e74119800a2eda084c005188d03ee0028bd281eb00145c840f1800a3142075c0051891039e0028bf081bb00145df40cf800a2dea051c39505be00e4336953f10f5027e1888187153d01a603496a2807360bc16f809f0072033c1de82df053e080c1cb86bd0566091404b80a280730b7c04f8529305e00e4b06829504665b3201cc09f305e0b7c06783bd00721f0c0d5923e8073027cc1782df0a520a7c9c48203052a079c92c8039072a07444808d9122f2312a01cc2df013e14a401c825508365b34bbe8098807360bc04f82df03ca0a54101938b0cd60e5c01c40a384064bac20d801124d9027e002809f072e028c16982df053e4afc0388069056633bc3bf989f00ba3e2a04fc29f05be080c04f828d2e0e1c9206ace670c7e417a04fc2df305e0a7c1018255013e344cbca92c53032074c0f2938b0cd60902067c2552dda4752064c5fd2356014a062c70f1f8503061d6819e817b181c00640b18f361e7401d40a980de125a016c3f305ca0e9c90b9877297e38241e283c7005a078cc25888b06624584054811d0f0a01b4a6a85590f8500b600292171c1210641d382e5005a02c403f8709017a0b547fd90090dea2cf460197f90ff902f60029750816300b490b84191c120ffc1d382e50e120014ba8800505aa3fec80486f5167a300cbfc8821112d02a68e292e10f0a0aca016c02300160e84016812901020bcc42986a7017e066c0ec40a3804600b417986968127001480b8e551eee06740bf82d2811b17f4b24405380160204011967301460234058860719e600343e9805301262dbc17c835e8127028c0058081011a02c4303800d0fa633cc011967300a655d41f28c41181e1cf4a9182db08160bac4858911122645ec42b87ff0386051c1d68199033a040c03f850106360934075408d825623c429c81b52b225f6405483bd018202340c9957701261df430740b1800a008cb398c3f0bde2dcc0058081000a0fb4bbd82db0dae17c48c58457176d028e058802319e659cc05184131dc22db44358b3481630014b398023001602045b98be9187202c461f812b06e20542058c6db10de19c2054d371032e4efc06085e2814b00145b98c392af22eda046c601025614e4ac8880b0dbe177c0cc8161018d022628294648107249406298330d81018600295668047002c04080230756177c704806080cb0fec34f81d905210186345864f005e037c09c4023801602048ac86a700c20014005808100461da4bbd4023800a008cbbd40358bc600bc2ab859b033a123c24a402380160204011806504aa1a9c1fd860b083e4e8c3ac852f0b325c4c2f180350271019635383fb0ee2058c27d87b9017e06da011c00b0102008c3b486a722b2017c030c5fd261e019400e801f0c0e188431a852880bf0014bbd402381be002c04086a707f604e42f1859b0ba21ee4218802300de1a9c00580810272178caef403584aa0fec00580810342107c9d187d5257e22b437f933d057602942e0894b0dc2180c0f74023824e)) (q (ReplayFast.packedGroup 6 0x516427a926482a7408c0a9905e80c701cc031903482a7061c0c48f57069a399a03ac48100e500160b38163000a054c0618075082206340ac407587e601d20b3c153000a030c0ea840d051a0562002c0c302ea062c12b818d02b2030cbf481670dea0b540d394ef0e36191ca5b891d0d9a02ac268881525c600148f7418d851a054a0c5c0c302a60a74143816307e600a448c891d29de0a420b1c0c32cb2062a0a9c0c302b6069c19582dd2302030c202815a829f054c1bc8162829b13341688072825701e49ee40e78f7e01ca067c45d00e501d614394c880e701d4b398073185e45e4619818d233e1732039d67300ea45e4619818d09fe074c03a96732cca20848c480cf00e604ac1f784e10816543439986d502aa61fc0818893105215d42fb95030376116c2b78c2c80cf5bcc03340cface601d4615818d0bf645e4ac6407581ce01cc0958075252a05340678b5122f260ec5f9414d80e602d4095407580ea039c0398455025501d6073807500e604ac8bc8ac52cba60ec53f40cf829a039c039812b073e033c0a796152cba2ddc44a97651775053e1cf80730256039c03a8abf2bba29fc44a9765151d033e0a6839f019e1f2c039812b01ce4a5405591ef02060fc403a814f04162b1455f81e70bf618246638419058a49fc3b395dd03a6110c0408a7f04fa599429986dd08da150c41097d51a05053e0a680cf0f9601cc09580e72c2a313420c965d08860b945bb414d80e604ac0738d05019e1f2c15840e7902645ec06780e7029a0b1427f82fd0101053603a814c81cf033c409917b01ce15d40a740f18ee227ac078879481cf204c8bd808101ce4a0c0e940e7819e1f2c1c987710f2a039c4f580f18442257a073c771058a033c3e580f1102645ec5f98819028e139c07340f1902645ec06780f103e602040a7d665134a053a0f9c0cf00ea2b04b3281d309fe05320a7c1d309fe053a078c0cf0f9603c40e9807503e6082cb4b881283e76244067414d8f5a2b12078c0cf00e60bfc03a83930ee21e54a4f9547292217ec11c831881d70e4c3b888050f29039e30383930ee216642e887b90bb60a6a06ed7953069033e03a814d00e604ac01481f3021647bc40987c722de5474078407580ea033c13b94d2819f1f2c03ac02d019e01ccb2c812a80e701cc03a80290f8e03c4bb289d101b901ce03a9569055601cc30187cb293e053c0e9808107ea554ca9d8cc880eb59cc03a9179186501d6b39818d0c12467cace967300e61bb43f5915916d501ce03980eb00ea01ccb39818d1bd201ccb39818d01d6039c01487c70c5603c203ac45101b901cea6887cb2ce60ae4b398c2b053a17cc184805b0bfa068406483350a5245e42698c330c123c1c03988ad0bc214c44f988671052242c6c381c080e70fec2fe801f002601cc03a91570862412c7f6903706460a3ca41902712c23f5219ad67318565a045b54145828a330a184d4d10f9659cc36a8c2a85fb59940e942ef85ba5d0a14dc7910a4e1e520f3c29b029906ee61596db185d053e0f3812b0376053ca578bf2829f053c5628c4f05de271461942ef829e2b14627814b01e2079c09582ab03a605b41bd8644837731340dd8c4f029e2b140f3812b0bde169407885fd0f964f04155810303a64f1c205862923ba326c6448bf30e9a0ddc39994ad0f1e0b36116844083cf053c5628c4f03ee30cc12581e717e5092e22a84851025079e1cd965916fa0b9444a85852e522f020a7c14f037759cc619414f81e2499c13b80f0822b171cc44410d82ee082a002c005029e058c08a81ba800b001408681268257079c5949673163204ac12581d32ed25994596882123120b34abd988f1602609459242cdace62c6409581e71652092c0e99769165a1f241ba424b825613fc125428b8af241020f3c1e7049745e459641e7ace60b1458c41d3ace630140e981e7161e55a48bc8c1483cf17dc0f38ba305162d7c05a82cd04961b5c1f5428b83ce2e8cbb29673180a60ec60a41e783a659cc60287cb2cb2529c5af41b588f239e423b411d8f0e1b8417e411b85fe046c0f381b5023a10141f4970b08565fe441096a4836b108c029411b880a0fa41bf89c50236335caea81b510e245ec8b781bf028e0c2414580fa83ff1cd417781fe86570cac0ad83e1024d0cae1ee83e7025d0c6e0ad812f260e06e2053c0a707b10c2e061895b02b5083e06182e0814b171419583350c02180c05281a9018604a60c8805f02b605841f4841d06360b5416d8119007204da052c05f06560cd430185c50b8e014c185942102521be40ec820f01490cd60618334865706ac19580c302b50cae17f832b00a60cd609797e905c217fc0c8432b835222740dc86010bfe04bc192d7e903210c6e02f87692d1248d218cc3110415059636c8164862304fc0b8430fb12e1eaa185c85300a509a61308268860b0c1424343078172184405a8b1a860b621c02b965486073a843878ea286030e6c19842fd8fb244ea17cd777282108de349823685eb221431042f385e63ecc86f817d1d110bce1798fa502fe39ea179c18103123922174c37d06fe07520b0c15b0372117c0e8410d821a058205cc0b7017204c2170c15b025e608c0dc42d9809a4cfa16bc3890a950b4e7d38e7d02fe439a04fce6f0e66040c19b8e6b1cd2154404f42d1920a5d9c25784a52229) (q (ReplayFast.packedGroup 6 0xe3616f97c4835b1e741ea83d707860e340d689548807150451e440185c201cc886439d873a3a621f8cdf51bf20b8463d42f187261f2c1f8874905e227ac3cb822d06650f0635e83c087ff3eec2bd9126804755fc01141b1853a0b5410a8709036106e60dc889d02b50fd60f7870687db009c02f42818ac25172053c0a7050105ae27a80570aca5f7208dc11b025d0516689979502d504f601280150a720aa409e83f9028907569d884950c6e07521e6c337079a505a1f5d1fd146d0d561aa8e5d20520bec81c435586aa01cc180902487d342cc85a82e9216d0f1695f88ad0a2d0ee61e28dc887031a4c1c0439b873643d4740830121dd0e6e1cd807305f6444a1cdce8705d23a321ccc58929810dfe30d84d6835723fc2b2801d8c6e06ac00e924686db4dac809436980f24ba40b842658d7a05320e5d85d07c6072a125c6d714f90926733903505f641120f5c1e71d2a3a0c18c8e9a83cf079c88182e12215079e18e8073227d072e8bd88712c95029e05385e0835f398c81f830120b106ae31c847109bd05960b28130826f397417e8e58823344bc88080731d25028e72f839b1cb901861b3861b06d24122002d673000a072c0148399025e596409b826501460462002c7a9025e0f3c0308445000901863d483cf004e0184097815b049606aa030c36d018601843d483cf025e06bc1bf8126835f06a40ad81e708a9046e085800480c3018409780270bee06bc124811a835f06a408c815b134206aa030c12f004e01840d48119035647d44109189236a1cac09b406187de10143dd842b10e61cac03081eb11d606ba097c12d2ce604ba096c0290f8e45e4096414f829e0ee40d443e5829603b20ebc7d703ad049e002812687bb40dc81382f5209105461ee917902a10f861ee83c7a2f20f1a1eec7a907a50f6627a856487a70f1c1e7988f04150f3e1e380290f8e59cc0d4407580ea41121e3c3c72ce62af21e3c3cf078e2a221e7c2e5079e1c2454c88af01be0b5478e43cf886e05421e3c15104a2596453a43c5877620321e0c0972cbe0eb43ca819d01c21dd21dcc14f03a20dec0ad43b78a7a15b21d8c2dd05b629f21d7c60730d90e8621a88ab0af615dc7d8439d9d3a0c64742439b8632395a1cace991d3a0bf474543559cb20ba472b431b85b604c2168c1cb05b600b401487c704bb45e407a41cb87120b740e58029071645d4051810883970e5404082dd0186014c0e8831b025e5994410881505a206442ff918905925da408482b12c3e0e2c29d81cb0d9a0d5433e825c872b0b740139179021107a610181e88017002c040438b85b60b7409b438985ba0b5408c41e985aa0b6c0f443878c0e49921c2c63709290e06010835111ad0df6185893886f3395480b817f1eed019e20d806686eb26b42a9428ba0b60a2c7c343718f0218821afc35f20764154174902a86d3409c18c904686cf417c81a831920d10d9602681b486bf0d7c17e831920490d7e81c82f520510d3ea4f834b8b8e1ee4a4c8a3c868341542bd8f80867f0cfc30383310dca12ec15f433f8c0e189431084bb2e390cc630383308673013423b83358bf26082198c5970b8e210ca4f43218c0e0afc19082b2864b2224878421b84363e02191c49b08c9076e24d81da80e712ac039431d895a01ca18cc4a900e50c2e2d580728613129c0394301894a01ca17ec4a300e50bee250807285eb127c03942e9893a01ca170c4af00e50b4e357807285a3253c18540af881602ba008c41b00210b161f883008463009c11842b9875a35a20e4c58d0391096e1e1825a849b19bc12642b18bee1f9a157c5fd236e0124483420fa76261cc04141618cde23fa09dc01f0275012e49d9300804f009c2a3879f0f8a012c3b49547293e479c13b87b900f2494447c878c8253037c77f8e0705cd009eb39804b0c160b14107805303520abc0b081b90252206c2f786ed22b204dc16d8026855f0b1410781a1014a1da429c8832841f0b1409782af041e15cc19242af858a012c17082c50096056c09781a90216182c3b493310a72029417d414f85d2053a12bd1590415046e08d82568097012c06142a58e8e0aba0b3c16705a5045699885390639012e30587690f8a13fc15287b30d7a0ac430e81150a9a012a158c7690f8a0a943d986bd312214a2152c7c531221da43e285cd078a0eec1d182a5066208cc0c642ab8b6201ca14dc7630e7d0a462fd82951db2145212ec25d2aaa00ea146d31504cd0a0636485e083f303dc0b4877125d105be07b87cb0d7a05bc0c783a904fa5fac35197a282df05bc0fc84cb029a14946cc41f98f9603dc07080790f2a0eac0fc416f8f961e5c1d58393073e05bc13ec891055605b20b7c13f02de17e447942778c0e0bd2134c6f30671021e043807284a309a4379820b25b6149403982512a8624843f28cf9050109a610591592ad22a2436b948707da274416d80ab2a922a62128d56904a20aac5584251aaea082c8ac82ab14f507ce67c807283a71b9c1338ecd0172074a0f3d2ab04a1075696a930e80f71aa403d86072435074e1348b84832f49247cd819d245906360cf81710415060e4b2818d0305043607c80fd032e04320b3c167031220b20ddc14b1c49069e3b082468107020c2678072831b05e40c0817d1c79062e82590490e2a40020b3ce8d0302392a0b1c00324b2) (ReplayFast.packedGroup 6 0x17741eb85d90ba6172c31083b50416000c1ea87990216043466d80dd027e4e3c14c8c6d00a6074c6488d4301ca34a4b81843b00a1043669d818518d9042e00285dd07ae17642e985cb0c420ed4105837f0f361e6425d84c1021a5e44085811b06a64ebc69d8da119b635244d68d45062a07c208dc0050ba60f5c2ee85d90b9618841bf84bb076a082c00183d505320a4cbca8235260608241d7814482171b9c6a1849302ca042c66d410d800a082cbf580f708060286050808081ff1de4065c98b010102860a58cfe80d349449ae40658cd619cc3c9405f83b203d201cc0050c0e48c40a84031800a455c01882070406019401c806901421ddc32487bd07f6032c02f82191b25028600283fb0bfa06843cc860901fe113a02fc0050046032c105820503b2080c0b6820707f617f407d8217044a1df4bc5805f2d22048c1db4069800a00c4101802300ca05b41fd80f50196082c050978b042e086407d4065807200c4103820505be1aac1fd8255004e1d8c032810d00d2046c8ea85c10dba1ae208dc0050d5600c41028039004e019408680690406008c1fd85fd01425e2c10b97e7000a008c06580fb0415043610382df126e1f3c3f980050006181c2fe8371048d01a6002860700460fec2fe81a10bc21d6c15481d9310101960028607040e081416f86ab07f609542fe81a104321ed4bc580650a8248fc050986b1aa900e601c80f5000a181c01882050406008c1fd85fd03b21504bf385988073001403480310406008c0b6820505be0fec12a812722b2082c0c1810d00721af408d412780d200c410283fb044e08643c987b52f1619cc05f80cb0dc2192401493ae8237246c08d410d8d06366466c4069806208141fd8223042e08943da978b0f4e5a4401cd21501cd00c600283fb0bfa10c400280310c0e01a4096803900460434991923125ca04940938005192e00c2086c14f00d204b4086815702b35d743a08189030239420abc0050062181c2cc8069025a049e3bf8126821b0014018802308d502cea7a8004806345640028039004605b40408069025a082c01880050046082c057c14b010100c60048e4d00620c2a034c00507f617f4034843080fb250c03e92cd1ca101f60c2817f1e7d01a600285fd00d2008c01c82df025a0fec8ac81b70c4a4c3c105878b04820a3c0ab4069800a008c01c82df025a0fec2fe80b30d7a1494120820b000606dc05f828f00d23b64477855f096601f4136988b021a020203ec005004617f40d0807d058205b47f8815880d30014096802300720b7c35e824107f617f40db828f0006082c0d080af00d20b047f8815702b3181c2f04157810205b4086406980d24afa086c14b1eea3e0438a8f82815f001401186bd07f617f40db820b0b9e0434235862103b202040b6878100d2006c78480af0af6390a0a8c2a90b31053e002802304ad04b616f812c826b405c7bb8579202504b600283fb04aa17f40db93ff057a107c002813507f617f40db93ff058204e409a8039025a02048f2898a827301bc9ee4135800a00e409680230bfa181c09780490552165c330930e825f00141fd94f4825b001401183fb0bfa33dc104412785be091208dc59b05e60204185837d05f60c92084c08102da22da082c57b1f31039e26580e681f7002408240f5a2ae0012066c6850681017e02f849701cd017e90d84ca805b004c9e1400f802a004c023800e8053003c02387a701a1001602f8151000a00a43e38005019a04bc016917901e903361688005005203343e383ab1ace105c06f8709042a3c7207ad65901e9030e241858302ae1602002c029000a1f3202fc0c3000a017c061c0c30212049c08d812f01f602040ba814b025a04e414385f7134104b609a839300521f1c20a81090186049c09783e702360b2416d812d087a1d342fb83f3061e03d209ccf7500963d0a09ac109005203ec04080c3024e04bc0a587c703da2202084c0c3005203ec0408175014a04240f7816d1eea0b6c16a87c7027219141bb813503ad03ee07d802707da10541c98109025e046c0a78287087a0fcc2b886d704b9053e14e8709042a4672096c415059210f41de83f303d20dba084c0a5071d03ee8bc80c3004e05640e1837b01f60bbc08440fba2f2009c01480c302b2070c1bd814903da06c444080fb13a204b209ad769054d029605280cd04a21f2c448827d025334440404111af4a4a02082ce431ac60de2066c285014b0a1cbb280c305ca0a7401480a50592037c3e38f0101ea09d40ac4039a2b200e2057cf0902fe3bd2052c43b0051014e6518d2a801301fc1bc817d02f5001600280270102030c3cc87a90342014c1e7800905920b741c4838b0372029420f915904aa0fec1358135029600e40c892df0eca05b436a827f27163e0a004c7a90186014c1e780270102072c3d480c300a60f3c0148027010206e405280090252030c3d48053079e0f9405580cc8013052c0ad814f02da0744b278f751eee59943ab878b0f0e20847c083f5045208d47c3918906163dc47219825006e064435b84691ef1001601380c3025e001400482dd05a207440ad81a903de22e2004c0c30656001409780270102460c0cd81d102b659940aa840b2cb20bac057882130fe20548c497f90222041494a91a52c3e53e429a80ad0e6e1cec367875707660022203c67508f9)))) (q (q (ReplayFast.packedGroup 6 0x1b7429441e39f9e3f9411b900a819f018404b806582ca02fc29440618aea042c03081e3046608ec113877f0f0a43fc86d8fd5213208dc87e4061812e049c07f80650216050c0678061047208cc7ea8669209640041f587852f0d034e069835e847b01443ca40d38efe166a067c09709c207d4032802b02ea09dc11c82331faa409c06780d304c20a543af9707105e492c793857503c9034e04b802b00ca13840fa8277047208cc81380cf1faa15d40ba80d312520a8c11e875e84ef025c27081f501160a3c148926304ed0a4604b84e103ea0a3c045912921ee0ba49319114851f025c27081f500ca00ac1479707125213a418c90fb0e1e43e2147c09709c207d41478f2706323ca2147d0fb21f21c3c87b427784ee0bf418c90ee82671084099423f824608fc1f880150e4d0a1605f81a5239d065618d96ad0685030679482e11c6901960a1806502fa0a140608083031e075c0938597032a02fc3e1835709290306085877f03da075c093859500f2075c093810b0efe607c2ca4065821601943c28143018205f405f840703c705f404b806080cb01941d6817d017e0cdc0f186e680cb0304093810b03ae01943bf936b0b2901960a1817d017e0304203806101820eb40cc817d017e050c20384c70b261e4c032843e850b015c92f427f824e158a13ed0e721b60ba486e4277a1ea444c17a912884eb091429c818f047d0016201800484d70bc400241d583aa001212ec37f00090186030800484b70d940024257867e0012129c34b000909461a78004848f0cc40024245b1160012120ca3d000908fe19a800484630ce40024229a7b60012112c387000908761d7800480f701ec002416f82de001205ec0bd000908661578004842f0a44002421586420012103d20b000908163fb800483f7094c00241f184ee00120dac1b5000900ae015800483df0c1400241ed856600120f4cc6b00090766118800483af0afc00241d3856a0012046c08d00090326064800483a30ed400241cdab4200120e5d1e70009070e28480048373139c002400d801a00120dbc9a9000906c627f8004835b284400241a998fe00120d3c1fb0009066ec43800483233b640024189b10a00120c2d57f000905f6987800482f74e740024165a93e00120add5470009055ea4e800482a35344002414fa4ce00120a2d1b70009050e9888004825b4b6c00241278c0e0012091c5f90009046e3048004822f1494002410d8f8a0012085c62500090426310800481ff187c00240e58c3a0012071c61b0009037630c800481b317f400240bf8bf60012052d03705d2409a050c2fd2091014e002860713521dfc08a40518f96001201bc63708f500a61968c40804754dc0024003800a174c2e586210bba0f5c2ec83b5004600dc21881b7009e00a4b4f91b3308a000c3e582e7102e34a2001c005079617741eb85d90ba6172c310837f00061e741ea879b0f32014410e82b9058e1e041d1839718d200e406e4051857a1a641614023805200dc01183a30061008e00285cb006e10c40db85dd07ae17642e98621076a008c01480050ba6172c31087810416013c1d1839700a208d402992e5246204940b64053800a174c2e586210f321c242ec86e5059e06ec67f4051872e0e8c3c080df009e000c1ea83d70ba6172c2ec82930f864e3c97283170dca486c0844029806e0f2c01480a51acd00a6002879b0f3a174c2e586210bba0f5c2ec83b506fe00dc3b08431036e013c0018053004602fc10580a1011e00a402881cd25c9014600285cb0ba60f5c2ee85d90c420dfc1da80510415028612180fb01ee01dc0ec4053800a014c2e985cb0c420f5c2ee85d906fe1e6c3ce83b5006e1d8421881b700065a84b4f82e72366611405080d911860324105816901f5036600283cb0ba60f5c2ee85d90b9618841bf879d07aa1e6c3cc83d1012e12ec260821f19860b1c2b491e30e061de406c8a0b01bb05a406540a1800a174c2e5862107ae17742ec837f006e0ed400183d12afe0ccc0d6820b0ef205a407d973d0976032a029c0050ba6172c31083d70bba17641bf879b0f3a0ed401b87610862000c1e881a7047e025c25d84c1011e014cb5080dd19860ccc3a38779014202c206ec79d0ba6172c2ec85690ef2071c050c595040e020440b87f080a700142ee83d70bb2174c2e58621076a082c01b8431036e013c1bf80bf0f4e07349728051ae7a028201bc037075a001401b85d307ae17742ec85cb0c420dfc1da80510f361e743b080030b96176404b82b9033a014c2b4879308de038c1c140538eea1aa40e34051800a00dc2e983d70bba17642e5862106fe0ed4001879d0f360f2c1e887cb0ec201440ce819f028e03dc029807901c21e4c06e82a501621184245836f02e503763cd800307aa050c9d7804f05322174b72872305921e64786826708265c641838c9080a7067c0ce80f701ce1dd402b83330285014600285d307ae17742ec85cb0c420dfc04b8037800a174c1eb85dd0bb2172c310837f00060f4402880370976014c12d83330092037406b859701fd037600183d10e920cca029c3a300a100de00280510bba0f5c2ec85d30b9618841da820b000a043466d82ff0ba60f5c2ee85d90b9618841bf8d3b18da014c1948d491b42199c01b81df1062495408b88df269234bc25f84b31a7e23646994051800a) (q (ReplayFast.packedGroup 6 0x48e030847f024e048c29c815b273e09140c792f680db0eac036819d033e04b40b7852882bf04b4294824f023f067c0b7819c816302c408f414d9ac2417a09acf77026a15ec9b588a30c66006a0a1c143017e0c2c1bc81750102049c07f809d260601249b78661003e48b4809890705d25be20a1c379061605d40a1809d0101050e1bc81f50a520de40ba827d00de4dbc9814105882a4cba001c3c3000500b6041802d029903e632184670535034695d8105213503067798f23030e3cc2054c1db23f20c8a01ec7950f2e530401e80e6814303047934073809a01cc05f817d0102075481b9047014215dc2c7801a80e701340fa84790c6e050c054808103ae08c45138d8480a708040688144803b007482b403582ae00d4084401d9cc20c0400e903c808305ac0b0403780ae03e4483983c803b00dc00e845b03d500de34d801d262e3c240398e60803b00dc00e80530082057c0c69237215602fc6a0913f226213d40c9906d03463e6c040857b1f95068e3498d410aea049c2f0858b1f960d440108839101e22fc9ac82111ed64ed48a3418d82be00dc00e80531a8261cc92780132fba089427a814282bf0074885869b288e3ebcc398575246e427401b80bf00a635040af858920da0e04390910f0f0a44420afc1270536136435d803a806f00740298d41006e14a487c40378962049c01b81b5002a004c923859d0c6e11d42b181ee80a7385c6eb866f039d010600e8e831d3619bc34d80411a7a11e2020c66f19063504c39924f002611ec11284f500a500766a0801d1d06320c74a8e9100823a7c9da8e3f02be02fc27a8193246e41b473a818d0aea049c2f0858b0a22393a0afc67902be11e400a80130962167413f40419d22320c6a0804120da065617681930d4a530401b9247002606d20c9c0bf09ea0e62020ce951d22320c6a08721008202fc27a92371cea06342ba81270bc2162c09b8e4e831b02047cd857b1c9d01066418d4124b239b421c8545008238fc2588127006d007600e818c806f06ac7f9401d85c200745ed8f2e803b0b848958e0b1a82049c01b81230a72178427a801d08f20054009859c806f10e491b90a7024e15d47058d41017e13d42f085890b1641b47e28351004220e440793591ece3cbc02b8037262d063635681e6830b14e4c1e415da25e3a4c1809118826f1c841c041339a720bf46984131873a10048a0831d2211047e72f9055060240ea074c2010dcd026e49d9296812314a404d87c3092a026c3f7809081371f0c04d818d292a14a4041839b0efe1244a2381ec81371e2c294814d0106026cbaa40a3814603a4170831d205103a682a8073205502c609b82e1061240e2052d06320b20b84731402d814a00b492740a5814a12c402d8539024e048c1f885e1003a11e447f8013047d0296003847503ea11dc31b8d3d0299027609381231011026e0a184b1041d02460529046807b4ed40cf4035817e11d2015c06108fe049c05f800d005614e44058245035a016c08f402b81160144015806108fe022c01e80d28057022c01a815d00d6063c0158145018e14a2045c065021500d6030847f007a0d7c11381930aea1dfc3c2801b006a08e411981e307d100d6093806108fe00f41af877f0b2a075c294818f0f0a0dd43e9819302ba051cb5c80270116024401a408b80fe1aec35a803b04be022c376923f22e25c4461180ab01d1022e497944105ba1b340ca403d875a07d405f812702fa13d402d875b009a00f4045802e807b0184026824d03ea544c23d9459234602fc0be808909ea016c04e80b1007a0bf401391e32ec500f608f81990e9a02fc0938655004e478c01e80c9034500f604d806108fe0904298857502ea06141e696cb26f6037c14e8fd920c23b2c7c0906520aa406483181c504e2077401e868d0d7e04c4415882f04c60fbc3e8853724960d140ff81e4823f049c2f1858d050902c602680b0813b07d4036c0bf024e01a6028810880c3049c03080bf02120144034406180c2025c048847908ee0e1413a406980c2025c045809d023e09341d6806900d9047e0a1815b0a7214a427a81d080db018404b87d30116024409381f508f6516405f863702fa022427a805b0eb600bc2ac87fb05ce01b2034c08b115a047c0648068823f0eb40458061013a025c0488127031e096c05f817d0212097429c81c9016309348d1879280d3049c06f829d011622b404883ad004e018404e809702ea094c10a8251033257a412e93b500b614e40d1824d08f60bfc3c991e3293202c410f8069053e1c4c388911c8163047c16980b121c63edc94490a0823f427c88f90e12fee3ed2058c2d30e1e439485192891f7101a686190bf0e1e4302030c3ad004e01a403080970fa6022c04881f1016202fc02d811f06be526424a879302660f140674133824e02fc27b875b005e0694142853f0b1609cc0cc93af107e1a7c09940b1816201820f8c09700a20d9a08fc1270a7208a408f84bc819f3c0c78483191e1502c604b852880d308ec1b6822700d20a749b580cf1fd602c400d40cf8efe4112058c5750e9a0d2434981fd107222fc3ae872103e21e1482040698d761ad40588239029e089c1198061012e022c04881270aea033c071877f0f0a01a400d875b005e069412e853f0076078c13b84dd124e3fac7e98237208109de40b853f012e) (ReplayFast.packedGroup 6 0x486c3e186c2803b0e843c088448033004c12b80190246042a00cc013024e038c8978f8b02e63a4c0bf820a8027006400983ad003a013404c806b048e02044c5878100e90076023801306bd006600980470161004e023801300324ec40514019803a004c1d183ad003e011c219802d03b23e6c9d9924900b6006406e8161027605dc02b402d8a52007a00ec01307520e5c1d6804706ee2f6c7cd93b109224ecc21686370c820e3416480810dc6007401683d304960f8c23188e114f500b618582cf0296031200fc047003e004c5ed80a0803f4ec4009c047075a004c00f802d046a10cc0379777040e042c048818a805b004c023802d0026056a00fc1d300270e5c1d183ad004e011c29480650f021e1c02d80430026007c01b84f70ba201e4051823505f2198201bc047004e0eb41cb80650f02016c1d185290f0e010c009801f024e03e401b8d7f0dba08340518661002a036c0674037808e009c1d6839700ca1e0402d83a30a521e1c0218013003e02fc28b83270145007e29480bf024e10cc281850509ea085c3ad82df0e1200dc03c801e80af22bc05240378e1210cc0b4801f814a00dc4574013875a0e8c29480650f021e1c02d8043072e007c03c92470c6e004c02b932308f5015e02380a28027011c1d483ad00ca0e8c29487810f0e016c021801300ae04fc05f8027046a10cc11783270a2e1344137837517160a245b7401f808e0eb403283a30a521e043c3805b0086004c02b813f024e007c3724057852e09cc0af401f8a520eb41d4801f08660c9cb88401f82ee00741e983b12e06092a009c3ad074614a403287810f0e016c02180bf07520ddc8ac8057003e004c0378079062e241c05981770a0e0f6c1e983b1003a5464125405780ca016c2948127075a05848ac83a30f021e1c0218397248e09cc02b86e50a82031cb8840578a52049c0d080bf0b16097427c93231211010e05f81270a7206e40928285008632da024c149181d00de0938599037200dc0bb4047875a1e2c023878b0115011e1cb816d003100d604a808f005d00ce0c282408043006425d810a803300d4019810b004200647c58047046a08bc111817500c6249c037977720d23fe48078fe320ea0a84769404782ea00cc085802100320104024866100c501060208f8a806700647c58033006a08ec020d02302f23d5a01ac01900c20f82019c01902660f8400c823b1f16408c0c0905e8043006403680190866054405f8109024e053a00cc01902ba0464010912f226a0b847494021b0e6049c0db80e5017e001a00cc05b1f16006409880331c263a648a08309223600d48a2852909ea140c2829237003a3bac8548021106e49540ee908d1e6606441128bda806b3a64184911b1c260102019c019006600d41ca82e10602448201ac0350262010602d8194806b322c1708e1e806700640988f8b006a15ec04081270b364cc40c882970112007401991a3002648dc931804106063a72020c2e1211e3bb4856866304e20c4a019c0350af600ca01acea705c2452a019d23700660b848568137229100ce75281351ced006602c847f0492006403e815900ae5f7412280810616011c3c191448033016423f824928a23e2c00c80350102011c8a2877b313e450c019908d045a0d62019ce991dd600cc131834706b2088485440358cde049c01a401980b211fc124805b1f160c042bc8c8b0102049c2cd82450f061decbee82d91d4a010472081630032027a02ccf8b02ca05f40c48e8b049205fc02b80591eca422c0c78081031a02f20c9c03d07c10636745817f0319063e7c5859b031b1dec00c912483130594009925082fb05940099251223505960b297dd02fa09140a7417da7865f7427a805b287261cc668822482cb14a412480bf02ca61ca023c57f0aee3f2200bc017008e08620b9c12703f505ae1f0809b06be089c119823b01020c2c0b5837302e61dfc3bd9109211a43ac88d90a92286011426a4173867a0dcc7d98fad1f523e3c7ce877b008a4d143ed8fc682d70204185835f044e08cc11c816d015e3ecc7d68fa11f1e3e7402286691f7a05ac41b9255121e50cc3af8fc51d760984283931282d7520c14e875082c30684282817b028a0fe41ec830c80eb01d40404069817e01a20afc4950145056e05f817c81e30e7c07841358af604da099c18f00c1048e030819d024e038e0eb86e4812f0184aef4073826a405a030c09700e611fc03093b080e701cc294802b010201b4071877f1315038e0398529005602044c583ad033201b403985290056020407180dd00b60d7c10d813309ea17841ec955880e701b4091877f00e60f72091c21507420202036c06d0216048c25d814f823e0202091c06d01024ec408fd05f208a15e47c540bd87fe446a036c06102ca11fc40e403d807a025c05e803d029e047c03693b11e0a3c2c17e8f08823f0b8c06f40bd829e08e401ec3ab00a2047c05e806d0079047e1d5811e817b048c05e805107561e440cf819d02de4ed41aa40bd829e056c05e8391033e0674028816f049102f60ad806d001601441d5877b0312067c0ce80f7017a4a140b9415b825a19bc25f8051050e0b8c01a81a90dee06ba091c123097204b2091c69b00da615c1b0406d80da0144032812c817b0144166406d817a01b41d5815e80db01b401583a7024601443cb868f03e1))) (q (ReplayFast.packedGroup 6 0xff2021c087202e395451381428083021c0a58e5d01363dfa018d1b1006100f636287028067036448440298bb204f200bc0d901d100461cb8010801f003c00b40218e520a02001c0031a6d007e01e80c8801702cc0bd804f0281001e1d4800100a2055c0289801000200a411e800b042600840288797003e07ec0c98007039a00f407087ed0d1e038419d88030b221c240608269057602dc7578ea91d663ab498f8eb08017064c005802180020144014823d0f2e007c0c98007039a00f409f922d065e19ec96e8243012a00040b78051039a00f40948021006500a635e801f803e14a4096401f800201a2003c00100a200f40038771047a1e4435d801f041607ec07880eb022a1ca43a5401f800201440038771047a47dc08a801f00a2001c3b8823d0472089c082401f800200f402881cd000e03c41884007800e064c02881288017014402040078326002c0b88001003e014402181fb007a143c00581b100fe4da426084c504f247dc014965101fa0bdc1b58229000e0b24143822b058a00043848051039a064c022810f05763db2022c0b90221007e0008051008607ec0f4801f00d647dc35e9651243a1b42021c03d0136007a014c2e304060ee200fc19302e2002e000803d127601440e6804b04d6035a003c27913d65ed2000c1270102002c06e8001007a049c003816d03260e4c02640078002064c0a58006801704b4000400780a23e2a000c11b003e049c000800b0e12037c00382691e1d001e00f8007023602ec0e0917b10e234b2003c11b0e12037c003401f824e0004005811b003e00a42028b2300862dd416d80b5008e03b2021c029080a046c00f840b181e17542e991b10236049c000800b164617142e7809701e6051c1588821037900a6000811b003e01140e08821102a010c2e9805327d200a46208c0f2bba019c5ba4053824e0004005811b0382208440a85c50b9e0ac44004029824e02040aa833d0002046c0e088230fc620848c4881514364fa4014853304f661fc94a961f234a47740898107015a1b3c36987210185011e0a38097000101160fb8043824e0004005811b003e00deb398b22803f104c1e48001082606fc0a380968033069c1e04007856e3c3a000c1270b8a173c0038001008a010c009801900f223ec09592e9243612242b697d70c6e1904259811c8033001c00080450086007c01b8053002633ac00c401f824e17142e788a3003e15a43c38020808700040038037024e17142e780472762228c25d856b069a049c0214047808a00040038037024e0da4023879701ba059a023c1830ace020c06e8158808b00040038037024e17142e7869b26d661cc25a921b0ad201e43c480fa803f049c9ec4001800e007c0008045003e00040238007006e049c02b8171032e48b490d921d0d661e4a02bc3a3003d014e06e80d4808f049c003808d024223ec01b8045074603ea022c12727624dac45184bb0c6624fa000c01f000e00dc0938001011a048419488fb01f64ec425d8043815e3df2000c01f000e01ec01b81270102000449d816d00f223ec0708f9b2c62035c278921b02e20eec32086b309765d0416b822b2f8e062a000c00102ee0ca407d400185fe01ec09393b126d6228c25d8633270e042c00d86810f0e0d049818073065e5e8c3ea8efb0cba5d3c46f88dd24aa1c2c0ef8001008a034200fc007006e049c00f8047027e010c0bb9303276212ec3c3810a8087007c003812700f2010a023c01f006e171402382010366014c0b8817700261e1c0d3805880a7011c05983bf077617140d98201003e001c03d812727624dac09c84bb27fe042c16382e710d1011e00f8007024e0c5c021d21b0c8618dc3a5401f800e049c0408043008e0c5c974921b243a492435987930f1a037400f4047800e00dc09385c50b9e02cc0d983bd008e05dc08093b126d6228c25d806f018e18cc00c8792808f001c09380468087001c01b8127027e010c023c16d01c2337c7cd4043824e05dc98193b126d604e425d82350fbd001e00381270102361400381270102037408f4007824e05b4003804701ba013401b40078086001c093893b006e042c02b805b0e924c04029405b824e173c102834d0e39015e09385c50b9e58c40f04043800e049c49d803701ae010c029c12702da0e5c02d90468087049c0b680dd006e0e5c026400780a6015c0038061022e010a030c127000e05b41cb834d0a1e00dc784805ba02a061c7a4400780a6015c093816d1276016c13280dd022e001cc2f878d06c61e5a02dc05300ae049c49d80370b8a132406e81171212016410092e52c62013202cc1271161015e093893b01360d54bee80b080a7015c009803700a6049c02b809b006e004c38e4057824e173c02b834d2fae010a02bc12702da00dc023871d00a70374026c12702a5011e1b181270102006c0268577008e411a026c127010240dc023c0dd0299010e09385c512760d349b48025804a014a01bc11b078d00b68bc8c3b004e02040d88c07021a046cb328821231200b41d281570cbd00b60648b1b0bee0fbc8bc8c3b0362301c01380812cca20848c487a30e66102c0aa987f020659645b6810d0f2e1e44c4f97f908922f8a003c4bf000d0076376917680330eb41058019010200743b9801f8f02006c7be857b208d007600980190102007404782350272) (q (ReplayFast.packedGroup 5 0x1e0400d800705361234245819b0dca17442a0805f0dce0e8c01c800b2dca01541df867f1e1a00ec133801d0d95001e04080af0682390c7bf8f871ef2033404286b6800b000400c800f01b2042400287811086032a002c0010032007c006820b001e002498180d901fe14a40028e431ef613147c08ef50d0e000406c80ff098a3e042608f790cb6007c7bf87d527fe461c75c82192b8200fc2a2824500421adc14580a8800b0004001800f003e003410580d901fe14a40848023000e02bc0a4859b29c600143bf83df07f205ec0558717180e3b8402440038002003c00f800d0416036407f85290212008c0018011004e037c384801326ca02044c58781059606ec77a40138002036407f800d0a52007c105800f09760e5c07d4011802212ec1cb809280231b9c9b2808113161d34008814b0519004681e90570af23e0a007c00101b203fc00685290046007c0038147002612ec035800f002203dc1a6805f006a087401686e700520052008c00d0026003c00f80d9028e008c003812f0166051400b83bd11620044016801585ce205c803400f80d6007c00780d9041248c401240138002051c00f800d0416036407f85290046004c00a86e7005600b448f826d1e1900b6156826680571b9c0a3820b0d7a0e5c07381711b32337c3a681f9051a01c478640158002004c00f800d01b203fc29481a107f603d409780f700be01dc00a86bd04860a0cac24027834200c200ac00101ee0424001878b0f02039c00a81ad074649d200ac00102da58c41ae835b062e157c053401380f2004c09780f700bd004e000807901b203fc00685290966042400f800300261e1c00a802725d222c40a240278002007c0d080d90336162c6508032802b007c1cb93228027000400686e700f2038406c80ff0a5212e400f820b00460684001800702e21e4c07b94cb25d2122c2c585e1115a00f40098015009e5a84c298f0d077a0b9c18f82668027000406c80ff003e00bc7b984dd038e00ca006c00101b203fc00f8003001a05841f08013004e028ca238354804f007c007929680270004043801301b203fc084801f2606010c6b2800f0cc2034c0b54019a2f2009c04b8019028e009c0008007037a59cc41088252fd220548c487ff0fca00b48f7961f001a040c009819f00fe00ac07780810e2207ca00cc007006e009c01181cb021a02fc00c8528804f0004003800322f20f4c01380bf001a008c00980872ce609645918bb92cb22dd412a8041008a3104079865105560fdc6078d391181011604381c3013a208472a805d03790106040830b0081009e1e98007004e59cc59197e91875009e08680270362) (ReplayFast.packedGroup 1 0x400c80d9003e03fc00685290416003c00284bb0126000400f800d0416003c06c80ff0a5212ec0bb84b30972000c08480230f0e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37553 : (runProg 6 (evenMask 217) (s37553,get4 s37553 0) p37553).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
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
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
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
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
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
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3919 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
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
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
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
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  intro h8 h15 h16 h39 h56 h62 h64 h72 h79 h80 h84 h103 h108 h120 h124 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u39 (R u15 (R u8 Z309 8) 15) 39)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u40 := (R u56 (R u39 (R u8 Z2040 8) 39) 56)
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u45 (R u39 (R u15 Z2397 15) 39) 45)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have good : Claims4 f s37553 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3399,(R (R (R Z7426 u16 16) u40 40) u80 80),(R u1 Z3 1)⟩,⟨(R Z960 u20 20),Z4516,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u29 Z1554 29),Z5638,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2362 109),(R Z6616 u40 40),(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨(R u8 Z146 8),Z3639,(R Z7500 u64 64),(R u8 Z146 8)⟩,⟨Z1132,Z4957,Z1132,Z1132⟩,⟨(R u39 Z1770 39),Z6008,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨Z2575,(R Z6840 u40 40),Z2575,Z2575⟩⟩,⟨⟨Z455,Z3855,(R (R Z7747 u40 40) u64 64),Z455⟩,⟨Z1309,Z5117,Z1309,Z1309⟩,⟨Z1961,Z6238,Z1961,Z1961⟩,⟨Z2831,(R (R (R Z7071 u7 7) u16 16) u80 80),Z2831,Z2831⟩⟩,⟨⟨Z575,Z4187,Z575,Z575⟩,⟨(R (R Z1437 u20 20) u60 60),Z5475,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R Z2210 u47 47),(R Z6420 u40 40),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u124 Z3085 124),(R (R Z7301 u16 16) u80 80),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3462,(R (R Z7442 u16 16) u80 80),(R u65 Z26 65)⟩,⟨(R u84 Z1022 84),Z4552,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R Z1604 u79 79),Z5688,(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R (R Z2484 u80 80) u108 108),Z6676,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩⟩,⟨⟨(R u65 Z227 65),Z3688,Z7600,(R u65 Z227 65)⟩,⟨Z1155,Z4986,Z1155,Z1155⟩,⟨Z1822,Z6084,Z1822,Z1822⟩,⟨(R u113 Z2613 113),(R Z6877 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z491,Z3884,(R Z7786 u64 64),Z491⟩,⟨Z1343,Z5143,Z1343,Z1343⟩,⟨(R (R (R u39 (R Z2001 u7 7) 39) u40 40) u47 47),(R (R Z6294 u16 16) u80 80),(R (R (R u39 (R Z2001 u7 7) 39) u40 40) u47 47),(R (R (R u39 (R Z2001 u7 7) 39) u40 40) u47 47)⟩,⟨(R u49 Z2895 49),(R (R Z7120 u7 7) u40 40),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4352,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u84 Z1453 84),Z5521,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨Z2243,Z6472,Z2243,Z2243⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),(R Z7336 u108 108),(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3519,(R (R Z7458 u16 16) u80 80),(R u1 Z43 1)⟩,⟨(R u84 Z1038 84),Z4620,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R Z1655 u80 80),Z5737,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2511 113),(R Z6763 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z282,Z3739,Z7655,Z282⟩,⟨Z1197,Z5015,Z1197,Z1197⟩,⟨Z1857,(R Z6136 u7 7),Z1857,Z1857⟩,⟨(R u113 Z2708 113),(R (R Z6934 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z509,Z4084,(R (R Z7822 u64 64) u108 108),Z509⟩,⟨Z1363,Z5419,Z1363,Z1363⟩,⟨(R u109 Z2122 109),(R (R Z6330 u16 16) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 Z2975 124),(R (R Z7188 u16 16) u80 80),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R (R (R u15 (R (R Z748 u7 7) u13 13) 15) u16 16) u47 47),Z4425,(R (R (R u15 (R (R Z748 u7 7) u13 13) 15) u16 16) u47 47),(R (R (R u15 (R (R Z748 u7 7) u13 13) 15) u16 16) u47 47)⟩,⟨(R u93 Z1487 93),Z5550,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2306 45),Z6528,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3261,(R (R Z7376 u40 40) u64 64),Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3582,(R (R Z7474 u16 16) u80 80),(R u1 Z92 1)⟩,⟨Z1095,Z4906,Z1095,Z1095⟩,⟨Z1734,Z5856,Z1734,Z1734⟩,⟨(R u49 Z2528 49),(R (R Z6788 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),Z3797,Z7699,(R (R (R Z351 u72 72) u79 79) u103 103)⟩,⟨Z1229,Z5092,Z1229,Z1229⟩,⟨Z1924,Z6184,Z1924,Z1924⟩,⟨(R (R Z2781 u120 120) u126 126),(R Z6991 u64 64),(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨Z547,Z4146,Z547,Z547⟩,⟨Z1394,Z5445,Z1394,Z1394⟩,⟨Z2172,Z6366,Z2172,Z2172⟩,⟨(R u124 Z3026 124),Z7246,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z908,Z4466,Z908,Z908⟩,⟨(R u29 Z1503 29),Z5598,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2328 109),(R Z6570 u40 40),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3331,(R (R Z7409 u16 16) u80 80),Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3413,(R (R Z7430 u16 16) u80 80),(R u1 Z11 1)⟩,⟨(R u84 Z970 84),Z4527,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u29 Z1564 29),Z5656,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2411 109),(R Z6632 u108 108),(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨(R Z165 u20 20),Z3647,(R Z7530 u64 64),(R Z165 u20 20)⟩,⟨Z1136,Z4965,Z1136,Z1136⟩,⟨Z1789,Z6024,Z1789,Z1789⟩,⟨(R u49 Z2579 49),(R Z6849 u108 108),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z469,Z3868,(R (R Z7753 u64 64) u108 108),Z469⟩,⟨Z1317,Z5122,Z1317,Z1317⟩,⟨Z1967,Z6250,Z1967,Z1967⟩,⟨(R (R Z2837 u103 103) u120 120),(R (R (R (R Z7075 u7 7) u16 16) u80 80) u108 108),(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨Z585,Z4318,Z585,Z585⟩,⟨(R u84 Z1441 84),Z5489,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨Z2229,Z6436,Z2229,Z2229⟩,⟨(R u124 Z3093 124),(R (R Z7305 u16 16) u80 80),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3467,(R (R (R Z7446 u16 16) u80 80) u108 108),(R u65 Z30 65)⟩,⟨(R u84 Z1026 84),Z4568,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R Z1628 u64 64),Z5701,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u49 Z2490 49),(R Z6700 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z244,Z3716,(R (R Z7617 u64 64) u108 108),Z244⟩,⟨(R Z1171 u7 7),Z4993,(R Z1171 u7 7),(R Z1171 u7 7)⟩,⟨Z1832,(R Z6102 u7 7),Z1832,Z1832⟩,⟨(R u113 Z2617 113),(R Z6884 u7 7),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z497,Z3946,(R (R Z7797 u40 40) u108 108),Z497⟩,⟨Z1349,Z5151,Z1349,Z1349⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R Z6304 u16 16) u80 80),(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨(R u113 Z2927 113),(R (R Z7146 u7 7) u40 40),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R (R Z694 u13 13) u16 16),Z4374,(R (R Z694 u13 13) u16 16),(R (R Z694 u13 13) u16 16)⟩,⟨(R u124 (R u84 Z1457 84) 124),Z5526,(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,⟨Z2249,Z6484,Z2249,Z2249⟩,⟨Z3211,(R Z7346 u108 108),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3531,(R (R (R Z7462 u16 16) u40 40) u80 80),(R u65 Z63 65)⟩,⟨Z1042,Z4655,Z1042,Z1042⟩,⟨Z1659,Z5756,Z1659,Z1659⟩,⟨(R u113 Z2515 113),Z6770,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z292,Z3759,(R Z7662 u40 40),Z292⟩,⟨Z1201,Z5023,Z1201,Z1201⟩,⟨(R Z1866 u108 108),(R Z6148 u7 7),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u113 Z2726 113),(R (R (R Z6939 u16 16) u80 80) u108 108),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u15 Z518 15),Z4096,(R Z7841 u64 64),(R u15 Z518 15)⟩,⟨Z1369,Z5426,Z1369,Z1369⟩,⟨Z2145,(R (R Z6340 u16 16) u80 80),Z2145,Z2145⟩,⟨(R u124 Z2988 124),(R (R (R Z7194 u16 16) u40 40) u80 80),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4430,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1491 93),Z5566,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2315 109),Z6536,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3300,(R (R Z7382 u64 64) u108 108),Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3594,(R (R (R Z7478 u16 16) u64 64) u80 80),(R u65 Z115 65)⟩,⟨Z1106,Z4910,Z1106,Z1106⟩,⟨Z1749,Z5968,Z1749,Z1749⟩,⟨(R u49 Z2532 49),Z6795,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R (R (R u8 (R Z375 u7 7) 8) u16 16) u40 40),Z3826,(R (R Z7711 u40 40) u64 64),(R (R (R u8 (R Z375 u7 7) 8) u16 16) u40 40)⟩,⟨Z1254,Z5097,Z1254,Z1254⟩,⟨Z1943,Z6192,Z1943,Z1943⟩,⟨(R Z2785 u126 126),(R Z7011 u40 40),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R Z559 u79 79),Z4151,(R Z559 u79 79),(R Z559 u79 79)⟩,⟨Z1403,Z5453,Z1403,Z1403⟩,⟨(R Z2183 u108 108),Z6384,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u124 Z3031 124),(R (R Z7277 u64 64) u108 108),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R u84 Z923 84),Z4475,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5603,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u62 (R u45 Z2332 45) 62),Z6580,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3339,(R (R Z7413 u16 16) u80 80),Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3434,(R (R Z7434 u16 16) u80 80),(R u1 Z18 1)⟩,⟨Z980,Z4532,Z980,Z980⟩,⟨(R u29 Z1568 29),Z5666,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R (R (R Z2457 u16 16) u40 40) u47 47),(R Z6648 u108 108),(R (R (R Z2457 u16 16) u40 40) u47 47),(R (R (R Z2457 u16 16) u40 40) u47 47)⟩⟩,⟨⟨(R u84 Z181 84),Z3671,Z7567,(R u84 Z181 84)⟩,⟨Z1142,Z4970,Z1142,Z1142⟩,⟨(R Z1812 u103 103),(R (R Z6044 u16 16) u80 80),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2589 49),(R Z6858 u40 40),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z476,Z3876,(R Z7762 u64 64),Z476⟩,⟨Z1323,Z5131,Z1323,Z1323⟩,⟨Z1972,(R Z6264 u40 40),Z1972,Z1972⟩,⟨(R u56 Z2844 56),(R (R (R Z7079 u7 7) u16 16) u80 80),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z594,Z4326,Z594,Z594⟩,⟨Z1445,Z5502,Z1445,Z1445⟩,⟨Z2233,Z6454,Z2233,Z2233⟩,⟨(R u124 (R Z3101 u108 108) 124),Z7317,(R u124 (R Z3101 u108 108) 124),(R u124 (R Z3101 u108 108) 124)⟩⟩⟩,⟨⟨⟨Z35,Z3495,(R (R Z7450 u16 16) u80 80),Z35⟩,⟨(R u84 Z1030 84),Z4587,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R (R Z1632 u16 16) u64 64),Z5712,(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u49 Z2499 49),(R Z6730 u64 64),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R u8 Z258 8),Z3724,(R Z7631 u64 64),(R u8 Z258 8)⟩,⟨Z1177,Z5001,Z1177,Z1177⟩,⟨(R Z1840 u40 40),(R (R (R Z6110 u7 7) u16 16) u80 80),(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R (R Z2652 u20 20) u60 60),(R (R Z6894 u7 7) u108 108),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z501,Z4070,(R Z7803 u40 40),Z501⟩,⟨Z1354,Z5159,Z1354,Z1354⟩,⟨Z2083,(R (R Z6314 u16 16) u80 80),Z2083,Z2083⟩,⟨Z2942,(R (R Z7154 u7 7) u108 108),Z2942,Z2942⟩⟩,⟨⟨(R Z718 u80 80),Z4394,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1470 29),Z5533,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2257,(R Z6504 u40 40),Z2257,Z2257⟩,⟨(R (R Z3237 u47 47) u61 61),(R Z7362 u40 40),(R (R Z3237 u47 47) u61 61),(R (R Z3237 u47 47) u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3542,(R (R (R Z7466 u16 16) u40 40) u80 80),(R u65 Z67 65)⟩,⟨(R u29 Z1057 29),Z4672,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5782,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2519 113),(R Z6778 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z296 u72 72),Z3763,(R Z7677 u64 64),(R Z296 u72 72)⟩,⟨(R u8 Z1209 8),Z5041,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z1871,(R (R Z6166 u7 7) u64 64),Z1871,Z1871⟩,⟨(R u62 Z2743 62),(R (R Z6944 u16 16) u80 80),(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨Z528,Z4119,Z528,Z528⟩,⟨Z1380,Z5433,Z1380,Z1380⟩,⟨Z2152,Z6350,Z2152,Z2152⟩,⟨Z3015,(R (R Z7198 u16 16) u80 80),Z3015,Z3015⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4436,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1495 93),Z5576,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2319 109),(R Z6544 u108 108),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3318,(R (R Z7400 u16 16) u80 80),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3614,(R (R Z7483 u16 16) u80 80),(R u65 Z125 65)⟩,⟨Z1114,Z4915,Z1114,Z1114⟩,⟨Z1755,Z5980,Z1755,Z1755⟩,⟨(R u113 Z2552 113),(R Z6805 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u40 40),Z3837,(R Z7734 u108 108),(R (R (R u8 Z379 8) u16 16) u40 40)⟩,⟨(R u93 Z1281 93),Z5104,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z1948 u40 40),(R Z6208 u108 108),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u56 (R u39 Z2793 39) 56),(R Z7035 u64 64),(R u56 (R u39 Z2793 39) 56),(R u56 (R u39 Z2793 39) 56)⟩⟩,⟨⟨(R Z563 u79 79),Z4162,(R Z563 u79 79),(R Z563 u79 79)⟩,⟨Z1409,Z5458,Z1409,Z1409⟩,⟨Z2187,Z6402,Z2187,Z2187⟩,⟨(R u124 Z3035 124),(R (R Z7293 u16 16) u80 80),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z929,Z4486,Z929,Z929⟩,⟨(R u93 Z1527 93),Z5612,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2336 45),Z6596,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3355,(R (R Z7417 u16 16) u80 80),Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3455,(R (R Z7438 u16 16) u80 80),(R u65 Z22 65)⟩,⟨(R u84 Z1018 84),Z4536,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u93 Z1583 93),Z5674,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2469,Z6660,Z2469,Z2469⟩⟩,⟨⟨(R Z189 u72 72),Z3677,(R Z7589 u40 40),(R Z189 u72 72)⟩,⟨Z1146,Z4978,Z1146,Z1146⟩,⟨(R Z1817 u103 103),Z6060,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2603 113),(R (R Z6868 u64 64) u108 108),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z483,Z3880,(R (R Z7775 u40 40) u64 64),Z483⟩,⟨Z1330,Z5138,Z1330,Z1330⟩,⟨Z1976,Z6280,Z1976,Z1976⟩,⟨(R u56 (R Z2863 u40 40) 56),(R (R Z7106 u7 7) u64 64),(R u56 (R Z2863 u40 40) 56),(R u56 (R Z2863 u40 40) 56)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4344,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u124 Z1449 124),Z5514,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R Z2238 u108 108),(R Z6462 u40 40),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7322,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3503,(R (R (R Z7454 u16 16) u80 80) u108 108),(R u1 Z39 1)⟩,⟨(R u84 Z1034 84),Z4602,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1647,Z5720,Z1647,Z1647⟩,⟨(R u113 Z2507 113),Z6748,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u8 Z263 8),Z3733,Z7641,(R u8 Z263 8)⟩,⟨Z1184,Z5006,Z1184,Z1184⟩,⟨Z1850,(R Z6120 u7 7),Z1850,Z1850⟩,⟨(R u124 Z2668 124),(R (R Z6917 u16 16) u80 80),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z505,Z4079,(R (R Z7811 u40 40) u64 64),Z505⟩,⟨Z1358,Z5178,Z1358,Z1358⟩,⟨(R u109 Z2110 109),(R (R (R Z6322 u16 16) u80 80) u108 108),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u62 Z2963 62),(R (R Z7173 u16 16) u80 80),(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩,⟨⟨Z722,Z4403,Z722,Z722⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z5541,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R Z2266 u60 60),Z6520,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3246,Z7366,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3572,(R (R (R Z7470 u16 16) u80 80) u108 108),(R u65 Z71 65)⟩,⟨(R u93 Z1077 93),Z4692,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5802,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2524 49),(R (R Z6784 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),Z3773,(R Z7687 u64 64),(R (R Z347 u72 72) u79 79)⟩,⟨(R u56 Z1216 56),Z5088,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u109 Z1905 109),(R (R Z6174 u16 16) u80 80),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u56 Z2750 56),(R Z6970 u64 64),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z536,Z4134,Z536,Z536⟩,⟨Z1386,Z5438,Z1386,Z1386⟩,⟨Z2159,Z6358,Z2159,Z2159⟩,⟨(R Z3020 u60 60),(R Z7214 u64 64),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z901,Z4450,Z901,Z901⟩,⟨(R u93 Z1499 93),Z5589,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2323 109),Z6556,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3325,(R (R Z7405 u16 16) u80 80),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3619,(R (R (R Z7487 u16 16) u64 64) u80 80),(R u65 Z129 65)⟩,⟨Z1119,Z4953,Z1119,Z1119⟩,⟨Z1761,Z5996,Z1761,Z1761⟩,⟨(R u113 Z2556 113),(R Z6828 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3847,(R Z7743 u40 40),(R u65 Z441 65)⟩,⟨(R u93 Z1293 93),Z5109,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1954,Z6228,Z1954,Z1954⟩,⟨(R u39 Z2801 39),(R (R Z7067 u7 7) u64 64),(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨Z568,Z4170,Z568,Z568⟩,⟨Z1414,Z5467,Z1414,Z1414⟩,⟨Z2198,Z6412,Z2198,Z2198⟩,⟨(R u124 Z3079 124),(R (R Z7297 u16 16) u80 80),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z954,Z4510,Z954,Z954⟩,⟨(R u93 Z1532 93),Z5620,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2356 109),(R Z6606 u40 40),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3378,(R (R (R Z7422 u16 16) u64 64) u80 80),Z3378,Z3378⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3401,(R (R (R Z7427 u16 16) u80 80) u108 108),(R u1 Z5 1)⟩,⟨(R u84 Z967 84),Z4518,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u29 Z1555 29),Z5646,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2364 109),(R Z6620 u40 40),(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨(R u8 Z148 8),Z3641,Z7501,(R u8 Z148 8)⟩,⟨Z1133,Z4959,Z1133,Z1133⟩,⟨(R u39 Z1782 39),Z6012,(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R u49 Z2576 49),Z6843,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z459,Z3857,(R Z7749 u108 108),Z459⟩,⟨Z1310,Z5118,Z1310,Z1310⟩,⟨Z1962,Z6240,Z1962,Z1962⟩,⟨(R (R Z2834 u103 103) u120 120),(R (R (R Z7072 u7 7) u16 16) u80 80),(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨Z579,Z4188,Z579,Z579⟩,⟨(R (R Z1438 u20 20) u60 60),Z5476,(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨(R Z2211 u47 47),(R Z6424 u108 108),(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨(R u124 Z3087 124),(R (R Z7302 u16 16) u80 80),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3463,(R (R (R Z7443 u16 16) u64 64) u80 80),(R u65 Z27 65)⟩,⟨(R u84 Z1023 84),Z4556,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1606,Z5692,Z1606,Z1606⟩,⟨(R Z2485 u80 80),Z6680,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R u65 Z232 65),Z3707,Z7601,(R u65 Z232 65)⟩,⟨Z1161,Z4990,Z1161,Z1161⟩,⟨Z1826,Z6088,Z1826,Z1826⟩,⟨(R u113 Z2614 113),(R Z6880 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z492,Z3885,Z7787,Z492⟩,⟨Z1345,Z5147,Z1345,Z1345⟩,⟨(R (R (R u39 (R Z2002 u7 7) 39) u40 40) u47 47),(R (R Z6296 u16 16) u80 80),(R (R (R u39 (R Z2002 u7 7) 39) u40 40) u47 47),(R (R (R u39 (R Z2002 u7 7) 39) u40 40) u47 47)⟩,⟨(R u49 Z2902 49),(R Z7124 u7 7),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4366,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u124 (R u84 Z1454 84) 124),Z5522,(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,⟨Z2244,Z6476,Z2244,Z2244⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),Z7341,(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3525,(R (R Z7459 u16 16) u80 80),(R u1 Z44 1)⟩,⟨(R u84 Z1039 84),Z4650,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R Z1656 u80 80),Z5738,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u113 Z2512 113),(R (R Z6764 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z283,Z3741,Z7656,Z283⟩,⟨Z1198,Z5016,Z1198,Z1198⟩,⟨Z1860,(R (R Z6138 u7 7) u40 40),Z1860,Z1860⟩,⟨(R u113 Z2713 113),(R (R Z6935 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z510,Z4086,(R (R Z7831 u64 64) u108 108),Z510⟩,⟨Z1365,Z5420,Z1365,Z1365⟩,⟨Z2133,(R (R Z6332 u16 16) u80 80),Z2133,Z2133⟩,⟨(R u124 Z2976 124),(R (R Z7190 u16 16) u80 80),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R (R u15 (R (R Z750 u7 7) u13 13) 15) u47 47),Z4426,(R (R u15 (R (R Z750 u7 7) u13 13) 15) u47 47),(R (R u15 (R (R Z750 u7 7) u13 13) 15) u47 47)⟩,⟨(R u93 Z1488 93),Z5553,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R (R (R u45 (R Z2312 u13 13) 45) u47 47) u61 61),(R Z6530 u64 64),(R (R (R u45 (R Z2312 u13 13) 45) u47 47) u61 61),(R (R (R u45 (R Z2312 u13 13) 45) u47 47) u61 61)⟩,⟨Z3263,(R Z7377 u108 108),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3585,(R (R Z7475 u16 16) u80 80),(R u1 Z102 1)⟩,⟨Z1096,Z4907,Z1096,Z1096⟩,⟨Z1735,Z5956,Z1735,Z1735⟩,⟨(R u49 Z2529 49),(R (R Z6789 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z3799,Z7700,(R (R Z352 u79 79) u103 103)⟩,⟨(R u84 Z1232 84),Z5093,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z1930,Z6186,Z1930,Z1930⟩,⟨(R (R Z2782 u120 120) u126 126),(R Z7008 u64 64),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨Z548,Z4147,Z548,Z548⟩,⟨Z1396,Z5447,Z1396,Z1396⟩,⟨Z2179,Z6368,Z2179,Z2179⟩,⟨(R u124 Z3028 124),(R Z7247 u64 64),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R u84 Z920 84),Z4467,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5599,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨Z2329,(R Z6572 u40 40),Z2329,Z2329⟩,⟨Z3333,(R (R (R Z7410 u16 16) u64 64) u80 80),Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3417,(R (R Z7431 u16 16) u80 80),(R u1 Z12 1)⟩,⟨(R u84 Z971 84),Z4528,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u29 (R u15 Z1565 15) 29),Z5657,(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R u109 Z2420 109),(R Z6636 u108 108),(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨(R u84 Z175 84),Z3649,(R Z7538 u64 64),(R u84 Z175 84)⟩,⟨Z1137,Z4966,Z1137,Z1137⟩,⟨Z1799,(R Z6026 u64 64),Z1799,Z1799⟩,⟨(R u49 Z2586 49),(R Z6855 u64 64),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z471,Z3873,Z7754,Z471⟩,⟨Z1318,Z5126,Z1318,Z1318⟩,⟨Z1968,Z6252,Z1968,Z1968⟩,⟨(R (R Z2838 u103 103) u120 120),(R (R (R Z7076 u7 7) u16 16) u80 80),(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨(R Z588 u16 16),Z4320,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1442,Z5493,Z1442,Z1442⟩,⟨Z2230,Z6440,Z2230,Z2230⟩,⟨(R u124 Z3096 124),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3488,(R (R Z7447 u16 16) u80 80),(R u65 Z31 65)⟩,⟨(R u84 Z1027 84),Z4571,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5708,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2492 49),Z6704,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z247,Z3718,Z7618,Z247⟩,⟨(R Z1172 u7 7),Z4995,(R Z1172 u7 7),(R Z1172 u7 7)⟩,⟨Z1833,(R Z6104 u7 7),Z1833,Z1833⟩,⟨Z2626,(R (R (R Z6886 u7 7) u16 16) u80 80),Z2626,Z2626⟩⟩,⟨⟨Z498,Z4050,(R (R Z7798 u40 40) u108 108),Z498⟩,⟨Z1350,Z5152,Z1350,Z1350⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R Z6308 u16 16) u80 80),(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨(R u113 Z2933 113),(R (R Z7150 u7 7) u40 40),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R (R Z695 u13 13) u16 16),Z4378,(R (R Z695 u13 13) u16 16),(R (R Z695 u13 13) u16 16)⟩,⟨(R u124 Z1458 124),Z5527,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨Z2251,Z6488,Z2251,Z2251⟩,⟨(R (R (R Z3232 u47 47) u61 61) u64 64),(R Z7352 u64 64),(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R (R Z3232 u47 47) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3536,(R (R (R Z7463 u16 16) u40 40) u80 80),(R u65 Z64 65)⟩,⟨(R u29 Z1044 29),Z4656,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5760,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2516 113),(R Z6771 u40 40),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z293,Z3760,(R Z7663 u40 40),Z293⟩,⟨Z1203,Z5024,Z1203,Z1203⟩,⟨(R Z1868 u108 108),(R Z6154 u7 7),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2731,(R (R Z6940 u16 16) u80 80),Z2731,Z2731⟩⟩,⟨⟨(R u15 Z519 15),Z4098,(R Z7842 u64 64),(R u15 Z519 15)⟩,⟨Z1370,Z5430,Z1370,Z1370⟩,⟨Z2146,(R (R Z6344 u16 16) u80 80),Z2146,Z2146⟩,⟨(R Z2997 u126 126),(R (R (R Z7195 u16 16) u80 80) u108 108),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4431,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1492 93),Z5567,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2316 109),(R Z6538 u40 40),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u124 Z3309 124),Z7383,(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3595,(R (R Z7480 u16 16) u80 80),(R u65 Z116 65)⟩,⟨Z1107,Z4911,Z1107,Z1107⟩,⟨Z1750,(R (R Z5970 u16 16) u80 80),Z1750,Z1750⟩,⟨(R u113 Z2549 113),(R Z6799 u108 108),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R (R u8 (R Z376 u7 7) 8) u40 40),Z3827,(R (R Z7717 u64 64) u108 108),(R (R u8 (R Z376 u7 7) 8) u40 40)⟩,⟨(R u29 Z1255 29),Z5101,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z1945 u40 40),Z6194,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R (R Z2786 u120 120) u126 126),(R (R Z7021 u64 64) u108 108),(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨(R Z560 u79 79),Z4152,(R Z560 u79 79),(R Z560 u79 79)⟩,⟨Z1406,Z5454,Z1406,Z1406⟩,⟨(R Z2184 u108 108),Z6388,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u124 Z3032 124),Z7278,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R u84 Z924 84),Z4476,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u29 Z1508 29),Z5607,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2333 45),Z6584,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3341,(R (R Z7414 u16 16) u80 80),Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3451,(R (R Z7435 u16 16) u80 80),(R u65 Z19 65)⟩,⟨Z988,Z4533,Z988,Z988⟩,⟨(R u29 (R u15 Z1569 15) 29),Z5667,(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R Z6650 u64 64) u108 108),(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩⟩,⟨⟨Z182,Z3672,Z7576,Z182⟩,⟨Z1143,Z4972,Z1143,Z1143⟩,⟨(R Z1813 u103 103),Z6048,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2590 49),(R (R Z6862 u40 40) u64 64),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z477,Z3877,(R (R Z7769 u40 40) u108 108),Z477⟩,⟨Z1325,Z5132,Z1325,Z1325⟩,⟨Z1973,(R Z6268 u108 108),Z1973,Z1973⟩,⟨(R u56 Z2847 56),(R (R (R Z7080 u7 7) u16 16) u80 80),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨Z599,Z4328,Z599,Z599⟩,⟨(R u124 Z1446 124),Z5509,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨Z2235,Z6456,Z2235,Z2235⟩,⟨(R u124 (R Z3102 u108 108) 124),Z7318,(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3496,(R (R Z7451 u16 16) u80 80),(R u1 Z36 1)⟩,⟨(R u84 Z1031 84),Z4588,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1637,Z5716,Z1637,Z1637⟩,⟨(R u49 Z2500 49),(R (R (R Z6733 u7 7) u16 16) u80 80),(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨(R u8 Z259 8),Z3725,Z7633,(R u8 Z259 8)⟩,⟨Z1180,Z5002,Z1180,Z1180⟩,⟨Z1845,(R (R (R Z6112 u7 7) u16 16) u80 80),Z1845,Z1845⟩,⟨(R u124 Z2662 124),(R Z6895 u7 7),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z502,Z4074,(R Z7804 u40 40),Z502⟩,⟨Z1355,Z5164,Z1355,Z1355⟩,⟨(R u45 Z2084 45),(R (R Z6316 u16 16) u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2946,(R (R (R Z7157 u7 7) u64 64) u108 108),Z2946,Z2946⟩⟩,⟨⟨(R Z719 u80 80),Z4398,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1473 29),Z5535,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2260,(R Z6508 u108 108),Z2260,Z2260⟩,⟨Z3242,(R Z7363 u108 108),Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3543,(R (R (R (R Z7467 u16 16) u40 40) u64 64) u80 80),(R u65 Z68 65)⟩,⟨Z1065,Z4675,Z1065,Z1065⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5796,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2521 113),(R (R Z6780 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z297 u72 72),Z3764,Z7678,(R Z297 u72 72)⟩,⟨(R u56 Z1210 56),Z5042,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u45 (R u39 Z1873 39) 45),(R (R Z6168 u7 7) u64 64),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u62 (R u56 Z2745 56) 62),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u62 (R u56 Z2745 56) 62),(R u62 (R u56 Z2745 56) 62)⟩⟩,⟨⟨(R u15 Z530 15),Z4120,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1381,Z5434,Z1381,Z1381⟩,⟨Z2156,Z6352,Z2156,Z2156⟩,⟨Z3016,(R (R Z7199 u16 16) u80 80),Z3016,Z3016⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4442,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1496 93),Z5580,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2320 109),Z6546,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3319,(R (R Z7402 u16 16) u80 80),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3615,(R (R Z7484 u16 16) u80 80),(R u65 Z126 65)⟩,⟨Z1116,Z4916,Z1116,Z1116⟩,⟨Z1756,Z5984,Z1756,Z1756⟩,⟨(R u113 Z2553 113),Z6809,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3840,(R Z7740 u64 64),(R u1 Z408 1)⟩,⟨(R u93 Z1286 93),Z5105,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z1950 u40 40),Z6212,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u56 (R u39 Z2795 39) 56),(R Z7049 u7 7),(R u56 (R u39 Z2795 39) 56),(R u56 (R u39 Z2795 39) 56)⟩⟩,⟨⟨(R Z564 u79 79),Z4163,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨Z1410,Z5459,Z1410,Z1410⟩,⟨(R Z2188 u108 108),Z6404,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3038,(R (R Z7294 u16 16) u80 80),Z3038,Z3038⟩⟩,⟨⟨Z934,Z4490,Z934,Z934⟩,⟨(R u93 Z1528 93),Z5616,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u62 (R u45 Z2337 45) 62),(R Z6600 u64 64),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨Z3357,(R (R Z7418 u16 16) u80 80),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3456,(R (R Z7439 u16 16) u80 80),(R u65 Z23 65)⟩,⟨(R u84 Z1019 84),Z4549,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u93 Z1590 93),Z5675,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2475,Z6664,Z2475,Z2475⟩⟩,⟨⟨Z194,Z3680,(R Z7590 u108 108),Z194⟩,⟨Z1147,Z4980,Z1147,Z1147⟩,⟨Z1818,Z6068,Z1818,Z1818⟩,⟨(R u113 Z2604 113),Z6869,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z486,Z3881,(R (R Z7781 u64 64) u108 108),Z486⟩,⟨Z1332,Z5139,Z1332,Z1332⟩,⟨(R u39 Z1989 39),Z6284,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R (R u56 (R Z2864 u40 40) 56) u64 64),(R Z7107 u7 7),(R (R u56 (R Z2864 u40 40) 56) u64 64),(R (R u56 (R Z2864 u40 40) 56) u64 64)⟩⟩,⟨⟨(R Z615 u108 108),Z4349,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u84 Z1450 84),Z5515,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R Z2239 u108 108),(R Z6464 u40 40),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7323,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3505,(R (R Z7455 u16 16) u80 80),(R u1 Z40 1)⟩,⟨(R u84 Z1035 84),Z4603,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1650,Z5724,Z1650,Z1650⟩,⟨(R u113 Z2508 113),(R (R Z6749 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z267,Z3735,(R Z7642 u64 64),Z267⟩,⟨Z1193,Z5007,Z1193,Z1193⟩,⟨Z1851,(R Z6128 u7 7),Z1851,Z1851⟩,⟨(R u124 (R u84 Z2669 84) 124),(R Z6925 u108 108),(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩⟩,⟨⟨Z506,Z4080,(R (R Z7814 u40 40) u64 64),Z506⟩,⟨Z1359,Z5182,Z1359,Z1359⟩,⟨(R u109 Z2115 109),(R (R (R Z6324 u16 16) u80 80) u108 108),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u62 Z2964 62),Z7177,(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨(R (R u15 (R (R Z745 u7 7) u13 13) 15) u16 16),Z4418,(R (R u15 (R (R Z745 u7 7) u13 13) 15) u16 16),(R (R u15 (R (R Z745 u7 7) u13 13) 15) u16 16)⟩,⟨(R u93 Z1484 93),Z5544,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R Z2267 u60 60),Z6522,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z3258,(R Z7369 u64 64),Z3258,Z3258⟩⟩⟩,⟨⟨⟨Z88,Z3574,(R (R (R Z7471 u16 16) u80 80) u108 108),Z88⟩,⟨(R u93 Z1082 93),Z4705,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1712,Z5806,Z1712,Z1712⟩,⟨(R u49 Z2525 49),(R (R (R Z6785 u16 16) u40 40) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),Z3774,(R Z7689 u40 40),(R (R (R Z348 u72 72) u79 79) u103 103)⟩,⟨(R u56 (R u8 Z1217 8) 56),Z5089,(R u56 (R u8 Z1217 8) 56),(R u56 (R u8 Z1217 8) 56)⟩,⟨(R u109 Z1906 109),(R (R Z6176 u16 16) u80 80),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u62 Z2754 62),(R Z6974 u40 40),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z541,Z4138,Z541,Z541⟩,⟨Z1389,Z5442,Z1389,Z1389⟩,⟨Z2161,Z6360,Z2161,Z2161⟩,⟨(R Z3022 u60 60),Z7216,(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨(R Z905 u20 20),Z4451,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1500,Z5592,Z1500,Z1500⟩,⟨(R u109 Z2324 109),Z6560,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3326,(R (R Z7406 u16 16) u80 80),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3620,(R (R (R Z7488 u16 16) u64 64) u80 80),(R u65 Z130 65)⟩,⟨Z1121,Z4954,Z1121,Z1121⟩,⟨Z1762,(R Z5998 u40 40),Z1762,Z1762⟩,⟨(R u113 Z2557 113),Z6830,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3848,(R Z7744 u40 40),(R u65 Z446 65)⟩,⟨(R u93 Z1299 93),Z5110,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z1956,(R Z6232 u64 64),Z1956,Z1956⟩,⟨(R u39 Z2803 39),(R (R (R Z7068 u7 7) u16 16) u80 80),(R u39 Z2803 39),(R u39 Z2803 39)⟩⟩,⟨⟨Z569,Z4171,Z569,Z569⟩,⟨Z1416,Z5468,Z1416,Z1416⟩,⟨Z2199,Z6414,Z2199,Z2199⟩,⟨(R u124 Z3080 124),(R (R Z7298 u16 16) u80 80),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R Z957 u20 20),Z4511,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u93 Z1534 93),Z5624,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2357 109),(R Z6608 u40 40),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3392,(R (R Z7423 u16 16) u80 80),Z3392,Z3392⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3410,(R (R Z7428 u16 16) u80 80),(R u1 Z9 1)⟩,⟨(R u84 Z968 84),Z4519,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u29 (R u15 Z1556 15) 29),Z5653,(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨(R Z2381 u126 126),(R Z6624 u40 40),(R Z2381 u126 126),(R Z2381 u126 126)⟩⟩,⟨⟨(R u8 Z152 8),Z3642,(R Z7511 u64 64),(R u8 Z152 8)⟩,⟨Z1134,Z4960,Z1134,Z1134⟩,⟨(R u39 Z1783 39),Z6016,(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R u49 Z2577 49),(R Z6847 u64 64),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z465,Z3861,(R Z7750 u108 108),Z465⟩,⟨Z1311,Z5120,Z1311,Z1311⟩,⟨Z1963,Z6244,Z1963,Z1963⟩,⟨(R Z2835 u120 120),(R (R (R Z7073 u7 7) u16 16) u80 80),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z580,Z4314,Z580,Z580⟩,⟨(R (R Z1439 u20 20) u60 60),Z5480,(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R Z2212 u47 47),Z6428,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u124 Z3089 124),(R (R Z7303 u16 16) u80 80),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3464,(R (R Z7444 u16 16) u80 80),(R u65 Z28 65)⟩,⟨(R u84 Z1024 84),Z4562,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1617,Z5693,Z1617,Z1617⟩,⟨(R (R Z2486 u80 80) u108 108),Z6692,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩⟩,⟨⟨(R u65 Z233 65),Z3708,(R (R Z7611 u40 40) u64 64),(R u65 Z233 65)⟩,⟨(R Z1169 u7 7),Z4991,(R Z1169 u7 7),(R Z1169 u7 7)⟩,⟨Z1827,Z6092,Z1827,Z1827⟩,⟨(R u113 Z2615 113),(R Z6882 u64 64),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z495,Z3886,(R Z7795 u64 64),Z495⟩,⟨Z1347,Z5148,Z1347,Z1347⟩,⟨Z2067,(R (R Z6300 u16 16) u80 80),Z2067,Z2067⟩,⟨(R Z2916 u61 61),(R (R Z7136 u7 7) u64 64),(R Z2916 u61 61),(R Z2916 u61 61)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4368,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u124 Z1455 124),Z5523,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨Z2246,Z6478,Z2246,Z2246⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),Z7344,(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3527,(R (R (R Z7460 u16 16) u64 64) u80 80),(R u1 Z45 1)⟩,⟨(R u84 Z1040 84),Z4652,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨(R Z1657 u80 80),Z5742,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u113 Z2513 113),Z6766,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z290,Z3756,(R Z7659 u64 64),Z290⟩,⟨Z1199,Z5020,Z1199,Z1199⟩,⟨Z1863,(R (R Z6142 u7 7) u108 108),Z1863,Z1863⟩,⟨(R u113 Z2719 113),(R (R Z6937 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z511,Z4087,(R (R Z7832 u64 64) u108 108),Z511⟩,⟨Z1366,Z5424,Z1366,Z1366⟩,⟨Z2136,(R (R Z6336 u16 16) u80 80),Z2136,Z2136⟩,⟨(R u124 Z2986 124),(R (R Z7191 u16 16) u80 80),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4428,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1489 93),Z5554,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2313 109),(R Z6532 u64 64),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u124 Z3296 124),(R Z7378 u108 108),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3589,(R (R Z7476 u16 16) u80 80),(R u1 Z103 1)⟩,⟨Z1101,Z4908,Z1101,Z1101⟩,⟨Z1736,(R Z5960 u7 7),Z1736,Z1736⟩,⟨(R u49 Z2530 49),(R (R Z6791 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u8 Z365 8),Z3800,Z7701,(R u8 Z365 8)⟩,⟨(R u84 Z1238 84),Z5095,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z1931,Z6188,Z1931,Z1931⟩,⟨(R Z2783 u120 120),(R (R Z7009 u40 40) u108 108),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z554,Z4148,Z554,Z554⟩,⟨Z1400,Z5448,Z1400,Z1400⟩,⟨Z2180,(R Z6376 u108 108),Z2180,Z2180⟩,⟨(R u124 Z3029 124),(R Z7264 u64 64),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R u84 Z921 84),Z4470,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u29 Z1505 29),Z5601,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2330 45),(R Z6574 u108 108),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3335,(R (R Z7411 u16 16) u80 80),Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3422,(R (R Z7432 u16 16) u80 80),(R u1 Z14 1)⟩,⟨(R u84 Z972 84),Z4530,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R u29 Z1566 29),Z5658,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2435,(R Z6640 u108 108),Z2435,Z2435⟩⟩,⟨⟨Z176,Z3651,(R (R Z7551 u64 64) u108 108),Z176⟩,⟨Z1138,Z4968,Z1138,Z1138⟩,⟨Z1800,Z6036,Z1800,Z1800⟩,⟨(R u49 Z2587 49),(R (R Z6856 u40 40) u108 108),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z472,Z3874,(R Z7758 u64 64),Z472⟩,⟨Z1321,Z5127,Z1321,Z1321⟩,⟨Z1969,Z6256,Z1969,Z1969⟩,⟨(R Z2839 u103 103),(R (R (R Z7077 u7 7) u16 16) u80 80),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R Z590 u16 16),Z4322,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u124 Z1443 124),Z5494,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨Z2231,Z6444,Z2231,Z2231⟩,⟨(R u124 (R Z3099 u108 108) 124),Z7307,(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3489,(R (R Z7448 u16 16) u80 80),(R u65 Z32 65)⟩,⟨(R u84 Z1028 84),Z4572,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R (R Z1630 u16 16) u64 64),Z5710,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u49 Z2494 49),(R Z6708 u64 64),(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R u8 Z249 8),Z3719,(R Z7622 u64 64),(R u8 Z249 8)⟩,⟨(R Z1173 u7 7),Z4996,(R Z1173 u7 7),(R Z1173 u7 7)⟩,⟨Z1834,(R Z6106 u7 7),Z1834,Z1834⟩,⟨Z2628,(R Z6891 u7 7),Z2628,Z2628⟩⟩,⟨⟨Z499,Z4062,(R (R Z7801 u40 40) u108 108),Z499⟩,⟨Z1352,Z5156,Z1352,Z1352⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R Z6310 u16 16) u80 80),(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨(R u113 Z2934 113),(R (R (R Z7151 u7 7) u40 40) u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z696 u13 13),Z4384,(R Z696 u13 13),(R Z696 u13 13)⟩,⟨(R u124 (R u84 Z1459 84) 124),Z5531,(R u124 (R u84 Z1459 84) 124),(R u124 (R u84 Z1459 84) 124)⟩,⟨Z2253,Z6496,Z2253,Z2253⟩,⟨(R (R (R Z3234 u47 47) u61 61) u64 64),(R Z7355 u108 108),(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R (R Z3234 u47 47) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3538,(R (R (R Z7464 u16 16) u40 40) u80 80),(R u65 Z65 65)⟩,⟨(R u29 Z1050 29),Z4670,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5773,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2517 113),(R Z6772 u108 108),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z294 u72 72),Z3761,(R Z7667 u108 108),(R Z294 u72 72)⟩,⟨(R u8 Z1204 8),Z5028,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R Z1869 u108 108),(R Z6156 u7 7),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2734,(R (R Z6941 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨Z522,Z4103,Z522,Z522⟩,⟨Z1374,Z5431,Z1374,Z1374⟩,⟨Z2150,(R (R (R Z6346 u16 16) u64 64) u80 80),Z2150,Z2150⟩,⟨Z2999,(R (R Z7196 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4432,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1493 93),Z5571,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2317 109),(R Z6540 u40 40),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R (R Z3314 u120 120) u126 126),(R (R Z7398 u16 16) u80 80),(R (R Z3314 u120 120) u126 126),(R (R Z3314 u120 120) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3596,(R (R Z7481 u16 16) u80 80),(R u65 Z117 65)⟩,⟨Z1108,Z4912,Z1108,Z1108⟩,⟨Z1751,(R (R Z5972 u16 16) u80 80),Z1751,Z1751⟩,⟨(R u113 Z2550 113),Z6801,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R (R (R u8 (R Z377 u7 7) 8) u16 16) u40 40),Z3829,(R Z7726 u64 64),(R (R (R u8 (R Z377 u7 7) 8) u16 16) u40 40)⟩,⟨(R u29 Z1266 29),Z5102,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R Z1946 u40 40),Z6200,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2787,(R Z7026 u64 64),Z2787,Z2787⟩⟩,⟨⟨(R Z561 u79 79),Z4155,(R Z561 u79 79),(R Z561 u79 79)⟩,⟨Z1407,Z5455,Z1407,Z1407⟩,⟨(R Z2185 u108 108),Z6392,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u124 Z3033 124),(R Z7289 u64 64),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z926,Z4478,Z926,Z926⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5610,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u45 Z2334 45),Z6588,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3351,(R (R (R Z7415 u16 16) u40 40) u80 80),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3452,(R (R (R Z7436 u16 16) u40 40) u80 80),(R u65 Z20 65)⟩,⟨(R u84 Z1016 84),Z4534,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u93 Z1580 93),Z5671,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R (R (R Z2459 u16 16) u40 40) u47 47) u64 64),(R (R Z6652 u64 64) u108 108),(R (R (R (R Z2459 u16 16) u40 40) u47 47) u64 64),(R (R (R (R Z2459 u16 16) u40 40) u47 47) u64 64)⟩⟩,⟨⟨(R u84 Z183 84),Z3674,(R Z7577 u64 64),(R u84 Z183 84)⟩,⟨Z1144,Z4973,Z1144,Z1144⟩,⟨(R Z1814 u103 103),Z6052,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2591 49),(R Z6864 u108 108),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z478,Z3878,(R Z7770 u40 40),Z478⟩,⟨Z1327,Z5133,Z1327,Z1327⟩,⟨Z1974,Z6272,Z1974,Z1974⟩,⟨(R u56 Z2853 56),(R (R (R (R Z7081 u7 7) u16 16) u64 64) u80 80),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨Z605,Z4342,Z605,Z605⟩,⟨(R u84 Z1447 84),Z5510,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R Z2236 u108 108),Z6458,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u124 (R Z3103 u108 108) 124),Z7320,(R u124 (R Z3103 u108 108) 124),(R u124 (R Z3103 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3498,(R (R (R Z7452 u16 16) u64 64) u80 80),(R u1 Z37 1)⟩,⟨(R u84 Z1032 84),Z4595,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1641,Z5718,Z1641,Z1641⟩,⟨(R u49 Z2505 49),(R (R Z6740 u7 7) u40 40),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u8 Z261 8),Z3726,Z7634,(R u8 Z261 8)⟩,⟨Z1181,Z5003,Z1181,Z1181⟩,⟨Z1847,(R Z6114 u7 7),Z1847,Z1847⟩,⟨(R u124 (R u84 Z2663 84) 124),(R (R Z6902 u16 16) u80 80),(R u124 (R u84 Z2663 84) 124),(R u124 (R u84 Z2663 84) 124)⟩⟩,⟨⟨Z503,Z4077,(R (R Z7807 u40 40) u64 64),Z503⟩,⟨Z1356,Z5173,Z1356,Z1356⟩,⟨(R u45 Z2090 45),(R (R (R Z6318 u16 16) u40 40) u80 80),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u62 Z2952 62),(R (R Z7166 u7 7) u64 64),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨(R Z720 u80 80),Z4401,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1474 29),Z5536,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R Z2263 u60 60),Z6512,(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨Z3244,Z7364,Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3564,(R (R (R Z7468 u16 16) u80 80) u108 108),(R u65 Z69 65)⟩,⟨(R u93 Z1070 93),Z4690,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5797,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2522,(R (R Z6782 u16 16) u80 80),Z2522,Z2522⟩⟩,⟨⟨Z298,Z3765,(R Z7681 u64 64),Z298⟩,⟨(R u56 (R u8 Z1211 8) 56),Z5046,(R u56 (R u8 Z1211 8) 56),(R u56 (R u8 Z1211 8) 56)⟩,⟨(R u45 (R u39 Z1885 39) 45),Z6170,(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨(R u62 (R u56 Z2748 56) 62),Z6954,(R u62 (R u56 Z2748 56) 62),(R u62 (R u56 Z2748 56) 62)⟩⟩,⟨⟨(R u15 Z531 15),Z4130,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1382,Z5436,Z1382,Z1382⟩,⟨Z2157,Z6354,Z2157,Z2157⟩,⟨Z3018,(R (R Z7200 u16 16) u80 80),Z3018,Z3018⟩⟩,⟨⟨Z883,Z4444,Z883,Z883⟩,⟨(R u93 Z1497 93),Z5587,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2321 109),Z6548,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3320,(R (R (R Z7403 u16 16) u40 40) u80 80),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3617,(R (R (R Z7485 u16 16) u64 64) u80 80),(R u65 Z127 65)⟩,⟨Z1117,Z4920,Z1117,Z1117⟩,⟨Z1759,Z5988,Z1759,Z1759⟩,⟨(R u113 Z2554 113),Z6813,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z429 u13 13),Z3841,(R (R Z7741 u40 40) u108 108),(R Z429 u13 13)⟩,⟨(R u93 Z1287 93),Z5106,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1951,Z6216,Z1951,Z1951⟩,⟨(R u56 Z2796 56),(R (R (R Z7053 u7 7) u16 16) u80 80),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨Z565,Z4166,Z565,Z565⟩,⟨Z1411,Z5463,Z1411,Z1411⟩,⟨Z2189,Z6406,Z2189,Z2189⟩,⟨Z3044,(R (R Z7295 u16 16) u80 80),Z3044,Z3044⟩⟩,⟨⟨Z936,Z4494,Z936,Z936⟩,⟨(R u93 Z1529 93),Z5618,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2338 45),(R (R Z6602 u40 40) u108 108),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3359,(R (R Z7419 u16 16) u80 80),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3458,(R (R Z7440 u16 16) u80 80),(R u65 Z24 65)⟩,⟨(R u84 Z1020 84),Z4550,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u93 Z1592 93),Z5679,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R Z2482 u108 108),Z6668,(R Z2482 u108 108),(R Z2482 u108 108)⟩⟩,⟨⟨(R (R Z218 u7 7) u13 13),Z3682,Z7592,(R (R Z218 u7 7) u13 13)⟩,⟨Z1148,Z4981,Z1148,Z1148⟩,⟨Z1820,(R Z6074 u108 108),Z1820,Z1820⟩,⟨(R u113 Z2605 113),(R Z6873 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z488,Z3882,Z7782,Z488⟩,⟨Z1336,Z5141,Z1336,Z1336⟩,⟨(R (R (R u39 Z1998 39) u40 40) u47 47),Z6288,(R (R (R u39 Z1998 39) u40 40) u47 47),(R (R (R u39 Z1998 39) u40 40) u47 47)⟩,⟨(R (R u56 (R Z2865 u40 40) 56) u64 64),(R Z7114 u7 7),(R (R u56 (R Z2865 u40 40) 56) u64 64),(R (R u56 (R Z2865 u40 40) 56) u64 64)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4350,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨Z1451,Z5516,Z1451,Z1451⟩,⟨(R Z2240 u108 108),(R Z6466 u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7325 u108 108),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3506,(R (R Z7456 u16 16) u80 80),(R u1 Z41 1)⟩,⟨(R u84 Z1036 84),Z4604,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨(R Z1653 u80 80),Z5732,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2509 113),(R Z6757 u108 108),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z272,Z3737,(R Z7651 u64 64),Z272⟩,⟨Z1195,Z5011,Z1195,Z1195⟩,⟨Z1854,(R Z6130 u7 7),Z1854,Z1854⟩,⟨(R u124 (R u84 Z2674 84) 124),(R (R Z6932 u16 16) u80 80),(R u124 (R u84 Z2674 84) 124),(R u124 (R u84 Z2674 84) 124)⟩⟩,⟨⟨Z507,Z4082,(R (R Z7816 u40 40) u64 64),Z507⟩,⟨Z1360,Z5186,Z1360,Z1360⟩,⟨(R u109 Z2116 109),(R (R Z6326 u16 16) u80 80),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u62 Z2965 62),(R Z7181 u108 108),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨(R (R (R u15 (R (R Z746 u7 7) u13 13) 15) u16 16) u47 47),Z4420,(R (R (R u15 (R (R Z746 u7 7) u13 13) 15) u16 16) u47 47),(R (R (R u15 (R (R Z746 u7 7) u13 13) 15) u16 16) u47 47)⟩,⟨(R u93 Z1485 93),Z5545,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2268 u60 60),Z6524,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨Z3259,(R (R Z7370 u40 40) u108 108),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3575,(R (R (R Z7472 u16 16) u80 80) u108 108),(R u1 Z90 1)⟩,⟨(R u93 Z1083 93),Z4706,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1723,Z5810,Z1723,Z1723⟩,⟨(R u49 Z2526 49),(R (R (R Z6786 u16 16) u80 80) u108 108),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3793,(R Z7697 u40 40),(R (R Z349 u72 72) u103 103)⟩,⟨(R u56 (R u8 Z1221 8) 56),Z5090,(R u56 (R u8 Z1221 8) 56),(R u56 (R u8 Z1221 8) 56)⟩,⟨(R u109 Z1917 109),Z6180,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2770,(R Z6981 u64 64),Z2770,Z2770⟩⟩,⟨⟨Z542,Z4140,Z542,Z542⟩,⟨Z1392,Z5443,Z1392,Z1392⟩,⟨Z2170,Z6362,Z2170,Z2170⟩,⟨(R Z3023 u60 60),(R Z7237 u64 64),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R Z906 u20 20),Z4452,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u29 Z1501 29),Z5593,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2325 109),Z6564,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3327,(R (R Z7407 u16 16) u80 80),Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z139,Z3632,Z7498,Z139⟩,⟨Z1122,Z4955,Z1122,Z1122⟩,⟨Z1763,(R Z6000 u40 40),Z1763,Z1763⟩,⟨(R u113 Z2558 113),(R Z6831 u40 40),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3850,(R Z7745 u40 40),(R u65 Z447 65)⟩,⟨Z1304,Z5114,Z1304,Z1304⟩,⟨Z1957,(R (R Z6234 u16 16) u80 80),Z1957,Z1957⟩,⟨(R u39 Z2807 39),(R (R (R Z7069 u7 7) u16 16) u80 80),(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨Z573,Z4172,Z573,Z573⟩,⟨Z1419,Z5472,Z1419,Z1419⟩,⟨Z2204,Z6416,Z2204,Z2204⟩,⟨(R u124 Z3082 124),(R (R (R Z7299 u16 16) u40 40) u80 80),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R Z958 u20 20),Z4512,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R Z1552 u126 126),Z5633,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u109 Z2359 109),(R Z6612 u40 40),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3393,(R (R Z7424 u16 16) u80 80),Z3393,Z3393⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3412,(R (R Z7429 u16 16) u80 80),(R u1 Z10 1)⟩,⟨(R u84 Z969 84),Z4526,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R u29 Z1557 29),Z5654,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2409 109),(R Z6630 u108 108),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R u8 Z159 8),Z3644,(R Z7521 u64 64),(R u8 Z159 8)⟩,⟨Z1135,Z4961,Z1135,Z1135⟩,⟨(R u39 Z1784 39),Z6020,(R u39 Z1784 39),(R u39 Z1784 39)⟩,⟨(R u49 Z2578 49),(R Z6848 u40 40),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z466,Z3866,(R Z7752 u108 108),Z466⟩,⟨Z1316,Z5121,Z1316,Z1316⟩,⟨Z1966,Z6248,Z1966,Z1966⟩,⟨(R (R Z2836 u103 103) u120 120),(R (R (R (R Z7074 u7 7) u16 16) u40 40) u80 80),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z581,Z4316,Z581,Z581⟩,⟨Z1440,Z5488,Z1440,Z1440⟩,⟨(R Z2215 u47 47),Z6432,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u124 Z3091 124),(R (R Z7304 u16 16) u80 80),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3465,(R (R (R Z7445 u16 16) u40 40) u80 80),(R u65 Z29 65)⟩,⟨(R u84 Z1025 84),Z4564,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R Z1627 u16 16),Z5697,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R (R Z2487 u80 80) u108 108),Z6696,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩⟩,⟨⟨(R u65 Z239 65),Z3710,(R Z7613 u108 108),(R u65 Z239 65)⟩,⟨Z1170,Z4992,Z1170,Z1170⟩,⟨Z1828,Z6096,Z1828,Z1828⟩,⟨(R u113 Z2616 113),(R Z6883 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z496,Z3919,(R Z7796 u64 64),Z496⟩,⟨Z1348,Z5150,Z1348,Z1348⟩,⟨(R (R Z2078 u72 72) u103 103),(R (R Z6302 u16 16) u80 80),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R u113 Z2921 113),(R (R (R Z7145 u7 7) u40 40) u108 108),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z671,Z4370,Z671,Z671⟩,⟨(R u84 Z1456 84),Z5525,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨Z2247,Z6480,Z2247,Z2247⟩,⟨(R u62 (R Z3183 u61 61) 62),(R Z7345 u40 40),(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3528,(R (R (R (R Z7461 u16 16) u40 40) u80 80) u108 108),(R u65 Z62 65)⟩,⟨(R u84 Z1041 84),Z4654,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨(R Z1658 u80 80),Z5746,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u113 Z2514 113),Z6768,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z291,Z3758,(R Z7661 u40 40),Z291⟩,⟨Z1200,Z5022,Z1200,Z1200⟩,⟨(R Z1865 u108 108),(R (R Z6144 u7 7) u108 108),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u113 Z2720 113),(R (R (R Z6938 u16 16) u40 40) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z512,Z4094,Z7834,Z512⟩,⟨Z1368,Z5425,Z1368,Z1368⟩,⟨Z2144,(R (R Z6338 u16 16) u80 80),Z2144,Z2144⟩,⟨(R u124 Z2987 124),(R (R Z7192 u16 16) u80 80),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4429,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1490 93),Z5558,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2314 109),Z6534,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u124 Z3297 124),(R Z7380 u108 108),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3591,(R (R Z7477 u16 16) u80 80),(R u1 Z104 1)⟩,⟨Z1102,Z4909,Z1102,Z1102⟩,⟨Z1737,Z5964,Z1737,Z1737⟩,⟨(R u49 Z2531 49),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R (R u8 (R Z374 u7 7) 8) u16 16),Z3823,(R (R Z7705 u40 40) u108 108),(R (R u8 (R Z374 u7 7) 8) u16 16)⟩,⟨(R (R Z1251 u72 72) u120 120),Z5096,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨Z1942,Z6190,Z1942,Z1942⟩,⟨(R (R Z2784 u120 120) u126 126),(R Z7010 u40 40),(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨Z558,Z4150,Z558,Z558⟩,⟨Z1402,Z5449,Z1402,Z1402⟩,⟨Z2182,Z6378,Z2182,Z2182⟩,⟨(R u124 Z3030 124),(R Z7273 u108 108),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R u84 Z922 84),Z4474,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u29 Z1506 29),Z5602,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2331 45),(R Z6576 u108 108),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3337,(R (R Z7412 u16 16) u80 80),Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3427,(R (R (R Z7433 u16 16) u64 64) u80 80),(R u1 Z16 1)⟩,⟨Z979,Z4531,Z979,Z979⟩,⟨(R u29 (R u15 Z1567 15) 29),Z5662,(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R (R (R Z2456 u40 40) u47 47) u64 64),(R Z6644 u108 108),(R (R (R Z2456 u40 40) u47 47) u64 64),(R (R (R Z2456 u40 40) u47 47) u64 64)⟩⟩,⟨⟨(R u84 Z177 84),Z3656,(R Z7556 u64 64),(R u84 Z177 84)⟩,⟨Z1140,Z4969,Z1140,Z1140⟩,⟨Z1811,(R (R Z6042 u16 16) u80 80),Z1811,Z1811⟩,⟨(R u49 Z2588 49),(R Z6857 u40 40),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z475,Z3875,Z7760,Z475⟩,⟨Z1322,Z5128,Z1322,Z1322⟩,⟨Z1971,Z6260,Z1971,Z1971⟩,⟨(R u56 Z2841 56),(R (R (R Z7078 u7 7) u16 16) u80 80),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z593,Z4325,Z593,Z593⟩,⟨(R u84 Z1444 84),Z5498,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨Z2232,Z6452,Z2232,Z2232⟩,⟨(R u124 Z3100 124),(R Z7313 u108 108),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3493,(R (R Z7449 u16 16) u80 80),(R u65 Z34 65)⟩,⟨(R u84 Z1029 84),Z4586,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R (R Z1631 u16 16) u64 64),Z5711,(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u49 Z2496 49),(R (R Z6716 u16 16) u80 80),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u8 Z250 8),Z3721,(R Z7626 u64 64),(R u8 Z250 8)⟩,⟨Z1175,Z4997,Z1175,Z1175⟩,⟨Z1838,(R Z6108 u7 7),Z1838,Z1838⟩,⟨(R u56 Z2634 56),(R Z6892 u7 7),(R u56 Z2634 56),(R u56 Z2634 56)⟩⟩,⟨⟨Z500,Z4066,(R (R (R Z7802 u40 40) u64 64) u108 108),Z500⟩,⟨Z1353,Z5158,Z1353,Z1353⟩,⟨(R (R Z2082 u72 72) u120 120),(R (R Z6312 u16 16) u80 80),(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨(R u113 Z2939 113),(R (R Z7153 u7 7) u108 108),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z714,Z4386,Z714,Z714⟩,⟨(R u29 Z1468 29),Z5532,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2255,Z6500,Z2255,Z2255⟩,⟨(R (R (R Z3235 u47 47) u61 61) u64 64),Z7357,(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R (R Z3235 u47 47) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3540,(R (R (R Z7465 u16 16) u40 40) u80 80),(R u65 Z66 65)⟩,⟨(R u29 Z1056 29),Z4671,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5778,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2518 113),Z6774,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z295 u72 72),Z3762,(R (R Z7672 u64 64) u108 108),(R Z295 u72 72)⟩,⟨(R u56 Z1205 56),Z5037,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R Z1870 u108 108),(R Z6164 u7 7),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u62 (R u56 Z2736 56) 62),(R (R Z6943 u16 16) u80 80),(R u62 (R u56 Z2736 56) 62),(R u62 (R u56 Z2736 56) 62)⟩⟩,⟨⟨(R u15 Z525 15),Z4118,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1377,Z5432,Z1377,Z1377⟩,⟨Z2151,(R (R (R Z6348 u16 16) u64 64) u80 80),Z2151,Z2151⟩,⟨Z3011,(R (R Z7197 u16 16) u80 80),Z3011,Z3011⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4435,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1494 93),Z5572,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2318 109),(R Z6542 u108 108),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3317,(R (R Z7399 u16 16) u80 80),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3613,(R (R (R Z7482 u16 16) u64 64) u80 80),(R u65 Z118 65)⟩,⟨Z1111,Z4914,Z1111,Z1111⟩,⟨Z1752,Z5976,Z1752,Z1752⟩,⟨(R u113 Z2551 113),Z6803,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R (R (R u8 (R Z378 u7 7) 8) u16 16) u40 40),Z3830,(R Z7733 u40 40),(R (R (R u8 (R Z378 u7 7) 8) u16 16) u40 40)⟩,⟨(R u29 Z1267 29),Z5103,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R Z1947 u40 40),(R Z6204 u40 40),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u56 Z2789 56),(R Z7030 u64 64),(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨Z562,Z4156,Z562,Z562⟩,⟨Z1408,Z5457,Z1408,Z1408⟩,⟨(R Z2186 u108 108),Z6396,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u124 Z3034 124),(R Z7291 u64 64),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z927,Z4479,Z927,Z927⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5611,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u62 (R u45 Z2335 45) 62),Z6592,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3352,(R (R (R Z7416 u16 16) u80 80) u108 108),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3454,(R (R (R Z7437 u16 16) u80 80) u108 108),(R u65 Z21 65)⟩,⟨(R u84 Z1017 84),Z4535,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u93 Z1581 93),Z5673,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R (R (R Z2460 u16 16) u40 40) u47 47) u64 64),Z6656,(R (R (R (R Z2460 u16 16) u40 40) u47 47) u64 64),(R (R (R (R Z2460 u16 16) u40 40) u47 47) u64 64)⟩⟩,⟨⟨(R u84 Z187 84),Z3675,(R Z7587 u64 64),(R u84 Z187 84)⟩,⟨Z1145,Z4974,Z1145,Z1145⟩,⟨Z1815,Z6056,Z1815,Z1815⟩,⟨(R u113 Z2602 113),(R Z6867 u108 108),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z481,Z3879,(R Z7774 u40 40),Z481⟩,⟨Z1328,Z5137,Z1328,Z1328⟩,⟨Z1975,Z6276,Z1975,Z1975⟩,⟨(R (R u56 (R Z2861 u40 40) 56) u64 64),(R (R Z7099 u7 7) u40 40),(R (R u56 (R Z2861 u40 40) 56) u64 64),(R (R u56 (R Z2861 u40 40) 56) u64 64)⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4343,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u124 (R u84 Z1448 84) 124),Z5512,(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,⟨(R Z2237 u108 108),Z6460,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u124 (R Z3104 u108 108) 124),Z7321,(R u124 (R Z3104 u108 108) 124),(R u124 (R Z3104 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3500,(R (R (R Z7453 u16 16) u40 40) u80 80),(R u1 Z38 1)⟩,⟨(R u84 Z1033 84),Z4596,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1643,Z5719,Z1643,Z1643⟩,⟨(R u113 Z2506 113),(R (R Z6747 u7 7) u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u8 Z262 8),Z3729,(R Z7636 u108 108),(R u8 Z262 8)⟩,⟨Z1183,Z5005,Z1183,Z1183⟩,⟨Z1848,(R Z6116 u7 7),Z1848,Z1848⟩,⟨(R u84 Z2664 84),Z6912,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨Z504,Z4078,(R Z7808 u40 40),Z504⟩,⟨Z1357,Z5177,Z1357,Z1357⟩,⟨(R u45 Z2095 45),(R (R (R Z6320 u16 16) u40 40) u80 80),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u62 Z2953 62),(R (R Z7169 u7 7) u64 64),(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨(R Z721 u80 80),Z4402,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1477 29),Z5537,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R Z2265 u60 60),Z6516,(R Z2265 u60 60),(R Z2265 u60 60)⟩,⟨Z3245,Z7365,Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3566,(R (R (R Z7469 u16 16) u80 80) u108 108),(R u65 Z70 65)⟩,⟨(R u93 Z1076 93),Z4691,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5801,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2523 49),(R (R Z6783 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z299 u72 72),Z3767,(R Z7686 u64 64),(R Z299 u72 72)⟩,⟨(R u8 Z1215 8),Z5050,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u45 (R u39 Z1886 39) 45),Z6172,(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨(R u62 (R u56 Z2749 56) 62),(R Z6958 u64 64),(R u62 (R u56 Z2749 56) 62),(R u62 (R u56 Z2749 56) 62)⟩⟩,⟨⟨Z532,Z4132,Z532,Z532⟩,⟨Z1383,Z5437,Z1383,Z1383⟩,⟨Z2158,Z6356,Z2158,Z2158⟩,⟨Z3019,(R (R (R Z7201 u16 16) u64 64) u80 80),Z3019,Z3019⟩⟩,⟨⟨Z900,Z4446,Z900,Z900⟩,⟨(R u93 Z1498 93),Z5588,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2322 109),Z6552,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3324,(R (R (R Z7404 u16 16) u80 80) u108 108),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3618,(R (R Z7486 u16 16) u80 80),(R u65 Z128 65)⟩,⟨Z1118,Z4952,Z1118,Z1118⟩,⟨Z1760,Z5992,Z1760,Z1760⟩,⟨(R u113 Z2555 113),(R Z6817 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3843,(R Z7742 u40 40),(R u65 Z434 65)⟩,⟨(R u93 Z1292 93),Z5108,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1953,Z6224,Z1953,Z1953⟩,⟨(R u56 (R u39 Z2797 39) 56),(R (R Z7061 u7 7) u108 108),(R u56 (R u39 Z2797 39) 56),(R u56 (R u39 Z2797 39) 56)⟩⟩,⟨⟨Z567,Z4167,Z567,Z567⟩,⟨Z1413,Z5466,Z1413,Z1413⟩,⟨Z2197,Z6408,Z2197,Z2197⟩,⟨Z3051,(R (R Z7296 u16 16) u80 80),Z3051,Z3051⟩⟩,⟨⟨Z953,Z4495,Z953,Z953⟩,⟨(R u93 Z1531 93),Z5619,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u62 (R u45 Z2339 45) 62),(R (R Z6604 u40 40) u108 108),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨Z3366,(R (R Z7421 u16 16) u80 80),Z3366,Z3366⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3460,(R (R Z7441 u16 16) u80 80),(R u65 Z25 65)⟩,⟨(R u84 Z1021 84),Z4551,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u93 Z1594 93),Z5687,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R (R Z2483 u80 80) u108 108),(R Z6670 u64 64),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩⟩,⟨⟨(R u65 Z221 65),Z3684,Z7599,(R u65 Z221 65)⟩,⟨Z1149,Z4984,Z1149,Z1149⟩,⟨Z1821,(R Z6076 u108 108),Z1821,Z1821⟩,⟨(R u113 Z2612 113),Z6875,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z489,Z3883,Z7783,Z489⟩,⟨Z1341,Z5142,Z1341,Z1341⟩,⟨(R (R (R u39 (R Z1999 u7 7) 39) u40 40) u47 47),(R Z6292 u64 64),(R (R (R u39 (R Z1999 u7 7) 39) u40 40) u47 47),(R (R (R u39 (R Z1999 u7 7) 39) u40 40) u47 47)⟩,⟨(R (R u56 (R Z2866 u40 40) 56) u64 64),(R (R Z7117 u7 7) u64 64),(R (R u56 (R Z2866 u40 40) 56) u64 64),(R (R u56 (R Z2866 u40 40) 56) u64 64)⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z4351,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u124 Z1452 124),Z5520,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨Z2241,(R Z6468 u108 108),Z2241,Z2241⟩,⟨(R (R u62 (R Z3179 u61 61) 62) u64 64),Z7332,(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3517,(R (R Z7457 u16 16) u80 80),(R u1 Z42 1)⟩,⟨(R u84 Z1037 84),Z4619,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1654,Z5733,Z1654,Z1654⟩,⟨(R u113 Z2510 113),Z6759,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z281,Z3738,Z7654,Z281⟩,⟨Z1196,Z5014,Z1196,Z1196⟩,⟨Z1856,(R Z6134 u7 7),Z1856,Z1856⟩,⟨(R u49 Z2682 49),(R (R Z6933 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z508,Z4083,(R Z7818 u108 108),Z508⟩,⟨Z1362,Z5418,Z1362,Z1362⟩,⟨(R u109 Z2121 109),(R (R Z6328 u16 16) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z2970 u60 60),(R Z7187 u64 64),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47),Z4422,(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47),(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47)⟩,⟨(R u93 Z1486 93),Z5546,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2299 45),Z6526,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3260,(R Z7375 u40 40),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3581,(R (R (R (R Z7473 u16 16) u64 64) u80 80) u108 108),(R u1 Z91 1)⟩,⟨(R u93 Z1088 93),Z4707,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1729,Z5846,Z1729,Z1729⟩,⟨(R u49 Z2527 49),(R (R Z6787 u16 16) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),Z3794,(R Z7698 u108 108),(R (R (R Z350 u72 72) u79 79) u103 103)⟩,⟨(R u84 Z1228 84),Z5091,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R Z1920 u103 103),Z6182,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2779,Z6987,Z2779,Z2779⟩⟩,⟨⟨Z546,Z4142,Z546,Z546⟩,⟨Z1393,Z5444,Z1393,Z1393⟩,⟨Z2171,Z6364,Z2171,Z2171⟩,⟨(R Z3024 u60 60),(R Z7240 u40 40),(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨(R Z907 u20 20),Z4465,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u29 Z1502 29),Z5597,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2326 109),(R Z6568 u64 64),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3328,(R (R Z7408 u16 16) u80 80),Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z141,Z3633,Z7499,Z141⟩,⟨Z1124,Z4956,Z1124,Z1124⟩,⟨Z1765,(R Z6004 u108 108),Z1765,Z1765⟩,⟨Z2574,(R Z6838 u64 64),Z2574,Z2574⟩⟩,⟨⟨(R u65 Z452 65),Z3852,(R Z7746 u40 40),(R u65 Z452 65)⟩,⟨Z1307,Z5116,Z1307,Z1307⟩,⟨Z1960,(R (R Z6236 u16 16) u80 80),Z1960,Z1960⟩,⟨Z2828,(R (R (R Z7070 u7 7) u16 16) u80 80),Z2828,Z2828⟩⟩,⟨⟨Z574,Z4186,Z574,Z574⟩,⟨Z1425,Z5474,Z1425,Z1425⟩,⟨Z2209,(R Z6418 u40 40),Z2209,Z2209⟩,⟨(R u124 Z3083 124),(R (R (R Z7300 u16 16) u80 80) u108 108),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R Z959 u20 20),Z4514,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1553,Z5637,Z1553,Z1553⟩,⟨(R u109 Z2360 109),(R Z6614 u40 40),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3395,(R (R Z7425 u16 16) u80 80),Z3395,Z3395⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37553 ok37553)
